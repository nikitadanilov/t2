/* Copyright 2023--2026 Nikita Danilov <danilov@gmail.com> */
/* See https://github.com/nikitadanilov/t2/blob/master/LICENCE for licencing information. */

package site.ycsb.db.t2;

import static java.nio.charset.StandardCharsets.UTF_8;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.HashMap;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.Vector;
import java.util.concurrent.locks.Lock;
import java.util.concurrent.locks.ReentrantLock;
import site.ycsb.ByteArrayByteIterator;
import site.ycsb.ByteIterator;
import site.ycsb.DB;
import site.ycsb.DBException;
import site.ycsb.Status;

/**
 * YCSB binding for t2, see README.md for the properties.
 *
 * All clients of the process share one store with one tree. A record of YCSB is a record of the tree, its value is a
 * sequence of fields: (name length, name, value length, value).
 *
 * t2 cannot overwrite a record, so an update deletes the old one and inserts the new one. Updates of a key are serialised
 * by a lock. Reads take the lock only when they do not find the key, because an update can be half-done. A scan does not
 * check this: it can miss a record that is being updated.
 */
public class T2Client extends DB {
  private static final int KEY_MAX = 1024; /* As in t2-ycsb.c. */
  private static final int ENOENT = 2;
  private static final String META = "ycsb.properties";
  private static final Lock[] LOCKS = new Lock[1 << 12];

  private static long store = 0;
  private static int references = 0;
  private static String table;

  private long client = 0;
  private ByteBuffer buf;

  static {
    System.load(Paths.get(System.getProperty("t2.lib")).toAbsolutePath().toString());
    for (int i = 0; i < LOCKS.length; ++i) {
      LOCKS[i] = new ReentrantLock();
    }
  }

  private static native long open(String dir, int id, int leaf, int twig, int internal, int cshift, boolean wal,
      boolean sync);
  private static native int treeId(long store);
  private static native void close(long store);
  private static native long attach(long store, ByteBuffer buf);
  private static native void detach(long client);
  private static native int get(long client, int klen);
  private static native int put(long client, int klen, int vlen, boolean exists);
  private static native int remove(long client, int klen);
  private static native long scan(long client, int klen, int nr);

  private int number(String name, int byDefault, int min, int max) throws DBException {
    String value = getProperties().getProperty(name);
    try {
      int result = value == null ? byDefault : Integer.parseInt(value);
      if (min <= result && result <= max) {
        return result;
      }
    } catch (NumberFormatException e) {
      /* Fall through. */
    }
    throw new DBException(name + " must be a number between " + min + " and " + max + ", not " + value);
  }

  private boolean flag(String name, boolean byDefault) {
    return Boolean.parseBoolean(getProperties().getProperty(name, Boolean.toString(byDefault)));
  }

  private void mount() throws DBException {
    Path dir = Paths.get(getProperties().getProperty("t2.dir", "t2-ycsb-data"));
    Path meta = dir.resolve(META);
    Properties saved = new Properties();
    boolean wal = flag("t2.wal", true);
    boolean sync = flag("t2.sync", false);
    int cshift = number("t2.cacheshift", 22, 10, 40);
    table = getProperties().getProperty("table", "usertable");
    try {
      Files.createDirectories(dir);
      if (Files.exists(meta)) { /* The size of the nodes cannot be changed. */
        try (InputStream in = Files.newInputStream(meta)) {
          saved.load(in);
        }
        if (!table.equals(saved.getProperty("table"))) {
          throw new DBException(dir + " has table " + saved.getProperty("table") + ", not " + table);
        }
        /* Without the log, updates that a crash left only there would be lost, and the tree can be inconsistent. */
        boolean made = Boolean.parseBoolean(saved.getProperty("wal", "" + wal));
        if (wal != made && getProperties().getProperty("t2.wal") != null) {
          throw new DBException(dir + " was created with t2.wal=" + made);
        }
        wal = made;
      } else {
        saved.setProperty("id", "0");
        saved.setProperty("table", table);
        saved.setProperty("wal", "" + wal);
        saved.setProperty("leaf", "" + number("t2.leafshift", 12, 9, 20));
        saved.setProperty("twig", "" + number("t2.twigshift", 14, 9, 20));
        saved.setProperty("internal", "" + number("t2.internalshift", 14, 9, 20));
      }
      if (sync && !wal) {
        throw new DBException("t2.sync needs t2.wal");
      }
      int id = Integer.parseInt(saved.getProperty("id"));
      long result = open(dir.toString(), id, Integer.parseInt(saved.getProperty("leaf")),
          Integer.parseInt(saved.getProperty("twig")), Integer.parseInt(saved.getProperty("internal")), cshift, wal, sync);
      if (failed(result)) {
        throw new DBException("Cannot open a t2 store in " + dir + ": errno " + -result);
      }
      store = result;
      if (id == 0) {
        saved.setProperty("id", "" + treeId(store));
        try (OutputStream out = Files.newOutputStream(meta)) {
          saved.store(out, "t2 store of YCSB");
        }
      }
    } catch (IOException e) {
      umount();
      throw new DBException(e);
    }
  }

  private static void umount() {
    if (store != 0) {
      close(store);
      store = 0;
    }
  }

  @Override
  public void init() throws DBException {
    /* The largest record, and how much a scan returns at once. */
    buf = ByteBuffer.allocateDirect(number("t2.buffer", 1 << 20, 2 * KEY_MAX, 1 << 30)).order(ByteOrder.nativeOrder());
    synchronized (T2Client.class) {
      if (references == 0) {
        mount();
      }
      long result = attach(store, buf);
      if (failed(result)) {
        if (references == 0) {
          umount();
        }
        throw new DBException("Cannot attach to a t2 store: errno " + -result);
      }
      client = result;
      ++references;
    }
  }

  @Override
  public void cleanup() throws DBException {
    synchronized (T2Client.class) {
      if (client != 0) {
        detach(client);
        client = 0;
        if (--references == 0) {
          umount();
        }
      }
    }
  }

  /** Pointers and counters are returned as they are, errors as small negative numbers. */
  private static boolean failed(long result) {
    return -4096 < result && result < 0;
  }

  private static Status status(String op, String key, long result) {
    if (!failed(result)) {
      return Status.OK;
    } else if (result == -ENOENT) {
      return Status.NOT_FOUND;
    } else {
      System.err.printf("t2: %s %.40s: errno %d%n", op, key, -result);
      return Status.ERROR;
    }
  }

  private static Lock lock(String key) {
    int hash = key.hashCode();
    Lock lock = LOCKS[(hash ^ hash >>> 12) & LOCKS.length - 1];
    lock.lock();
    return lock;
  }

  /** Puts the key in the buffer, returns its length, or 0 if it is too long: t2-ycsb.c rejects it. */
  private int setKey(byte[] key) {
    if (key.length >= KEY_MAX) {
      return 0;
    }
    buf.clear();
    buf.put(key);
    return key.length;
  }

  private void putBytes(byte[] bytes) {
    buf.putInt(bytes.length);
    buf.put(bytes);
  }

  private byte[] getBytes() {
    byte[] bytes = new byte[buf.getInt()];
    buf.get(bytes);
    return bytes;
  }

  /** Puts the value in the buffer, returns its length, or -1 if there is no room. */
  private int setValue(Map<String, byte[]> fields) {
    buf.clear();
    buf.position(KEY_MAX);
    for (Map.Entry<String, byte[]> field : fields.entrySet()) {
      byte[] name = field.getKey().getBytes(UTF_8);
      if ((long)buf.remaining() < 8L + name.length + field.getValue().length) {
        return -1;
      }
      putBytes(name);
      putBytes(field.getValue());
    }
    return buf.position() - KEY_MAX;
  }

  /** Parses the value that takes the given number of bytes at the position of the buffer. */
  private void getValue(int length, Set<String> fields, Map<String, ByteIterator> result) {
    int end = buf.position() + length;
    while (buf.position() < end) {
      String name = new String(getBytes(), UTF_8);
      if (fields == null || fields.contains(name)) {
        result.put(name, new ByteArrayByteIterator(getBytes()));
      } else {
        int skip = buf.getInt();
        buf.position(buf.position() + skip);
      }
    }
  }

  private static void merge(Map<String, byte[]> dst, Map<String, ByteIterator> src) {
    for (Map.Entry<String, ByteIterator> field : src.entrySet()) {
      dst.put(field.getKey(), field.getValue().toArray());
    }
  }

  @Override
  public Status read(String tab, String key, Set<String> fields, Map<String, ByteIterator> result) {
    if (!tab.equals(table)) {
      return Status.BAD_REQUEST;
    }
    int klen = setKey(key.getBytes(UTF_8));
    int length = get(client, klen);
    if (length == -ENOENT) { /* Can be in the middle of an update. */
      Lock lock = lock(key);
      try {
        length = get(client, klen);
      } finally {
        lock.unlock();
      }
    }
    if (length >= 0) {
      buf.position(KEY_MAX);
      getValue(length, fields, result);
    }
    return status("read", key, length);
  }

  @Override
  public Status scan(String tab, String startkey, int recordcount, Set<String> fields,
      Vector<HashMap<String, ByteIterator>> result) {
    if (!tab.equals(table)) {
      return Status.BAD_REQUEST;
    }
    byte[] key = startkey.getBytes(UTF_8);
    int left = recordcount;
    while (left > 0) {
      long rc = scan(client, setKey(key), left);
      if (failed(rc)) {
        return status("scan", startkey, rc);
      }
      int nr = (int)rc;
      boolean full = rc >>> 32 != 0;
      int klen = 0;
      buf.clear();
      for (int i = 0; i < nr; ++i) {
        HashMap<String, ByteIterator> values = new HashMap<>();
        klen = buf.getInt();
        int vlen = buf.getInt();
        int start = buf.position();
        buf.position(start + klen);
        getValue(vlen, fields, values);
        result.add(values);
        if (full && i == nr - 1) { /* Continue with the smallest key greater than this one. */
          key = new byte[klen + 1];
          buf.position(start);
          buf.get(key, 0, klen);
        }
      }
      left -= nr;
      if (!full) {
        break;
      } else if (nr == 0) {
        System.err.println("t2: scan " + startkey + ": a record is larger than t2.buffer");
        return Status.ERROR;
      }
    }
    return Status.OK;
  }

  @Override
  public Status update(String tab, String key, Map<String, ByteIterator> values) {
    if (!tab.equals(table)) {
      return Status.BAD_REQUEST;
    }
    Map<String, byte[]> fields = new HashMap<>();
    int klen = setKey(key.getBytes(UTF_8));
    Lock lock = lock(key);
    try {
      int rc = get(client, klen);
      if (rc >= 0) {
        int end = KEY_MAX + rc;
        buf.position(KEY_MAX);
        while (buf.position() < end) {
          fields.put(new String(getBytes(), UTF_8), getBytes());
        }
        merge(fields, values);
        rc = put(client, klen, setValue(fields), true);
      }
      return status("update", key, rc);
    } finally {
      lock.unlock();
    }
  }

  /** Replaces the record, if it exists. */
  @Override
  public Status insert(String tab, String key, Map<String, ByteIterator> values) {
    if (!tab.equals(table)) {
      return Status.BAD_REQUEST;
    }
    Map<String, byte[]> fields = new HashMap<>();
    int klen = setKey(key.getBytes(UTF_8));
    merge(fields, values);
    int vlen = setValue(fields);
    Lock lock = lock(key);
    try {
      return status("insert", key, put(client, klen, vlen, false));
    } finally {
      lock.unlock();
    }
  }

  @Override
  public Status delete(String tab, String key) {
    if (!tab.equals(table)) {
      return Status.BAD_REQUEST;
    }
    int klen = setKey(key.getBytes(UTF_8));
    Lock lock = lock(key);
    try {
      return status("delete", key, remove(client, klen));
    } finally {
      lock.unlock();
    }
  }
}
