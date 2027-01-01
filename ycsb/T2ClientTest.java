/* Copyright 2023--2026 Nikita Danilov <danilov@gmail.com> */
/* See https://github.com/nikitadanilov/t2/blob/master/LICENCE for licencing information. */

package site.ycsb.db.t2;

import java.io.IOException;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collections;
import java.util.HashMap;
import java.util.Map;
import java.util.Properties;
import java.util.Vector;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReference;
import site.ycsb.ByteIterator;
import site.ycsb.DB;
import site.ycsb.DBException;
import site.ycsb.Status;
import site.ycsb.StringByteIterator;

/**
 * Tests of the t2 binding: ./ycsb/ycsb test.
 */
public final class T2ClientTest {
  private static final String TABLE = "usertable";
  private static final int THREADS = 8;
  private static final int ROUNDS = 3000;

  private T2ClientTest() {
  }

  private interface Body {
    void run(DB db) throws Exception;
  }

  private static void check(boolean condition, String what) {
    if (!condition) {
      throw new AssertionError(what);
    }
  }

  private static void with(Properties properties, Body body) throws Exception {
    DB db = new T2Client();
    db.setProperties(properties);
    db.init();
    try {
      body.run(db);
    } finally {
      db.cleanup();
    }
  }

  private static Map<String, ByteIterator> fields(String... pairs) {
    Map<String, String> result = new HashMap<>();
    for (int i = 0; i < pairs.length; i += 2) {
      result.put(pairs[i], pairs[i + 1]);
    }
    return StringByteIterator.getByteIteratorMap(result);
  }

  private static Map<String, String> read(DB db, String key) {
    Map<String, ByteIterator> result = new HashMap<>();
    Status status = db.read(TABLE, key, null, result);
    check(status.equals(Status.OK), "read " + key + ": " + status);
    return StringByteIterator.getStringMap(result);
  }

  private static String fill(char c, int length) {
    return new String(new char[length]).replace('\0', c);
  }

  private static String key(int i) {
    return String.format("key%06d", i);
  }

  private static void expect(Status expected, Status status, String what) {
    check(status.equals(expected), what + ": " + status + ", expected " + expected);
  }

  private static void basic(DB db) {
    expect(Status.NOT_FOUND, db.read(TABLE, "a", null, new HashMap<>()), "read of an absent record");
    expect(Status.NOT_FOUND, db.update(TABLE, "a", fields("f", "0")), "update of an absent record");
    expect(Status.NOT_FOUND, db.delete(TABLE, "a"), "delete of an absent record");
    expect(Status.OK, db.insert(TABLE, "a", fields("f", "1", "g", "2")), "insert");
    expect(Status.OK, db.update(TABLE, "a", fields("g", "three")), "update");
    check(read(db, "a").equals(StringByteIterator.getStringMap(fields("f", "1", "g", "three"))), "updated record");
    Map<String, ByteIterator> one = new HashMap<>();
    expect(Status.OK, db.read(TABLE, "a", Collections.singleton("g"), one), "read of a field");
    check(one.size() == 1 && one.get("g").toString().equals("three"), "field");
    expect(Status.OK, db.insert(TABLE, "a", fields("h", "")), "insert of an existing record");
    check(read(db, "a").equals(StringByteIterator.getStringMap(fields("h", ""))), "replaced record");
    expect(Status.OK, db.delete(TABLE, "a"), "delete");
    expect(Status.NOT_FOUND, db.read(TABLE, "a", null, new HashMap<>()), "read of a deleted record");
    expect(Status.BAD_REQUEST, db.delete("other", "a"), "delete from another table");
  }

  private static void large(DB db) {
    for (int length : new int[] {4000, 5000, 16000, 100000, 1000}) { /* In a leaf and in a node of its own. */
      expect(Status.OK, db.insert(TABLE, "large", fields("f", "x")), "insert");
      expect(Status.OK, db.update(TABLE, "large", fields("f", fill('x', length))), "update to " + length);
      check(read(db, "large").get("f").equals(fill('x', length)), "value of " + length);
    }
    expect(Status.ERROR, db.update(TABLE, "large", fields("f", fill('y', 1 << 21))), "update to a too large value");
    check(read(db, "large").get("f").equals(fill('x', 1000)), "the record after the failed update");
    expect(Status.ERROR, db.insert(TABLE, fill('k', 2000), fields("f", "x")), "insert of a too long key");
    expect(Status.OK, db.delete(TABLE, "large"), "delete");
  }

  private static void scan(DB db, int from, int count, int expected) {
    Vector<HashMap<String, ByteIterator>> result = new Vector<>();
    expect(Status.OK, db.scan(TABLE, key(from), count, null, result), "scan");
    check(result.size() == expected, "scan from " + from + ": " + result.size() + " records, expected " + expected);
    int first = (from + 1) / 2 * 2; /* Odd keys are absent. */
    for (int i = 0; i < expected; ++i) {
      check(result.get(i).get("n").toString().equals("" + (first + 2 * i)), "record " + i + " of the scan from " + from);
    }
  }

  private static void scans(DB db) {
    int nr = 5000;
    for (int i = 0; i < nr; ++i) {
      int k = (int)(i * 7919L % nr); /* A permutation: 7919 is a prime. */
      expect(Status.OK, db.insert(TABLE, key(2 * k), fields("n", "" + 2 * k, "pad", fill('p', 1000))), "insert");
    }
    scan(db, 0, 1, 1);
    scan(db, 0, 100, 100);
    scan(db, 777, 100, 100);
    scan(db, 0, nr + 1, nr); /* Does not fit in the buffer. */
    scan(db, 2 * nr - 10, 100, 5);
    scan(db, 2 * nr, 100, 0);
  }

  /** Each thread increments a field of its own in the same few records: a lost update or a missed record is an error. */
  private static void concurrent(Properties properties) throws Exception {
    AtomicReference<Throwable> failure = new AtomicReference<>();
    AtomicInteger ready = new AtomicInteger();
    Thread[] threads = new Thread[THREADS];
    for (int t = 0; t < THREADS; ++t) {
      int self = t;
      threads[t] = new Thread(() -> {
          try {
            with(properties, db -> {
                ready.incrementAndGet();
                while (ready.get() < THREADS && failure.get() == null) {
                  Thread.yield();
                }
                for (int i = 1; i <= ROUNDS && failure.get() == null; ++i) {
                  String key = "shared" + i % 3;
                  String field = "t" + self;
                  String before = read(db, key).get(field);
                  int value = before == null ? 0 : Integer.parseInt(before);
                  check(value == (i - 1) / 3, key + "." + field + " is " + value + " in round " + i);
                  expect(Status.OK, db.update(TABLE, key, fields(field, "" + (value + 1))), "update");
                }
              });
          } catch (Throwable e) {
            failure.compareAndSet(null, e);
          }
        });
    }
    for (Thread thread : threads) {
      thread.start();
    }
    for (Thread thread : threads) {
      thread.join();
    }
    if (failure.get() != null) {
      throw new AssertionError("concurrent updates", failure.get());
    }
  }

  /** The JVM turns SIGSEGV into this exception, once the code is compiled. t2 has a handler of its own. */
  private static void nulls() {
    int caught = 0;
    String[] strings = {"a", null};
    for (int i = 0; i < 200000; ++i) {
      try {
        caught += strings[i < 199990 ? 0 : 1].length() - 1;
      } catch (NullPointerException e) {
        ++caught;
      }
    }
    check(caught == 10, "null checks: " + caught);
  }

  /** The store remembers whether it has a log. */
  private static void wal(Properties properties) throws Exception {
    Properties other = new Properties();
    other.putAll(properties);
    other.setProperty("t2.wal", "" + !Boolean.parseBoolean(properties.getProperty("t2.wal")));
    boolean refused = false;
    try {
      with(other, db -> { });
    } catch (DBException e) {
      refused = true;
    }
    check(refused, "opened with another t2.wal");
    other.remove("t2.wal");
    with(other, db -> scan(db, 0, 100, 100));
  }

  private static void suite(Path dir, String... pairs) throws Exception {
    Properties properties = new Properties();
    properties.setProperty("t2.dir", dir.toString());
    properties.setProperty("t2.cacheshift", "18");
    for (int i = 0; i < pairs.length; i += 2) {
      properties.setProperty(pairs[i], pairs[i + 1]);
    }
    System.out.println("t2 binding: " + String.join(" ", pairs));
    with(properties, db -> {
        basic(db);
        large(db);
        scans(db);
        nulls();
        for (int i = 0; i < 3; ++i) {
          expect(Status.OK, db.insert(TABLE, "shared" + i, fields("f", "v")), "insert");
        }
      });
    wal(properties);
    concurrent(properties); /* The store is re-opened, here and below. */
    with(properties, db -> {
        scan(db, 0, 100, 100);
        for (int i = 0; i < THREADS; ++i) {
          check(read(db, "shared0").get("t" + i).equals("" + ROUNDS / 3), "counter " + i);
        }
      });
  }

  private static void remove(Path dir) throws IOException {
    try (DirectoryStream<Path> files = Files.newDirectoryStream(dir)) {
      for (Path file : files) {
        Files.delete(file);
      }
    }
    Files.delete(dir);
  }

  public static void main(String[] args) throws Exception {
    String[][] variants = {
        {"t2.wal", "true"},
        {"t2.wal", "false"},
        {"t2.wal", "true", "t2.leafshift", "14", "t2.twigshift", "13", "t2.internalshift", "15"}
    };
    for (String[] variant : variants) {
      Path dir = Files.createTempDirectory("t2-ycsb");
      try {
        suite(dir, variant);
      } finally {
        remove(dir);
      }
    }
    System.out.println("t2 binding: passed.");
  }
}
