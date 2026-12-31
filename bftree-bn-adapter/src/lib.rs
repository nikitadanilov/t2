use bf_tree::{BfTree, Config, LeafInsertResult, LeafReadResult, ScanReturnField, WalConfig};
use libc::{EINVAL, EIO, ENAMETOOLONG, ENOENT};
use std::ffi::CStr;
use std::hint::black_box;
use std::io::ErrorKind;
use std::os::raw::{c_char, c_int, c_void};
use std::slice;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

const RECORD_MAX: usize = 4096; // More than the default cb_max_record_size of bf-tree.

const WAL_SEGMENT: usize = 4 * 1024; // Each flush writes a whole segment, 1GB by default.

struct Db {
    tree: BfTree,
    updated: AtomicBool, // Since opened.
}

impl Db {
    fn update(&self) {
        if !self.updated.load(Ordering::Relaxed) { // Do not share a dirty cache line between all threads.
            self.updated.store(true, Ordering::Relaxed);
        }
    }
}

fn as_slice<'a>(ptr: *const c_void, len: i32) -> Result<&'a [u8], c_int> {
    if ptr.is_null() || len < 0 {
        return Err(-EINVAL);
    }
    Ok(unsafe { slice::from_raw_parts(ptr as *const u8, len as usize) })
}

/// Opens the snapshot written by bftree_bn_db_close(). With `make`, or if there is none, creates an empty tree.
/// `cache` is in bytes, a power of 2. With `wal`, each update waits until its log record is written (but not synced).
/// The log is only a cost to measure: bf-tree cannot recover from it.
#[no_mangle]
pub extern "C" fn bftree_bn_db_open(path: *const c_char, make: bool, wal: bool, cache: u64, out_db: *mut *mut c_void) -> c_int {
    if path.is_null() || out_db.is_null() {
        return -EINVAL;
    }
    let cstr = unsafe { CStr::from_ptr(path) };
    let path = match cstr.to_str() {
        Ok(s) => s,
        Err(_) => return -EINVAL,
    };
    if make {
        match std::fs::remove_file(path) {
            Err(e) if e.kind() != ErrorKind::NotFound => return -EIO,
            _ => (),
        }
    }
    let mut config = Config::new(path, cache as usize);
    if wal {
        let log = format!("{path}.wal");
        match std::fs::remove_file(&log) {
            Err(e) if e.kind() != ErrorKind::NotFound => return -EIO,
            _ => (),
        }
        let mut conf = WalConfig::new(log);
        conf.segment_size(WAL_SEGMENT);
        config.enable_write_ahead_log(Arc::new(conf));
    }
    let tree = match BfTree::new_from_snapshot(config, None) {
        Ok(t) => t,
        Err(_) => return -EINVAL,
    };
    unsafe {
        *out_db = Box::into_raw(Box::new(Db { tree, updated: AtomicBool::new(make) })) as *mut c_void;
    }
    0
}

/// Writes a snapshot if the tree was updated. Lookups and scans do not change the file. After many lookups a snapshot
/// takes minutes: bf-tree looks every cached page up in a linear list.
#[no_mangle]
pub extern "C" fn bftree_bn_db_close(db: *mut c_void) {
    if !db.is_null() {
        let db = unsafe { Box::from_raw(db as *mut Db) };
        if db.updated.load(Ordering::Relaxed) {
            db.tree.snapshot();
        }
    }
}

#[no_mangle]
pub extern "C" fn bftree_bn_get(db: *mut c_void, key: *const c_void, ksize: i32, val: *mut c_void, vsize: *mut i32) -> c_int {
    if db.is_null() || val.is_null() || vsize.is_null() {
        return -EINVAL;
    }
    let key = match as_slice(key, ksize) {
        Ok(k) => k,
        Err(e) => return e,
    };
    let out_cap = unsafe { *vsize };
    if out_cap < 0 {
        return -EINVAL;
    }
    let out = unsafe { slice::from_raw_parts_mut(val as *mut u8, out_cap as usize) };
    let db = unsafe { &*(db as *mut Db) };
    match db.tree.read(key, out) {
        LeafReadResult::Found(n) => {
            unsafe { *vsize = n as i32 };
            0
        }
        LeafReadResult::Deleted => -ENOENT,
        LeafReadResult::NotFound => -ENOENT,
        LeafReadResult::InvalidKey => -ENAMETOOLONG,
    }
}

/// Replaces an existing record.
#[no_mangle]
pub extern "C" fn bftree_bn_put(db: *mut c_void, key: *const c_void, ksize: i32, val: *const c_void, vsize: i32) -> c_int {
    if db.is_null() {
        return -EINVAL;
    }
    let key = match as_slice(key, ksize) {
        Ok(k) => k,
        Err(e) => return e,
    };
    let val = match as_slice(val, vsize) {
        Ok(v) => v,
        Err(e) => return e,
    };
    let db = unsafe { &*(db as *mut Db) };
    db.update();
    match db.tree.insert(key, val) {
        LeafInsertResult::Success => 0,
        LeafInsertResult::InvalidKV(msg) => {
            eprintln!("bf-tree: {msg}");
            -EINVAL
        }
    }
}

/// Succeeds even if there is no such key: bf-tree does not tell.
#[no_mangle]
pub extern "C" fn bftree_bn_del(db: *mut c_void, key: *const c_void, ksize: i32) -> c_int {
    if db.is_null() {
        return -EINVAL;
    }
    let key = match as_slice(key, ksize) {
        Ok(k) => k,
        Err(e) => return e,
    };
    let db = unsafe { &*(db as *mut Db) };
    db.update();
    db.tree.delete(key);
    0
}

/// Copies out up to `nr` records, in the ascending order from `key`: bf-tree has no descending scans. Returns the
/// number of records, or an error.
#[no_mangle]
pub extern "C" fn bftree_bn_scan(db: *mut c_void, key: *const c_void, ksize: i32, nr: i32) -> c_int {
    if db.is_null() || nr <= 0 {
        return -EINVAL;
    }
    let key = match as_slice(key, ksize) {
        Ok(k) => k,
        Err(e) => return e,
    };
    let db = unsafe { &*(db as *mut Db) };
    let mut scan = match db.tree.scan_with_count(key, nr as usize, ScanReturnField::KeyAndValue) {
        Ok(s) => s,
        Err(_) => return -EINVAL,
    };
    let mut rec = [0u8; RECORD_MAX];
    let mut done = 0;
    while let Some(len) = scan.next(&mut rec) {
        black_box((&rec, len));
        done += 1;
    }
    done
}
