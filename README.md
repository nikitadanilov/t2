Overview
--------

t2 is a local key-value store library based on B-trees. An interface is
provided to create trees and then to insert a key-value record, delete the
record with a given key, look up the record with a given key and iterate through
the records. B-trees can be stored in a file or on a block
device. Write-ahead-logging is used to guarantee atomicity of individual tree
operations (insertions and deletions).

Fast lookup path is fully lockless (as a matter of fact, it does not use any
atomic instructions) and scales as concurrency levels increase. In general t2
performance compares favourably to rocksdb, lmdb and `std::map`.

Build
-----

[build](https://github.com/nikitadanilov/t2/blob/master/build) script manages build process.

The script installs dependencies lazily by default: core t2 dependencies are
always installed, backend dependencies are installed only when a backend is
requested with `-B`, and `card` is installed only with `-c`. Dependencies can be
installed on Ubuntu and on macos (with Homebrew). On other systems install them
manually and use `-x`, see below.

To build a debug version, with assertions and counters and without optimisation
(this is the default, when no options are given):

    $ ./build -d

To build an optimised version:

    $ ./build -f

To skip dependency installation (fast build):

    $ ./build -x -d

All these commands produce:

- `libt2.a`, `libt2.so` (`libt2.dylib` on Darwin): the library;
- `libt2-dl.so` (Linux only): a version of the shared library for `dlopen()`, see
  [Installation](#installation);
- `t2.pc`, `t2Config.cmake`, `t2ConfigVersion.cmake`: pkg-config and CMake
  package files;
- `ut`: a unit-test binary;
- `bn`: a benchmarking executable (and `t2.o`, the build of t2 that it uses).

Other options:

- `-u`: run all unit tests after the build;
- `-b`: run a short benchmark after the build;
- `-g`: build with coverage (gcov), run all unit tests and report coverage in
  `coverage/`;
- `-R`: report coverage from the existing data and exit;
- `-y`: build YCSB and its binding, see [YCSB](#ycsb);
- `-A`: build with the address sanitiser;
- `-D SYM`: define a preprocessor symbol;
- `-o OPTION`: set one of `debug`, `nodebug`, `counters`, `nocounters`, `opt`,
  `noopt` and `profile` separately. `-d` is `debug counters noopt profile`, `-f`
  is `nodebug nocounters opt`.

Warning: `-u`, `-b` and `-g` delete and re-create the `pages` and `log`
directories, and delete `testdb`, in the current directory.

The compilers are taken from `CC` and `CXX` (`cc` and `c++` by default). `CFLAGS`
and `LDFLAGS` are added to the flags that the script uses.

Backends
--------

`bn` can run the same workloads against other key-value stores: `bftree`,
`rocksdb`, `leveldb`, `lmdb` and `map` (C++ `std::map`). To enable a backend (repeat `-B` for
multiple backends):

    $ ./build -d -B bftree -B rocksdb

For the experimental `bftree` backend, the build script clones
`https://github.com/microsoft/bf-tree.git` into `bf-tree-src`, checks a fixed
revision out, applies `bftree-bn-adapter/bf-tree.patch`, builds the local
`bftree-bn-adapter` crate against that source and copies the resulting shared library (`libbftree_bn.so` or
`libbftree_bn.dylib`) into the repository root. This needs `cargo`, which the
script does not install. If the adapter build fails, `bn` is still built and an
existing adapter library is kept.

At runtime `bn -k bftree` loads the adapter dynamically. On Linux it is found next
to `bn`. To use an adapter from another place, set `BFTREE_BN_LIB` to its path. On
Darwin this is always necessary, because `bn` looks for `libbftree_bn.so` by
default:

    $ BFTREE_BN_LIB=./libbftree_bn.dylib ./bn -k bftree ...

With `-T`, `bn` enables logging in the backends that have it. `rocksdb` and
`leveldb` write the log without syncing it. An update of `bftree` additionally
waits, up to a millisecond, until its log record is written, so updates are slow
with few threads. `leveldb` always logs, `lmdb` and `map` never do.

YCSB
----

`ycsb/` is a binding for [YCSB](https://github.com/brianfrankcooper/YCSB). To
install Java and Maven, clone a fixed revision of YCSB into `ycsb-src`, build its
core and the binding:

    $ ./build -f -y

With `-x`, only the binding is built, `ycsb-src` has to be there already. With
`-u`, the binding is tested after the unit tests. To test it separately, use
`./ycsb/ycsb test`.

To load the records of a workload and to run it (other options are those of YCSB):

    $ ./ycsb/ycsb load -P ycsb-src/workloads/workloada -p recordcount=1000000 -threads 16
    $ ./ycsb/ycsb run  -P ycsb-src/workloads/workloada -p recordcount=1000000 -p operationcount=1000000 -threads 16

Java is taken from `JAVA_HOME`, its options from `JAVA_OPTS`. Properties of the
binding:

- `t2.dir` (`t2-ycsb-data`): the directory of the store. It is created, if
  necessary. To start afresh, delete it;
- `t2.cacheshift` (22): the cache takes at most `512 << cacheshift` bytes;
- `t2.leafshift` (12), `t2.twigshift`, `t2.internalshift` (14): binary logarithms of
  node sizes. They matter only when the store is created. A record that takes
  more than about 0.6 of a leaf has its value in a node of its own. Other records,
  including the default ones of 1KB, are stored in the leaves, and a large value can
  be split between two neighbouring leaves. Larger leaves make scans faster, but
  loading and updates slower;
- `t2.wal` (`true`): use the write-ahead log. An existing store keeps the setting that
  it was created with, and does not open with the other one;
- `t2.sync` (`false`): an update waits until its log record is on the storage;
- `t2.buffer` (1048576): the size of the buffer of each thread. A record has to
  fit in it.

t2 cannot overwrite a record, so an update reads the record, deletes it and
inserts the new version. These are 3 tree operations, and the last 2 are logged
separately: a crash between them loses the record. Updates of the same key are
serialised by the binding, and a read that does not find a key repeats the lookup
under the same lock. A scan can miss a record that is being updated.

To compare t2 with rocksdb on Linux, build the same binding for rocksdb and run the
comparison. It repeats loading and workloads A to F 3 times, takes over an hour, and
uses `sudo` to drop the page cache before each load:

    $ ./build -f -y -B rocksdb
    $ ./ycsb/compare

The Java code, the format of records and the locks are common to both stores. The
properties above, except for the sizes of nodes, have the same meaning for rocksdb.
To run a single workload against it, use `YCSB_KV=rocksdb ./ycsb/ycsb ...`.
Parameters of the comparison are environment variables, see `ycsb/compare`.

Results for 10M records of 1KB, 16 threads and the default 4KB leaves, in operations
per second:

                                    4GB cache              16GB cache
                                  t2     rocksdb         t2     rocksdb
    load                      59,415      76,621     81,011      68,405
    A: 50% read, 50% update  169,395      36,242    434,640      30,128
    B: 95% read, 5% update   775,078     518,248  1,266,076     578,081
    C: read only           1,178,935     972,198  1,549,971   1,119,774
    D: read latest           669,164     615,588    774,455     602,317
    E: short scans            39,316      48,650     65,084      56,562
    F: read-modify-write     145,569     131,335    400,756     118,368

These are medians of 3 runs of a minute per workload, on an Intel i7-12650H with 64GB of
memory and an NVMe SSD, with rocksdb 9.1. Both stores write the log without syncing it.
The records mostly fit in the page cache.

The time to close the store is not included. t2 writes all modified nodes when it is
closed: this takes up to 35 seconds with the 4GB cache and up to 65 seconds with the
16GB one, against less than 5 seconds for rocksdb. `ycsb/compare` prints the rates both
with and without this time, except for the load, where it is always included.

Installation
------------

To build an optimised library and install it, with `t2.h` and the package files:

    $ ./build -f -i

Files go to `$DESTDIR$PREFIX` (`PREFIX` defaults to `/usr/local`), as root if
the directory is not writable:

    $DESTDIR$PREFIX/include/t2.h
    $DESTDIR$PREFIX/lib/libt2.a
    $DESTDIR$PREFIX/lib/libt2.so.1.0, libt2.so.1, libt2.so
    $DESTDIR$PREFIX/lib/libt2-dl.so.1.0, libt2-dl.so.1, libt2-dl.so
    $DESTDIR$PREFIX/lib/pkgconfig/t2.pc
    $DESTDIR$PREFIX/lib/cmake/t2/t2Config.cmake, t2ConfigVersion.cmake

On Darwin the shared library is `libt2.1.0.dylib`, `libt2.1.dylib`,
`libt2.dylib`, and there is no `libt2-dl`.

The library is compiled with `-march=native`: it runs only on processors that
support the instructions of the build machine.

To build an application with pkg-config:

    $ cc app.c $(pkg-config --cflags --libs t2)

With CMake:

    find_package(t2 1.0 REQUIRED)
    target_link_libraries(app t2::t2)        # Or t2::t2_static.

On Linux, link applications with `libt2.so`, but load `libt2-dl.so` with
`dlopen()`. `libt2.so` uses the faster initial-exec model of thread-local storage,
and `dlopen()` of such a library can fail with "cannot allocate memory in static
TLS block".

Unless `t2_conf.storage` is set, `t2_init_with()` keeps trees in files named
by `t2_param.file_storage_path` (`./pages/p` by default), with suffixes
`.000`, `.001`, etc.

Benchmarks
----------

The plots below are made by `./benchmarks` script, which runs a "typical" set of
workloads against t2, rocksdb, leveldb and bf-tree (additionally C++ `std::map` is
used in some cases), with `-T`. Warning: the script takes a lot of time (a few hours) to complete, in
part because, by default, it repeats each experiment 3 times (see `nr` variable).

Configuration:

    16-thread i7-12650H, 64GB memory, Kingston OM8PGP41024Q ssd

Insert 50M records:

![insert 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/insert-50M.png?raw=true)

Each record has a random key of between 8 and 16 bytes, a random value between
10 and 20 bytes. 100 threads inserting records, 500K records per thread. The graph
plots the progress.

Now that the key-value store is populated, benchmark lookups at various concurrency levels:

![lookup 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/lookup-50M.png?raw=true)

Next, iterate over the keys: create 50K cursors, each doing 1000 iterations
(50M iterations total with varying concurrency levels). The page cache is dropped
before each run, so with few threads this mostly measures reads from the storage.

![iterate over 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/iterations-50M.png?raw=true)

Delete 10M records from a freshly populated store:

![delete 10M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/deletes-10M.png?raw=true)

Insertion of random keys in a freshly re-initialised key-value store:

![insert random keys](https://github.com/nikitadanilov/t2/blob/master/doc/images/insert-rnd.png?raw=true)

The remaining plots are from October 2024, `./benchmarks` no longer makes them.
Insertion of sequential keys:

![insert sequential keys](https://github.com/nikitadanilov/t2/blob/master/doc/images/insert-seq.png?raw=true)

Dependence of insertion rate on record size:

![insert sequential keys](https://github.com/nikitadanilov/t2/blob/master/doc/images/insert-varsize.png?raw=true)

Transportability
----------------

All tests are done on Ubuntu, any Linux version should be all right. t2 compiles
on macos (Darwin) too.

Limitations
-----------

- Only C bindings exist.

- The implementation of transactions supports integration with an external
  trasnaction engine, so that t2 can be used as a part of large system (_e.g._,
  as a meta-data store in a file-system server), but this has never been tried
  and will most likely require some additional coding.
  
- Darwin port is slow.
