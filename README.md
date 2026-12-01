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
requested with `-B`, and `card` is installed only with `-c`.

To build a debug version (this is the default, when no options are given):

    $ ./build -d

To build an optimised version:

    $ ./build -f

To enable a backend (repeat `-B` for multiple backends):

    $ ./build -d -B bftree -B rocksdb

To skip dependency installation (fast build):

    $ ./build -x -d

All these commands produce:

- `libt2.a`, `libt2.so` (`libt2.dylib` on Darwin): the library;
- `t2.pc`, `t2Config.cmake`, `t2ConfigVersion.cmake`: pkg-config and CMake
  package files;
- `ut`: a unit-test binary;
- `bn`: a benchmarking executable (and `t2.o`, the build of t2 that it uses).

Installation
------------

To build an optimised library and install it, with `t2.h` and the package files:

    $ ./build -f -i

Files go to `$DESTDIR$PREFIX` (`PREFIX` defaults to `/usr/local`), as root if
the directory is not writable:

    $DESTDIR$PREFIX/include/t2.h
    $DESTDIR$PREFIX/lib/libt2.a
    $DESTDIR$PREFIX/lib/libt2.so.1.0, libt2.so.1, libt2.so
    $DESTDIR$PREFIX/lib/pkgconfig/t2.pc
    $DESTDIR$PREFIX/lib/cmake/t2/t2Config.cmake, t2ConfigVersion.cmake

The library is compiled with `-march=native`: it runs only on processors that
support the instructions of the build machine.

To build an application with pkg-config:

    $ cc app.c $(pkg-config --cflags --libs t2)

With CMake:

    find_package(t2 1.0 REQUIRED)
    target_link_libraries(app t2::t2)        # Or t2::t2_static.

Unless `t2_conf.storage` is set, `t2_init_with()` keeps trees in files named
by `t2_param.file_storage_path` (`./pages/p` by default), with suffixes
`.000`, `.001`, etc.

To enable the experimental `bf-tree` benchmark backend in `bn`, build with:

    $ ./build -d -B

The build script will clone `https://github.com/microsoft/bf-tree.git`, build
the local `bftree-bn-adapter` crate against that source via `cargo`, and copy
the resulting shared library (`libbftree_bn.so` or `libbftree_bn.dylib`) into
the repository root. If adapter build fails, `bn` is still built and you can
point to an externally-built adapter by setting `BFTREE_BN_LIB`.

At runtime `bn -k bftree` dynamically loads this shared library (or the path
from `BFTREE_BN_LIB`).

Benchmarks
----------

The plots below are made by `./benchmarks` script, which runs a "typical" set of
workloads against t2 and rocksdb (additionally C++ `std::map` is used in some
cases). Warning: the script takes a lot of time (a few hours) to complete, in
part because it, by default, it repeats each experiment 5 times (see `nr` variable).

Configuration:

    16-core i7-12650H, 32GB memory, Kingston 501b ssd

Insert 50M records:

![insert 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/insert-50M.png?raw=true)

Each record has a random key of between 8 and 16 bytes, a random value between
10 and 20 bytes. 100 threads inserting records, 500K records per thread. The graph
plots the progress.

Now that the key-value store is populated, benchmark lookups at various concurrency levels:

![lookup 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/lookup-50M.png?raw=true)

Next, iterate over the keys: create 50K cursors, each doing 1000 iterations
(50M iterations total with varying concurrency levels).

![iterate over 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/iterations-50M.png?raw=true)

Delete the records:

![delete 50M records](https://github.com/nikitadanilov/t2/blob/master/doc/images/deletes-50M.png?raw=true)

Insertion of random and sequential keys in a freshly re-initialised key-value store:

![insert random keys](https://github.com/nikitadanilov/t2/blob/master/doc/images/insert-rnd.png?raw=true)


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
