/* Copyright 2023--2026 Nikita Danilov <danilov@gmail.com> */
/* See https://github.com/nikitadanilov/t2/blob/master/LICENCE for licencing information. */

/*
 * The native methods of T2Client.java on top of rocksdb, to compare it with t2: everything above, including the format of
 * records and the locks, is the same. See t2-ycsb.c for the description of the methods.
 */

#include <errno.h>
#include <jni.h>
#include <rocksdb/c.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define JFUN(type, name) JNIEXPORT type JNICALL Java_site_ycsb_db_t2_T2Client_ ## name

enum {
        KEY_MAX    = 1024, /* As in T2Client.java. */
        HEAD_LEN   = 2 * sizeof(int32_t),
        BLOOM_BITS = 10,
        THREADS    = 16
};

struct store {
        rocksdb_t              *db;
        rocksdb_writeoptions_t *wo;
        rocksdb_readoptions_t  *ro;
};

struct client {
        struct store *store;
        char         *buf;
        int64_t       size;
};

static int check(char *err) {
        if (err != NULL) {
                fprintf(stderr, "rocksdb: %s\n", err);
                rocksdb_free(err);
                return -EIO;
        }
        return 0;
}

static bool key_is_valid(int32_t klen) {
        return 0 < klen && klen < KEY_MAX;
}

/* Settings are as in bn.c, except for the number of threads. */
JFUN(jlong, open)(JNIEnv *env, jclass class, jstring jdir, jint id, jint leaf, jint twig, jint internal, jint cshift,
                  jboolean wal, jboolean sync) {
        rocksdb_options_t                   *opts;
        rocksdb_block_based_table_options_t *table;
        rocksdb_cache_t                     *cache;
        char                                *err = NULL;
        const char                          *dir;
        struct store                        *s = calloc(1, sizeof *s);
        if (s == NULL) {
                return -ENOMEM;
        }
        dir = (*env)->GetStringUTFChars(env, jdir, NULL);
        if (dir == NULL) {
                free(s);
                return -ENOMEM;
        }
        opts  = rocksdb_options_create();
        table = rocksdb_block_based_options_create();
        cache = rocksdb_cache_create_lru(512ull << cshift);
        rocksdb_options_set_create_if_missing(opts, 1);
        rocksdb_options_set_manual_wal_flush(opts, 1);
        rocksdb_options_set_compression(opts, rocksdb_snappy_compression);
        rocksdb_options_increase_parallelism(opts, THREADS);
        rocksdb_block_based_options_set_block_cache(table, cache);
        rocksdb_block_based_options_set_filter_policy(table, rocksdb_filterpolicy_create_bloom_full(BLOOM_BITS));
        rocksdb_options_set_block_based_table_factory(opts, table);
        s->db = rocksdb_open(opts, dir, &err);
        rocksdb_cache_destroy(cache);
        rocksdb_block_based_options_destroy(table);
        rocksdb_options_destroy(opts);
        (*env)->ReleaseStringUTFChars(env, jdir, dir);
        if (check(err) != 0) {
                free(s);
                return -EIO;
        }
        s->wo = rocksdb_writeoptions_create();
        s->ro = rocksdb_readoptions_create();
        rocksdb_writeoptions_disable_WAL(s->wo, !wal);
        rocksdb_writeoptions_set_sync(s->wo, sync);
        return (jlong)(intptr_t)s;
}

JFUN(jint, treeId)(JNIEnv *env, jclass class, jlong store) {
        return 1;
}

JFUN(void, close)(JNIEnv *env, jclass class, jlong store) {
        struct store *s = (void *)(intptr_t)store;
        rocksdb_writeoptions_destroy(s->wo);
        rocksdb_readoptions_destroy(s->ro);
        rocksdb_close(s->db);
        free(s);
}

JFUN(jlong, attach)(JNIEnv *env, jclass class, jlong store, jobject buf) {
        struct client *c = calloc(1, sizeof *c);
        if (c == NULL) {
                return -ENOMEM;
        }
        c->store = (void *)(intptr_t)store;
        c->buf   = (*env)->GetDirectBufferAddress(env, buf);
        c->size  = (*env)->GetDirectBufferCapacity(env, buf);
        if (c->buf == NULL || c->size <= KEY_MAX) {
                free(c);
                return -EINVAL;
        }
        return (jlong)(intptr_t)c;
}

JFUN(void, detach)(JNIEnv *env, jclass class, jlong client) {
        free((void *)(intptr_t)client);
}

JFUN(jint, get)(JNIEnv *env, jclass class, jlong client, jint klen) {
        struct client           *c   = (void *)(intptr_t)client;
        char                    *err = NULL;
        size_t                   len = 0;
        rocksdb_pinnableslice_t *pin;
        int                      result;
        if (!key_is_valid(klen)) {
                return -EINVAL;
        }
        pin    = rocksdb_get_pinned(c->store->db, c->store->ro, c->buf, klen, &err);
        result = check(err);
        if (result == 0) {
                if (pin == NULL) {
                        result = -ENOENT;
                } else {
                        const char *val = rocksdb_pinnableslice_value(pin, &len);
                        if ((int64_t)len > c->size - KEY_MAX) {
                                result = -ENAMETOOLONG;
                        } else {
                                memcpy(c->buf + KEY_MAX, val, len);
                                result = len;
                        }
                }
        }
        rocksdb_pinnableslice_destroy(pin);
        return result;
}

JFUN(jint, put)(JNIEnv *env, jclass class, jlong client, jint klen, jint vlen, jboolean exists) {
        struct client *c   = (void *)(intptr_t)client;
        char          *err = NULL;
        if (!key_is_valid(klen) || vlen < 0 || vlen > c->size - KEY_MAX) {
                return -EINVAL;
        }
        rocksdb_put(c->store->db, c->store->wo, c->buf, klen, c->buf + KEY_MAX, vlen, &err);
        return check(err);
}

JFUN(jint, remove)(JNIEnv *env, jclass class, jlong client, jint klen) {
        struct client *c      = (void *)(intptr_t)client;
        char          *err    = NULL;
        int            result = Java_site_ycsb_db_t2_T2Client_get(env, class, client, klen); /* For -ENOENT. */
        if (result >= 0) {
                rocksdb_delete(c->store->db, c->store->wo, c->buf, klen, &err);
                result = check(err);
        }
        return result;
}

JFUN(jlong, scan)(JNIEnv *env, jclass class, jlong client, jint klen, jint nr) {
        struct client      *c    = (void *)(intptr_t)client;
        char               *err  = NULL;
        int64_t             used = 0;
        bool                full = false;
        int                 i    = 0;
        int                 result;
        rocksdb_iterator_t *it;
        if (!key_is_valid(klen) || nr <= 0) {
                return -EINVAL;
        }
        it = rocksdb_create_iterator(c->store->db, c->store->ro);
        for (rocksdb_iter_seek(it, c->buf, klen); i < nr && rocksdb_iter_valid(it); rocksdb_iter_next(it), ++i) {
                size_t      kl;
                size_t      vl;
                const char *key    = rocksdb_iter_key(it, &kl);
                const char *val    = rocksdb_iter_value(it, &vl);
                int32_t     len[2] = { kl, vl };
                if (used + HEAD_LEN + (int64_t)(kl + vl) > c->size) {
                        full = true;
                        break;
                }
                memcpy(c->buf + used, len, HEAD_LEN);
                memcpy(c->buf + used + HEAD_LEN, key, kl);
                memcpy(c->buf + used + HEAD_LEN + kl, val, vl);
                used += HEAD_LEN + kl + vl;
        }
        rocksdb_iter_get_error(it, &err);
        rocksdb_iter_destroy(it);
        result = check(err);
        return result != 0 ? result : i | (jlong)full << 32;
}

/*
 *  Local variables:
 *  c-indentation-style: "K&R"
 *  c-basic-offset: 8
 *  tab-width: 8
 *  scroll-step: 1
 *  indent-tabs-mode: nil
 *  End:
 */
