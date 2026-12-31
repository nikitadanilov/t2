/* -*- C -*- */

/* Copyright 2023--2026 Nikita Danilov <danilov@gmail.com> */
/* See https://github.com/nikitadanilov/t2/blob/master/LICENCE for licencing information. */

/*
 * JNI part of the YCSB binding, see T2Client.java.
 *
 * Each client has a direct buffer, shared with Java. The key of an operation is at the start of the buffer, the value (in
 * and out) is at KEY_MAX. scan() fills the buffer from the start. Functions return negated errno values on failure.
 */

#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <jni.h>
#include "t2.h"

#define JFUN(type, name) JNIEXPORT type JNICALL Java_site_ycsb_db_t2_T2Client_ ## name
#define COF(ptr, type, member) ((type *)((char *)(ptr) - offsetof(type, member)))

enum {
        KEY_MAX  = 1024, /* As in T2Client.java. */
        HEAD_LEN = 8,    /* Two lengths, see scan(). */
        DREF_MAX = 16    /* What a leaf has instead of a large value. */
};

enum { LEAF, TWIG, INTERNAL, NTYPE_NR };

struct store {
        struct t2           *mod;
        struct t2_tree      *tree;
        struct t2_tree_type  ttype;
        struct t2_node_type *ntype[NTYPE_NR];
        int                  shift[NTYPE_NR];
        bool                 wal;
        bool                 sync;
        char                *pages; /* t2 keeps pointers to the names. */
        char                *log;
};

struct client {
        struct store        *store;
        struct t2_tx        *tx;
        char                *buf;
        int32_t              size;
        struct t2_cursor     cursor;
        struct t2_cursor_op  cop;
        int32_t              round;
        int32_t              left;       /* Records still to return. */
        int32_t              used;       /* Bytes in the buffer. */
        int32_t              left_start; /* The same at the start of t2_cursor_next(). */
        int32_t              used_start;
        bool                 full;
        char                 cur[KEY_MAX];
        char                 scr[KEY_MAX];
};

static struct store *only; /* t2_tree_type::ntype() has no way to find the store. T2Client opens one at a time. */

static struct t2_node_type *ntype(struct t2_tree *t, int level) {
        return only->ntype[level == 0 ? LEAF : level == 1 ? TWIG : INTERNAL];
}

static void store_free(struct store *s) {
        for (int i = 0; i < NTYPE_NR; ++i) {
                if (s->ntype[i] != NULL) {
                        t2_node_type_fini(s->ntype[i]);
                }
        }
        only = NULL;
        free(s->pages);
        free(s->log);
        free(s);
}

static char *path(const char *dir, const char *name) {
        char *result = malloc(strlen(dir) + strlen(name) + 2);
        if (result != NULL) {
                sprintf(result, "%s/%s", dir, name);
        }
        return result;
}

static int tree_make(struct store *s) {
        struct t2_tx *tx     = NULL;
        int           result = 0;
        if (s->wal) {
                tx = t2_tx_make(s->mod);
                if (tx == NULL) {
                        return -ENOMEM;
                }
                result = t2_tx_open(s->mod, tx);
        }
        if (result == 0) {
                s->tree = t2_tree_create(&s->ttype, tx);
                result = t2_is_err(s->tree) ? t2_errcode(s->tree) : 0;
                if (tx != NULL) {
                        t2_tx_close(s->mod, tx);
                }
        }
        if (tx != NULL) {
                t2_tx_done(s->mod, tx);
        }
        return result;
}

/* Creates a store, if id is 0, otherwise opens the existing one. */
JFUN(jlong, open)(JNIEnv *env, jclass class, jstring jdir, jint id, jint leaf, jint twig, jint internal, jint cshift,
                  jboolean wal, jboolean sync) {
        static const char *name[NTYPE_NR] = { [LEAF] = "ycsb-leaf", [TWIG] = "ycsb-twig", [INTERNAL] = "ycsb-internal" };
        struct sigaction   segv;
        const char        *dir;
        int                result = 0;
        struct store      *s = calloc(1, sizeof *s);
        if (s == NULL) {
                return -ENOMEM;
        }
        dir = (*env)->GetStringUTFChars(env, jdir, NULL);
        if (dir == NULL) {
                free(s);
                return -ENOMEM;
        }
        s->pages = path(dir, "p");
        s->log   = path(dir, "log");
        (*env)->ReleaseStringUTFChars(env, jdir, dir);
        s->wal   = wal;
        s->sync  = sync;
        s->shift[LEAF]     = leaf;
        s->shift[TWIG]     = twig;
        s->shift[INTERNAL] = internal;
        s->ttype = (struct t2_tree_type) { .id = 1, .name = "ycsb", .ntype = &ntype };
        only = s;
        for (int i = 0; i < NTYPE_NR; ++i) {
                s->ntype[i] = t2_node_type_init(i, name[i], s->shift[i], 0);
                if (s->ntype[i] == NULL) {
                        result = -ENOMEM;
                }
        }
        if (result != 0 || s->pages == NULL || s->log == NULL) {
                store_free(s);
                return -ENOMEM;
        }
        /*
         * t2 replaces the handler of SIGSEGV to print the stack before it aborts, but the JVM needs the signal for null
         * checks and safepoints. t2_fini() restores the handler that t2_init() has found: the same one.
         */
        sigaction(SIGSEGV, NULL, &segv);
        s->mod = t2_init_with(0, &(struct t2_param) {
                .conf = {
                        .cshift = cshift,
                        .ttypes = (struct t2_tree_type *[]) { &s->ttype, NULL },
                        .ntypes = (struct t2_node_type *[]) { s->ntype[LEAF], s->ntype[TWIG], s->ntype[INTERNAL], NULL },
                        .make   = id == 0
                },
                .file_storage_path = s->pages,
                .no_te             = !wal,
                .te_type           = wal ? "wal" : NULL,
                .wal_logname       = wal ? s->log : NULL
        });
        sigaction(SIGSEGV, &segv, NULL);
        if (t2_is_err(s->mod)) {
                result = t2_errcode(s->mod);
                store_free(s);
                return result;
        }
        if (id == 0) {
                result = tree_make(s);
        } else {
                s->tree = t2_tree_open(&s->ttype, id);
                result = t2_is_err(s->tree) ? t2_errcode(s->tree) : 0;
        }
        if (result != 0) {
                t2_fini(s->mod);
                store_free(s);
                return result;
        }
        t2_thread_degister(s->mod); /* t2_init() registers the thread, but attach() is called for each of them. */
        return (jlong)(intptr_t)s;
}

JFUN(jint, treeId)(JNIEnv *env, jclass class, jlong store) {
        return t2_tree_id(((struct store *)(intptr_t)store)->tree);
}

JFUN(void, close)(JNIEnv *env, jclass class, jlong store) {
        struct store *s = (void *)(intptr_t)store;
        t2_thread_register(s->mod, NULL); /* t2_fini() de-registers it. */
        t2_tree_close(s->tree);
        t2_fini(s->mod);
        store_free(s);
}

static int next(struct t2_cursor *cursor, const struct t2_rec *rec, int32_t round, int32_t idx) {
        struct client *c    = COF(cursor, struct client, cursor);
        int32_t        klen = rec->key->len;
        int32_t        vlen = rec->val->len;
        char          *out;
        if (round != c->round) { /* The earlier round of this t2_cursor_next() is discarded. */
                c->round = round;
                c->left  = c->left_start;
                c->used  = c->used_start;
                c->full  = false;
        }
        if ((int64_t)c->used + HEAD_LEN + klen + vlen > c->size) {
                c->full = true;
                return 0;
        }
        out = c->buf + c->used;
        memcpy(out, &klen, sizeof klen);
        memcpy(out + sizeof klen, &vlen, sizeof vlen);
        out += HEAD_LEN;
        memcpy(out, rec->key->addr, klen);
        memcpy(out + klen, rec->val->addr, vlen);
        c->used += HEAD_LEN + klen + vlen;
        return --c->left > 0 ? +1 : 0;
}

/* Called by each client thread, before other operations. */
JFUN(jlong, attach)(JNIEnv *env, jclass class, jlong store, jobject buf) {
        struct store  *s = (void *)(intptr_t)store;
        struct client *c = calloc(1, sizeof *c);
        if (c == NULL) {
                return -ENOMEM;
        }
        c->store = s;
        c->buf   = (*env)->GetDirectBufferAddress(env, buf);
        c->size  = (*env)->GetDirectBufferCapacity(env, buf);
        if (c->buf == NULL || c->size <= KEY_MAX) {
                free(c);
                return -EINVAL;
        }
        if (s->wal) {
                c->tx = t2_tx_make(s->mod);
                if (c->tx == NULL) {
                        free(c);
                        return -ENOMEM;
                }
        }
        c->cop.next = &next;
        c->cursor = (struct t2_cursor) {
                .dir    = T2_MORE,
                .curkey = { .addr = c->cur, .len = sizeof c->cur },
                .scr    = { .addr = c->scr, .len = sizeof c->scr },
                .tree   = s->tree,
                .op     = &c->cop
        };
        t2_thread_register(s->mod, NULL);
        return (jlong)(intptr_t)c;
}

JFUN(void, detach)(JNIEnv *env, jclass class, jlong client) {
        struct client *c = (void *)(intptr_t)client;
        if (c->tx != NULL) {
                t2_tx_done(c->store->mod, c->tx);
        }
        t2_thread_degister(c->store->mod);
        free(c);
}

/* An optimised t2 does not check keys. */
static bool key_is_valid(const struct client *c, int32_t klen) {
        for (int i = 0; i < NTYPE_NR; ++i) {
                if (4 * (klen + DREF_MAX) >= 1 << c->store->shift[i]) {
                        return false;
                }
        }
        return 0 < klen && klen < KEY_MAX;
}

/* t2 calls this again, if it discards the attempt: the last call counts. */
static void got(struct t2_buf *val, void *arg) {
        struct client *c = arg;
        c->used = val->len;
        if (0 <= val->len && val->len <= c->size - KEY_MAX) {
                memcpy(c->buf + KEY_MAX, val->addr, val->len);
        }
}

/* Returns the length of the value. t2_lookup() does not report it without a call-back. */
JFUN(jint, get)(JNIEnv *env, jclass class, jlong client, jint klen) {
        struct client *c = (void *)(intptr_t)client;
        struct t2_buf  key = { .addr = c->buf, .len = klen };
        struct t2_buf  scr = { .addr = c->scr, .len = klen };
        struct t2_buf  val = {};
        int            result;
        if (!key_is_valid(c, klen)) {
                return -EINVAL;
        }
        result = t2_lookup(c->store->tree, &(struct t2_rec) { .key = &key, .val = &val, .vcb = &got, .arg = c, .scr = &scr });
        return result != 0 ? result : c->used <= c->size - KEY_MAX ? c->used : -ENAMETOOLONG;
}

static int insert(struct client *c, int32_t klen, int32_t vlen) {
        struct store *s = c->store;
        int           result = s->wal ? t2_tx_open(s->mod, c->tx) : 0;
        if (result == 0) {
                result = t2_insert_ptr(s->tree, c->buf, c->scr, klen, c->buf + KEY_MAX, vlen, c->tx);
                if (s->wal) {
                        t2_tx_close(s->mod, c->tx);
                }
        }
        return result;
}

static int delete(struct client *c, int32_t klen) {
        struct store *s = c->store;
        int           result = s->wal ? t2_tx_open(s->mod, c->tx) : 0;
        if (result == 0) {
                result = t2_delete_ptr(s->tree, c->buf, c->scr, klen, c->tx);
                if (s->wal) {
                        t2_tx_close(s->mod, c->tx);
                }
        }
        return result;
}

static int stable(struct client *c, int result) {
        if (result == 0 && c->store->wal && c->store->sync) {
                result = t2_tx_wait(c->store->mod, c->tx, true);
        }
        return result;
}

/*
 * t2 has no operation that overwrites a record: delete the old one and insert the new one. The caller excludes other
 * updates of the key.
 *
 * exists: the caller knows that there is an old record. This saves an insertion that fails, except when the value is so
 * large that t2 can reject it: find this out before the old record is deleted.
 */
JFUN(jint, put)(JNIEnv *env, jclass class, jlong client, jint klen, jint vlen, jboolean exists) {
        struct client *c = (void *)(intptr_t)client;
        int            result = -EEXIST;
        if (!key_is_valid(c, klen) || vlen < 0 || vlen > c->size - KEY_MAX) {
                return -EINVAL;
        }
        if (!exists || 4ll * (klen + (int64_t)vlen) >= 1ll << c->store->shift[LEAF]) {
                result = insert(c, klen, vlen);
        }
        if (result == -EEXIST) {
                result = delete(c, klen);
                if (result == 0 || result == -ENOENT) {
                        result = insert(c, klen, vlen);
                }
        }
        return stable(c, result);
}

JFUN(jint, remove)(JNIEnv *env, jclass class, jlong client, jint klen) {
        struct client *c = (void *)(intptr_t)client;
        return key_is_valid(c, klen) ? stable(c, delete(c, klen)) : -EINVAL;
}

/*
 * Stores at most nr records, starting with the first one not less than the key, as (key length, value length, key,
 * value). Returns their number, plus 1 << 32 if there was no room for the next one.
 */
JFUN(jlong, scan)(JNIEnv *env, jclass class, jlong client, jint klen, jint nr) {
        struct client *c = (void *)(intptr_t)client;
        struct t2_buf  key = { .addr = c->buf, .len = klen };
        int            result;
        if (!key_is_valid(c, klen) || nr <= 0) {
                return -EINVAL;
        }
        c->left = nr;
        c->used = 0;
        c->full = false;
        result = t2_cursor_init(&c->cursor, &key); /* Copies the key. */
        if (result == 0) {
                do {
                        c->left_start = c->left;
                        c->used_start = c->used;
                        c->round      = 0;
                        result = t2_cursor_next(&c->cursor);
                } while (result > 0);
                t2_cursor_fini(&c->cursor);
        }
        return result < 0 ? result : (nr - c->left) | (jlong)c->full << 32;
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
