/* -*- C -*- */

/* Copyright 2023--2026 Nikita Danilov <danilov@gmail.com> */
/* See https://github.com/nikitadanilov/t2/blob/master/LICENCE for licencing information. */

#include <math.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#include <sys/cdefs.h>
#include <unistd.h>
#include <sys/time.h>

#include "bn.h"

#define COUNT(var, nr, ...)                             \
({                                                      \
        unsigned __nr = (nr);                           \
        unsigned var;                                   \
        unsigned count;                                 \
                                                        \
        for (count = var = 0; var < __nr; ++var) {      \
                if (__VA_ARGS__)                        \
                        ++count;                        \
        }                                               \
        count;                                          \
})

#define NOFAIL(expr)                                            \
({                                                              \
        int result = (expr);                                    \
        if (result != 0) {                                      \
                printf(#expr " failed with %i.\n", result);     \
                assert(false);                                  \
        }                                                       \
})

#define MAX(a, b)                               \
({                                              \
        typeof(a) __a = (a);                    \
        typeof(a) __b = (b);                    \
        __a > __b ? __a : __b;                  \
})

#define MIN(a, b)                               \
({                                              \
        typeof(a) __a = (a);                    \
        typeof(a) __b = (b);                    \
        __a < __b ? __a : __b;                  \
})

#define SET0(obj)                               \
({                                              \
        SASSERT(!IS_ARRAY(obj));                \
        memset((obj), 0, sizeof *(obj));        \
})

#define IS0(obj) FORALL(i, sizeof *(obj), ((char *)obj)[i] == 0)

#define SASSERT(cond) _Static_assert((cond), #cond)

#define SOF(x) ((int32_t)sizeof(x))
#define ARRAY_SIZE(a)                           \
({                                              \
        SASSERT(IS_ARRAY(a));                   \
        (int)(sizeof(a) / sizeof(a[0]));        \
})
#define IS_ARRAY(x) (!__builtin_types_compatible_p(typeof(&(x)[0]), typeof(x)))
#define IS_IN(idx, array)                               \
({                                                      \
        SASSERT(IS_ARRAY(array));                       \
        ((unsigned long)(idx)) < ARRAY_SIZE(array);     \
})
#define COF(ptr, type, member) ((type *)((char *)(ptr) - __builtin_offsetof(type, member)))

/*
 * Reduces ("aggregates") given expression over an interval.
 *
 * @see http://en.wikipedia.org/wiki/Fold_(higher-order_function)
 *
 * Example uses
 *
 * sum = REDUCE(i, ARRAY_SIZE(a), 0, + a[i]);
 * product = REDUCE(i, ARRAY_SIZE(b), 1, * b[i]);
 */
#define REDUCE(var, nr, init, exp)              \
({                                              \
        unsigned __nr = (nr);                   \
        unsigned var;                           \
        typeof(init) __accum = (init);          \
                                                \
        for (var = 0; var < __nr; ++var) {      \
                __accum = __accum exp;          \
        }                                       \
        __accum;                                \
})

extern struct t2_storage *bn_storage;
extern taddr_t bn_tree_root(const struct t2_tree *t);
extern uint64_t bn_file_free(struct t2_storage *storage);
extern void bn_file_free_set(struct t2_storage *storage, uint64_t free);
extern void bn_counters_fold(void);
extern void bn_counters_clear(void);
static struct kv kv[KVNR];
static enum kvtype kvt = T2;
struct t2 *mod = NULL;

static void *mem_alloc(size_t size) {
        void *out = malloc(size);
        assert(out != NULL);
        memset(out, 0, size);
        return out;
}

static void mem_free(void *ptr) {
        free(ptr);
}

static void mutex_lock(pthread_mutex_t *lock) {
        NOFAIL(pthread_mutex_lock(lock));
}

static void mutex_unlock(pthread_mutex_t *lock) {
        NOFAIL(pthread_mutex_unlock(lock));
}

static int blog_level = BRESULTS;
static void blog(int level, const char *fmt, ...) {
        if (level <= blog_level) {
                va_list args;
                va_start(args, fmt);
                vfprintf(stdout, fmt, args);
                va_end(args);
        }
}

static void logspan(const struct span *s) {
        blog(BDEBUG, "%s\n", total);
        for (const char *c = total; c < s->start; ++c) {
                blog(BDEBUG, " ");
        }
        blog(BDEBUG, "^");
        for (const char *c = s->start + 1; c < s->end; ++c) {
                blog(BDEBUG, ".");
        }
        blog(BDEBUG, "^\n");
}

static void bskip(struct span *s) {
        while (s->start < s->end && *s->start == ' ') {
                s->start++;
        }
}

static int span_nr(const struct span *s, char delim) {
        return COUNT(i, s->end - s->start, s->start[i] == delim) + 1;
}

static struct span *span_next(const struct span *super, char delim, struct span *sub) {
        logspan(super);
        if (sub->start == NULL) {
                sub->start = sub->end = super->start;
        } else {
                sub->start = ++sub->end; /* Skip delimiter. */
        }
        if (sub->start >= super->end) {
                return NULL;
        }
        while (sub->end < super->end && *sub->end != delim) {
                sub->end++;
        }
        bskip(sub);
        return sub;
}

static long long bnumber(struct span *s) {
        char *end;
        errno = 0;
        long n = strtoll(s->start, &end, 0);
        logspan(s);
        bskip(s);
        assert((n != 0 || errno == 0) && end <= s->end);
        s->start = end;
        return n;
}

static bool bstarts(struct span *s, const char *prefix) {
        int len = strlen(prefix);
        logspan(s);
        bskip(s);
        if (s->start + len <= s->end && strncmp(s->start, prefix, len) == 0) {
                s->start += len;
                return true;
        } else {
                return false;
        }
}

static void bspec_parse(struct bspec *sp, struct span *s) {
        struct span sub = {};
        logspan(s);
        if (bstarts(s, "rnd")) {
                sp->ord = RND;
        } else if (bstarts(s, "exi")) {
                sp->ord = EXI;
        } else if (bstarts(s, "seq")) {
                sp->ord = SEQ;
        } else if (bstarts(s, "rec")) {
                sp->ord = REC;
        } else {
                puts("Cannot parse spec.");
                assert(false);
        }
        if (span_nr(s, '-') != 2) {
                puts(s->start);
        }
        sp->min = bnumber(span_next(s, '-', &sub));
        sp->max = bnumber(span_next(s, '-', &sub));
        s->start = sub.end;
}

static void boption_parse(struct boption *o, const struct span *s) {
        struct span sub = {};
        struct span rest = *s;
        logspan(s);
        if (bstarts(&rest, "sleep$")) {
                o->opt = BSLEEP;
                o->delay = bnumber(&rest);
        } else if (bstarts(&rest, "lookup$")) {
                o->opt = BLOOKUP;
                bspec_parse(&o->key, span_next(&rest, '/', &sub));
                o->val.max = bnumber(span_next(&rest, '/', &sub));
        } else if (bstarts(&rest, "insert$")) {
                o->opt = BINSERT;
                bspec_parse(&o->key, span_next(&rest, '/', &sub));
                bspec_parse(&o->val, span_next(&rest, '/', &sub));
        } else if (bstarts(&rest, "delete$")) {
                o->opt = BDELETE;
                bspec_parse(&o->key, &rest);
        } else if (bstarts(&rest, "next$")) {
                o->opt = BNEXT;
                bspec_parse(&o->key, span_next(&rest, '/', &sub));
                o->iter = bnumber(span_next(&rest, '/', &sub));
        } else if (bstarts(&rest, "remount$")) {
                o->opt = BREMOUNT;
        } else {
                puts("Unknown option.");
                assert(false);
        }
        o->var.min = ~0ull;
}

static void bchoice_parse(struct bchoice *choice, const struct span *s) {
        struct span sub = {};
        logspan(s);
        choice->percent = bnumber(span_next(s, ':', &sub));
        boption_parse(&choice->option, span_next(s, ':', &sub));
        assert(span_next(s, ':', &sub) == NULL);
}

static void bthread_parse(struct bthread *th, const struct span *s) {
        int total = 0;
        struct span sub = {};
        struct span *cur;
        logspan(s);
        th->nr = span_nr(s, '|');
        th->choice = mem_alloc(th->nr * sizeof th->choice[0]);
        for (int i = 0; (cur = span_next(s, '|', &sub)) != NULL; i++) {
                bchoice_parse(&th->choice[i], cur);
                total += th->choice[i].percent;
        }
        assert(total == 100);
}

static void bgroup_parse(struct bgroup *g, const struct span *s) {
        struct span sub = {};
        logspan(s);
        g->nr = bnumber(span_next(s, '*', &sub));
        g->ops = bnumber(span_next(s, '*', &sub));
        bthread_parse(&g->thread, span_next(s, '*', &sub));
        g->thread.parent = g;
        assert(span_next(s, '*', &sub) == NULL);
}

static void bphase_parse(struct bphase *ph, const struct span *s) {
        struct span sub = {};
        struct span *cur;
        logspan(s);
        ph->nr = span_nr(s, '+');
        ph->group = mem_alloc(ph->nr * sizeof ph->group[0]);
        for (int i = 0; (cur = span_next(s, '+', &sub)) != NULL; i++) {
                ph->group[i].parent = ph;
                bgroup_parse(&ph->group[i], cur);
        }
}

static struct benchmark *bparse(const struct span *s) {
        struct benchmark *b = mem_alloc(sizeof *b);
        struct span sub = {};
        struct span *cur;
        logspan(s);
        b->nr = span_nr(s, ';');
        b->phase = mem_alloc(b->nr * sizeof b->phase[0]);
        for (int i = 0; (cur = span_next(s, ';', &sub)) != NULL; i++) {
                b->phase[i].parent = b;
                bphase_parse(&b->phase[i], cur);
        }
        return b;
}

static void bdone(struct benchmark *b) {
        for (int i = 0; i < b->nr; ++i) {
                struct bphase *ph = &b->phase[i];
                for (int j = 0; j < ph->nr; ++j) {
                        struct bgroup *g = &ph->group[j];
                        mem_free(g->thread.choice);
                        mem_free(g->thread.rt);
                }
                mem_free(ph->group);
        }
        mem_free(b->phase);
        mem_free(b);
}

static uint64_t brnd(uint64_t prev) {
        return (prev * 6364136223846793005ULL + 1442695040888963407ULL) >> 11;
}

static int bn_next(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        struct kvdata *d = COF(c, struct kvdata, u.t2.c);
        if (round != d->u.t2.round) { /* The earlier round of this t2_cursor_next() is discarded. */
                d->u.t2.iter  = d->u.t2.start;
                d->u.t2.round = round;
        }
        return --d->u.t2.iter > 0 ? +1 : 0;
}

static void binc(unsigned char *key, int len) {
        int i;
        for (i = len - 1; i >= 0 && key[i] == 0xff; --i) {
                ;
        }
        if (i >= 0) {
                key[i]++;
        }
        while (++i < len) {
                key[i] = 0;
        }
}

static void bfill(char *buf, int len, uint64_t seed) {
        for (int i = 0; i < len; ++i) {
                buf[i] = (seed = brnd(seed)) & 0xff;
        }
}

static int rnd_between(int lo, int hi, uint64_t seed) {
        return lo + brnd(seed) % (hi - lo + 1);
}

struct rec {
        uint64_t h;
};

static uint64_t hash(uint64_t x) {
        x = (~x) + (x << 21);
        x = x ^ (x >> 24);
        x = (x + (x << 3)) + (x << 8);
        x = x ^ (x >> 14);
        x = (x + (x << 2)) + (x << 4);
        x = x ^ (x >> 28);
        x = x + (x << 31);
        return x;
}

static int32_t makerec(struct rec *rec, uint64_t idx, int min, int max) {
        assert(min >= SOF(*rec));
        memset(rec, 0, max);
        rec->h   = hash(6 + (idx << 17));
        return min + rec->h % (max - min + 1);
}

static int32_t bufgen(void *key, uint64_t seed0, int max, int *rndmax, int delta, struct bspec *sp, struct bphase *ph) {
        uint64_t seed = seed0 + max + delta;
        int len = 0;
        switch (sp->ord) {
        case EXI:
                seed = rnd_between(seed0, seed0 + *rndmax, seed) + delta;
                len = rnd_between(sp->min, sp->max, seed);
                bfill(key, len, seed);
                break;
        case RND:
                seed = seed0 + (*rndmax)++ + delta;
                len = rnd_between(sp->min, sp->max, seed);
                bfill(key, len, seed);
                break;
        case SEQ:
                len = rnd_between(sp->min, sp->max, seed);
                binc(key, len);
                break;
        case REC:
                len = makerec(key, ph->seq++, sp->min, sp->max);
        }
        return len;
}

static uint64_t now(void) {
        struct timespec t;
        NOFAIL(clock_gettime(CLOCK_MONOTONIC, &t));
        return t.tv_sec * 1000000ULL + t.tv_nsec / 1000;
}

static void var_fold(struct bphase *ph, struct bthread *bt, struct bvar *var, uint64_t (*rc)[ENR]) {
        mutex_lock(&ph->lock);
        for (int i = 0; i < bt->nr; ++i) {
                struct bvar *v = &bt->choice[i].option.var;
                v->nr  += var[i].nr;
                v->sum += var[i].sum;
                v->ssq += var[i].ssq;
                v->min  = MIN(v->min, var[i].min);
                v->max  = MAX(v->max, var[i].max);
                SET0(&var[i]);
                for (int j = 0; j < ENR; ++j) {
                        bt->choice[i].option.rc[j] += rc[i][j];
                        rc[i][j] = 0;
                }
        }
        mutex_unlock(&ph->lock);
        SET0(var);
}

enum {
        STEAL = 1 << 0, /* Undo needed. */
        FORCE = 1 << 1, /* Redo not needed. */
        MAKE  = 1 << 2, /* Delete existing log. */
        KEEP  = 1 << 3, /* Do not truncate the log on finalisation. */
        FILL  = 1 << 4  /* Pre-fill the journal. */
};

static int ht_shift = 20;
static int cache_shift = 22;
static int ioc_shift = 22;
static int wal_compression = -1; /* -z: 0 default level, < 0 none, > 0 zstd level. */
static int wal_log_nr = 0;      /* -L: number of log files, a power of 2; 0: default. */
static int min_radix_level = 0; /* 0: t2 default. */
static int counters_level = 0;
static int shift_internal = 9;
static int shift_twig     = 9;
static int shift_leaf     = 9;
static double report_interval = 10.0;
static int wal_flags = MAKE; /* noforce-nosteal == redo only. */
static uint64_t stats_flags = ~0ull;

static struct t2_node_type *bn_ntype_internal;
static struct t2_node_type *bn_ntype_twig;
static struct t2_node_type *bn_ntype_leaf;

static struct t2_node_type *bn_tree_ntype(struct t2_tree *t, int level) {
        return level == 0 ? bn_ntype_leaf : level == 1 ? bn_ntype_twig : bn_ntype_internal;
}

static struct t2_tree_type bn_ttype = {
        .id       = 2,
        .name     = "tree-type-bn",
        .ntype    = &bn_tree_ntype
};

static void *bworker(void *arg) {
        struct rthread *rt = arg;
        struct bthread *bt = rt->parent;
        struct bgroup *g = bt->parent;
        struct bphase *ph = g->parent;
        struct benchmark *b = ph->parent;
        int choice[100] = {};
        int32_t maxkey = 0;
        int32_t maxval = 0;
        int rndmax = 0;
        void *key;
        void *cpy;
        void *val;
        void *cur;
        struct bvar *var;
        int i;
        int finger = 0;
        uint64_t seed0 = ph->parent->seed + g->idx * 100000 + brnd(rt->idx);
        uint64_t reported = now() - rt->idx * 10000;
        uint64_t (*rc)[ENR];
        struct kvdata data = {};
        assert(rt->self == pthread_self());
        blog(BINFO, "        Thread %3i in group %2i started.\n", rt->idx, g->idx);
        var = mem_alloc(bt->nr * sizeof var[0]);
        for (i = 0; i < bt->nr; ++i) {
                maxkey = MAX(maxkey, bt->choice[i].option.key.max);
                maxval = MAX(maxval, bt->choice[i].option.val.max);
                for (int j = 0; j < bt->choice[i].percent; ++j) {
                        choice[finger++] = i;
                }
                var[i].min = ~0ull;
        }
        assert(finger == 100);
        key = mem_alloc(maxkey);
        cpy = mem_alloc(maxkey);
        val = mem_alloc(maxval);
        cur = mem_alloc(maxkey);
        assert(key != NULL && val != NULL && cpy != NULL);
        rc = mem_alloc(bt->nr * sizeof rc[0]);
        assert(rc != NULL);
        data.b = &b->kv;
        data.ph = ph;
        kv[kvt].worker_init(rt, &data, maxkey, maxval);
        mutex_lock(&ph->lock);
        rt->ready = true;
        NOFAIL(pthread_cond_signal(&ph->start));
        while (!ph->run) {
                NOFAIL(pthread_cond_wait(&ph->cond, &ph->lock));
        }
        mutex_unlock(&ph->lock);
        for (i = 0; i < g->ops; ++i) {
                uint64_t seed = seed0 + (i << 3);
                int ch = choice[brnd(seed) % 100];
                struct boption *opt = &bt->choice[ch].option;
                uint64_t start;
                uint64_t end;
                int result = 0;
                if (opt->opt == BSLEEP) {
                        struct timespec sleep = {
                                .tv_nsec = (brnd(seed + 1) % opt->delay) * 1000
                        };
                        start = now();
                        (void)nanosleep(&sleep, NULL); /* EINTR (e.g., from a profiler) only shortens the sleep. */
                } else if (opt->opt == BREMOUNT) {
                        start = now();
                        kv[kvt].umount(b);
                        kv[kvt].mount(b);
                } else {
                        int32_t ksize = bufgen(key, seed0, i, &rndmax, 1, &opt->key, ph);
                        if (opt->opt == BLOOKUP) {
                                start = now();
                                result = kv[kvt].lookup(rt, &data, key, cpy, ksize, val, maxval);
                        } else if (opt->opt == BINSERT) {
                                int32_t vsize = bufgen(val, seed0, i, &rndmax, 2, &opt->val, ph);
                                start = now();
                                result = kv[kvt].insert(rt, &data, key, cpy, ksize, val, vsize);
                        } else if (opt->opt == BDELETE) {
                                start = now();
                                result = kv[kvt].del(rt, &data, key, cpy, ksize);
                        } else if (opt->opt == BNEXT) {
                                start = now();
                                result = kv[kvt].next(rt, &data, key, ksize, (brnd(seed + 4) % 2 == 0) ? T2_MORE : T2_LESS, brnd(seed + 3) % opt->iter);
                        } else {
                                assert(false);
                        }
                }
                end = now();
                uint64_t delta = end - start;
                int rcidx = result == 0 ? OK : result == -ENOENT ? NOENT : result == -EEXIST ? EXIST : OTHER;
                rc[ch][rcidx]++;
                var[ch].nr++;
                var[ch].sum += delta;
                var[ch].ssq += delta * delta;
                var[ch].min  = MIN(var[ch].min, delta);
                var[ch].max  = MAX(var[ch].max, delta);
                if (end - reported > 100000) {
                        var_fold(ph, bt, var, rc);
                        bn_counters_fold();
                        reported = end;
                }
        }
        blog(BINFO, "        Thread %3i in group %2i completed %i operations.\n", rt->idx, bt->parent->idx, i);
        var_fold(ph, bt, var, rc);
        mem_free(cur);
        mem_free(cpy);
        mem_free(key);
        mem_free(val);
        mem_free(var);
        mem_free(rc);
        kv[kvt].worker_fini(rt, &data);
        return NULL;
}

static void bthread_start(struct bthread *bt, int idx) {
        struct rthread *rt = &bt->rt[idx];
        struct bphase *ph = bt->parent->parent;
        assert(idx < bt->parent->nr);
        rt->idx = idx;
        rt->parent = bt;
        NOFAIL(pthread_create(&rt->self, NULL, &bworker, rt));
        mutex_lock(&ph->lock);
        while (!rt->ready) {
                NOFAIL(pthread_cond_wait(&ph->start, &ph->lock));
        }
        mutex_unlock(&ph->lock);
}

static void bphase_report(struct bphase *ph, bool final);

static void *breport_thread(void *arg) {
        struct bphase *ph = arg;
        struct timespec sleep = {
                .tv_sec  = (int)report_interval,
                .tv_nsec = 1000000000.0 * (report_interval - (int)report_interval)
        };
        while (!ph->shutdown) {
                (void)nanosleep(&sleep, NULL); /* EINTR (e.g., from a profiler) only shortens the interval. */
                bphase_report(ph, false);
                if (counters_level > 1 && kvt == T2) {
                        t2_stats_print(mod, stats_flags);
                        bn_counters_clear();
                }
        }
        return NULL;
}

static void bphase(struct bphase *ph, int i) {
        pthread_t reporter;
        NOFAIL(pthread_mutex_init(&ph->lock, NULL));
        NOFAIL(pthread_cond_init(&ph->cond, NULL));
        NOFAIL(pthread_cond_init(&ph->start, NULL));
        ph->idx = i;
        ph->seq = 0;
        ph->shutdown = false;
        blog(BINFO, "    Starting phase %2i.\n", i);
        for (int i = 0; i < ph->nr; ++i) {
                ph->group[i].thread.rt = mem_alloc(ph->group[i].nr * sizeof(struct rthread));
                ph->group[i].idx = i;
                assert(ph->group[i].thread.rt != NULL);
                for (int j = 0; j < ph->group[i].nr; ++j) {
                        bthread_start(&ph->group[i].thread, j);
                }
        }
        blog(BINFO, "    Threads started. Run!\n");
        mutex_lock(&ph->lock);
        ph->begin = ph->last = now();
        ph->run = true;
        NOFAIL(pthread_cond_broadcast(&ph->cond));
        mutex_unlock(&ph->lock);
        NOFAIL(pthread_create(&reporter, NULL, &breport_thread, ph));
        for (int i = 0; i < ph->nr; ++i) {
                for (int j = 0; j < ph->group[i].nr; ++j) {
                        pthread_join(ph->group[i].thread.rt[j].self, NULL);
                }
        }
        ph->end = now();
        blog(BINFO, "    Phase %2i done.\n", i);
        if (counters_level > 0 && kvt == T2) {
                t2_stats_print(mod, stats_flags);
                bn_counters_clear();
        }
        ph->shutdown = true;
        NOFAIL(pthread_join(reporter, NULL));
        NOFAIL(pthread_cond_destroy(&ph->start));
        NOFAIL(pthread_cond_destroy(&ph->cond));
        NOFAIL(pthread_mutex_destroy(&ph->lock));
}

static const char *bot_name[] = {
        [BSLEEP]   = " sleep",
        [BLOOKUP]  = "lookup",
        [BINSERT]  = "insert",
        [BDELETE]  = "delete",
        [BNEXT]    = "  next",
        [BREMOUNT] = " mount"
};

static void bphase_report(struct bphase *ph, bool final) {
        int lev = final ? BRESULTS : BPROGRESS;
        uint64_t duration = final ? ph->end - ph->begin : now() - ph->last; /* Final reports are printed after all phases. */
        for (int i = 0; i < ph->nr; ++i) {
                struct bthread *bt = &ph->group[i].thread;
                uint64_t total = REDUCE(i, bt->nr, 0ULL, + bt->choice[i].option.var.nr);

                for (int k = 0; k < bt->nr; ++k) {
                        const double M = 1000000.0;
                        if (!final) {
                                mutex_lock(&ph->lock);
                        }
                        struct bvar prev = bt->choice[k].option.prev;
                        struct bvar var = bt->choice[k].option.var;
                        uint64_t rc[ENR];
                        uint64_t prev_rc[ENR];
                        bt->choice[k].option.prev = var;
                        for (int j = 0; j < ARRAY_SIZE(bt->choice[k].option.rc); ++j) {
                                rc[j] = bt->choice[k].option.rc[j];
                                prev_rc[j] = bt->choice[k].option.prev_rc[j];
                                bt->choice[k].option.prev_rc[j] = rc[j];
                        }
                        if (!final) {
                                mutex_unlock(&ph->lock);
                                var.sum -= prev.sum;
                                var.nr  -= prev.nr;
                                var.ssq -= prev.ssq;
                                for (int j = 0; j < ARRAY_SIZE(bt->choice[k].option.rc); ++j) {
                                        rc[j] -= prev_rc[j];
                                }
                        }
                        if (var.nr != 0) {
                                blog(lev, " %c %2i %2i %2i %s: ops: %10llu (%5.1f%%) sec: %7.1f op/sec: %9.1f op/wsec: %9.1f "
                                     "[OK: %8"PRId64" ENOENT: %8"PRId64" EEXIST: %8"PRId64" OTHER: %8"PRId64"]\n",
                                     final ? '+' : '-',
                                     ph->idx, i, k, bot_name[bt->choice[k].option.opt], var.nr, 100.0 * total / ph->group[i].ops / ph->group[i].nr,
                                     var.sum / M, M * var.nr / var.sum, M * var.nr / duration,
                                     rc[OK], rc[NOENT], rc[EXIST], rc[OTHER]);
                        } else {
                                blog(lev, " %c %2i %2i %2i %s: idle.\n", final ? '+' : '-', ph->idx, i, k, bot_name[bt->choice[k].option.opt]);
                        }
                }
        }
        ph->last = now();
}

static void brun(struct benchmark *b) {
        kv[kvt].mount(b);
        blog(BINFO, "Starting benchmark.\n");
        for (int i = 0; i < b->nr; ++i) {
                bphase(&b->phase[i], i);
        }
        blog(BINFO, "Benchmark done.\n");
        for (int i = 0; i < b->nr; ++i) {
                bphase_report(&b->phase[i], true);
        }
        kv[kvt].umount(b);
}

const double LOG_SLEEP = 1.0;

static const char logname[] = "./log/l";
static bool transactions = false;
static uint32_t tree_id = 0;

static void t_mount(struct benchmark *b) {
        bn_ntype_internal = t2_node_type_init(2, "simple-bn-internal", shift_internal, 0);
        bn_ntype_twig     = t2_node_type_init(1, "simple-bn-twig",     shift_twig,     0);
        bn_ntype_leaf     = t2_node_type_init(0, "simple-bn-leaf",     shift_leaf,     0);
        struct t2_node_type *ntypes[] = {
                bn_ntype_internal,
                bn_ntype_twig,
                bn_ntype_leaf,
                NULL
        };
        struct t2_tree_type *ttypes[] = {
                &bn_ttype,
                NULL
        };
        mod = b->kv.u.t2.mod = t2_init_with(blog_level > 0 ? T2_INIT_EXPLAIN | T2_INIT_VERBOSE : 0, &(struct t2_param) {
                        .conf = {
                                .storage = bn_storage,
                                .hshift  = ht_shift,
                                .cshift  = cache_shift,
                                .ishift  = ioc_shift,
                                .min_radix_level = min_radix_level,
                                .ttypes  = ttypes,
                                .ntypes  = ntypes,
                                .make    = (wal_flags & MAKE)
                        },
                        .no_te       = !transactions,
                        .te_type     = transactions ? "wal" : NULL,
                        .wal_logname = transactions ? logname : 0,
                        .wal_flags   = transactions ? wal_flags & ~MAKE : 0,
                        .wal_compression = wal_compression,
                        .wal_log_nr      = transactions ? wal_log_nr : 0
                });
        assert(!t2_is_err(mod));
        if (tree_id != 0) {
                b->kv.u.t2.id = tree_id;
        }
        if (b->kv.u.t2.id != 0) {
                b->kv.u.t2.tree = t2_tree_open(&bn_ttype, b->kv.u.t2.id);
        } else {
                if (transactions) {
                        struct t2_tx *tx = t2_tx_make(b->kv.u.t2.mod);
                        t2_tx_open(b->kv.u.t2.mod, tx);
                        b->kv.u.t2.tree = t2_tree_create(&bn_ttype, tx);
                        t2_tx_close(b->kv.u.t2.mod, tx);
                        t2_tx_done(b->kv.u.t2.mod, tx);
                } else {
                        b->kv.u.t2.tree = t2_tree_create(&bn_ttype, NULL);
                }
        }
        assert(!t2_is_err(b->kv.u.t2.tree));
}

static void t_umount(struct benchmark *b) {
        b->kv.u.t2.id = t2_tree_id(b->kv.u.t2.tree);
        t2_tree_close(b->kv.u.t2.tree);
        t2_fini(b->kv.u.t2.mod);
        t2_node_type_fini(bn_ntype_internal);
        t2_node_type_fini(bn_ntype_twig);
        t2_node_type_fini(bn_ntype_leaf);
        mod = NULL;
}

static void t_worker_init(struct rthread *rt, struct kvdata *d, int maxkey, int maxval) {
        d->u.t2.tree = d->b->u.t2.tree;
        d->u.t2.cop.next = &bn_next;
        d->u.t2.c.tree = d->u.t2.tree;
        d->u.t2.c.op = &d->u.t2.cop;
        d->u.t2.cur = mem_alloc(maxkey);
        d->u.t2.cpy = mem_alloc(maxkey);
        d->u.t2.c.curkey = (struct t2_buf){ .addr = d->u.t2.cur, .len = maxkey };
        d->u.t2.c.scr    = (struct t2_buf){ .addr = d->u.t2.cpy, .len = maxkey };
        t2_thread_register(d->b->u.t2.mod, "worker");
        if (transactions) {
                d->u.t2.tx = t2_tx_make(d->b->u.t2.mod);
                assert(d->u.t2.tx != NULL);
        }
}

static void t_worker_fini(struct rthread *rt, struct kvdata *d) {
        t2_tx_done(d->b->u.t2.mod, d->u.t2.tx);
        mem_free(d->u.t2.cpy);
        mem_free(d->u.t2.cur);
        t2_thread_degister(d->b->u.t2.mod);
}

static int t_lookup(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        int result = t2_lookup_ptr(d->u.t2.tree, key, cpy, ksize, val, vsize);
        assert(result == 0 || result == -ENOENT || result == -ENAMETOOLONG);
        return result;
}

static int t_insert(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        int result;
        if (transactions) {
                result = t2_tx_open(d->b->u.t2.mod, d->u.t2.tx);
                assert(result == 0);
        }
        result = t2_insert_ptr(d->u.t2.tree, key, cpy, ksize, val, vsize, d->u.t2.tx);
        if (transactions) {
                t2_tx_close(d->b->u.t2.mod, d->u.t2.tx);
        }
        assert(result == 0 || result == -EEXIST);
        return result;
}

static int t_delete(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize) {
        int result;
        if (transactions) {
                result = t2_tx_open(d->b->u.t2.mod, d->u.t2.tx);
                assert(result == 0);
        }
        result = t2_delete_ptr(d->u.t2.tree, key, cpy, ksize, d->u.t2.tx);
        if (transactions) {
                t2_tx_close(d->b->u.t2.mod, d->u.t2.tx);
        }
        assert(result == 0 || result == -ENOENT);
        return result;
}

static int t_next(struct rthread *rt, struct kvdata *d, void *key, int ksize, enum t2_dir dir, int nr) {
        struct t2_buf nextkey = { .addr = key, .len = ksize };
        d->u.t2.c.dir = dir;
        d->u.t2.iter = nr;
        t2_cursor_init(&d->u.t2.c, &nextkey);
        do {
                d->u.t2.start = d->u.t2.iter;
                d->u.t2.round = 0;
        } while (t2_cursor_next(&d->u.t2.c) > 0);
        t2_cursor_fini(&d->u.t2.c);
        d->ph->seq += nr - d->u.t2.iter; /* Once per operation, not per record: the counter is shared. */
        return 0;
}

enum { BLOOM_BITS = 10 }; /* Per key, about 1% of false positives. */

#if USE_ROCKSDB

static void r_mount(struct benchmark *b) {
        rocksdb_options_t                   *opts  = rocksdb_options_create();
        rocksdb_block_based_table_options_t *table = rocksdb_block_based_options_create();
        rocksdb_cache_t                     *cache = rocksdb_cache_create_lru(512ull << cache_shift); /* As t2, see t2_conf::cshift. */
        rocksdb_options_set_create_if_missing(opts, 1);
        rocksdb_options_set_manual_wal_flush(opts, 1);
        rocksdb_options_set_compression(opts, rocksdb_snappy_compression);
        rocksdb_block_based_options_set_block_cache(table, cache);
        rocksdb_block_based_options_set_filter_policy(table, rocksdb_filterpolicy_create_bloom_full(BLOOM_BITS)); /* Takes it over. */
        rocksdb_options_set_block_based_table_factory(opts, table);
        char *err = NULL;
        const char *dbname = getenv("BN_ROCKSDB_DB") ?: "testdb";
        b->kv.u.r.db = rocksdb_open(opts, dbname, &err);
        if (err != NULL) {
                fprintf(stderr, "database open %s\n", err);
                abort();
        }
        free(err);
        err = NULL;
        rocksdb_cache_destroy(cache); /* The database has its own references. */
        rocksdb_block_based_options_destroy(table);
        rocksdb_options_destroy(opts);
        b->kv.u.r.wo = rocksdb_writeoptions_create();
        rocksdb_writeoptions_disable_WAL(b->kv.u.r.wo, !transactions);
        b->kv.u.r.ro = rocksdb_readoptions_create();
}

static void r_umount(struct benchmark *b) {
        rocksdb_writeoptions_destroy(b->kv.u.r.wo);
        rocksdb_readoptions_destroy(b->kv.u.r.ro);
        rocksdb_close(b->kv.u.r.db);
}

static void r_worker_init(struct rthread *rt, struct kvdata *d, int maxkey, int maxval) {
        d->u.r.it = rocksdb_create_iterator(d->b->u.r.db, d->b->u.r.ro);
        assert(d->u.r.it != NULL);
}

static void r_worker_fini(struct rthread *rt, struct kvdata *d) {
        rocksdb_iter_destroy(d->u.r.it);
}

static void r_tail(const char *label, char *err) {
        if (err != NULL) {
                printf("rocksdb error: %s failed with \"%s\"\n", label, err);
                abort();
        }
        free(err);
}

static int r_lookup(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        char *err = NULL;
        size_t len;
        char *value = rocksdb_get(d->b->u.r.db, d->b->u.r.ro, key, ksize, &len, &err);
        r_tail("get", err);
        free(value);
        return len == 0 ? -ENOENT : 0;
}

static int r_insert(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        char *err = NULL;
        rocksdb_put(d->b->u.r.db, d->b->u.r.wo, key, ksize, val, vsize, &err);
        r_tail("put", err);
        return 0;
}

static int r_delete(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize) {
        char *err = NULL;
        rocksdb_delete(d->b->u.r.db, d->b->u.r.wo, key, ksize, &err);
        r_tail("delete", err);
        return 0;
}

static int r_next(struct rthread *rt, struct kvdata *d, void *key, int ksize, enum t2_dir dir, int nr) {
        char *err = NULL;
        int   i;
        rocksdb_iter_seek(d->u.r.it, key, ksize);
        assert(rocksdb_iter_valid(d->u.r.it));
        for (i = 0; i < nr && rocksdb_iter_valid(d->u.r.it); ++i) {
                size_t len;
                rocksdb_iter_key(d->u.r.it, &len);
                rocksdb_iter_value(d->u.r.it, &len);
                (dir == T2_LESS ? rocksdb_iter_prev : rocksdb_iter_next)(d->u.r.it);
        }
        rocksdb_iter_get_error(d->u.r.it, &err);
        r_tail("next", err);
        return i == nr ? 0 : -ENOENT;
}

#endif

#if USE_LEVELDB

static void v_tail(const char *label, char *err) {
        if (err != NULL) {
                fprintf(stderr, "leveldb error: %s failed with \"%s\"\n", label, err);
                abort();
        }
}

static void v_mount(struct benchmark *b) {
        const char        *dbname = "testdb-leveldb";
        const size_t       fsize  = 64 << 20; /* Default of rocksdb for both, those of leveldb are 4MB and 2MB. */
        leveldb_options_t *opts   = leveldb_options_create();
        char              *err    = NULL;
        b->kv.u.v.cache = leveldb_cache_create_lru(512ull << cache_shift); /* As t2, see t2_conf::cshift. */
        b->kv.u.v.bloom = leveldb_filterpolicy_create_bloom(BLOOM_BITS);
        leveldb_options_set_create_if_missing(opts, 1);
        leveldb_options_set_compression(opts, leveldb_snappy_compression);
        leveldb_options_set_write_buffer_size(opts, fsize);
        leveldb_options_set_max_file_size(opts, fsize);
        leveldb_options_set_cache(opts, b->kv.u.v.cache);
        leveldb_options_set_filter_policy(opts, b->kv.u.v.bloom);
        if (wal_flags & MAKE) {
                leveldb_destroy_db(opts, dbname, &err);
                v_tail("destroy", err);
        }
        b->kv.u.v.db = leveldb_open(opts, dbname, &err);
        v_tail("open", err);
        leveldb_options_destroy(opts);
        b->kv.u.v.wo = leveldb_writeoptions_create();
        b->kv.u.v.ro = leveldb_readoptions_create();
}

static void v_umount(struct benchmark *b) {
        leveldb_writeoptions_destroy(b->kv.u.v.wo);
        leveldb_readoptions_destroy(b->kv.u.v.ro);
        leveldb_close(b->kv.u.v.db);
        leveldb_cache_destroy(b->kv.u.v.cache);
        leveldb_filterpolicy_destroy(b->kv.u.v.bloom);
}

static void v_worker_init(struct rthread *rt, struct kvdata *d, int maxkey, int maxval) {
        d->u.v.it = NULL; /* Created on demand: an iterator pins obsolete files. */
}

static void v_worker_fini(struct rthread *rt, struct kvdata *d) {
        if (d->u.v.it != NULL) {
                leveldb_iter_destroy(d->u.v.it);
        }
}

static int v_lookup(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        char *err = NULL;
        size_t len;
        char *value = leveldb_get(d->b->u.v.db, d->b->u.v.ro, key, ksize, &len, &err);
        v_tail("get", err);
        if (value == NULL) {
                return -ENOENT;
        }
        leveldb_free(value);
        return 0;
}

static int v_insert(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        char *err = NULL;
        leveldb_put(d->b->u.v.db, d->b->u.v.wo, key, ksize, val, vsize, &err);
        v_tail("put", err);
        return 0;
}

static int v_delete(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize) {
        char *err = NULL;
        leveldb_delete(d->b->u.v.db, d->b->u.v.wo, key, ksize, &err);
        v_tail("delete", err);
        return 0;
}

static int v_next(struct rthread *rt, struct kvdata *d, void *key, int ksize, enum t2_dir dir, int nr) {
        char *err = NULL;
        int   i;
        if (d->u.v.it == NULL) {
                d->u.v.it = leveldb_create_iterator(d->b->u.v.db, d->b->u.v.ro);
        }
        leveldb_iter_seek(d->u.v.it, key, ksize);
        for (i = 0; i < nr && leveldb_iter_valid(d->u.v.it); ++i) {
                size_t len;
                leveldb_iter_key(d->u.v.it, &len);
                leveldb_iter_value(d->u.v.it, &len);
                (dir == T2_LESS ? leveldb_iter_prev : leveldb_iter_next)(d->u.v.it);
        }
        leveldb_iter_get_error(d->u.v.it, &err);
        v_tail("next", err);
        return i == nr ? 0 : -ENOENT;
}

#endif

#if USE_LMDB

#include <sys/stat.h>

static void l_mount(struct benchmark *b) {
        NOFAIL(mdb_env_create(&b->kv.u.l.env));
        NOFAIL(mdb_env_set_maxreaders(b->kv.u.l.env, 1 << 16));
        NOFAIL(mdb_env_set_mapsize(b->kv.u.l.env, 10485760));
        mkdir("./lmdb", 0777);
        NOFAIL(mdb_env_open(b->kv.u.l.env, "./lmdb", MDB_FIXEDMAP | MDB_WRITEMAP | MDB_NOMETASYNC | MDB_NOSYNC, 0664));
}

static void l_umount(struct benchmark *b) {
        mdb_env_close(b->kv.u.l.env);
}

static void l_worker_init(struct rthread *rt, struct kvdata *d, int maxkey, int maxval) {
}

static void l_worker_fini(struct rthread *rt, struct kvdata *d) {
}

static int l_lookup(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        MDB_val mkey = { .mv_size = ksize, .mv_data = key };
        MDB_val mval = {};
        MDB_txn *txn;
	MDB_dbi dbi;
        int rc;
        NOFAIL(mdb_txn_begin(d->b->u.l.env, NULL, MDB_RDONLY, &txn));
        NOFAIL(mdb_dbi_open(txn, NULL, 0, &dbi));
        rc = mdb_get(txn, dbi, &mkey, &mval);
        if (rc == 0) {
                if ((int)mval.mv_size <= vsize) {
                        memcpy(val, mval.mv_data, mval.mv_size);
                } else {
                        rc = -ENAMETOOLONG;
                }
        }
        mdb_txn_abort(txn);
        mdb_dbi_close(d->b->u.l.env, dbi);
        return rc == 0 ? 0 : rc == MDB_NOTFOUND ? -ENOENT : rc;
}

static int l_insert(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        MDB_val mkey = { .mv_size = ksize, .mv_data = key };
        MDB_val mval = { .mv_size = vsize, .mv_data = val };
        MDB_txn *txn;
	MDB_dbi dbi;
        int rc;
        NOFAIL(mdb_txn_begin(d->b->u.l.env, NULL, 0, &txn));
        NOFAIL(mdb_dbi_open(txn, NULL, 0, &dbi));
        rc = mdb_put(txn, dbi, &mkey, &mval, MDB_NOOVERWRITE);
        mdb_txn_commit(txn);
        mdb_dbi_close(d->b->u.l.env, dbi);
        return rc == 0 ? 0 : rc == MDB_KEYEXIST ? -EEXIST : rc;
}

static int l_delete(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize) {
        MDB_val mkey = { .mv_size = ksize, .mv_data = key };
        MDB_txn *txn;
	MDB_dbi dbi;
        int rc;
        NOFAIL(mdb_txn_begin(d->b->u.l.env, NULL, 0, &txn));
        NOFAIL(mdb_dbi_open(txn, NULL, 0, &dbi));
        rc = mdb_del(txn, dbi, &mkey, NULL);
        mdb_txn_commit(txn);
        mdb_dbi_close(d->b->u.l.env, dbi);
        return rc == 0 ? 0 : rc == MDB_NOTFOUND ? -ENOENT : rc;
}

static int l_next(struct rthread *rt, struct kvdata *d, void *key, int ksize, enum t2_dir dir, int nr) {
        assert(false);
        return 0;
}

#endif

#if USE_BFTREE

#include <dlfcn.h>

struct bftree_api {
        int  (*db_open) (const char *path, bool make, bool wal, uint64_t cache, void **out_db);
        void (*db_close)(void *db);
        int  (*get)     (void *db, const void *key, int32_t ksize, void *val, int32_t *vsize);
        int  (*put)     (void *db, const void *key, int32_t ksize, const void *val, int32_t vsize);
        int  (*del)     (void *db, const void *key, int32_t ksize);
        int  (*scan)    (void *db, const void *key, int32_t ksize, int32_t nr);
};

static struct {
        void             *handle;
        struct bftree_api api;
} bft = {};

static void *api_sym(const char *name) {
        void *ptr = dlsym(bft.handle, name);
        if (ptr == NULL) {
                fprintf(stderr, "bf-tree backend symbol '%s' is missing: %s\n", name, dlerror());
                abort();
        }
        return ptr;
}

static void bft_load(void) {
        if (bft.handle != NULL) {
                return;
        }
        const char *path = getenv("BFTREE_BN_LIB");
        if (path == NULL) {
                path = "libbftree_bn.so";
        }
        bft.handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
        if (bft.handle == NULL) {
                fprintf(stderr, "Cannot load bf-tree benchmark adapter '%s': %s\n", path, dlerror());
                abort();
        }
        bft.api.db_open   = api_sym("bftree_bn_db_open");
        bft.api.db_close  = api_sym("bftree_bn_db_close");
        bft.api.get       = api_sym("bftree_bn_get");
        bft.api.put       = api_sym("bftree_bn_put");
        bft.api.del       = api_sym("bftree_bn_del");
        bft.api.scan      = api_sym("bftree_bn_scan");
}

static void b_mount(struct benchmark *b) {
        int rc;
        bft_load();
        rc = bft.api.db_open("testdb-bftree", wal_flags & MAKE, transactions, 512ull << cache_shift, &b->kv.u.b.db);
        if (rc != 0) {
                fprintf(stderr, "bf-tree backend open failed: %d\n", rc);
                abort();
        }
}

static void b_umount(struct benchmark *b) {
        if (b->kv.u.b.db != NULL) {
                bft.api.db_close(b->kv.u.b.db);
                b->kv.u.b.db = NULL;
        }
}

static void b_worker_init(struct rthread *rt, struct kvdata *d, int maxkey, int maxval) {
}

static void b_worker_fini(struct rthread *rt, struct kvdata *d) {
}

static int b_lookup(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        int32_t out = vsize;
        return bft.api.get(d->b->u.b.db, key, ksize, val, &out);
}

static int b_insert(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize, void *val, int vsize) {
        int result = bft.api.put(d->b->u.b.db, key, ksize, val, vsize);
        assert(result == 0);
        return result;
}

static int b_delete(struct rthread *rt, struct kvdata *d, void *key, void *cpy, int ksize) {
        return bft.api.del(d->b->u.b.db, key, ksize);
}

/* Always goes to the larger keys: bf-tree has no scans in the other direction. */
static int b_next(struct rthread *rt, struct kvdata *d, void *key, int ksize, enum t2_dir dir, int nr) {
        int result = nr > 0 ? bft.api.scan(d->b->u.b.db, key, ksize, nr) : 0;
        assert(result >= 0);
        return result == nr ? 0 : -ENOENT;
}

#endif

static struct kv kv[] = {
        [T2] = {
                .mount       = &t_mount,
                .umount      = &t_umount,
                .worker_init = &t_worker_init,
                .worker_fini = &t_worker_fini,
                .lookup      = &t_lookup,
                .insert      = &t_insert,
                .del         = &t_delete,
                .next        = &t_next
        },
#if USE_ROCKSDB
        [ROCKSDB] = {
                .mount       = &r_mount,
                .umount      = &r_umount,
                .worker_init = &r_worker_init,
                .worker_fini = &r_worker_fini,
                .lookup      = &r_lookup,
                .insert      = &r_insert,
                .del         = &r_delete,
                .next        = &r_next
        },
#endif
#if USE_LEVELDB
        [LEVELDB] = {
                .mount       = &v_mount,
                .umount      = &v_umount,
                .worker_init = &v_worker_init,
                .worker_fini = &v_worker_fini,
                .lookup      = &v_lookup,
                .insert      = &v_insert,
                .del         = &v_delete,
                .next        = &v_next
        },
#endif
#if USE_LMDB
        [LMDB] = {
                .mount       = &l_mount,
                .umount      = &l_umount,
                .worker_init = &l_worker_init,
                .worker_fini = &l_worker_fini,
                .lookup      = &l_lookup,
                .insert      = &l_insert,
                .del         = &l_delete,
                .next        = &l_next
        },
#endif
#if USE_BFTREE
        [BFTREE] = {
                .mount       = &b_mount,
                .umount      = &b_umount,
                .worker_init = &b_worker_init,
                .worker_fini = &b_worker_fini,
                .lookup      = &b_lookup,
                .insert      = &b_insert,
                .del         = &b_delete,
                .next        = &b_next
        }
#endif
};

#if USE_MAP
extern struct kv mapkv;
#endif

int main(int argc, char **argv) {
        char ch;
        setbuf(stdout, NULL);
        setbuf(stderr, NULL);
#if USE_MAP
        kv[MAP] = mapkv;
#endif
        while ((ch = getopt(argc, argv, "vr:f:t:Tn:N:h:i:ck:I:C:KMF:pR:z:L:")) != -1) {
                switch (ch) {
                case 'v':
                        blog_level++;
                        break;
                case 'f':
                        total = optarg;
                        break;
                case 'r':
                        report_interval = atof(optarg);
                        break;
                case 'n':
                        shift_leaf = atoi(optarg);
                        break;
                case 't':
                        shift_twig = atoi(optarg);
                        break;
                case 'T':
                        transactions = true;
                        break;
                case 'i':
                        tree_id = atoi(optarg);
                        break;
                case 'N':
                        shift_internal = atoi(optarg);
                        break;
                case 'h':
                        ht_shift = atoi(optarg);
                        break;
                case 'C':
                        cache_shift = atoi(optarg);
                        break;
                case 'I':
                        ioc_shift = atoi(optarg);
                        break;
                case 'z':
                        wal_compression = atoi(optarg);
                        break;
                case 'L':
                        wal_log_nr = atoi(optarg);
                        break;
                case 'c':
                        counters_level++;
                        break;
                case 'k':
                        if (strcmp(optarg, "t2") == 0) {
                                kvt = T2;
                        } else if (USE_ROCKSDB && strcmp(optarg, "rocksdb") == 0) {
                                kvt = ROCKSDB;
                        } else if (USE_LEVELDB && strcmp(optarg, "leveldb") == 0) {
                                kvt = LEVELDB;
                        } else if (USE_MAP && strcmp(optarg, "map") == 0) {
                                kvt = MAP;
                        } else if (USE_LMDB && strcmp(optarg, "lmdb") == 0) {
                                kvt = LMDB;
                        } else if (USE_BFTREE && strcmp(optarg, "bftree") == 0) {
                                kvt = BFTREE;
                        } else {
                                printf("Unknown kv: %s\n", optarg);
                                return 1;
                        }
                        break;
                case 'K':
                        wal_flags |= KEEP;
                        break;
                case 'M':
                        wal_flags &= ~MAKE;
                        break;
                case 'p':
                        wal_flags |= FILL;
                        break;
                case 'R':
                        min_radix_level = atoi(optarg);
                        break;
                case 'F':
                        stats_flags = t2_stats_flags_parse(optarg);
                        break;
                }
        }
        if (total != NULL) {
                struct benchmark *b = bparse(&SPAN(total, total + strlen(total)));
                brun(b);
                bdone(b);
                return 0;
        } else {
                puts("Huh?");
                return 1;
        }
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
