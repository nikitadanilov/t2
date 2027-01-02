/* -*- C -*- */

/* Copyright 2023--2026 Nikita Danilov <danilov@gmail.com> */
/* See https://github.com/nikitadanilov/t2/blob/master/LICENCE for the licencing information. */

#define _GNU_SOURCE /* Before any system header: <features.h> reads it once. */
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
#include <errno.h>
#include <string.h>
#include <stdio.h>
#include <ctype.h>
#include <stdatomic.h>
#include <signal.h>
#include <pthread.h>
#include <setjmp.h>
#include <limits.h>
#include <execinfo.h>
#include <stdalign.h>
#include <unistd.h>
#include <time.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/time.h>
#include <sys/resource.h>
#include <sys/random.h>
#include <dlfcn.h>
#include <zstd.h>
#define _LGPL_SOURCE
#define URCU_INLINE_SMALL_FUNCTIONS
#include <urcu/urcu-memb.h>
#include <urcu/rcuhlist.h>
#include <urcu/list.h>
#include <aio.h>
#include <zlib.h>

#include "t2.h"
#include "config.h"

enum {
        MAX_TREE_HEIGHT   =      10,
        MAX_TREE_TYPE     =      64,
        MAX_NODE_TYPE     =      64,
        MAX_TYPE_NAME     =      32,
        MAX_ERR_CODE      =    1024,
        MAX_ERR_DEPTH     =      16,
        MAX_CACHELINE     =      64,
        MAX_PREFIX        =      32,
        MAX_ALLOC_BUCKET  =      32,
        MAX_TREE_NR       =    1024
};

/* @macro */

#define VERSION "1.0"

#if !defined(DEBUG)
#define DEBUG (1)
#endif

#if !defined(COUNTERS)
#define COUNTERS (1)
#endif

#if !defined(TRANSACTIONS)
#define TRANSACTIONS (1)
#endif

#if !defined(IOCACHE)
#define IOCACHE (1)
#endif

#if !defined(COVERAGE)
#define COVERAGE (0)
#endif

#if !defined(THREAD_STACK)
#define THREAD_STACK (64 * 1024) /* Stack size of t2 threads, see thread_start(). */
#endif

#define EXPENSIVE_ASSERTS_ON (0)
#if !defined(SHADOW_CHECK_ON)
#define SHADOW_CHECK_ON (0) /* Check that every change of a node is captured, see page_unlock(). */
#endif
#define REF_DEBUG (0)
#define NREC_ENABLED (0)
enum { NODE_LOGGING = false };

#define LIKELY(x)   __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)

#define MSG_PREP(_fmt)                          \
({                                              \
        static const struct msg_ctx __ctx = {   \
                .func = __func__,               \
                .file = __FILE__,               \
                .lineno = __LINE__,             \
                .fmt = (_fmt)                   \
        };                                      \
        &__ctx;                                 \
})
#define IMMANENTISE(fmt, ...) immanentise(MSG_PREP(fmt) , ## __VA_ARGS__)
#define VERITASNUMQUAMPERIT(expr) (LIKELY(expr) ? (void)0 : IMMANENTISE("Assertion failed: " #expr))
#if DEBUG
#define ASSERT(expr) VERITASNUMQUAMPERIT(expr)
#else
#define ASSERT(expr) ASSUME(expr)
#endif
#if EXPENSIVE_ASSERTS_ON
#define EXPENSIVE_ASSERT(expr) ASSERT(expr)
#else
#define EXPENSIVE_ASSERT(expr) ((void)0)
#endif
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
#define LOG(mod, fmt, ...) llog(MSG_PREP(fmt), mod , ## __VA_ARGS__)
#define ERROR_INFO(errcode, fmt, a0, a1)                \
({                                                      \
        typeof(errcode) __errc = (int)(errcode);        \
        EDESCR(__errc, fmt, a0, a1);                    \
        __errc;                                         \
})
#define ERROR(errcode)  ERROR_INFO(errcode, "", 0, 0)
#define EPTR(errcode) ((void *)ERROR((int64_t)(errcode)))
#define ERRCODE(val) ((int)(intptr_t)(val))
#define EISERR(val) UNLIKELY((uint64_t)(val) >= (uint64_t)-MAX_ERR_CODE)
#define EISOK(val) (!EISERR(val))
#define EDESCR(err, fmt, a0, a1) edescr(MSG_PREP(fmt), err, (uint64_t)a0, (uint64_t)a1)

#define NOFAIL(expr)                                            \
({                                                              \
        int result = (expr);                                    \
        if (UNLIKELY(result != 0)) {                            \
                IMMANENTISE(#expr " failed with %i.", result);  \
        }                                                       \
})

#define COUNT(var, limit, ...)                                          \
({                                                                      \
        typeof(limit) __lim;                                            \
        typeof(limit) __result;                                         \
        typeof(limit) var;                                              \
        for (__lim = (limit), __result = 0, var = 0; var < __lim; ++var) { \
                if (__VA_ARGS__) {                                      \
                        ++__result;                                     \
                }                                                       \
        }                                                               \
        __result;                                                       \
})

#define FOR(var, limit, ...)                                    \
({                                                              \
        typeof(limit) __lim;                                    \
        typeof(limit) var;                                      \
        for (__lim = (limit), var = 0; var < __lim; ++var) {    \
                ({ __VA_ARGS__; });                             \
        }                                                       \
        var == __lim;                                           \
})

#define FORALL(var, limit, ...)                                         \
({                                                                      \
        typeof(limit) __lim;                                            \
        typeof(limit) var;                                              \
        for (__lim = (limit), var = 0; var < __lim && ({ __VA_ARGS__; }); ++var) { \
                ;                                                       \
        }                                                               \
        var == __lim;                                                   \
})

#define EXISTS(var, limit, ...) (!FORALL(var, (limit), !(__VA_ARGS__)))

#define REDUCE(var, limit, init, iter)                                  \
({                                                                      \
        int          __lim;                                             \
        typeof(init) __result;                                          \
        int          var;                                               \
        for (var = 0, __lim = (limit), __result = (init) ; var < __lim; ++var) { \
                __result = __result iter;                               \
        }                                                               \
        __result;                                                       \
})

/* A generalised REDUCE. "iter" can use both "var" and "result". */
#define FOLD(var, result, limit, init, iter)                            \
({                                                                      \
        int          __lim;                                             \
        typeof(init) result;                                            \
        int          var;                                               \
        for (var = 0, __lim = (limit), result = (init); var < __lim; ++var) { \
                result = iter;                                          \
        }                                                               \
        result;                                                         \
})

#define SASSERT(cond) _Static_assert((cond), #cond)

#define SET0(obj)                               \
({                                              \
        typeof(obj) __obj = (obj);              \
        SASSERT(!IS_ARRAY(obj));                \
        memset(__obj, 0, sizeof *__obj);        \
})

#define IS0(obj) FORALL(i, sizeof *(obj), ((uint8_t *)obj)[i] == 0)

#define MASK(shift) ((1 << (shift)) - 1)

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

#define CONCAT_INNER(a, b) a ## b
#define CONCAT(a, b) CONCAT_INNER(a, b)

#define STRINGIFY_INNER(x) #x
#define STRINGIFY(x) STRINGIFY_INNER(x)

#define SLOT_DEFINE(s, n)                                               \
        struct t2_buf __key;                                            \
        struct t2_buf __val;                                            \
        struct slot s = { .node = n, .rec = { .key = &__key, .val = &__val } }

#define BUF_VAL(v) (struct t2_buf){ .len = SOF(v), .addr = &(v) }

#if COUNTERS
#define CINC(cnt) (++__t_counters.cnt)
#define CDEC(cnt) (--__t_counters.cnt)
#define CVAL(cnt) (__t_counters.cnt)
#define GVAL(cnt) (__g_counters.cnt)
#define GDVAL(cnt) (__G_counters.cnt)
#define CADD(cnt, d) (__t_counters.cnt += (d))
#define CMOD(cnt, d) ({ struct counter_var *v = &(__t_counters.cnt); v->sum += (d); v->nr++; })
#define DMOD(cnt, d) ({ struct double_var *v = &(__d_counters.cnt); v->sum += (d); v->nr++; })
#define NINC(n, cnt) CINC(l[level(n)].cnt)
#define NADD(n, cnt, d) CADD(l[level(n)].cnt, d)
#define NMOD(n, cnt, d) CMOD(l[level(n)].cnt, d)
#define COUNTERS_ASSERT(expr) ASSERT(expr)
#define TIMED(expr, mod, counter)                       \
({                                                      \
        typeof (expr) __result;                         \
        uint64_t      __t = READ_ONCE(mod->tick);       \
        __result = (expr);                              \
        CMOD(counter, READ_ONCE(mod->tick) - __t);      \
        __result;                                       \
})
#define TIMED_VOID(expr, mod, counter)                  \
({                                                      \
        uint64_t __t = READ_ONCE(mod->tick);            \
        (expr);                                         \
        CMOD(counter, READ_ONCE(mod->tick) - __t);      \
})
#else
#define CINC(cnt)    ((void)0)
#define CDEC(cnt)    ((void)0)
#define CVAL(cnt)    ((void)0)
#define GVAL(cnt)    ((void)0)
#define GDVAL(cnt)   ((void)0)
#define CADD(cnt, d) ((void)0)
#define CMOD(cnt, d) ((void)0)
#define DMOD(cnt, d) ((void)0)
#define NINC(n, cnt) ((void)0)
#define NADD(n, cnt, d) ((void)0)
#define NMOD(n, cnt, d) ((void)0)
#define COUNTERS_ASSERT(expr)
#define TIMED(expr, mod, counter) (expr)
#define TIMED_VOID(expr, mod, counter) (expr)
#endif /* COUNTERS */

#define SCALL(mod, method, ...)                         \
({                                                      \
        struct t2_storage *__stor = (mod)->stor;        \
        __stor->op->method(__stor , ##  __VA_ARGS__);   \
})

#define NCALLD(n, ...) (nops((n), (n)->ntype)-> __VA_ARGS__)

#if !defined(HAS_DEFAULT_FORMAT)
#define HAS_DEFAULT_FORMAT (1)
#endif
#if !defined(DEFAULT_LEAF_FORMAT)
#define DEFAULT_LEAF_FORMAT heap
#endif
#if !defined(DEFAULT_INTERNAL_FORMAT)
#define DEFAULT_INTERNAL_FORMAT internal /* The format of non-leaf nodes. */
#endif

#if HAS_DEFAULT_FORMAT
#define NCALL(n, ...) (is_leaf(n) ? CONCAT(CONCAT(DEFAULT_LEAF_FORMAT, _), __VA_ARGS__) : \
                                    CONCAT(CONCAT(DEFAULT_INTERNAL_FORMAT, _), __VA_ARGS__))
#else
#define NCALL(n, ...) NCALLD(n, __VA_ARGS__)
#endif

#define DEFAULT_TE (1)

#define TXDO(te, val) ((te) != NULL ? (val) : ((typeof(val))0))

#if TRANSACTIONS
#if DEFAULT_TE
#define TXCALL(te, ...) TXDO(te, wal_ ## __VA_ARGS__)
#else
#define TXCALL(te, ...) TXDO(te, (te)-> __VA_ARGS__)
#endif
#else
#define TXCALL(te, ...) ({ ((typeof((te)-> __VA_ARGS__))(0)); })
#endif

/* Is Parallel Programming Hard, And, If So, What Can You Do About It? */
#define ACCESS_ONCE(x)     (*(volatile typeof(x) *)&(x))
#define READ_ONCE(x)       ({ typeof(x) ___x = ACCESS_ONCE(x); ___x; })
#define WRITE_ONCE(x, val) do { ACCESS_ONCE(x) = (val); } while (0)
#define BARRIER()          __asm__ __volatile__("": : :"memory")

#if defined(__x86_64__) || defined(__i386__)

static inline void fence(void) {
        __asm__ __volatile__("mfence" ::: "memory");
}

static inline void write_fence(void) {
        __asm__ __volatile__("sfence" ::: "memory");
}

#else

static inline void fence(void) {
        __sync_synchronize();
}

static inline void write_fence(void) {
        fence();
}

#endif

static inline void read_fence(void) { /* Orders loads. Only a compiler barrier on x86, which does not reorder them. */
        atomic_thread_fence(memory_order_acquire);
}

#define WITH_LOCK(exp, lock)                    \
({                                              \
        pthread_mutex_t *__lock = (lock);       \
        typeof (exp)     __result;              \
        mutex_lock(__lock);                     \
        __result = (exp);                       \
        mutex_unlock(__lock);                   \
        __result;                               \
})

#define WITH_LOCK_VOID(exp, lock)               \
({                                              \
        pthread_mutex_t *__lock = (lock);       \
        mutex_lock(__lock);                     \
        (exp);                                  \
        mutex_unlock(__lock);                   \
})

#define PACKED __attribute__((packed))

#if defined(URCU_HLIST_PPREV) /* See build. */
#define HLIST_PREV(node) ((node)->pprev)
#else
#define HLIST_PREV(node) ((node)->prev)
#endif

/* @types */

struct node;

struct bucket {
        struct cds_hlist_head chain;
};

struct bucketlock {
        alignas(MAX_CACHELINE) pthread_mutex_t lock;
};

struct ht {
        int                shift;
        struct bucket     *buckets;
        struct bucketlock *bucketlocks;
};

enum {
        TADDR_SIZE_MASK =              0xfull,
        TADDR_LOW0_MASK =            0x1f0ull,
        TADDR_ADDR_MASK = 0xfffffffffffe00ull,
        TADDR_REST_MASK = ~0ull & ~(TADDR_SIZE_MASK | TADDR_LOW0_MASK | TADDR_ADDR_MASK),
        TADDR_MIN_SHIFT = 9
};

struct ewma { /* Halves every epoch, see kmod(). */
        uint32_t val; /* As of the epoch cur. */
        uint32_t cur;
};

struct freelist {
        alignas(MAX_CACHELINE) pthread_mutex_t lock; /* Careful: this lock is held by rcu completion (nfini()). */
        struct cds_list_head                   head;
        int64_t                                nr;    /* Nodes on the list. */
        int64_t                                total; /* Nodes of this size in existence, on the list or not. */
};

/*
 * Nodes of all sizes share the memory of the cache. It is counted in units of the smallest node: a node of the size class
 * i takes 1 << i of them. Free nodes stay on the list of their size, and are dismantled when their memory is needed for a
 * node of another size, see pool_settle().
 */
struct pool {
        alignas(MAX_CACHELINE) _Atomic(int64_t) budget;  /* Units not taken by any node. */
        int64_t                                 limit;   /* The size of the cache in units. */
        _Atomic(uint32_t)                       active;  /* Bitmask of size classes that ever had a node. */
        _Atomic(int32_t)                        waiting; /* Length of ->claims. */
        _Atomic(int64_t)                        want;    /* Units waited for, but not yet met by forced drops, see node_clean(). */
        _Atomic(int64_t)                        bare_nr;
        alignas(MAX_CACHELINE) pthread_mutex_t  lock;    /* Protects ->claims and ->bare. Nests outside of freelist locks. */
        struct cds_list_head                    claims;  /* Threads waiting for a node, the oldest first. */
        struct cds_list_head                    bare;    /* Dismantled nodes. */
        struct freelist                         free[TADDR_SIZE_MASK + 1];
        struct ewma                             rate[TADDR_SIZE_MASK + 1];
};

enum {
        BOLT_EPOCH_SHIFT =      30,
        MAXWELL_SHIFT    =      16,
        MAX_TEMP         =    1024,
        EPOCH_DELTA      =       1,
        SCAN_RUN         = 1 << 10,
        WINDOW_SHIFT     =      16,
        CRIT_FRAC_SHIFT  =      30
};

struct maxwell_data {
        alignas(MAX_CACHELINE) _Atomic(uint32_t) cursor; /* Next hash table bucket to scan, see scan(). */
        alignas(MAX_CACHELINE) _Atomic(uint32_t) pos;    /* Next slot in window[]. */
        uint32_t                                 window[1 << WINDOW_SHIFT];
        uint32_t                                 crittemp;
        uint32_t                                 critfrac;
        uint32_t                                 delta;
        uint32_t                                 histogram[MAX_TEMP];
        pthread_t                                thread;
};

enum {
        DAEMON = 1 << 0
};

struct pageout_ctx {
        struct t2_io_ctx     *ctx;
        int                   avail;
        int                   used;
        struct cds_list_head  inflight;
        struct pageout_req   *free;
        struct t2            *mod;
        int                   idx;
        int                   cow_shift;
};

enum {
        MAX_LSN = (1ull << 62) - 1 /* So that m{in,ax}_64() work. */
};

struct pageout_req {
        struct {
                struct node        *node;
                struct pageout_req *next;
                void               *data;
                lsn_t               lsn;
                struct ioc_data    *packed; /* See iocache_pack(). */
        };
        struct rcu_head             rcu;
};

struct queue { /* Multiple producers, single consumer. */
        alignas(MAX_CACHELINE) pthread_mutex_t      lock;
        struct cds_list_head                        head;
        int                                         head_nr;
        alignas(MAX_CACHELINE) struct cds_list_head tail;
        int                                         tail_nr;
        bool                                        unordered;
};

enum { MAX_PAR = 2 };

struct shepherd {
        alignas(MAX_CACHELINE) struct queue queue;
        pthread_cond_t                      wantclean;
        pthread_cond_t                      drained; /* See sh_wait_idle_one(). */
        struct pageout_ctx                  ctx;
        lsn_t                               min;
        const lsn_t                        *par[MAX_PAR];
        bool                                idle;
        bool                                shutdown;
        bool                                note;
        pthread_t                           thread;
};

struct cache {
        alignas(MAX_CACHELINE) pthread_mutex_t lock;
        uint64_t                               bolt;
        uint64_t                               epoch_signalled;
        int                                    shift;
        bool                                   direct;
        pthread_cond_t                         want; /* Signalled periodically (on epoch change) to wake maxwelld. */
        alignas(MAX_CACHELINE) pthread_mutex_t cleanlock;
        alignas(MAX_CACHELINE) struct pool     pool;
        int                                    sh_nr;
        int                                    sh_shift;
        struct shepherd                       *sh;
        int                                    briard_nr;
        int                                    briard_shift;
        struct shepherd                       *briard;
        int                                    buhund_nr;
        int                                    buhund_shift;
        struct shepherd                       *buhund;
        struct cds_list_head                   eio;
        struct maxwell_data                    md;
        bool                                   sh_shutdown;
        bool                                   md_shutdown;
};

struct ioc_data {
        int32_t size;
        uint8_t bytes[];
};

struct ioc {
        taddr_t          addr;
        struct ioc_data *data;
};

struct ioc_aligned {
        alignas(MAX_CACHELINE) _Atomic(struct ioc) ioc;
};

struct iocache {
        int32_t             shift;
        struct ioc_aligned *entry;
        int                 level;
        size_t              bound[32];
};

struct slot;
struct node;
struct path;
struct cap;

struct sb;
struct rec_batch {
        int32_t nr;
        int32_t klen;
        int32_t vlen;
};

struct node_type_ops {
        int     (*insert)    (struct slot *, struct cap *);
        void    (*delete)    (struct slot *, struct cap *);
        int     (*replace)   (struct slot *, struct cap *); /* Optional, see rec_replace(). */
        void    (*get)       (struct slot *);
        int     (*load)      (struct node *, const struct t2_node_type *);
        bool    (*check)     (struct node *);
        int     (*make)      (struct node *, struct cap *);
        void    (*print)     (struct node *);
        void    (*fini)      (struct node *n);
        bool    (*search)    (struct node *n, struct path *p, struct slot *out);
        bool    (*can_merge) (const struct node *n0, const struct node *n1);
        int     (*can_insert)(const struct slot *s);
        bool    (*can_fit)   (const struct node *n, const struct rec_batch *del, const struct rec_batch *add);
        int32_t (*nr)        (const struct node *n);
        int32_t (*free)      (const struct node *n);
        int32_t (*nr_nolock) (const struct node *n); /* For racing readers: the result keeps get_nolock() in the node. */
        void    (*get_nolock)(struct slot *);        /* For racing readers: the record is clipped to the node. */
        void    (*replay)    (struct node *);        /* Optional: a log record was applied to the node. */
        int32_t   inline_max; /* The largest value a leaf can hold. 0: slot.ext is not supported, see @data. */
};

enum t2_initialisation_stage {
        NOTHING,
        ALLOCATED,
        THREAD_REGISTER,
        SIGNAL_INIT,
        FIELDS,
        NTYPES,
        TTYPES,
        POOL,
        HT_INIT,
        STORAGE_INIT,
        IOCACHE_INIT,
        CACHE_INIT,
        TX_INIT,
        SEG_INIT,
        LL_INIT,
        TX_RECOVER,
        LL_START
};

struct t2_node_type {
        int                         shift;
        const struct node_type_ops *ops;  /* The format of leaves... */
        const struct node_type_ops *iops; /* ... and of the other nodes. The same type can be used at all levels. */
        int16_t                     id;
        const char                 *name;
        struct t2                  *mod;
};

struct seg {
        uint64_t            id; /* Of the database, random. */
        struct node         *sb;
        struct t2_node_type  sb_ntype;
        struct t2_node_type  data_ntype;
};

struct ll_rec;
struct ll_wait;

/*
 * The logical log ring. Sequence numbers (seq) grow monotonically, a node is at seq modulo the ring size.
 *
 *     [head, tail): serialised records, not yet executed (ll_worker()),
 *     [tail, last): assigned to closed log buffers, parked, not yet serialised (ll_writer()).
 *
 * All nodes are referenced (but not locked) from ll_init() to ll_fini(). A node is locked only while it is written
 * (ll_buf_write()) or executed. reserved counts the nodes promised to transactions and to open log buffers:
 * last + reserved <= head + ring size.
 */
struct ll {
        pthread_mutex_t      lock;
        pthread_cond_t       wake;     /* For ll_worker(): tail moved or shutdown. */
        pthread_cond_t       progress; /* For ll_tx_reserve(): head moved. */
        pthread_cond_t       park;     /* For ll_writer(): a buffer is parked or stop. */
        pthread_cond_t       idle;     /* For ll_drain(): a parked buffer is serialised. */
        taddr_t              start;
        uint8_t              shift;
        bool                 inited;   /* The lock and conditions are initialised. */
        bool                 ready;    /* The nodes are loaded. */
        struct node        **nodes;
        struct ll_wait      *wait;
        int64_t              head;
        int64_t              tail;
        int64_t              last;
        int64_t              flushed;
        int64_t              reserved;
        struct cds_list_head parked;
        struct cds_list_head free;
        pthread_t            worker;
        pthread_t            writer;
        bool                 shutdown;
        bool                 writing;
        bool                 stop;
        struct t2_node_type  nt;
        struct t2_ll_user   *user[T2_LL_USER_NR];
};

struct t2 {
        alignas(MAX_CACHELINE) struct ht     ht;
        alignas(MAX_CACHELINE) struct cache  cache;
        struct iocache                       ioc;
        struct t2_te                        *te;
        uint64_t                             tick;
        uint64_t                             tick_nr;
        int                                  min_radix_level;
        struct t2_tree_type                 *ttypes[MAX_TREE_TYPE];
        struct t2_node_type                 *ntypes[MAX_NODE_TYPE];
        struct t2_storage                   *stor;
        pthread_t                            pulse;
        bool                                 shutdown;
        enum t2_initialisation_stage         stage;
        struct seg                           seg;
        struct ll                            ll;
        int32_t                              vmax; /* The largest external value, see data_vmax(). */
        void                               (*thread_init)(struct t2 *mod, const char *name);
        void                               (*thread_fini)(struct t2 *mod);
        void                               (*log)(struct t2 *mod, const char *fmt, va_list args);
};

SASSERT(MAX_TREE_HEIGHT <= 255); /* Level is 8 bit. */

struct t2_tree { /* Only one per tree. */
        struct t2_tree_type *ttype;
        taddr_t              root;
        uint32_t             id;
};

struct page;

struct slot {
        struct node   *node;
        int            idx;
        bool           ext; /* The value is a struct dref. */
        struct t2_rec  rec;
};

enum optype {
        LOOKUP,
        DELETE,
        INSERT,
        NEXT,

        OP_NR
};

struct mapel {
        int32_t l;
        int32_t delta;
};

struct radixmap {
        uint32_t      utmost;
        uint8_t       pbuf[MAX_PREFIX];
        struct t2_buf prefix;
        struct mapel  zero_sentinel;
        struct mapel  idx[256];
        int32_t       rebuild;
};

struct heads { /* Key heads of an internal node, see heads_update(). */
        struct rcu_head rcu;
        int32_t         cap;
        int32_t         plen; /* The heads start after this many bytes, common to all keys. */
        bool            valid;
        uint64_t        h[];
};

enum node_flags {
        HEARD_BANSHEE = 1u << 0,
        NOCACHE       = 1u << 1,
        DIRTY         = 1u << 2,
        PAGING        = 1u << 3,
        REPLAYED      = 1u << 4  /* Not validated after the replay yet, see cache_load(). */
};

enum ext_id {
        HDR,
        KEY,
        DIR,
        VAL,

        M_NR
};

enum {
        NREC_SHIFT   = 5,
        NREC_MASK    = MASK(NREC_SHIFT),
};

struct node {
        struct cds_hlist_node      hash;
        taddr_t                    addr;
        uint32_t                   flags;
        atomic_int                 ref;
        uint64_t                   seq;
        const struct t2_node_type *ntype;
        void                      *data;
        struct t2                 *mod;
        void                      *typedata;
        struct cds_list_head       free;
        struct radixmap           *radix;
        struct node              **hint; /* Children hints, see hint_peek(). */
        struct heads              *heads; /* Key heads, see heads_update(). */
        struct iorder             *order; /* The order of keys in the internal format. */
        lsn_t                      lsn_lo;
        lsn_t                      lsn_hi;
        uint64_t                   cookie;
        pthread_rwlock_t           lock;
        struct rcu_head            rcu;
        struct ewma                kelvin; /* Temperature. Every lookup updates it: far from the fields that lookups read. */
#if COUNTERS
        uint16_t                   dirty_nr;
#endif
#if SHADOW_CHECK_ON
        void                      *shadow; /* A copy taken by page_modify(), see page_unlock(). */
#endif
#if NREC_ENABLED
        _Atomic(uint32_t)          hand;
        struct nrec {
                uint64_t  time;
                pthread_t thread;
                char      op;
                uint64_t  seq;
        }                          nrec[1 << NREC_SHIFT];
#endif
};

#if NREC_ENABLED

static uint64_t rdtscp() {
        uint32_t lo = 0;
        uint32_t hi = 0;
        asm volatile ("rdtscp" : "=a" (lo), "=d" (hi) :: "%rcx");
        return ((uint64_t)hi << 32) | lo;
}

static void nrec(struct node *n, char op) {
        n->nrec[n->hand++ & NREC_MASK] = (struct nrec) {
                .time   = rdtscp(),
                .thread = pthread_self(),
                .op     = op,
                .seq    = n->seq
        };
}
#else
static void nrec(struct node *n, char op) {
}
#endif

enum lock_mode {
        NONE,
        READ,
        WRITE,
        HOLD   /* Locked exclusively, but not modified: ->seq is even. See path_modify(). */
};

struct ext {
        int32_t start;
        int32_t end;
};

struct cap {
        struct ext ext[M_NR];
};

struct page {
        struct node    *node;
        uint64_t        seq;
        enum lock_mode  lm;
        enum lock_mode  taken;
        struct cap      cap;
};

enum rung_flags {
        PINNED = 1ull << 0,
        ALUSED = 1ull << 1,
        SEPCHG = 1ull << 2,
        DELDEX = 1ull << 3,
        SELFSH = 1ull << 4,
        MUSTPL = 1ull << 5,
        DELEMP = 1ull << 6,
        LEFSEP = 1ull << 7,
        NOREFS = 1ull << 8  /* The brothers are not referenced, see neighbour(). */
};

enum policy_id {
        SPLIT_RIGHT, /* Knuth */
        SHIFT_RIGHT, /* Try to shift to the left and right neighbours. */

        POLICY_NR
};

struct cut { /* See @split. Records are counted as if the new one were already inserted in the leaf. */
        int32_t idx; /* The first record that does not stay in the leaf, or stays there only in part. */
        int32_t len; /* So many bytes of its value stay. */
        bool    on;
};

struct pstate {
        enum policy_id id;
        struct cut     cut;
        union {
                struct split_right {
                } sr;
                struct shift_right {
                        int32_t moved;
                } sh;
        } u;
};

struct sibling {
        struct node   *node;
        enum lock_mode lm;
};

struct rung {
        struct page    page;
        uint64_t       flags;
        int32_t        pos;
        struct page    allocated;
        struct page    brother[2];
        struct t2_buf  keyout;
        struct t2_buf  valout;
        struct pstate  pd;
        struct t2_buf  scratch;
};

struct scratch { /* A per-thread buffer, see scratch_reserve() and compact_reserve(). */
        int32_t cap;
        alignas(8) uint8_t data[];
};

enum {
        VLEN_EXT = 1 << 15, /* Set in ->vlen of odir and heap items with an external value, see @data. */
        VLEN_MAX = VLEN_EXT - 1
};

struct dref { /* The place of an external value, see @data. */
        taddr_t addr;
        int32_t size;
} PACKED;

enum {
        DONE   = 1,
        AGAIN  = 2,
        JOINED = 3 /* See delete_complete(). */
};

struct path {
        int             used;
        taddr_t         next;
        struct rung     rung[MAX_TREE_HEIGHT];
        struct t2_tree *tree;
        struct t2_rec  *rec;
        enum optype     opt;
        struct t2_tx   *tx;
        int             rc;
        struct page     newroot;
        struct page     sb;
        int             reset;
        int32_t         round;  /* Discarded rounds of cursor call-backs, see next_nolock(). */
        bool            locked; /* Iterate, or look a split record up, with locks, see traverse(). */
        int32_t         vcap;   /* LOOKUP: the caller's value buffer size, restored by path_reset(). */
        struct page     data;   /* The node of the external value. path_reset() keeps it. */
        taddr_t         load;   /* Not 0: the data node to be loaded, see data_load(). */
        struct dref     dref;   /* INSERT, DELETE: the external value, ->addr is 0 if none. */
        struct t2_buf  *big;    /* INSERT: the external value, ->rec has ->dref instead. */
        struct t2_rec   bigrec;
        struct t2_buf   bigval;
};

struct policy {
        int (*plan_insert)(struct path *p, int idx);
        int (*plan_delete)(struct path *p, int idx);
        int (*exec_insert)(struct path *p, int idx);
        int (*exec_delete)(struct path *p, int idx);
};

enum {
        NODE_MAGIX = 0x1f2e3d4c
};

struct header {
        int8_t   level;
        uint8_t  flags; /* enum split_flags. */
        uint16_t ntype;
        uint32_t magix;
        uint32_t csum;
        uint32_t treeid;
};

struct msg_ctx {
        const char *func;
        const char *file;
        int         lineno;
        const char *fmt;
};

enum dir {
        LEFT  = -1,
        RIGHT = +1
};

#if COUNTERS
struct counter_var {
        int64_t sum;
        int64_t nr;
};

struct double_var {
        double  sum;
        int64_t nr;
};

struct counters { /* Must be all 64-bit integers, see counters_fold(). */
        int64_t node;
        int64_t rlock;
        int64_t wlock;
        int64_t rcu;
        int64_t peek;
        int64_t alloc;
        int64_t alloc_pool;
        int64_t alloc_wait;
        int64_t alloc_fresh;
        int64_t alloc_convert;
        int64_t traverse;
        int64_t traverse_restart;
        int64_t plan_alloc; /* Planning left RCU to allocate... */
        int64_t plan_load;  /* ... or load a node... */
        int64_t plan_stale; /* ... and found the path changed. */
        int64_t data_make;
        int64_t data_free;
        int64_t data_load;
        int64_t delete_empty;
        int64_t delete_merge;
        int64_t delete_cousin;
        int64_t delete_sepchg;
        int64_t rec_cut;
        int64_t rec_join;
        int64_t delete_split;
        int64_t delete_root;
        int64_t delete_prefix;
        int64_t hint_hit;
        int64_t hint_miss;
        int64_t hint_stale;
        int64_t heads_hit;
        int64_t heads_miss;
        int64_t traverse_iter;
        int64_t chain;
        int64_t cookie_miss;
        int64_t cookie_hit;
        int64_t read;
        int64_t read_bytes;
        int64_t write;
        int64_t write_bytes;
        int64_t file_read;
        int64_t file_read_bytes;
        int64_t file_write;
        int64_t file_write_bytes;
        int64_t maxwell_iter;
        int64_t maxwell_wake;
        int64_t maxwell_to;
        int64_t scan;
        int64_t scan_bucket;
        int64_t scan_locked;
        int64_t scan_direct;
        int64_t wal_space;
        int64_t wal_progress;
        int64_t wal_write;
        int64_t wal_write_sync;
        int64_t wal_page_sync;
        int64_t wal_cur_aged;
        int64_t wal_snapshot;
        int64_t wal_get_ready;
        int64_t wal_get_wait;
        int64_t wal_page_write;
        int64_t wal_page_put;
        int64_t wal_page_clean;
        int64_t wal_page_none;
        int64_t wal_page_done;
        int64_t wal_log_already;
        int64_t wal_sync_log_head;
        int64_t wal_sync_log_head2;
        int64_t wal_sync_log_lo;
        int64_t wal_sync_log_want;
        int64_t wal_sync_log_time;
        int64_t wal_sync_log_skip;
        int64_t wal_page_already;
        int64_t wal_page_wal;
        int64_t wal_page_empty;
        int64_t wal_page_lo;
        int64_t wal_page_cache;
        int64_t wal_sync_page_nob;
        int64_t wal_sync_page_time;
        int64_t wal_dirty_clean;
        int64_t wal_redirty;
        int64_t malloc[MAX_ALLOC_BUCKET];
        int64_t ioc_hit;
        int64_t ioc_miss;
        int64_t ioc_put;
        int64_t ioc_conflict;
        struct counter_var time_traverse;
        struct counter_var time_complete;
        struct counter_var time_prepare;
        struct counter_var time_get;
        struct counter_var time_open;
        struct counter_var time_pool_get;
        struct counter_var shift_moved;
        struct counter_var wal_get_wait_time;
        struct counter_var wal_open_wait_time;
        struct counter_var wal_space_nr;
        struct counter_var wal_space_nob;
        struct counter_var wal_write_nob;
        struct counter_var wal_write_rate;
        struct counter_var wal_ready;
        struct counter_var wal_full;
        struct counter_var wal_inflight;
        struct counter_var wal_redirty_lsn;
        struct counter_var wal_log_sync_time;
        struct counter_var wal_page_sync_time;
        struct counter_var wal_buf_pinned;
        struct counter_var ioc_ratio;
        struct level_counters {
                int64_t traverse_hit;
                int64_t traverse_miss;
                int64_t precheck;
                int64_t allocated;
                int64_t allocated_unused;
                int64_t insert_balance;
                int64_t delete_balance;
                int64_t get;
                int64_t search;
                int64_t nospc;
                int64_t dirmove;
                int64_t insert;
                int64_t delete;
                int64_t recget;
                int64_t moves;
                int64_t compact;
                int64_t compact_nodir;
                int64_t compact_nohole;
                int64_t compact_nofit;
                int64_t compact_replace;
                int64_t hole_reuse;
                int64_t hole_scan;
                int64_t hole_push;
                int64_t hole_lost;
                int64_t reclaim;
                int64_t make;
                int64_t shift;
                int64_t shift_one;
                int64_t merge;
                int64_t sibling[2];
                int64_t page_out;
                int64_t page_already;
                int64_t page_cow;
                int64_t scan_skip_busy;
                int64_t scan_skip_hot;
                int64_t scan_busy;
                int64_t scan_put;
                int64_t radixmap_updated;
                int64_t shepherd_queued;
                int64_t shepherd_stopped;
                int64_t shepherd_dequeued;
                int64_t shepherd_cleaned;
                int64_t briard_queued;
                int64_t briard_dequeued;
                int64_t briard_wait;
                int64_t briard_wait_locked;
                int64_t buhund_queued;
                int64_t buhund_dequeued;
                int64_t buhund_wait;
                int64_t buhund_wait_locked;
                int64_t direct_put;
                struct counter_var nr;
                struct counter_var free;
                struct counter_var modified;
                struct counter_var sepcut;
                struct counter_var radixmap_left;
                struct counter_var radixmap_right;
                struct counter_var search_span;
                struct counter_var recpos;
                struct counter_var prefix;
                struct counter_var sibling_free[2];
                struct counter_var radixmap_builds;
                struct counter_var page_dirty_nr;
                struct counter_var page_lsn_diff;
                struct counter_var page_queue;
                struct counter_var tx_add[M_NR];
                struct counter_var hole_depth;
                struct counter_var hole_len;
                struct counter_var hole_listed;   /* At a compaction by odir_insert(): free bytes in listed holes, ... */
                struct counter_var hole_unlisted; /* ... in other holes, ... */
                struct counter_var hole_gap;      /* ... and between the items and the directory. */
                struct counter_var hole_short;    /* ilen - the longest listed hole, if any. */
        } l[MAX_TREE_HEIGHT];
};

struct double_counters {
        struct double_level_counters {
                struct double_var temperature;
        } l[MAX_TREE_HEIGHT];
};
#endif /* COUNTERS */

struct error_descr {
        int                   err;
        const struct msg_ctx *ctx;
        uint64_t              v0;
        uint64_t              v1;
};

struct node_ref {
        struct node *node;
        int          nr;
        void        *trace[8];
};

struct cacheinfo {
        int32_t  touched;
        int32_t  anr;
        int32_t  allocated[TADDR_SIZE_MASK + 1];
};

/* @wal_rec */

enum rec_type {
        HEADER = '<',
        COMPRS = '%',
        FOOTER = '>',
        UNDO   = 'U',
        REDO   = 'R',
        CONT   = 'c',
        LOGLOG = 'L'
};

static const int16_t REC_MAGIX = 0x1804;

/*
 * Every record starts with a 32-bit head: the rtype in the high 8 bits, the length of the data that follow the record's
 * structure in the low 24 (see wal_head()).
 */
struct wal_rec_header { /* HEADER, COMPRS and FOOTER. */
        uint32_t head;
        int16_t  magix;
        lsn_t    lsn;
        int64_t  ll;
        uint8_t  data[0];
} PACKED;

struct wal_rec_update { /* UNDO and REDO. */
        uint32_t head;
        taddr_t  node;
        int32_t  off;
        int16_t  ntype;
        uint8_t  data[0];
} PACKED;

struct wal_rec_cont { /* Another update of the node of the preceding UNDO or REDO of the same transaction. */
        uint32_t head;
        int32_t  off;
        uint8_t  data[0];
} PACKED;

struct wal_rec_ll { /* LOGLOG. */
        uint32_t head;
        int16_t  user;
        uint8_t  data[0];
} PACKED;

enum { WAL_LEN_BITS = 24 };

enum {
        BILLION = 1000000000ull
};

/* @static */

static void buf_copy(const struct t2_buf *dst, const struct t2_buf *src);
static int32_t buf_prefix(const struct t2_buf *dst, const struct t2_buf *src);
static int32_t buf_len(const struct t2_buf *b);
static int buf_cmp(const struct t2_buf *dst, const struct t2_buf *src);
static int buf_alloc(struct t2_buf *dst, struct t2_buf *src);
static void buf_free(struct t2_buf *b);
static struct t2_storage *file_storage_prep(const char *path, int32_t frag_nr);
static int scratch_reserve(struct path *p, int idx, int32_t len);
static struct t2_buf *scratch_copy(struct rung *r, const struct t2_buf *key);
static void key_save(struct rung *r, const struct t2_buf *key);
static void scratch_fini(void);
static int compact_reserve(const struct node *n);
static void *compact_area(const struct node *n);
static int32_t rec_len(const struct t2_rec *r);
static int  ht_init(struct ht *ht, int shift);
static void ht_fini(struct ht *ht);
static void ht_clean(struct ht *ht);
static uint32_t ht_bucket(struct ht *ht, taddr_t addr);
static struct cds_hlist_head *ht_head(struct ht *ht, uint32_t bucket);
static pthread_mutex_t *ht_lock(struct ht *ht, uint32_t bucket);
static struct node *ht_lookup(struct ht *ht, taddr_t addr, uint32_t bucket);
static void ht_insert(struct ht *ht, struct node *n, uint32_t bucket);
static void ht_delete(struct node *n);
static uint32_t ht_hash(taddr_t addr);
static int pool_init(struct t2 *mod, const struct t2_conf *conf);
static void pool_fini(struct t2 *mod);
static void pool_clean(struct t2 *mod);
static void pool_grow(struct t2 *mod, int64_t units);
static struct node *pool_get(struct t2 *mod, taddr_t addr, uint32_t hash);
static void pool_unget(struct t2 *mod, taddr_t addr);
static void pool_put(struct t2 *mod, struct node *n);
static struct node *bare_get(struct t2 *mod);
static void bare_put(struct t2 *mod, struct node *n);
static void node_reset(struct node *n);
static bool stress(struct pool *p, int *pressure);
static int64_t pool_have(struct pool *p);
static int val_copy(struct t2_rec *r, struct node *n, struct slot *s);
static int32_t data_vmax(const struct t2 *mod);
static int64_t rec_max(int shift);
static int64_t rec_big(int shift);
static int32_t rest_max(const struct node *n);
static struct rec_batch shift_slack(const struct node *n, struct rec_batch b);
static bool path_is_valid(const struct path *p);
static void ext_merge(struct ext *ext, int32_t start, int32_t end);
static bool rec_is_ext(struct t2_tree *t, const struct t2_rec *r);
static void data_free(struct path *p);
static void buf_clip(struct t2_buf *b, uint32_t mask, void *origin);
static void buf_clip_node(struct t2_buf *b, const struct node *n);
static bool node_seq_is_valid(const struct node *n, uint64_t expected);
static taddr_t child_search(struct node *n, struct path *p, int32_t *pos);
static taddr_t child_get(const struct node *n, int32_t pos);
static taddr_t internal_addr(const struct slot *s);
static struct node *internal_child(struct path *p, const struct node *n, int32_t pos, bool peek);
static struct node *internal_child_nolock(const struct node *n, int32_t pos);
static int32_t utmost_nolock(const struct node *n, enum dir d);
static int leaf_search(struct node *n, struct path *p, struct slot *s);
static void immanentise(const struct msg_ctx *ctx, ...) __attribute__((noreturn));
static void *mem_alloc(size_t size);
static void *mem_alloc_align(size_t size, int alignment);
static void  mem_free(void *ptr);
static uint64_t now(void);
static struct timespec *deadline(uint64_t sec, uint64_t nsec, struct timespec *out);
static int32_t max_32(int32_t a, int32_t b);
static int32_t min_32(int32_t a, int32_t b);
static int64_t max_64(int64_t a, int64_t b);
static int64_t min_64(int64_t a, int64_t b);
static int ilog2(uint32_t x);
static int mcmp(void *addr0, int32_t len0, void *addr1, int32_t len1);
static void queue_init(struct queue *q);
static void queue_fini(struct queue *q);
static void queue_put(struct queue *q, struct cds_list_head *item);
static void queue_put_locked(struct queue *q, struct cds_list_head *item);
static struct cds_list_head *queue_get(struct queue *q);
static struct cds_list_head *queue_tryget(struct queue *q);
static bool queue_is_empty(struct queue *q);
static void queue_steal(struct queue *q);
static int cacheline_size();
static uint64_t threadid(void);
static void llog(const struct msg_ctx *ctx, struct t2 *mod, ...);
static void edescr(const struct msg_ctx *ctx, int err, uint64_t a0, uint64_t a1);
static void eclear();
static void eprint(struct t2 *mod);
static void put(struct node *n);
static void put_locked(struct node *n);
static void ref(struct node *n);
static void touch(struct node *n);
static uint64_t temperature(struct node *n);
static uint64_t bolt(const struct node *n);
static struct node *peek(struct t2 *mod, taddr_t addr);
static struct node *look(struct t2 *mod, taddr_t addr);
static struct node *alloc(struct t2_tree *t, int8_t level, struct cap *cap);
static struct node *allocat(uint32_t id, int8_t level, struct t2 *mod, struct t2_node_type *ntype, taddr_t addr, struct cap *cap);
static struct node *neighbour(struct path *p, int idx, enum dir d, enum lock_mode mode, bool peekp);
static void path_add(struct path *p, struct node *n, uint64_t flags);
static bool can_insert(const struct node *n, const struct t2_rec *r);
static int rec_insert(struct node *n, int32_t idx, struct t2_rec *r, bool ext, struct cap *cap);
static void rec_delete(struct node *n, int32_t idx, struct cap *cap);
static bool keep(const struct node *n);
static int dealloc(struct node *n);
static uint8_t level(const struct node *n);
static bool is_leaf(const struct node *n);
static const struct node_type_ops *nops(const struct node *n, const struct t2_node_type *nt);
static int32_t nr(const struct node *n);
static int32_t nsize(const struct node *n);
static int32_t utmost(const struct node *n, enum dir d);
static int lock(struct node *n, enum lock_mode mode);
static void unlock(struct node *n, enum lock_mode mode);
static void unlock_unsafe(struct node *n, bool unsafe);
static void dirty(struct page *g, bool hastx);
static void radixmap_update(struct node *n);
static void heads_update(struct node *n);
static struct header *nheader(const struct node *n);
static void node_state_print(struct node *n, char state);
static void header_print(struct node *n);
static void rcu_lock();
static void rcu_unlock();
static void rcu_leave(struct path *p, struct node *extra);
static bool rcu_try(struct path *p, struct node *extra);
static bool rcu_enter(struct path *p, struct node *extra);
static void plan_leave(struct path *p, bool load);
static void ut_plan_gap(struct path *p, bool load);
static void ut_plan_enter(struct path *p, int result);
static int plan_enter(struct path *p);
static int simple_insert(struct slot *s, struct cap *cap);
static void simple_delete(struct slot *s, struct cap *cap);
static void simple_get(struct slot *s);
static void simple_get_nolock(struct slot *s);
static int32_t simple_nr_nolock(const struct node *n);
static int simple_make(struct node *n, struct cap *cap);
static int simple_load(struct node *n, const struct t2_node_type *nt);
static bool simple_check(struct node *n);
static bool simple_search(struct node *n, struct path *p, struct slot *out);
static int32_t simple_nr(const struct node *n);
static int32_t simple_free(const struct node *n);
static int simple_can_insert(const struct slot *s);
static bool simple_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add);
static int32_t simple_used(const struct node *n);
static bool simple_can_merge(const struct node *n0, const struct node *n1);
static void simple_fini(struct node *n);
static void simple_print(struct node *n);
static bool simple_invariant(const struct node *n);
static int lazy_insert(struct slot *s, struct cap *cap);
static void lazy_delete(struct slot *s, struct cap *cap);
static void lazy_get(struct slot *s);
static void lazy_get_nolock(struct slot *s);
static int32_t lazy_nr_nolock(const struct node *n);
static int lazy_load(struct node *n, const struct t2_node_type *nt);
static bool lazy_check(struct node *n);
static int lazy_make(struct node *n, struct cap *cap);
static void lazy_print(struct node *n);
static void lazy_fini(struct node *n);
static bool lazy_search(struct node *n, struct path *p, struct slot *out);
static int32_t lazy_free(const struct node *n);
static int32_t lazy_used(const struct node *n);
static bool lazy_can_merge(const struct node *n0, const struct node *n1);
static int lazy_can_insert(const struct slot *s);
static bool lazy_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add);
static int32_t lazy_nr (const struct node *n);
/* The heap format shares the directory and the items with odir. */
static int32_t internal_free(const struct node *n);
static int32_t internal_nr(const struct node *n);
static bool internal_can_merge(const struct node *n0, const struct node *n1);
static int internal_can_insert(const struct slot *s);
static bool internal_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add);
static int internal_insert(struct slot *s, struct cap *cap);
static void internal_delete(struct slot *s, struct cap *cap);
static int internal_replace(struct slot *s, struct cap *cap);
static void internal_get(struct slot *s);
static int32_t internal_nr_nolock(const struct node *n);
static void internal_get_nolock(struct slot *s);
static int internal_load(struct node *n, const struct t2_node_type *nt);
static bool internal_check(struct node *n);
static int internal_make(struct node *n, struct cap *cap);
static void internal_print(struct node *n);
static void internal_fini(struct node *n);
static bool internal_search(struct node *n, struct path *p, struct slot *out);
static int heap_insert(struct slot *s, struct cap *cap);
static void heap_delete(struct slot *s, struct cap *cap);
static int heap_replace(struct slot *s, struct cap *cap);
static int heap_load(struct node *n, const struct t2_node_type *nt);
static int heap_make(struct node *n, struct cap *cap);
static bool heap_can_merge(const struct node *n0, const struct node *n1);
static void heap_get(struct slot *s);
static void heap_get_nolock(struct slot *s);
static int32_t heap_nr_nolock(const struct node *n);
static bool heap_check(struct node *n);
static void heap_print(struct node *n);
static void heap_fini(struct node *n);
static bool heap_search(struct node *n, struct path *p, struct slot *out);
static int32_t heap_free(const struct node *n);
static int32_t heap_nr(const struct node *n);
static int heap_can_insert(const struct slot *s);
static bool heap_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add);
static int odir_insert(struct slot *s, struct cap *cap);
static void odir_delete(struct slot *s, struct cap *cap);
static int odir_replace(struct slot *s, struct cap *cap);
static void odir_get(struct slot *s);
static void odir_get_nolock(struct slot *s);
static int32_t odir_nr_nolock(const struct node *n);
static int odir_load(struct node *n, const struct t2_node_type *nt);
static bool odir_check(struct node *n);
static int odir_make(struct node *n, struct cap *cap);
static void odir_print(struct node *n);
static void odir_fini(struct node *n);
static bool odir_search(struct node *n, struct path *p, struct slot *out);
static int32_t odir_free(const struct node *n);
static int32_t odir_used(const struct node *n);
static bool odir_can_merge(const struct node *n0, const struct node *n1);
static int odir_can_insert(const struct slot *s);
static bool odir_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add);
static int32_t odir_nr (const struct node *n);
static void range_print(void *orig, int32_t nsize, void *start, int32_t nob);
static int shift(struct page *d, struct page *s, const struct slot *insert, enum dir dir);
static int shift_one(struct page *dp, struct page *sp, enum dir dir);
static int merge(struct page *d, struct page *s, enum dir dir);
static void tree_type_register(struct t2 *mod, struct t2_tree_type *ttype);
static void tree_type_degister(struct t2_tree_type *ttype);
static void node_type_register(struct t2 *mod, struct t2_node_type *ntype);
static void node_type_degister(struct t2_node_type *ntype);
static struct t2_buf *ptr_buf(struct node *n, struct t2_buf *b);
static struct t2_buf *addr_buf(taddr_t *addr, struct t2_buf *b);
static int txadd_code(struct node *n, struct t2_txrec *txr, int pos, int32_t code, int32_t *nob);
static int txadd(struct page *g, struct t2_txrec *txr, int pos, int32_t *nob);
static struct t2_tx *wal_make(struct t2_te *te);
static int  wal_init    (struct t2_te *engine, struct t2 *mod);
static int  wal_recover (struct t2_te *engine);
static void wal_quiesce (struct t2_te *engine);
static void wal_fini    (struct t2_te *engine);
static void wal_destroy (struct t2_te *engine);
static int  wal_diff    (struct t2_te *engine, struct t2_tx *trax, int nr, struct t2_tx_updates *u, int32_t rtype);
static int  wal_ante    (struct t2_te *engine, struct t2_tx *trax, int nr, struct t2_tx_updates *u);
static int  wal_post    (struct t2_te *engine, struct t2_tx *trax, int nr, struct t2_tx_updates *u);
static int  wal_open    (struct t2_te *engine, struct t2_tx *trax);
static void wal_close   (struct t2_te *engine, struct t2_tx *trax);
static int  wal_wait    (struct t2_te *engine, struct t2_tx *trax, bool force);
static void wal_wait_for(struct t2_te *engine, lsn_t lsn, bool force);
static void wal_done    (struct t2_te *engine, struct t2_tx *trax);
static bool wal_pinned  (const struct t2_te *engine, struct t2_node *n);
static bool wal_throttle(const struct t2_te *engine, struct t2_node *n);
static bool wal_stop    (struct t2_te *engine, struct t2_node *n);
static void wal_clean   (struct t2_te *engine, struct t2_node **nodes, int nr);
static void wal_maxpaged(struct t2_te *engine, lsn_t min);
static lsn_t wal_floor(struct t2_te *engine);
static int32_t wal_room(const struct t2_te *engine);
static void wal_print   (struct t2_te *engine);
static void wal_pulse   (struct t2 *mod);
static void wal_compression_set(struct t2_te *engine, int level);
static lsn_t wal_lsn(struct t2_te *engine);
static bool wal_is(const struct t2_te *engine);
static bool wal_is_valid(const struct t2_te *engine);
static void wal_tx_unreserve(struct t2 *mod, struct t2_tx *tx);
static void wal_tx_attach(struct t2 *mod, struct t2_tx *tx, int32_t nob, struct t2_txrec *txr, int32_t nr);
static int  wal_ll_reserve(struct t2_te *engine, struct t2_tx *trax, int32_t nodes);
static void wal_ll_add    (struct t2_te *engine, struct t2_tx *trax, int16_t user, const struct t2_buf *rec);
static struct t2_te *wal_prep  (const char *logname, int nr_bufs, int buf_size, int32_t flags, int workers, int log_shift, double log_sleep,
                                uint64_t age_limit, uint64_t sync_age, uint64_t sync_nob, lsn_t max_log, int reserve_quantum,
                                int threshold_paged, int threshold_page, int threshold_log_syncd, int threshold_log_sync, int ready_lo, bool directio, bool crc);
static void cap_print(const struct cap *cap);
static void cap_init(struct cap *cap, uint32_t size);
static void cap_normalise(struct cap *cap, uint32_t size);
static void page_cap_init(struct page *g, struct t2_tx *tx);
static void counters_check(struct t2 *mod);
static void counters_print(uint64_t flags);
static void counters_clear();
static void counters_fold();
static void path_print(struct path *p) ATTRIBUTE_RETAIN;
static void nprint(struct node *n) ATTRIBUTE_RETAIN;
static void buf_print(const struct t2_buf *buf) ATTRIBUTE_RETAIN;
static bool is_sorted(struct node *n);
static void *pulse(void *arg);
static int signal_init(void);
static void signal_fini(void);
static void stacktrace(void);
static void debugger_attach(void);
static void os_stats_print(void);
static int lookup(struct t2_tree *t, struct t2_rec *r);
static int insert(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx);
static int delete(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx);
static int iocache_init(struct iocache *ioc, int32_t shift);
static void iocache_fini(struct iocache *ioc);
static struct ioc_data *iocache_pack(struct iocache *ioc, taddr_t addr, const void *src);
static void iocache_publish(struct iocache *ioc, taddr_t addr, struct ioc_data *data);
static void iocache_del(struct iocache *ioc, taddr_t addr);
static int iocache_get(struct iocache *ioc, struct node *n);
static void iocache_thread_init(void);
static void iocache_thread_fini(void);
static int seg_init(struct seg *s, struct t2 *mod, bool make);
static void seg_fini(struct seg *s);
static void seg_root_mod(struct seg *s, uint32_t id, taddr_t root, struct cap *cap);
static int seg_root_add(struct seg *s, taddr_t root, struct cap *cap, uint32_t *id);
static taddr_t seg_root_get(struct seg *s, uint32_t id);
static bool seg_root_valid(uint32_t id);
static int ll_init(struct t2 *mod, const struct t2_conf *conf, bool mkfs);
static int ll_start(struct t2 *mod, bool mkfs);
static void ll_stop(struct t2 *mod);
static void ll_destroy(struct t2 *mod);
static int mkfs_sync(struct t2 *mod);
static void ll_fini(struct t2 *mod);
static bool cookie_is_valid(const struct t2_cookie *k);
static void cookie_invalidate(uint64_t *addr);
static void cookie_make(uint64_t *addr);
static void cookie_complete(struct path *p, struct node *n);
static void cookie_load(uint64_t *addr, struct t2_cookie *k);
static void mutex_adaptive_init(pthread_mutex_t *lock);
static void mutex_lock(pthread_mutex_t *lock);
static void mutex_unlock(pthread_mutex_t *lock);
static int thread_start(pthread_t *thread, void *(*func)(void *), void *arg);
static void cache_clean(struct t2 *mod);
static int64_t cache_used_at(struct cache *c, int i);
static int64_t cache_used(struct cache *c);
static void *maxwelld(void *data);
static void *shepherd(void *data);
static void *briard(void *data);
static void *buhund(void *arg);
static void buhund_page(struct shepherd *self, struct node *n);
static void pageout_drain(struct pageout_ctx *ctx);
static int pageout_ctx_init(struct pageout_ctx *ctx, struct t2 *mod, int queue, int idx, int cow_shift);
static void pageout_ctx_fini(struct pageout_ctx *ctx);
static int sh_init(struct shepherd *sh, struct t2 *mod, int idx, int cow_shift, int queue);
static void sh_fini(struct shepherd *sh);
static void sh_add(struct t2 *mod, struct node **n, int nr);
static void sh_broadcast(struct t2 *mod);
static void sh_signal(struct shepherd *sh);
static void sh_print(const struct shepherd *sh);
static int32_t scan(struct t2 *mod, int32_t nr, struct maxwell_data *md, int32_t crit, int32_t frac);
static bool is_hotter(int32_t t, int32_t crit, int32_t frac, int32_t pos);
static int cache_init(struct t2 *mod, const struct t2_conf *conf);
static void cache_fini(struct t2 *mod);
static void cache_sync(struct t2 *mod);
static void cache_pulse(struct t2 *mod);
static int pageout(struct node *n, struct pageout_ctx *ctx);
static void kmod(struct ewma *a, uint32_t t, int32_t nr);
static uint64_t kavg(const struct ewma *a, uint32_t t);
static uint32_t krate(const struct ewma *a, uint32_t t);
static void ref_add(struct node *n);
static void ref_del(struct node *n);
static void ref_print(void);
static int cds_list_length(const struct cds_list_head *head);
static bool cds_list_contains(const struct cds_list_head *head, const struct cds_list_head *item);

static const char version[]  = VERSION;
static const char git_head[] = GIT_HEAD;
static const char md5_sum[]  = MD5_SUM;
static const char cc_ver[]   = CC_VER;
static const char uname[]    = UNAME;
static const char cflags[]   = CFLAGS;
static const char ldflags[]  = LDFLAGS;

#if COUNTERS
static __thread struct counters __t_counters = {};
static __thread struct double_counters __d_counters = {};
static struct counters __g_counters = {};
static struct double_counters __G_counters = {};
static pthread_mutex_t __g_counters_lock = PTHREAD_MUTEX_INITIALIZER;
#endif
static __thread struct error_descr estack[MAX_ERR_DEPTH] = {};
static __thread int edepth = 0;
static __thread bool thread_registered = false;
static __thread struct cacheinfo ci = {};
static __thread volatile struct {
        volatile jmp_buf *buf;
} addr_check = {};
static __thread int shepherd_hand;
static __thread struct scratch *scratch[MAX_TREE_HEIGHT]; /* Allocated lazily, see scratch_reserve(). */
static __thread struct scratch *compact_scratch; /* See compact_reserve(). */
static __thread struct scratch *glue; /* See glue_get(). */

static struct node_type_ops simple_ops;
static struct node_type_ops lazy_ops;
static struct node_type_ops odir_ops;
static struct node_type_ops heap_ops;
static struct node_type_ops internal_ops;
static char *argv0;

static bool next_stage(struct t2 *mod, bool success, enum t2_initialisation_stage stage) {
        if (LIKELY(success)) {
                if (stage > 0) {
                        ASSERT(mod->stage == stage - 1);
                        mod->stage = stage;
                }
        } else {
                t2_fini(mod);
        }
        return !success;
}

#define NEXT_STAGE(mod, result, stage)                                                    \
({                                                                                        \
        typeof(result) __result = (result);                                               \
        if (__result != 0) {                                                              \
                LOG(mod, "Initialisation failed at stage %i with %lli.", stage, (long long)__result); \
                eprint(mod);                                                              \
        }                                                                                 \
        if (next_stage((mod), __result == 0, (stage))) {                                  \
                return EPTR(__result);                                                    \
        }                                                                                 \
})

enum {
        STEAL = 1 << 0, /* Undo needed. */
        FORCE = 1 << 1, /* Redo not needed. */
        MAKE  = 1 << 2, /* Delete existing log. */
        KEEP  = 1 << 3, /* Do not truncate the log on finalisation. */
        FILL  = 1 << 4  /* Pre-fill the journal. */
};

enum {
        SB_SHIFT    = 15, /* 32KB */
        SB_SIZE     = 1 << SB_SHIFT,
        WAL_BUF_MIN = 2 * SB_SIZE, /* mkfs logs the entire super-block in one group. */
        /*
         * The minimal size of the log, in reservations. A client that waits in t2_ll_reserve() holds one reservation. The
         * logical log worker, which it waits for, needs another. There must be more, if many clients wait at once.
         */
        WAL_LOG_MIN = 4
};

enum {
        DEFAULT_CSHIFT                  =         22,
        DEFAULT_MIN_RADIX_LEVEL         =          2,
        DEFAULT_SHEPHERD_SHIFT          =          3,
        DEFAULT_BRIARD_SHIFT            =          3,
        DEFAULT_BUHUND_SHIFT            =          3,
        DEFAULT_DIRECT                  =       true,
        DEFAULT_WAL_NR_BUFS             =        200,
        DEFAULT_WAL_BUF_SIZE            = 1ull << 20,
        DEFAULT_WAL_FLAGS               =          0,
        DEFAULT_WAL_WORKERS             =        201,
        DEFAULT_WAL_LOG_NR              = 1ull <<  8,
        DEFAULT_WAL_SYNC_NOB            = 1ull <<  4,
        DEFAULT_WAL_LOG_SIZE            = 1ull << 16,
        DEFAULT_WAL_RESERVE_QUANTUM     =         64,
        DEFAULT_WAL_THRESHOLD_PAGED     =        512,
        DEFAULT_WAL_THRESHOLD_PAGE      =        128,
        DEFAULT_WAL_THRESHOLD_LOG_SYNCD =         64,
        DEFAULT_WAL_THRESHOLD_LOG_SYNC  =         32,
        DEFAULT_WAL_READY_LO            =         -1,
        DEFAULT_WAL_DIRECTIO            = HAS_O_DIRECT,
        DEFAULT_WAL_CRC                 =      false
};

const double DEFAULT_WAL_LOG_SLEEP = 1.0;
const double DEFAULT_WAL_AGE_LIMIT = 2.0;
const double DEFAULT_WAL_SYNC_AGE  = 0.1;

#define DECIDE(flags, ...) do {                                 \
        if (flags & (T2_INIT_EXPLAIN|T2_INIT_VERBOSE)) {        \
                printf(__VA_ARGS__);                            \
        }                                                       \
} while (0)

#define CONFLICT(flags, ...) ({ DECIDE(flags, __VA_ARGS__); return EPTR(-EINVAL); })
#define SET(flags, obj, field, val, fmt, reason) ({ (obj)->field = (val); DECIDE(flags, "Set %-40s to: %20" fmt " (" reason ").\n", #field, (obj)->field); })
#define SETIF0(flags, obj, field, val, fmt, reason) ({ ((obj)->field == 0) ? SET(flags, obj, field, val, fmt, reason) : (void)0; })
#define SETIF0DEFAULT(flags, obj, field, val, fmt) SETIF0(flags, obj, field, val, fmt, "default")
#define ENABLED(swtch) do { if (swtch) { DECIDE(flags, "Enabled:  " #swtch "\n"); } } while (0)
#define SWITCH(swtch) DECIDE(flags, "%s " #swtch "\n", (swtch) ? "Enabled: " : "Disabled:")

static bool conf_is_valid(const struct t2_conf *conf) {
        return  conf->hshift > 0 && conf->cshift > 0 && conf->ishift >= 0 && conf->min_radix_level >= 0 && conf->scan_run >= 0 &&
                /* Each queue feeds a non-empty set of queues of the next level, see sh_init(). */
                0 <= conf->cache_shepherd_shift && conf->cache_shepherd_shift <= conf->cache_briard_shift &&
                conf->cache_briard_shift <= conf->cache_buhund_shift && conf->cache_shepherd_shift + conf->cache_briard_shift <= 32;
}

struct t2 *t2_init_with(uint64_t flags, struct t2_param *param) {
        struct t2 *mod;
        if (param->no_te != (param->conf.te == NULL && param->te_type == NULL)) {
                CONFLICT(flags, "no_te and te are specified.");
        }
        if ((param->conf.te != NULL || param->te_type == NULL || strcmp(param->te_type, "wal")) &&
            (param->wal_logname != NULL || param->wal_nr_bufs != 0 || param->wal_buf_size != 0 || param->wal_flags != 0 ||
             param->wal_workers != 0 || param->wal_log_nr != 0 || param->wal_log_sleep != 0 ||
             param->wal_age_limit != 0 || param->wal_sync_age != 0 || param->wal_sync_nob != 0 ||
             param->wal_log_size != 0 || param->wal_reserve_quantum != 0 ||
             param->wal_threshold_paged != 0 || param->wal_threshold_page != 0 || param->wal_threshold_log_syncd != 0 || param->wal_threshold_log_sync)) {
                CONFLICT(flags, "wal parameters set, but transaction engine is not wal or pre-configured.");
        }
        if (param->conf.storage != NULL) {
                if (param->storage_type != NULL || param->file_storage_path != NULL || param->file_storage_frag_nr != 0) {
                        CONFLICT(flags, "Both storage and storage parameters are specified.");
                }
        } else {
                SETIF0DEFAULT(flags, param, storage_type, "file", "s");
                if (!strcmp(param->storage_type, "file")) {
                        struct t2_storage *storage;
                        SETIF0DEFAULT(flags, param, file_storage_path, "./pages/p", "s");
                        storage = file_storage_prep(param->file_storage_path, param->file_storage_frag_nr);
                        if (storage == NULL) {
                                CONFLICT(flags, "file_storage_frag_nr is not supported.");
                        }
                        SET(flags, param, conf.storage, storage, "p", "file storage");
                } else {
                        CONFLICT(flags, "only \"file\" storage type is supported.");
                }
        }
        SETIF0DEFAULT(flags, param, conf.cshift,                DEFAULT_CSHIFT,          "d");
        SETIF0       (flags, param, conf.hshift,                param->conf.cshift,      "d", "sized to cache");
        SETIF0       (flags, param, conf.ishift,                param->conf.cshift,      "d", "sized to cache");
        SETIF0DEFAULT(flags, param, conf.min_radix_level,       DEFAULT_MIN_RADIX_LEVEL, "d");
        SETIF0DEFAULT(flags, param, conf.cache_shepherd_shift,  DEFAULT_SHEPHERD_SHIFT,  "d");
        SETIF0DEFAULT(flags, param, conf.cache_briard_shift,    DEFAULT_BRIARD_SHIFT,    "d");
        SETIF0DEFAULT(flags, param, conf.cache_buhund_shift,    DEFAULT_BUHUND_SHIFT,    "d");
        SETIF0DEFAULT(flags, param, conf.cache_direct,          DEFAULT_DIRECT,          "d");
        if (param->conf.cache_buhund_shift < param->conf.cache_briard_shift) {
                CONFLICT(flags, "buhund shift is less than briard shift.");
        }
        if (param->conf.cache_briard_shift < param->conf.cache_shepherd_shift) {
                CONFLICT(flags, "briard shift is less than shepherd shift.");
        }
        if (!conf_is_valid(&param->conf)) {
                CONFLICT(flags, "invalid cache parameters.");
        }
        /* Last: wal_prep() deletes the old log. */
        if (param->conf.te != NULL) {
                if (param->te_type != NULL) {
                        CONFLICT(flags, "Both te type and te are specified.");
                }
        } else if (!param->no_te) {
                SETIF0DEFAULT(flags, param, te_type, "wal", "s");
                if (!strcmp(param->te_type, "wal")) {
                        struct t2_te *te;
                        SETIF0DEFAULT(flags, param, wal_logname,              "log",                             "s");
                        SETIF0DEFAULT(flags, param, wal_nr_bufs,              DEFAULT_WAL_NR_BUFS,               "d");
                        SETIF0DEFAULT(flags, param, wal_buf_size,             DEFAULT_WAL_BUF_SIZE,              "d");
                        SETIF0DEFAULT(flags, param, wal_flags,                DEFAULT_WAL_FLAGS,                 "d");
                        SETIF0DEFAULT(flags, param, wal_workers,              DEFAULT_WAL_WORKERS,               "d");
                        SETIF0DEFAULT(flags, param, wal_log_nr,               DEFAULT_WAL_LOG_NR,                "d");
                        SETIF0DEFAULT(flags, param, wal_log_sleep,            DEFAULT_WAL_LOG_SLEEP,             "f");
                        SETIF0DEFAULT(flags, param, wal_age_limit,            DEFAULT_WAL_AGE_LIMIT,             "f");
                        SETIF0DEFAULT(flags, param, wal_sync_age,             DEFAULT_WAL_SYNC_AGE,              "f");
                        SETIF0DEFAULT(flags, param, wal_sync_nob,             DEFAULT_WAL_SYNC_NOB,              PRId64);
                        SETIF0DEFAULT(flags, param, wal_log_size,             DEFAULT_WAL_LOG_SIZE,              PRId64);
                        SETIF0DEFAULT(flags, param, wal_reserve_quantum,      DEFAULT_WAL_RESERVE_QUANTUM,       "d");
                        SETIF0DEFAULT(flags, param, wal_threshold_paged,      DEFAULT_WAL_THRESHOLD_PAGED,       "d");
                        SETIF0DEFAULT(flags, param, wal_threshold_page,       DEFAULT_WAL_THRESHOLD_PAGE,        "d");
                        SETIF0DEFAULT(flags, param, wal_threshold_log_syncd,  DEFAULT_WAL_THRESHOLD_LOG_SYNCD,   "d");
                        SETIF0DEFAULT(flags, param, wal_threshold_log_sync,   DEFAULT_WAL_THRESHOLD_LOG_SYNC,    "d");
                        SETIF0DEFAULT(flags, param, wal_ready_lo,             DEFAULT_WAL_READY_LO,              "d");
                        SETIF0DEFAULT(flags, param, wal_directio,             DEFAULT_WAL_DIRECTIO,              "d");
                        SETIF0DEFAULT(flags, param, wal_crc,                  DEFAULT_WAL_CRC,                   "d");
                        if (param->wal_flags & ~(KEEP|FILL)) { /* MAKE is set by t2_conf::make, the rest are not implemented. */
                                CONFLICT(flags, "unsupported wal_flags.");
                        }
                        if (param->wal_log_nr & (param->wal_log_nr - 1)) {
                                CONFLICT(flags, "wal_log_nr is not a power of 2.");
                        }
                        if (param->wal_log_size & (param->wal_log_size - 1)) {
                                CONFLICT(flags, "wal_log_size is not a power of 2.");
                        }
                        if (param->wal_log_size < param->wal_log_nr) {
                                CONFLICT(flags, "wal_log_size is less than wal_log_nr.");
                        }
                        if (param->wal_log_size / WAL_LOG_MIN < param->wal_reserve_quantum) {
                                CONFLICT(flags, "wal_log_size is too small for wal_reserve_quantum.");
                        }
                        if (param->wal_buf_size & (param->wal_buf_size - 1)) {
                                CONFLICT(flags, "wal_buf_size is not a power of 2.");
                        }
                        if (param->wal_buf_size < WAL_BUF_MIN) {
                                CONFLICT(flags, "wal_buf_size is too small for the super-block.");
                        }
                        if (param->wal_directio && !HAS_O_DIRECT) {
                                CONFLICT(flags, "O_DIRECT requested, but not supported.");
                        }
                        /* A new storage needs a new log. mkfs uses transactions, so the log is started early, see wal_init(). */
                        te = wal_prep(param->wal_logname, param->wal_nr_bufs, param->wal_buf_size,
                                      param->wal_flags | (TRANSACTIONS && param->conf.make ? MAKE : 0), param->wal_workers,
                                      ilog2(param->wal_log_nr), param->wal_log_sleep, BILLION * param->wal_age_limit, BILLION * param->wal_sync_age, param->wal_sync_nob, param->wal_log_size, param->wal_reserve_quantum,
                                      param->wal_threshold_paged, param->wal_threshold_page, param->wal_threshold_log_syncd, param->wal_threshold_log_sync, param->wal_ready_lo, param->wal_directio, param->wal_crc);
                        if (EISERR(te)) {
                                return EPTR(te);
                        }
                        wal_compression_set(te, param->wal_compression);
                        SET(flags, param, conf.te, te, "p", "wal_prep()");
                } else {
                        CONFLICT(flags, "only \"wal\" te type is supported.");
                }
        }
        ENABLED(DEBUG);
        ENABLED(COUNTERS);
        ENABLED(EXPENSIVE_ASSERTS_ON);
        ENABLED(REF_DEBUG);
        ENABLED(NODE_LOGGING);
        ENABLED(NREC_ENABLED);
        ENABLED(SHADOW_CHECK_ON);
        ENABLED(!TRANSACTIONS);
        ENABLED(!IOCACHE);
        SWITCH(HAS_DEFAULT_FORMAT);
        SWITCH(DEFAULT_TE);
        mod = t2_init(&param->conf);
        if (EISERR(mod) && (flags & T2_INIT_VERBOSE)) {
                t2_error_print(NULL);
                printf("t2_init() failed: (%s) %d.", strerror(-ERRCODE(mod)), -ERRCODE(mod));
        }
        return mod;
}

#undef DECIDE
#undef CONFLICT
#undef SET
#undef SETIF0
#undef ENABLED
#undef SWITCH

enum {
        IO_QUEUE = /* TODO: Make this a parameter. */
#if USE_URING || !defined(AIO_LISTIO_MAX)
        1024
#else
        AIO_LISTIO_MAX / 2
#endif
};

struct t2 *t2_init(const struct t2_conf *conf) {
        struct t2           *mod;
        struct cache        *c;
        ASSERT(cacheline_size() / MAX_CACHELINE * MAX_CACHELINE == cacheline_size());
        ASSERT(conf->te == NULL || !DEFAULT_TE || wal_is(conf->te)); /* See TXCALL(). */
        if (!conf_is_valid(conf) || (conf->te != NULL && !wal_is_valid(conf->te))) {
                return EPTR(-EINVAL);
        }
        mod = mem_alloc_align(sizeof *mod, alignof(struct t2));
        if (mod == NULL) {
                mem_free(mod);
                return EPTR(-ENOMEM);
        }
        mod->stage = ALLOCATED;
        mod->thread_init = conf->thread_init;
        mod->thread_fini = conf->thread_fini;
        mod->log         = conf->log;
        t2_thread_register(mod, NULL);
        eclear();
        next_stage(mod, true, THREAD_REGISTER);
        NEXT_STAGE(mod, signal_init(), SIGNAL_INIT);
        c = &mod->cache;
        c->shift = conf->cshift;
        NEXT_STAGE(mod, -pthread_mutex_init(&c->lock, NULL), 0);
        NEXT_STAGE(mod, -thread_start(&mod->pulse, &pulse, mod), 0);
        NEXT_STAGE(mod, -pthread_cond_init(&c->want, NULL), 0);
        mod->stor            = conf->storage;
        mod->te              = conf->te;
        mod->min_radix_level = conf->min_radix_level;
        c->direct            = conf->cache_direct;
        if (conf->make) { /* Before the log is started. */
                NOFAIL(getentropy(&mod->seg.id, sizeof mod->seg.id));
        }
        next_stage(mod, true, FIELDS);
        for (struct t2_node_type **nt = conf->ntypes; *nt != NULL; ++nt) {
                node_type_register(mod, *nt);
        }
        next_stage(mod, true, NTYPES);
        for (struct t2_tree_type **tt = conf->ttypes; *tt != NULL; ++tt) {
                tree_type_register(mod, *tt);
        }
        next_stage(mod, true, TTYPES);
        NEXT_STAGE(mod, pool_init(mod, conf), POOL);
        NEXT_STAGE(mod, ht_init(&mod->ht, conf->hshift), HT_INIT);
        NEXT_STAGE(mod, SCALL(mod, init, conf->make), STORAGE_INIT);
        NEXT_STAGE(mod, iocache_init(&mod->ioc, conf->ishift), IOCACHE_INIT);
        NEXT_STAGE(mod, cache_init(mod, conf), CACHE_INIT);
        NEXT_STAGE(mod, TXCALL(conf->te, init(conf->te, mod)), TX_INIT);
        /* The super-block and the logical log are set up before the replay, which appends to the logical log. */
        NEXT_STAGE(mod, seg_init(&mod->seg, mod, conf->make), SEG_INIT);
        NEXT_STAGE(mod, ll_init(mod, conf, conf->make), LL_INIT);
        NEXT_STAGE(mod, conf->make ? mkfs_sync(mod) : 0, 0);
        NEXT_STAGE(mod, TXCALL(conf->te, recover(conf->te)), TX_RECOVER);
        NEXT_STAGE(mod, ll_start(mod, conf->make), LL_START);
        return mod;
}

void t2_fini(struct t2 *mod) {
        struct cache *c  = &mod->cache;
        struct t2_te *te = mod->te;
        eclear();
        urcu_memb_barrier();
        cache_sync(mod);
        counters_fold();
        mod->shutdown = true;
        switch (mod->stage) {
        case LL_START:
                ll_stop(mod);
                __attribute__((fallthrough));
        case TX_RECOVER: /* Quiesce first: closing the last groups writes their logical log summaries. */
                TXCALL(mod->te, quiesce(mod->te));
                __attribute__((fallthrough));
        case LL_INIT:
                ll_fini(mod);
                __attribute__((fallthrough));
        case SEG_INIT:
                seg_fini(&mod->seg);
                __attribute__((fallthrough));
        case TX_INIT:
                TXCALL(mod->te, quiesce(mod->te)); /* After a failure in mkfs; redundant after TX_RECOVER. */
                TXCALL(mod->te, fini(mod->te));
                __attribute__((fallthrough));
        case CACHE_INIT:
                cache_fini(mod);
                ll_destroy(mod);
                if (te != NULL) {
                        te->destroy(te); /* Call directly, because mod->te is NULL already. */
                }
                __attribute__((fallthrough));
        case IOCACHE_INIT:
                iocache_fini(&mod->ioc);
                __attribute__((fallthrough));
        case STORAGE_INIT:
                SCALL(mod, fini);
                __attribute__((fallthrough));
        case HT_INIT:
                urcu_memb_barrier(); /* Nodes were evicted until cache_fini() stopped maxwelld: wait for free_callback(). */
                ht_clean(&mod->ht);
                ht_fini(&mod->ht);
                __attribute__((fallthrough));
        case POOL:
                pool_clean(mod);
                pool_fini(mod);
                __attribute__((fallthrough));
        case TTYPES:
                for (int i = 0; i < ARRAY_SIZE(mod->ttypes); ++i) {
                        if (mod->ttypes[i] != NULL) {
                                tree_type_degister(mod->ttypes[i]);
                        }
                }
                __attribute__((fallthrough));
        case NTYPES:
                for (int i = 0; i < ARRAY_SIZE(mod->ntypes); ++i) {
                        if (mod->ntypes[i] != NULL) {
                                node_type_degister(mod->ntypes[i]);
                        }
                }
                __attribute__((fallthrough));
        case FIELDS:
                pthread_join(mod->pulse, NULL);
                NOFAIL(pthread_cond_destroy(&c->want));
                NOFAIL(pthread_mutex_destroy(&c->lock));
                __attribute__((fallthrough));
        case SIGNAL_INIT:
                signal_fini();
                __attribute__((fallthrough));
        case THREAD_REGISTER:
                t2_thread_degister(mod);
                __attribute__((fallthrough));
        case ALLOCATED:
                mem_free(mod);
                __attribute__((fallthrough));
        case NOTHING:
                ;
        }
}

uint64_t t2_stats_flags_parse(const char *s) {
        static const uint64_t bits[256] = {
                ['t'] = T2_SF_TREE,
                ['m'] = T2_SF_MAXWELL,
                ['s'] = T2_SF_SHEPHERD,
                ['i'] = T2_SF_IO,
                ['M'] = T2_SF_MALLOC,
                ['p'] = T2_SF_POOL,
                ['x'] = T2_SF_TX,
                ['o'] = T2_SF_OS,
                ['c'] = T2_SF_COUNTERS,
                ['h'] = T2_SF_HASH,
                ['*'] = ~0ull
        };
        uint64_t flags = 0;
        for (; *s != 0; ++s) {
                flags |= bits[(uint8_t)*s];
        }
        return flags;
}

static void sh_array_print(struct shepherd *sh, int nr) {
        for (int i = 0; i < nr; ++i) {
                sh_print(&sh[i]);
                if ((i & 3) == 3 && i < nr - 1) {
                        printf("\n          ");
                }
        }
}

void t2_stats_print(struct t2 *mod, uint64_t flags) {
        struct cache *c = &mod->cache;
        if (flags & T2_SF_TREE) {
                printf("\n%15s bolt: %8"PRId64, "cache:", c->bolt);
        }
        if (flags & T2_SF_POOL) {
                int hist_buckets = ilog2(ARRAY_SIZE(c->md.histogram)) + 1;
                printf("\n%15s", "free-lists:");
                for (int i = 0; i < ARRAY_SIZE(c->pool.free); ++i) {
                        printf(" %8i", i);
                }
                printf("\n%15s", "used:");
                for (int i = 0; i < ARRAY_SIZE(c->pool.free); ++i) {
                        printf(" %8"PRId64, cache_used_at(c, i));
                }
                printf("\n%15s", "free:");
                for (int i = 0; i < ARRAY_SIZE(c->pool.free); ++i) {
                        printf(" %8"PRId64, c->pool.free[i].nr);
                }
                printf("\n%15s", "rate:");
                for (int i = 0; i < ARRAY_SIZE(c->pool.free); ++i) {
                        printf(" %8"PRId32, krate(&c->pool.rate[i], c->bolt >> MAXWELL_SHIFT));
                }
                printf("\n%15s limit: %"PRId64" budget: %"PRId64" waiting: %i bare: %"PRId64, "units:", c->pool.limit,
                       atomic_load(&c->pool.budget), atomic_load(&c->pool.waiting), atomic_load(&c->pool.bare_nr));
                {
                        int  pressure      = 0;
                        bool underpressure = stress(&c->pool, &pressure);
                        printf(" pressure: %i%s", pressure, underpressure ? "*" : "");
                }
                printf("\n\n%15s", "temperature:");
                for (int i = 0; i < hist_buckets; ++i) {
                        printf(" %8i", 1 << i);
                }
                printf("\n%15s", "count:");
                for (int i = 0, pos = 0; i < hist_buckets; ++i) {
                        int32_t sum = 0;
                        while (pos < (1 << i)) {
                                sum += c->md.histogram[pos++];
                        }
                        printf(" %8i", sum);
                }
                printf("\n%15s %16.8f", "crit-temp:", c->md.crittemp + 1.0 * c->md.critfrac / (1 << CRIT_FRAC_SHIFT));
        }
        if (flags & T2_SF_SHEPHERD) {
                printf("\nshepherd: ");
                sh_array_print(c->sh, c->sh_nr);
                printf("\nbriard:   ");
                sh_array_print(c->briard, c->briard_nr);
                printf("\nbuhund:   ");
                sh_array_print(c->buhund, c->buhund_nr);
        }
        if (TRANSACTIONS && (flags & T2_SF_TX) && mod->te != NULL) {
                puts("");
                TXCALL(mod->te, print(mod->te));
        }
        if (flags & T2_SF_OS) {
                os_stats_print();
        }
        if (flags & T2_SF_COUNTERS) {
                puts("");
                counters_print(flags);
        }
        puts("");
}

static void tree_type_register(struct t2 *mod, struct t2_tree_type *ttype) {
        ASSERT(IS_IN(ttype->id, mod->ttypes));
        ASSERT(mod->ttypes[ttype->id] == NULL);
        ASSERT(ttype->mod == NULL);
        ASSERT(strlen(ttype->name) < MAX_TYPE_NAME);
        mod->ttypes[ttype->id] = ttype;
        ttype->mod = mod;
        eclear();
}


static void tree_type_degister(struct t2_tree_type *ttype)
{
        ASSERT(IS_IN(ttype->id, ttype->mod->ttypes));
        ASSERT(ttype->mod->ttypes[ttype->id] == ttype);
        ttype->mod->ttypes[ttype->id] = NULL;
        ttype->mod = NULL;
        eclear();
}

static void node_type_register(struct t2 *mod, struct t2_node_type *ntype) {
        ASSERT(IS_IN(ntype->id, mod->ntypes));
        ASSERT(mod->ntypes[ntype->id] == NULL);
        ASSERT(ntype->mod == NULL);
        ASSERT(ntype->shift <= 32);
        ASSERT(strlen(ntype->name) < MAX_TYPE_NAME);
        mod->ntypes[ntype->id] = ntype;
        ntype->mod = mod;
        eclear();
}


static void node_type_degister(struct t2_node_type *ntype)
{
        ASSERT(IS_IN(ntype->id, ntype->mod->ntypes));
        ASSERT(ntype->mod->ntypes[ntype->id] == ntype);
        ntype->mod->ntypes[ntype->id] = NULL;
        ntype->mod = NULL;
        eclear();
}

struct t2_node_type *t2_node_type_init(int16_t id, const char *name, int shift, uint64_t flags) {
        struct t2_node_type *nt = mem_alloc(sizeof *nt);
        if (nt != NULL) {
                nt->id    = id;
                nt->name  = name;
                nt->shift = shift;
                nt->ops   = &CONCAT(DEFAULT_LEAF_FORMAT, _ops);
                nt->iops  = &CONCAT(DEFAULT_INTERNAL_FORMAT, _ops);
                (void)simple_ops;
                (void)lazy_ops;
                (void)odir_ops;
                (void)heap_ops;
                (void)internal_ops;
        }
        return nt;
}

void t2_node_type_fini(struct t2_node_type *nt) {
        ASSERT(nt->mod == NULL);
        mem_free(nt);
}

int t2_error(int idx, char *buf, int nob, int *err) {
        if (0 <= idx && idx < edepth) {
                struct error_descr *ed = &estack[idx];
                *err = ed->err;
                return snprintf(buf, nob, ed->ctx->fmt, ed->v0, ed->v1);
        } else {
                return -EINVAL;
        }
}

void t2_error_print(struct t2 *mod) {
        eprint(mod);
}

bool t2_is_err(void *ptr) {
        return EISERR(ptr);
}

int t2_errcode(void *ptr) {
        return ERRCODE(ptr);
}

void *t2_errptr(int errcode) {
        return EPTR(errcode);
}

void t2_conf_print(int fd) {
        dprintf(fd, "VERSION:  %s\nGIT_HEAD: %s\nMD5_SUM:  %s\nCC_VER:   %s\nUNAME:    %s\nCFLAGS:   %s\nLDFLAGS:  %s\n",
                version, git_head, md5_sum, cc_ver, uname, cflags, ldflags);
}

void __attribute__ ((format(printf, 2, 3))) t2_thread_register(struct t2 *mod, const char *fmt, ...) {
        ASSERT(!thread_registered);
        char buf[16] = {};
        if (fmt != NULL) {
                va_list args;
                va_start(args, fmt);
                vsnprintf(buf, ARRAY_SIZE(buf), fmt, args);
                va_end(args);
#if ON_LINUX
                pthread_setname_np(pthread_self(), buf);
#endif
        }
        if (mod->thread_init != NULL) {
                mod->thread_init(mod, buf);
        }
        urcu_memb_register_thread();
        thread_registered = true;
        iocache_thread_init();
}

void t2_thread_degister(struct t2 *mod) {
        ASSERT(thread_registered);
        iocache_thread_fini();
        urcu_memb_unregister_thread();
        counters_fold();
        scratch_fini();
        thread_registered = false;
        if (mod->thread_fini != NULL) {
                mod->thread_fini(mod);
        }
}

static bool taddr_is_valid(taddr_t addr) {
        return (addr & TADDR_LOW0_MASK) == 0;
}

static uint64_t taddr_saddr(taddr_t addr) {
        return addr & TADDR_ADDR_MASK;
}

static int taddr_sbits(taddr_t addr) {
        return addr & TADDR_SIZE_MASK;
}

static int taddr_sshift(taddr_t addr) {
        return taddr_sbits(addr) + TADDR_MIN_SHIFT;
}

static int taddr_ssize(taddr_t addr) {
        return 1 << taddr_sshift(addr);
}

static taddr_t taddr_make(uint64_t addr, int shift) {
        ASSERT((addr & TADDR_ADDR_MASK) == addr);
        shift -= TADDR_MIN_SHIFT;
        ASSERT((shift & TADDR_SIZE_MASK) == (uint64_t)shift);
        return addr | shift;
}

static uint64_t zerodata = 0;
static struct t2_buf zero = { .len = 0, .addr = &zerodata };

struct t2_tree *t2_tree_create(struct t2_tree_type *ttype, struct t2_tx *tx) {
        struct t2 *mod = ttype->mod;
        ASSERT(thread_registered);
        eclear();
        struct t2_tree *t = mem_alloc(sizeof *t);
        if (LIKELY(t != NULL)) {
                int         result = 0;
                struct page groot  = { .lm = WRITE };
                struct page gsb    = { .lm = WRITE, .node = mod->seg.sb };
                t->ttype = ttype;
                struct node *root = groot.node = alloc(t, 0, &groot.cap);
                if (EISOK(root)) {
                        uint64_t      zerodata0 = 0;
                        struct t2_buf zero0     = { .len = 0, .addr = &zerodata0 };
                        lock(root, WRITE); /* Cannot fail: the node is unreachable. */
                        /* The first record is logged together with the root: the tree is created entirely or not at all. */
                        result = rec_insert(root, 0, &(struct t2_rec) { .key = &zero, .val = &zero, .scr = &zero0 }, false, &groot.cap);
                        if (LIKELY(result == 0)) {
                                result = lock(mod->seg.sb, WRITE);
                                if (LIKELY(result == 0)) {
                                        result = seg_root_add(&mod->seg, root->addr, &gsb.cap, &t->id);
                                        if (LIKELY(result == 0)) {
                                                if (TRANSACTIONS && tx != NULL) {
                                                        struct t2_txrec      txr[2 * M_NR + 1];
                                                        struct t2_tx_updates u = { .txr = txr };
                                                        struct t2_te   *te  = mod->te;
                                                        u.nr  = txadd_code(root, txr, 0, T2_TXR_ALLOC, &u.nob);
                                                        u.nr += txadd(&groot, txr, u.nr, &u.nob);
                                                        u.nr += txadd(&gsb,   txr, u.nr, &u.nob);
                                                        TXCALL(te, post(te, tx, 1, &u));
                                                }
                                                t->root = root->addr;
                                                dirty(&groot, tx != NULL); /* Without an engine, ->post() does not dirty it. */
                                                dirty(&gsb, true);
                                        }
                                        unlock(mod->seg.sb, WRITE);
                                }
                                if (UNLIKELY(result != 0)) {
                                        rec_delete(root, 0, &groot.cap);
                                }
                        }
                        unlock(root, WRITE);
                        if (UNLIKELY(result != 0)) { /* The allocation was not logged: nor is its undoing. */
                                dealloc(root);
                        }
                        put(root);
                } else {
                        result = ERROR((uintptr_t)root);
                }
                if (result != 0) {
                        mem_free(t);
                        t = EPTR(result);
                }
        } else {
                t = EPTR(-ENOMEM);
        }
        return t;
}

struct t2_tree *t2_tree_open(struct t2_tree_type *ttype, uint32_t id) {
        ASSERT(thread_registered);
        eclear();
        if (UNLIKELY(!seg_root_valid(id))) {
                return EPTR(-EINVAL);
        } else {
                taddr_t         root = seg_root_get(&ttype->mod->seg, id);
                struct t2_tree *t;
                if (UNLIKELY(root == 0)) {
                        return EPTR(-ENOENT);
                }
                t = mem_alloc(sizeof *t);
                if (UNLIKELY(t == NULL)) {
                        return EPTR(-ENOMEM);
                }
                t->ttype = ttype;
                t->id    = id;
                t->root  = root;
                return t;
        }
}

uint32_t t2_tree_id(const struct t2_tree *t) {
        return t->id;
}

void t2_tree_close(struct t2_tree *t) {
        mem_free(t);
}

static int rec_insert(struct node *n, int32_t idx, struct t2_rec *r, bool ext, struct cap *cap) {
        NMOD(n, recpos, 100 * idx / (nr(n) + 1));
        return NCALL(n, insert(&(struct slot) { .node = n, .idx = idx, .ext = ext, .rec  = *r }, cap));
}

static void rec_delete(struct node *n, int32_t idx, struct cap *cap) {
        NCALL(n, delete(&(struct slot) { .node = n, .idx = idx }, cap));
}

static int rec_replace(struct node *n, int32_t idx, struct t2_rec *r, struct cap *cap) { /* Error: delete and insert. */
#if HAS_DEFAULT_FORMAT
        return NCALL(n, replace(&(struct slot) { .node = n, .idx = idx, .rec  = *r }, cap));
#else
        return NCALLD(n, replace) != NULL ? NCALLD(n, replace(&(struct slot) { .node = n, .idx = idx, .rec  = *r }, cap)) : -ENOSYS;
#endif
}

static void rec_get(struct slot *s, int32_t idx) {
        s->idx = idx;
        NCALL(s->node, get(s));
}

static void rec_get_nolock(struct slot *s, int32_t idx) { /* For racing readers: the record is within the node. */
        s->idx = idx;
        NCALL(s->node, get_nolock(s));
}

static int32_t nr_nolock(const struct node *n) {
        return NCALL(n, nr_nolock(n));
}

/*
 * Set in ->seq of an evicted node, see put_final(). node_seq() clears it, hence a retired node is never valid, whether it was
 * reached before or after its eviction: the address can already have another node, with newer data.
 */
#define SEQ_RETIRED (1ull << 63)

static bool is_stable(const struct node *n) {
        return (n->seq & 1) == 0;
}

static uint64_t node_seq(const struct node *n) {
        return __atomic_load_n(&n->seq, __ATOMIC_ACQUIRE) & ~(SEQ_RETIRED | 1); /* Before the node is read. */
}

static void node_seq_increase_begin(struct node *n) {
        ASSERT(is_stable(n));
        n->seq++;
        nrec(n, '(');
        write_fence();
}

static void node_seq_increase_end(struct node *n) {
        ASSERT(!is_stable(n));
        write_fence();
        n->seq++;
        nrec(n, ')');
}

static bool node_seq_is_valid(const struct node *n, uint64_t expected) { /* The caller issues read_fence(). */
        uint64_t seq = READ_ONCE(n->seq);
        nrec((void *)n, seq == expected ? '=' : '?');
        return seq == expected;
}

/* @node */

static void node_state_print(struct node *n, char state) {
        if (NODE_LOGGING) { /* Keep node-trace.py in sync. */
                printf("N %18"PRId64" %18"PRId64" %016"PRIx64" %d %c\n", READ_ONCE(n->mod->tick), n->mod->cache.bolt, n->addr, level(n), state);
        }
}

static int lock_upgrade(struct node *n) { /* HOLD to WRITE. On failure, the node is still in HOLD. */
        if (n->flags&PAGING) { /* COW. Before the sequence is made odd: a failed allocation leaves it even. */
                int32_t size = taddr_ssize(n->addr);
                void *area = mem_alloc_align(size, size);
                if (LIKELY(area != NULL)) {
                        memcpy(area, n->data, size);
                        n->data = area;
                        n->flags &= ~PAGING;
                        NINC(n, page_cow);
                        node_state_print(n, 'K');
                } else {
                        return ERROR(-ENOMEM);
                }
        }
        node_seq_increase_begin(n);
        return 0;
}

static int lock(struct node *n, enum lock_mode mode) {
        int result = 0;
        ASSERT(mode == NONE || mode == READ || mode == WRITE || mode == HOLD);
        COUNTERS_ASSERT(CVAL(rcu) == 0);
        if (LIKELY(mode == NONE)) {
                ;
        } else if (mode == WRITE || mode == HOLD) {
                NOFAIL(pthread_rwlock_wrlock(&n->lock));
                if (mode == WRITE) {
                        result = lock_upgrade(n);
                        if (UNLIKELY(result != 0)) {
                                NOFAIL(pthread_rwlock_unlock(&n->lock));
                                return result;
                        }
                }
                CINC(wlock);
                node_state_print(n, 'L');
        } else if (mode == READ) {
                NOFAIL(pthread_rwlock_rdlock(&n->lock));
                CINC(rlock);
                node_state_print(n, 'l');
        }
        return result;
}

static void unlock(struct node *n, enum lock_mode mode) {
        ASSERT(mode == NONE || mode == READ || mode == WRITE || mode == HOLD);
        if (LIKELY(mode == NONE)) {
                ;
        } else if (mode == WRITE || mode == HOLD) {
                node_state_print(n, 'U');
                if (LIKELY(mode == WRITE)) {
                        radixmap_update(n);
                        heads_update(n);
                        node_seq_increase_end(n);
                }
                NOFAIL(pthread_rwlock_unlock(&n->lock));
                CDEC(wlock);
        } else if (mode == READ) {
                node_state_print(n, 'u');
                NOFAIL(pthread_rwlock_unlock(&n->lock));
                CDEC(rlock);
        }
}

static void lock_nofail(struct node *n) {
        while (UNLIKELY(lock(n, WRITE) != 0)) { /* A cow could not allocate: retry. */
                struct timespec pause = { .tv_nsec = BILLION / 1000 };
                nanosleep(&pause, NULL);
        }
}

#define RADIX_SKIP ((uintptr_t)1) /* Tag in n->radix: skip the next radixmap_update(), see unlock_unsafe(). */
#define HEADS_SKIP ((uintptr_t)1) /* Tag in n->heads: skip the next heads_update(), see unlock_unsafe(). */

static void unlock_unsafe(struct node *n, bool unsafe) {
        if (unsafe) { /* Suppress radixmap and heads updates of a possibly inconsistent node. Keep a recycled node's. */
                n->radix = (void *)((uintptr_t)n->radix | RADIX_SKIP);
                n->heads = (void *)((uintptr_t)n->heads | HEADS_SKIP);
        }
        unlock(n, WRITE);
}

static struct node *peek(struct t2 *mod, taddr_t addr) {
        CINC(peek);
        return ht_lookup(&mod->ht, addr, ht_bucket(&mod->ht, addr));
}

static struct node *look(struct t2 *mod, taddr_t addr) {
        uint32_t     bucket = ht_bucket(&mod->ht, addr);
        struct node *n;
        rcu_lock();
        n = ht_lookup(&mod->ht, addr, bucket);
        if (n != NULL) {
                if (LIKELY(rcu_dereference(n->ntype) != NULL)) {
                        ref(n);
                } else {
                        n = NULL;
                }
        }
        rcu_unlock();
        return n;
}

static struct node *nalloc(struct t2 *mod, taddr_t addr, uint32_t hash) {
        struct node *n = TIMED(pool_get(mod, addr, hash), mod, time_pool_get);
        CINC(alloc);
        if (UNLIKELY(n == NULL)) {
                void *data = mem_alloc_align(taddr_ssize(addr), taddr_ssize(addr));
                n = bare_get(mod);
                if (n == NULL) {
                        n = mem_alloc(sizeof *n);
                        if (LIKELY(n != NULL)) {
                                NOFAIL(pthread_rwlock_init(&n->lock, NULL));
                                CDS_INIT_LIST_HEAD(&n->free);
                        }
                }
                if (LIKELY(n != NULL && data != NULL)) {
                        CINC(alloc_fresh);
                        n->data = data;
                        node_reset(n);
                } else {
                        if (n != NULL) {
                                bare_put(mod, n);
                        }
                        mem_free(data);
                        pool_unget(mod, addr);
                        return EPTR(-ENOMEM);
                }
        }
        n->addr = addr;
        n->mod = mod;
        n->ref = 1;
        cookie_make(&n->cookie);
        CINC(node);
        ref_add(n);
        return n;
}

static void nfini(struct node *n) {
        node_state_print(n, 'F');
        ASSERT(n->ref == 0);
        ASSERT(!(n->flags & DIRTY));
        pool_put(n->mod, n);
        counters_fold();
}

static struct node *ninit(struct t2 *mod, taddr_t addr) {
        uint32_t     bucket = ht_bucket(&mod->ht, addr);
        struct node *n      = nalloc(mod, addr, bucket);
        if (EISOK(n)) {
                struct node     *other;
                pthread_mutex_t *lock   = ht_lock(&mod->ht, bucket);
                int              sbits  = taddr_sbits(addr);
                ++ci.anr;
                ++ci.allocated[sbits];
                mutex_lock(lock);
                other = ht_lookup(&mod->ht, addr, bucket);
                if (LIKELY(other == NULL)) {
                        ht_insert(&mod->ht, n, bucket);
                } else {
                        n->ref = 0;
                        CDEC(node);
                        --ci.allocated[sbits];
                        ref_del(n);
                        nfini(n);
                        n = other;
                        ref(n);
                }
                mutex_unlock(lock);
                node_state_print(n, 'A');
        }
        return n;
}

static void ref(struct node *n) {
        n->ref++;
        CINC(node);
        ref_add(n);
        node_state_print(n, 'r');
}

static void ndelete(struct node *n) {
        struct t2 *mod  = n->mod;
        WITH_LOCK(n->flags |= NOCACHE | HEARD_BANSHEE, ht_lock(&mod->ht, ht_bucket(&mod->ht, n->addr)));
}

static bool ntype_fits(const struct t2_node_type *nt, taddr_t addr) { /* Data nodes have any size. */
        return nt->shift == taddr_sshift(addr) || nt->shift == 0;
}

static bool ncheck(struct node *n) {
        struct header *h = nheader(n);
        return  h->magix == NODE_MAGIX &&
                IS_IN(h->ntype, n->mod->ntypes) &&
                n->mod->ntypes[h->ntype] != NULL &&
                ntype_fits(n->mod->ntypes[h->ntype], n->addr) &&
                0 <= h->level && h->level < MAX_TREE_HEIGHT;
}

static int readdata(struct node *n, bool *cached) { /* With cached == NULL, bypasses the iocache. */
        struct iovec io = { .iov_base = n->data, .iov_len = taddr_ssize(n->addr) };
        if (cached != NULL && n->addr != 0 && iocache_get(&n->mod->ioc, n) == 0) {
                *cached = true;
                return 0;
        } else {
                node_state_print(n, 'R');
                return SCALL(n->mod, read, n->addr, 1, &io);
        }
}

static struct node *take(struct t2 *mod, taddr_t addr, struct t2_node_type *ntype) {
        struct node *n = look(mod, addr);
        ASSERT(ntype_fits(ntype, addr));
        if (n == NULL) {
                n = ninit(mod, addr);
                if (EISOK(n)) {
                        int result = readdata(n, &(bool){ false });
                        if (result == 0) {
                                n->ntype = ntype;
                        } else {
                                n = EPTR(result);
                        }
                }
        }
        if (UNLIKELY(EISOK(n) && n->ntype != ntype)) { /* Cached with another type: a corrupt log, see t2_apply(). */
                put(n);
                n = EPTR(ERROR(-EIO));
        }
        return n;
}

static int nread(struct t2 *mod, struct node *n, taddr_t addr, bool *cached) {
        int result = readdata(n, cached);
        if (LIKELY(result == 0)) {
                if (LIKELY(ncheck(n) && addr != 0)) {
                        struct t2_node_type *nt = mod->ntypes[nheader(n)->ntype];
                        if (nops(n, nt)->load != NULL) {
                                result = nops(n, nt)->load(n, nt);
                        }
                } else {
                        result = ERROR(-ESTALE);
                }
                CINC(read);
                CADD(read_bytes, taddr_ssize(n->addr));
        }
        return result;
}

static struct node *get(struct t2 *mod, taddr_t addr) {
        struct node *n = ninit(mod, addr);
        COUNTERS_ASSERT(CVAL(rcu) == 0);
        if (EISOK(n)) {
                int result = lock(n, WRITE);
                if (UNLIKELY(result != 0)) { /* A loaded node, that is being written, see lock(). It stays in the cache. */
                        put(n);
                        return EPTR(result);
                }
                if (LIKELY(n->ntype == NULL)) {
                        if (UNLIKELY(n->flags & HEARD_BANSHEE)) { /* Another thread failed to load it: use a new node. */
                                unlock_unsafe(n, true);
                                put(n);
                                return get(mod, addr);
                        } else {
                                bool cached = false;
                                result = nread(mod, n, addr, &cached);
                                /*
                                 * A bad cached image is dropped, the storage then tells a stale address (-ESTALE,
                                 * retried by traverse()) from a corrupt node (-EIO).
                                 */
                                if (UNLIKELY(result != 0 && cached)) {
                                        iocache_del(&mod->ioc, addr);
                                        result = nread(mod, n, addr, NULL);
                                }
                                if (UNLIKELY(result == -EBADMSG)) {
                                        result = ERROR(-EIO);
                                }
                                if (LIKELY(result == 0)) {
                                        rcu_assign_pointer(n->ntype, mod->ntypes[nheader(n)->ntype]);
                                        EXPENSIVE_ASSERT(is_sorted(n));
                                }
                        }
                }
                if (UNLIKELY(result != 0)) {
                        ndelete(n); /* Under the lock: another thread must not load the node before it is unlinked. */
                }
                unlock_unsafe(n, result != 0);
                if (UNLIKELY(result != 0)) {
                        put(n);
                        return EPTR(result);
                }
                NINC(n, get);
        }
        return n;
}

static struct node *tryget(struct t2 *mod, taddr_t addr) {
        struct node *n = look(mod, addr);
        if (n == NULL) {
                n = get(mod, addr);
                if (UNLIKELY(EISOK(n) && (n->flags & HEARD_BANSHEE))) {
                        put(n);
                        return EPTR(-ESTALE);
                }
        }
        return n;
}

static struct node *allocat(uint32_t id, int8_t level, struct t2 *mod, struct t2_node_type *ntype, taddr_t addr, struct cap *cap) {
        struct node *n = ninit(mod, addr);
        if (EISOK(n)) {
                lock(n, WRITE); /* Cannot fail: the node is unreachable. */
                *nheader(n) = (struct header) {
                        .magix  = NODE_MAGIX,
                        .ntype  = ntype->id,
                        .level  = level,
                        .treeid = id
                };
                n->ntype = ntype;
                cap_init(cap, nsize(n));
                int result = NCALLD(n, make(n, cap));
                unlock_unsafe(n, result != 0);
                if (UNLIKELY(result != 0)) {
                        SET0(cap);
                        ndelete(n);
                        put(n);
                        return EPTR(result);
                }
                node_state_print(n, 'a');
                CINC(l[level].allocated);
        }
        return n;
}

static struct node *alloc(struct t2_tree *t, int8_t level, struct cap *cap) {
        struct t2           *mod   = t->ttype->mod;
        struct t2_node_type *ntype = t->ttype->ntype(t, level);
        taddr_t              addr  = SCALL(mod, alloc, ntype->shift, ntype->shift);
        struct node         *n;
        COUNTERS_ASSERT(CVAL(rcu) == 0);
        if (EISOK(addr)) {
                n = allocat(t->id, level, mod, ntype, addr, cap);
                if (UNLIKELY(EISERR(n))) {
                        SCALL(mod, free, addr);
                }
        } else {
                n = EPTR(addr);
        }
        return n;
}

static void free_callback(struct rcu_head *head) {
        struct node     *n    = COF(head, struct node, rcu);
        pthread_mutex_t *lock = ht_lock(&n->mod->ht, ht_bucket(&n->mod->ht, n->addr));
        mutex_lock(lock);
        n->rcu.func = NULL; /* If the node is still referenced, the last put_locked() frees it. */
        if (n->ref == 0) {
                nfini(n);
        }
        mutex_unlock(lock);
}

/*
 * Evicts an unreferenced node. A lockless reader can pin the node at any moment, and then lock and update it. Hence, the
 * node is marked under its lock: whoever locks it later sees the mark and retries. Keeps the node if it is in use.
 */
static bool put_final(struct node *n) {
        if (LIKELY(!(n->flags & HEARD_BANSHEE))) { /* Not deleted, see ndelete(). */
                bool busy;
                if (UNLIKELY(pthread_rwlock_trywrlock(&n->lock) != 0)) { /* Do not wait under the bucket lock. */
                        return false;
                }
                busy = n->ref != 0;
                if (LIKELY(!busy)) {
                        n->flags |= HEARD_BANSHEE;
                        WRITE_ONCE(n->seq, n->seq | SEQ_RETIRED);
                }
                NOFAIL(pthread_rwlock_unlock(&n->lock));
                if (UNLIKELY(busy)) {
                        return false;
                }
        }
        ht_delete(n);
        HLIST_PREV(&n->hash) = NULL; /* Unlinked, see put_locked(). */
        node_state_print(n, 'P');
        call_rcu_memb(&n->rcu, &free_callback);
        return true;
}

static void put_locked(struct node *n) {
        ASSERT(n->ref > 0);
        node_state_print(n, 'p');
        ref_del(n);
        if (--n->ref == 0) {
                if (UNLIKELY(HLIST_PREV(&n->hash) == NULL)) {
                        /*
                         * A lockless reader pinned the node while it was being evicted. Unlinking it again would drop
                         * from the table the node that has since taken its place in the chain.
                         */
                        if (n->rcu.func == NULL) {
                                call_rcu_memb(&n->rcu, &free_callback);
                        }
                } else if (n->flags & NOCACHE) {
                        put_final(n);
                }
        }
        CDEC(node);
}

static void put(struct node *n) {
        pthread_mutex_t *lock = ht_lock(&n->mod->ht, ht_bucket(&n->mod->ht, n->addr));
        WITH_LOCK_VOID(put_locked(n), lock);
}

static int dealloc(struct node *n) {
        struct t2 *mod = n->mod;
        ASSERT(nr(n) == 0);
        node_state_print(n, 'f');
        ndelete(n);
        SCALL(mod, free, n->addr);
        return 0;
}

static uint64_t temperature(struct node *n) {
        return kavg(&n->kelvin, bolt(n));
}

static struct header *nheader(const struct node *n) {
        return n->data;
}

static uint8_t level(const struct node *n) {
        return nheader(n)->level;
}

enum split_flags { /* See @split. */
        SPLIT_HEAD = 1 << 0, /* The first record is the rest of the last record of the left neighbour. */
        SPLIT_TAIL = 1 << 1  /* The rest of the last record is in the right neighbour. */
};

static uint8_t split_flags(const struct node *n) {
        return READ_ONCE(((const struct header *)n->data)->flags);
}

static int32_t rec_first(const struct node *n) { /* The index of the first record with a key of its own. */
        return !!(split_flags(n) & SPLIT_HEAD);
}

static bool rec_is_split(const struct node *n, int32_t idx, int32_t nr) {
        return UNLIKELY((split_flags(n) & SPLIT_TAIL) && idx == nr - 1);
}

static bool is_leaf(const struct node *n) {
        return level(n) == 0;
}

static const struct node_type_ops *nops(const struct node *n, const struct t2_node_type *nt) { /* n->ntype can be not set yet. */
        return is_leaf(n) ? nt->ops : nt->iops;
}

static int32_t nr(const struct node *n) {
        return NCALL(n, nr(n));
}

static int32_t nshift(const struct node *n) { /* The same as n->ntype->shift, but can be used before n->ntype is set. */
        return taddr_sshift(n->addr);
}

static int32_t nsize(const struct node *n) {
        return (int32_t)1 << nshift(n);
}

/*
 * The heap and internal formats have 16-bit offsets. In a node larger than 64KB, an offset is in units of 1 << nscale(n)
 * bytes and everything that offsets refer to is aligned to a unit. Smaller nodes have no alignment.
 */
static int32_t nscale(const struct node *n) {
        return max_32(nshift(n) - 16, 0);
}

static int32_t nalign(const struct node *n, int32_t nob) {
        int32_t unit = 1 << nscale(n);
        return (nob + unit - 1) & -unit;
}

static void rcu_lock() {
        urcu_memb_read_lock();
        CINC(rcu);
}

static void rcu_unlock() {
        COUNTERS_ASSERT(CVAL(rcu) > 0);
        CDEC(rcu);
        urcu_memb_read_unlock();
}

static void rcu_quiescent() {
        urcu_memb_quiescent_state();
}

static void radixmap_update(struct node *n) {
        struct radixmap *m;
        int32_t          i;
        int16_t          ch;
        int32_t          prev = -1;
        int32_t          pidx = -1;
        int32_t          plen;
        int32_t          low = is_leaf(n) ? rec_first(n) : 1; /* The first key of an internal node is empty. */
        SLOT_DEFINE(s, n);
        if (UNLIKELY((uintptr_t)n->radix & RADIX_SKIP)) { /* Skip updates during recovery or read. */
                n->radix = (void *)((uintptr_t)n->radix & ~RADIX_SKIP);
                if (n->radix != NULL) {
                        n->radix->prefix.len = -1; /* Stale: ignored by searches, rebuilt by the next update. */
                }
                return;
        }
        if (level(n) < n->mod->min_radix_level) {
                return; /* TODO: Use n->seq and prefix stats to decide. */
        }
        if (UNLIKELY(n->radix == NULL)) {
                n->radix = mem_alloc(sizeof *n->radix);
                if (UNLIKELY(n->radix == NULL)) {
                        return;
                }
                n->radix->prefix.addr = &n->radix->pbuf[0];
                n->radix->prefix.len = plen = -1;
        }
        m = n->radix;
        NINC(n, radixmap_updated);
        NMOD(n, radixmap_builds, ++m->rebuild);
        if (LIKELY(nr(n) > 1)) {
                if (m->utmost || m->prefix.len == -1) {
                        struct t2_buf l;
                        struct t2_buf r;
                        rec_get(&s, low);
                        l = *s.rec.key;
                        rec_get(&s, nr(n) - 1);
                        r = *s.rec.key;
                        plen = min_32(buf_prefix(&l, &r), ARRAY_SIZE(m->pbuf));
                        memcpy(m->prefix.addr, l.addr, plen);
                        m->prefix.len = plen;
                        m->utmost = 0;
                } else {
                        plen = m->prefix.len;
                }
        } else {
                plen = m->prefix.len = 0;
        }
        NMOD(n, prefix, plen);
        /*
         * The empty first key of an internal node lacks the prefix: a search that ends before the next key gets -1. In a
         * leaf with SPLIT_HEAD it gets 0.
         */
        if (is_leaf(n)) {
                pidx = low - 1;
        }
        for (i = low; i < nr(n); ++i) {
                rec_get(&s, i);
                if (LIKELY(s.rec.key->len > plen)) {
                        ch = ((uint8_t *)s.rec.key->addr)[plen];
                } else { /* Equal to the prefix. */
                        ch = -1;
                        pidx = i;
                        ASSERT(i == low);
                }
                if (prev < ch) {
                        for (; prev < ch; ++prev) {
                                m->idx[prev] = (struct mapel){ pidx, i - pidx };
                        }
                        pidx = i;
                }
        }
        for (; prev < ARRAY_SIZE(m->idx); ++prev) {
                m->idx[prev] = (struct mapel){ pidx, i - pidx };
        }
}

/*
 * Key heads.
 *
 * An internal node keeps, in memory, the head of each of its keys: the first 8 bytes of the key (padded with zeroes)
 * after the common prefix of the keys in the node, read as a big-endian integer, so that comparing heads as integers
 * orders keys as memcmp() does. The search in odir, heap and internal compares heads in this dense array and reads a key
 * only when the heads are equal.
 *
 * The prefix is the one found by radixmap_update(). When its length changes, the heads are rebuilt, see heads_update():
 * hence, a key without the prefix can be inserted. The empty first key of an internal node lacks the prefix: its head is
 * 0, and a search that has matched the prefix does not look at it.
 *
 * Heads are not part of the node data: they are neither stored nor logged. They are built by the first write unlock
 * after the node is loaded and are then kept up to date by inserts and deletes, under the node write lock
 * (so lockless readers validate them, as other node contents, with the node sequence number). The array grows by
 * replacement: the old array is freed after an rcu grace period. A reader indexes the array only below its cap.
 */

enum { HEADS_MIN_LEVEL = 1, HEADS_MIN_CAP = 64 };

static uint64_t hhead(const void *key, int32_t klen) {
        uint64_t head = 0;
        memcpy(&head, key, min_32(max_32(klen, 0), SOF(head)));
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        head = __builtin_bswap64(head);
#endif
        return head;
}

static uint64_t heads_head(const struct heads *hb, const void *key, int32_t klen) {
        return hhead(key + hb->plen, klen - hb->plen);
}

static int32_t heads_prefix(const struct node *n) {
        return n->radix != NULL ? max_32(n->radix->prefix.len, 0) : 0;
}

static void heads_free_cb(struct rcu_head *head) {
        mem_free(COF(head, struct heads, rcu));
}

static struct heads *heads_grow(struct node *n, int32_t need, int32_t nr) { /* Replaces the array, keeping nr heads. */
        struct heads *old = n->heads;
        struct heads *hb;
        int32_t       cap = HEADS_MIN_CAP;
        while (cap < need) {
                cap *= 2;
        }
        hb = mem_alloc(sizeof *hb + cap * sizeof hb->h[0]);
        if (LIKELY(hb != NULL)) {
                hb->cap = cap;
                hb->plen = old != NULL ? old->plen : 0;
                if (old != NULL && old->valid) {
                        memcpy(hb->h, old->h, min_32(nr, old->cap) * sizeof hb->h[0]);
                        hb->valid = true;
                }
                rcu_assign_pointer(n->heads, hb);
                if (old != NULL) {
                        call_rcu_memb(&old->rcu, &heads_free_cb);
                }
        }
        return hb;
}

static void heads_build(struct node *n) {
        int32_t       cnt = nr(n);
        struct heads *hb  = n->heads;
        SLOT_DEFINE(s, n);
        if (hb == NULL || hb->cap < cnt + 1) {
                hb = heads_grow(n, cnt + 1, 0);
                if (UNLIKELY(hb == NULL)) {
                        if (n->heads != NULL) {
                                n->heads->valid = false;
                        }
                        return;
                }
        }
        hb->plen = heads_prefix(n);
        for (int32_t i = 0; i < cnt; ++i) {
                rec_get(&s, i);
                buf_clip_node(s.rec.key, n);
                hb->h[i] = heads_head(hb, s.rec.key->addr, s.rec.key->len);
        }
        hb->valid = true;
}

static bool has_heads(const struct node_type_ops *ops) {
        return ops == &odir_ops || ops == &heap_ops || ops == &internal_ops;
}

static void heads_update(struct node *n) { /* Called by unlock(n, WRITE). */
        if (UNLIKELY((uintptr_t)n->heads & HEADS_SKIP)) { /* Skip a possibly inconsistent node, see unlock_unsafe(). */
                n->heads = (void *)((uintptr_t)n->heads & ~HEADS_SKIP);
                if (n->heads != NULL) {
                        n->heads->valid = false;
                }
        } else if (n->ntype != NULL && has_heads(nops(n, n->ntype)) && level(n) >= HEADS_MIN_LEVEL &&
                   (n->heads == NULL || !n->heads->valid || n->heads->plen != heads_prefix(n))) {
                heads_build(n);
        }
}

static void heads_insert(struct node *n, int32_t idx, int32_t nr, const void *key, int32_t klen) { /* nr: before. */
        struct heads *hb = n->heads;
        if (hb != NULL && hb->valid) {
                if (UNLIKELY(nr + 1 > hb->cap)) {
                        hb = heads_grow(n, nr + 1, nr);
                        if (UNLIKELY(hb == NULL)) {
                                n->heads->valid = false; /* Rebuilt by heads_update(). */
                                return;
                        }
                }
                memmove(&hb->h[idx + 1], &hb->h[idx], (nr - idx) * sizeof hb->h[0]);
                hb->h[idx] = heads_head(hb, key, klen);
        }
}

static void heads_delete(struct node *n, int32_t idx, int32_t nr) { /* nr: before. */
        struct heads *hb = n->heads;
        if (hb != NULL && hb->valid) {
                memmove(&hb->h[idx], &hb->h[idx + 1], (nr - idx - 1) * sizeof hb->h[0]);
        }
}

static void heads_set(struct node *n, int32_t idx, const void *key, int32_t klen) {
        struct heads *hb = n->heads;
        if (hb != NULL && hb->valid && idx < hb->cap) {
                hb->h[idx] = heads_head(hb, key, klen);
        }
}

/* @policy */

static void key0_clear(struct node *n, struct cap *cap) {
        /*
         * The first record of an internal node has an empty key: the node routes keys less than its second key to the
         * first child, and the key a split passes up or a delete saves is taken before it is cleared.
         */
        SLOT_DEFINE(s, n);
        ASSERT(!is_leaf(n) && nr(n) > 0);
        rec_get(&s, 0);
        if (buf_len(s.rec.key) > 0) {
                taddr_t       addr  = child_get(n, 0);
                struct t2_buf ptr;
                struct t2_buf empty = { .len = 0, .addr = &addr };
                struct t2_rec rec   = { .key = &empty, .val = addr_buf(&addr, &ptr) };
                if (rec_replace(n, 0, &rec, cap) != 0) {
                        rec_delete(n, 0, cap);
                        NOFAIL(rec_insert(n, 0, &rec, false, cap));
                }
        }
}

static int32_t buf_lcp(const struct t2_buf *a, const struct t2_buf *b) { /* Length of the common prefix. */
        const uint8_t *x = a->addr;
        const uint8_t *y = b->addr;
        int32_t        m = min_32(buf_len(a), buf_len(b));
        int32_t        i = 0;
        while (i < m && x[i] == y[i]) {
                ++i;
        }
        return i;
}

static int32_t prefix_separator(const struct t2_buf *l, struct t2_buf *r, int level) {
        /* The shortest prefix of r greater than l ends at the first byte where they differ. */
        int32_t len = buf_len(r);
        ASSERT(buf_cmp(l, r) < 0);
        r->len = min_32(buf_lcp(l, r) + 1, len);
        ASSERT(buf_cmp(l, r) < 0);
        CMOD(l[level].sepcut, len - r->len);
        return r->len;
}

static void rec_todo(struct path *p, int idx, struct slot *out) {
        if (idx == p->used) {
                *out->rec.key = *p->rec->key;
                *out->rec.val = *p->rec->val;
                out->ext = p->big != NULL;
        } else {
                ASSERT(idx < p->used);
                *out->rec.key = p->rung[idx + 1].keyout;
                *out->rec.val = p->rung[idx + 1].valout;
        }
}

static bool nodes_ordered(struct node *left, struct node *right) {
        SLOT_DEFINE(s, left);
        struct t2_buf l;
        struct t2_buf r;
        rec_get(&s, utmost(left, RIGHT));
        l = *s.rec.key;
        s.node = right;
        if (nr(right) <= (is_leaf(right) ? rec_first(right) : 1)) {
                return true;
        }
        rec_get(&s, is_leaf(right) ? rec_first(right) : 1); /* The first key of an internal node is empty. */
        r = *s.rec.key;
        return mcmp(l.addr, l.len, r.addr, r.len) < 0;
}

static void sep_bound(int32_t *maxlen, struct t2_buf *out, const struct t2_buf *key, int32_t len) {
        if (len > *maxlen) {
                *maxlen = len;
                *out = *key;
                out->len = len;
        }
}

/*
 * Plans a split: reserves the buffer for the separator and sets r->keyout to a key as long as the longest separator
 * the split can produce, for the parent's planning. An internal split uses the first key of the right node. A leaf
 * split cuts it after the first byte where it differs from the last key of the left node (prefix_separator()), so
 * the bound is taken over the pairs of keys that can become adjacent: neighbours in the node and the new key with any
 * key of the node.
 */
static int internal_parent_rec(struct path *p, int idx) {
        struct rung  *r    = &p->rung[idx];
        struct node  *n    = r->page.node;
        bool          leaf = is_leaf(n);
        SLOT_DEFINE(s, n);
        struct t2_buf nkey;
        struct t2_buf prev = {};
        int32_t       maxlen;
        ASSERT(r->allocated.node != NULL);
        rec_todo(p, idx, &s);
        nkey = *s.rec.key;
        maxlen = leaf ? 0 : buf_len(&nkey);
        r->keyout = nkey;
        for (int32_t i = 0, cnt = nr_nolock(n); i < cnt; ++i) {
                struct t2_buf key;
                rec_get_nolock(&s, i);
                key = *s.rec.key;
                if (leaf) {
                        int32_t common = buf_lcp(&key, &nkey);
                        if (i > 0) {
                                sep_bound(&maxlen, &r->keyout, &key, min_32(buf_len(&key), buf_lcp(&prev, &key) + 1));
                        }
                        sep_bound(&maxlen, &r->keyout, &key, min_32(buf_len(&key), common + 1));
                        sep_bound(&maxlen, &r->keyout, &nkey, min_32(buf_len(&nkey), common + 1));
                        prev = key;
                } else {
                        sep_bound(&maxlen, &r->keyout, &key, buf_len(&key));
                }
        }
        ptr_buf(r->allocated.node, &r->valout);
        return scratch_reserve(p, idx, maxlen);
}

/* @split */

/*
 * Split records.
 *
 * A record with a large enough value can be split between two neighbouring leaves. The left leaf ends with a record that
 * has the key and the beginning of the value, its header has SPLIT_TAIL. The right leaf starts with a record that has an
 * empty key and the rest of the value, its header has SPLIT_HEAD. Formats see 2 ordinary records, only searches skip the
 * first record of the right leaf.
 *
 *     - The separator of the right leaf is the key of the split record followed by a zero byte. No key is between the two,
 *       so nothing can be inserted after the left part. This is also the only separator that exists if the right leaf has
 *       no other records.
 *
 *     - A record has at most 2 parts. When the right leaf is next to change its first record, e.g., because the left one
 *       shifts records to it, the parts are joined first, see split_join().
 *
 *     - Both leaves are changed under their locks and in one transaction. A lockless reader copies the parts and then checks
 *       that neither leaf has changed.
 *
 * Insertion cuts a record only if whole records do not fit, see cut_shift() and cut_plan().
 */

#if !defined(SPLIT_FORCE)
#define SPLIT_FORCE (0) /* For testing: cut whenever possible. */
#endif

enum {
        SPLIT_MIN       = SPLIT_FORCE ? 1 : 64, /* The smallest part of a value. */
        SPLIT_TRY_SHIFT = 3                     /* Smaller values, relative to the leaf, are cut only if there is no other way. */
};

static void split_set(struct page *g, uint8_t flags, bool on) {
        struct header *h = nheader(g->node);
        h->flags = on ? h->flags | flags : h->flags & ~flags;
        if (TRANSACTIONS) {
                ext_merge(&g->cap.ext[HDR], offsetof(struct header, flags), offsetof(struct header, flags) + SOF(h->flags));
        }
}

/*
 * A per-thread buffer for a whole value. Planning reserves it, if execution is going to join or to cut. Readers give it to
 * a call-back, which can start another operation, hence, the buffer is detached while in use.
 */
static struct scratch *glue_get(int32_t size) {
        struct scratch *buf = glue;
        glue = NULL;
        if (UNLIKELY(buf == NULL || buf->cap < size)) {
                mem_free(buf);
                buf = mem_alloc(sizeof *buf + size);
                if (LIKELY(buf != NULL)) {
                        buf->cap = size;
                }
        }
        return buf;
}

static void glue_put(struct scratch *buf) {
        if (LIKELY(glue == NULL)) {
                glue = buf;
        } else {
                mem_free(buf);
        }
}

static int glue_reserve(const struct node *n) {
        struct scratch *buf = glue_get(taddr_ssize(n->addr));
        glue_put(buf);
        return LIKELY(buf != NULL) ? 0 : ERROR(-ENOMEM);
}

/* Removes the last record of the left leaf and its rest, if any, from the right one. Returns the copy, in glue. */
static void split_join(struct page *left, struct page *right, struct t2_rec *out) {
        struct node *l = left->node;
        SLOT_DEFINE(s, l);
        rec_get(&s, nr(l) - 1);
        ASSERT(!s.ext && glue != NULL && glue->cap >= rec_len(&s.rec));
        out->key->addr = glue->data;
        out->key->len  = buf_len(s.rec.key);
        buf_copy(out->key, s.rec.key);
        out->val->addr = out->key->addr + out->key->len;
        out->val->len  = buf_len(s.rec.val);
        buf_copy(out->val, s.rec.val);
        if (split_flags(l) & SPLIT_TAIL) {
                ASSERT(split_flags(right->node) & SPLIT_HEAD);
                s.node = right->node;
                rec_get(&s, 0);
                ASSERT(glue->cap >= rec_len(out) + buf_len(s.rec.val));
                memcpy(out->val->addr + out->val->len, s.rec.val->addr, buf_len(s.rec.val));
                out->val->len += buf_len(s.rec.val);
                rec_delete(right->node, 0, &right->cap);
                split_set(right, SPLIT_HEAD, false);
                split_set(left,  SPLIT_TAIL, false);
                CINC(rec_join);
        }
        rec_delete(l, nr(l) - 1, &left->cap);
}

/* Moves the last record of the left leaf to the start of the right one. */
static void leaf_shift_right(struct page *left, struct page *right) {
        if (UNLIKELY(split_flags(left->node) & SPLIT_TAIL)) {
                if (split_flags(right->node) & SPLIT_HEAD) {
                        SLOT_DEFINE(s, NULL);
                        split_join(left, right, &s.rec);
                        NOFAIL(rec_insert(right->node, 0, &s.rec, false, &right->cap));
                        return;
                }
                split_set(left,  SPLIT_TAIL, false); /* The right leaf is new: now it is the one before the rest. */
                split_set(right, SPLIT_TAIL, true);
        }
        NOFAIL(shift_one(right, left, RIGHT));
}

static void leaf_merge(struct page *left, struct page *right) { /* Moves everything to the left leaf. */
        if (UNLIKELY(split_flags(left->node) & SPLIT_TAIL)) {
                SLOT_DEFINE(s, NULL);
                split_join(left, right, &s.rec);
                NOFAIL(rec_insert(left->node, nr(left->node), &s.rec, false, &left->cap));
        }
        ASSERT(!(split_flags(right->node) & SPLIT_HEAD));
        if (UNLIKELY(split_flags(right->node) & SPLIT_TAIL)) {
                split_set(right, SPLIT_TAIL, false);
                split_set(left,  SPLIT_TAIL, true);
        }
        NOFAIL(merge(left, right, LEFT));
}

/* Sets r->keyout to the separator of the right leaf. */
static void leaf_separator(struct rung *r, struct node *left, struct node *right) {
        struct t2_buf last;
        SLOT_DEFINE(s, left);
        rec_get(&s, nr(left) - 1);
        buf_clip_node(s.rec.key, left);
        last = *s.rec.key;
        if (UNLIKELY(split_flags(left) & SPLIT_TAIL)) {
                int32_t len = buf_len(&last);
                ASSERT(buf_len(&r->scratch) > len);
                memcpy(r->scratch.addr, last.addr, len);
                ((uint8_t *)r->scratch.addr)[len] = 0;
                r->keyout = (struct t2_buf) { .addr = r->scratch.addr, .len = len + 1 };
        } else {
                ASSERT(rec_first(right) == 0);
                s.node = right;
                rec_get(&s, 0);
                r->keyout = *s.rec.key;
                prefix_separator(&last, &r->keyout, level(left));
        }
}

/* The i-th record of the leaf, as if the new one were inserted at pos. */
static void cut_rec(struct path *p, int32_t pos, int32_t i, struct slot *s) {
        s->node = p->rung[p->used].page.node;
        if (i == pos) {
                rec_todo(p, p->used, s);
        } else {
                rec_get_nolock(s, i - (i > pos));
        }
}

static void batch_add(struct rec_batch *b, int32_t klen, int32_t vlen) {
        ++b->nr;
        b->klen += klen;
        b->vlen += vlen;
}

/* How many of vlen more bytes fit in the last record of add. -1: the record does not fit. */
static int32_t cut_max(const struct node *n, const struct rec_batch *del, struct rec_batch add, int32_t vlen) {
        int32_t lo   = -1;
        int32_t hi   = vlen + 1;
        int32_t base = add.vlen;
        while (lo + 1 < hi) {
                int32_t mid = (lo + hi) / 2;
                add.vlen = base + mid;
                if (NCALL(n, can_fit(n, del, &add))) {
                        lo = mid;
                } else {
                        hi = mid;
                }
        }
        return lo;
}

static int cut_reserve(struct path *p, const struct cut *cut) { /* Plans the separator. */
        struct rung *r   = &p->rung[p->used];
        int32_t      pos = r->pos + 1;
        int          result;
        SLOT_DEFINE(s, NULL);
        cut_rec(p, pos, cut->idx, &s);
        result = scratch_reserve(p, p->used, buf_len(s.rec.key) + 1) ?: glue_reserve(r->page.node);
        if (LIKELY(result == 0)) {
                r->keyout.addr = r->scratch.addr;
                r->keyout.len  = buf_len(s.rec.key) + (cut->len > 0);
                memcpy(r->keyout.addr, s.rec.key->addr, buf_len(s.rec.key));
                if (cut->len > 0) {
                        ((uint8_t *)r->keyout.addr)[buf_len(s.rec.key)] = 0;
                } else {
                        struct t2_buf key = r->keyout;
                        cut_rec(p, pos, cut->idx - 1, &s);
                        r->keyout.len = min_32(buf_len(&key), buf_lcp(s.rec.key, &key) + 1);
                }
                r->pd.cut = *cut;
        }
        return result;
}

/*
 * Looks for a cut that lets the new record in the leaf by moving the end of the leaf to the right neighbour, such that both
 * have the slack of shift_slack(). Returns false, if there is none. As the rest of planning, this can read garbage.
 */
static bool cut_shift(struct path *p, struct node *right, struct cut *out) {
        struct rung     *r    = &p->rung[p->used];
        struct node     *left = r->page.node;
        int32_t          pos  = r->pos + 1;
        struct rec_batch none = {};
        struct rec_batch gone = {}; /* Leaves the left node. */
        struct rec_batch move = {}; /* Arrives in the right one. */
        int32_t          last = nr_nolock(left);
        bool             tail = split_flags(left) & SPLIT_TAIL;
        SLOT_DEFINE(s, left);
        for (int32_t i = last; i >= rec_first(left); --i) {
                int32_t klen;
                int32_t vlen;
                cut_rec(p, pos, i, &s);
                klen = buf_len(s.rec.key);
                vlen = buf_len(s.rec.val);
                if (!s.ext && vlen >= 2 * SPLIT_MIN && !(tail && i == last) && (SPLIT_FORCE || vlen >= nsize(left) >> SPLIT_TRY_SHIFT)) {
                        struct rec_batch del  = gone;
                        struct rec_batch stay = {};
                        struct rec_batch rest = move;
                        int32_t          len;
                        if (i != pos) {
                                batch_add(&del, klen, vlen);
                        }
                        if (pos < i) {
                                SLOT_DEFINE(t, left);
                                cut_rec(p, pos, pos, &t);
                                batch_add(&stay, buf_len(t.rec.key), buf_len(t.rec.val));
                        }
                        batch_add(&stay, klen, 0);
                        len = min_32(cut_max(left, &del, shift_slack(left, stay), vlen), vlen - SPLIT_MIN);
                        if (len >= max_32(SPLIT_MIN, vlen - rest_max(left))) {
                                batch_add(&rest, 0, vlen - len);
                                rest = shift_slack(right, rest);
                                *out = (struct cut) { .idx = i, .len = len, .on = true };
                                return NCALL(right, can_fit(right, &none, &rest));
                        }
                }
                batch_add(&move, klen, vlen);
                if (i != pos) {
                        batch_add(&gone, klen, vlen);
                }
                if (!NCALL(right, can_fit(right, &none, &move))) {
                        break;
                }
        }
        return false;
}

/*
 * Divides the records of the leaf and the new one between the leaf and a new node, when shift() cannot be trusted to do
 * this: records are large or split. Takes the most even division into whole records, if there is any, otherwise cuts a
 * record. Returns 0 and out->on == false if shift() is sufficient.
 *
 * The last record is never cut, it moves. If it is split already, it has to be next to its rest. If it is not, a cut would
 * leave the new node without keys, and the separator of the new node could be equal to the next one: if k and k'0' are
 * neighbours and k is cut, both separators are k'0'.
 *
 * The first record of a leaf with SPLIT_HEAD always stays, together with the next one: a leaf must have a key to compute
 * the next separator.
 */
static int cut_plan(struct path *p, struct cut *out) {
        struct rung     *r     = &p->rung[p->used];
        struct node     *left  = r->page.node;
        struct node     *right = r->allocated.node;
        int32_t          pos   = r->pos + 1;
        int32_t          last  = nr_nolock(left);
        int32_t          low   = rec_first(left);
        bool             plain = split_flags(left) == 0;
        struct rec_batch none  = {};
        struct rec_batch gone  = {};
        struct rec_batch move  = {};
        int32_t          whole = -1; /* The smallest free space after the best division... */
        int32_t          part  = -1; /* ... and with a cut. */
        struct cut       cut   = {};
        int32_t          nlen;
        SLOT_DEFINE(s, left);
        *out = (struct cut) {};
        cut_rec(p, pos, pos, &s);
        nlen = rec_len(&s.rec);
        for (int32_t i = 0; plain && i <= last; ++i) {
                cut_rec(p, pos, i, &s);
                plain = rec_len(&s.rec) < rec_max(ilog2(nsize(left)));
        }
        if (LIKELY(plain && !SPLIT_FORCE)) {
                return 0;
        }
        for (int32_t i = last; i >= low; --i) {
                struct rec_batch stay = {};
                int32_t          klen;
                int32_t          vlen;
                if (pos < i) {
                        batch_add(&stay, 0, nlen);
                }
                cut_rec(p, pos, i, &s);
                klen  = buf_len(s.rec.key);
                vlen  = buf_len(s.rec.val);
                if (!s.ext && vlen >= 2 * SPLIT_MIN && i < last) {
                        struct rec_batch del  = gone;
                        struct rec_batch keep = stay;
                        struct rec_batch rest = move;
                        int32_t          max;
                        int32_t          min;
                        int32_t          len;
                        if (i != pos) {
                                batch_add(&del, klen, vlen);
                        }
                        batch_add(&keep, klen, 0);
                        batch_add(&rest, 0, 0);
                        max = cut_max(left, &del, keep, vlen);
                        min = vlen - min_32(cut_max(right, &none, rest, vlen), rest_max(left));
                        len = max_32(min_32((min + max) / 2, vlen - SPLIT_MIN), SPLIT_MIN);
                        if (min <= len && len <= max && min_32(len - min, max - len) > part) {
                                part = min_32(len - min, max - len);
                                cut  = (struct cut) { .idx = i, .len = len, .on = true };
                        }
                }
                batch_add(&move, klen, vlen);
                if (i != pos) {
                        batch_add(&gone, klen, vlen);
                }
                if (i > low) { /* All records to the right of the cut are there. */
                        int32_t free;
                        if (pos >= i) {
                                stay = (struct rec_batch) {};
                        }
                        free = min_32(cut_max(left, &gone, stay, nsize(left)), cut_max(right, &none, move, nsize(left)));
                        if (free > whole) {
                                whole = free;
                                *out  = (struct cut) { .idx = i, .on = true };
                        }
                }
        }
        if (part >= 0 && (whole < 0 || (SPLIT_FORCE && pos % 2 == 0))) {
                *out = cut;
        } else if (plain) {
                *out = (struct cut) {};
        } else if (UNLIKELY(whole < 0)) {
                if (path_is_valid(p)) {
                        nprint(left);
                        IMMANENTISE("Cannot divide a leaf: %i %i.", pos, nlen);
                }
                return ERROR(-ESTALE);
        }
        return 0;
}

/* Inserts the new record and moves the end of the leaf to the right one: to the neighbour or to a new node. */
static void cut_exec(struct path *p, struct page *right) {
        struct rung  *r    = &p->rung[p->used];
        struct page  *left = &r->page;
        struct cut   *cut  = &r->pd.cut;
        int32_t       pos  = r->pos + 1;
        int32_t       i    = nr(left->node);
        struct t2_buf key  = *p->rec->key;
        struct t2_buf val  = *p->rec->val;
        struct t2_rec rec  = { .key = &key, .val = &val };
        for (; i > cut->idx || (i == cut->idx && cut->len == 0); --i) {
                if (i == pos) {
                        NOFAIL(rec_insert(right->node, 0, p->rec, p->big != NULL, &right->cap));
                } else {
                        leaf_shift_right(left, right);
                }
        }
        if (cut->len > 0 && cut->idx != pos) {
                split_join(left, right, &rec);
        }
        if (pos < cut->idx) {
                NOFAIL(rec_insert(left->node, pos, p->rec, p->big != NULL, &left->cap));
        }
        if (cut->len > 0) {
                struct t2_buf none = { .len = 0, .addr = key.addr };
                struct t2_buf rest = { .len = buf_len(&val) - cut->len, .addr = val.addr + cut->len };
                struct t2_rec next = { .key = &none, .val = &rest };
                ASSERT(0 < cut->len && cut->len < buf_len(&val));
                ASSERT(!((split_flags(left->node) & SPLIT_TAIL) | (split_flags(right->node) & SPLIT_HEAD)));
                val.len = cut->len;
                NOFAIL(rec_insert(left->node, nr(left->node), &rec, false, &left->cap));
                split_set(left, SPLIT_TAIL, true);
                split_set(right, SPLIT_HEAD, true);
                NOFAIL(rec_insert(right->node, 0, &next, false, &right->cap));
                CINC(rec_cut);
        }
        ASSERT(nr(left->node) > rec_first(left->node) && nr(right->node) > 0);
}

/* Returns the buffer with the value of a split record and sets *val to it. */
static struct scratch *split_value(struct t2_buf *val, struct node *right) {
        struct scratch *buf;
        int32_t         len = buf_len(val);
        SLOT_DEFINE(s, right);
        rec_get_nolock(&s, 0);
        buf = glue_get(len + buf_len(s.rec.val));
        if (LIKELY(buf != NULL)) {
                memcpy(buf->data, val->addr, len);
                memcpy(buf->data + len, s.rec.val->addr, buf_len(s.rec.val));
                *val = (struct t2_buf) { .addr = buf->data, .len = len + buf_len(s.rec.val) };
        }
        return buf;
}

static int split_copy(struct t2_rec *r, struct node *n, struct slot *s, struct node *right) { /* As val_copy(). */
        int result;
        if (r->vcb != NULL) {
                struct scratch *buf = split_value(s->rec.val, right);
                if (UNLIKELY(buf == NULL)) {
                        return ERROR(-ENOMEM);
                }
                result = val_copy(r, n, s);
                glue_put(buf);
        } else {
                int32_t len = buf_len(s->rec.val);
                SLOT_DEFINE(rest, right);
                rec_get_nolock(&rest, 0);
                if (UNLIKELY(buf_len(r->val) < len + buf_len(rest.rec.val))) {
                        *s->rec.val = (struct t2_buf) { .len = len + buf_len(rest.rec.val) }; /* Only the size is returned. */
                        return val_copy(r, n, s);
                }
                result = val_copy(r, n, s);
                memcpy(r->val->addr + len, rest.rec.val->addr, buf_len(rest.rec.val));
        }
        return result;
}

/* @policy */

static int newnode_alloc(struct path *p, int idx, int8_t lev) { /* On error, leaves no error pointers in the path. */
        struct rung *r = &p->rung[idx];
        struct node *n;
        ASSERT(r->allocated.node == NULL);
        n = alloc(p->tree, lev, &r->allocated.cap);
        if (EISERR(n)) {
                return ERROR(ERRCODE(n));
        }
        r->allocated.node = n;
        r->allocated.lm = WRITE;
        if (idx == 0) { /* Hodie natus est radici frater. */
                if (LIKELY(p->used + 1 < MAX_TREE_HEIGHT)) {
                        struct node *root = alloc(p->tree, lev + 1, &p->newroot.cap);
                        if (EISERR(root)) {
                                return ERROR(ERRCODE(root));
                        } else {
                                p->newroot.node = root;
                                p->newroot.lm = p->sb.lm = WRITE;
                                p->sb.node = root->mod->seg.sb;
                                return +1; /* Done. */
                        }
                } else {
                        return ERROR(-E2BIG);
                }
        }
        return 0;
}

static int newnode(struct path *p, int idx) {
        int8_t lev = level(p->rung[idx].page.node);
        int    result;
        plan_leave(p, false);
        result = newnode_alloc(p, idx, lev);
        return plan_enter(p) ?: result;
}

static int split_right_plan_insert(struct path *p, int idx) {
        struct rung *r      = &p->rung[idx];
        int          result = newnode(p, idx);
        if (result >= 0 && idx == p->used) {
                struct cut cut;
                int        rc = cut_plan(p, &cut);
                if (UNLIKELY(rc != 0)) {
                        return rc;
                } else if (UNLIKELY(cut.on)) {
                        ptr_buf(r->allocated.node, &r->valout);
                        return cut_reserve(p, &cut) ?: result;
                }
        }
        if (result >= 0) {
                result = internal_parent_rec(p, idx) ?: result;
        }
        return result;
}

static int split_right_exec_insert(struct path *p, int idx) {
        struct rung *r = &p->rung[idx];
        struct node *left = r->page.node;
        struct node *right = r->allocated.node;
        SLOT_DEFINE(s, NULL);
        int result = 0;
        if (UNLIKELY(r->pd.cut.on)) {
                ASSERT(is_leaf(left) && right != NULL);
                cut_exec(p, &r->allocated);
                r->flags |= ALUSED;
                leaf_separator(r, left, right);
                if (r->keyout.addr != r->scratch.addr) {
                        key_save(r, &r->keyout);
                }
                ptr_buf(right, &r->valout);
                cap_normalise(&r->allocated.cap, nsize(right));
                cap_normalise(&r->page.cap, nsize(left));
                EXPENSIVE_ASSERT(is_sorted(left) && is_sorted(right));
                return +1;
        }
        rec_todo(p, idx, &s);
        EXPENSIVE_ASSERT(is_sorted(left));
        EXPENSIVE_ASSERT(right != NULL ? is_sorted(right) : true);
        /* Maybe ->plan() overestimated keysize and shift is not needed. */
        if (right != NULL && !can_insert(left, &s.rec)) {
                s.idx = r->pos + 1;
                result = shift(&r->allocated, &r->page, &s, RIGHT);
                ASSERT(nr(left) > 0);
                ASSERT(nr(right) > 0);
                r->flags |= ALUSED;
        }
        if (LIKELY(result == 0)) {
                struct page *g;
                if (r->pos < nr(left)) {
                        s.node = left;
                        s.idx  = r->pos;
                        g = &r->page;
                } else {
                        ASSERT(right != NULL);
                        s.node = right;
                        s.idx  = r->pos - nr(left);
                        g = &r->allocated;
                }
                s.idx++;
                ASSERT(s.idx <= nr(s.node));
                NOFAIL(NCALL(s.node, insert(&s, &g->cap)));
                if (r->flags & ALUSED) {
                        struct t2_buf rkey;
                        s.node = right;
                        rec_get(&s, 0);
                        rkey = *s.rec.key;
                        if (is_leaf(right)) {
                                struct t2_buf lkey = {};
                                s.node = left;
                                rec_get(&s, nr(left) - 1);
                                lkey = *s.rec.key;
                                prefix_separator(&lkey, &rkey, level(left));
                        }
                        key_save(r, &rkey);
                        if (!is_leaf(right)) {
                                key0_clear(right, &r->allocated.cap);
                        }
                        ptr_buf(right, &r->valout);
                        cap_normalise(&r->allocated.cap, nsize(right));
                        cap_normalise(&r->page.cap, nsize(left));
                        result = +1;
                }
        }
        EXPENSIVE_ASSERT(is_sorted(left));
        EXPENSIVE_ASSERT(right != NULL ? is_sorted(right) : true);
        ASSERT(right != NULL && (r->flags & ALUSED) ? nodes_ordered(left, right) : true);
        return result;
}

static struct page *brother(struct rung *r, enum dir d) {
        ASSERT(d == LEFT || d == RIGHT);
        return &r->brother[d > 0];
}

/*
 * Deletion.
 *
 * delete_complete() deletes the record from the leaf. If the leaf becomes underfull, delete_balance() calls
 * ->exec_delete() on each level, bottom to top, while there is something for the parent to do. A rung tells its parent
 * what to do with flags:
 *
 *     DELEMP: the rung's node is empty: remove it from its parent;
 *     DELDEX: the rung's right brother is empty: remove it from its parent;
 *     SEPCHG: the separator of the rung's right brother changed to r->keyout;
 *     ALUSED: the rung's node was split: insert r->keyout and r->valout in the parent;
 *     LEFSEP: with DELDEX or SEPCHG: the change started with a merge of leaves and no internal nodes were merged, so
 *              the last key of the path's leaf is the largest key left of the new separator.
 *
 * An empty node is removed from its parent, which can become empty in turn. The removal does not change the
 * separators, because the key of the first record of an internal node is not used for routing (see child_search()).
 * This key must not be greater than the key of the second record, though: when the first child is removed, the parent
 * keeps the old first key. The only node that can remain empty is the only leaf of the tree.
 *
 * An underfull node is merged with its right brother: the brother moves into the node and becomes empty. The brother
 * is either a sibling or a cousin. In the latter case, the brother is the first child of its parent and its removal
 * changes the first key of the parent's sub-tree. The new key becomes the separator of that sub-tree, which is in the
 * lowest common ancestor of the merged nodes (delete_separator()). The new separator can be longer than the old one,
 * so it is inserted, which can split the ancestor, its ancestors and the root.
 *
 * When internal nodes are merged, the first record of the right node gets the separator as its key.
 *
 * A new separator that follows from a merge of leaves (LEFSEP) is shortened against the last key of the merged leaf
 * (delete_prefix()), as leaf splits shorten theirs (split_right_exec_insert()).
 *
 * delete_prep() locks the nodes and pre-allocates the nodes for the splits (delete_plan_insert()), so that execution
 * cannot fail. A merge happens only if the right brother was locked during planning.
 */

static int split_right_plan_delete(struct path *p, int idx) {
        struct node *right = neighbour(p, idx, RIGHT, WRITE, false);
        return EISERR(right) ? ERROR(ERRCODE(right)) : 0;
}

static struct rung *delete_separator(struct path *p, int idx) { /* The rung where the separator of the right brother is. */
        for (int i = idx - 1; i >= 0; --i) {
                struct rung *r = &p->rung[i];
                if (r->pos + 1 < nr(r->page.node)) {
                        return r;
                }
        }
        return NULL;
}

static bool delete_removable(const struct path *p) { /* Does an ancestor of the empty leaf have other children? */
        int i;
        for (i = p->used - 1; i >= 0 && p->rung[i].page.lm == WRITE && nr(p->rung[i].page.node) == 1; --i) {
                ;
        }
        return i >= 0 && p->rung[i].page.lm == WRITE && nr(p->rung[i].page.node) > 1;
}

static bool delete_can_merge(struct node *n, struct node *right, const struct t2_buf *sep) {
        if (sep == NULL) {
                return NCALL(n, can_merge(n, right));
        } else {
                struct rec_batch none = {};
                struct rec_batch add  = { .nr = nr(right) };
                SLOT_DEFINE(s, right);
                for (int32_t i = 0; i < nr(right); ++i) {
                        rec_get(&s, i);
                        add.klen += i == 0 ? buf_len(sep) : buf_len(s.rec.key);
                        add.vlen += buf_len(s.rec.val);
                }
                return NCALL(n, can_fit(n, &none, &add));
        }
}

static void delete_merge(struct page *dst, struct page *src, struct t2_buf *sep) {
        if (sep != NULL) { /* Replace the key of the first record with the separator. */
                SLOT_DEFINE(s, src->node);
                rec_get(&s, 0);
                s.rec.key = sep;
                NOFAIL(rec_insert(dst->node, nr(dst->node), &s.rec, false, &dst->cap));
                rec_delete(src->node, 0, &src->cap);
        }
        if (is_leaf(dst->node)) {
                leaf_merge(dst, src);
        } else {
                NOFAIL(merge(dst, src, LEFT));
        }
        ASSERT(nr(src->node) == 0);
        EXPENSIVE_ASSERT(is_sorted(dst->node));
}

/*
 * Keys that execution saves (a separator of a split, the first key of a node) are copied to per-rung buffers of the
 * thread, reserved by planning, so that execution does not allocate memory. The buffers are allocated on the first
 * reservation and grow as needed. A thread has only one path using them: a path of a cursor call-back is the only
 * nested one, and next_complete() saves no keys.
 */
static int scratch_reserve(struct path *p, int idx, int32_t len) {
        struct scratch *buf = scratch[idx];
        ASSERT(IS_IN(idx, scratch));
        if (UNLIKELY(buf == NULL || buf->cap < len)) {
                int32_t cap = 64;
                while (cap < len) {
                        cap *= 2;
                }
                buf = mem_alloc(sizeof *buf + cap);
                if (UNLIKELY(buf == NULL)) {
                        return ERROR(-ENOMEM);
                }
                buf->cap = cap;
                mem_free(scratch[idx]);
                scratch[idx] = buf;
        }
        p->rung[idx].scratch = (struct t2_buf) { .addr = buf->data, .len = buf->cap };
        return 0;
}

static struct t2_buf *scratch_copy(struct rung *r, const struct t2_buf *key) {
        ASSERT(r->scratch.addr != NULL && buf_len(key) <= buf_len(&r->scratch));
        r->scratch.len = buf_len(key);
        buf_copy(&r->scratch, key);
        return &r->scratch;
}

static void delete_prefix(struct path *p, int idx, struct t2_buf *sep) { /* See LEFSEP. */
        struct node *leaf = p->rung[p->used].page.node;
        int32_t      len  = buf_len(sep);
        SLOT_DEFINE(s, leaf);
        ASSERT(is_leaf(leaf) && nr(leaf) > 0);
        if (UNLIKELY(nr(leaf) == rec_first(leaf))) {
                return; /* No key to compare with. */
        }
        rec_get(&s, nr(leaf) - 1);
        buf_clip_node(s.rec.key, leaf);
        if (prefix_separator(s.rec.key, sep, level(p->rung[idx].page.node)) < len) {
                CINC(delete_prefix);
        }
}

static void key_save(struct rung *r, const struct t2_buf *key) {
        r->keyout = *scratch_copy(r, key);
}

static void scratch_fini(void) {
        for (int i = 0; i < ARRAY_SIZE(scratch); ++i) {
                mem_free(scratch[i]);
                scratch[i] = NULL;
        }
        mem_free(compact_scratch);
        compact_scratch = NULL;
        mem_free(glue);
        glue = NULL;
}

/*
 * Work space for the compaction of a node, one per thread. Planning reserves it for every node that execution can insert
 * in: by the time an insertion has to compact, other nodes can be modified already, so it must not fail.
 */
static int compact_reserve(const struct node *n) {
        int32_t size = 2 * taddr_ssize(n->addr); /* Enough for 8 bytes per record, see odir_compact(). */
        if (UNLIKELY(compact_scratch == NULL || compact_scratch->cap < size)) {
                struct scratch *area = mem_alloc(sizeof *area + size);
                if (UNLIKELY(area == NULL)) {
                        return ERROR(-ENOMEM);
                }
                area->cap = size;
                mem_free(compact_scratch);
                compact_scratch = area;
        }
        return 0;
}

static void *compact_area(const struct node *n) { /* Not zeroed. */
        return LIKELY(compact_reserve(n) == 0) ? compact_scratch->data : NULL;
}

static int split_right_exec_delete(struct path *p, int idx) {
        struct rung *r      = &p->rung[idx];
        struct node *n      = r->page.node;
        struct page *right  = brother(r, RIGHT);
        bool         insert = false;
        ASSERT(r->page.lm == WRITE);
        if (idx == p->used) {
                if (nr(n) == 0 && delete_removable(p)) {
                        r->flags |= DELEMP;
                        CINC(delete_empty);
                }
        } else {
                struct rung *c       = r + 1;
                struct page *nephew  = brother(c, RIGHT);
                bool         sibling = r->pos + 1 < nr(n); /* Is the nephew a child of n? */
                if (c->flags & DELEMP) {
                        rec_delete(n, r->pos, &r->page.cap);
                        if (r->pos == 0 && nr(n) > 0) {
                                key0_clear(n, &r->page.cap);
                        }
                        if (nr(n) == 0) {
                                ASSERT(idx > 0);
                                r->flags |= DELEMP;
                                CINC(delete_empty);
                        }
                } else if (c->flags & (DELDEX | SEPCHG)) {
                        ASSERT(nephew->node != NULL && nephew->lm == WRITE);
                        if (sibling) {
                                ASSERT(child_get(n, r->pos + 1) == nephew->node->addr);
                                rec_delete(n, r->pos + 1, &r->page.cap);
                                if (c->flags & SEPCHG) { /* Insert the new separator. */
                                        ptr_buf(nephew->node, &c->valout);
                                        if (c->flags & LEFSEP) {
                                                delete_prefix(p, idx, &c->keyout);
                                        }
                                        insert = true;
                                        CINC(delete_sepchg);
                                }
                        } else {
                                ASSERT(right->node != NULL && right->lm == WRITE);
                                ASSERT(child_get(right->node, 0) == nephew->node->addr);
                                if (c->flags & DELDEX) {
                                        rec_delete(right->node, 0, &right->cap);
                                        if (nr(right->node) == 0) {
                                                r->flags |= DELDEX | (c->flags & LEFSEP);
                                        } else {
                                                SLOT_DEFINE(s, right->node);
                                                rec_get(&s, 0);
                                                key_save(r, s.rec.key);
                                                key0_clear(right->node, &right->cap);
                                                r->flags |= SEPCHG | (c->flags & LEFSEP);
                                        }
                                } else {
                                        r->keyout = c->keyout;
                                        r->flags |= SEPCHG | (c->flags & LEFSEP);
                                }
                        }
                } else if (c->flags & ALUSED) {
                        insert = true;
                }
        }
        if (insert) {
                if (split_right_exec_insert(p, idx) > 0) {
                        CINC(delete_split);
                }
        } else if (right->node != NULL && !(r->flags & (DELEMP | DELDEX)) && nr(n) > 0 && (!keep(n) || !keep(right->node))) {
                struct t2_buf *sep = NULL;
                SLOT_DEFINE(s, NULL);
                if (!is_leaf(n)) {
                        if (r->flags & SEPCHG) {
                                sep = &r->keyout;
                        } else {
                                struct rung *a = delete_separator(p, idx);
                                ASSERT(a != NULL && a->page.lm == WRITE);
                                s.node = a->page.node;
                                rec_get(&s, a->pos + 1);
                                sep = s.rec.key;
                        }
                }
                if (delete_can_merge(n, right->node, sep)) {
                        CINC(delete_merge);
                        if (delete_separator(p, idx) != r - 1) {
                                CINC(delete_cousin);
                        }
                        delete_merge(&r->page, right, sep);
                        r->flags &= ~(SEPCHG | LEFSEP);
                        r->flags |= DELDEX | (is_leaf(n) ? LEFSEP : 0);
                }
        }
        return !!(r->flags & (DELEMP | DELDEX | SEPCHG | ALUSED));
}

#if !defined(SHIFT_SLACK_SHIFT)
#define SHIFT_SLACK_SHIFT (3)
#endif

static void shift_sep(struct t2_buf *sep, const struct t2_buf *last, const struct t2_buf *other) {
        /* Bound the separator that shift_right_exec_insert() cuts against the last key left in the leaf. */
        int32_t common = buf_lcp(last, sep);
        if (other != NULL) {
                common = max_32(common, buf_lcp(other, sep));
        }
        sep->len = min_32(buf_len(sep), common + 1);
}

/*
 * A shift must leave this much free space in both nodes, otherwise the leaf is split. Without it, a shift moves just
 * enough records for one insertion, and the next insertion has to shift, and often to compact, again.
 */
static struct rec_batch shift_slack(const struct node *n, struct rec_batch b) {
        b.vlen += nsize(n) >> SHIFT_SLACK_SHIFT;
        return b;
}

static int shift_right_plan_insert(struct path *p, int idx) {
        struct rung *r = &p->rung[idx];
        SLOT_DEFINE(s, NULL);
        /* Only apply shift at the leaf level and avoid the (rare) hard case of different parents. */
        if (idx != p->used) {
                rec_todo(p, idx, &s);
                if (can_insert(r->page.node, &s.rec)) {
                        return +1;
                }
        }
        if (idx == p->used && idx > 0 && (r - 1)->pos + 1 < nr((r - 1)->page.node)) {
                struct node *right = neighbour(p, idx, RIGHT, WRITE, true);
                if (LIKELY(EISOK(right) && right != NULL)) {
                        struct node     *left = r->page.node;
                        struct rec_batch one  = {};
                        struct rec_batch none = {};
                        struct rec_batch move = {};
                        struct rec_batch add;
                        int32_t          pos  = r->pos + 1;
                        int32_t          cnt  = nr_nolock(left);
                        struct cut       cut;
                        if (SPLIT_FORCE && cut_shift(p, right, &cut)) {
                                goto cut;
                        }
                        if (UNLIKELY(split_flags(left) & SPLIT_TAIL)) {
                                int result = glue_reserve(left);
                                if (result != 0) {
                                        return result;
                                }
                        }
                        s.node = left;
                        rec_todo(p, idx, &s);
                        one = (struct rec_batch) { .nr = 1, .klen = buf_len(s.rec.key), .vlen = buf_len(s.rec.val) };
                        one = shift_slack(left, one);
                        for (move.nr = 1; pos + move.nr <= cnt; ++move.nr) {
                                rec_get_nolock(&s, cnt - move.nr);
                                move.klen += buf_len(s.rec.key);
                                move.vlen += buf_len(s.rec.val);
                                r->pd.u.sh.moved = move.nr;
                                add = shift_slack(right, move);
                                if (NCALL(right, can_fit(right, &none, &add))) {
                                        if (NCALL(left, can_fit(left, &move, &one))) {
                                                r->keyout = *s.rec.key;
                                                rec_get_nolock(&s, cnt - move.nr - 1); /* The new record can be last. */
                                                shift_sep(&r->keyout, s.rec.key, p->rec->key);
                                                ptr_buf(right, &r->valout);
                                                (r - 1)->flags |= MUSTPL;
                                                return 0;
                                        }
                                } else {
                                        break;
                                }
                        }
                        if (pos + r->pd.u.sh.moved == cnt && pos > rec_first(left)) {
                                add = move; /* The slack is in one. */
                                add.klen += one.klen;
                                add.vlen += one.vlen;
                                if (NCALL(right, can_fit(right, &none, &add))) {
                                        rec_todo(p, idx, &s);
                                        r->keyout = *s.rec.key;
                                        rec_get_nolock(&s, pos - 1);
                                        shift_sep(&r->keyout, s.rec.key, NULL);
                                        ptr_buf(right, &r->valout);
                                        r->flags |= SELFSH;
                                        (r - 1)->flags |= MUSTPL;
                                        return 0;
                                }
                        }
                        if (cut_shift(p, right, &cut)) {
                                int result;
                        cut:
                                result = cut_reserve(p, &cut);
                                if (LIKELY(result == 0)) {
                                        ptr_buf(right, &r->valout);
                                        (r - 1)->flags |= MUSTPL;
                                }
                                return result;
                        }
                }
        }
        return split_right_plan_insert(p, idx); /* Fallback to split. */
}

static int shift_right_exec_insert(struct path *p, int idx) {
        struct rung *r     = &p->rung[idx];
        struct rung *child = r + 1;
        int32_t      pos   = r->pos + 1;
        int32_t      moved = r->pd.u.sh.moved;
        struct page *right = brother(r, RIGHT);
        struct page *left  = &r->page;
        struct page *dst;
        if (idx == p->used && r->allocated.node == NULL && UNLIKELY(r->pd.cut.on)) {
                cut_exec(p, right);
                cap_normalise(&left->cap, nsize(left->node));
                cap_normalise(&right->cap, nsize(right->node));
                EXPENSIVE_ASSERT(is_sorted(left->node) && is_sorted(right->node));
                return +1;
        } else if (idx == p->used && r->allocated.node == NULL) {
                int32_t idx;
                ASSERT(pos + moved <= nr(left->node));
                ASSERT(right->node != NULL);
                ASSERT(moved > 0 || (r->flags & SELFSH));
                for (int32_t i = 0; i < moved; ++i) {
                        leaf_shift_right(left, right);
                }
                if (r->flags & SELFSH) {
                        dst = right;
                        idx = 0;
                } else {
                        dst = left;
                        idx = pos;
                }
                NOFAIL(rec_insert(dst->node, idx, p->rec, p->big != NULL, &dst->cap));
                cap_normalise(&left->cap, nsize(left->node));
                cap_normalise(&right->cap, nsize(right->node));
                EXPENSIVE_ASSERT(is_sorted(dst->node));
                ASSERT(nodes_ordered(left->node, right->node));
                CMOD(shift_moved, moved + !!(r->flags & SELFSH));
                return +1;
        } else if (idx != p->used && child->allocated.node == NULL) {
                /*
                 * Instead of inserting a new key, update the existing right neighbour key: in place if possible (not
                 * the first record, so the ancestors are not affected), else delete in here and let
                 * split_right_exec_insert() insert. The leaf has been shifted, so its last key is the largest key left
                 * of the new separator, which is shortened against it, as in a split.
                 */
                struct node  *nephew = brother(child, RIGHT)->node;
                struct node  *leaf   = child->page.node;
                struct t2_rec sep    = { .key = &child->keyout, .val = &child->valout };
                ASSERT(is_leaf(leaf) && nr(leaf) > 0);
                leaf_separator(child, leaf, nephew);
                ptr_buf(nephew, &child->valout);
                if (rec_replace(left->node, pos, &sep, &left->cap) == 0) {
                        return 0;
                }
                rec_delete(left->node, pos, &left->cap);
        }
        return split_right_exec_insert(p, idx);
}

static const struct policy dispatch[POLICY_NR] = {
        [SPLIT_RIGHT] = {
                .plan_insert = &split_right_plan_insert,
                .plan_delete = &split_right_plan_delete,
                .exec_insert = &split_right_exec_insert,
                .exec_delete = &split_right_exec_delete,
        },
        [SHIFT_RIGHT] = {
                .plan_insert = &shift_right_plan_insert,
                .plan_delete = &split_right_plan_delete, /* sic. */
                .exec_insert = &shift_right_exec_insert,
                .exec_delete = &split_right_exec_delete, /* sic. */
        }
};

static enum policy_id policy_select(const struct path *p, int idx) {
        return SHIFT_RIGHT;
}

/* @tree */

static bool page_seq_is_valid(const struct page *g) { /* ->lm is set by planning, before the node is locked. */
        return node_seq_is_valid(g->node, g->seq + !!(g->taken == WRITE));
}

/* Checks that the path is descending before locking it. Only a hint, without a barrier: path_is_valid() follows. */
static bool rung_precheck(const struct rung *r, int idx) {
        struct node *n = r->page.node;
        return page_seq_is_valid(&r->page) && (idx > 0 ? level(n) + 1 == level((r - 1)->page.node) : true);
}

static void path_init(struct path *p, struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx, enum optype opt) {
        SASSERT(NONE == 0);
        ASSERT(buf_len(r->key) == buf_len(r->scr));
        ASSERT(buf_len(r->key) > 0 ? r->key->addr != NULL && r->scr->addr != NULL && r->key->addr != r->scr->addr : true);
        memcpy(r->scr->addr, r->key->addr, buf_len(r->key));
        p->used = -1;
        p->tree = t;
        p->rec  = r;
        p->tx   = tx;
        p->opt  = opt;
        if (opt == INSERT && UNLIKELY(rec_is_ext(t, r))) {
                p->big        = r->val;
                p->bigval     = BUF_VAL(p->dref);
                p->bigrec     = *r;
                p->bigrec.val = &p->bigval;
                p->rec        = &p->bigrec;
        }
}

static void dirty(struct page *g, bool hastx) {
        struct node *n = g->node;
        if (n != NULL && g->lm == WRITE) {
                node_state_print(n, 'D');
                if ((!TRANSACTIONS || !hastx) && !(n->flags & DIRTY)) {
                        n->flags |= DIRTY; /* Transactional nodes are dirtied in ->post(). */
                        sh_add(n->mod, &n, 1);
                }
        }
}

static void page_lock(struct page *g) {
        ASSERT(g->taken == NONE);
        if (g->node != NULL) {
                enum lock_mode mode = g->lm == WRITE ? HOLD : g->lm;
                NOFAIL(lock(g->node, mode));
                g->taken = mode;
        }
}

static int page_modify(struct page *g, bool hastx) {
        struct node *n      = g->node;
        int          result = 0;
        if (n != NULL && g->lm == WRITE) {
                ASSERT(g->taken == HOLD);
                result = lock_upgrade(n);
                if (LIKELY(result == 0)) {
                        g->taken = WRITE;
#if SHADOW_CHECK_ON
                        ASSERT(n->shadow == NULL);
                        n->shadow = mem_alloc(nsize(n));
                        if (LIKELY(n->shadow != NULL)) {
                                memcpy(n->shadow, n->data, nsize(n));
                        }
#endif
                        dirty(g, hastx);
                }
        }
        return result;
}

static void page_unlock(struct page *g) {
#if SHADOW_CHECK_ON
        void *shadow = g->node != NULL && g->taken == WRITE ? g->node->shadow : NULL;
        if (shadow != NULL) {
                for (int i = 0; i < ARRAY_SIZE(g->cap.ext); ++i) {
                        int32_t start = g->cap.ext[i].start;
                        int32_t end   = g->cap.ext[i].end;
                        if (end > start) {
                                memcpy(shadow + start, g->node->data + start, end - start);
                        }
                }
                if (memcmp(shadow, g->node->data, nsize(g->node)) != 0) {
                        nprint(g->node);
                        IMMANENTISE("Shadow copy does not match.");
                }
                mem_free(shadow);
                g->node->shadow = NULL;
        }
#endif
        touch(g->node);
        unlock(g->node, g->taken);
}

/*
 * Called when the locked path is known to be valid. An abandoned plan must not change ->seq: that would invalidate the
 * plans of the other threads, and in a large node, where planning is long, they could abandon each other's plans forever.
 */
static int path_modify(struct path *p) {
        bool hastx  = p->tx != NULL;
        int  result = 0;
        for (int i = p->used; i >= 0 && LIKELY(result == 0); --i) {
                struct rung *r = &p->rung[i];
                result = page_modify(&r->page, hastx) ?: page_modify(&r->brother[0], hastx) ?:
                        page_modify(&r->brother[1], hastx) ?: page_modify(&r->allocated, hastx);
        }
        return result ?: page_modify(&p->newroot, hastx) ?: page_modify(&p->sb, hastx) ?: page_modify(&p->data, hastx);
}

static int path_lock(struct path *p) { /* Ends planning: called under RCU and leaves it. */
        /* Top to bottom, left to right. */
        rcu_leave(p, NULL);
        page_lock(&p->sb);
        page_lock(&p->newroot);
        for (int i = 0; i <= p->used; ++i) {
                struct rung *r = &p->rung[i];
                ASSERT(i > 0 ? level(r->page.node) + 1 == level((r - 1)->page.node) : true);
                page_lock(brother(r, LEFT));
                page_lock(&r->page);
                page_lock(&r->allocated);
                page_lock(brother(r, RIGHT));
                if (UNLIKELY(!rung_precheck(r, i))) {
                        NINC(r->page.node, precheck);
                        return -ESTALE;
                }
        }
        page_lock(&p->data);
        return 0;
}

static void path_fini(struct path *p, bool reset) {
        for (; p->used >= 0; --p->used) {
                struct rung *r = &p->rung[p->used];
                struct page *left  = brother(r, LEFT);
                struct page *right = brother(r, RIGHT);
                if (UNLIKELY(right->node != NULL)) {
                        ASSERT(reset || right->taken != WRITE || (nr(right->node) == 0) == !!(r->flags & DELDEX));
                        if (UNLIKELY(r->flags & DELDEX)) {
                                dealloc(right->node);
                        }
                        page_unlock(right);
                        if (!(r->flags & NOREFS)) {
                                put(right->node);
                        }
                }
                ASSERT(reset || r->page.taken != WRITE || (r->flags & DELEMP ? nr(r->page.node) == 0 : nr(r->page.node) > 0 || is_leaf(r->page.node)));
                if (UNLIKELY(r->flags & DELEMP)) {
                        dealloc(r->page.node);
                }
                page_unlock(&r->page);
                if (UNLIKELY(left->node != NULL)) {
                        ASSERT(left->taken == NONE || nr(left->node) > 0);
                        page_unlock(left);
                        if (!(r->flags & NOREFS)) {
                                put(left->node);
                        }
                }
                if (r->flags & PINNED) {
                        put(r->page.node);
                }
                if (UNLIKELY(r->allocated.node != NULL && EISOK(r->allocated.node))) {
                        if (UNLIKELY(!(r->flags & ALUSED))) {
                                dealloc(r->allocated.node);
                                NINC(r->allocated.node, allocated_unused);
                        }
                        page_unlock(&r->allocated);
                        put(r->allocated.node);
                }
        }
        p->rc   = 0;
        p->used = -1;
        if (UNLIKELY(p->newroot.node != NULL)) {
                if (UNLIKELY(nr(p->newroot.node) == 0)) { /* Unused, see root_add(). */
                        dealloc(p->newroot.node);
                        NINC(p->newroot.node, allocated_unused);
                }
                page_unlock(&p->newroot);
                put(p->newroot.node);
        }
        if (UNLIKELY(p->sb.node != NULL)) {
                page_unlock(&p->sb);
        }
        if (UNLIKELY(p->data.node != NULL)) {
                struct node *n = p->data.node;
                if (!reset && p->opt == INSERT && p->dref.addr != 0) { /* Unused, see insert_complete(). */
                        data_free(p);
                }
                page_unlock(&p->data);
                p->data.taken = NONE;
                if (!reset) {
                        p->data.node = NULL;
                        put(n);
                }
        }
}

static void path_reset(struct path *p) {
        path_fini(p, true); /* TODO: Count resets, eventually fail the traversal. */
        memset(p->rung, 0, sizeof p->rung);
        SET0(&p->newroot);
        SET0(&p->sb);
        p->next = p->tree->root;
        p->load = 0;
        CINC(traverse_restart);
        ++p->reset;
        memcpy(p->rec->key->addr, p->rec->scr->addr, buf_len(p->rec->scr));
        p->rec->key->len = buf_len(p->rec->scr);
        if (p->opt == LOOKUP && p->rec->val != NULL) { /* val_copy() of a discarded attempt overwrote the size. */
                p->rec->val->len = p->vcap;
        }
}

static void path_pin(struct path *p) {
        for (int i = p->used; i >= 0; --i) {
                struct rung *r = &p->rung[i];
                if (!(r->flags & PINNED)) {
                        (void)READ_ONCE(r->page.node->data); /* Force reload, see req_callback(). */
                        ref(r->page.node);
                        r->flags |= PINNED;
                }
        }
}

static void page_print(struct page *g) {
        printf("seq: %"PRId64" lm: %i ", g->seq, g->lm);
        if (g->node != NULL) {
                nprint(g->node);
        } else {
                printf("none");
        }
}

static void path_print(struct path *p) {
        printf("path used: %i opt: %i next: %"PRIx64" tx: %p @%p\n", p->used, p->opt, p->next, p->tx, p);
        printf("key: ");
        buf_print(p->rec->key);
        printf("\nval: ");
        buf_print(p->rec->val);
        printf("\nnew root: ");
        page_print(&p->newroot);
        for (int i = 0; i <= p->used; ++i) {
                struct rung *r = &p->rung[i];
                printf("\nrung[%i]: flags: %"PRIx64" pos: %i", i, r->flags, r->pos);
                printf("\n        left:      ");
                page_print(&p->rung[i].brother[0]);
                printf("\n        node:      ");
                page_print(&p->rung[i].page);
                printf("\n        allocated: ");
                page_print(&p->rung[i].allocated);
                printf("\n        right:     ");
                page_print(&p->rung[i].brother[1]);
        }
        puts("");
}

/* Adds the record at txr[pos], and its log size (see struct wal_rec_update) to *nob. */
static void txr_set(struct t2_txrec *txr, int pos, struct node *n, int32_t off, int32_t len, void *addr, int32_t *nob) {
        bool cont = pos > 0 && txr[pos - 1].node == (void *)n;
        txr[pos] = (struct t2_txrec) {
                .node = (void *)n,
                .addr = n->addr,
                .off  = off,
                .cont = cont,
                .part = {
                        .len  = len,
                        .addr = addr
                }
        };
        *nob += len + (cont ? SOF(struct wal_rec_cont) : SOF(struct wal_rec_update));
}

static int txadd_code(struct node *n, struct t2_txrec *txr, int pos, int32_t code, int32_t *nob) {
        if (n != NULL) {
                txr_set(txr, pos, n, code, 0, NULL, nob);
        }
        return n != NULL;
}

static int txadd(struct page *g, struct t2_txrec *txr, int pos, int32_t *nob) {
        struct node *n   = g->node;
        struct cap  *cap = &g->cap;
        int          nr  = 0;
        if (n != NULL && g->lm == WRITE) {
                for (int i = 0; i < ARRAY_SIZE(cap->ext); ++i) {
                        int32_t start = cap->ext[i].start;
                        int32_t end   = cap->ext[i].end;
                        if (end > start) {
                                ASSERT(start < T2_TXR_ALLOC);
                                txr_set(txr, pos + nr++, n, start, end - start, n->data + start, nob);
                        }
                        NMOD(n, tx_add[i], max_32(end - start, 0));
                }
        } else if (n != NULL) {
                for (int i = 0; i < ARRAY_SIZE(cap->ext); ++i) {
                        NMOD(n, tx_add[i], 0);
                }
        }
        return nr;
}

static int path_txr_nr(const struct path *p) {
        return
                1 + M_NR +                       /* External value. */
                2 * (p->used + 1) + 1 +          /* Allocated or deallocated, and a removed brother on each rung, plus a new root. */
                ((p->used + 1) * 4 + 1) * M_NR + /* Left, trunk, right and allocated on each rung, plus a new root. */
                1;                               /* Superblock. */
}

static void path_txadd(struct path *p) {
        if (TRANSACTIONS && p->tx != NULL) {
                struct t2_txrec      txr[path_txr_nr(p)]; /* VLA. */
                struct t2_tx_updates u = { .txr = txr };
                struct t2_te   *te  = p->tree->ttype->mod->te;
                if (UNLIKELY(p->dref.addr != 0)) {
                        if (p->opt == INSERT) {
                                u.nr += txadd_code(p->data.node, txr, u.nr, T2_TXR_ALLOC, &u.nob);
                                u.nr += txadd(&p->data, txr, u.nr, &u.nob);
                        } else { /* The node might not be cached. */
                                txr[u.nr++] = (struct t2_txrec) { .addr = p->dref.addr, .off = T2_TXR_DEALLOC };
                                u.nob += SOF(struct wal_rec_update);
                        }
                }
                for (int i = 0; i <= p->used; ++i) {
                        struct rung *r = &p->rung[i];
                        struct node *a = r->allocated.node;
                        if (r->flags & ALUSED) { /* An unused allocation is not logged: post() would dirty it. */
                                u.nr += txadd_code(a, txr, u.nr, T2_TXR_ALLOC, &u.nob);
                        }
                        if (UNLIKELY(r->flags & DELEMP)) {
                                u.nr += txadd_code(r->page.node, txr, u.nr, T2_TXR_DEALLOC, &u.nob);
                        }
                        if (r->flags & DELDEX) {
                                u.nr += txadd_code(brother(r, RIGHT)->node, txr, u.nr, T2_TXR_DEALLOC, &u.nob);
                        }
                        u.nr += txadd(brother(r, LEFT),  txr, u.nr, &u.nob);
                        u.nr += txadd(&r->page,          txr, u.nr, &u.nob);
                        u.nr += txadd(brother(r, RIGHT), txr, u.nr, &u.nob);
                        if (r->flags & ALUSED) {
                                u.nr += txadd(&r->allocated, txr, u.nr, &u.nob);
                        }
                }
                if (UNLIKELY(p->newroot.node != NULL && nr(p->newroot.node) > 0)) { /* As for ALUSED. */
                        u.nr += txadd_code(p->newroot.node, txr, u.nr, T2_TXR_ALLOC, &u.nob);
                        u.nr += txadd(&p->newroot,          txr, u.nr, &u.nob);
                }
                u.nr += txadd(&p->sb, txr, u.nr, &u.nob);
                ASSERT(u.nr <= path_txr_nr(p));
                TXCALL(te, post(te, p->tx, 1, &u));
        }
}

static bool rung_validity_invariant(const struct path *p, int i) {
        const struct rung *r    = &p->rung[i];
        const struct node *n    = r->page.node;
        const struct rung *prev = &p->rung[i - 1];
        return is_stable(n) &&
                (!is_leaf(n) ? r->pos < nr(n) : true) &&
                (i == 0 ? p->tree->root == n->addr :
                 (prev->page.lm != WRITE) || (n->addr == child_get(prev->page.node, prev->pos) &&
                                         level(prev->page.node) == level(n) + 1)) &&
                (i == p->used) == is_leaf(n);
}

static bool brother_is_valid(const struct page *g) { /* The flag is for deleted nodes, see ndelete(). */
        return g->node == NULL || (page_seq_is_valid(g) && !(g->node->flags & HEARD_BANSHEE));
}

static bool rung_is_valid(const struct path *p, int i) {
        const struct rung *r        = &p->rung[i];
        struct page       *left     = brother((struct rung *)r, LEFT);
        struct page       *right    = brother((struct rung *)r, RIGHT);
        bool               is_valid = page_seq_is_valid(&r->page) && brother_is_valid(left) && brother_is_valid(right);
        ASSERT(is_valid && r->page.taken == HOLD ? rung_validity_invariant(p, i) : true);
        return is_valid;
}

static void cap_init(struct cap *cap, uint32_t size) {
        for (int i = 0; i < ARRAY_SIZE(cap->ext); ++i) {
                struct ext *e = &cap->ext[i];
                ASSERT(IS0(e));
                *e = (struct ext) { .start = size, .end = 0 };
        }
}

static bool ext_overlap(const struct ext *e0, const struct ext *e1) {
        return e0->end > e1->start && e1->end > e0->start;
}

static void cap_normalise(struct cap *cap, uint32_t size) {
        if (TRANSACTIONS) {
                for (int i = 0; i < ARRAY_SIZE(cap->ext); ++i) {
                        for (int j = i + 1; j < ARRAY_SIZE(cap->ext); ++j) {
                                if (ext_overlap(&cap->ext[i], &cap->ext[j])) {
                                        cap->ext[i].start = min_32(cap->ext[i].start, cap->ext[j].start);
                                        cap->ext[i].end   = max_32(cap->ext[i].end,   cap->ext[j].end);
                                        cap->ext[j] = (struct ext){ size, 0 };
                                }
                        }
                }
        }
}

static void page_cap_init(struct page *g, struct t2_tx *tx) {
        if (TRANSACTIONS && tx != NULL) {
                cap_init(&g->cap, nsize(g->node));
        }
}

static void page_write(struct page *g, struct t2_tx *tx) {
        if (g->lm != WRITE) {
                g->lm = WRITE;
                page_cap_init(g, tx);
        }
}

static void path_add(struct path *p, struct node *n, uint64_t flags) {
        struct rung *r = &p->rung[++p->used];
        ASSERT(IS_IN(p->used, p->rung));
        ASSERT(IS0(r));
        r->page.node = n;
        r->page.seq  = node_seq(n);
        r->flags     = flags;
        nrec(n, 'A');
}

static bool path_is_valid(const struct path *p) {
        read_fence(); /* One for all nodes: after they were read, before their sequence numbers are. */
        return p->rung[0].page.node->addr == p->tree->root && FORALL(i, p->used + 1, rung_is_valid(p, i));
}

static bool can_insert(const struct node *n, const struct t2_rec *r) {
        const struct slot s = {
                .node = (struct node *)n,
                .idx  = -1, /* Unknown position. */
                .rec  = *r
        };
        return NCALL(n, can_insert(&s));
}

static int32_t utmost(const struct node *n, enum dir d) {
        return d == LEFT ? 0 : nr(n) - 1;
}

static void neighbour_mode(struct path *p, struct page *g, enum lock_mode mode) {
        if (mode == WRITE) {
                page_write(g, p->tx);
        } else {
                g->lm = mode;
        }
}

static struct node *neighbour(struct path *p, int idx, enum dir d, enum lock_mode mode, bool peekp) {
        struct node    *down   = NULL;
        struct rung    *r      = &p->rung[idx];
        struct page    *br     = brother(r, d);
        bool            nolock = mode == NONE;
        int             i;
        if (br->node != NULL) {
                ASSERT(br->lm == mode);
                return br->node;
        }
        for (i = idx - 1; i >= 0; --i) {
                r = &p->rung[i];
                ASSERT(brother(r, d)->node == NULL);
                if (r->pos != utmost_nolock(r->page.node, d)) { /* The nodes are not locked yet. */
                        break;
                }
        }
        if (i < 0) {
                return NULL;
        }
        ASSERT(r->page.lm == NONE || r->page.lm == mode);
        neighbour_mode(p, &r->page, mode);
        down = nolock ? internal_child_nolock(r->page.node, r->pos + d) : internal_child(p, r->page.node, r->pos + d, peekp);
        while (down != NULL && EISOK(down)) {
                struct page *sibling;
                r = &p->rung[++i];
                ASSERT(r->page.lm == NONE || r->page.lm == mode);
                neighbour_mode(p, &r->page, mode);
                sibling = brother(r, d);
                *sibling = (struct page) { .node = down, .lm = mode, .seq = node_seq(down) };
                if (nolock) {
                        r->flags |= NOREFS;
                }
                page_cap_init(sibling, p->tx);
                NINC(down, sibling[d > 0]);
                NMOD(down, sibling_free[d > 0], NCALL(down, free(down)));
                if (i == idx) {
                        break;
                }
                SASSERT(LEFT == -RIGHT);
                down = nolock ? internal_child_nolock(down, utmost_nolock(down, -d)) : internal_child(p, down, utmost_nolock(down, -d), peekp);
        }
        return down;
}

/*
 * Planning.
 *
 * ->*_prep() are called under RCU and read the nodes without locks: a node can change under them, so they use
 * get_nolock() and the result is validated, once path_lock() has locked the nodes. RCU protects page images: without it,
 * a concurrent copy-on-write (see lock()) could free the image that is being read.
 *
 * Planning leaves RCU to allocate a node (which can wait for an RCU grace period, see pool_get()) or to load one. The
 * nodes of the path are pinned meanwhile and the path is validated on return. If it is valid, the pointers to the images
 * found earlier can still be used: an image is retired by pageout_done() under the node lock, after the copying has
 * changed ->seq under the same lock. Had the image been retired too early for the new critical section to delay its
 * freeing, the section would see the changed ->seq.
 */
static void plan_leave(struct path *p, bool load) {
        if (load) {
                CINC(plan_load);
        } else {
                CINC(plan_alloc);
        }
        rcu_leave(p, NULL);
        ut_plan_gap(p, load);
}

static int plan_enter(struct path *p) {
        int result = 0;
        rcu_lock();
        if (UNLIKELY(EXISTS(i, p->used + 1, p->rung[i].page.node->flags & HEARD_BANSHEE) || !path_is_valid(p))) {
                CINC(plan_stale);
                result = -ESTALE; /* Restart, see traverse_complete(). */
        }
        ut_plan_enter(p, result);
        return result;
}

/* @data */

/*
 * An external value is stored in a node of its own, the leaf has struct dref instead of it. Formats tell such records by
 * slot.ext. A data node is never modified after its record was inserted. Hence, a lockless reader that finds the node
 * under RCU has only to check that the leaf did not change: while the leaf refers to the node, it is not freed.
 */

/*
 * Records without a divisible value, see @split, are shorter than this. If all records are, shift() leaves the halves of a
 * split leaf different by at most a record, hence, either has room for one more if three records fit in a leaf. The rest
 * is for the overhead of the formats.
 */
static int64_t rec_max(int shift) {
        int64_t size = 1ll << shift;
        return (size - size / 16 - 64) / 3;
}

/*
 * Longer records have external values. cut_plan() has to divide the records of a full leaf and a new one between two nodes.
 * Fill the left node, until the next record does not fit. Let the free space there be F, then the right node needs at
 * most rec_big() + F. This fits, because the next record either:
 *
 *     - is indivisible, then F < rec_max() (plus a small value), or
 *     - would leave more than rest_max() in the right node, if it were cut, then F < rec_big() - rest_max(),
 *
 * otherwise, the record is cut and F is 0.
 */
static int64_t rec_big(int shift) {
        int64_t size = 1ll << shift;
        int64_t big  = min_64(size - rec_max(shift) - 320, (2 * size - 384) / 3);
        return shift <= 16 ? max_64(big, rec_max(shift)) : rec_max(shift); /* Items of larger nodes are padded, see nscale(). */
}

static int32_t rest_max(const struct node *n) { /* The rest of a split record always has room for a whole record next to it. */
        return nsize(n) - rec_big(ilog2(nsize(n))) - 128;
}

static bool rec_is_ext(struct t2_tree *t, const struct t2_rec *r) {
        const struct t2_node_type *nt  = t->ttype->ntype(t, 0);
        int32_t                    max = nt->ops->inline_max;
        return UNLIKELY(rec_len(r) >= rec_big(nt->shift) || buf_len(r->val) > max) && max != 0;
}

enum { DATA_CACHE_SHIFT = 4 }; /* A value takes at most 1/16 of the cache. */

static int32_t data_vmax(const struct t2 *mod) { /* The insertion is logged as a whole. The other half is for the tree nodes. */
        int64_t cache = mod->cache.pool.limit >> DATA_CACHE_SHIFT << TADDR_MIN_SHIFT; /* The size of the node. */
        int32_t room  = mod->te != NULL && mod->te->room != NULL ? mod->te->room(mod->te) / 2 : INT32_MAX;
        return min_64(room, min_64(cache, 1ll << (TADDR_MIN_SHIFT + TADDR_SIZE_MASK)) - SOF(struct header));
}

static struct dref data_ref(const struct t2_buf *val) { /* Not aligned. The buffer of a racing reader can be cut short. */
        struct dref ref = {};
        memcpy(&ref, val->addr, min_32(buf_len(val), SOF(ref)));
        return ref;
}

static void data_set(struct path *p, struct node *n, enum lock_mode lm) { /* Takes over the reference to the node. */
        if (p->data.node != NULL) {
                put(p->data.node);
        }
        p->data.node = n;
        p->data.lm   = lm;
}

static int data_make(struct path *p) {
        struct t2     *mod   = p->tree->ttype->mod;
        int32_t        size  = buf_len(p->big);
        int            shift = TADDR_MIN_SHIFT;
        taddr_t        addr;
        struct node   *n;
        while (1ll << shift < SOF(struct header) + (int64_t)size) {
                ++shift;
        }
        addr = SCALL(mod, alloc, shift, shift);
        if (EISERR(addr)) {
                return ERROR(ERRCODE(addr));
        }
        n = allocat(p->tree->id, 0, mod, &mod->seg.data_ntype, addr, &p->data.cap);
        if (EISERR(n)) {
                SCALL(mod, free, addr);
                return ERROR(ERRCODE(n));
        }
        lock(n, WRITE); /* Cannot fail: the node is unreachable. */
        memcpy(n->data + SOF(struct header), p->big->addr, size);
        unlock(n, WRITE);
        p->data.cap.ext[HDR] = (struct ext) { .start = 0, .end = SOF(struct header) + size };
        data_set(p, n, WRITE);
        p->dref = (struct dref) { .addr = addr, .size = size };
        CINC(data_make);
        return 0;
}

static int data_plan(struct path *p) {
        int result;
        plan_leave(p, false);
        result = data_make(p);
        return plan_enter(p) ?: result;
}

static void data_free(struct path *p) {
        if (p->data.node != NULL) {
                ndelete(p->data.node);
        }
        SCALL(p->tree->ttype->mod, free, p->dref.addr);
        CINC(data_free);
}

static void data_plan_delete(struct path *p, const struct slot *s) { /* Under RCU. Does not load the node. */
        p->dref = (struct dref) {};
        if (UNLIKELY(s->ext)) {
                struct node *n;
                p->dref = data_ref(s->rec.val);
                n = peek(p->tree->ttype->mod, p->dref.addr);
                if (n != NULL) {
                        ref(n);
                }
                data_set(p, n, HOLD); /* ndelete() needs the lock, but the node is not modified. */
        }
}

/*
 * Replaces the reference in *val with the value. Under RCU, the result is valid if the leaf is. If the node is not
 * cached, returns false and sets p->load.
 */
static bool data_get(struct path *p, struct t2_buf *val, bool pin) {
        struct dref  dref = data_ref(val);
        struct node *n    = peek(p->tree->ttype->mod, dref.addr);
        if (LIKELY(n != NULL && rcu_dereference(n->ntype) != NULL)) {
                val->addr = READ_ONCE(n->data) + SOF(struct header);
                val->len  = max_32(min_32(dref.size, nsize(n) - SOF(struct header)), 0);
                touch(n);
                if (pin) {
                        ref(n);
                        data_set(p, n, NONE);
                }
                return true;
        } else {
                p->load = dref.addr;
                return false;
        }
}

/*
 * Called under RCU, when the path is known to be valid. Loads the node and restarts the traversal. The node is
 * referenced until the end of the operation, so the next attempt finds it, unless the record has changed.
 */
static int data_load(struct path *p) {
        taddr_t      addr = p->load;
        struct node *n;
        CINC(data_load);
        path_reset(p);
        rcu_unlock();
        n = get(p->tree->ttype->mod, addr);
        if (EISOK(n)) {
                data_set(p, n, NONE);
        } else if (ERRCODE(n) != -ESTALE) {
                return ERROR(ERRCODE(n));
        }
        rcu_lock();
        return 0;
}

/*
 * As data_get(), for a cursor that holds the lock on the leaf rather than is under RCU. The node is not loaded under the
 * lock: get() can wait for write-back, which can wait for this lock.
 */
static bool data_get_locked(struct path *p, struct t2_buf *val) {
        bool result;
        rcu_lock();
        result = data_get(p, val, true);
        rcu_unlock();
        return result;
}

static int data_node_load(struct node *n, const struct t2_node_type *nt) {
        return 0;
}

static int data_node_make(struct node *n, struct cap *cap) {
        cap->ext[HDR] = (struct ext) { .start = 0, .end = SOF(struct header) };
        return 0;
}

static void data_node_print(struct node *n) {
        header_print(n);
}

static void data_node_fini(struct node *n) {
}

static void data_unreachable() {
        IMMANENTISE("Data node method called.");
}

static const struct node_type_ops data_ops = {
        .insert     = (void *)&data_unreachable,
        .delete     = (void *)&data_unreachable,
        .get        = (void *)&data_unreachable,
        .load       = &data_node_load,
        .check      = &ncheck,
        .make       = &data_node_make,
        .print      = &data_node_print,
        .fini       = &data_node_fini,
        .search     = (void *)&data_unreachable,
        .can_merge  = (void *)&data_unreachable,
        .can_insert = (void *)&data_unreachable,
        .can_fit    = (void *)&data_unreachable,
        .nr         = (void *)&data_unreachable,
        .free       = (void *)&data_unreachable
};

static int insert_prep(struct path *p) {
        struct t2_rec  irec = {};
        int            idx = p->used;
        struct t2_rec *rec = p->rec;
        int            result = 0;
        SLOT_DEFINE(s, p->rung[idx].page.node);
        if (leaf_search(p->rung[idx].page.node, p, &s)) {
                p->rung[idx].page.lm = WRITE;
                p->rc = -EEXIST;
                return path_lock(p);
        }
        p->rung[idx].pos = s.idx;
        if (UNLIKELY(p->big != NULL && p->data.node == NULL)) {
                result = data_plan(p);
                if (UNLIKELY(result != 0)) {
                        return path_lock(p) ?: result;
                }
        }
        do {
                struct rung *r = &p->rung[idx];
                page_write(&r->page, p->tx);
                result = compact_reserve(r->page.node);
                if (UNLIKELY(result != 0)) {
                        break;
                }
                if (can_insert(r->page.node, rec) && !(r->flags & MUSTPL)) {
                        break;
                } else {
                        r->pd.id = policy_select(p, idx);
                        result = dispatch[r->pd.id].plan_insert(p, idx);
                        if (result > 0) {
                                result = 0;
                                break;
                        }
                        rec = &irec;
                        rec->key = &r->keyout;
                        rec->val = &r->valout;
                }
        } while (--idx >= 0 && LIKELY(result == 0));
        return path_lock(p) ?: result;
}

static bool keep(const struct node *n) {
        /* Take level into account? */
        return NCALL(n, free(n)) < 3 * nsize(n) / 4;
}

static int delete_plan_insert(struct path *p) {
        /*
         * Plan the inserts of the new separators and of the separators of the nodes they split. The new separator of
         * the sub-tree of the right brother of rung x + 1, if it is in rung x, is the key of the second record of some
         * right brother below (it becomes the first key when the first record is deleted).
         */
        for (int x = p->used - 1; x >= 0; --x) {
                struct rung  *r      = &p->rung[x];
                struct rung  *c      = r + 1;
                struct node  *nephew = brother(c, RIGHT)->node;
                struct t2_buf key    = {};
                struct t2_buf val    = {};
                struct t2_rec rec    = { .key = &key, .val = &val };
                bool          insert = false;
                if (nephew != NULL && r->pos + 1 < nr(r->page.node)) {
                        for (int m = x + 1; m < p->used; ++m) {
                                struct node *b = brother(&p->rung[m], RIGHT)->node;
                                if (b != NULL && nr(b) > 1) {
                                        SLOT_DEFINE(s, b);
                                        rec_get_nolock(&s, 1);
                                        if (!insert || buf_len(s.rec.key) > buf_len(&key)) {
                                                key = *s.rec.key;
                                                insert = true;
                                        }
                                }
                        }
                        if (insert) {
                                ptr_buf(nephew, &val);
                        }
                }
                if (c->allocated.node != NULL) { /* The child can be split. */
                        struct t2_rec split = { .key = &c->keyout, .val = &c->valout };
                        if (!insert || rec_len(&split) > rec_len(&rec)) {
                                key = c->keyout;
                                val = c->valout;
                                insert = true;
                        }
                }
                if (insert) {
                        c->keyout = key; /* For internal_parent_rec(). */
                        c->valout = val;
                        page_write(&r->page, p->tx);
                        if (!can_insert(r->page.node, &rec)) {
                                int result = newnode(p, x);
                                if (result < 0 || (result = internal_parent_rec(p, x)) != 0) {
                                        return result;
                                }
                        }
                }
        }
        return 0;
}

static int delete_plan_keys(struct path *p, int top) { /* Reserve the buffers for the keys that execution saves. */
        for (int i = 0; i < p->used; ++i) {
                struct node *right = brother(&p->rung[i], RIGHT)->node;
                if (right != NULL && nr(right) > 1) { /* The new first key of the right brother. */
                        SLOT_DEFINE(s, right);
                        int         result;
                        rec_get_nolock(&s, 1);
                        result = scratch_reserve(p, i, buf_len(s.rec.key));
                        if (result != 0) {
                                return result;
                        }
                }
        }
        return 0;
}

static int delete_prep(struct path *p) {
        int idx    = p->used;
        int top    = idx + 1; /* Nodes at the levels from top to the leaf become empty. */
        int result = 0;
        SLOT_DEFINE(s, p->rung[idx].page.node);
        if (!leaf_search(p->rung[idx].page.node, p, &s)) {
                p->rung[idx].page.lm = WRITE;
                p->rc = -ENOENT;
                return path_lock(p);
        }
        p->rung[idx].pos = s.idx;
        data_plan_delete(p, &s);
        if (UNLIKELY(split_flags(p->rung[idx].page.node) & SPLIT_TAIL)) { /* Can be joined by a merge. */
                result = glue_reserve(p->rung[idx].page.node);
                if (result == 0 && rec_is_split(p->rung[idx].page.node, s.idx, nr_nolock(p->rung[idx].page.node))) {
                        page_write(&p->rung[idx].page, p->tx);
                        result = split_right_plan_delete(p, idx); /* The rest is there. */
                }
        }
        if (nr(p->rung[idx].page.node) == 1) {
                for (top = idx; top > 0 && nr(p->rung[top - 1].page.node) == 1; --top) {
                        ;
                }
                if (top == 0) { /* Keep the only leaf. */
                        top = idx + 1;
                }
        }
        for (; idx >= 0 && LIKELY(result == 0); --idx) {
                struct rung *r = &p->rung[idx];
                page_write(&r->page, p->tx);
                if (idx >= top) {
                        continue;
                } else if (keep(r->page.node)) {
                        break;
                } else if (idx > 0) {
                        r->pd.id = policy_select(p, idx);
                        result = dispatch[r->pd.id].plan_delete(p, idx);
                }
        }
        for (int i = 0; i <= p->used && LIKELY(result == 0); ++i) { /* A merge or a new separator can be at any level. */
                result = compact_reserve(p->rung[i].page.node);
        }
        if (LIKELY(result == 0)) {
                result = delete_plan_insert(p) ?: delete_plan_keys(p, top);
        }
        return path_lock(p) ?: result;
}

SASSERT((enum dir)T2_LESS == LEFT && (enum dir)T2_MORE == RIGHT);

/* The separator of the left neighbour of the leaf, see neighbour(). Empty: the neighbour is the first leaf. */
static void next_separator(struct path *p, struct slot *s) {
        int32_t pos = 0;
        bool    on  = false; /* Was the common ancestor visited? */
        for (int i = p->used - 1; i >= 0 && pos == 0; --i) {
                struct rung *r    = &p->rung[i];
                struct node *left = brother(r, LEFT)->node;
                if (left != NULL) {
                        s->node = left;
                        pos = nr_nolock(left) - 1;
                } else {
                        s->node = r->page.node;
                        pos = r->pos - !on;
                        on  = true;
                }
        }
        *s->rec.key = (struct t2_buf) {};
        if (pos > 0) {
                rec_get_nolock(s, pos);
        }
}

/*
 * Positions the cursor at the first record of the neighbour that has a key. If the neighbour has only the rest of a split
 * record, that is, no keys, the next step goes through it: to the right, it starts immediately after the split record
 * (T2_MORE), to the left, from the split record itself, whose key is the separator of the neighbour without the last byte.
 */
static int next_position(struct path *p, struct t2_cursor *c, struct node *n, struct node *sib, struct slot *s) {
        int32_t snr = nr_nolock(sib);
        int32_t len;
        s->node = sib;
        if (LIKELY(snr > rec_first(sib))) {
                rec_get_nolock(s, (enum dir)c->dir == LEFT ? snr - 1 : rec_first(sib));
                len = buf_len(s->rec.key);
        } else if ((enum dir)c->dir == RIGHT) {
                s->node = n;
                rec_get_nolock(s, nr_nolock(n) - 1);
                len = buf_len(s->rec.key);
                c->after = true;
        } else {
                next_separator(p, s);
                len = max_32(buf_len(s->rec.key) - 1, 0);
        }
        if (LIKELY(len <= c->maxlen)) {
                s->rec.key->len = c->curkey.len = len;
                buf_copy(&c->curkey, s->rec.key);
                return +1;
        } else {
                return ERROR(-ENAMETOOLONG);
        }
}

/* Calls the cursor back with a whole value. Returns false, if the rest of the value is not available. */
static bool next_split(struct path *p, struct slot *s, struct node *right, int *result) {
        struct t2_cursor *c = (void *)p->rec->vcb;
        struct scratch   *buf;
        if (UNLIKELY(right == NULL || EISERR(right))) {
                return false;
        }
        buf = split_value(s->rec.val, right);
        if (LIKELY(buf != NULL)) {
                *result = c->op->next(c, &s->rec, p->round, s->idx);
                glue_put(buf);
        } else {
                *result = ERROR(-ENOMEM);
        }
        return true;
}

static void next_restore(struct path *p) { /* A discarded round could change ->curkey, see next(). */
        struct t2_cursor *c = (void *)p->rec->vcb;
        c->after = false;
        if (UNLIKELY(p->rec->key != &c->curkey)) {
                c->curkey.len = buf_len(p->rec->scr) - 1;
                memcpy(c->curkey.addr, p->rec->scr->addr, c->curkey.len);
        }
}

static int next_prep(struct path *p) {
        struct node      *sibling;
        struct rung      *r      = &p->rung[p->used];
        struct t2_cursor *c      = (void *)p->rec->vcb;
        int               result = 0;
        SLOT_DEFINE(s, r->page.node);
        if (!leaf_search(r->page.node, p, &s) && (enum dir)c->dir == RIGHT) {
                s.idx++;
        }
        r->pos = s.idx;
        r->page.lm = READ;
        sibling = neighbour(p, p->used, (enum dir)c->dir, READ, false);
        if (EISERR(sibling)) {
                result = ERROR(ERRCODE(sibling));
        } else if ((enum dir)c->dir == LEFT) {
                if (sibling != NULL && UNLIKELY(nr_nolock(sibling) <= rec_first(sibling))) { /* See next_separator(). */
                        for (int i = 0; i < p->used; ++i) {
                                p->rung[i].page.lm = READ;
                        }
                }
                if (rec_is_split(r->page.node, s.idx, nr_nolock(r->page.node))) {
                        sibling = neighbour(p, p->used, RIGHT, READ, false);
                        if (EISERR(sibling)) {
                                result = ERROR(ERRCODE(sibling));
                        }
                }
        }
        return path_lock(p) ?: result;
}

static int lookup_prep(struct path *p) { /* Only if the rest of a split record is not cached. */
        struct rung *r      = &p->rung[p->used];
        int          result = 0;
        SLOT_DEFINE(s, r->page.node);
        r->page.lm = READ;
        if (LIKELY(leaf_search(r->page.node, p, &s) && rec_is_split(r->page.node, s.idx, nr_nolock(r->page.node)))) {
                struct node *right = neighbour(p, p->used, RIGHT, READ, false);
                if (EISERR(right)) {
                        result = ERROR(ERRCODE(right));
                }
        } else { /* Not split any longer: start again, without locks. */
                p->locked = false;
                result = -ESTALE;
        }
        return path_lock(p) ?: result;
}

static int lookup_complete(struct path *p, struct node *n) {
        SLOT_DEFINE(s, NULL);
        if (!leaf_search(n, p, &s)) {
                return -ENOENT;
        }
        if (rec_is_split(n, s.idx, nr_nolock(n))) {
                struct node *right = p->locked ? brother(&p->rung[p->used], RIGHT)->node : neighbour(p, p->used, RIGHT, NONE, true);
                if (UNLIKELY(right == NULL || EISERR(right))) {
                        ASSERT(!p->locked);
                        p->locked = true;
                        return 0;
                }
                return split_copy(p->rec, n, &s, right);
        }
        if (UNLIKELY(s.ext)) {
                int32_t size = data_ref(s.rec.val).size;
                if (p->rec->vcb == NULL && buf_len(p->rec->val) < size) {
                        *s.rec.val = (struct t2_buf) { .len = size }; /* Only the size is returned, see val_copy(). */
                } else if (UNLIKELY(!data_get(p, s.rec.val, false))) {
                        return 0;
                }
        }
        return val_copy(p->rec, n, &s);
}

static struct t2_buf *ptr_buf(struct node *n, struct t2_buf *b) {
        return addr_buf(&n->addr, b);
}

static struct t2_buf *addr_buf(taddr_t *addr, struct t2_buf *b) {
        ASSERT(*addr != 0);
        *b = BUF_VAL(*addr);
        while (((int8_t *)b->addr)[b->len - 1] == 0) {
                b->len--;
        }
        return b;
}

static int root_add(struct path *p) {
        /*
         * TODO: It is desirable to never move the tree root.
         *
         * To achieve this, move half of the records from the old root to the
         * new root and the other half to the allocated node. Then make the
         * latter 2 nodes the only children of the old root. Then increase the
         * old root's level.
         */
        struct node  *oldroot = p->rung[0].page.node;
        struct t2_buf ptr;
        SLOT_DEFINE(s, oldroot);
        if (UNLIKELY(buf_len(&p->rung[0].keyout) == 0 && buf_len(&p->rung[0].valout) == 0)) {
                return 0; /* Nothing to do. */
        }
        s.node = p->newroot.node;
        s.rec.key = &(struct t2_buf){ .len = 0, .addr = &ptr };
        s.rec.val = ptr_buf(oldroot, &ptr);
        NOFAIL(NCALL(s.node, insert(&s, &p->newroot.cap)));
        s.idx = 1;
        s.rec.key = &p->rung[0].keyout;
        s.rec.val = &p->rung[0].valout;
        NOFAIL(NCALL(s.node, insert(&s, &p->newroot.cap)));
        p->rung[0].flags |= ALUSED;
        ASSERT(p->sb.lm == WRITE);
        seg_root_mod(&s.node->mod->seg, p->tree->id, p->newroot.node->addr, &p->sb.cap);
        /* Barrier? */
        p->tree->root = p->newroot.node->addr;
        return 0;
}

static int insert_balance(struct path *p) {
        int idx;
        int result = 0;
        for (idx = p->used; idx >= 0; --idx) {
                struct rung *r = &p->rung[idx];
                ASSERT(r->page.lm == WRITE);
                NINC(r->page.node, insert_balance);
                result = dispatch[r->pd.id].exec_insert(p, idx);
                if (result <= 0) {
                        break;
                }
                result = 0;
        }
        if (UNLIKELY(idx < 0 && LIKELY(result == 0))) {
                if (p->newroot.node != NULL) {
                        result = root_add(p); /* Move this to policy? */
                }
        }
        return result;
}

static int insert_complete(struct path *p, struct node *n) {
        struct rung *r = &p->rung[p->used];
        int result = rec_insert(n, r->pos + 1, p->rec, p->big != NULL, &r->page.cap);
        EXPENSIVE_ASSERT(is_sorted(n));
        if (result == -ENOSPC) {
                result = insert_balance(p);
        }
        cookie_complete(p, n);
        path_txadd(p);
        if (LIKELY(result == 0)) {
                p->dref.addr = 0; /* The node is used, see path_fini(). */
        }
        return result;
}

static int delete_balance(struct path *p) {
        int idx;
        int result = 0;
        for (idx = p->used; idx >= 0; --idx) {
                struct rung *r = &p->rung[idx];
                ASSERT(r->page.lm == WRITE);
                NINC(r->page.node, delete_balance);
                if (dispatch[r->pd.id].exec_delete(p, idx) == 0) {
                        break;
                }
        }
        if (UNLIKELY(p->newroot.node != NULL && idx < 0)) {
                ASSERT(p->rung[0].flags & ALUSED);
                result = root_add(p);
                CINC(delete_root);
        }
        /* TODO: Reduce the height of the tree when the root has a single child. */
        return result;
}

static int delete_complete(struct path *p, struct node *n) {
        struct rung *r      = &p->rung[p->used];
        int          result = 0;
        bool         split  = rec_is_split(n, r->pos, nr(n));
        if (split) {
                struct page *right = brother(r, RIGHT);
                ASSERT(right->node != NULL && right->lm == WRITE && (split_flags(right->node) & SPLIT_HEAD));
                if (nr(n) == 1 && nr(right->node) == 1) {
                        /* Both leaves would become empty. Remove the right one and delete the record again. */
                        leaf_merge(&r->page, right);
                        result = delete_balance(p);
                        ASSERT(r->flags & DELDEX);
                        path_txadd(p);
                        return result ?: JOINED;
                }
                rec_delete(right->node, 0, &right->cap);
                split_set(right,    SPLIT_HEAD, false);
                split_set(&r->page, SPLIT_TAIL, false);
        }
        rec_delete(n, r->pos, &r->page.cap);
        if (!keep(n) || split) {
                result = delete_balance(p);
        }
        if (UNLIKELY(p->dref.addr != 0)) {
                data_free(p);
        }
        cookie_complete(p, n);
        path_txadd(p);
        return result;
}

static void next_cache(struct t2_cursor *c, struct path *p, int idx) {
        struct rung *r = &p->rung[idx];
        struct node *n = r->page.node;
        ASSERT(idx < ARRAY_SIZE(c->cached));
        if (LIKELY(idx < p->used)) { /* Do not cache leaves. */
                ASSERT(r->flags & PINNED);
                if (n != c->cached[idx]) {
                        if (c->cached[idx] != NULL) {
                                put(c->cached[idx]);
                        }
                        c->cached[idx] = n;
                } else {
                        ASSERT(n->ref > 1);
                        --n->ref;
                }
                r->flags &= ~PINNED;
        }
}

static bool next_nolock(struct path *p, struct node *n, int *result, bool *valid) {
        struct t2_cursor *c   = (void *)p->rec->vcb;
        enum dir          d   = (enum dir)c->dir;
        struct node      *sib = neighbour(p, p->used, d, NONE, true);
        bool              end = false;
        int32_t           start;
        SLOT_DEFINE(s, n);
        if (EISERR(sib)) {
                return false;
        }
        next_restore(p);
        if (!leaf_search(n, p, &s) && d == RIGHT) {
                s.idx++;
        }
        *result = +1;
        start   = s.idx;
        for (int32_t low = rec_first(n), lim = NCALL(n, nr_nolock(n)); low <= s.idx && s.idx < lim; s.idx += d) {
                NCALL(n, get_nolock(&s));
                if (rec_is_split(n, s.idx, lim)) {
                        if (!next_split(p, &s, d == RIGHT ? sib : neighbour(p, p->used, RIGHT, NONE, true), result)) {
                                if (s.idx == start) {
                                        return false;
                                }
                                *valid = false; /* Without a neighbour there is no rest: n has changed. */
                                return true;
                        } else if (*result <= 0) {
                                break;
                        }
                        continue;
                }
                if (UNLIKELY(s.ext && !data_get(p, s.rec.val, false))) {
                        if (s.idx != start) { /* The next step starts with this record and loads the value. */
                                p->load = 0;
                        }
                        sib = n;
                        break;
                }
                *result = c->op->next(c, &s.rec, p->round, s.idx);
                if (*result <= 0) {
                        break;
                }
        }
        if (*result > 0 && sib != n) {
                end = true;
                if (sib != NULL && NCALL(sib, nr_nolock(sib)) > 0) { /* Only the only leaf can be empty. */
                        *result = next_position(p, c, n, sib, &s);
                } else {
                        *result = 0; /* As next_complete(): no record, so the cursor key stays. */
                }
        }
        if (*result >= 0 && !end) {
                int32_t keylen = buf_len(s.rec.key);
                if (LIKELY(keylen <= c->maxlen)) {
                        c->curkey.len = keylen;
                        buf_copy(&c->curkey, s.rec.key);
                } else {
                        *result = ERROR(-ENAMETOOLONG);
                }
        }
        *valid = path_is_valid(p);
        return true;
}

static int next_complete(struct path *p, struct node *n) {
        struct rung      *r      = &p->rung[p->used];
        struct t2_cursor *c      = (void *)p->rec->vcb;
        int               result = +1;
        bool              stop   = false;
        SLOT_DEFINE(s, n);
        next_restore(p);
        for (s.idx = r->pos; rec_first(n) <= s.idx && s.idx < nr(n); s.idx += c->dir) {
                NCALL(n, get(&s));
                if (rec_is_split(n, s.idx, nr(n))) {
                        if (!next_split(p, &s, brother(r, RIGHT)->node, &result)) {
                                IMMANENTISE("No rest of a split record.");
                        } else if (result <= 0) {
                                break;
                        }
                        continue;
                }
                if (UNLIKELY(s.ext && !data_get_locked(p, s.rec.val))) { /* As next_nolock(). */
                        if (s.idx == r->pos) {
                                return 0;
                        }
                        p->load = 0;
                        stop    = true;
                        break;
                }
                result = c->op->next(c, &s.rec, p->round, s.idx);
                if (result <= 0) {
                        break;
                }
        }
        for (int i = 0; i < ARRAY_SIZE(c->cached); ++i) {
                next_cache(c, p, i);
        }
        if (result > 0 && !stop) {
                struct node *sibling = brother(r, (enum dir)c->dir)->node;
                if (LIKELY(sibling != NULL && nr(sibling) > 0)) { /* Only the only leaf can be empty. */
                        result = next_position(p, c, n, sibling, &s);
                } else {
                        return 0;
                }
        } else if (result >= 0) {
                int32_t keylen = buf_len(s.rec.key); /* Check that keys are monotone. */
                EXPENSIVE_ASSERT(mcmp(c->curkey.addr, c->curkey.len, s.rec.key->addr, keylen) * c->dir < 0);
                if (LIKELY(keylen <= c->maxlen)) {
                        c->curkey.len = keylen;
                        buf_copy(&c->curkey, s.rec.key);
                } else {
                        result = ERROR(-ENAMETOOLONG);
                }
        }
        cookie_complete(p, s.node);
        return result;
}

static void rcu_leave(struct path *p, struct node *extra) {
        path_pin(p);
        if (extra != NULL) {
                ref(extra);
        }
        rcu_unlock();
}

static bool rcu_try(struct path *p, struct node *extra) {
        bool result;
        result = EXISTS(i, p->used + 1, p->rung[i].page.node->flags & HEARD_BANSHEE) || (extra != NULL && (extra->flags & HEARD_BANSHEE));
        if (UNLIKELY(result)) {
                urcu_memb_barrier();
                path_reset(p);
                if (extra != NULL) {
                        put(extra);
                }
        }
        return result;
}

static bool rcu_enter(struct path *p, struct node *extra) {
        bool result = rcu_try(p, extra);
        rcu_lock();
        return result;
}

enum { CACHE_SYNC_THRESHOLD = 1 << 10 };

static void cache_sync(struct t2 *mod) { /* TODO: Leaks on thread exit. */
        if (ci.touched + ci.anr > CACHE_SYNC_THRESHOLD) {
                struct cache *c = &mod->cache;
                uint64_t epoch;
                mutex_lock(&c->lock);
                c->bolt += ci.touched;
                epoch = c->bolt >> MAXWELL_SHIFT;
                if (ci.anr != 0) {
                        for (int i = 0; i < ARRAY_SIZE(c->pool.free); ++i) {
                                if (ci.allocated[i] > 0) {
                                        kmod(&c->pool.rate[i], epoch, ci.allocated[i]);
                                }
                        }
                }
                if (epoch - c->epoch_signalled > EPOCH_DELTA) {
                        NOFAIL(pthread_cond_signal(&mod->cache.want));
                        c->epoch_signalled = epoch;
                }
                mutex_unlock(&c->lock);
                SET0(&ci);
        }
}

static uint64_t bolt(const struct node *n) {
        return (n->mod->cache.bolt + ci.touched) >> BOLT_EPOCH_SHIFT;
}

static void touch(struct node *n) {
        kmod(&n->kelvin, bolt(n), 1);
        ++ci.touched;
}

static int traverse_complete(struct path *p, int result) {
        if (UNLIKELY(rcu_try(p, NULL))) {
                rcu_lock();
                return AGAIN;
        } else if (UNLIKELY(result == -ESTALE)) {
                path_reset(p);
                rcu_lock();
                return AGAIN;
        } else if (UNLIKELY(result != 0)) {
                return result;
        } else if (UNLIKELY(!path_is_valid(p))) {
                path_reset(p);
                rcu_lock();
                return AGAIN;
        } else {
                return path_modify(p) ?: DONE;
        }
}

/*
 * Hints map a child position in an internal node to the child's struct node, bypassing the hash table.
 *
 * A hint is never trusted: it is used only if the node it points to has the address read from the parent, has not
 * heard the banshee and is loaded. This is safe because struct node memory is type-stable (nodes are recycled through
 * the pool and freed only by pool_fini()), so a stale hint still points to some struct node. A node seen live under rcu
 * cannot be recycled before rcu_unlock(), but the node can be recycled for another address, and even loaded, between the
 * checks. Hence, the address is checked again after the node is seen live and loaded: node_reset() clears ntype before
 * flags, and ntype is set after the new address. A node without ntype is a miss: it can still have the old address.
 * Hints are stored without locks or sequence increments, because they do not change the meaning of the node. Arrays are
 * indexed by position modulo their size, so collisions merely miss.
 */
enum { HINT_SHIFT = 4 }; /* One hint per 16 bytes of node: more than the fan-out. */

static int32_t hint_mask(const struct node *n) {
        return (taddr_ssize(n->addr) >> HINT_SHIFT) - 1;
}

static struct node **hint_install(struct node *n) {
        struct node **hint = mem_alloc(sizeof hint[0] * (hint_mask(n) + 1));
        struct node **old  = NULL;
        if (hint != NULL && !__atomic_compare_exchange_n(&n->hint, &old, hint, false, __ATOMIC_RELEASE, __ATOMIC_ACQUIRE)) {
                mem_free(hint); /* Lost the race. */
                hint = old;
        }
        return hint;
}

static struct node *hint_peek(struct path *p, struct t2 *mod) {
        struct node **slot = NULL;
        struct node  *n;
        if (LIKELY(p->used >= 0)) {
                struct rung  *r      = &p->rung[p->used];
                struct node  *parent = r->page.node;
                struct node **hint   = __atomic_load_n(&parent->hint, __ATOMIC_ACQUIRE) ?: hint_install(parent);
                if (LIKELY(hint != NULL)) {
                        slot = &hint[r->pos & hint_mask(parent)];
                        n = READ_ONCE(*slot);
                        if (LIKELY(n != NULL && READ_ONCE(n->addr) == p->next)) {
                                read_fence();
                                if (LIKELY((READ_ONCE(n->flags) & HEARD_BANSHEE) == 0)) {
                                        read_fence();
                                        if (LIKELY(READ_ONCE(n->ntype) != NULL)) {
                                                read_fence();
                                                if (LIKELY(READ_ONCE(n->addr) == p->next)) {
                                                        __builtin_prefetch(n->data); /* As ht_lookup() does. */
                                                        CINC(hint_hit);
                                                        return n;
                                                }
                                                CINC(hint_stale); /* Recycled between the checks. */
                                        }
                                }
                        }
                }
        }
        CINC(hint_miss);
        n = peek(mod, p->next);
        if (slot != NULL && n != NULL && READ_ONCE(*slot) != n) {
                WRITE_ONCE(*slot, n);
        }
        return n;
}

static void hint_set(struct path *p, struct node *n) { /* Remember a node that traverse() had to get(). */
        if (LIKELY(p->used >= 0)) {
                struct rung  *r      = &p->rung[p->used];
                struct node  *parent = r->page.node;
                struct node **hint   = __atomic_load_n(&parent->hint, __ATOMIC_ACQUIRE);
                if (LIKELY(hint != NULL)) {
                        WRITE_ONCE(hint[r->pos & hint_mask(parent)], n);
                }
        }
}

enum { NEXT_ROUNDS = 4 }; /* Lockless rounds of an iteration before it takes locks. */

static int traverse(struct path *p) {
        struct t2 *mod   = p->tree->ttype->mod;
#define PREPARE(p, expr) TIMED(traverse_complete(p, (expr)), mod, time_prepare)
#define COMPLETE(expr) TIMED((expr), mod, time_complete)
        int        result;
        ASSERT(p->used == -1);
        ASSERT(p->opt == LOOKUP || p->opt == INSERT || p->opt == DELETE || p->opt == NEXT);
        CINC(traverse);
        p->next = p->tree->root;
        if (p->opt == LOOKUP && p->rec->val != NULL) {
                p->vcap = p->rec->val->len;
        }
        rcu_lock();
        while (true) {
                struct node *n;
                uint64_t     flags = 0;
                COUNTERS_ASSERT(CVAL(rcu) == 1);
                CINC(traverse_iter);
                n = hint_peek(p, mod);
                if (UNLIKELY(n == NULL || rcu_dereference(n->ntype) == NULL)) {
                        rcu_leave(p, NULL);
                        n = TIMED(get(mod, p->next), mod, time_get);
                        if (EISERR(n)) {
                                if (ERRCODE(n) == -ESTALE) {
                                        path_reset(p);
                                        rcu_lock();
                                        continue;
                                } else {
                                        result = ERROR(ERRCODE(n));
                                        break;
                                }
                        } else {
                                NINC(n, traverse_miss);
                                if (UNLIKELY(rcu_enter(p, n))) {
                                        continue;
                                }
                                flags |= PINNED;
                                hint_set(p, n);
                        }
                } else {
                        NINC(n, traverse_hit);
                        node_state_print(n, 'e');
                        if (UNLIKELY(!is_stable(n))) { /* This is racy, but OK. */
                                rcu_leave(p, n);
                                lock(n, READ); /* Wait for stabilisation. */
                                unlock(n, READ);
                                if (UNLIKELY(rcu_enter(p, n))) {
                                        continue;
                                }
                                flags |= PINNED;
                        }
                }
                if (UNLIKELY(p->used + 1 == ARRAY_SIZE(p->rung))) {
                        path_reset(p);
                        continue;
                }
                path_add(p, n, flags);
                if (is_leaf(n)) {
                        if (p->opt == LOOKUP && UNLIKELY(p->locked)) {
                                result = PREPARE(p, lookup_prep(p)); /* Leaves RCU. */
                                if (LIKELY(result == DONE)) {
                                        result = COMPLETE(lookup_complete(p, n));
                                        break;
                                } else if (result < 0) {
                                        break;
                                }
                        } else if (p->opt == LOOKUP) {
                                result = COMPLETE(lookup_complete(p, n));
                                if (UNLIKELY(!path_is_valid(p) || p->locked)) {
                                        path_reset(p);
                                } else if (UNLIKELY(p->load != 0)) {
                                        result = data_load(p);
                                        if (result != 0) {
                                                break;
                                        }
                                } else {
                                        rcu_unlock();
                                        break;
                                }
                        } else if (p->opt == INSERT) {
                                result = PREPARE(p, insert_prep(p)); /* Leaves RCU. */
                                if (LIKELY(result == DONE)) {
                                        result = p->rc ?: COMPLETE(insert_complete(p, n));
                                        break;
                                } else if (result < 0) {
                                        break;
                                }
                        } else if (p->opt == DELETE) {
                                result = PREPARE(p, delete_prep(p)); /* Leaves RCU. */
                                if (LIKELY(result == DONE)) {
                                        result = p->rc ?: COMPLETE(delete_complete(p, n));
                                        break;
                                } else if (result < 0) {
                                        break;
                                }
                        } else {
                                /*
                                 * First, the iterator works like lookup: the call-backs are called without locks and
                                 * without leaving RCU, see next_nolock(). If the path is not valid afterwards, the
                                 * round is discarded and the next one is called with an incremented p->round.
                                 *
                                 * After NEXT_ROUNDS discarded rounds, or if the neighbour is not cached, the iterator
                                 * leaves RCU and pins and locks the path. Unpinning in path_fini() is costly, because
                                 * it has to take the lock on the root node hash bucket. To amortise this overhead few
                                 * upper T2_CURSOR_CACHED layers are cached in the cursor, see next_cache().
                                 */
                                if (LIKELY(!p->locked)) {
                                        bool valid;
                                        if (next_nolock(p, n, &result, &valid)) {
                                                if (LIKELY(valid)) {
                                                        if (UNLIKELY(p->load != 0)) {
                                                                result = data_load(p);
                                                                if (result == 0) {
                                                                        continue;
                                                                }
                                                        } else {
                                                                rcu_unlock();
                                                        }
                                                        break;
                                                }
                                                p->locked = ++p->round >= NEXT_ROUNDS;
                                        } else {
                                                p->locked = true; /* Before any call-back: the round stays. */
                                        }
                                        path_reset(p); /* Also drops the brothers found by neighbour(). */
                                        continue;
                                }
                                result = PREPARE(p, next_prep(p)); /* Leaves RCU. */
                                if (LIKELY(result == DONE)) {
                                        result = COMPLETE(next_complete(p, n));
                                        if (UNLIKELY(p->load != 0)) {
                                                rcu_lock();
                                                result = data_load(p);
                                                if (result == 0) {
                                                        continue;
                                                }
                                        }
                                        break;
                                } else if (result < 0) {
                                        break;
                                }
                        }
                } else {
                        p->next = child_search(n, p, &p->rung[p->used].pos);
                }
        }
        COUNTERS_ASSERT(CVAL(rcu) == 0);
        return result;
#undef PREPARE
#undef COMPLETE
}

static int cookie_node_complete(struct path *p, struct node *n) {
        struct t2_rec *r      = p->rec;
        struct rung   *rung   = &p->rung[0];
        int            result = -ESTALE;
        bool           found;
        SLOT_DEFINE(s, n);
        rec_get(&s, 0);
        buf_clip_node(s.rec.key, n);
        if (buf_cmp(s.rec.key, r->key) > 0) {
                return -ESTALE;
        }
        rec_get(&s, nr(n) - 1);
        buf_clip_node(s.rec.key, n);
        if (buf_cmp(s.rec.key, r->key) < 0) {
                return -ESTALE;
        }
        found = leaf_search(n, p, &s);
        if (found && s.ext) {
                return -ESTALE;
        }
        switch (p->opt) {
        case LOOKUP:
                result = found ? val_copy(r, n, &s) : -ENOENT;
                read_fence();
                if (!page_seq_is_valid(&rung->page)) { /* No need to run full path_is_valid(). */
                        result = -ESTALE;
                }
                break;
        case INSERT:
        case DELETE:
                if (found == (p->opt == DELETE)) {
                        rcu_leave(p, NULL);
                        result = lock(n, WRITE);
                        if (LIKELY(result == 0)) {
                                result = traverse_complete(p, 0);
                                if (LIKELY(result == DONE)) {
                                        if (p->opt == INSERT) {
                                                result = rec_insert(n, s.idx + 1, r, false, &rung->page.cap);
                                                if (result == -ENOSPC) {
                                                        result = -ESTALE;
                                                }
                                        } else if (nr(n) > 1) {
                                                rec_delete(n, s.idx, &rung->page.cap);
                                                result = 0;
                                        } else {
                                                result = -ESTALE; /* The leaf becomes empty: delete_balance(). */
                                        }
                                        if (result == 0) {
                                                path_txadd(p);
                                        }
                                        rcu_lock();
                                } else {
                                        result = -ESTALE;
                                }
                                unlock(n, WRITE);
                        }
                } else {
                        result = p->opt == INSERT ? -EEXIST : -ENOENT;
                        read_fence();
                        if (!page_seq_is_valid(&rung->page)) { /* As for LOOKUP: n could change under the search. */
                                result = -ESTALE;
                        }
                }
                break;
        case NEXT:
                break; /* TODO: implement. */
        default:
                IMMANENTISE("Wrong opt: %i", p->opt);
        }
        return result;
}

static int cookie_try(struct path *p) {
        struct t2_rec *r      = p->rec;
        int            result = -ESTALE;
        ASSERT(p->used == -1);
        rcu_lock();
        if (cookie_is_valid(&r->cookie)) {
                struct node *n = COF(r->cookie.hi, struct node, cookie);
                if (is_leaf(n)) { /* TODO: More checks? */
                        path_add(p, n, 0);
                        result = cookie_node_complete(p, n);
                        path_fini(p, false);
                }
        }
        rcu_unlock();
        return result;
}

static int traverse_result(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx, enum optype opt) {
        int         result;
        struct path p = {};
        counters_check(t->ttype->mod);
        path_init(&p, t, r, tx, opt);
        result = -ESTALE; /* cookie_try(&p); --- cookies are not efficient, until right delimiting key is known. */
        if (result == -ESTALE) {
                CINC(cookie_miss);
                result = TIMED(traverse(&p), t->ttype->mod, time_traverse);
        } else {
                CINC(cookie_hit);
        }
        cache_sync(t->ttype->mod);
        path_fini(&p, false);
        counters_check(t->ttype->mod);
        return result;
}

static int lookup(struct t2_tree *t, struct t2_rec *r) {
        return traverse_result(t, r, NULL, LOOKUP);
}

static int insert(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx) {
        return traverse_result(t, r, tx, INSERT);
}

static int delete(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx) {
        int result;
        do {
                result = traverse_result(t, r, tx, DELETE);
        } while (UNLIKELY(result == JOINED));
        return result;
}

static int next_after(struct t2_cursor *c) { /* Starts from the least key greater than ->curkey. */
        struct t2_buf   val = {};
        int32_t         len = buf_len(&c->curkey) + 1;
        struct scratch *buf = glue_get(2 * len);
        int             result;
        if (LIKELY(buf != NULL)) {
                struct t2_buf key = { .addr = buf->data,       .len = len };
                struct t2_buf scr = { .addr = buf->data + len, .len = len };
                struct t2_rec r   = { .key = &key, .val = &val, .scr = &scr, .vcb = (void *)c };
                memcpy(key.addr, c->curkey.addr, len - 1);
                buf->data[len - 1] = 0;
                result = traverse_result(c->tree, &r, NULL, NEXT);
                glue_put(buf);
        } else {
                result = ERROR(-ENOMEM);
        }
        c->after |= result < 0;
        return result;
}

static int next(struct t2_cursor *c) {
        struct t2_buf val = {};
        struct t2_rec r = {
                .key = &c->curkey,
                .val = &val,
                .scr = &c->scr,
                .vcb = (void *)c /* Erm... */
        };
        if (UNLIKELY(c->after)) {
                return next_after(c);
        }
        r.scr->len = buf_len(r.key);
        return traverse_result(c->tree, &r, NULL, NEXT);
}

/*
 * A split balances the node before it inserts, see shift() and cut_plan(). The key with a child address has to be shorter
 * than a quarter of an internal node. The formats have 16-bit lengths, see also HEAP_END.
 */
static bool rec_is_valid(struct t2_tree *t, const struct t2_rec *r) {
        int64_t vlen = UNLIKELY(rec_is_ext(t, r)) ? SOF(struct dref) : buf_len(r->val);
        return  buf_len(r->key) < UINT16_MAX && vlen <= UINT16_MAX &&
                buf_len(r->key) + min_64(vlen, SOF(struct dref)) < rec_max(t->ttype->ntype(t, 0)->shift) &&
                buf_len(r->key) + vlen < rec_big(t->ttype->ntype(t, 0)->shift) &&
                4 * ((int64_t)buf_len(r->key) + SOF(taddr_t)) < 1ll << t->ttype->ntype(t, 1)->shift;
}

int t2_lookup(struct t2_tree *t, struct t2_rec *r) {
        ASSERT(thread_registered);
        eclear();
        return lookup(t, r);
}

int t2_delete(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx) {
        ASSERT(thread_registered);
        ASSERT(buf_len(r->key) > 0);
        eclear();
        return delete(t, r, tx);
}

int t2_insert(struct t2_tree *t, struct t2_rec *r, struct t2_tx *tx) {
        ASSERT(thread_registered);
        ASSERT(buf_len(r->key) > 0);
        ASSERT(rec_is_valid(t, r));
        eclear();
        return LIKELY(buf_len(r->val) <= t->ttype->mod->vmax) ? insert(t, r, tx) : ERROR(-E2BIG);
}

int t2_cursor_init(struct t2_cursor *c, struct t2_buf *key) {
        ASSERT(thread_registered);
        ASSERT(IS0(&c->cached)); /* The caller zeroes the cursor; t2_cursor_fini() clears it for reuse. */
        ASSERT(buf_len(key) <= buf_len(&c->curkey));
        ASSERT(buf_len(&c->scr) == buf_len(&c->curkey));
        ASSERT(c->dir == T2_LESS || c->dir == T2_MORE);
        eclear();
        buf_copy(&c->curkey, key);
        c->maxlen = buf_len(&c->curkey);
        c->curkey.len = buf_len(key);
        c->after  = false;
        return 0;
}

void t2_cursor_fini(struct t2_cursor *c) {
        ASSERT(thread_registered);
        eclear();
        for (int i = 0; i < ARRAY_SIZE(c->cached); ++i) {
                if (c->cached[i] != NULL) {
                        put(c->cached[i]);
                        c->cached[i] = NULL;
                }
        }
        c->curkey.len = c->maxlen;
        c->scr.len = c->maxlen;
}

int t2_cursor_next(struct t2_cursor *c) {
        ASSERT(thread_registered);
        eclear();
        return next(c);
}

int t2_lookup_ptr(struct t2_tree *t, void *key, void *scr, int32_t ksize, void *val, int32_t vsize) {
        struct t2_buf kbuf = { .addr = key, .len = ksize };
        struct t2_buf vbuf = { .addr = val, .len = vsize };
        struct t2_buf cbuf = { .addr = scr, .len = ksize };
        struct t2_rec r = {
                .key = &kbuf,
                .val = &vbuf,
                .scr = &cbuf
        };
        ASSERT(thread_registered);
        eclear();
        return lookup(t, &r);
}

int t2_insert_ptr(struct t2_tree *t, void *key, void *scr, int32_t ksize, void *val, int32_t vsize, struct t2_tx *tx) {
        struct t2_buf kbuf = { .addr = key, .len = ksize };
        struct t2_buf vbuf = { .addr = val, .len = vsize };
        struct t2_buf cbuf = { .addr = scr, .len = ksize };
        struct t2_rec r = {
                .key = &kbuf,
                .val = &vbuf,
                .scr = &cbuf
        };
        ASSERT(thread_registered);
        ASSERT(rec_is_valid(t, &r));
        eclear();
        return LIKELY(vsize <= t->ttype->mod->vmax) ? insert(t, &r, tx) : ERROR(-E2BIG);
}

int t2_delete_ptr(struct t2_tree *t, void *key, void *scr, int32_t ksize, struct t2_tx *tx) {
        struct t2_buf kbuf = { .addr = key, .len = ksize };
        struct t2_buf cbuf = { .addr = scr, .len = ksize };
        struct t2_rec r = {
                .key = &kbuf,
                .scr = &cbuf
        };
        ASSERT(thread_registered);
        eclear();
        return delete(t, &r, tx);
}

struct t2_tx *t2_tx_make(struct t2 *mod) {
        return TXCALL(mod->te, make(mod->te));
}

int t2_tx_open(struct t2 *mod, struct t2_tx *tx) {
        return TIMED(TXCALL(mod->te, open(mod->te, tx)), mod, time_open);
}

void t2_tx_close(struct t2 *mod, struct t2_tx *tx) {
        TXCALL(mod->te, close(mod->te, tx));
}

int t2_tx_wait(struct t2 *mod, struct t2_tx *tx, bool force) {
        return TXCALL(mod->te, wait(mod->te, tx, force));
}

void t2_tx_done(struct t2 *mod, struct t2_tx *tx) {
        return TXCALL(mod->te, done(mod->te, tx));
}

int t2_ll_reserve(struct t2 *mod, struct t2_tx *tx, int32_t nodes) {
        return TXCALL(mod->te, ll_reserve(mod->te, tx, nodes));
}

void t2_ll_add(struct t2 *mod, struct t2_tx *tx, int16_t user, const struct t2_buf *rec) {
        TXCALL(mod->te, ll_add(mod->te, tx, user, rec));
}

/* @cookie */

#if ON_LINUX

static int cacheline_size() {
        return sysconf(_SC_LEVEL1_DCACHE_LINESIZE);
}

static bool addr_is_valid(void *addr) {
        bool result;
        jmp_buf buf;
        ASSERT(addr_check.buf == NULL);
        if (setjmp(buf) != 0) {
                result = false;
        } else {
                addr_check.buf = &buf;
                uint64_t val = *(volatile uint64_t *)addr;
                addr_check.buf = NULL;
                (void)val;
                result = true;
        }
        return result;
}

#elif ON_DARWIN

#include <sys/sysctl.h>

static int cacheline_size() {
        size_t cacheline = 0;
        size_t size      = sizeof(cacheline);
        NOFAIL(sysctlbyname("hw.cachelinesize", &cacheline, &size, NULL, 0));
        return cacheline;
}

/* https://stackoverflow.com/questions/56177752/safely-checking-a-pointer-for-validity-in-macos */
static bool addr_is_valid(void *addr) {
        vm_map_t                       task    = mach_task_self();
        mach_vm_address_t              address = (mach_vm_address_t)addr;
        mach_msg_type_number_t         count   = VM_REGION_BASIC_INFO_COUNT_64;
        mach_vm_size_t                 size    = 0;
        vm_region_basic_info_data_64_t info;
        mach_port_t                    object_name;
        kern_return_t                  ret;
        ret = mach_vm_region(task, &address, &size, VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &count, &object_name);
        return ret == KERN_SUCCESS &&
                address <= ((mach_vm_address_t)addr) &&
                ((mach_vm_address_t)(addr + sizeof(uint64_t))) <= address + size &&
                (info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE);
}

#endif

static uint64_t cgen = 0;

static void cookie_complete(struct path *p, struct node *n) {
        cookie_load(&n->cookie, &p->rec->cookie);
}

static void cookie_load(uint64_t *addr, struct t2_cookie *k) {
        k->lo = *addr;
        k->hi = (uint64_t)addr;
}

static bool cookie_is_valid(const struct t2_cookie *k) {
        void *addr = (void *)k->hi;
        return addr != NULL && addr_is_valid(addr) && *(uint64_t *)addr == k->lo;
}

static void cookie_invalidate(uint64_t *addr) {
        *addr = 0;
}

static void cookie_make(uint64_t *addr) {
        *addr = ++cgen;
}

/* @cache */

static bool cache_invariant(struct cache *c) {
        return FORALL(i, ARRAY_SIZE(c->pool.free), WITH_LOCK(c->pool.free[i].nr == cds_list_length(&c->pool.free[i].head),
                                                             &c->pool.free[i].lock));
}

static int cache_init0(struct t2 *mod, const struct t2_conf *conf) {
        struct cache *c = &mod->cache;
        int           result;
        int           sh_nr;
        int           briard_nr;
        int           buhund_nr;
        if ((result = -thread_start(&c->md.thread, &maxwelld, mod)) != 0) {
                return ERROR(result);
        }
        if ((result = -pthread_mutex_init(&c->cleanlock, NULL)) != 0) {
                return ERROR(result);
        }
        CDS_INIT_LIST_HEAD(&c->eio);
        /* First allocate everything, then start all the threads. */
        buhund_nr = 1 << conf->cache_buhund_shift;
        c->buhund_shift = conf->cache_buhund_shift;
        c->buhund = mem_alloc_align(buhund_nr * sizeof c->buhund[0], alignof(struct shepherd));
        if (c->buhund == NULL) {
                return ERROR(-ENOMEM);
        }
        for (c->buhund_nr = 0; c->buhund_nr < buhund_nr; ++c->buhund_nr) {
                struct shepherd *sh = &c->buhund[c->buhund_nr];
                if ((result = sh_init(sh, mod, c->buhund_nr, 0, IO_QUEUE)) != 0) {
                        return ERROR(result);
                }
        }
        briard_nr = 1 << conf->cache_briard_shift;
        c->briard_shift = conf->cache_briard_shift;
        c->briard = mem_alloc_align(briard_nr * sizeof c->briard[0], alignof(struct shepherd));
        if (c->briard == NULL) {
                return ERROR(-ENOMEM);
        }
        for (c->briard_nr = 0; c->briard_nr < briard_nr; ++c->briard_nr) {
                struct shepherd *sh = &c->briard[c->briard_nr];
                if ((result = sh_init(sh, mod, c->briard_nr, c->buhund_shift - c->briard_shift, IO_QUEUE)) != 0) {
                        return ERROR(result);
                }
        }
        sh_nr = 1 << conf->cache_shepherd_shift;
        c->sh_shift = conf->cache_shepherd_shift;
        c->sh = mem_alloc_align(sh_nr * sizeof c->sh[0], alignof(struct shepherd));
        if (c->sh == NULL) {
                return ERROR(-ENOMEM);
        }
        for (c->sh_nr = 0; c->sh_nr < sh_nr; ++c->sh_nr) {
                struct shepherd *sh = &c->sh[c->sh_nr]; /* Shepherds do most writes, give them larger queues. */
                if ((result = sh_init(sh, mod, c->sh_nr, c->buhund_shift - c->sh_shift, 2 * IO_QUEUE)) != 0) {
                        return ERROR(result);
                }
        }
        for (int i = 0; i < buhund_nr; ++i) {
                struct shepherd *sh = &c->buhund[i];
                if ((result = -thread_start(&sh->thread, &buhund, sh)) != 0) {
                        return ERROR(result);
                }
        }
        for (int i = 0; i < briard_nr; ++i) {
                struct shepherd *sh = &c->briard[i];
                if ((result = -thread_start(&sh->thread, &briard, sh)) != 0) {
                        return ERROR(result);
                }
        }
        for (int i = 0; i < sh_nr; ++i) {
                struct shepherd *sh = &c->sh[i];
                if ((result = -thread_start(&sh->thread, &shepherd, sh)) != 0) {
                        return ERROR(result);
                }
        }
        return 0;
}

static int cache_init(struct t2 *mod, const struct t2_conf *conf) {
        int result = cache_init0(mod, conf);
        if (result != 0) {
                cache_fini(mod);
        }
        return result;
}

static void cache_fini(struct t2 *mod) {
        struct cache *c = &mod->cache;
        struct {
                struct shepherd *sh;
                int              nr;
        } group[] = { { c->sh, c->sh_nr }, { c->briard, c->briard_nr }, { c->buhund, c->buhund_nr } };
        bool more = true;
        /*
         * Stop all threads before finalising any: completing a write in flight can put a node, copied on write and
         * dirtied again, into the queue of any buhund (pageout_done()). Then drain the writes and write out queued nodes
         * until nothing is left.
         */
        for (int g = 0; g < ARRAY_SIZE(group); ++g) {
                for (int i = 0; i < group[g].nr; ++i) {
                        struct shepherd *sh = &group[g].sh[i];
                        if (!IS0(&sh->thread)) {
                                sh->shutdown = true;
                                sh_signal(sh);
                                NOFAIL(pthread_join(sh->thread, NULL));
                        }
                }
        }
        while (more) {
                more = false;
                for (int g = 0; g < ARRAY_SIZE(group); ++g) {
                        for (int i = 0; i < group[g].nr; ++i) {
                                if (group[g].sh[i].ctx.used > 0) {
                                        pageout_drain(&group[g].sh[i].ctx);
                                        more = true;
                                }
                        }
                }
                for (int i = 0; i < c->buhund_nr; ++i) {
                        struct shepherd *sh = &c->buhund[i];
                        WITH_LOCK_VOID(queue_steal(&sh->queue), &sh->queue.lock);
                        while (!cds_list_empty(&sh->queue.tail)) {
                                buhund_page(sh, COF(sh->queue.tail.prev, struct node, free));
                                more = true;
                        }
                }
        }
        for (int g = 0; g < ARRAY_SIZE(group); ++g) {
                for (int i = 0; i < group[g].nr; ++i) {
                        sh_fini(&group[g].sh[i]);
                }
        }
        mem_free(c->buhund);
        mem_free(c->briard);
        mem_free(c->sh);
        ASSERT(cds_list_empty(&c->eio));
        NOFAIL(pthread_mutex_destroy(&c->cleanlock));
        cache_clean(mod);
        if (!IS0(&c->md.thread)) {
                c->md_shutdown = true;
                NOFAIL(WITH_LOCK(pthread_cond_signal(&c->want), &c->lock));
                NOFAIL(pthread_join(c->md.thread, NULL));
        }
}

static bool pinned(const struct node *n, const struct t2_te *te) {
        return TXCALL(te, pinned(te, (void *)n));
}

static void node_iovec(struct node *n, struct iovec *v) {
        v->iov_base = n->data;
        v->iov_len  = nsize(n);
}

static void node_lock(struct node *n) {
        COUNTERS_ASSERT(CVAL(wlock) == 0);
        NOFAIL(pthread_rwlock_wrlock(&n->lock));
        CINC(wlock);
}

static void node_unlock(struct node *n) {
        COUNTERS_ASSERT(CVAL(wlock) > 0);
        CDEC(wlock);
        NOFAIL(pthread_rwlock_unlock(&n->lock));
}

static int node_trylock(struct node *n) {
        int result = -pthread_rwlock_trywrlock(&n->lock);
        ASSERT(result == 0 || result == -EBUSY);
        if (COUNTERS && result == 0) {
                CINC(wlock);
        }
        return result;
}

static struct pageout_req *req_get(struct pageout_ctx *ctx) {
        struct pageout_req *req;
        if (LIKELY(ctx->free != NULL)) {
                req = ctx->free;
                ctx->free = req->next;
                req->next = NULL;
        } else {
                req = mem_alloc(sizeof *req);
        }
        return req;
}

static void req_put(struct pageout_ctx *ctx, struct pageout_req *req) {
        req->next = ctx->free;
        ctx->free = req;
}

static bool pageout_ctx_invariant(const struct pageout_ctx *ctx) {
        return cds_list_length(&ctx->inflight) == ctx->used;
}

static int pageout_ctx_init(struct pageout_ctx *ctx, struct t2 *mod, int queue, int idx, int cow_shift) {
        ctx->ctx = SCALL(mod, create, queue);
        if (EISOK(ctx->ctx)) {
                ctx->avail = queue;
                ctx->mod = mod;
                CDS_INIT_LIST_HEAD(&ctx->inflight);
                ctx->idx = idx;
                ctx->cow_shift = cow_shift;
                ASSERT(pageout_ctx_invariant(ctx));
                return 0;
        } else {
                int err = ERROR(ERRCODE(ctx->ctx));
                ctx->ctx = NULL;
                return err;
        }
}

static void req_callback(struct rcu_head *head) {
        /*
         * Lockless lookup can elevate node's reference counter and leave rcu,
         * but it will reload node->data, so this is safe. I think.
         */
        struct pageout_req *req = COF(head, struct pageout_req, rcu);
        mem_free(req->data);
        mem_free(req);
}

enum { PRESSURE_DROP_ALL = 8 };

static bool want_take(struct pool *p, int64_t units) { /* Claims a part of unmet demand, see pool_claim(). */
        int64_t want = atomic_load(&p->want);
        while (want > 0) {
                if (atomic_compare_exchange_weak(&p->want, &want, max_64(want - units, 0))) {
                        return true;
                }
        }
        return false;
}

static int node_clean(struct node *n) {
        struct cache *c    = &n->mod->cache;
        int           bits = taddr_sbits(n->addr);
        int           kpa;
        TXCALL(n->mod->te, clean(n->mod->te, (struct t2_node **)&n, 1));
        node_state_print(n, 'C');
        NMOD(n, page_dirty_nr, n->dirty_nr);
        NMOD(n, page_lsn_diff, n->lsn_hi - n->lsn_lo);
        n->flags &= ~(DIRTY|PAGING); /* The only place where DIRTY is cleared. */
#if COUNTERS
        n->dirty_nr = 0;
#endif
        /*
         * Under stress, a cold node is dropped. A hot one is dropped only to meet a thread waiting for a free node, and
         * no more than it needs: write-back may run far ahead of demand, and dropping every node written empties the cache.
         */
        if (stress(&c->pool, &kpa)) {
                bool cold = !is_hotter(krate(&n->kelvin, bolt(n)), c->md.crittemp, c->md.critfrac, ++shepherd_hand);
                if (cold || (kpa >= PRESSURE_DROP_ALL && want_take(&c->pool, 1 << bits))) {
                        node_state_print(n, cold ? 'N' : 'M');
                        NINC(n, direct_put);
                        n->flags |= NOCACHE;
                }
        }
        n->lsn_lo = n->lsn_hi = 0;
        return 1 << bits;
}

static void pageout_done(struct pageout_ctx *ctx, struct pageout_req *req, int32_t nob) {
        struct node *n = req->node;
        ASSERT(pageout_ctx_invariant(ctx));
        EXPENSIVE_ASSERT(cds_list_contains(&ctx->inflight, &n->free));
        if (LIKELY(nob == taddr_ssize(n->addr))) {
                CINC(write);
                CADD(write_bytes, taddr_ssize(n->addr));
                cds_list_del_init(&n->free);
                --ctx->used;
                ++ctx->avail;
                iocache_publish(&ctx->mod->ioc, n->addr, req->packed);
                req->packed = NULL;
                node_lock(n);
                ASSERT(n->flags & DIRTY);
                ASSERT(!!(n->flags & PAGING) == (n->data == req->data));
                if (n->data == req->data) {
                        node_clean(n);
                        req_put(ctx, req);
                } else {
                        if (req->lsn <= n->lsn_hi) {
                                int              bidx   = (ctx->idx << ctx->cow_shift) + (shepherd_hand++ & MASK(ctx->cow_shift));
                                struct cache    *c      = &ctx->mod->cache;
                                struct shepherd *buhund = &c->buhund[bidx];
                                ASSERT(bidx < c->buhund_nr);
                                n->lsn_lo = req->lsn;
                                ref(n);
                                NINC(n, buhund_queued);
                                node_state_print(n, 'H');
                                queue_put(&buhund->queue, &n->free);
                                sh_signal(buhund);
                        } else { /* COWed, but not re-dirtied. */
                                node_clean(n);
                        }
                        call_rcu_memb(&req->rcu, &req_callback);
                }
                node_unlock(n);
                put(n);
        } else {
                if (EISOK(req->packed)) {
                        mem_free(req->packed);
                }
                req->packed = NULL;
                iocache_del(&ctx->mod->ioc, n->addr);
                LOG(n->mod, "Pageout failure: %"PRIx64": %i.", req->node->addr, nob);
        }
        ASSERT(pageout_ctx_invariant(ctx));
}

static void pageout_complete_req(struct pageout_ctx *ctx, struct pageout_req *req, int32_t nob) {
        if (EISOK(req)) {
                pageout_done(ctx, req, nob);
                ASSERT(ctx->used >= 0);
        } else {
                LOG(ctx->mod, "Error waiting for io completion: %i.", ERRCODE(req));
        }
}

static void pageout_complete(struct pageout_ctx *ctx) {
        int32_t             nob;
        struct pageout_req *req = SCALL(ctx->mod, end, ctx->ctx, &nob, true);
        pageout_complete_req(ctx, req, nob);
}

static void pageout_complete_pending(struct pageout_ctx *ctx) {
        int32_t             nob;
        struct pageout_req *req;
        while ((req = SCALL(ctx->mod, end, ctx->ctx, &nob, false)) != NULL) {
                pageout_complete_req(ctx, req, nob);
        }
}

static void pageout_drain(struct pageout_ctx *ctx) {
        ASSERT(pageout_ctx_invariant(ctx));
        while (ctx->used > 0) {
                pageout_complete(ctx);
        }
}

static void pageout_ctx_fini(struct pageout_ctx *ctx) {
        pageout_drain(ctx);
        SCALL(ctx->mod, done, ctx->ctx);
        ASSERT(pageout_ctx_invariant(ctx));
        ASSERT(cds_list_empty(&ctx->inflight));
        while (ctx->free != NULL) {
                mem_free(req_get(ctx));
        }
}

static int pageout(struct node *n, struct pageout_ctx *ctx) {
        struct t2          *mod = n->mod;
        struct pageout_req *req;
        struct iovec        vec;
        int                 result;
        NINC(n, page_out);
        ASSERT(ctx->avail >= 0);
        ASSERT(cds_list_empty(&n->free));
        ASSERT(pageout_ctx_invariant(ctx));
        node_iovec(n, &vec);
        req = req_get(ctx);
        if (UNLIKELY(req == NULL)) {
                node_unlock(n);
                return ERROR(-ENOMEM);
        }
        req->node = n;
        req->data = n->data;
        if (TRANSACTIONS) {
                req->lsn = TXCALL(mod->te, lsn(mod->te));
        }
        n->flags |= PAGING;
        node_state_print(n, 'W');
        cds_list_add(&n->free, &ctx->inflight);
        EXPENSIVE_ASSERT(is_sorted(n));
        node_unlock(n);
        ++ctx->used;
        --ctx->avail;
        result = SCALL(mod, write, n->addr, 1, &vec, ctx->ctx, req);
        NMOD(n, page_queue, ctx->used);
        /*
         * After the submission, to overlap with the write, and before the completion, which only this thread reaps.
         * req->data is stable: PAGING makes writers COW.
         */
        req->packed = result >= 0 ? iocache_pack(&mod->ioc, n->addr, req->data) : NULL;
        if (UNLIKELY(result > 0)) { /* Sync IO. */
                pageout_complete_req(ctx, req, taddr_ssize(n->addr));
                result = 0;
        }
        if (UNLIKELY(result != 0)) {
                LOG(mod, "Cannot submit pageout: %"PRIx64": %i.", n->addr, result);
                --ctx->used;
                ++ctx->avail;
                cds_list_del_init(&n->free);
        }
        ASSERT(pageout_ctx_invariant(ctx));
        return result;
}

static void cache_clean(struct t2 *mod) {
        for (int32_t scan = 0; scan < (1 << mod->ht.shift); ++scan) {
                struct cds_hlist_head *head = ht_head(&mod->ht, scan);
                struct node           *n;
                cds_hlist_for_each_entry_2(n, head, hash) {
                        ASSERT(!(n->flags & (DIRTY|PAGING)) && n->lsn_lo == 0 && n->lsn_hi == 0 && n->ref == 0);
                }
        }
}

static bool canpage(const struct node *n, const struct t2_te *te) {
        ASSERT((n->flags&DIRTY) && !(n->flags&PAGING));
        return !TRANSACTIONS || te == NULL || !pinned(n, te);
}

static void pageout_prep(struct pageout_ctx *ctx) {
        ASSERT(pageout_ctx_invariant(ctx));
        pageout_complete_pending(ctx);
        if (UNLIKELY(ctx->avail == 0 && ctx->ctx != NULL)) {
                pageout_complete(ctx);
        }
        ASSERT(ctx->avail > 0);
        ASSERT(pageout_ctx_invariant(ctx));
}

static int pageout_locked(struct node *n, const struct t2_te *te, struct pageout_ctx *ctx) {
        ASSERT(pageout_ctx_invariant(ctx));
        ASSERT((n->flags & DIRTY) && !(n->flags & PAGING));
        if (LIKELY(canpage(n, te))) {
                return pageout(n, ctx);
        }
        node_unlock(n);
        return +1;
}

static int pageout_node(struct node *n, const struct t2_te *te, struct pageout_ctx *ctx) {
        pageout_prep(ctx);
        node_lock(n);
        return pageout_locked(n, te, ctx);
}

static void queue_print(const struct cds_list_head *q) {
        struct node *n;
        int i = 0;
        cds_list_for_each_entry(n, q, free) {
                printf("%4i: ", i++);
                header_print(n);
        }
}

enum { MAX_CHECK = 200 };

static bool queues_are_ordered(const struct cds_list_head *q0, const struct cds_list_head *q1) {
        lsn_t min = MAX_LSN;
        struct node *n;
        int i = 0;
        cds_list_for_each_entry(n, q0, free) {
                if (n->lsn_lo > min) {
                        printf("Misordered q0[%i]: %"PRId64" > %"PRId64"\n", i, n->lsn_lo, min);
                        printf("q0: ");
                        queue_print(q0);
                        if (q1 != NULL) {
                                printf("q1: ");
                                queue_print(q1);
                        }
                        return false;
                }
                min = n->lsn_lo;
                if (++i > MAX_CHECK) {
                        break;
                }
        }
        if (q1 != NULL) {
                i = 0;
                cds_list_for_each_entry(n, q1, free) {
                        if (n->lsn_lo > min) {
                                printf("Misordered q1[%i]: %"PRId64" > %"PRId64"\n", i, n->lsn_lo, min);
                                printf("q0: ");
                                queue_print(q0);
                                printf("q1: ");
                                queue_print(q1);
                                return false;
                        }
                        min = n->lsn_lo;
                        if (++i > MAX_CHECK) {
                                break;
                        }
                }
        }
        return true;
}

static lsn_t sh_list_min(const struct cds_list_head *head, struct node **out) {
        lsn_t min = MAX_LSN;
        struct node *n;
        struct node *m = NULL;
        cds_list_for_each_entry(n, head, free) {
                if (n->lsn_lo < min) {
                        min = n->lsn_lo;
                        m = n;
                }
        }
        if (out != NULL) {
                *out = m;
        }
        return min;
}

static bool sh_invariant(struct shepherd *sh) {
        return  pageout_ctx_invariant(&sh->ctx) && sh->min != MAX_LSN &&
                (!sh->queue.unordered ? queues_are_ordered(&sh->queue.tail, &sh->ctx.inflight) : true) &&
                WITH_LOCK((!sh->queue.unordered ? queues_are_ordered(&sh->queue.head, &sh->queue.tail) : true) &&
                          (TRANSACTIONS && sh->ctx.mod->te != NULL ? sh->min <= min_64(min_64(sh_list_min(&sh->queue.head, NULL), sh_list_min(&sh->queue.tail, NULL)),
                                                                                       sh_list_min(&sh->ctx.inflight, NULL)) : true), &sh->queue.lock);
}

static const lsn_t maxlsn = MAX_LSN;

static int sh_init(struct shepherd *sh, struct t2 *mod, int idx, int cow_shift, int queue) {
        queue_init(&sh->queue);
        NOFAIL(pthread_cond_init(&sh->wantclean, NULL));
        NOFAIL(pthread_cond_init(&sh->drained, NULL));
        for (int i = 0; i < ARRAY_SIZE(sh->par); ++i) {
                sh->par[i] = &maxlsn;
        }
        return pageout_ctx_init(&sh->ctx, mod, queue, idx, cow_shift);
}

static void sh_fini(struct shepherd *sh) {
        EXPENSIVE_ASSERT(sh_invariant(sh));
        pageout_ctx_fini(&sh->ctx);
        NOFAIL(pthread_cond_destroy(&sh->drained));
        NOFAIL(pthread_cond_destroy(&sh->wantclean));
        queue_fini(&sh->queue);
}

static void sh_signal(struct shepherd *sh) {
        NOFAIL(WITH_LOCK(pthread_cond_signal(&sh->wantclean), &sh->queue.lock));
}

static void sh_broadcast(struct t2 *mod) {
        struct cache *c = &mod->cache;
        for (int i = 0; i < c->sh_nr; ++i) {
                sh_signal(&c->sh[i]);
        }
        for (int i = 0; i < c->briard_nr; ++i) {
                sh_signal(&c->briard[i]);
        }
        for (int i = 0; i < c->buhund_nr; ++i) {
                sh_signal(&c->buhund[i]);
        }
}

static void sh_print(const struct shepherd *sh) {
        printf("[%8"PRId64" : %8d + %8d : %5d] ", sh->min, sh->queue.head_nr, sh->queue.tail_nr, sh->ctx.used);
}

static void sh_unlock(struct shepherd *sh) {
        if (sh != NULL) {
                NOFAIL(pthread_cond_signal(&sh->wantclean));
                mutex_unlock(&sh->queue.lock);
        }
}

enum { CLUSTERING_SHIFT = 4 };

static void sh_add(struct t2 *mod, struct node **ns, int nr) {
        struct cache    *c  = &mod->cache;
        struct shepherd *sh = NULL;
        for (int i = 0; i < nr; ++i) {
                struct node *n = ns[i];
                int idx = ht_hash(n->addr >> CLUSTERING_SHIFT) & MASK(c->sh_shift);
                ASSERT(n->flags & DIRTY);
                ASSERT(!(n->flags & (PAGING|HEARD_BANSHEE))); /* NOCACHE is only a hint, see node_clean(). */
                ref(n);
                node_state_print(n, 'Q');
                NINC(n, shepherd_queued);
                if (sh != &c->sh[idx]) {
                        sh_unlock(sh);
                        sh = &c->sh[idx];
                        mutex_lock(&sh->queue.lock);
                }
                queue_put_locked(&sh->queue, &n->free);
        }
        sh_unlock(sh);
}

static lsn_t sh_total_min(struct cache *c) { /* TODO: sh_list_min(&c->eio). */
        return min_64(min_64(FOLD(i, m, c->sh_nr,     MAX_LSN, min_64(m, c->sh[i].min)),
                             FOLD(i, m, c->briard_nr, MAX_LSN, min_64(m, c->briard[i].min))),
                             FOLD(i, m, c->buhund_nr, MAX_LSN, min_64(m, c->buhund[i].min)));
}

static struct node *sh_min(struct shepherd *sh) {
        struct t2    *mod = sh->ctx.mod;
        struct queue *q   = &sh->queue;
        struct node  *n   = NULL;
        /*
         * To maintain monotonic sh->min, take the minimum across the
         * canines that can punt cows to this one (see pageout_done()).
         */
        lsn_t min   = FOLD(i, m, ARRAY_SIZE(sh->par), MAX_LSN, min_64(m, *sh->par[i]));
        lsn_t floor = cds_list_empty(&q->tail) && TRANSACTIONS ? TXCALL(mod->te, floor(mod->te)) : 0; /* Before the queue is checked. */
        if (sh->queue.unordered) {
                /* This must go after par[] calculation to win races with cows. */
                WITH_LOCK_VOID(queue_steal(q), &q->lock);
                /* Buhund's queue and, hence, inflight are not sorted by lsn. */
                min = min_64(min, min_64(sh_list_min(&sh->ctx.inflight, NULL),
                                         sh_list_min(&q->tail, &n)));
        } else {
                if (UNLIKELY(cds_list_empty(&q->tail))) {
                        WITH_LOCK_VOID(queue_steal(q), &q->lock);
                }
                if (!cds_list_empty(&sh->ctx.inflight)) {
                        struct node *tail = COF(sh->ctx.inflight.prev, struct node, free);
                        min = min_64(min, tail->lsn_lo);
                }
                if (!cds_list_empty(&q->tail)) {
                        n = COF(q->tail.prev, struct node, free);
                        min = min_64(min, n->lsn_lo);
                }
        }
        ASSERT(min >= sh->min || min == MAX_LSN);
        if (min == MAX_LSN) { /* Nothing to write: do not hold the log. */
                min = floor;
        }
        if (TRANSACTIONS && !sh->note && mod->te != NULL && min > sh->min) {
                sh->min = min;
                atomic_thread_fence(memory_order_seq_cst); /* Of concurrent updaters, the last must see all minima. */
                TXCALL(mod->te, maxpaged(mod->te, sh_total_min(&mod->cache)));
        }
        return n;
}

static void sh_wait_idle_one(struct shepherd *sh) {
        mutex_lock(&sh->queue.lock);
        /*
         * The thread can sleep with queued nodes, or be signalled, but not running yet. Do not wait on ->wantclean: this
         * would steal its signals. While it sleeps, it has no writes in flight, see sh_wait().
         */
        while (!sh->idle || sh->queue.head_nr + sh->queue.tail_nr > 0) {
                NOFAIL(pthread_cond_wait(&sh->drained, &sh->queue.lock));
        }
        mutex_unlock(&sh->queue.lock);
}

static void sh_wait_idle(struct t2 *mod) {
        struct cache *c = &mod->cache;
        for (int i = 0; i < c->sh_nr; ++i) {
                sh_wait_idle_one(&c->sh[i]);
        }
        for (int i = 0; i < c->briard_nr; ++i) {
                sh_wait_idle_one(&c->briard[i]);
        }
        for (int i = 0; i < c->buhund_nr; ++i) {
                sh_wait_idle_one(&c->buhund[i]);
        }
}

static void sh_wait(struct shepherd *sh) {
        ASSERT(cds_list_empty(&sh->ctx.inflight));
        sh->idle = true;
        NOFAIL(pthread_cond_broadcast(&sh->drained));
        pthread_cond_wait(&sh->wantclean, &sh->queue.lock);
        sh->idle = false;
        if (sh->ctx.mod->te == NULL) {
                sh->note = true; /* No TE. */
        }
}

static bool sh_wait_next(struct shepherd *sh, bool qcheck) {
        struct queue *q = &sh->queue;
        mutex_lock(&q->lock);
        if (qcheck && LIKELY(q->head_nr != 0 || q->tail_nr != 0)) {
                mutex_unlock(&q->lock);
        } else if (UNLIKELY(sh->ctx.used == 0 && !sh->shutdown)) {
                sh_wait(sh);
                mutex_unlock(&q->lock);
        } else {
                mutex_unlock(&q->lock);
                if (UNLIKELY(sh->shutdown)) {
                        return false;
                }
                ASSERT(sh->ctx.used != 0);
                pageout_complete(&sh->ctx);
        }
        return true;
}

static struct node *sh_next(struct shepherd *sh) {
        struct node *n = sh_min(sh);
        while (UNLIKELY(n == NULL)) {
                if (UNLIKELY(!sh_wait_next(sh, true))) {
                        return NULL;
                }
                n = sh_min(sh);
        }
        ASSERT((n->flags & DIRTY) && !(n->flags & PAGING));
        EXPENSIVE_ASSERT(sh_invariant(sh));
        return n;
}

static void *shepherd(void *arg) { /* Matthew 25:32, but a dog. */
        struct shepherd    *self = arg;
        struct pageout_ctx *ctx  = &self->ctx;
        struct t2          *mod  = ctx->mod;
        struct cache       *c    = &mod->cache;
        int                 dlt  = c->briard_shift - c->sh_shift;
        t2_thread_register(mod, "t2.shepherd%02li", self - c->sh);
        while (true) {
                struct t2_te *te = mod->te;
                struct node  *n  = sh_next(self);
                int           result;
                if (UNLIKELY(n == NULL)) {
                        break;
                }
                if (TXCALL(te, stop(te, (void *)n))) {
                        node_state_print(n, 'T');
                        NINC(n, shepherd_stopped);
                        sh_wait_next(self, false);
                        continue;
                }
                NINC(n, shepherd_dequeued);
                cds_list_del_init(&n->free);
                --self->queue.tail_nr;
                if (LIKELY(canpage(n, te))) {
                        result = pageout_node(n, te, ctx);
                        if (LIKELY(result == 0)) {
                                NINC(n, shepherd_cleaned);
                                continue;
                        }
                } else {
                        result = +1;
                }
                if (LIKELY(result > 0)) {
                        struct shepherd *br = &c->briard[(self->ctx.idx << dlt) + (shepherd_hand++ & MASK(dlt))];
                        mutex_lock(&br->queue.lock);
                        queue_put_locked(&br->queue, &n->free);
                        NOFAIL(pthread_cond_signal(&br->wantclean));
                        mutex_unlock(&br->queue.lock);
                        node_state_print(n, 'B');
                        NINC(n, briard_queued);
                } else {
                        WITH_LOCK_VOID(cds_list_move(&n->free, &c->eio), &c->buhund[0].queue.lock);
                }
                cache_sync(mod);
                counters_fold();
        }
        t2_thread_degister(mod);
        return NULL;
}

enum { MAX_WAIT = 1 };

static void *briard(void *arg) {
        struct shepherd    *self = arg;
        struct pageout_ctx *ctx  = &self->ctx;
        struct t2          *mod  = ctx->mod;
        struct cache       *c    = &mod->cache;
        t2_thread_register(mod, "t2.briard%02li", self - c->briard);
        self->par[0] = &c->sh[self->ctx.idx >> (c->briard_shift - c->sh_shift)].min;
        while (true) {
                struct t2_te *te = mod->te;
                struct node  *n  = sh_next(self);
                int           result;
                if (UNLIKELY(n == NULL)) {
                        break;
                }
                while (!self->shutdown && !canpage(n, te) && !TXCALL(te, throttle(te, (void *)n)) && LIKELY(sh_wait_next(self, false))) {
                        ;
                }
                if (self->shutdown) {
                        break;
                }
                NINC(n, briard_dequeued);
                cds_list_del_init(&n->free);
                --self->queue.tail_nr;
                for (int i = 0; !canpage(n, te) && i < MAX_WAIT; ++i) {
                        NINC(n, briard_wait);
                        TXCALL(te, wait_for(te, n->lsn_hi, false));
                }
                pageout_prep(&self->ctx);
                node_lock(n);
                if (!canpage(n, te)) {
                        NINC(n, briard_wait_locked);
                        TXCALL(te, wait_for(te, n->lsn_hi, false));
                }
                result = pageout_locked(n, te, &self->ctx);
                ASSERT(result <= 0);
                if (UNLIKELY(result < 0)) {
                        WITH_LOCK_VOID(cds_list_move(&n->free, &c->eio), &c->buhund[0].queue.lock);
                }
                cache_sync(mod);
                counters_fold();
        }
        t2_thread_degister(mod);
        return NULL;
}

static void buhund_page(struct shepherd *self, struct node *n) { /* Write out n, at the tail of the buhund's queue. */
        struct t2_te *te = self->ctx.mod->te;
        struct cache *c  = &self->ctx.mod->cache;
        int           result;
        NINC(n, buhund_dequeued);
        cds_list_del_init(&n->free);
        --self->queue.tail_nr;
        EXPENSIVE_ASSERT(sh_invariant(self));
        for (int i = 0; !canpage(n, te) && i < MAX_WAIT; ++i) {
                NINC(n, buhund_wait);
                TXCALL(te, wait_for(te, n->lsn_hi, false));
        }
        pageout_prep(&self->ctx);
        node_lock(n);
        if (!canpage(n, te)) {
                NINC(n, buhund_wait_locked);
                TXCALL(te, wait_for(te, n->lsn_hi, false));
        }
        result = pageout_locked(n, te, &self->ctx);
        ASSERT(result <= 0);
        if (UNLIKELY(result < 0)) {
                WITH_LOCK_VOID(cds_list_move(&n->free, &c->eio), &self->queue.lock);
        }
}

static void *buhund(void *arg) { /* For cows and eio. */
        struct shepherd *self = arg;
        struct t2       *mod  = self->ctx.mod;
        struct cache    *c    = &mod->cache;
        struct queue    *q    = &self->queue;
        t2_thread_register(mod, "t2.buhund%02li", self - c->buhund);
        self->par[0] = &c->sh    [self->ctx.idx >> (c->buhund_shift - c->sh_shift)].min;
        self->par[1] = &c->briard[self->ctx.idx >> (c->buhund_shift - c->briard_shift)].min;
        q->unordered = true;
        while (true) {
                struct node *n = sh_next(self);
                if (UNLIKELY(n == NULL)) {
                        break; /* Exit only after all shepherds and briards did. */
                }
                buhund_page(self, n);
                cache_sync(mod);
                counters_fold();
        }
        t2_thread_degister(mod);
        return NULL;
}

/*
 * Called after recovery to check and load all nodes. This is needed because
 * some node types (lazy) need to build in-memory structures for nodes.
 */
static int cache_load(struct t2 *mod) {
        for (int32_t scan = 0; scan < (1 << mod->ht.shift); ++scan) {
                struct cds_hlist_head *head = ht_head(&mod->ht, scan);
                struct node           *n;
                cds_hlist_for_each_entry_2(n, head, hash) {
                        /* Not DIRTY: write-back can clean a replayed node before it is reached here. */
                        if (READ_ONCE(n->flags) & REPLAYED) {
                                bool loaded = false;
                                int  result = lock(n, WRITE); /* COW: load() can modify a node that is being written. */
                                if (LIKELY(result == 0)) {
                                        if ((n->flags & (REPLAYED|HEARD_BANSHEE)) == REPLAYED) { /* Not dying or recycled. */
                                                n->flags &= ~REPLAYED;
                                                result = NCALLD(n, check(n)) ? NCALLD(n, load(n, n->ntype)) : ERROR(-EIO);
                                                loaded = result == 0;
                                        }
                                        unlock_unsafe(n, !loaded);
                                }
                                if (UNLIKELY(result != 0)) {
                                        return ERROR(result);
                                }
                        }
                        EXPENSIVE_ASSERT(is_sorted(n)); /* After load(): is_sorted() trusts the directory. */
                        ASSERT(ncheck(n));
                }
        }
        return 0;
}

enum { PULSE_TICK = BILLION / 100 };

static void *pulse(void *arg) {
        struct t2 *mod = arg;
        struct timespec tick = { .tv_nsec = PULSE_TICK };
        t2_thread_register(mod, "t2.pulse");
        while (!mod->shutdown) {
                nanosleep(&tick, NULL);
                WRITE_ONCE(mod->tick, now());
                WRITE_ONCE(mod->tick_nr, READ_ONCE(mod->tick_nr) + 1);
                cache_pulse(mod);
                wal_pulse(mod);
        }
        t2_thread_degister(mod);
        return NULL;
}

static void cache_pulse(struct t2 *mod) {
}

static int64_t cache_used_at(struct cache *c, int i) {
        struct freelist *free = &c->pool.free[i];
        return free->total - free->nr;
}

static int64_t cache_used(struct cache *c) {
        return REDUCE(i, ARRAY_SIZE(c->pool.free), 0ull, + cache_used_at(c, i));
}

static bool enough(struct cache *c) {
        struct pool *p = &c->pool;
        int          dummy;
        int64_t      need = REDUCE(i, ARRAY_SIZE(p->rate), 0ll, + ((int64_t)krate(&p->rate[i], c->bolt >> MAXWELL_SHIFT) << i));
        return atomic_load(&p->waiting) == 0 && pool_have(p) >= 2 * EPOCH_DELTA * need + 1 && !stress(p, &dummy);
}

static bool is_hotter(int32_t t, int32_t crit, int32_t frac, int32_t pos) {
        return t > crit || (t == crit && (pos & MASK(CRIT_FRAC_SHIFT)) > frac);
}

static int32_t scan_locked(struct t2 *mod, struct cds_hlist_head *head, pthread_mutex_t *lock, int32_t t, int32_t crit, int32_t frac) {
        struct cds_hlist_node *link;
        int32_t                freed = 0;
        CINC(scan_locked);
        mutex_lock(lock);
        cds_hlist_for_each(link, head) {
                struct node *n = COF(link, struct node, hash);
                if (UNLIKELY((n->flags & HEARD_BANSHEE) || n->ref != 0)) {
                        NINC(n, scan_busy);
                } else {
                        NINC(n, scan_put);
                        freed += put_final(n);
                }
        }
        mutex_unlock(lock);
        return freed;
}

/*
 * Returns the number of nodes freed. With md == NULL (throttling scans, see pool_throttle()), no temperatures are
 * recorded, and a node's temperature is computed only if the node can be evicted at all.
 */
static int32_t scan_bucket(struct t2 *mod, int32_t pos, struct maxwell_data *md, int32_t crit, int32_t frac) {
        struct ht             *ht   = &mod->ht;
        struct cds_hlist_head *head = ht_head(ht, pos);
        struct cds_hlist_node *link = rcu_dereference(head->next);
        struct node           *n;
        int32_t                t;
        static int             fracpos = 0; /* Only a hint, so races are okay. */
        CINC(scan_bucket);
        __builtin_prefetch((head + 1)->next); /* Prefetch the next chain. */
#define CHAINLINK do {                                                  \
        if (LIKELY(link == NULL)) {                                     \
                return 0;                                               \
        }                                                               \
        n = COF(link, struct node, hash);                               \
        node_state_print(n, 's');                                       \
        if (md != NULL) { /* Record every node, busy or not, see crit_temp(). */ \
                t = krate(&n->kelvin, bolt(n));                \
                md->window[md->pos++ & MASK(WINDOW_SHIFT)] = t;         \
        }                                                               \
        if (UNLIKELY((n->flags & HEARD_BANSHEE) || n->ref != 0)) {      \
                NINC(n, scan_skip_busy);                                \
        } else {                                                        \
                if (md == NULL) {                                       \
                        t = krate(&n->kelvin, bolt(n));        \
                }                                                       \
                if (is_hotter(t, crit, frac, ++fracpos)) {              \
                        NINC(n, scan_skip_hot);                         \
                } else {                                                \
                        int32_t freed;                                  \
                        rcu_unlock();                                   \
                        freed = scan_locked(mod, head, ht_lock(ht, pos), t, crit, frac); \
                        rcu_lock();                                     \
                        return freed;                                   \
                }                                                       \
        }                                                               \
        link = rcu_dereference(link->next);                             \
} while (0)
        CHAINLINK;
        CHAINLINK;
        CHAINLINK;
        CHAINLINK;
        while (true) {
                CHAINLINK;
        }
#undef CHAINLINK
}

static int32_t scan(struct t2 *mod, int32_t nr, struct maxwell_data *md, int32_t crit, int32_t frac) {
        uint32_t pos   = atomic_fetch_add(&mod->cache.md.cursor, nr) & MASK(mod->ht.shift);
        int32_t  freed = 0;
        CINC(scan);
        rcu_lock();
        while (nr-- > 0) {
                freed += scan_bucket(mod, pos, md, crit, frac);
                pos = (pos + 1) & MASK(mod->ht.shift);
        }
        rcu_unlock();
        return freed;
}

static void crit_temp(struct maxwell_data *md) {
        uint32_t sum = 0;
        uint32_t t;
        if (md->pos >= ARRAY_SIZE(md->window)) {
                memset(md->histogram, 0, SOF(md->histogram));
                for (int32_t i = 0; i < ARRAY_SIZE(md->window); ++i) {
                        ++md->histogram[max_32(min_32(md->window[i], ARRAY_SIZE(md->histogram) - 1), 0)];
                }
                for (t = 0; t < ARRAY_SIZE(md->histogram); ++t) {
                        uint32_t nr = md->histogram[t];
                        if (sum + nr > md->delta) {
                                md->critfrac = (((int64_t)md->delta - sum) << CRIT_FRAC_SHIFT) / nr;
                                break;
                        }
                        sum += nr;
                }
                md->crittemp = t;
                md->pos = 0;
        }
}

static void *maxwelld(void *arg) {
        struct t2           *mod = arg;
        struct cache        *c   = &mod->cache;
        struct maxwell_data *md  = &c->md;
        int64_t              vain = 0;     /* Buckets scanned since a node was last freed. */
        bool                 any  = false; /* Evict hot nodes too. */
        t2_thread_register(mod, "t2.maxwelld");
        md->delta = ARRAY_SIZE(md->window) >> 1;
        while (true) {
                struct timespec end;
                int             result;
                CINC(maxwell_iter);
                while (true) {
                        if (!enough(c) && LIKELY(!c->md_shutdown)) {
                                crit_temp(md);
                                if (scan(mod, SCAN_RUN, md, any ? INT32_MAX : md->crittemp, md->critfrac) > 0) {
                                        vain = 0;
                                        any  = false;
                                } else {
                                        vain += SCAN_RUN;
                                }
                                if (UNLIKELY(vain >= 1ll << mod->ht.shift && atomic_load(&c->pool.waiting) > 0)) {
                                        /*
                                         * Threads wait for memory, and there is nothing to evict. Nodes do not cool down
                                         * while everybody waits: take hot ones too. Dirty nodes can be held back by the
                                         * write-back limit, see wal_limit().
                                         */
                                        vain = 0;
                                        any  = true;
                                        sh_broadcast(mod);
                                        break;
                                }
                                cache_sync(mod);
                                counters_fold();
                        } else {
                                break;
                        }
                }
                if (UNLIKELY(c->md_shutdown)) {
                        break;
                }
                result = WITH_LOCK(pthread_cond_timedwait(&c->want, &c->lock, deadline(0, PULSE_TICK, &end)), &c->lock);
                ASSERT(result == 0 || result == ETIMEDOUT);
                if (result == 0) {
                        CINC(maxwell_wake);
                } else {
                        CINC(maxwell_to);
                }
                cache_sync(mod);
                counters_fold();
        }
        t2_thread_degister(mod);
        return NULL;
}

/* @iocache */

static __thread struct iocache_ctx {
        ZSTD_CCtx *comp;
        ZSTD_DCtx *decomp;
        void      *area; /* Compression output, see iocache_area(). */
        size_t     size;
} iocache_ctx;

static int iocache_init(struct iocache *ioc, int32_t shift) {
        ioc->shift = shift;
        if (IOCACHE && shift > 0) {
                ioc->entry = mem_alloc_align(sizeof ioc->entry[0] << shift, alignof(struct ioc_aligned));
                if (ioc->entry != NULL) {
                        ioc->level = ZSTD_CLEVEL_DEFAULT; /* TODO: ZSTD_defaultCLevel() in zstd v1.5.0. */
                        for (int i = 0; i < ARRAY_SIZE(ioc->bound); ++i) {
                                ioc->bound[i] = ZSTD_compressBound(1 << i);
                        }
                        return 0;
                } else {
                        return ERROR(-ENOMEM);
                }
        } else {
                return 0;
        }
}

static void iocache_fini(struct iocache *ioc) {
        if (IOCACHE && ioc->shift > 0) {
                for (int32_t i = 0; i < (1 << ioc->shift); ++i) {
                        mem_free(((struct ioc *)&ioc->entry[i])->data);
                }
                mem_free(ioc->entry);
        }
}

static void iocache_thread_init(void) {
        iocache_ctx.comp   = ZSTD_createCCtx();
        iocache_ctx.decomp = ZSTD_createDCtx();
}

static void iocache_thread_fini(void) {
        ZSTD_freeCCtx(iocache_ctx.comp);
        ZSTD_freeDCtx(iocache_ctx.decomp);
        mem_free(iocache_ctx.area);
        iocache_ctx = (struct iocache_ctx){};
}

static void *iocache_area(size_t size) { /* Compressed node images are too large for the stack. */
        if (UNLIKELY(iocache_ctx.comp == NULL)) { /* Not a registered thread: nothing frees the per-thread buffer. */
                return mem_alloc(size);
        } else if (UNLIKELY(iocache_ctx.size < size)) {
                mem_free(iocache_ctx.area);
                iocache_ctx.area = mem_alloc(size);
                iocache_ctx.size = iocache_ctx.area != NULL ? size : 0;
        }
        return iocache_ctx.area;
}

static void iocache_area_put(void *area) {
        if (UNLIKELY(area != iocache_ctx.area)) {
                mem_free(area);
        }
}

static struct ioc_data *iocache_pack(struct iocache *ioc, taddr_t addr, const void *src) { /* NULL: no iocache. */
        if (IOCACHE && LIKELY(ioc->shift > 0)) {
                int    shift   = taddr_sshift(addr);
                int    nsize   = taddr_ssize(addr);
                size_t maxsize = ioc->bound[shift];
                void  *area    = iocache_area(maxsize);
                size_t size;
                if (UNLIKELY(area == NULL)) {
                        return EPTR(-ENOMEM);
                }
                size = LIKELY(iocache_ctx.comp != NULL) ?
                        ZSTD_compressCCtx(iocache_ctx.comp, area, maxsize, src, nsize, ioc->level) :
                        ZSTD_compress(area, maxsize, src, nsize, ioc->level);
                CINC(ioc_put);
                if (LIKELY(!ZSTD_isError(size))) {
                        struct ioc_data *data = mem_alloc(offsetof(struct ioc_data, bytes) + size);
                        if (LIKELY(data != NULL)) {
                                memcpy(data->bytes, area, size);
                                data->size = (int32_t)size;
                                CMOD(ioc_ratio, (size << 10) >> shift);
                        } else {
                                data = EPTR(-ENOMEM);
                        }
                        iocache_area_put(area);
                        return data;
                } else {
                        iocache_area_put(area);
                        return EPTR(ERROR_INFO(-EINVAL, "ZSTD_compress() fails with %s (%lu)", ZSTD_getErrorName(size), (long unsigned)size));
                }
        } else {
                return NULL;
        }
}

static void iocache_del(struct iocache *ioc, taddr_t addr) {
        if (IOCACHE && LIKELY(ioc->shift > 0)) {
                _Atomic(struct ioc) *slot = &ioc->entry[ht_hash(addr) & MASK(ioc->shift)].ioc;
                struct ioc           have = atomic_load(slot);
                while (have.addr == addr) {
                        if (atomic_compare_exchange_weak(slot, &have, (struct ioc){})) {
                                mem_free(have.data);
                                break;
                        }
                }
        }
}

static void iocache_publish(struct iocache *ioc, taddr_t addr, struct ioc_data *data) { /* Takes data over. */
        if (UNLIKELY(EISERR(data))) {
                iocache_del(ioc, addr); /* Otherwise the node, once clean, can be evicted and re-read stale. */
        } else if (data != NULL) {
                struct ioc           want = { .addr = addr, .data = data };
                _Atomic(struct ioc) *slot = &ioc->entry[ht_hash(addr) & MASK(ioc->shift)].ioc;
                struct ioc           have = atomic_load(slot);
                while (UNLIKELY(!atomic_compare_exchange_weak(slot, &have, want))) {
                        ; /* No-ABA here. */
                }
                if (have.addr != 0) {
                        if (have.addr != addr) {
                                CINC(ioc_conflict);
                        }
                        mem_free(have.data); /* iocache_get() takes the entry out of the slot before using it. */
                }
        }
}

static int iocache_get(struct iocache *ioc, struct node *n) {
        if (IOCACHE && LIKELY(ioc->shift > 0)) {
                _Atomic(struct ioc) *slot  = &ioc->entry[ht_hash(n->addr) & MASK(ioc->shift)].ioc;
                struct ioc           have  = atomic_load(slot);
                struct ioc           empty = {};
                /* Take the entry out while decompressing it: iocache_publish() frees the entry it replaces. */
                if (have.addr == n->addr && atomic_compare_exchange_strong(slot, &have, empty)) {
                        int    nsize = taddr_ssize(n->addr);
                        size_t size  = LIKELY(iocache_ctx.decomp != NULL) ?
                                ZSTD_decompressDCtx(iocache_ctx.decomp, n->data, nsize, have.data->bytes, have.data->size) :
                                ZSTD_decompress(n->data, nsize, have.data->bytes, have.data->size);
                        /*
                         * Restore it, unless it is corrupt or the slot has been refilled. A newer image of n->addr
                         * cannot appear meanwhile: n is not loaded yet, and a write-back of an earlier incarnation
                         * of n->addr completes before that is evicted.
                         */
                        if (UNLIKELY(ZSTD_isError(size) || (int32_t)size != nsize) ||
                            !atomic_compare_exchange_strong(slot, &empty, have)) {
                                mem_free(have.data);
                        }
                        CINC(ioc_hit);
                        if (LIKELY(!ZSTD_isError(size) && (int32_t)size == nsize)) {
                                return 0;
                        } else { /* readdata() falls back to the storage. */
                                return ERROR_INFO(-EINVAL, "ZSTD_decompress() fails with %s (%lu)", ZSTD_getErrorName(size), (long unsigned)size);
                        }
                } else {
                        CINC(ioc_miss);
                        return +1;
                }
        } else {
                return +1;
        }
}

/* @seg */

enum {
        SB_ADDR     = 0ull | (SB_SHIFT - TADDR_MIN_SHIFT),
        SB_TREE_ID  = 0,
        SB_NTYPE_ID = MAX_NODE_TYPE - 3,
        SB_VER      = 3,
        SB_LL_SHIFT = 11, /* 2048 * 512 == 1MB */
        SB_LL_SIZE  = 1 << SB_LL_SHIFT,
        SB_LL_NTYPE = SB_NTYPE_ID + 1,
        SB_DATA_NTYPE = SB_NTYPE_ID + 2
};

#define SB_MAGIC "t2 super-block"

struct node_type_descr {
        char name[MAX_TYPE_NAME];
};

struct tree_type_descr {
        char name[MAX_TYPE_NAME];
};

struct sb {
        struct header          head;
        char                   magic[16];
        taddr_t                ll_start;
        uint8_t                ll_shift;
        uint8_t                version;
        uint8_t                pad[2];
        uint64_t               id;
        uint64_t               ctime;
        uint64_t               flags;
        taddr_t                root[MAX_TREE_NR];
        struct node_type_descr nt[MAX_NODE_TYPE];
        struct tree_type_descr tt[MAX_TREE_TYPE];
};

static struct sb *seg_sb(struct node *n) {
        return n->data;
}

static void seg_unreachable() {
        IMMANENTISE("Superblock node method called.");
}

static bool sb_name_match(const char *name, const char *registered) { /* name: from storage, not 0-terminated. */
        return name[0] == 0 || (registered != NULL && strncmp(name, registered, MAX_TYPE_NAME) == 0);
}

static int sb_load(struct node *n, const struct t2_node_type *nt) {
        /* Every type recorded in the super-block must be registered under the same name; new types are fine. */
        struct sb *sb = seg_sb(n);
        bool       ok = memcmp(sb->magic, SB_MAGIC, sizeof SB_MAGIC) == 0 &&
                        sb->version == SB_VER &&
                        FORALL(i, ARRAY_SIZE(n->mod->ttypes),
                               sb_name_match(sb->tt[i].name, n->mod->ttypes[i] != NULL ? n->mod->ttypes[i]->name : NULL)) &&
                        FORALL(i, ARRAY_SIZE(n->mod->ntypes),
                               sb_name_match(sb->nt[i].name, n->mod->ntypes[i] != NULL ? n->mod->ntypes[i]->name : NULL));
        return ok ? 0 : ERROR_INFO(-EINVAL, "Super-block does not match the registered types or version: %i.", sb->version, 0);
}

static int sb_make(struct node *n, struct cap *cap) {
        struct sb    *sb = seg_sb(n);
        struct header h  = sb->head;
        *sb = (struct sb) {
                .magic    = SB_MAGIC,
                .ll_start = taddr_make(SB_SIZE, TADDR_MIN_SHIFT),
                .ll_shift = SB_LL_SHIFT,
                .version  = SB_VER,
                .id       = n->mod->seg.id,
                .ctime    = time(NULL),
                .flags    = 0,
                .root     = {},
                .nt       = {},
                .tt       = {}
        };
        for (int32_t i = 0; i < ARRAY_SIZE(n->mod->ttypes); i++) {
                if (n->mod->ttypes[i] != NULL) {
                        strcpy(sb->tt[i].name, n->mod->ttypes[i]->name);
                }
        }
        for (int32_t i = 0; i < ARRAY_SIZE(n->mod->ntypes); i++) {
                if (n->mod->ntypes[i] != NULL) {
                        strcpy(sb->nt[i].name, n->mod->ntypes[i]->name);
                }
        }
        sb->head = h;
        sb->root[SB_TREE_ID] = SB_ADDR;
        cap->ext[HDR].start  = 0;
        cap->ext[HDR].end    = sizeof *sb;
        return 0;
}

static void sb_print(struct node *n) {
        struct sb *sb = seg_sb(n);
        for (uint32_t i = 0; i < ARRAY_SIZE(sb->root); ++i) {
                if (sb->root[i] != 0) {
                        printf("%04i: %16lx\n", i, (unsigned long)sb->root[i]);
                }
        }
}

static void sb_fini(struct node *n) {
}

static const struct node_type_ops seg_sb_ops = {
        .insert     = (void *)&seg_unreachable,
        .delete     = (void *)&seg_unreachable,
        .get        = (void *)&seg_unreachable,
        .load       = &sb_load,
        .check      = &ncheck,
        .make       = &sb_make,
        .print      = &sb_print,
        .fini       = &sb_fini,
        .search     = (void *)&seg_unreachable,
        .can_merge  = (void *)&seg_unreachable,
        .can_insert = (void *)&seg_unreachable,
        .can_fit    = (void *)&seg_unreachable,
        .nr         = (void *)&seg_unreachable,
        .free       = (void *)&seg_unreachable,
};

static int seg_make_node(struct t2 *mod, uint32_t tree_id, int8_t level, struct t2_node_type *ntype, taddr_t addr) {
        struct t2_tx *tx     = t2_tx_make(mod);
        int           result = 0;
        if (EISOK(tx)) {
                struct page  g = { .lm = WRITE };
                struct node *n = allocat(tree_id, level, mod, ntype, addr, &g.cap);
                if (EISOK(n)) {
                        if (TRANSACTIONS) {
                                g.node = n;
                                struct t2_txrec      txr; /* Only 1 record is needed. */
                                struct t2_tx_updates u = { .txr = &txr };
                                u.nr = txadd(&g, &txr, 0, &u.nob);
                                ASSERT(u.nr == 1);
                                result = t2_tx_open(mod, tx);
                                lock(n, WRITE);
                                if (result == 0) {
                                        TXCALL(mod->te, post(mod->te, tx, 1, &u));
                                        t2_tx_close(mod, tx);
                                }
                                dirty(&g, mod->te != NULL); /* Without an engine, ->post() does not dirty it. */
                                unlock(n, WRITE);
                        } else {
                                dirty(&g, true);
                        }
                        put(n);
                } else {
                        result = ERRCODE(n);
                }
                t2_tx_done(mod, tx);
        } else {
                result = ERRCODE(tx);
        }
        return result;
}

static int seg_init(struct seg *s, struct t2 *mod, bool make) {
        int result;
        SASSERT(sizeof (struct sb) <= SB_SIZE);
        s->sb_ntype = (struct t2_node_type) {
                .shift = SB_SHIFT,
                .ops   = &seg_sb_ops,
                .iops  = &seg_sb_ops,
                .id    = SB_NTYPE_ID,
                .name  = "sb",
        };
        node_type_register(mod, &s->sb_ntype);
        s->data_ntype = (struct t2_node_type) { /* ->shift is 0, see ntype_fits(). */
                .ops   = &data_ops,
                .iops  = &data_ops,
                .id    = SB_DATA_NTYPE,
                .name  = "data",
        };
        node_type_register(mod, &s->data_ntype);
        mod->vmax = data_vmax(mod);
        result = make ? seg_make_node(mod, SB_TREE_ID, 0, &s->sb_ntype, SB_ADDR) : 0;
        if (result == 0) {
                s->sb = get(mod, SB_ADDR);
                if (EISOK(s->sb)) {
                        s->id = seg_sb(s->sb)->id;
                } else {
                        result = ERRCODE(s->sb);
                        s->sb = NULL;
                }
        }
        return result;
}

static void seg_fini(struct seg *s) {
        if (s->sb != NULL) {
                put(s->sb);
        }
        /* ->sb_ntype is finalised later in t2_fini(), because ->sb is still in the cache. */
}

static void seg_root_mod(struct seg *s, uint32_t id, taddr_t root, struct cap *cap) {
        struct sb *sb = seg_sb(s->sb);
        ASSERT(id < ARRAY_SIZE(sb->root));
        ASSERT(id != SB_TREE_ID);
        sb->root[id] = root;
        cap->ext[HDR].start = offsetof(struct sb, root[id]);
        cap->ext[HDR].end   = offsetof(struct sb, root[id + 1]);
}

static int seg_root_add(struct seg *s, taddr_t root, struct cap *cap, uint32_t *id) { /* Not through uint32_t: EISOK(). */
        struct sb *sb = seg_sb(s->sb);
        for (uint32_t i = SB_TREE_ID + 1; i < ARRAY_SIZE(sb->root); ++i) {
                if (sb->root[i] == 0) {
                        seg_root_mod(s, i, root, cap);
                        *id = i;
                        return 0;
                }
        }
        return ERROR(-ENOSPC);
}

static bool seg_root_valid(uint32_t id) {
        return id != SB_TREE_ID && id < ARRAY_SIZE(((struct sb *)NULL)->root);
}

static taddr_t seg_root_get(struct seg *s, uint32_t id) {
        struct sb *sb = seg_sb(s->sb);
        ASSERT(id < ARRAY_SIZE(sb->root));
        return sb->root[id];
}

/* @ll */

enum {
        LL_NODE_SHIFT = TADDR_MIN_SHIFT,
        LL_NODE_OVERFLOW = 1 << 0
};

struct ll_header {
        struct header h;
        uint64_t      seq;
        lsn_t         lsn;
        int32_t       flags;
        int16_t       tail;
        int16_t       head;
};

struct ll_rec {
        uint16_t user;
        uint16_t pad;
        int32_t  size;
        uint8_t  data[];
};

struct t2_ll_buf {
        int32_t              nodes;
        int32_t              nob;
        int64_t              tail;
        lsn_t                lsn;  /* Of the log buffer, when parked. */
        struct cds_list_head link; /* In ll->parked or ll->free. */
        pthread_mutex_t      lock;
        struct t2_ll_accum   user[T2_LL_USER_NR];
};

struct t2_ll_tx { /* A transaction's logical log records, see wal_tx. */
        struct t2_buf user[T2_LL_USER_NR];
        int32_t       reserved; /* Ring nodes, see ll_tx_reserve(). */
};

struct ll_wait { /* A serialised node, possibly not yet on the storage, see ll_floor(). */
        lsn_t log;   /* The log buffer of the node's records, 0 if not tracked. */
        lsn_t dirty; /* The lsn the node was dirtied with. */
};

static int32_t ll_nr(const struct ll *ll) {
        return 1 << ll->shift;
}

static int32_t ll_idx(const struct ll *ll, int32_t idx) {
        return idx & (ll_nr(ll) - 1);
}

static taddr_t ll_addr(const struct ll *ll, int32_t idx) {
        return ll->start + (ll_idx(ll, idx) << LL_NODE_SHIFT);
}

static struct node *ll_get(struct t2 *mod, struct ll *ll, int32_t idx) {
        return get(mod, ll_addr(ll, idx));
}

static struct node *ll_at(const struct ll *ll, int32_t idx) {
        return ll->nodes[ll_idx(ll, idx)];
}

static struct ll_wait *ll_wait(const struct ll *ll, int32_t idx) {
        return &ll->wait[ll_idx(ll, idx)];
}

static struct ll_header *ll_header(const struct node *n) {
        return n->data;
}

static bool ll_node_invariant(const struct ll *ll, const struct node *n, int32_t idx) {
        struct ll_header *h = ll_header(n);
        return  ll_idx(ll, h->seq) == idx &&
                h->head <= h->tail &&
                n->addr == ll_addr(ll, idx) &&
                (h->flags & LL_NODE_OVERFLOW) <= (h->tail == nsize(n));
}

static bool ll_invariant(const struct ll *ll) { /* Reads the nodes without locks: only when nothing writes them. */
        return  ll->nodes != NULL && ll->wait != NULL &&
                ll->head <= ll->tail && ll->tail <= ll->last && ll->reserved >= 0 &&
                ll->last + ll->reserved <= ll->head + ll_nr(ll) &&
                FORALL(i, ll_nr(ll), ll->nodes[i] != NULL && ll_node_invariant(ll, ll->nodes[i], i));
}

static void ll_unreachable() {
        IMMANENTISE("Loglog node method called.");
}

static int ll_node_load(struct node *n, const struct t2_node_type *nt) {
        struct ll        *ll  = &n->mod->ll;
        struct ll_header *lh  = ll_header(n);
        int32_t           idx = (n->addr - ll->start) >> LL_NODE_SHIFT;

        return ll_idx(ll, lh->seq) == idx ? 0 : ERROR_INFO(-EPROTO, "Wrong sequence at %016"PRIx64": %016"PRIx64,
                                                           n->addr, lh->seq);
}

static int ll_node_make(struct node *n, struct cap *cap) {
        struct ll        *ll = &n->mod->ll;
        struct ll_header *lh = ll_header(n);

        lh->seq   = (n->addr - ll->start) >> LL_NODE_SHIFT;
        lh->lsn   = 0;
        lh->flags = 0;
        lh->tail  = SOF(*lh);
        lh->head  = SOF(*lh);
        cap->ext[HDR].start = SOF(lh->h);
        cap->ext[HDR].end   = SOF(*lh);
        return 0;
}

static void ll_node_print(struct node *n) {
        struct ll_header *lh = ll_header(n);
        printf("Loglog node@%016"PRIx64" seq: %016"PRIx64" lsn: %016"PRIx64" head: %i tail: %i\n",
               n->addr, lh->seq, lh->lsn, lh->head, lh->tail);
}

static void ll_node_fini(struct node *n) {
}

static const struct node_type_ops ll_nt_ops = {
        .insert     = (void *)&ll_unreachable,
        .delete     = (void *)&ll_unreachable,
        .get        = (void *)&ll_unreachable,
        .load       = &ll_node_load,
        .check      = &ncheck,
        .make       = &ll_node_make,
        .print      = &ll_node_print,
        .fini       = &ll_node_fini,
        .search     = (void *)&ll_unreachable,
        .can_merge  = (void *)&ll_unreachable,
        .can_insert = (void *)&ll_unreachable,
        .can_fit    = (void *)&ll_unreachable,
        .nr         = (void *)&ll_unreachable,
        .free       = (void *)&ll_unreachable,
};

static int ll_mkfs(struct t2 *mod) { /* ll_start and ll_shift have already been set by sb_make(). */
        struct ll *ll = &mod->ll;
        for (int32_t i = 0; i < ll_nr(ll); i++) {
                int result = seg_make_node(mod, SB_TREE_ID, 0, &ll->nt, ll_addr(ll, i));
                if (result != 0) {
                        return result;
                }
        }
        return 0;
}

static int ll_scan(struct t2 *mod) {
        struct ll *ll = &mod->ll;
        int64_t min_seq = INT64_MAX;
        int64_t max_seq = 0;

        for (int32_t i = 0; i < ll_nr(ll); ++i) {
                struct ll_header *lh = ll_header(ll_at(ll, i));
                if (lh->tail > lh->head) {
                        ll->head = min_seq = min_64(min_seq, lh->seq);
                        ll->tail = ll->last = max_seq = max_64(max_seq, lh->seq + !!(lh->flags & LL_NODE_OVERFLOW) + 1);
                }
        }
        ll->flushed = ll->head;
        ASSERT(ll_invariant(ll));
        return 0;
}

static int ll_rec_exec(struct t2 *mod, struct t2_tx *tx, struct node *head, int64_t idx);
static lsn_t ll_buf_write(struct t2 *mod, struct t2_ll_buf *lb, lsn_t dirty);

/*
 * Under ll->lock. The head node is read only once published (tail > head): until then ll_writer() can still write it,
 * and COW it. Afterwards only ll_worker() locks it, so its data cannot move.
 */
static bool ll_head_ready(const struct ll *ll) {
        return ll->tail >= ll->head + 2 ||
                (ll->tail == ll->head + 1 && !(ll_header(ll_at(ll, ll->head))->flags & LL_NODE_OVERFLOW));
}

static void *ll_worker(void *arg) { /* Executes the records in [head, tail). */
        struct t2    *mod = arg;
        struct ll    *ll  = &mod->ll;
        struct t2_tx *tx;
        int           err = 0;
        t2_thread_register(mod, "t2.ll-worker");
        tx = t2_tx_make(mod);
        mutex_lock(&ll->lock);
        while (true) {
                if (err > 0) {
                        struct timespec slowdown;
                        int rc = pthread_cond_timedwait(&ll->wake, &ll->lock,
                                                        deadline(0, min_64(1ull << min_32(err >> 2, 30), BILLION), &slowdown));
                        ASSERT(rc == 0 || rc == ETIMEDOUT);
                }
                if (LIKELY(!ll->shutdown) && !ll_head_ready(ll)) {
                        /* Do not sleep with log space reserved: in a small log nobody could add a record. */
                        mutex_unlock(&ll->lock);
                        wal_tx_unreserve(mod, tx);
                        mutex_lock(&ll->lock);
                }
                while (LIKELY(!ll->shutdown) && !ll_head_ready(ll)) {
                        NOFAIL(pthread_cond_wait(&ll->wake, &ll->lock));
                }
                if (UNLIKELY(ll->shutdown)) {
                        break;
                }
                struct node      *head = ll_at(ll, ll->head);
                struct ll_header *h;
                mutex_unlock(&ll->lock);
                int result = 0;
                while (result == 0) {
                        h = ll_header(head); /* Afresh, without a lock: only this thread's lock() moves the data. */
                        if (h->head == h->tail) {
                                break;
                        }
                        result = ll_rec_exec(mod, tx, head, ll->head);
                }
                if (result < 0) {
                        LOG(mod, "Loglog: failure %i.", result);
                }
                mutex_lock(&ll->lock);
                if (LIKELY(result == 0)) {
                        ll->head++;
                        NOFAIL(pthread_cond_broadcast(&ll->progress));
                        err = 0;
                } else if (result < 0) {
                        err++;
                } /* Otherwise, stopped between the steps of a record: ll->shutdown ends the loop. */
        }
        mutex_unlock(&ll->lock);
        t2_tx_done(mod, tx);
        t2_thread_degister(mod);
        return NULL;
}

static void ll_park_done(struct ll *ll, struct t2_ll_buf *lb, int32_t nodes, lsn_t dirty) { /* Under ll->lock. */
        ASSERT(COF(ll->parked.next, struct t2_ll_buf, link) == lb && ll->tail == lb->tail);
        for (int64_t i = lb->tail; i < lb->tail + nodes; i++) {
                *ll_wait(ll, i) = (struct ll_wait) { .log = lb->lsn, .dirty = dirty };
        }
        cds_list_move(&lb->link, &ll->free);
        ll->tail += nodes;
        NOFAIL(pthread_cond_signal(&ll->wake));
        NOFAIL(pthread_cond_broadcast(&ll->idle));
}

static void ll_serialise(struct t2 *mod, struct t2_ll_buf *lb) { /* Called and returns under ll->lock. */
        struct ll *ll    = &mod->ll;
        int32_t    nodes = lb->nodes;
        lsn_t      dirty;
        mutex_unlock(&ll->lock);
        dirty = ll_buf_write(mod, lb, 0);
        mutex_lock(&ll->lock);
        ll_park_done(ll, lb, nodes, dirty);
}

/*
 * Serialises the parked buffers into [tail, last), in the log order. It must not wait for the log locks (->lock and
 * ->curlock), because ll_buf_end() can wait for it with the log locks held.
 */
static void *ll_writer(void *arg) {
        struct t2 *mod = arg;
        struct ll *ll  = &mod->ll;
        t2_thread_register(mod, "t2.ll-writer");
        mutex_lock(&ll->lock);
        while (true) {
                while (cds_list_empty(&ll->parked) && !ll->stop) {
                        NOFAIL(pthread_cond_wait(&ll->park, &ll->lock));
                }
                if (cds_list_empty(&ll->parked)) {
                        break;
                }
                ll_serialise(mod, COF(ll->parked.next, struct t2_ll_buf, link));
        }
        mutex_unlock(&ll->lock);
        t2_thread_degister(mod);
        return NULL;
}

static void ll_drain(struct t2 *mod) { /* Serialises all parked buffers. */
        struct ll *ll = &mod->ll;
        if (!READ_ONCE(ll->inited)) {
                return;
        }
        mutex_lock(&ll->lock);
        while (ll->ready && !cds_list_empty(&ll->parked)) {
                if (ll->writing) {
                        NOFAIL(pthread_cond_wait(&ll->idle, &ll->lock));
                } else {
                        ll_serialise(mod, COF(ll->parked.next, struct t2_ll_buf, link));
                }
        }
        mutex_unlock(&ll->lock);
}

static bool ll_written(const struct ll *ll, int32_t idx) { /* Has the node been written to the storage since serialised? */
        struct ll_wait *w = ll_wait(ll, idx);
        struct node    *n = ll_at(ll, idx);
        return w->log == 0 || !(READ_ONCE(n->flags) & DIRTY) || READ_ONCE(n->lsn_lo) > w->dirty;
}

/*
 * Returns the oldest log buffer with records that are not executed and not on the storage: the log must be kept from
 * there (see wal_maxpaged()). These are the parked buffers and the nodes in [head, tail), dirtied with a later lsn
 * (ll_buf_write()). Executed records need not be kept: their effects are logged by the executing transactions.
 */
static lsn_t ll_floor(struct t2 *mod) {
        struct ll *ll    = &mod->ll;
        lsn_t      floor = MAX_LSN;
        if (READ_ONCE(ll->inited)) {
                mutex_lock(&ll->lock);
                if (ll->ready) {
                        ll->flushed = max_64(ll->flushed, ll->head);
                        while (ll->flushed < ll->tail && ll_written(ll, ll->flushed)) {
                                ll->flushed++;
                        }
                        if (ll->flushed < ll->tail) {
                                floor = ll_wait(ll, ll->flushed)->log;
                        } else if (!cds_list_empty(&ll->parked)) {
                                floor = COF(ll->parked.next, struct t2_ll_buf, link)->lsn;
                        }
                }
                mutex_unlock(&ll->lock);
        }
        return floor;
}

static int ll_start(struct t2 *mod, bool make) {
        struct ll *ll     = &mod->ll;
        int        result = make ? 0 : ll_scan(mod);
        if (result == 0) {
                result = -thread_start(&ll->writer, &ll_writer, mod);
                if (result == 0) {
                        ll->writing = true;
                        result = -thread_start(&ll->worker, &ll_worker, mod);
                }
        }
        return result;
}

static void ll_stop(struct t2 *mod) { /* Stops the execution. The serialisation goes on until ll_fini(). */
        struct ll *ll  = &mod->ll;
        mutex_lock(&ll->lock);
        ll->shutdown = true;
        NOFAIL(pthread_cond_broadcast(&ll->wake));
        mutex_unlock(&ll->lock);
        NOFAIL(pthread_join(ll->worker, NULL));
}

static void ll_user_register(struct t2 *mod, struct t2_ll_user *user) {
        struct ll *ll = &mod->ll;
        ASSERT(IS_IN(user->id, ll->user));
        ASSERT(ll->user[user->id] == NULL);
        ll->user[user->id] = user;
}

static void ll_user_degister(struct t2 *mod, struct t2_ll_user *user) {
        struct ll *ll = &mod->ll;
        ASSERT(IS_IN(user->id, ll->user));
        ASSERT(ll->user[user->id] == user);
        ll->user[user->id] = NULL;
}

static void ll_buf_init(struct t2_ll_buf *lb) {
        NOFAIL(pthread_mutex_init(&lb->lock, NULL));
        CDS_INIT_LIST_HEAD(&lb->link);
}

static void ll_buf_fini(struct t2 *mod, struct t2_ll_buf *lb) {
        for (int32_t i = 0; mod != NULL && i < ARRAY_SIZE(lb->user); i++) { /* wal_prep() can fail before ->mod is set. */
                if (mod->ll.user[i] != NULL) {
                        mod->ll.user[i]->fini(&lb->user[i]);
                }
        }
        NOFAIL(pthread_mutex_destroy(&lb->lock));
}

static struct t2_ll_buf *ll_buf_alloc(void) {
        struct t2_ll_buf *lb = mem_alloc(sizeof *lb);
        if (LIKELY(lb != NULL)) {
                ll_buf_init(lb);
        }
        return lb;
}

static void ll_buf_free(struct t2 *mod, struct t2_ll_buf *lb) {
        if (lb != NULL) {
                ll_buf_fini(mod, lb);
                mem_free(lb);
        }
}

/*
 * Pre-allocates the buffers that ll_buf_end() swaps for the parked ones, so that it does not allocate under the log
 * locks. Parked buffers are fewer than both the log groups (ll_floor() keeps them in the log) and the ring nodes (each
 * holds a node in [tail, last)), and each log buffer owns another one.
 */
static int ll_pool(struct t2 *mod, int64_t groups) {
        struct ll *ll = &mod->ll;
        int64_t    nr = min_64(groups, ll_nr(ll));
        for (int64_t i = 0; i < nr; i++) {
                struct t2_ll_buf *lb = ll_buf_alloc();
                if (UNLIKELY(lb == NULL)) {
                        return ERROR(-ENOMEM); /* ll_fini() frees the allocated ones. */
                }
                WITH_LOCK_VOID(cds_list_add(&lb->link, &ll->free), &ll->lock);
        }
        return 0;
}

static struct t2_ll_buf *ll_buf_get(struct ll *ll) { /* Under ll->lock. */
        struct t2_ll_buf *lb;
        ASSERT(!cds_list_empty(&ll->free)); /* See ll_pool(). */
        lb = COF(ll->free.next, struct t2_ll_buf, link);
        cds_list_del_init(&lb->link);
        return lb;
}

static void ll_fini(struct t2 *mod) {
        struct ll *ll = &mod->ll;
        ll_drain(mod);
        if (ll->writing) {
                mutex_lock(&ll->lock);
                ll->stop = true;
                NOFAIL(pthread_cond_broadcast(&ll->park));
                mutex_unlock(&ll->lock);
                NOFAIL(pthread_join(ll->writer, NULL));
                ll->writing = false;
        }
        if (ll->inited) {
                mutex_lock(&ll->lock); /* Against ll_floor(). */
                ll->ready = false;
                mutex_unlock(&ll->lock);
                ASSERT(cds_list_empty(&ll->parked));
                while (!cds_list_empty(&ll->free)) {
                        struct t2_ll_buf *lb = COF(ll->free.next, struct t2_ll_buf, link);
                        cds_list_del_init(&lb->link);
                        ll_buf_free(mod, lb);
                }
        }
        if (ll->nodes != NULL) {
                for (int32_t i = 0; i < ll_nr(ll); ++i) {
                        if (ll->nodes[i] != NULL) {
                                put(ll->nodes[i]);
                        }
                }
                mem_free(ll->nodes);
                ll->nodes = NULL;
        }
        mem_free(ll->wait);
        ll->wait = NULL;
}

static void ll_destroy(struct t2 *mod) { /* After the shepherds are stopped, see ll_floor(). */
        struct ll *ll = &mod->ll;
        if (ll->inited) {
                NOFAIL(pthread_cond_destroy(&ll->idle));
                NOFAIL(pthread_cond_destroy(&ll->park));
                NOFAIL(pthread_cond_destroy(&ll->progress));
                NOFAIL(pthread_cond_destroy(&ll->wake));
                NOFAIL(pthread_mutex_destroy(&ll->lock));
                ll->inited = false;
        }
}

static int ll_init(struct t2 *mod, const struct t2_conf *conf, bool make) {
        struct ll *ll     = &mod->ll;
        struct sb *sb     = seg_sb(mod->seg.sb);
        int        result = 0;
        NOFAIL(pthread_mutex_init(&ll->lock, NULL));
        NOFAIL(pthread_cond_init(&ll->wake, NULL));
        NOFAIL(pthread_cond_init(&ll->progress, NULL));
        NOFAIL(pthread_cond_init(&ll->park, NULL));
        NOFAIL(pthread_cond_init(&ll->idle, NULL));
        CDS_INIT_LIST_HEAD(&ll->parked);
        CDS_INIT_LIST_HEAD(&ll->free);
        WRITE_ONCE(ll->inited, true);
        for (struct t2_ll_user **u = conf->llusers; u != NULL && *u != NULL; u++) {
                ll_user_register(mod, *u);
        }
        ll->nt = (struct t2_node_type) {
                .shift = LL_NODE_SHIFT,
                .ops   = &ll_nt_ops,
                .iops  = &ll_nt_ops,
                .id    = SB_LL_NTYPE,
                .name  = "ll",
        };
        node_type_register(mod, &ll->nt);
        ll->start = sb->ll_start;
        ll->shift = sb->ll_shift;
        ll->nodes = mem_alloc(ll_nr(ll) * sizeof ll->nodes[0]);
        ll->wait  = mem_alloc(ll_nr(ll) * sizeof ll->wait[0]);
        if (ll->nodes != NULL && ll->wait != NULL) {
                /* The ring is referenced until ll_fini(): do not take it from the cache, which can be smaller. */
                pool_grow(mod, (int64_t)ll_nr(ll) << (LL_NODE_SHIFT - TADDR_MIN_SHIFT));
                result = make ? ll_mkfs(mod) : 0;
                for (int32_t i = 0; result == 0 && i < ll_nr(ll); i++) {
                        struct node *n = ll_get(mod, ll, i);
                        if (EISOK(n)) {
                                ll->nodes[i] = n;
                        } else {
                                result = ERRCODE(n);
                        }
                }
        } else {
                result = ERROR(-ENOMEM);
        }
        if (result == 0) {
                WITH_LOCK_VOID(ll->ready = true, &ll->lock);
                ASSERT(ll_invariant(ll));
        } else {
                ll_fini(mod);
        }
        return result;
}

static int mkfs_write(struct t2 *mod, taddr_t addr) {
        struct node *n = get(mod, addr);
        if (EISOK(n)) {
                struct iovec vec;
                int          result;
                lock(n, READ);
                node_iovec(n, &vec);
                result = SCALL(mod, write, n->addr, 1, &vec, NULL, NULL); /* Synchronous. */
                unlock(n, READ);
                put(n);
                return result < 0 ? ERROR(result) : 0;
        } else {
                return ERRCODE(n);
        }
}

/*
 * Writes the new super-block and logical log to the storage, so that the next t2_init() can read them before the
 * replay (see t2_init()). Writing nodes ahead of their log records is safe: the replay is a blind physical redo.
 */
static int mkfs_sync(struct t2 *mod) {
        struct ll *ll     = &mod->ll;
        int        result = mkfs_write(mod, SB_ADDR);
        for (int32_t i = 0; result == 0 && i < ll_nr(ll); ++i) {
                result = mkfs_write(mod, ll_addr(ll, i));
        }
        return result ?: SCALL(mod, sync, true);
}

static int ll_tx_reserve(struct t2 *mod, struct t2_ll_tx *tx, int32_t need) { /* Reserves ring nodes for the records. */
        int32_t delta = need - tx->reserved;
        if (delta > 0) {
                struct ll *ll = &mod->ll;
                ASSERT(delta <= ll_nr(ll));
                mutex_lock(&ll->lock);
                while (ll->last + ll->reserved + delta > ll->head + ll_nr(ll)) {
                        NOFAIL(pthread_cond_wait(&ll->progress, &ll->lock));
                }
                ll->reserved += delta;
                mutex_unlock(&ll->lock);
                tx->reserved += delta;
        }
        return 0;
}

static void ll_tx_release(struct t2 *mod, struct t2_ll_tx *tx) { /* Returns the unused reservation. */
        if (tx->reserved > 0) {
                struct ll *ll = &mod->ll;
                mutex_lock(&ll->lock);
                ll->reserved -= tx->reserved;
                ASSERT(ll->reserved >= 0);
                NOFAIL(pthread_cond_broadcast(&ll->progress));
                mutex_unlock(&ll->lock);
                tx->reserved = 0;
        }
}

static void ll_dirty(struct ll *ll, struct node *n, lsn_t lsn) {
        t2_lsnset((struct t2_node *)n, lsn);
        if (!(n->flags & DIRTY)) {
                n->flags |= DIRTY;
                sh_add(n->mod, &n, 1);
        }
}

/*
 * Called with the log locks held, after the buffer's transactions are done with it. Assigns [last, last + nodes) to
 * the buffer and parks it for ll_writer(). Returns the buffer to accumulate the next log buffer's records in.
 */
static struct t2_ll_buf *ll_buf_end(struct t2 *mod, struct t2_ll_buf *lb, lsn_t lsn, int64_t *tail) {
        struct ll *ll = &mod->ll;
        *tail = lb->tail = ll->last; /* ll->last only changes here and before the log starts. */
        if (lb->nodes > 0) {
                mutex_lock(&ll->lock);
                ll->last     += lb->nodes;
                ll->reserved -= lb->nodes;
                ASSERT(ll->reserved >= 0 && ll->last + ll->reserved <= ll->head + ll_nr(ll));
                lb->lsn = lsn;
                cds_list_add_tail(&lb->link, &ll->parked);
                NOFAIL(pthread_cond_signal(&ll->park));
                lb = ll_buf_get(ll);
                mutex_unlock(&ll->lock);
        }
        return lb;
}

struct ll_stream {
        struct node *cur;
        int64_t      idx;
        int32_t      offset;
        lsn_t        lsn;
};

enum { LL_NODE_SPACE = (1u << LL_NODE_SHIFT) - SOF(struct ll_header) };
SASSERT(T2_LL_REC_MAX + SOF(struct ll_rec) <= LL_NODE_SPACE);

static void ll_stream_attach(struct ll_stream *s, struct node *n, int64_t idx) { /* get() would deadlock on a locked n. */
        WITH_LOCK_VOID(ref(n), ht_lock(&n->mod->ht, ht_bucket(&n->mod->ht, n->addr)));
        s->cur    = n;
        s->idx    = idx;
        s->offset = ll_header(n)->head;
}

static int ll_stream_open(struct ll_stream *s, struct ll *ll, int64_t idx) {
        ll_stream_attach(s, ll_at(ll, idx), idx);
        return 0;
}

static int ll_stream_init(struct ll_stream *s, struct ll *ll, int64_t idx, lsn_t lsn) { /* The node is locked. */
        struct ll_header *h;
        ll_stream_attach(s, ll_at(ll, idx), idx);
        s->lsn    = lsn;
        h         = ll_header(s->cur);
        h->seq    = idx;
        h->lsn    = lsn;
        h->flags  = 0;
        h->tail   = SOF(*h);
        h->head   = SOF(*h);
        s->offset = SOF(*h);
        return 0;
}

static void ll_stream_leave(struct ll_stream *s) {
        if (s->cur != NULL) {
                put(s->cur);
                s->cur = NULL;
        }
}

static int ll_stream_normalise(struct ll_stream *s, bool write) {
        struct ll *ll     = &s->cur->mod->ll;
        int        result = 0;
        if (nsize(s->cur) == s->offset) {
                ll_stream_leave(s);
                if (write) {
                        result = ll_stream_init(s, ll, s->idx + 1, s->lsn);
                } else {
                        result = ll_stream_open(s, ll, s->idx + 1);
                        if (result == 0) { /* A continuation: it is before the node's head. */
                                s->offset = SOF(struct ll_header);
                        }
                }
        }
        return result;
}

static int ll_stream_write(struct ll_stream *s, int32_t nob, const uint8_t *data) {
        while (nob > 0) {
                int result = ll_stream_normalise(s, true);
                if (result != 0) {
                        return result;
                }
                int32_t tocopy = min_32(nob, nsize(s->cur) - s->offset);
                ASSERT(tocopy > 0);
                memcpy(s->cur->data + s->offset, data, tocopy);
                data += tocopy;
                s->offset += tocopy;
                nob -= tocopy;
                ll_header(s->cur)->tail = s->offset;
        }
        return 0;
}

static int ll_stream_put(struct ll_stream *s, uint16_t user, int32_t nob, uint8_t *data) {
        struct ll_rec lr = { .user = user, .size = nob + SOF(lr) };
        int           result = ll_stream_normalise(s, true);
        if (result == 0) {
                struct node *n     = s->cur;
                int32_t      start = s->offset;
                result = ll_stream_write(s, SOF(lr), (void *)&lr) ?:
                         ll_stream_write(s, nob, data);
                if (result != 0) { /* Drop the partial record. */
                        ll_header(n)->tail = start;
                } else if (s->cur != n) {
                        ll_header(n)->flags |= LL_NODE_OVERFLOW;
                        ll_header(s->cur)->head = ll_header(s->cur)->tail;
                }
        }
        return result;
}

static int ll_stream_read(struct ll_stream *s, int32_t nob, uint8_t *data) {
        while (nob > 0) {
                int result = ll_stream_normalise(s, false);
                if (result != 0) {
                        return result;
                }
                int32_t tocopy = min_32(nob, nsize(s->cur) - s->offset);
                ASSERT(tocopy > 0);
                memcpy(data, s->cur->data + s->offset, tocopy);
                data += tocopy;
                s->offset += tocopy;
                nob -= tocopy;
        }
        return 0;
}

static int ll_stream_get(struct ll_stream *s, struct ll_rec *rec, uint8_t *data) {
        int result = ll_stream_read(s, SOF(*rec), (void *)rec);
        if (result == 0) {
                int32_t nob = rec->size - SOF(*rec);
                if (0 <= nob && nob <= T2_LL_REC_MAX) {
                        result = ll_stream_read(s, nob, data);
                } else {
                        result = ERROR(-EIO);
                }
        }
        return result;
}

/*
 * Writes the buffer's records into [lb->tail, lb->tail + lb->nodes). The nodes are dirtied with dirty, or, if it is 0,
 * with the current lsn: the buffer's lsn is older than the lsn-s the shepherds have seen (see sh_min()) and would let
 * pageout_done() clean a cowed node. Returns the lsn the nodes are dirtied with.
 */
static lsn_t ll_buf_write(struct t2 *mod, struct t2_ll_buf *lb, lsn_t dirty) {
        struct ll       *ll    = &mod->ll;
        int64_t          tail  = lb->tail;
        int32_t          nodes = lb->nodes;
        bool             any   = false;
        struct ll_stream s     = {};
        if (nodes == 0) {
                return dirty;
        }
        for (int64_t i = tail; i < tail + nodes; i++) {
                lock_nofail(ll_at(ll, i));
        }
        if (dirty == 0) { /* After the locks: not below the lsn-s of the nodes' earlier changes. */
                dirty = TXCALL(mod->te, lsn(mod->te));
        }
        NOFAIL(ll_stream_init(&s, ll, tail, lb->lsn));
        for (int32_t i = 0; i < ARRAY_SIZE(lb->user); i++) {
                struct t2_ll_accum *acc = &lb->user[i];
                int32_t             nr  = acc->nr;
                if (nr > 0) {
                        struct t2_buf payload[nr]; /* VLA */
                        ll->user[i]->prep(acc, payload);
                        for (int32_t j = 0; j < nr; j++) {
                                ASSERT(payload[j].len <= T2_LL_REC_MAX);
                                NOFAIL(ll_stream_put(&s, i, payload[j].len, payload[j].addr));
                                any = true;
                        }
                        ll->user[i]->clean(acc);
                }
        }
        ASSERT(nodes == s.idx - tail + any);
        ll_stream_leave(&s);
        for (int64_t i = tail; i < tail + nodes; i++) {
                ll_dirty(ll, ll_at(ll, i), dirty);
                unlock(ll_at(ll, i), WRITE);
        }
        lb->nodes = lb->nob = 0;
        return dirty;
}

struct ll_piece { /* A part of a payload, within one node. */
        int64_t idx;
        int32_t off;
        int32_t len;
};

/*
 * Reads the first record of the node n at idx, without a lock: only ll_worker() modifies the nodes in [head, tail),
 * and only its own lock() moves the data (a cow). Returns where the payload is (at most 2 pieces, see T2_LL_REC_MAX)
 * and where the record ends.
 */
static int ll_rec_read(struct node *n, int64_t idx, struct ll_rec *rec, uint8_t *data,
                       struct ll_piece piece[2], int *nr, int64_t *end_idx, int32_t *end_off) {
        struct ll_stream s = {};
        int              result;
        ll_stream_attach(&s, n, idx);
        result = ll_stream_read(&s, SOF(*rec), (void *)rec);
        if (result == 0) {
                int32_t len = rec->size - SOF(*rec);
                if (0 <= len && len <= T2_LL_REC_MAX) {
                        int64_t pidx = s.idx;
                        int32_t off  = s.offset;
                        *nr = 0;
                        for (int32_t done = 0; done < len; pidx++, off = SOF(struct ll_header)) {
                                if (off == nsize(n)) { /* The header ends with the node. */
                                        continue;
                                }
                                ASSERT(*nr < 2);
                                piece[*nr] = (struct ll_piece) { .idx = pidx, .off = off, .len = min_32(len - done, nsize(n) - off) };
                                done += piece[(*nr)++].len;
                        }
                        result   = ll_stream_read(&s, len, data);
                        *end_idx = s.idx;
                        *end_off = s.offset;
                } else {
                        result = ERROR(-EIO);
                }
        }
        ll_stream_leave(&s);
        return result;
}

static void ll_rec_remove(struct node *n, int64_t idx, int64_t end_idx, int32_t end_off,
                          struct t2_txrec *txr, int32_t *nob) { /* Removes the first record of n, which is locked. */
        struct ll_header *h = ll_header(n);
        struct ext        ext;
        if (end_idx == idx && end_off < h->tail) {
                h->head = end_off;
                ext.start = offsetof(struct ll_header, head);
                ext.end   = ext.start + SOF(h->head);
        } else { /* Node processed. */
                struct cap cap = {};
                ll_node_make(n, &cap); /* Not NCALL(): it dispatches to the default tree format. */
                ASSERT(FORALL(e, ARRAY_SIZE(cap.ext), (e != HDR) == IS0(&cap.ext[e])));
                ext = cap.ext[HDR];
        }
        txr_set(txr, 0, n, ext.start, ext.end - ext.start, n->data + ext.start, nob);
}

static void ll_payload_put(struct ll *ll, struct ll_piece *piece, int nr, const uint8_t *data) { /* Nodes are locked. */
        for (int i = 0; i < nr; data += piece[i++].len) {
                memcpy(ll_at(ll, piece[i].idx)->data + piece[i].off, data, piece[i].len);
        }
}

/*
 * Executes the first record of the head node, by steps (see t2_ll_user). Returns 0 when the record is removed, +1
 * if stopped between the steps (the state is persistent), or an error.
 */
static int ll_rec_exec(struct t2 *mod, struct t2_tx *tx, struct node *head, int64_t idx) {
        struct ll         *ll = &mod->ll;
        struct ll_rec      rec;
        uint8_t            dat[T2_LL_REC_MAX];
        uint8_t            old[T2_LL_REC_MAX];
        struct ll_piece    piece[2];
        int                nr;
        int64_t            end_idx;
        int32_t            end_off;
        struct t2_ll_user *user;
        int32_t            len;
        int                result = ll_rec_read(head, idx, &rec, dat, piece, &nr, &end_idx, &end_off);
        if (result != 0) {
                return result;
        }
        if (!IS_IN(rec.user, ll->user) || ll->user[rec.user] == NULL) {
                LOG(mod, "Loglog: malformed record: %i", rec.user);
                return -EIO;
        }
        user = ll->user[rec.user];
        len  = rec.size - SOF(rec);
        while (true) {
                struct t2_buf    payload = { .len = len, .addr = dat };
                struct t2_txrec  txr[2]  = {};
                int32_t          nob     = 0;
                struct node     *locked[2];
                int              nlocked = 0;
                struct ll_header saved;
                enum t2_ll_step  step;
                void            *cookie = NULL;
                if (UNLIKELY(READ_ONCE(ll->shutdown))) {
                        return +1;
                }
                memcpy(old, dat, len);
                result = t2_tx_open(mod, tx);
                if (result != 0) {
                        return result;
                }
                step = user->strategy != NULL ? user->strategy(mod, &payload, &cookie) : T2_LL_DONE;
                ASSERT(payload.len == len && payload.addr == dat);
                locked[nlocked++] = head;
                if (step == T2_LL_CONTINUE && nr > 0 && piece[nr - 1].idx != idx) {
                        locked[nlocked++] = ll_at(ll, piece[nr - 1].idx);
                }
                for (int i = 0; i < nlocked; i++) {
                        lock_nofail(locked[i]);
                        CDEC(wlock); /* Held across ->exec(), outside of the tree locking. */
                }
                if (step == T2_LL_CONTINUE) {
                        ll_payload_put(ll, piece, nr, dat);
                        for (int i = 0; i < nr; i++) {
                                struct node *n = ll_at(ll, piece[i].idx);
                                txr_set(txr, i, n, piece[i].off, piece[i].len, n->data + piece[i].off, &nob);
                        }
                        wal_tx_attach(mod, tx, nob, txr, nr);
                } else {
                        saved = *ll_header(head);
                        ll_rec_remove(head, idx, end_idx, end_off, txr, &nob);
                        wal_tx_attach(mod, tx, nob, txr, 1);
                }
                result = user->exec(mod, tx, &payload, cookie);
                if (UNLIKELY(result != 0)) {
                        if (step == T2_LL_CONTINUE) {
                                ll_payload_put(ll, piece, nr, old);
                        } else {
                                *ll_header(head) = saved;
                        }
                }
                for (int i = nlocked - 1; i >= 0; i--) {
                        CINC(wlock);
                        unlock(locked[i], WRITE);
                }
                t2_tx_close(mod, tx);
                if (result != 0 || step == T2_LL_DONE) {
                        return result;
                }
        }
}

static int32_t ll_space(const struct t2_ll_tx *ltx, int *nr) {
        int32_t space = 0;
        for (int32_t i = 0; i < ARRAY_SIZE(ltx->user); i++) {
                if (ltx->user[i].len != 0) {
                        space += buf_len(&ltx->user[i]);
                        *nr += 1;
                }
        }
        return space;
}

static int32_t ll_nodes(int32_t nr, int32_t nob) {
        return (nob + nr * SOF(struct ll_rec) + LL_NODE_SPACE - 1) / LL_NODE_SPACE;
}

static void ll_merge(struct ll *ll, struct t2_ll_buf *lb, struct t2_ll_tx *ltx) {
        int32_t delta = 0;
        int32_t nr    = 0;
        int32_t nodes;
        NOFAIL(pthread_mutex_lock(&lb->lock));
        for (int32_t i = 0; i < ARRAY_SIZE(ltx->user); i++) {
                if (ltx->user[i].len != 0) {
                        delta += ll->user[i]->merge(&lb->user[i], &ltx->user[i]);
                        ltx->user[i] = (struct t2_buf) {};
                }
                nr += lb->user[i].nr; /* Updated by ->merge(). */
        }
        nodes = ll_nodes(nr, lb->nob + delta);
        ltx->reserved -= nodes - lb->nodes;
        lb->nodes = nodes;
        lb->nob  += delta;
        NOFAIL(pthread_mutex_unlock(&lb->lock));
        ASSERT(ltx->reserved >= 0);
}

/* @lib */

__attribute__((noreturn)) static void immanentise(const struct msg_ctx *ctx, ...)
{
        va_list args;
        dprintf(2, "%s (%s:%i): Immanentising the eschaton: ", ctx->func, ctx->file, ctx->lineno);
        va_start(args, ctx);
        vdprintf(2, ctx->fmt, args);
        va_end(args);
        dprintf(2, "\n");
        stacktrace();
        dprintf(2, "pid: %lu tid: %lu pthread: %"PRIx64" errno: %i\n",
                (unsigned long)getpid(), (unsigned long)threadid(), (uint64_t)pthread_self(), errno);
        t2_conf_print(2);
        eprint(NULL);
        debugger_attach();
        abort();
}

static void mem_alloc_count(size_t size, int delta) {
        CADD(malloc[min_32(ilog2(size), MAX_ALLOC_BUCKET - 1)], delta);
}

static bool ut_mem_alloc_fail();

static void *mem_alloc_align(size_t size, int alignment) {
        if (UT && ut_mem_alloc_fail()) {
                return NULL;
        } else {
                void *out = NULL;
                int   result = posix_memalign(&out, alignment, size);
                if (result == 0) {
                        memset(out, 0, size);
                        mem_alloc_count(size, +1);
                }
                return out;
        }
}

/* Only for types without alignas(MAX_CACHELINE): malloc() of glibc aligns to 16 bytes, unlike that of tcmalloc. */
static void *mem_alloc(size_t size) {
        if (UT && ut_mem_alloc_fail()) {
                return NULL;
        } else {
                void *out = malloc(size);
                if (LIKELY(out != NULL)) {
                        memset(out, 0, size);
                        mem_alloc_count(size, +1);
                }
                return out;
        }
}

static void mem_free(void *ptr) {
        free(ptr);
}

static uint64_t now(void) {
        struct timespec t;
        NOFAIL(clock_gettime(CLOCK_MONOTONIC, &t));
        return t.tv_sec * BILLION + t.tv_nsec;
}

static struct timespec *deadline(uint64_t sec, uint64_t nsec, struct timespec *out) {
        struct timeval cur;
        uint64_t       t;
        gettimeofday(&cur, NULL);
        t = (cur.tv_sec + sec) * BILLION + cur.tv_usec * 1000 + nsec;
        out->tv_sec  = t / BILLION;
        out->tv_nsec = t % BILLION;
        return out;
}

static void llog(const struct msg_ctx *ctx, struct t2 *mod, ...) {
        va_list args;
        fprintf(stderr, "%s (%s/%i): ", ctx->func, ctx->file, ctx->lineno);
        va_start(args, mod);
        vfprintf(stderr, ctx->fmt, args);
        va_end(args);
        fputc('\n', stderr);
        if (mod != NULL && mod->log != NULL) {
                va_list copy;
                va_start(copy, mod);
                mod->log(mod, ctx->fmt, copy);
                va_end(copy);
        }
}

static int16_t min_16(int16_t a, int16_t b) { /* Hacker's Delight. */
        return b + ((a - b) & ((a - b) >> 15));
}

static int16_t max_16(int16_t a, int16_t b) {
        return a - ((a - b) & ((a - b) >> 15));
}

static int32_t min_32(int32_t a, int32_t b) {
        return b + ((a - b) & ((a - b) >> 31));
}

static int32_t max_32(int32_t a, int32_t b) {
        return a - ((a - b) & ((a - b) >> 31));
}

static int64_t min_64(int64_t a, int64_t b) {
        return b + ((a - b) & ((a - b) >> 63));
}

static int64_t max_64(int64_t a, int64_t b) {
        return a - ((a - b) & ((a - b) >> 63));
}

enum { USE_CLZERO = true };

static int ilog2(uint32_t x) {
        if (USE_CLZERO) {
                return 31 - __builtin_clz(x);  /* __builtin_clz(0) is undefined?! */
        } else {
                x = x | (x >>  1);
                x = x | (x >>  2);
                x = x | (x >>  4);
                x = x | (x >>  8);
                x = x | (x >> 16);
                return __builtin_popcount(x) - 1;
        }
}

static int int32_cmp(int32_t a, int32_t b) {
        return (a > b) - (a < b);
}

static int mcmp(void *addr0, int32_t len0, void *addr1, int32_t len1) {
        return memcmp(addr0, addr1, min_32(len0, len1)) ?: int32_cmp(len0, len1);
}

static int cds_list_length(const struct cds_list_head *head) {
        const struct cds_list_head *scan;
        int                         length = 0;
        cds_list_for_each(scan, head) {
                ++length;
        }
        return length;
}

static bool cds_list_contains(const struct cds_list_head *head, const struct cds_list_head *item) {
        const struct cds_list_head *scan;
        cds_list_for_each(scan, head) {
                if (scan == item) {
                        return true;
                }
        }
        return false;
}

static void queue_init(struct queue *q) {
        NOFAIL(pthread_mutex_init(&q->lock, NULL));
        CDS_INIT_LIST_HEAD(&q->head);
        CDS_INIT_LIST_HEAD(&q->tail);
}

static void queue_fini(struct queue *q) {
        ASSERT(cds_list_empty(&q->head));
        ASSERT(cds_list_empty(&q->tail));
        NOFAIL(pthread_mutex_destroy(&q->lock));
}

static void queue_put_locked(struct queue *q, struct cds_list_head *item) {
        cds_list_add(item, &q->head);
        ++q->head_nr;
        EXPENSIVE_ASSERT(!q->unordered ? queues_are_ordered(&q->head, NULL) : true);
}

static void queue_put(struct queue *q, struct cds_list_head *item) {
        WITH_LOCK_VOID(queue_put_locked(q, item), &q->lock);
}

static void queue_steal(struct queue *q) {
        cds_list_splice(&q->head, &q->tail);
        CDS_INIT_LIST_HEAD(&q->head);
        q->tail_nr += q->head_nr;
        q->head_nr = 0;
        EXPENSIVE_ASSERT(!q->unordered ? queues_are_ordered(&q->head, &q->tail) : true);
}

static struct cds_list_head *queue_tryget(struct queue *q) {
        if (cds_list_empty(&q->tail)) {
                return NULL;
        } else {
                return q->tail.prev;
        }
}

static struct cds_list_head *queue_get(struct queue *q) {
        if (cds_list_empty(&q->tail)) {
                WITH_LOCK_VOID(queue_steal(q), &q->lock);
        }
        return queue_tryget(q);
}

static bool queue_is_empty(struct queue *q) {
        return cds_list_empty(&q->tail) && cds_list_empty(&q->head);
}

static void edescr(const struct msg_ctx *ctx, int err, uint64_t a0, uint64_t a1) {
        if (edepth < (int)ARRAY_SIZE(estack)) {
                estack[edepth++] = (struct error_descr) {
                        .err = err,
                        .ctx = ctx,
                        .v0  = a0,
                        .v1  = a1
                };
        }
}

static void eclear() {
        edepth = 0;
}

static void eprint(struct t2 *mod) {
        for (int i = 0; i < edepth; ++i) {
                struct error_descr *ed = &estack[i];
                printf("[%s] (%i): ", strerror(-ed->err), ed->err);
                llog(ed->ctx, mod, ed->v0, ed->v1);
        }
}

#if COUNTERS

static void counters_check(struct t2 *mod) {
        if (CVAL(rlock) != 0) {
                LOG(mod, "Leaked rlock: %i.", CVAL(rlock));
                CADD(rlock, -CVAL(rlock));
        }
        if (CVAL(wlock) != 0) {
                LOG(mod, "Leaked wlock: %i.", CVAL(wlock));
                CADD(wlock, -CVAL(wlock));
        }
        if (CVAL(rcu) != 0) {
                LOG(mod, "Leaked rcu: %i.", CVAL(rcu));
                CADD(rcu, -CVAL(rcu));
        }
}

static void counter_print(int offset, const char *label) {
        printf("%-20s ", label);
        for (int i = 0; i < ARRAY_SIZE(GVAL(l)); ++i) {
                printf("%10"PRId64" ", *(uint64_t *)(((void *)&GVAL(l[i])) + offset));
        }
        puts("");
}

static void counter_var_print1(struct counter_var *v, const char *label) {
        printf("%-22s %10.1f\n", label, v->nr ? 1.0 * v->sum / v->nr : 0.0);
}

static void counter_var_print(int offset, const char *label) {
        printf("%-20s   ", label);
        for (int i = 0; i < ARRAY_SIZE(CVAL(l)); ++i) {
                struct counter_var *v = (((void *)&GVAL(l[i])) + offset);
                printf("%10.1f ", v->nr ? 1.0 * v->sum / v->nr : 0.0);
        }
        puts("");
}

static void double_var_print(int offset, const char *label) {
        printf("%-20s      ", label);
        for (int i = 0; i < ARRAY_SIZE(CVAL(l)); ++i) {
                struct double_var *v = (((void *)&GDVAL(l[i])) + offset);
                printf("%10.4f ", v->nr ? 1.0 * v->sum / v->nr : 0.0);
        }
        puts("");
}

#define COUNTER_PRINT(counter) \
        counter_print(offsetof(struct level_counters, counter), #counter)

#define COUNTER_VAR_PRINT(counter) \
        counter_var_print(offsetof(struct level_counters, counter), #counter)

#define DOUBLE_VAR_PRINT(counter) \
        double_var_print(offsetof(struct double_level_counters, counter), #counter)

static void counters_print(uint64_t flags) {
        counters_fold();
        if (flags & T2_SF_TREE) {
                printf("peek:                %10"PRId64"\n", GVAL(peek));
                printf("alloc:               %10"PRId64"\n", GVAL(alloc));
                printf("alloc.pool:          %10"PRId64"\n", GVAL(alloc_pool));
                printf("alloc.wait:          %10"PRId64"\n", GVAL(alloc_wait));
                printf("alloc.fresh:         %10"PRId64"\n", GVAL(alloc_fresh));
                printf("alloc.convert:       %10"PRId64"\n", GVAL(alloc_convert));
                printf("traverse:            %10"PRId64"\n", GVAL(traverse));
                printf("traverse.restart:    %10"PRId64"\n", GVAL(traverse_restart));
                printf("plan.alloc:          %10"PRId64"\n", GVAL(plan_alloc));
                printf("plan.load:           %10"PRId64"\n", GVAL(plan_load));
                printf("plan.stale:          %10"PRId64"\n", GVAL(plan_stale));
                printf("delete.empty:        %10"PRId64"\n", GVAL(delete_empty));
                printf("delete.merge:        %10"PRId64"\n", GVAL(delete_merge));
                printf("delete.cousin:       %10"PRId64"\n", GVAL(delete_cousin));
                printf("delete.sepchg:       %10"PRId64"\n", GVAL(delete_sepchg));
                printf("rec.cut:             %10"PRId64"\n", GVAL(rec_cut));
                printf("rec.join:            %10"PRId64"\n", GVAL(rec_join));
                printf("delete.split:        %10"PRId64"\n", GVAL(delete_split));
                printf("delete.root:         %10"PRId64"\n", GVAL(delete_root));
                printf("delete.prefix:       %10"PRId64"\n", GVAL(delete_prefix));
                printf("data.make:           %10"PRId64"\n", GVAL(data_make));
                printf("data.free:           %10"PRId64"\n", GVAL(data_free));
                printf("data.load:           %10"PRId64"\n", GVAL(data_load));
                printf("hint.hit:            %10"PRId64"\n", GVAL(hint_hit));
                printf("hint.miss:           %10"PRId64"\n", GVAL(hint_miss));
                printf("hint.stale:          %10"PRId64"\n", GVAL(hint_stale));
                printf("heads.hit:           %10"PRId64"\n", GVAL(heads_hit));
                printf("heads.miss:          %10"PRId64"\n", GVAL(heads_miss));
                printf("traverse.iter:       %10"PRId64"\n", GVAL(traverse_iter));
                counter_var_print1(&GVAL(shift_moved), "shift.moved:");
                printf("cookie.miss:         %10"PRId64"\n", GVAL(cookie_miss));
                printf("cookie.hit:          %10"PRId64"\n", GVAL(cookie_hit));
                counter_var_print1(&GVAL(time_traverse), "time.traverse:");
                counter_var_print1(&GVAL(time_prepare),  "time.prepare:");
                counter_var_print1(&GVAL(time_complete), "time.complete:");
                counter_var_print1(&GVAL(time_get),      "time.get:");
                counter_var_print1(&GVAL(time_open),     "time.open:");
                counter_var_print1(&GVAL(time_pool_get), "time.pool_get:");
        }
        if (flags & T2_SF_HASH) {
                printf("chain:               %10"PRId64"\n", GVAL(chain));
        }
        if (flags & T2_SF_MAXWELL) {
                printf("maxwell.iter:        %10"PRId64"\n", GVAL(maxwell_iter));
                printf("maxwell.wake:        %10"PRId64"\n", GVAL(maxwell_wake));
                printf("maxwell.to:          %10"PRId64"\n", GVAL(maxwell_to));
                printf("scan:                %10"PRId64"\n", GVAL(scan));
                printf("scan.bucket:         %10"PRId64"\n", GVAL(scan_bucket));
                printf("scan.locked:         %10"PRId64"\n", GVAL(scan_locked));
                printf("scan.direct:         %10"PRId64"\n", GVAL(scan_direct));
        }
        if (flags & T2_SF_TX) {
                printf("wal.space:           %10"PRId64"\n", GVAL(wal_space));
                counter_var_print1(&GVAL(wal_space_nr),  "wal.space_nr:");
                counter_var_print1(&GVAL(wal_space_nob), "wal.space_nob:");
                printf("wal.progress:        %10"PRId64"\n", GVAL(wal_progress));
                printf("wal.write:           %10"PRId64"\n", GVAL(wal_write));
                printf("wal.write_sync:      %10"PRId64"\n", GVAL(wal_write_sync));
                counter_var_print1(&GVAL(wal_write_nob), "wal.write_nob:");
                counter_var_print1(&GVAL(wal_write_rate), "wal.write_rate:");
                printf("wal.cur_aged:        %10"PRId64"\n", GVAL(wal_cur_aged));
                printf("wal.snapshot:        %10"PRId64"\n", GVAL(wal_snapshot));
                printf("wal.sync_log_skip:   %10"PRId64"\n", GVAL(wal_sync_log_skip));
                printf("wal.get_ready:       %10"PRId64"\n", GVAL(wal_get_ready));
                printf("wal.get_wait:        %10"PRId64"\n", GVAL(wal_get_wait));
                counter_var_print1(&GVAL(wal_get_wait_time),  "wal.get_wait_time:");
                counter_var_print1(&GVAL(wal_open_wait_time), "wal.open_wait_time:");
                counter_var_print1(&GVAL(wal_ready),          "wal.ready:");
                counter_var_print1(&GVAL(wal_full),           "wal.full:");
                counter_var_print1(&GVAL(wal_inflight),       "wal.inflight:");
                printf("wal.page_write:      %10"PRId64"\n", GVAL(wal_page_write));
                printf("wal.page_put:        %10"PRId64"\n", GVAL(wal_page_put));
                printf("wal.page_clean:      %10"PRId64"\n", GVAL(wal_page_clean));
                printf("wal.page_none:       %10"PRId64"\n", GVAL(wal_page_none));
                printf("wal.page_done:       %10"PRId64"\n", GVAL(wal_page_done));
                printf("wal.page_sync:       %10"PRId64"\n", GVAL(wal_page_sync));
                printf("wal.log_already:     %10"PRId64"\n", GVAL(wal_log_already));
                printf("wal.sync_log_head:   %10"PRId64"\n", GVAL(wal_sync_log_head));
                printf("wal.sync_log_head2:  %10"PRId64"\n", GVAL(wal_sync_log_head2));
                printf("wal.sync_log_lo:     %10"PRId64"\n", GVAL(wal_sync_log_lo));
                printf("wal.sync_log_want:   %10"PRId64"\n", GVAL(wal_sync_log_want));
                printf("wal.sync_log_time:   %10"PRId64"\n", GVAL(wal_sync_log_time));
                printf("wal.page_already:    %10"PRId64"\n", GVAL(wal_page_already));
                printf("wal.page_wal:        %10"PRId64"\n", GVAL(wal_page_wal));
                printf("wal.page_empty:      %10"PRId64"\n", GVAL(wal_page_empty));
                printf("wal.page_lo:         %10"PRId64"\n", GVAL(wal_page_lo));
                printf("wal.page_cache:      %10"PRId64"\n", GVAL(wal_page_cache));
                printf("wal.sync_page_nob:   %10"PRId64"\n", GVAL(wal_sync_page_nob));
                printf("wal.sync_page_time:  %10"PRId64"\n", GVAL(wal_sync_page_time));
                printf("wal.dirty_clean:     %10"PRId64"\n", GVAL(wal_dirty_clean));
                printf("wal.redirty:         %10"PRId64"\n", GVAL(wal_redirty));
                counter_var_print1(&GVAL(wal_redirty_lsn),    "wal.redirty_lsn:");
                counter_var_print1(&GVAL(wal_log_sync_time),  "wal.log_sync_time:");
                counter_var_print1(&GVAL(wal_page_sync_time), "wal.page_sync_time:");
                counter_var_print1(&GVAL(wal_buf_pinned),     "wal.buf_pinned:");
        }
        if (flags & T2_SF_SHEPHERD) {
        }
        if (flags & T2_SF_IO) {
                printf("read:                %10"PRId64"\n", GVAL(read));
                printf("read_bytes:          %10"PRId64"\n", GVAL(read_bytes));
                printf("write:               %10"PRId64"\n", GVAL(write));
                printf("write_bytes:         %10"PRId64"\n", GVAL(write_bytes));
                printf("file.read:           %10"PRId64"\n", GVAL(file_read));
                printf("file.read_bytes:     %10"PRId64"\n", GVAL(file_read_bytes));
                printf("file.write:          %10"PRId64"\n", GVAL(file_write));
                printf("file.write_bytes:    %10"PRId64"\n", GVAL(file_write_bytes));
                printf("ioc.hit:             %10"PRId64"\n", GVAL(ioc_hit));
                printf("ioc.miss:            %10"PRId64"\n", GVAL(ioc_miss));
                printf("ioc.put:             %10"PRId64"\n", GVAL(ioc_put));
                printf("ioc.conflict:        %10"PRId64"\n", GVAL(ioc_conflict));
                counter_var_print1(&GVAL(ioc_ratio),  "ioc.ratio:");
        }
        if (flags & T2_SF_MALLOC) {
                for (int i = 0; i < MAX_ALLOC_BUCKET; ++i) {
                        printf("malloc[%02d]:          %10"PRId64"\n", i, GVAL(malloc[i]));
                }
        }
        printf("%20s ", "");
        for (int i = 0; i < ARRAY_SIZE(CVAL(l)); ++i) {
                printf("%10i ", i);
        }
        puts("");
        if (flags & T2_SF_TREE) {
                COUNTER_PRINT(traverse_hit);
                COUNTER_PRINT(traverse_miss);
                COUNTER_PRINT(precheck);
                COUNTER_PRINT(allocated);
                COUNTER_PRINT(allocated_unused);
                COUNTER_PRINT(insert_balance);
                COUNTER_PRINT(delete_balance);
                COUNTER_PRINT(get);
                COUNTER_PRINT(search);
                COUNTER_PRINT(insert);
                COUNTER_PRINT(delete);
                COUNTER_PRINT(nospc);
                COUNTER_PRINT(dirmove);
                COUNTER_PRINT(recget);
                COUNTER_PRINT(moves);
                COUNTER_PRINT(make);
                COUNTER_PRINT(shift);
                COUNTER_PRINT(shift_one);
                COUNTER_PRINT(compact);
                COUNTER_PRINT(compact_nodir);
                COUNTER_PRINT(compact_nohole);
                COUNTER_PRINT(compact_nofit);
                COUNTER_PRINT(compact_replace);
                COUNTER_PRINT(hole_reuse);
                COUNTER_PRINT(hole_scan);
                COUNTER_PRINT(hole_push);
                COUNTER_PRINT(hole_lost);
                COUNTER_PRINT(reclaim);
                COUNTER_PRINT(merge);
                COUNTER_PRINT(radixmap_updated);
                enum {
                        LFT = 0,
                        RGT = 1
                };
                COUNTER_PRINT(sibling[LFT]);
                COUNTER_PRINT(sibling[RGT]);
                COUNTER_VAR_PRINT(sibling_free[LFT]);
                COUNTER_VAR_PRINT(sibling_free[RGT]);
                COUNTER_VAR_PRINT(radixmap_builds);
                COUNTER_VAR_PRINT(search_span);
                COUNTER_VAR_PRINT(radixmap_left);
                COUNTER_VAR_PRINT(radixmap_right);
                COUNTER_VAR_PRINT(nr);
                COUNTER_VAR_PRINT(free);
                COUNTER_VAR_PRINT(recpos);
                COUNTER_VAR_PRINT(modified);
                COUNTER_VAR_PRINT(sepcut);
                COUNTER_VAR_PRINT(prefix);
                DOUBLE_VAR_PRINT(temperature);
        }
        if (flags & T2_SF_SHEPHERD) {
                COUNTER_PRINT(page_out);
                COUNTER_PRINT(page_already);
                COUNTER_PRINT(page_cow);
                COUNTER_PRINT(shepherd_queued);
                COUNTER_PRINT(shepherd_stopped);
                COUNTER_PRINT(shepherd_dequeued);
                COUNTER_PRINT(shepherd_cleaned);
                COUNTER_PRINT(briard_queued);
                COUNTER_PRINT(briard_dequeued);
                COUNTER_PRINT(briard_wait);
                COUNTER_PRINT(briard_wait_locked);
                COUNTER_PRINT(buhund_queued);
                COUNTER_PRINT(buhund_dequeued);
                COUNTER_PRINT(buhund_wait);
                COUNTER_PRINT(buhund_wait_locked);
                COUNTER_VAR_PRINT(page_dirty_nr);
                COUNTER_VAR_PRINT(page_lsn_diff);
                COUNTER_VAR_PRINT(page_queue);
        }
        if (flags & T2_SF_MAXWELL) {
                COUNTER_PRINT(scan_skip_busy);
                COUNTER_PRINT(scan_skip_hot);
                COUNTER_PRINT(scan_busy);
                COUNTER_PRINT(scan_put);
                COUNTER_PRINT(direct_put);
        }
        if (flags & T2_SF_TX) {
                COUNTER_VAR_PRINT(tx_add[HDR]);
                COUNTER_VAR_PRINT(tx_add[KEY]);
                COUNTER_VAR_PRINT(tx_add[DIR]);
                COUNTER_VAR_PRINT(tx_add[VAL]);
                COUNTER_VAR_PRINT(hole_depth);
                COUNTER_VAR_PRINT(hole_len);
                COUNTER_VAR_PRINT(hole_listed);
                COUNTER_VAR_PRINT(hole_unlisted);
                COUNTER_VAR_PRINT(hole_gap);
                COUNTER_VAR_PRINT(hole_short);
        }
}

static void counters_clear() {
        SET0(&__g_counters);
        SET0(&__G_counters);
}

static void counters_fold() {
        uint64_t          *dst = (void *)&__g_counters;
        uint64_t          *src = (void *)&__t_counters;
        struct double_var *ds  = (void *)&__d_counters;
        struct double_var *dd  = (void *)&__G_counters;
        SASSERT(sizeof __g_counters % sizeof(int64_t) == 0);
        mutex_lock(&__g_counters_lock);
        for (long unsigned i = 0; i < (sizeof __g_counters / sizeof(int64_t)); ++i) {
                dst[i] += src[i];
        }
        for (long unsigned i = 0; i < (sizeof __d_counters / sizeof *ds); ++i) {
                dd[i].sum += ds[i].sum;
                dd[i].nr  += ds[i].nr;
        }
        mutex_unlock(&__g_counters_lock);
        SET0(&__t_counters);
}

#else /* COUNTERS */

static void counters_check(struct t2 *mod) {
}

static void counters_print(uint64_t flags) {
}

static void counters_clear(void) {
}

static void counters_fold(void) {
}

#endif /* COUNTERS */

static double timeval(const struct timeval *t) {
        return t->tv_sec + t->tv_usec / 1000000.0;
}

static void os_stats_print() {
        struct rusage u;
        int           result = getrusage(RUSAGE_SELF, &u);
        if (LIKELY(result == 0)) {
                printf("\nu: %10.4f s: %10.4f rss: %8lu min: %8lu maj: %8lu sig: %8lu vol: %8lu inv: %8lu\n",
                       timeval(&u.ru_utime), timeval(&u.ru_stime), u.ru_maxrss, u.ru_minflt, u.ru_majflt, u.ru_nsignals, u.ru_nvcsw, u.ru_nivcsw);
        }
}

static __thread int insigsegv = 0;
static struct sigaction osa = {};
static int signal_set = 0;

static void frame_dladdr(void *addr) {
        Dl_info info;
        dladdr(addr, &info);
        if (info.dli_sname != NULL) {
                printf("%s+%#lx ", info.dli_sname, addr - info.dli_saddr);
        }
        if (info.dli_fname != NULL) {
                printf("(%s) ", info.dli_fname);
        }
}

static void frame_backtrace(void *addr) {
        backtrace_symbols_fd(&addr, 1, 1);
}

#if ON_DARWIN
static void stacktrace() {
        void  *tracebuf[512];
        int    size = backtrace(tracebuf, ARRAY_SIZE(tracebuf));
        for (int i = 0; i < size; ++i) {
                printf("%03d: %08lx ", i, (long)tracebuf[i]);
                frame_dladdr(tracebuf[i]);
                frame_backtrace(tracebuf[i]);
        }
}
#elif ON_LINUX
#define UNW_LOCAL_ONLY
#include <libunwind.h>
static void stacktrace() {
        unw_cursor_t  cursor;
        unw_context_t context;
        unw_getcontext(&context);
        unw_init_local(&cursor, &context);
        for (int i = 0; unw_step(&cursor) > 0; ++i) {
                unw_word_t offset;
                unw_word_t pc;
                unw_word_t sp;
                char       name[128] = {};
                unw_get_reg(&cursor, UNW_REG_IP, &pc);
                unw_get_reg(&cursor, UNW_REG_SP, &sp);
                unw_get_proc_name(&cursor, name, sizeof name, &offset);
                printf("%03d: %08lx %08lx: %s+%#08x\n", i, (long)sp, (long)pc, name, (unsigned)offset);
    }
}
#endif

static void sigsegv(int signo, siginfo_t *si, void *uctx) {
        volatile jmp_buf *buf = addr_check.buf;
        if (UNLIKELY(insigsegv++ > 0)) {
                abort(); /* Don't try to print anything. */
        }
        if (ON_LINUX && LIKELY(buf != NULL)) {
                addr_check.buf = NULL;
                --insigsegv;
                longjmp((void *)*buf, 1);
        }
        printf("\nGot: %i errno: %i addr: %p code: %i pid: %i uid: %i ucontext: %p\n",
               signo, si->si_errno, si->si_addr, si->si_code, si->si_pid, si->si_uid, uctx);
        stacktrace();
        --insigsegv;
        debugger_attach();
        if (osa.sa_handler != SIG_DFL && osa.sa_handler != SIG_IGN) {
                if (osa.sa_flags & SA_SIGINFO) {
                        (*osa.sa_sigaction)(signo, si, uctx);
                }
        } else {
                abort();
        }
}

static int signal_init() {
        struct sigaction sa = {
                .sa_sigaction = &sigsegv,
                .sa_flags     = SA_SIGINFO | SA_NODEFER,
        };
        int result = 0;
        if (signal_set == 0) {
                result = sigaction(SIGSEGV, &sa, &osa);
                if (LIKELY(result == 0)) {
                        signal_set = 1;
                }
        } else {
                ++signal_set;
        }
        return result;
}

static void signal_fini() {
        ASSERT(signal_set > 0);
        if (--signal_set == 0) {
                sigaction(SIGSEGV, &osa, NULL);
        }
}

/* A mutex that spins a little before it sleeps, where available. For short critical sections. */
static void mutex_adaptive_init(pthread_mutex_t *lock) {
        pthread_mutexattr_t attr;
        NOFAIL(pthread_mutexattr_init(&attr));
#if defined(PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP) /* PTHREAD_MUTEX_ADAPTIVE_NP is an enum constant. */
        NOFAIL(pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_ADAPTIVE_NP));
#endif
        NOFAIL(pthread_mutex_init(lock, &attr));
        NOFAIL(pthread_mutexattr_destroy(&attr));
}

static void mutex_lock(pthread_mutex_t *lock) {
        NOFAIL(pthread_mutex_lock(lock));
}

static void mutex_unlock(pthread_mutex_t *lock) {
        NOFAIL(pthread_mutex_unlock(lock));
}

/* Starts a t2 thread with a small stack: t2 threads neither recurse nor keep large buffers on the stack. */
static int thread_start(pthread_t *thread, void *(*func)(void *), void *arg) {
        pthread_attr_t attr;
        int            result = pthread_attr_init(&attr);
        if (result == 0) {
                result = pthread_attr_setstacksize(&attr, max_64(THREAD_STACK, PTHREAD_STACK_MIN));
                if (result == 0) {
                        result = pthread_create(thread, &attr, func, arg);
                }
                NOFAIL(pthread_attr_destroy(&attr));
        }
        return result;
}

#if REF_DEBUG

static __thread struct node_ref refs[8] = {};

static void ref_add(struct node *n) {
        for (int i = 0; i < ARRAY_SIZE(refs); ++i) {
                if (refs[i].node == NULL) {
                        refs[i].trace[0] = __builtin_return_address(2);
                        refs[i].node = n;
                        break;
                }
        }
}

static void ref_del(struct node *n) {
        for (int i = 0; i < ARRAY_SIZE(refs); ++i) {
                if (refs[i].node == n) {
                        refs[i].node = NULL;
                        break;
                }
        }
}

static void ref_print(void) {
        printf("Leaked references:\n");
        for (int i = 0; i < ARRAY_SIZE(refs); ++i) {
                if (refs[i].node != NULL) {
                        printf("%p\n", refs[i].node);
                        backtrace_symbols_fd(refs[i].trace, 1, 1);
                }
        }
}
#else
static void ref_add(struct node *n) {
}

static void ref_del(struct node *n) {
}

static void ref_print(void) {
}
#endif

#if ON_DARWIN
static uint64_t threadid(void)
{
        uint64_t tid;
        NOFAIL(pthread_threadid_np(NULL, &tid));
        return tid;
}
#elif ON_LINUX
static uint64_t threadid(void)
{
        return syscall(SYS_gettid);
}
#endif

static volatile bool debugger_plug = true;
static _Atomic(int) debugger_attached = 0;

static void wait_forever() {
        while (debugger_plug) {
                sleep(1);
        }
}

static void debugger_attach(void) {
        if (debugger_attached++ == 0) {
                int         result;
                const char *argv  [10] = {};
                char        pidbuf[16] = {};
                char        tidbuf[64] = {};
                const char *debugger   = getenv("T2_DEBUGGER");
                argv[0] = debugger;
                argv[1] = argv0;
                argv[2] = pidbuf;
                snprintf(pidbuf, sizeof pidbuf, "%i", getpid());
                snprintf(tidbuf, sizeof tidbuf, "thread find %"PRId64, threadid());
                if (debugger == NULL) {
                        return;
                } else if (strcmp(debugger, "gdb") == 0) {
                        argv[3] = "-ex"; /* gdb <ARGV0> <PID> -ex "thread find <TID>" -ex "set $t = _$thread" -ex "thread $t" */
                        argv[4] = tidbuf;
                        argv[5] = NULL;

                } else if (strcmp(debugger, "wait") == 0) {
                        dprintf(2, "Waiting for debugger, pid: %i tid: %"PRId64".\n", getpid(), threadid());
                        wait_forever();
                        return;
                } else {
                        argv[3] = NULL;
                }
                if (argv0 == NULL) {
                        dprintf(2, "Quod est nomen meum?\n");
                        return;
                }
                result = fork();
                if (result == 0) {
                        dprintf(2, "Attaching debugger:");
                        for (int i = 0; i < ARRAY_SIZE(argv) && argv[i] != NULL; ++i) {
                                dprintf(2, " %s", argv[i]);
                        }
                        dprintf(2, "\n");
                        execvp(debugger, (void *)argv);
                        dprintf(2, "execvp() failed: %i\n", errno);
                        exit(1);
                }
        }
        wait_forever();
}

/* @ht */

static int ht_init(struct ht *ht, int shift) {
        int nr = 1 << shift;
        ht->shift       = shift; /* Allocate an additional bucket for prefetch in scanners. */
        ht->buckets     = mem_alloc_align(sizeof ht->buckets[0]     * (nr + 1), MAX_CACHELINE);
        ht->bucketlocks = mem_alloc_align(sizeof ht->bucketlocks[0] * (nr + 1), MAX_CACHELINE);
        if (ht->buckets != NULL && ht->bucketlocks != NULL) {
                for (int i = 0; i < nr; ++i) {
                        NOFAIL(pthread_mutex_init(&ht->bucketlocks[i].lock, NULL));
                }
                return 0;
        }
        mem_free(ht->buckets);
        mem_free(ht->bucketlocks);
        return ERROR(-ENOMEM);
}

static void ht_fini(struct ht *ht) {
        for (int i = 0; i < (1 << ht->shift); i++) {
                NOFAIL(pthread_mutex_destroy(&ht->bucketlocks[i].lock));
                ASSERT(ht->buckets[i].chain.next == NULL);
        }
        mem_free(ht->buckets);
        mem_free(ht->bucketlocks);
}

static void ht_clean(struct ht *ht) {
        for (int i = 0; i < (1 << ht->shift); i++) {
                struct cds_hlist_head *head = ht_head(ht, i);
                struct node           *scan;
                struct node           *next;
                mutex_lock(&ht->bucketlocks[i].lock);
                cds_hlist_for_each_entry_safe_2(scan, next, head, hash) {
                        ht_delete(scan);
                        nfini(scan);
                }
                mutex_unlock(&ht->bucketlocks[i].lock);
        }
}

static uint64_t ht_hash64(uint64_t x) { /* ChatGPT made me do it. */
        x = (~x) + (x << 21);          /* x = (x << 21) - x - 1; */
        x = x ^ (x >> 24);
        x = (x + (x << 3)) + (x << 8); /* x * 265 */
        x = x ^ (x >> 14);
        x = (x + (x << 2)) + (x << 4); /* x * 21 */
        x = x ^ (x >> 28);
        x = x + (x << 31);
        return x;
}

static uint32_t ht_hash(taddr_t addr) {
        return ht_hash64(addr >> TADDR_MIN_SHIFT) >> 11;
}

static uint32_t ht_bucket(struct ht *ht, taddr_t addr) {
       return ht_hash(addr) & MASK(ht->shift);
}

static struct cds_hlist_head *ht_head(struct ht *ht, uint32_t bucket) {
        return &ht->buckets[bucket].chain;
}

static pthread_mutex_t *ht_lock(struct ht *ht, uint32_t bucket) {
        return &ht->bucketlocks[bucket].lock;
}

static struct node *ht_lookup(struct ht *ht, taddr_t addr, uint32_t bucket) {
        struct cds_hlist_head *head = ht_head(ht, bucket);
        struct cds_hlist_node *scan = rcu_dereference(head->next);
        struct node           *n;
#define CHAINLINK do {                                                    \
        CINC(chain);                                                      \
        n = COF(scan, struct node, hash);                                 \
        if (LIKELY(n->addr == addr && (n->flags & HEARD_BANSHEE) == 0)) { \
                __builtin_prefetch(n->data);                              \
                return n;                                                 \
        }                                                                 \
        scan = rcu_dereference(scan->next);                               \
        if (LIKELY(scan == NULL)) {                                       \
                return NULL;                                              \
        }                                                                 \
} while (0)
        if (scan != NULL) {
                CHAINLINK;
                CHAINLINK;
                CHAINLINK;
                CHAINLINK;
                while (true) {
                        CHAINLINK;
                }
        } else {
                return NULL;
        }
#undef CHAINLINK
}

static void ht_insert(struct ht *ht, struct node *n, uint32_t bucket) {
        cds_hlist_add_head_rcu(&n->hash, ht_head(ht, bucket));
}

static void ht_delete(struct node *n) {
        cds_hlist_del_rcu(&n->hash);
}

/* @pool */

enum { POOL_NODES_MIN = 16 }; /* The cache can hold at least this many nodes of the largest size. */

static int pool_init(struct t2 *mod, const struct t2_conf *conf) {
        struct pool *p   = &mod->cache.pool;
        int          max = TADDR_MIN_SHIFT;
        for (int i = 0; i < ARRAY_SIZE(mod->ntypes); ++i) {
                if (mod->ntypes[i] != NULL) {
                        max = max_32(max, mod->ntypes[i]->shift);
                }
        }
        CDS_INIT_LIST_HEAD(&p->claims);
        CDS_INIT_LIST_HEAD(&p->bare);
        NOFAIL(pthread_mutex_init(&p->lock, NULL));
        for (int i = 0; i < ARRAY_SIZE(p->free); ++i) {
                NOFAIL(pthread_mutex_init(&p->free[i].lock, NULL));
                CDS_INIT_LIST_HEAD(&p->free[i].head);
        }
        p->limit = max_64(1ll << conf->cshift, (int64_t)POOL_NODES_MIN << (max - TADDR_MIN_SHIFT));
        atomic_store(&p->budget, p->limit);
        return 0;
}

static void pool_fini(struct t2 *mod) {
        struct pool *p = &mod->cache.pool;
        ASSERT(cds_list_empty(&p->claims) && atomic_load(&p->waiting) == 0);
        while (!cds_list_empty(&p->bare)) {
                struct node *n = COF(p->bare.next, struct node, free);
                cds_list_del(&n->free);
                NOFAIL(pthread_rwlock_destroy(&n->lock));
                mem_free(n);
        }
        for (int i = 0; i < ARRAY_SIZE(p->free); ++i) {
                ASSERT(cds_list_empty(&p->free[i].head));
                NOFAIL(pthread_mutex_destroy(&p->free[i].lock));
        }
        NOFAIL(pthread_mutex_destroy(&p->lock));
}

static int64_t pool_have(struct pool *p) { /* Units that can be used without evicting anything. */
        int64_t have = atomic_load_explicit(&p->budget, memory_order_relaxed);
        for (uint32_t mask = atomic_load_explicit(&p->active, memory_order_relaxed); mask != 0; mask &= mask - 1) {
                int i = __builtin_ctz(mask);
                have += READ_ONCE(p->free[i].nr) << i;
        }
        return have;
}

enum {
        FREE_HI         = 8,
        FREE_LO         = 4,
        SCAN_RATE_SHIFT = 6
};

static bool stress(struct pool *p, int *pressure) {
        int64_t have = pool_have(p);
        int64_t nr   = p->limit - have;
        int64_t hi   = nr >> (10 - FREE_HI);
        int64_t lo   = nr >> (10 - FREE_LO);
        if (have < hi) {
                *pressure = 31 - ilog2((max_64(have - lo, 0) << 32) / (hi - lo));
                return true;
        } else {
                return false;
        }
}

enum {
        THROTTLE_FAILS_MAX = 10
};

/*
 * Per-thread back-off of throttling scans. When the cache is mostly dirty, its nodes are referenced by the write-back
 * queues (see sh_add()) and scans cannot free anything: each fruitless scan doubles the number of throttling scans
 * skipped, a successful one resets it.
 */
static __thread struct throttle {
        uint32_t skip;  /* Throttling scans to skip before the next one. */
        uint32_t fails; /* Consecutive throttling scans that freed nothing. */
} throttle;

static void pool_throttle(struct t2 *mod, uint32_t hash) {
        int pressure;
        if (mod->cache.direct && stress(&mod->cache.pool, &pressure)) {
                int32_t rate = SCAN_RATE_SHIFT - pressure / (32 / SCAN_RATE_SHIFT);
                int32_t run  = 1 << ((pressure / 4) + 3);
                if (UNLIKELY((hash & MASK(rate)) == 0)) {
                        struct maxwell_data *md = &mod->cache.md;
                        if (throttle.skip > 0) {
                                --throttle.skip;
                        } else if (scan(mod, run, NULL, md->crittemp, md->critfrac) > 0) {
                                throttle.fails = 0;
                        } else {
                                throttle.fails = min_32(throttle.fails + 1, THROTTLE_FAILS_MAX);
                                throttle.skip  = 1u << throttle.fails;
                        }
                }
        }
}

static struct node *free_take(struct freelist *free) {
        struct node *n = COF(free->head.next, struct node, free);
        cds_list_del(&n->free);
        --free->nr;
        return n;
}

static void node_reset(struct node *n) {
        ASSERT(n->ref == 0);
        cookie_invalidate(&n->cookie);
        SET0(&n->kelvin);
        n->seq   = 0;
        /* A stale hint can reach a recycled node: once it sees cleared flags, it must not see the old ntype. */
        WRITE_ONCE(n->ntype, NULL);
        write_fence();
        WRITE_ONCE(n->flags, 0);
        if (n->radix != NULL) {
                n->radix->prefix.len = -1;
        }
        if (n->heads != NULL) {
                n->heads->valid = false;
        }
}

static struct node *node_recycle(struct node *n) {
        CINC(alloc_pool);
        if (LIKELY(n->ntype != NULL) && NCALLD(n, fini) != NULL) {
                NCALLD(n, fini(n));
        }
        node_reset(n);
        return n;
}

/* Frees everything, except for the node itself: stale hints can point to it, see hint_peek(). */
static void node_dismantle(struct node *n) {
        if (LIKELY(n->ntype != NULL) && NCALLD(n, fini) != NULL) {
                NCALLD(n, fini(n));
        }
        WRITE_ONCE(n->ntype, NULL);
        mem_free(n->radix);
        mem_free(n->hint);
        mem_free(n->heads);
        mem_free(n->order);
        mem_free(n->data);
        n->radix = NULL;
        n->hint  = NULL;
        n->heads = NULL;
        n->order = NULL;
        n->data  = NULL;
}

static void bare_put_locked(struct pool *p, struct node *n) {
        cds_list_add(&n->free, &p->bare);
        atomic_fetch_add(&p->bare_nr, 1);
}

static void bare_put(struct t2 *mod, struct node *n) {
        struct pool *p = &mod->cache.pool;
        WITH_LOCK_VOID(bare_put_locked(p, n), &p->lock);
}

static struct node *bare_get(struct t2 *mod) {
        struct pool *p = &mod->cache.pool;
        struct node *n = NULL;
        if (atomic_load(&p->bare_nr) > 0) {
                mutex_lock(&p->lock);
                if (LIKELY(!cds_list_empty(&p->bare))) {
                        n = COF(p->bare.next, struct node, free);
                        cds_list_del(&n->free);
                        atomic_fetch_sub(&p->bare_nr, 1);
                }
                mutex_unlock(&p->lock);
        }
        return n;
}

struct claim {
        struct cds_list_head linkage;
        int                  idx;
        bool                 done;
        struct node         *node; /* NULL if the budget is granted instead. */
        pthread_cond_t       cond;
};

static bool budget_take(struct pool *p, int idx) { /* Called under the freelist lock. */
        int64_t units  = 1ll << idx;
        int64_t budget = atomic_load(&p->budget);
        while (budget >= units) {
                if (atomic_compare_exchange_weak(&p->budget, &budget, budget - units)) {
                        ++p->free[idx].total;
                        if (UNLIKELY((atomic_load(&p->active) & (1u << idx)) == 0)) {
                                atomic_fetch_or(&p->active, 1u << idx);
                        }
                        return true;
                }
        }
        return false;
}

static bool pool_convert(struct pool *p) { /* Dismantles a free node of the size that has the most memory on its list. */
        int64_t      max  = 0;
        int          best = -1;
        struct node *n    = NULL;
        for (int i = 0; i < ARRAY_SIZE(p->free); ++i) {
                int64_t units = WITH_LOCK(p->free[i].nr, &p->free[i].lock) << i;
                if (units > max) {
                        max  = units;
                        best = i;
                }
        }
        if (best >= 0) {
                struct freelist *free = &p->free[best];
                mutex_lock(&free->lock);
                if (LIKELY(free->nr > 0)) {
                        n = free_take(free);
                        --free->total;
                }
                mutex_unlock(&free->lock);
                if (LIKELY(n != NULL)) {
                        CINC(alloc_convert);
                        node_dismantle(n);
                        bare_put_locked(p, n);
                        atomic_fetch_add(&p->budget, 1ll << best);
                }
        }
        return best >= 0;
}

/*
 * Grants free memory to the waiting threads. The oldest claim is met first, and the rest wait for it, otherwise small nodes
 * would take all the memory as it is freed, and a claim for a large node would never be met.
 *
 * A wake-up cannot be lost: ->waiting is incremented before the lists are looked at under their locks, and is checked
 * after a node was added to a list (or the budget was increased).
 */
static void pool_settle(struct pool *p) {
        while (!cds_list_empty(&p->claims)) {
                struct claim    *claim = COF(p->claims.next, struct claim, linkage);
                struct freelist *free  = &p->free[claim->idx];
                mutex_lock(&free->lock);
                if (free->nr > 0) {
                        claim->node = free_take(free);
                        claim->done = true;
                } else {
                        claim->done = budget_take(p, claim->idx);
                }
                mutex_unlock(&free->lock);
                if (claim->done) {
                        cds_list_del(&claim->linkage);
                        atomic_fetch_sub(&p->waiting, 1);
                        NOFAIL(pthread_cond_signal(&claim->cond));
                } else if (!pool_convert(p)) {
                        break;
                }
        }
}

static void pool_kick(struct pool *p) {
        if (UNLIKELY(atomic_load(&p->waiting) > 0)) {
                WITH_LOCK_VOID(pool_settle(p), &p->lock);
        }
}

static void pool_put(struct t2 *mod, struct node *n) {
        struct pool     *p    = &mod->cache.pool;
        struct freelist *free = &p->free[taddr_sbits(n->addr)];
        mutex_lock(&free->lock);
        cds_list_add(&n->free, &free->head);
        ++free->nr;
        mutex_unlock(&free->lock);
        pool_kick(p);
}

static void pool_grow(struct t2 *mod, int64_t units) {
        struct pool *p = &mod->cache.pool;
        atomic_fetch_add(&p->budget, units);
        pool_kick(p);
}

static struct node *pool_claim(struct t2 *mod, int idx) {
        struct cache *c     = &mod->cache;
        struct pool  *p     = &c->pool;
        struct claim  claim = { .idx = idx };
        NOFAIL(pthread_cond_init(&claim.cond, NULL));
        mutex_lock(&p->lock);
        cds_list_add_tail(&claim.linkage, &p->claims);
        atomic_fetch_add(&p->waiting, 1);
        pool_settle(p);
        if (UNLIKELY(!claim.done)) {
                CINC(alloc_wait);
                atomic_fetch_add(&p->want, 1ll << idx);
                NOFAIL(pthread_cond_signal(&c->want));
                if (c->direct) {
                        struct maxwell_data *md = &c->md; /* Hot nodes stay: see crit_temp(). */
                        mutex_unlock(&p->lock);
                        scan(mod, SCAN_RUN, NULL, md->crittemp, md->critfrac);
                        CINC(scan_direct);
                        mutex_lock(&p->lock);
                }
                while (!claim.done) { /* Wait for eviction or write-back to free nodes, see pool_put(). */
                        NOFAIL(pthread_cond_wait(&claim.cond, &p->lock));
                }
        }
        mutex_unlock(&p->lock);
        NOFAIL(pthread_cond_destroy(&claim.cond));
        return claim.node;
}

/* Returns NULL if the caller can allocate a new node. If it does not, it must call pool_unget(). */
static struct node *pool_get(struct t2 *mod, taddr_t addr, uint32_t hash) {
        int              idx   = taddr_sbits(addr);
        struct cache    *c     = &mod->cache;
        struct pool     *p     = &c->pool;
        struct freelist *free  = &p->free[idx];
        struct node     *n     = NULL;
        bool             done  = false;
        pool_throttle(mod, hash);
        if (LIKELY(atomic_load(&p->waiting) == 0)) {
                mutex_lock(&free->lock);
                if (LIKELY(free->nr != 0)) {
                        n = free_take(free);
                        done = true;
                } else {
                        done = budget_take(p, idx);
                }
                mutex_unlock(&free->lock);
                if (LIKELY(atomic_load_explicit(&p->budget, memory_order_relaxed) < 1ll << idx)) {
                        NOFAIL(pthread_cond_signal(&c->want));
                }
        }
        if (UNLIKELY(!done)) {
                n = pool_claim(mod, idx);
        }
        return n != NULL ? node_recycle(n) : NULL;
}

static void pool_unget(struct t2 *mod, taddr_t addr) {
        int              idx  = taddr_sbits(addr);
        struct freelist *free = &mod->cache.pool.free[idx];
        WITH_LOCK_VOID(--free->total, &free->lock);
        pool_grow(mod, 1ll << idx);
}

static void pool_clean(struct t2 *mod) {
        struct pool *p = &mod->cache.pool;
        mutex_lock(&p->lock);
        while (pool_convert(p)) {
                ;
        }
        mutex_unlock(&p->lock);
}

/* @avg */

static int32_t kage(const struct ewma *a, uint32_t t, int32_t max) { /* Epochs since the last update, at most max. */
        return max_32(min_32(t - a->cur, max), 0); /* Threads can disagree about the current epoch, see bolt(). */
}

static void kmod(struct ewma *a, uint32_t t, int32_t nr) {
        int32_t age = kage(a, t, 31);
        if (UNLIKELY(age > 0)) {
                a->val >>= age;
                a->cur   = t;
        }
        a->val += nr;
}

static uint64_t kavg(const struct ewma *a, uint32_t t) { /* Typical unit: quarter of nano-Kelvin (of nabi-Kelvin, technically). */
        return ((uint64_t)a->val << (63 - BOLT_EPOCH_SHIFT)) >> kage(a, t, 63);
}

static uint32_t krate(const struct ewma *a, uint32_t t) {
        return a->val >> kage(a, t, 31);
}

/* @buf */

static int val_copy(struct t2_rec *r, struct node *n, struct slot *s) { /* r := s */
        struct t2_buf *key    = s->rec.key;
        struct t2_buf *val    = s->rec.val;
        int            result = 0;
        if (UNLIKELY(s->idx < 0)) {
                return ERROR(-ERANGE);
        }
        if (UNLIKELY(r->kcb != NULL)) {
                r->kcb(key, r->arg);
        } else {
                if (LIKELY(buf_len(r->key) >= buf_len(key))) {
                        buf_copy(r->key, key);
                } else {
                        r->key->len = buf_len(key);
                        result = ERROR(-ENAMETOOLONG);
                }
        }
        if (UNLIKELY(r->vcb != NULL)) {
                r->vcb(val, r->arg);
        } else {
                if (LIKELY(buf_len(r->val) >= buf_len(val))) {
                        buf_copy(r->val, val);
                } else {
                        r->val->len = buf_len(val);
                        result = ERROR(-ENAMETOOLONG);
                }
        }
        return result;
}

static int buf_cmp(const struct t2_buf *b0, const struct t2_buf *b1) {
        return mcmp(b0->addr, b0->len, b1->addr, b1->len);
}

static void buf_copy(const struct t2_buf *dst, const struct t2_buf *src) {
        ASSERT(buf_len(dst) >= buf_len(src));
        memcpy(dst->addr, src->addr, src->len);
}

static int32_t buf_prefix(const struct t2_buf *dst, const struct t2_buf *src) {
        int32_t i;
        int32_t len = min_32(dst->len, src->len);
        for (i = 0; i < len; ++i) {
                if (((char *)dst->addr)[i] != ((char *)src->addr)[i]) {
                        break;
                }
        }
        return i;

}

static int32_t buf_len(const struct t2_buf *b) {
        return b->len;
}

static int32_t rec_len(const struct t2_rec *r) {
        return buf_len(r->key) + buf_len(r->val);
}

static int buf_alloc(struct t2_buf *dst, struct t2_buf *src) {
        int32_t len = buf_len(src);
        ASSERT(dst->addr == NULL);
        dst->len = len;
        dst->addr = mem_alloc(len);
        if (dst->addr != NULL) {
                buf_copy(dst, src);
                return 0;
        } else {
                SET0(dst);
                return ERROR(-ENOMEM);
        }
}

static void buf_free(struct t2_buf *b) {
        mem_free(b->addr);
        SET0(b);
}

/* @simple */

struct dir_element {
        int32_t koff; /* Start of the key. */
        int32_t voff; /* End of the value, and SVOFF_EXT. */
} PACKED;

/* The value of the record i starts at the entry i + 1, which has this bit if the value is external, see @data. */
enum { SVOFF_EXT = 1 << 30 };

static int32_t svoff(const struct dir_element *del) {
        return del->voff & ~SVOFF_EXT;
}

static bool sext(const struct dir_element *del) {
        return del->voff & SVOFF_EXT;
}

struct sheader { /* Simple node format. */
        struct header head;
        int32_t       dir_off;
        int32_t       nr;
};

static struct dir_element *sdir(struct sheader *sh) {
        return (void *)sh + sh->dir_off; /* Always within node. */
}

static struct dir_element *sat(struct sheader *sh, int pos) {
        return sdir(sh) + pos; /* Always within node. */
}

static bool is_in(int32_t lo, int32_t v, int32_t hi) {
        return lo <= v && v <= hi;
}

static int32_t dirsize(int32_t n) {
        return n * SOF(struct dir_element);
}

static bool scheck(struct sheader *sh, const struct t2_node_type *nt) {
        int32_t size = (int32_t)1 << nt->shift;
        int32_t dend = sh->dir_off + dirsize(sh->nr + 1);
        return  is_in(SOF(*sh), sh->dir_off, size) &&
                is_in(SOF(*sh), dend, size) &&
                FORALL(i, sh->nr + 1,
                       is_in(SOF(*sh), sat(sh, i)->koff, sh->dir_off) &&
                       is_in(dend, svoff(sat(sh, i)), size));
                FORALL(i, sh->nr,
                       sat(sh, i)->koff  < sat(sh, i + 1)->koff &&
                       svoff(sat(sh, i)) >= svoff(sat(sh, i + 1)));
}

static int32_t sdirsize(struct sheader *sh) {
        return dirsize(sh->nr + 1);
}

static int32_t sdirend(struct sheader *sh) {
        return sh->dir_off + sdirsize(sh);
}

static int32_t skeyoff(struct sheader *sh, int pos, int32_t *size) {
        struct dir_element *del = sat(sh, pos);
        *size = sat(sh, pos + 1)->koff - del->koff;
        return del->koff;
}

static void *skey(struct sheader *sh, int pos, int32_t *size) {
        return (void *)sh + skeyoff(sh, pos, size);
}

static void *sval(struct sheader *sh, int pos, int32_t *size) {
        struct dir_element *del = sat(sh, pos + 1);
        *size = svoff(sat(sh, pos)) - svoff(del);
        return (void *)sh + svoff(del);
}

static char cmpch(int cmp) {
        return cmp < 0 ? '<' : cmp == 0 ? '=' : '>';
}

static void range_print(void *orig, int32_t nsize, void *start, int32_t nob);

static int skeycmp(struct sheader *sh, int pos, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        int32_t ksize;
        int32_t koff = (skeyoff(sh, pos, &ksize) + prefix) & mask;
        __builtin_prefetch((void *)sh + koff);
        ksize = min_32((ksize - prefix) & mask, mask + 1 - koff);
        return mcmp((void *)sh + koff, ksize, key + prefix, klen - prefix);
}

static struct sheader *simple_header(const struct node *n) {
        return n->data;
}

static void buf_clip(struct t2_buf *b, uint32_t mask, void *origin) {
        int32_t off = (b->addr - origin) & mask;
        b->addr = origin + off;
        b->len  = min_32(b->len & mask, mask + 1 - off);
}

static void buf_clip_node(struct t2_buf *b, const struct node *n) {
        buf_clip(b, nsize(n) - 1, n->data);
}

static void node_counters(struct node *n, struct path *p, struct t2_rec *rec, int32_t free, int32_t nr, int l, int delta) {
        if (COUNTERS) {
                uint8_t __attribute__((unused)) lev = level(n);
                CINC(l[lev].search);
                CMOD(l[lev].nr,             nr);
                CMOD(l[lev].free,           free);
                CMOD(l[lev].modified,       !!(n->flags & DIRTY));
                DMOD(l[lev].temperature,    (float)temperature(n) / (1ull << (63 - BOLT_EPOCH_SHIFT + taddr_sbits(n->addr))));
                CMOD(l[lev].search_span,    delta);
                CMOD(l[lev].radixmap_left,  l + 1);
                CMOD(l[lev].radixmap_right, nr - l - delta);
        }
}

static bool simple_search(struct node *n, struct path *p, struct slot *out) {
        struct t2_rec  *rec   = p->rec;
        bool            found = false;
        struct sheader *sh    = simple_header(n);
        int             low   = rec_first(n) - 1; /* The rest of a split record is not searched. */
        int             l     = low;
        int32_t         nr    = simple_nr(n);
        int             delta = nr - low;
        void           *kaddr = rec->key->addr;
        int32_t         klen  = rec->key->len;
        int             cmp   = -1;
        uint32_t        mask  = nsize(n) - 1;
        int32_t         plen  = 0;
        int32_t         span;
        ASSERT((nsize(n) & mask) == 0);
        ASSERT(((uint64_t)sh & mask) == 0);
        if (UNLIKELY(nr == 0)) {
                goto here;
        } else if (LIKELY(n->radix != NULL && n->radix->prefix.len != -1)) {
                int16_t ch;
                plen = n->radix->prefix.len;
                cmp = memcmp(n->radix->prefix.addr, kaddr, min_32(plen, klen)) ?: klen < plen ? +1 : 0;
                if (UNLIKELY(cmp != 0)) {
                        l = cmp > 0 ? low : nr - 1;
                        goto here;
                }
                ch = LIKELY(klen > plen) ? ((uint8_t *)kaddr)[plen] : -1;
                l     = n->radix->idx[ch].l;
                delta = n->radix->idx[ch].delta;
                if (UNLIKELY(l <= low)) {
                        goto here;
                }
                cmp = skeycmp(sh, l, plen, kaddr, klen, mask);
                if (cmp > 0) {
                        l--;
                } else if (cmp == 0) {
                        found = true;
                        goto here;
                }
                l = max_32(min_32(nr - 1, l), low);
                delta = min_32(delta, nr - l);
        }
        node_counters(n, p, &out->rec, simple_free(n), nr, l, delta);
        span = 1 << ilog2(delta);
        if (span != delta && skeycmp(sh, l + span, plen, kaddr, klen, mask) <= 0) {
                l += delta - span;
        }
#define RANGE(x, prefetchp)                                                  \
        case 1 << (x):                                                       \
                span >>= 1;                                                  \
                if (prefetchp) {                                             \
                        __builtin_prefetch(sat(sh, l + span + (span >> 1))); \
                        __builtin_prefetch(sat(sh, l + span - (span >> 1))); \
                }                                                            \
                cmp = skeycmp(sh, l + span, plen, kaddr, klen, mask);        \
                if (cmp <= 0) {                                              \
                        l += span;                                           \
                        if (cmp == 0) {                                      \
                                found = true;                                \
                                goto here;                                   \
                        }                                                    \
                }                                                            \
                __attribute__((fallthrough));
        switch (span) {
        default:
                IMMANENTISE("Impossible span: %i.", span);
                RANGE(16,  true)
                RANGE(15,  true)
                RANGE(14,  true)
                RANGE(13,  true)
                RANGE(12,  true)
                RANGE(11,  true)
                RANGE(10,  true)
                RANGE( 9,  true)
                RANGE( 8,  true)
                RANGE( 7,  true)
                RANGE( 6,  true)
                RANGE( 5,  true)
                RANGE( 4, false)
                RANGE( 3, false)
                RANGE( 2, false)
                RANGE( 1, false)
        case 1:
                ;
        }
#undef RANGE
 here:
        out->idx = l;
        if (0 <= l && l < sh->nr) {
                struct t2_buf *key = out->rec.key;
                struct t2_buf *val = out->rec.val;
                key->addr = skey(sh, l, &key->len);
                buf_clip(key, mask, sh);
                val->addr = sval(sh, l, &val->len);
                out->ext  = sext(sat(sh, l + 1));
                buf_clip(val, mask, sh);
        }
        return found;
}

static taddr_t internal_addr(const struct slot *s) {
        taddr_t addr = 0;
        buf_clip_node(s->rec.key, s->node);
        buf_clip_node(s->rec.val, s->node);
        s->rec.val->len = min_32(s->rec.val->len, sizeof addr);
        ASSERT(s->rec.val->len >= 0);
        memcpy(&addr, s->rec.val->addr, s->rec.val->len);
        return taddr_is_valid(addr) ? addr : 0;
}

static taddr_t child_search(struct node *n, struct path *p, int32_t *pos) {
        SLOT_DEFINE(s, n);
        COUNTERS_ASSERT(CVAL(rcu) > 0);
        SET0(s.rec.key);
        SET0(s.rec.val);
        if (UNLIKELY(nr(n) == 0)) { /* Concurrent modification. */
                *pos = 0;
                return 0;
        }
        (void)NCALL(n, search(n, p, &s));
        if (s.idx < 0) {
                s.idx = 0;
                NCALL(n, get_nolock(&s));
        }
        *pos = s.idx;
        return internal_addr(&s);
}

static taddr_t child_get(const struct node *n, int32_t pos) { /* Also without a lock: neighbour() runs before locking. */
        if (LIKELY(0 <= pos && pos < NCALL(n, nr_nolock(n)) && !is_leaf(n))) {
                SLOT_DEFINE(s, (struct node *)n);
                s.idx = pos;
                NCALL(n, get_nolock(&s));
                return internal_addr(&s);
        } else {
                return 0; /* Concurrent modification. */
        }
}

static struct node *internal_child(struct path *p, const struct node *n, int32_t pos, bool peekp) { /* NULL: not cached. */
        taddr_t      addr = child_get(n, pos);
        struct node *child;
        if (UNLIKELY(addr == 0)) {
                return EPTR(-ESTALE);
        }
        child = look(n->mod, addr);
        if (UNLIKELY(child == NULL && !peekp)) {
                plan_leave(p, true);
                child = tryget(n->mod, addr);
                if (UNLIKELY(plan_enter(p) != 0)) {
                        if (EISOK(child)) {
                                put(child);
                        }
                        child = EPTR(-ESTALE);
                }
        }
        return child;
}

static int32_t utmost_nolock(const struct node *n, enum dir d) {
        return d == LEFT ? 0 : NCALL(n, nr_nolock(n)) - 1;
}

static struct node *internal_child_nolock(const struct node *n, int32_t pos) { /* Under RCU, see neighbour(). */
        taddr_t addr = child_get(n, pos);
        if (LIKELY(addr != 0)) { /* Not referenced: valid under RCU, see path_fini(). */
                struct node *child = peek(n->mod, addr);
                return child != NULL && rcu_dereference(child->ntype) != NULL ? child : EPTR(-EAGAIN);
        } else {
                return EPTR(-ESTALE); /* Concurrent modification. */
        }
}

static int leaf_search(struct node *n, struct path *p, struct slot *s) {
        bool found;
        found = NCALL(n, search(n, p, s));
        buf_clip_node(s->rec.key, n);
        buf_clip_node(s->rec.val, n);
        return found;
}

static int32_t sfreekey(struct node *n) {
        struct sheader *sh  = simple_header(n);
        return sh->dir_off - sat(sh, sh->nr)->koff;
}

static int32_t sfreeval(struct node *n) {
        struct sheader *sh  = simple_header(n);
        return svoff(sat(sh, sh->nr)) - sdirend(sh);
}

static int32_t simple_free(const struct node *n) {
        struct sheader     *sh  = simple_header(n);
        struct dir_element *end = sat(sh, sh->nr);
        return svoff(end) - end->koff - sdirsize(sh);
}

static void ext_merge(struct ext *ext, int32_t start, int32_t end) {
        if (TRANSACTIONS) {
                ext->start = min_32(ext->start, start);
                ext->end   = max_32(ext->end,   end);
        }
}

static void cap_print(const struct cap *cap) {
        for (int i = 0; i < ARRAY_SIZE(cap->ext); ++i) {
                printf("[%4i: %4i ... %4i] ", cap->ext[i].end - cap->ext[i].start, cap->ext[i].start, cap->ext[i].end);
        }
        puts("");
}

static void move(void *sh, int32_t start, int32_t end, int delta) {
        ASSERT(start <= end);
        memmove(sh + start + delta, sh + start, end - start);
        CADD(l[((struct sheader *)sh)->head.level].moves, end - start);
}

static void sdirmove(struct sheader *sh, int32_t nsize, int32_t knob, int32_t vnob, int32_t nr, struct cap *cap) {
        int32_t dir_off = (knob * (nsize - SOF(*sh))) / (knob + vnob) -
                dirsize(nr + 1) / 2 + SOF(*sh);
        int32_t delta;
        dir_off = min_32(max_32(dir_off, knob + SOF(*sh)),
                         nsize - vnob - dirsize(nr + 1));
        ASSERT(knob + SOF(*sh) <= dir_off);
        ASSERT(dir_off + dirsize(nr + 1) + vnob <= nsize);
        delta = dir_off - sh->dir_off;
        move(sh, sh->dir_off, sdirend(sh), delta);
        ext_merge(&cap->ext[DIR], sh->dir_off + delta, sdirend(sh) + delta);
        sh->dir_off = dir_off;
}

static int simple_can_insert(const struct slot *s) {
        return simple_free(s->node) >= rec_len(&s->rec) + SOF(struct dir_element);
}

static bool simple_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add) {
        return simple_free(n) >= add->klen + add->vlen - del->klen - del->vlen + (add->nr - del->nr) * SOF(struct dir_element);
}

static int32_t simple_used(const struct node *n) {
        struct sheader     *sh  = simple_header(n);
        struct dir_element *beg = sat(sh, 0);
        struct dir_element *end = sat(sh, sh->nr);
        return end->koff - beg->koff + svoff(beg) - svoff(end);
}

static bool simple_can_merge(const struct node *n0, const struct node *n1) {
        return simple_free(n0) >= simple_used(n1) + dirsize(simple_nr(n1));
}

static void simple_fini(struct node *n) {
        SET0(simple_header(n));
}

static void update_utmost(struct node *n, int32_t nr, int32_t idx) {
        if (LIKELY(n->radix != NULL)) {
                n->radix->utmost |= (idx <= (is_leaf(n) ? rec_first(n) : 1) || idx >= nr - 1); /* See radixmap_update(). */
        }
}

static int simple_insert(struct slot *s, struct cap *cap) {
        struct t2_buf       buf;
        struct sheader     *sh   = simple_header(s->node);
        struct dir_element *end  = sat(sh, sh->nr);
        struct dir_element *piv;
        int32_t             klen = buf_len(s->rec.key);
        int32_t             vlen = buf_len(s->rec.val);
        ASSERT(s->idx <= sh->nr);
        EXPENSIVE_ASSERT(scheck(sh, s->node->ntype));
        CINC(l[sh->head.level].insert);
        if (simple_free(s->node) < klen + vlen + SOF(struct dir_element)) {
                CINC(l[sh->head.level].nospc);
                return -ENOSPC;
        }
        if (sfreekey(s->node) < klen || sfreeval(s->node) < vlen + SOF(*end)) {
                struct dir_element *beg = sat(sh, 0);
                sdirmove(sh, svoff(beg), end->koff - beg->koff + klen,
                         svoff(beg) - svoff(end) + vlen, sh->nr + 1, cap);
                end = sat(sh, sh->nr);
                CINC(l[sh->head.level].dirmove);
        }
        piv = sat(sh, s->idx);
        move(sh, piv->koff, end->koff, +klen);
        move(sh, svoff(end), svoff(piv), -vlen);
        ext_merge(&cap->ext[KEY], piv->koff, end->koff + klen); /* Captures buf_copy() below. */
        ext_merge(&cap->ext[VAL], svoff(end) - vlen, svoff(piv));
        for (int32_t i = ++sh->nr; i > s->idx; --i) {
                struct dir_element *prev = sat(sh, i - 1);
                __builtin_prefetch(prev - 1);
                *sat(sh, i) = (struct dir_element){
                        .koff = prev->koff + klen,
                        .voff = prev->voff - vlen
                };
        }
        sat(sh, s->idx + 1)->voff = svoff(sat(sh, s->idx + 1)) | (s->ext ? SVOFF_EXT : 0);
        ext_merge(&cap->ext[DIR], sh->dir_off + (s->idx + 1) * sizeof *piv,
                  sh->dir_off + (sh->nr + 1) * sizeof *piv);
        buf.addr = skey(sh, s->idx, &buf.len);
        ASSERT(buf.len == klen);
        buf_copy(&buf, s->rec.key);
        buf.addr = sval(sh, s->idx, &buf.len);
        ASSERT(buf.len == vlen);
        buf_copy(&buf, s->rec.val);
        EXPENSIVE_ASSERT(scheck(sh, s->node->ntype));
        update_utmost(s->node, simple_nr(s->node), s->idx);
        if (TRANSACTIONS) {
                cap->ext[HDR].start = 0;
                cap->ext[HDR].end = sizeof *sh;
        }
        return 0;
}

static void simple_delete(struct slot *s, struct cap *cap) {
        struct sheader     *sh   = simple_header(s->node);
        struct dir_element *end  = sat(sh, sh->nr);
        struct dir_element *piv  = sat(sh, s->idx);
        struct dir_element *inn  = sat(sh, s->idx + 1);
        int32_t             klen = inn->koff - piv->koff;
        int32_t             vlen = svoff(piv) - svoff(inn);
        int32_t             keep = piv->voff; /* The flag of the previous record. */
        ASSERT(s->idx < sh->nr);
        EXPENSIVE_ASSERT(scheck(sh, s->node->ntype));
        CINC(l[sh->head.level].delete);
        move(sh, inn->koff, end->koff, -klen);
        move(sh, svoff(end), svoff(inn), +vlen);
        ext_merge(&cap->ext[KEY], inn->koff - klen, end->koff - klen);
        ext_merge(&cap->ext[VAL], svoff(end) + vlen, svoff(inn) + vlen);
        for (int32_t i = s->idx; i < sh->nr; ++i) {
                struct dir_element *next = sat(sh, i + 1);
                *sat(sh, i) = (struct dir_element){
                        .koff = next->koff - klen,
                        .voff = next->voff + vlen
                };
        }
        piv->voff = keep;
        ext_merge(&cap->ext[DIR], sh->dir_off + s->idx * sizeof *piv,
                  sh->dir_off + sh->nr * sizeof *piv);
        --sh->nr;
        EXPENSIVE_ASSERT(scheck(sh, s->node->ntype));
        update_utmost(s->node, simple_nr(s->node), s->idx);
        if (TRANSACTIONS) {
                cap->ext[HDR].start = 0;
                cap->ext[HDR].end = sizeof *sh;
        }
}

static void simple_get(struct slot *s) {
        struct sheader *sh = simple_header(s->node);
        s->rec.key->addr = skey(sh, s->idx, &s->rec.key->len);
        s->rec.val->addr = sval(sh, s->idx, &s->rec.val->len);
        s->ext = sext(sat(sh, s->idx + 1));
        CINC(l[sh->head.level].recget);
}

static int simple_make(struct node *n, struct cap *cap) {
        int32_t         size = nsize(n);
        struct sheader *sh   = simple_header(n);
        sh->dir_off = SOF(*sh) + (size - SOF(*sh)) / 2;
        sh->nr      = 0;
        *sat(sh, 0) = (struct dir_element){ .koff = SOF(*sh), .voff = size };
        CINC(l[sh->head.level].make);
        if (TRANSACTIONS) {
                cap->ext[HDR].start = 0;
                cap->ext[HDR].end = sizeof *sh;
                cap->ext[DIR].start = sh->dir_off;
                cap->ext[DIR].end = sh->dir_off + sizeof *sat(sh, 0);
        }
        return 0;
}

static int simple_load(struct node *n, const struct t2_node_type *nt) {
        return 0;
}

static bool simple_check(struct node *n) {
        return ncheck(n);
}

static int32_t simple_nr(const struct node *n) {
        return simple_header(n)->nr;
}

static int32_t simple_dir_nolock(const struct node *n, int32_t *off) { /* Directory entries within the node. */
        *off = READ_ONCE(simple_header(n)->dir_off) & (nsize(n) - 1);
        return max_32((nsize(n) - *off) / (int32_t)SOF(struct dir_element) - 1, 0); /* sat(pos + 1) is read too. */
}

static int32_t simple_nr_nolock(const struct node *n) {
        int32_t off;
        return min_32(READ_ONCE(simple_header(n)->nr), simple_dir_nolock(n, &off));
}

static void simple_get_nolock(struct slot *s) { /* As at the end of simple_search(). */
        struct node        *n    = s->node;
        uint32_t            mask = nsize(n) - 1;
        int32_t             off;
        int32_t             max  = simple_dir_nolock(n, &off);
        int32_t             pos  = min_32(max_32(s->idx, 0), max - 1);
        struct dir_element *d    = n->data + off;
        if (LIKELY(pos >= 0)) {
                s->rec.key->addr = n->data + (d[pos].koff & mask);
                s->rec.key->len  = d[pos + 1].koff - d[pos].koff;
                s->rec.val->addr = n->data + (d[pos + 1].voff & mask);
                s->rec.val->len  = svoff(&d[pos]) - svoff(&d[pos + 1]);
                s->ext = sext(&d[pos + 1]);
        } else {
                s->ext = false;
                *s->rec.key = *s->rec.val = (struct t2_buf) { .addr = n->data };
        }
        buf_clip(s->rec.key, mask, n->data);
        buf_clip(s->rec.val, mask, n->data);
}

static void range_print(void *orig, int32_t nsize, void *start, int32_t nob) {
        static const char hexdigit[] = "0123456789abcdef";
        int32_t off = (int32_t)(start - orig);
        printf("[%4u .. %4u : ", off, off + nob);
        if (is_in(0, off, nsize) &&
            is_in(0, off + nob, nsize)) {
                for (int32_t i = 0; i < nob; ++i) {
                        int ch = ((char *)orig)[off + i];
                        printf("%c%c ", hexdigit[(ch >> 4) & 0xf], hexdigit[ch & 0xf]);
                }
        } else {
                printf("out of range");
        }
        printf("]");
}

static void header_print(struct node *n) {
        struct header *h = nheader(n);
        printf("addr: %"PRIx64" tree: %"PRIx32" level: %u ntype: %u nr: %u size: %u (%p) ref: %i flags: %"PRIx16
               " lsn: %"PRId64" ... %"PRId64" seq: %"PRId64"\n",
               n->addr, h->treeid, h->level, h->ntype, nr(n), nsize(n), n, n->ref, n->flags,
               n->lsn_lo, n->lsn_hi, n->seq);
}

static void simple_print(struct node *n) {
        int32_t         size = nsize(n);
        struct sheader *sh   = simple_header(n);
        if (n == NULL) {
                printf("nil node");
        }
        header_print(n);
        printf("    dir_off: %u dir_end: %u\n", sh->dir_off, sdirend(sh));
        for (int32_t i = 0; i <= sh->nr; ++i) {
                struct dir_element *del = sat(sh, i);
                printf("        %4u %4u %4u: ", i, del->koff, svoff(del));
                if (i < sh->nr) {
                        int32_t kvsize;
                        void   *addr = skey(sh, i, &kvsize);
                        range_print(sh, size, addr, kvsize);
                        printf(" ");
                        addr = sval(sh, i, &kvsize);
                        range_print(sh, size, addr, kvsize);
                        if (!is_leaf(n)) {
                                printf("    (%p)", peek(n->mod, child_get(n, i)));
                        }
                }
                printf("\n");
        }
}

static void nprint(struct node *n) {
        int32_t size = nsize(n);
        SLOT_DEFINE(s, n);
        header_print(n);
        for (int32_t i = 0; i < nr(n); ++i) {
                rec_get(&s, i);
                printf("        %4u %4lu %4lu: ", i, s.rec.key->addr - n->data, s.rec.val->addr - n->data);
                range_print(n->data, size, s.rec.key->addr, s.rec.key->len);
                printf(" ");
                range_print(n->data, size, s.rec.val->addr, s.rec.val->len);
                if (!is_leaf(n)) {
                        printf("    (%p)", peek(n->mod, child_get(n, i)));
                }
                printf("\n");
        }
}


static void buf_print(const struct t2_buf *b) {
        if (b != NULL) {
                range_print(b->addr, b->len, b->addr, b->len);
        } else {
                printf("[nil]");
        }
}

static void rec_print(const struct t2_rec *r) {
        printf("key: ");
        buf_print(r->key);
        printf(" val: ");
        buf_print(r->val);
}

static int shift_one(struct page *dp, struct page *sp, enum dir dir) {
        struct node  *d   = dp->node;
        struct node  *s   = sp->node;
        struct t2_buf key = {};
        struct t2_buf val = {};
        struct slot   dst = { .node = d, .rec = { .key = &key, .val = &val } };
        struct slot   src = { .node = s, .rec = { .key = &key, .val = &val } };
        ASSERT(nr(s) > 0);
        rec_get(&src, utmost(s, dir));
        dst.ext = src.ext;
        dst.idx = dir == LEFT ? nr(d) : 0;
        NINC(d, shift_one);
        return NCALL(d, insert(&dst, &dp->cap)) ?: (NCALL(s, delete(&src, &sp->cap)), 0);
}

static int shift(struct page *dst, struct page *src, const struct slot *point, enum dir dir) {
        struct node *d = dst->node;
        struct node *s = src->node;
        int result = 0;
        ASSERT(dir == LEFT || dir == RIGHT);
        ASSERT(point->idx >= 0 && point->idx <= nr(s));
        ASSERT(NCALL(d, free(d)) > NCALL(s, free(s)));
        ASSERT(rec_len(&point->rec) < rec_max(ilog2(min_32(nsize(d), nsize(s)))));
        NINC(d, shift);
        while (LIKELY(result == 0)) {
                SLOT_DEFINE(slot, s);
                rec_get(&slot, utmost(s, dir));
                if (NCALL(d, free(d)) - NCALL(s, free(s)) > rec_len(&slot.rec)) {
                        result = shift_one(dst, src, dir);
                } else {
                        break;
                }
        }
        ASSERT(can_insert(point->idx <= nr(s) ? s : d, &point->rec));
        return result;
}

static int merge(struct page *dst, struct page *src, enum dir dir) {
        int result = 0;
        while (LIKELY(result == 0) && nr(src->node) > 0) {
                result = shift_one(dst, src, dir);
        }
        NINC(dst->node, merge);
        return result;
}

static struct node_type_ops simple_ops = {
        .insert     = &simple_insert,
        .delete     = &simple_delete,
        .get        = &simple_get,
        .load       = &simple_load,
        .check      = &simple_check,
        .make       = &simple_make,
        .print      = &simple_print,
        .fini       = &simple_fini,
        .search     = &simple_search,
        .can_merge  = &simple_can_merge,
        .can_insert = &simple_can_insert,
        .can_fit    = &simple_can_fit,
        .nr         = &simple_nr,
        .free       = &simple_free,
        .nr_nolock  = &simple_nr_nolock,
        .get_nolock = &simple_get_nolock,
        .inline_max = INT32_MAX /* Limited only by the size of the record. */
};

/* @lazy */

enum {
        LREC_FREE = -1,
        LREC_EXT  = 1 << 14, /* Set in lrec.vlen of a live record with an external value, see @data. */
        LREC_MAX  = LREC_EXT - 1
};

struct lheader {
        struct header head;
        int32_t       nr;
};

struct lrec {
        int16_t vlen;
        int16_t klen;
};

struct piece {
        int32_t off;
        int16_t len;
        bool    ext; /* For a value. */
};

struct collect {
        void        *orig; /* To avoid using non-standard qsort_r(). */
        struct piece key;
        struct piece val;
};

struct ldir {
        int32_t       nr;
        int32_t       cap;
        int32_t       free;
        int32_t       vend;
        int32_t       kend;
        struct piece *val;
        struct piece  key[0];
};

static int32_t lvlen(struct lrec *rec) {
        return rec->vlen >= 0 ? rec->vlen & LREC_MAX : LREC_FREE - rec->vlen;
}

static struct lrec lrec(int32_t klen, int32_t vlen, bool ext) {
        ASSERT(vlen <= LREC_MAX);
        return (struct lrec) { .klen = klen, .vlen = vlen | (ext ? LREC_EXT : 0) };
}

static struct lrec *lnext(struct lrec *rec) {
        return (void *)(rec + 1) + lvlen(rec);
}

enum {
        CAP_MIN = 16,
        HSIZE   = SOF(struct lheader),
        RSIZE   = SOF(struct lrec)
};

static struct lheader *lheader(struct node *n) {
        return n->data;
}

static int32_t lnr(const struct node *n) {
        return lheader((void *)n)->nr;
}

static bool lazy_invariant(const struct node *n) {
        struct ldir *d   = n->typedata;
        int32_t size     = nsize(n);
        int32_t vcur     = HSIZE;
        int32_t kcur     = size;
        int32_t nr       = 0;
        if (d->nr > d->cap) {
                return false;
        }
        for (int32_t i = 0; i < lnr(n); ++i) {
                struct lrec *rec = n->data + vcur;
                vcur += RSIZE;
                kcur -= rec->klen;
                if (!(HSIZE <= vcur && vcur <= kcur && kcur <= size)) {
                        printf("Order at %i.\n", i);
                        return false;
                }
                if (rec->vlen >= 0) {
                        if (!EXISTS(j, d->nr, d->key[j].off == kcur && d->val[j].off == vcur &&
                                    d->val[j].len == lvlen(rec) && d->val[j].ext == !!(rec->vlen & LREC_EXT) &&
                                    d->key[j].len == rec->klen)) {
                                printf("Match at %i.\n", i);
                                return false;
                        }
                        ++nr;
                }
                vcur += lvlen(rec);
        }
        return d->nr == nr && d->vend == vcur && d->kend == kcur;
}

/* Heapsort implementation. */

static int lcmp(void *orig, const struct collect *c0, const struct collect *c1) {
        return mcmp(orig + c0->key.off, c0->key.len, orig + c1->key.off, c1->key.len);
}

static int lqcmp(const void *a0, const void *a1) {
        const struct collect *c0 = a0;
        const struct collect *c1 = a1;
        return lcmp(c0->orig, c0, c1);
}

static void lswap(struct collect *tweedledum, struct collect *tweedledee) {
        struct collect tmp = *tweedledum;
        *tweedledum = *tweedledee;
        *tweedledee = tmp;
}

static void heapify(void *orig, struct collect *coll, int32_t n, int32_t idx) {
        int32_t max   = idx;
        int32_t left  = 2 * idx + 1;
        int32_t right = 2 * idx + 2;

        if (left < n && lcmp(orig, &coll[left], &coll[max]) > 0) {
                max = left;
        }
        if (right < n && lcmp(orig, &coll[right], &coll[max]) > 0) {
                max = right;
        }
        if (max != idx) {
                lswap(&coll[max], &coll[idx]);
                heapify(orig, coll, n, max);
        }
}

static void heap_sort(void *orig, struct collect *coll, int32_t n) {
        for (int32_t i = n / 2 - 1; i >= 0; i--) {
                heapify(orig, coll, n, i);
        }
        for (int32_t i = n - 1; i > 0; i--) {
                lswap(&coll[0], &coll[i]);
                heapify(orig, coll, i, 0);
        }
}

enum { USE_HEAPSORT = false };

static int lazy_parse(struct node *n, const struct t2_node_type *nt) {
        int32_t         size = 1 << nt->shift;
        int32_t         free = size - HSIZE;
        int32_t         nr   = lnr(n);
        struct lrec    *rec;
        struct collect *set;
        struct ldir    *dir;
        struct piece   *val;
        int32_t         cap;
        int             result;
        ASSERT(free >= 0);
        cap = max_32(CAP_MIN, nr + nr / 2); /* TODO: Take free into account? */
        dir = mem_alloc(sizeof *dir + cap * sizeof dir->key[0]);
        val = mem_alloc(sizeof val[0] * cap);
        set = mem_alloc(sizeof set[0] * nr);
        if (dir != NULL && val != NULL && set != NULL) {
                int32_t i;
                int32_t here = 0;
                int32_t kcur = size;
                int32_t vcur = HSIZE;
                for (rec = (void *)(lheader(n) + 1), i = 0; i < nr; rec = lnext(rec), ++i) {
                        kcur -= rec->klen;
                        vcur += RSIZE;
                        if (rec->vlen >= 0) {
                                set[here++] = (struct collect){
                                        .orig = n->data,
                                        .val  = { .len = lvlen(rec), .off = vcur, .ext = rec->vlen & LREC_EXT },
                                        .key  = { .len = rec->klen, .off = kcur }
                                };
                                free -= RSIZE + lvlen(rec) + rec->klen;
                        }
                        vcur += lvlen(rec);
                }
                if (USE_HEAPSORT) {
                        heap_sort(n->data, set, here);
                } else {
                        qsort(set, here, sizeof set[0], &lqcmp);
                }
                EXPENSIVE_ASSERT(here > 0 ? FORALL(i, here - 1, lcmp(n->data, &set[i], &set[i + 1]) < 0) : true);
                dir->cap  = cap;
                dir->nr   = here;
                dir->free = free;
                dir->val  = val;
                dir->vend = vcur;
                dir->kend = kcur;
                for (i = 0; i < here; ++i) {
                        dir->key[i] = set[i].key;
                        dir->val[i] = set[i].val;
                }
                n->typedata = dir;
                mem_free(set);
                result = 0;
        } else {
                mem_free(dir);
                mem_free(val);
                mem_free(set);
                result = ERROR(-ENOMEM);
        }
        return result;
}

static void lmove(void *start, void *end, int32_t shift) {
        memmove(start + shift, start, end - start); /* TODO: Update 'moves' counters. */
}

static int lazy_grow(struct node *n, int32_t idx) {
        struct ldir  *d   = n->typedata;
        int32_t       cap = max_32(CAP_MIN, d->cap + d->cap / 2);
        struct ldir  *dir = mem_alloc(sizeof *dir + cap * sizeof dir->key[0]);
        struct piece *val = mem_alloc(sizeof val[0] * cap);
        ASSERT(lazy_invariant(n));
        if (dir != NULL && val != NULL) {
                *dir = *d;
                dir->cap = cap;
                dir->val = val;
                memmove(dir->key, d->key, idx * sizeof d->key[0]);
                memmove(dir->val, d->val, idx * sizeof d->val[0]);
                memmove(&dir->key[idx + 1], &d->key[idx], (d->nr - idx) * sizeof d->key[0]);
                memmove(&dir->val[idx + 1], &d->val[idx], (d->nr - idx) * sizeof d->val[0]);
                mem_free(d);
                n->typedata = dir;
                ++dir->nr;
                return 0;
        } else {
                urcu_memb_synchronize_rcu();
                mem_free(dir);
                mem_free(val);
                return ERROR(-ENOMEM);
        }
}

static int lazy_compact(struct node *n, struct cap *cap) {
        int32_t      size    = nsize(n);
        struct ldir *d       = n->typedata;
        void        *scratch = compact_area(n);
        int32_t      vcur    = HSIZE;
        int32_t      kcur    = size;
        ASSERT(lazy_invariant(n));
        NINC(n, compact);
        if (scratch != NULL) {
                for (int32_t i = 0; i < d->nr; ++i) {
                        *(struct lrec *)(scratch + vcur) = lrec(d->key[i].len, d->val[i].len, d->val[i].ext);
                        kcur -= d->key[i].len;
                        vcur += RSIZE;
                        memcpy(scratch + vcur, n->data + d->val[i].off, d->val[i].len);
                        memcpy(scratch + kcur, n->data + d->key[i].off, d->key[i].len);
                        d->val[i].off = vcur;
                        d->key[i].off = kcur;
                        vcur += d->val[i].len;
                }
                memcpy(n->data + HSIZE, scratch + HSIZE, vcur - HSIZE);
                memcpy(n->data + kcur, scratch + kcur, size - kcur);
                d->vend = vcur;
                d->kend = kcur;
                ext_merge(&cap->ext[KEY], kcur, size);
                lheader(n)->nr = d->nr;
                ext_merge(&cap->ext[HDR], offsetof(struct lheader, nr), vcur);
                ASSERT(lazy_invariant(n));
                return 0;
        } else {
                return ERROR(-ENOMEM);
        }
}

static int lazy_insert(struct slot *s, struct cap *cap) {
        int          idx  = s->idx;
        struct node *n    = s->node;
        struct ldir *d    = n->typedata;
        int32_t      klen = buf_len(s->rec.key);
        int32_t      vlen = buf_len(s->rec.val);
        int16_t      incr = klen + vlen + RSIZE;
        int32_t      kend;
        int32_t      vend;
        int          result;
        ASSERT(idx <= d->nr);
        ASSERT(lazy_invariant(n));
        NINC(n, insert);
        if (d->free < incr) {
                NINC(n, nospc);
                return -ENOSPC;
        }
        if (d->kend - d->vend < incr) {
                result = lazy_compact(n, cap);
                if (UNLIKELY(result != 0)) {
                        return ERROR(result);
                }
        }
        ASSERT(d->kend - d->vend >= incr);
        if (d->nr == d->cap) {
                result = lazy_grow(n, idx);
                if (UNLIKELY(result != 0)) {
                        return ERROR(result);
                }
                d = n->typedata;
        } else {
                memmove(&d->key[idx + 1], &d->key[idx], (d->nr - idx) * sizeof d->key[0]);
                memmove(&d->val[idx + 1], &d->val[idx], (d->nr - idx) * sizeof d->val[0]);
                ++d->nr;
        }
        kend = d->kend - klen;
        *(struct lrec *)(n->data + d->vend) = lrec(klen, vlen, s->ext);
        vend = d->vend + RSIZE;
        d->key[idx] = (struct piece){ .off = kend, .len = klen };
        d->val[idx] = (struct piece){ .off = vend, .len = vlen, .ext = s->ext };
        memcpy(n->data + kend, s->rec.key->addr, klen);
        memcpy(n->data + vend, s->rec.val->addr, vlen);
        ext_merge(&cap->ext[VAL], d->vend, vend + vlen);
        ext_merge(&cap->ext[KEY], kend, d->kend);
        d->vend = vend + vlen;
        d->kend = kend;
        d->free -= incr;
        ++lheader(n)->nr;
        ext_merge(&cap->ext[HDR], offsetof(struct lheader, nr), HSIZE);
        update_utmost(n, d->nr, idx);
        ASSERT(lazy_invariant(n));
        return 0;
}

static void lazy_delete(struct slot *s, struct cap *cap) {
        int          idx = s->idx;
        struct node *n   = s->node;
        struct ldir *d   = n->typedata;
        struct lrec *rec = n->data + d->val[idx].off - RSIZE;
        ASSERT(s->idx < d->nr);
        ASSERT(lazy_invariant(n));
        NINC(n, delete);
        d->free += d->val[idx].len + d->key[idx].len + RSIZE;
        rec->vlen = LREC_FREE - d->val[idx].len;
        ext_merge(&cap->ext[VAL], (void *)rec - n->data, (void *)rec - n->data + sizeof rec->vlen);
        if (false && d->key[idx].off == d->kend) {
                d->kend += d->key[idx].len;
                d->vend -= d->val[idx].len + RSIZE;
                --lheader(n)->nr;
                ext_merge(&cap->ext[HDR], offsetof(struct lheader, nr), HSIZE);
                NINC(n, reclaim);
        }
        memmove(&d->key[idx], &d->key[idx + 1], (d->nr - idx - 1) * sizeof d->key[0]);
        memmove(&d->val[idx], &d->val[idx + 1], (d->nr - idx - 1) * sizeof d->val[0]);
        --d->nr;
        update_utmost(n, d->nr, idx);
        ASSERT(lazy_invariant(n));
}

#define LDIR(n) ((struct ldir *)rcu_dereference(n->typedata))

static void lazy_get(struct slot *s) {
        struct node *n   = s->node;
        int          idx = s->idx;
        struct ldir *d;
        rcu_lock();
        d = LDIR(n);
        s->rec.key->addr = n->data + d->key[idx].off;
        s->rec.key->len  = d->key[idx].len;
        s->rec.val->addr = n->data + d->val[idx].off;
        s->rec.val->len  = d->val[idx].len;
        s->ext = d->val[idx].ext;
        rcu_unlock();
        NINC(n, recget);
}

static int32_t lazy_nr_nolock(const struct node *n) { /* Under RCU, see lazy_search(). */
        struct ldir *d = LDIR(n);
        return d != NULL ? min_32(READ_ONCE(d->nr), READ_ONCE(d->cap)) : 0;
}

static void lazy_get_nolock(struct slot *s) { /* Under RCU, as at the end of lazy_search(). */
        struct node *n    = s->node;
        uint32_t     mask = nsize(n) - 1;
        struct ldir *d    = LDIR(n);
        int32_t      idx  = s->idx;
        if (LIKELY(d != NULL && 0 <= idx && idx < min_32(READ_ONCE(d->nr), READ_ONCE(d->cap)))) {
                s->rec.key->addr = n->data + d->key[idx].off;
                s->rec.key->len  = d->key[idx].len;
                s->rec.val->addr = n->data + d->val[idx].off;
                s->rec.val->len  = d->val[idx].len;
                s->ext = d->val[idx].ext;
        } else {
                s->ext = false;
                *s->rec.key = *s->rec.val = (struct t2_buf) { .addr = n->data };
        }
        buf_clip(s->rec.key, mask, n->data);
        buf_clip(s->rec.val, mask, n->data);
}

static int lazy_load(struct node *n, const struct t2_node_type *nt) {
        return LIKELY(n->typedata == NULL) ? lazy_parse(n, nt) : 0;
}

static bool lazy_check(struct node *n) {
        return ncheck(n);
}

static int lazy_make(struct node *n, struct cap *cap) {
        lheader(n)->nr = 0;
        if (TRANSACTIONS) {
                cap->ext[HDR].start = 0;
                cap->ext[HDR].end = HSIZE;
        }
        int result = lazy_parse(n, n->ntype);
        ASSERT(result != 0 || lazy_invariant(n));
        NINC(n, make);
        return result;
}

static void lazy_print(struct node *n) {
        int32_t         size = nsize(n);
        struct ldir    *d    = n->typedata;
        int32_t         i;
        struct lrec    *rec;
        int32_t         vcur;
        int32_t         kcur;
        header_print(n);
        printf("    vend: %u kend: %u free: %u cap: %u\n", d->vend, d->kend, d->free, d->cap);
        vcur = HSIZE;
        kcur = size;
        for (rec = (void *)(lheader(n) + 1), i = 0; i < lnr(n); rec = lnext(rec), ++i) {
                kcur -= rec->klen;
                printf("        %4d %4d %4d: ", i, vcur, kcur);
                if (rec->vlen >= 0) {
                        printf("[%4d %4d] ", rec->klen, lvlen(rec));
                        range_print(n->data, size, n->data + kcur, rec->klen);
                        printf(" ");
                        range_print(n->data, size, n->data + RSIZE + vcur, lvlen(rec));
                } else {
                        printf("[%4d %4d] FREE", lvlen(rec), rec->klen);
                }
                printf("\n");
                vcur += RSIZE + lvlen(rec);
        }
}

static void lazy_fini(struct node *n) {
        struct ldir *d = n->typedata;
        SET0(lheader(n));
        if (d != NULL) {
                n->typedata = NULL;
                mem_free(d->val);
                mem_free(d);
        }
}

static int lkeycmp(struct node *n, struct ldir *d, int32_t idx, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        int32_t koff  = (d->key[idx].off + prefix) & mask;
        int16_t ksize = min_32((d->key[idx].len - prefix) & mask, mask + 1 - koff);
        return mcmp(n->data + koff, ksize, key + prefix, klen - prefix);
}

static bool lazy_search(struct node *n, struct path *p, struct slot *out) {
        struct t2_rec  *rec   = p->rec;
        bool            found = false;
        int             low   = rec_first(n) - 1; /* The rest of a split record is not searched. */
        int             l     = low;
        void           *kaddr = rec->key->addr;
        int32_t         klen  = rec->key->len;
        int             cmp   = -1;
        uint32_t        mask  = nsize(n) - 1;
        int32_t         plen  = 0;
        int32_t         span;
        int32_t         nr;
        int             delta;
        struct ldir    *d;
        ASSERT((nsize(n) & mask) == 0);
        ASSERT(((uint64_t)n->data & mask) == 0);
        rcu_lock();
        d = LDIR(n);
        nr = d->nr;
        delta = nr - low;
        if (UNLIKELY(nr == 0)) {
                goto here;
        } else if (LIKELY(n->radix != NULL && n->radix->prefix.len != -1)) {
                int16_t ch;
                plen = n->radix->prefix.len;
                cmp = memcmp(n->radix->prefix.addr, kaddr, min_32(plen, klen)) ?: klen < plen ? +1 : 0;
                if (UNLIKELY(cmp != 0)) {
                        l = cmp > 0 ? low : nr - 1;
                        goto here;
                }
                ch = LIKELY(klen > plen) ? ((uint8_t *)kaddr)[plen] : -1;
                l     = n->radix->idx[ch].l;
                delta = n->radix->idx[ch].delta;
                if (UNLIKELY(l <= low)) {
                        goto here;
                }
                cmp = lkeycmp(n, d, l, plen, kaddr, klen, mask);
                if (cmp > 0) {
                        l--;
                } else if (cmp == 0) {
                        found = true;
                        goto here;
                }
                l = max_32(min_32(nr - 1, l), low);
                delta = min_32(delta, nr - l);
        }
        node_counters(n, p, &out->rec, lazy_free(n), nr, l, delta);
        span = 1 << ilog2(delta);
        if (span != delta && lkeycmp(n, d, l + span, plen, kaddr, klen, mask) <= 0) {
                l += delta - span;
        }
#define RANGE(x, prefetchp)                                                  \
        case 1 << (x):                                                       \
                span >>= 1;                                                  \
                if (prefetchp) {                                             \
                        __builtin_prefetch(&d->key[l + span + (span >> 1)]); \
                        __builtin_prefetch(&d->key[l + span - (span >> 1)]); \
                }                                                            \
                cmp = lkeycmp(n, d, l + span, plen, kaddr, klen, mask);      \
                if (cmp <= 0) {                                              \
                        l += span;                                           \
                        if (cmp == 0) {                                      \
                                found = true;                                \
                                goto here;                                   \
                        }                                                    \
                }                                                            \
                __attribute__((fallthrough));
        switch (span) {
        default:
                IMMANENTISE("Impossible span: %i.", span);
                RANGE(16,  true)
                RANGE(15,  true)
                RANGE(14,  true)
                RANGE(13,  true)
                RANGE(12,  true)
                RANGE(11,  true)
                RANGE(10,  true)
                RANGE( 9,  true)
                RANGE( 8,  true)
                RANGE( 7,  true)
                RANGE( 6,  true)
                RANGE( 5,  true)
                RANGE( 4, false)
                RANGE( 3, false)
                RANGE( 2, false)
                RANGE( 1, false)
        case 1:
                ;
        }
#undef RANGE
 here:
        out->idx = l;
        if (0 <= l && l < nr) {
                struct t2_buf *key  = out->rec.key;
                struct t2_buf *val  = out->rec.val;
                void          *orig = n->data;
                key->addr = orig + d->key[l].off;
                key->len  = d->key[l].len;
                buf_clip(key, mask, orig);
                val->addr = orig + d->val[l].off;
                val->len  = d->val[l].len;
                out->ext  = d->val[l].ext;
                buf_clip(val, mask, orig);
        }
        rcu_unlock();
        return found;
}

static int32_t lazy_free(const struct node *n) {
        struct ldir *d = n->typedata;
        return d->free;
}

static int32_t lazy_used(const struct node *n) {
        int32_t used;
        rcu_lock();
        used = nsize(n) - HSIZE - LDIR(n)->free;
        rcu_unlock();
        return used;
}

static bool lazy_can_merge(const struct node *n0, const struct node *n1) {
        return lazy_used(n0) + lazy_used(n1) <= nsize(n0) - HSIZE;
}

static int lazy_can_insert(const struct slot *s) {
        return lazy_free(s->node) >= rec_len(&s->rec) + RSIZE;
}

static bool lazy_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add) {
        return lazy_free(n) >= add->klen + add->vlen - del->klen - del->vlen + (add->nr - del->nr) * RSIZE;
}

static int32_t lazy_nr(const struct node *n) {
        int32_t nr;
        rcu_lock();
        nr = LDIR(n)->nr;
        rcu_unlock();
        return nr;
}

static struct node_type_ops lazy_ops = {
        .insert     = &lazy_insert,
        .delete     = &lazy_delete,
        .get        = &lazy_get,
        .load       = &lazy_load,
        .check      = &lazy_check,
        .make       = &lazy_make,
        .print      = &lazy_print,
        .fini       = &lazy_fini,
        .search     = &lazy_search,
        .can_merge  = &lazy_can_merge,
        .can_insert = &lazy_can_insert,
        .can_fit    = &lazy_can_fit,
        .nr         = &lazy_nr,
        .free       = &lazy_free,
        .nr_nolock  = &lazy_nr_nolock,
        .get_nolock = &lazy_get_nolock,
        .inline_max = LREC_MAX
};

/* @odir */

struct oheader {
        struct header head;
        int32_t       nr;
        int32_t       end;
        int32_t       used;
};

struct orec { /* A directory entry. */
        int16_t off;
};

struct oitem { /* At orec::off: the lengths, followed by the key and the value. */
        int16_t  klen;
        uint16_t vlen; /* And VLEN_EXT. */
        uint8_t  data[0];
} PACKED;

struct ohole {
        int16_t next;
        int16_t len;
} PACKED;

enum {
        OHSIZE = SOF(struct oheader),
        ORSIZE = SOF(struct orec),
        OISIZE = SOF(struct oitem),
        OSSIZE = SOF(struct ohole)
};

SASSERT(OSSIZE <= OISIZE); /* Every item, once freed, can hold a hole. */

static struct oheader *oheader(struct node *n) {
        return n->data;
}

static int32_t onr(const struct node *n) {
        return oheader((void *)n)->nr;
}

static int32_t ovlen(const struct oitem *it) {
        return it->vlen & VLEN_MAX;
}

static int32_t olen(const struct oitem *it) { /* The size of the item, including the lengths. */
        return OISIZE + it->klen + ovlen(it);
}

static void oitem_set(struct oitem *it, const struct slot *s) {
        int32_t klen = buf_len(s->rec.key);
        int32_t vlen = buf_len(s->rec.val);
        ASSERT(vlen <= VLEN_MAX);
        it->klen = klen;
        it->vlen = vlen | (s->ext ? VLEN_EXT : 0);
        memcpy(it->data,        s->rec.key->addr, klen);
        memcpy(it->data + klen, s->rec.val->addr, vlen);
}

static struct orec *oat_with(void *terminus, int32_t idx) {
        return &((struct orec *)terminus)[-idx - 1];
}

static struct orec *oat(const struct node *n, int32_t idx) {
        return oat_with(n->data + nsize(n), idx);
}

static struct oitem *oitem(const struct node *n, int32_t idx) {
        return n->data + oat(n, idx)->off;
}

static struct oitem *oitem_clip(const struct node *n, int32_t idx, uint32_t mask) { /* For racing readers, see odir_search(). */
        return n->data + min_32(oat(n, idx)->off & mask, mask + 1 - OISIZE);
}

static int32_t oend(const struct node *n) {
        return oheader((void *)n)->end;
}

static int32_t odirend(const struct node *n) {
        return nsize(n) - onr(n) * ORSIZE;
}

static int32_t odir_used(const struct node *n) {
        return oheader((void *)n)->used;
}

static int32_t odir_free(const struct node *n) {
        return nsize(n) - odir_used(n);
}

static int32_t ohole_top(const struct node *n) {
        return (int32_t)(uintptr_t)n->typedata;
}

static void ohole_top_set(struct node *n, int32_t off) {
        n->typedata = (void *)(uintptr_t)off;
}

static struct ohole *ohole(const struct node *n, int32_t off) {
        return n->data + off;
}

static void oholes_drop(struct node *n) {
        ohole_top_set(n, 0);
}

static void shadow_update(struct node *n, int32_t off, int32_t len) { /* Not captured: holes do not survive odir_load(). */
#if SHADOW_CHECK_ON
        if (n->shadow != NULL) {
                memcpy(n->shadow + off, n->data + off, len);
        }
#endif
}

static void ohole_push(struct node *n, int32_t off, int32_t len) {
        if (len < OSSIZE) {
                NINC(n, hole_lost);
        } else {
                NINC(n, hole_push);
                NMOD(n, hole_len, len); /* A smaller hole is left to the next compaction. */
                *ohole(n, off) = (struct ohole){ .next = ohole_top(n), .len = len };
                shadow_update(n, off, OSSIZE);
                ohole_top_set(n, off);
        }
}

static int32_t ohole_take(struct node *n, int32_t len) { /* First fit. */
        int32_t prev  = 0;
        int32_t depth = 0;
        for (int32_t off = ohole_top(n); off != 0; prev = off, off = ohole(n, off)->next) {
                struct ohole h = *ohole(n, off);
                ++depth;
                if (h.len >= len) {
                        int32_t next = h.next;
                        if (h.len - len >= OSSIZE) {
                                *ohole(n, off + len) = (struct ohole){ .next = h.next, .len = h.len - len };
                                shadow_update(n, off + len, OSSIZE);
                                next = off + len;
                        } else if (h.len > len) {
                                NINC(n, hole_lost);
                        }
                        if (prev == 0) {
                                ohole_top_set(n, next);
                        } else {
                                ohole(n, prev)->next = next;
                                shadow_update(n, prev, OSSIZE);
                        }
                        NMOD(n, hole_depth, depth);
                        return off;
                }
        }
        NMOD(n, hole_depth, depth);
        return 0;
}

static bool odir_invariant(const struct node *n) {
        struct oheader *oh = n->data;
        int32_t max  = OHSIZE;
        int32_t used = OHSIZE;
        for (int32_t i = 0; i < oh->nr; ++i) {
                struct orec  *rec = oat(n, i);
                struct oitem *it;
                int32_t       len;
                if (rec->off < OHSIZE || rec->off + OISIZE > odirend(n)) {
                        printf("Wrong rec at %d.\n", i);
                        return false;
                }
                it = oitem(n, i);
                if (it->klen < 0) {
                        printf("Negative len at %d.\n", i);
                        return false;
                }
                len = olen(it);
                if (rec->off + len > odirend(n)) {
                        printf("Wrong rec at %d.\n", i);
                        return false;
                }
                max = max_32(max, rec->off + len);
                used += len + ORSIZE;
                for (int32_t j = 0; j < i; ++j) {
                        struct orec *other = oat(n, j);
                        if (max_32(rec->off, other->off) < min_32(rec->off + len, other->off + olen(oitem(n, j)))) {
                                printf("Overlap at %d %d.\n", j, i);
                                return false;
                        }
                }
        }
        for (int32_t hoff = ohole_top(n), k = 0; hoff != 0; hoff = ohole(n, hoff)->next, ++k) {
                struct ohole *h = ohole(n, hoff);
                if (k > nsize(n) / OSSIZE || hoff < OHSIZE || h->len < OSSIZE || hoff + h->len > oh->end) {
                        printf("Wrong hole %d at %d+%d.\n", k, hoff, h->len);
                        return false;
                }
                for (int32_t i = 0; i < oh->nr; ++i) {
                        int32_t off = oat(n, i)->off;
                        if (max_32(hoff, off) < min_32(hoff + h->len, off + olen(oitem(n, i)))) {
                                printf("Hole %d overlaps %d.\n", k, i);
                                return false;
                        }
                }
                for (int32_t other = h->next; other != 0; other = ohole(n, other)->next) {
                        if (max_32(hoff, other) < min_32(hoff + h->len, other + ohole(n, other)->len)) {
                                printf("Hole %d overlaps the one at %d.\n", k, other);
                                return false;
                        }
                }
        }
        if (max > oh->end) {
                printf("Wrong end: %d > %d.\n", max, oh->end);
                return false;
        }
        if (used != oh->used) {
                printf("Wrong used %d != %d.\n", used, oh->used);
                return false;
        }
        if (n->heads != NULL && n->heads->valid) {
                for (int32_t i = 0; i < oh->nr; ++i) {
                        struct oitem *it = oitem(n, i);
                        if (i >= n->heads->cap || n->heads->h[i] != heads_head(n->heads, it->data, it->klen)) {
                                printf("Wrong head at %d.\n", i);
                                return false;
                        }
                }
        }
        return true;
}

static int ocmp(const void *a0, const void *a1) {
        uint64_t o0 = *(const uint64_t *)a0;
        uint64_t o1 = *(const uint64_t *)a1;
        return (o0 > o1) - (o0 < o1);
}

/*
 * Compacts in place: records are slid down in the order of their offsets, closing the holes. Records below the first
 * hole do not move, so only the records from the first hole on, the directory entries of the moved records and the
 * header are logged.
 */
static int odir_compact(struct node *n, struct cap *cap) {
        int32_t   nr    = onr(n);
        uint64_t *order = compact_area(n); /* Offset in the upper half, index in the lower. */
        int32_t   off   = OHSIZE;
        int32_t   moved = -1;  /* The first rewritten byte. */
        int32_t   lo    = nr;  /* The range of rewritten directory entries. */
        int32_t   hi    = -1;
        NINC(n, compact);
        if (order == NULL) {
                return ERROR(-ENOMEM);
        }
        for (int32_t i = 0; i < nr; ++i) {
                order[i] = (uint64_t)(uint32_t)oat(n, i)->off << 32 | (uint32_t)i;
        }
        qsort(order, nr, sizeof order[0], &ocmp);
        for (int32_t k = 0; k < nr; ++k) {
                int32_t      i   = (int32_t)(order[k] & 0xffffffff);
                struct orec *rec = oat(n, i);
                int32_t      len = olen(oitem(n, i));
                ASSERT(rec->off >= off);
                if (rec->off != off) {
                        memmove(n->data + off, n->data + rec->off, len); /* Down: the items still to move are above. */
                        rec->off = off;
                        moved    = moved < 0 ? off : moved;
                        lo       = min_32(lo, i);
                        hi       = max_32(hi, i);
                }
                off += len;
        }
        oholes_drop(n);
        oheader(n)->end = off;
        ext_merge(&cap->ext[HDR], SOF(struct header), OHSIZE);
        if (moved >= 0) {
                ext_merge(&cap->ext[VAL], moved, off);
                ext_merge(&cap->ext[DIR], (void *)oat(n, hi) - n->data, (void *)oat(n, lo) + ORSIZE - n->data);
        }
        ASSERT(odir_invariant(n));
        return 0;
}

static int odir_insert(struct slot *s, struct cap *cap) {
        int             idx  = s->idx;
        struct node    *n    = s->node;
        struct oheader *oh   = oheader(n);
        int32_t         end  = oend(n);
        int32_t         dend = odirend(n);
        int32_t         klen = buf_len(s->rec.key);
        int32_t         vlen = buf_len(s->rec.val);
        int32_t         ilen = OISIZE + klen + vlen;
        int16_t         incr = ilen + ORSIZE;
        struct orec    *rec  = oat(n, idx);
        int32_t         at;
        int             result;
        ASSERT(idx <= oh->nr);
        ASSERT(odir_invariant(n));
        NINC(n, insert);
        nrec(n, '+');
        if (odir_free(n) < incr) {
                NINC(n, nospc);
                return -ENOSPC;
        }
        if (dend - end >= incr) {
                at = end;
        } else if (dend - end >= ORSIZE && (at = ohole_take(n, ilen)) != 0) {
                NINC(n, hole_reuse);
        } else {
                if (COUNTERS) {
                        int32_t listed  = 0;
                        int32_t longest = 0;
                        for (int32_t off = ohole_top(n); off != 0; off = ohole(n, off)->next) {
                                listed += ohole(n, off)->len;
                                longest = max_32(longest, ohole(n, off)->len);
                        }
                        if (dend - end < ORSIZE) {
                                NINC(n, compact_nodir);
                        } else if (longest == 0) {
                                NINC(n, compact_nohole);
                        } else {
                                NINC(n, compact_nofit);
                                NMOD(n, hole_short, ilen - longest);
                        }
                        NMOD(n, hole_listed, listed);
                        NMOD(n, hole_unlisted, odir_free(n) - (dend - end) - listed);
                        NMOD(n, hole_gap, dend - end);
                }
                result = odir_compact(n, cap);
                if (UNLIKELY(result != 0)) {
                        return ERROR(result);
                }
                end = at = oend(n);
                ASSERT(dend - end >= incr);
        }
        lmove(n->data + dend, rec + 1, -ORSIZE);
        *rec = (struct orec){ .off = at };
        oitem_set(n->data + at, s);
        ext_merge(&cap->ext[DIR], dend - ORSIZE, nsize(n) - idx * ORSIZE);
        ext_merge(&cap->ext[VAL], at, at + ilen);
        heads_insert(n, idx, oh->nr, s->rec.key->addr, klen);
        ++oh->nr;
        oh->used += incr;
        if (at == end) {
                oh->end += ilen;
        }
        ext_merge(&cap->ext[HDR], SOF(struct header), OHSIZE);
        update_utmost(n, onr(n), idx);
        ASSERT(oend(n) == (at == end ? end + ilen : end));
        ASSERT(odirend(n) == dend - ORSIZE);
        ASSERT(odir_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
        return 0;
}

/*
 * Replaces the record at s->idx without moving the directory, so that only the directory entry, the new record and
 * the header are captured. A record that is not longer is written over the old one, a longer one is appended (the
 * old one stays until the next compaction).
 */
static int odir_replace(struct slot *s, struct cap *cap) {
        int             idx  = s->idx;
        struct node    *n    = s->node;
        struct oheader *oh   = oheader(n);
        struct orec    *rec  = oat(n, idx);
        int32_t         klen = buf_len(s->rec.key);
        int32_t         vlen = buf_len(s->rec.val);
        int32_t         len  = OISIZE + klen + vlen;
        int32_t         old  = olen(oitem(n, idx));
        int32_t         dent = nsize(n) - (idx + 1) * ORSIZE;
        int32_t         off;
        ASSERT(idx < oh->nr);
        ASSERT(odir_invariant(n));
        if (len > old) {
                if (odir_free(n) < len) { /* The old record is still there when the new one is written. */
                        NINC(n, nospc);
                        return -ENOSPC;
                }
                if (odirend(n) - oend(n) < len) {
                        int result;
                        NINC(n, compact_replace);
                        result = odir_compact(n, cap);
                        if (UNLIKELY(result != 0)) {
                                return ERROR(result);
                        }
                }
                off = oend(n);
                oh->end += len;
                ohole_push(n, rec->off, old);
        } else {
                off = rec->off;
                if (oh->end == off + old) {
                        oh->end = off + len;
                } else {
                        ohole_push(n, off + len, old - len);
                }
        }
        oitem_set(n->data + off, s);
        *rec = (struct orec){ .off = off };
        oh->used += len - old;
        ext_merge(&cap->ext[DIR], dent, dent + ORSIZE);
        ext_merge(&cap->ext[VAL], off, off + len);
        ext_merge(&cap->ext[HDR], SOF(struct header), OHSIZE);
        heads_set(n, idx, s->rec.key->addr, klen);
        update_utmost(n, onr(n), idx);
        ASSERT(odir_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
        return 0;
}

static void odir_delete(struct slot *s, struct cap *cap) {
        int             idx  = s->idx;
        struct node    *n    = s->node;
        struct oheader *oh   = oheader(n);
        int32_t         off  = nsize(n) - idx * ORSIZE;
        int32_t         dend = odirend(n);
        struct orec    *rec  = oat(n, idx);
        int32_t         len  = olen(oitem(n, idx));
        ASSERT(s->idx < oh->nr);
        ASSERT(odir_invariant(n));
        NINC(n, delete);
        nrec(n, '-');
        oh->used -= len + ORSIZE;
        if (oh->end == rec->off + len) {
                oh->end -= len;
                NINC(n, reclaim);
        } else {
                ohole_push(n, rec->off, len);
        }
        move(n->data, dend, off - ORSIZE, ORSIZE);
        ext_merge(&cap->ext[DIR], dend + ORSIZE, off);
        heads_delete(n, idx, oh->nr);
        --oheader(n)->nr;
        ext_merge(&cap->ext[HDR], SOF(struct header), OHSIZE);
        update_utmost(n, onr(n), idx);
        ASSERT(odir_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
}

static void odir_get(struct slot *s) {
        struct node  *n  = s->node;
        struct oitem *it = oitem(n, s->idx);
        s->rec.key->addr = it->data;
        s->rec.key->len  = it->klen;
        s->rec.val->addr = it->data + it->klen;
        s->rec.val->len  = ovlen(it);
        s->ext = it->vlen & VLEN_EXT;
        NINC(n, recget);
}

static int32_t odir_nr_nolock(const struct node *n) { /* For racing readers: keeps oat() within the node. */
        return min_32(onr(n), (nsize(n) - OHSIZE) / ORSIZE);
}

static void odir_get_nolock(struct slot *s) { /* For racing readers, as at the end of odir_search(). */
        struct node  *n    = s->node;
        uint32_t      mask = nsize(n) - 1;
        struct oitem *it   = oitem_clip(n, s->idx, mask);
        s->rec.key->addr = it->data;
        s->rec.key->len  = it->klen;
        buf_clip(s->rec.key, mask, n->data);
        s->rec.val->addr = it->data + it->klen;
        s->rec.val->len  = ovlen(it);
        s->ext = it->vlen & VLEN_EXT;
        buf_clip(s->rec.val, mask, n->data);
}

/*
 * Catches a corrupt image before odir_compact() and odir_insert() move memory by its offsets: ASSERTs are off in
 * production. Overlapping records are not detected, but the bound on used keeps odir_compact() within the node.
 * -EBADMSG, not -ESTALE: traverse() retries the latter indefinitely.
 */
static int odir_load(struct node *n, const struct t2_node_type *nt) {
        struct oheader *oh   = n->data;
        int32_t         size = 1 << nt->shift; /* n->ntype is not set yet. */
        int32_t         used = OHSIZE;
        oholes_drop(n);
        if (UNLIKELY(oh->nr < 0 || oh->nr > (size - OHSIZE) / ORSIZE || oh->end < OHSIZE || oh->end > size - oh->nr * ORSIZE)) {
                return ERROR_INFO(-EBADMSG, "Corrupt odir header: nr: %i, end: %i.", oh->nr, oh->end);
        }
        for (int32_t i = 0; i < oh->nr; ++i) {
                int32_t       off = oat_with(n->data + size, i)->off;
                struct oitem *it;
                if (UNLIKELY(off < OHSIZE || off + OISIZE > oh->end)) {
                        return ERROR_INFO(-EBADMSG, "Corrupt odir record %i at %i.", i, off);
                }
                it = n->data + off;
                if (UNLIKELY(it->klen < 0 || off + olen(it) > oh->end)) {
                        return ERROR_INFO(-EBADMSG, "Corrupt odir record %i at %i.", i, off);
                }
                used += olen(it) + ORSIZE;
        }
        return LIKELY(used == oh->used && used - oh->nr * ORSIZE <= oh->end) ? 0 :
                ERROR_INFO(-EBADMSG, "Corrupt odir used: %i (%i).", oh->used, used);
}

static bool odir_check(struct node *n) {
        return ncheck(n);
}

static int odir_make(struct node *n, struct cap *cap) {
        ASSERT(nsize(n) <= INT16_MAX);
        oheader(n)->nr   = 0;
        oheader(n)->used = OHSIZE;
        oheader(n)->end  = OHSIZE;
        oholes_drop(n);
        if (TRANSACTIONS) {
                cap->ext[HDR].start = 0;
                cap->ext[HDR].end = OHSIZE;
        }
        ASSERT(odir_invariant(n));
        NINC(n, make);
        return 0;
}

static void odir_print(struct node *n) {
        int32_t         size = nsize(n);
        int32_t         i;
        header_print(n);
        for (i = 0; i < onr(n); ++i) {
                struct oitem *it = oitem(n, i);
                printf("        %4d %4d %4d %4d: ", i, oat(n, i)->off, it->klen, ovlen(it));
                        range_print(n->data, size, it->data, it->klen);
                        printf(" ");
                        range_print(n->data, size, it->data + it->klen, ovlen(it));
                printf("\n");
        }
}

static void odir_fini(struct node *n) {
        SET0(oheader(n));
        oholes_drop(n);
}

static int okeycmp(struct node *n, int32_t idx, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        struct oitem *it    = oitem_clip(n, idx, mask);
        int32_t       koff  = ((void *)it->data - n->data + prefix) & mask;
        int16_t       ksize = min_32((it->klen - prefix) & mask, mask + 1 - koff);
        return mcmp(n->data + koff, ksize, key + prefix, klen - prefix);
}

static int okeycmph(struct node *n, const struct heads *hb, int32_t idx, uint64_t head, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        if (hb != NULL && LIKELY((uint32_t)idx < (uint32_t)hb->cap)) { /* Compare heads, see heads_update(). */
                uint64_t h = READ_ONCE(hb->h[idx]);
                if (LIKELY(h != head)) {
                        CINC(heads_hit);
                        return h < head ? -1 : +1;
                }
        }
        CINC(heads_miss);
        return okeycmp(n, idx, prefix, key, klen, mask);
}

/* Returns NULL, if the heads cannot be used for a key of which the first plen bytes are known to match the prefix. */
static struct heads *heads_get(struct node *n, int32_t plen, const void *key, int32_t klen, uint64_t *head) {
        struct heads *hb = (void *)((uintptr_t)rcu_dereference(n->heads) & ~HEADS_SKIP);
        if (hb != NULL && READ_ONCE(hb->valid)) {
                int32_t skip = READ_ONCE(hb->plen);
                if (LIKELY(skip <= plen)) { /* False only when racing with an update, or without the radixmap. */
                        *head = hhead(key + skip, klen - skip);
                        return hb;
                }
        }
        return NULL;
}

static bool odir_search(struct node *n, struct path *p, struct slot *out) {
        struct t2_rec  *rec   = p->rec;
        bool            found = false;
        int             low   = rec_first(n) - 1; /* The rest of a split record is not searched. */
        int             l     = low;
        void           *kaddr = rec->key->addr;
        int32_t         klen  = rec->key->len;
        int             cmp   = -1;
        uint32_t        mask  = nsize(n) - 1;
        int32_t         plen  = 0;
        int32_t         nr    = onr(n);
        int             delta = nr - low;
        struct heads   *hb;
        uint64_t        head  = 0;
        int32_t         span;
        ASSERT((nsize(n) & mask) == 0);
        ASSERT(((uint64_t)n->data & mask) == 0);
        if (UNLIKELY(nr == 0)) {
                goto here;
        } else if (LIKELY(n->radix != NULL && n->radix->prefix.len != -1)) {
                int16_t ch;
                plen = n->radix->prefix.len;
                cmp = memcmp(n->radix->prefix.addr, kaddr, min_32(plen, klen)) ?: klen < plen ? +1 : 0;
                if (UNLIKELY(cmp != 0)) {
                        l = cmp > 0 ? low : nr - 1;
                        goto here;
                }
                ch = LIKELY(klen > plen) ? ((uint8_t *)kaddr)[plen] : -1;
                l     = n->radix->idx[ch].l;
                delta = n->radix->idx[ch].delta;
                if (UNLIKELY(l <= low)) {
                        goto here;
                }
                hb = heads_get(n, plen, kaddr, klen, &head);
                cmp = okeycmph(n, hb, l, head, plen, kaddr, klen, mask);
                if (cmp > 0) {
                        l--;
                } else if (cmp == 0) {
                        found = true;
                        goto here;
                }
                l = max_32(min_32(nr - 1, l), low);
                delta = min_32(delta, nr - l);
        } else {
                hb = heads_get(n, 0, kaddr, klen, &head);
        }
        node_counters(n, p, &out->rec, odir_free(n), nr, l, delta);
        span = 1 << ilog2(delta);
        if (span != delta && okeycmph(n, hb, l + span, head, plen, kaddr, klen, mask) <= 0) {
                l += delta - span;
        }
#define RANGE(x, prefetchp)                                                  \
        case 1 << (x):                                                       \
                span >>= 1;                                                  \
                if (prefetchp) {                                             \
                        __builtin_prefetch(hb != NULL ? (void *)&hb->h[l + span + (span >> 1)] : (void *)oat(n, l + span + (span >> 1))); \
                        __builtin_prefetch(hb != NULL ? (void *)&hb->h[l + span - (span >> 1)] : (void *)oat(n, l + span - (span >> 1))); \
                }                                                            \
                cmp = okeycmph(n, hb, l + span, head, plen, kaddr, klen, mask); \
                if (cmp <= 0) {                                              \
                        l += span;                                           \
                        if (cmp == 0) {                                      \
                                found = true;                                \
                                goto here;                                   \
                        }                                                    \
                }                                                            \
                __attribute__((fallthrough));
        switch (span) {
        default:
                IMMANENTISE("Impossible span: %i.", span);
                RANGE(16,  true)
                RANGE(15,  true)
                RANGE(14,  true)
                RANGE(13,  true)
                RANGE(12,  true)
                RANGE(11,  true)
                RANGE(10,  true)
                RANGE( 9,  true)
                RANGE( 8,  true)
                RANGE( 7,  true)
                RANGE( 6,  true)
                RANGE( 5,  true)
                RANGE( 4, false)
                RANGE( 3, false)
                RANGE( 2, false)
                RANGE( 1, false)
        case 1:
                ;
        }
#undef RANGE
 here:
        out->idx = l;
        if (0 <= l && l < nr) {
                struct t2_buf *key  = out->rec.key;
                struct t2_buf *val  = out->rec.val;
                void          *orig = n->data;
                struct oitem  *it   = oitem_clip(n, l, mask);
                key->addr = it->data;
                key->len  = it->klen;
                buf_clip(key, mask, orig);
                val->addr = it->data + it->klen;
                val->len  = ovlen(it);
                out->ext  = it->vlen & VLEN_EXT;
                buf_clip(val, mask, orig);
                nrec(n, found ? '!' : '/');
        }
        return found;
}

static bool odir_can_merge(const struct node *n0, const struct node *n1) {
        return odir_used(n0) + odir_used(n1) <= nsize(n0) + OHSIZE;
}

static int odir_can_insert(const struct slot *s) {
        return odir_free(s->node) >= rec_len(&s->rec) + OISIZE + ORSIZE;
}

static bool odir_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add) {
        return odir_free(n) >= add->klen + add->vlen - del->klen - del->vlen + (add->nr - del->nr) * (OISIZE + ORSIZE);
}

static int32_t odir_nr(const struct node *n) {
        return onr(n);
}

static struct node_type_ops odir_ops = {
        .insert     = &odir_insert,
        .delete     = &odir_delete,
        .replace    = &odir_replace,
        .get        = &odir_get,
        .load       = &odir_load,
        .check      = &odir_check,
        .make       = &odir_make,
        .print      = &odir_print,
        .fini       = &odir_fini,
        .search     = &odir_search,
        .can_merge  = &odir_can_merge,
        .can_insert = &odir_can_insert,
        .can_fit    = &odir_can_fit,
        .nr         = &odir_nr,
        .free       = &odir_free,
        .nr_nolock  = &odir_nr_nolock,
        .get_nolock = &odir_get_nolock,
        .inline_max = VLEN_MAX
};

/* @heap */

/*
 * The heap format does not log the directory.
 *
 *     | hheader | item | hole | item | item | ... | end mark | gap | directory | bitmap |
 *
 * After the header goes a contiguous sequence of elements: items and holes. A hole, like an item, starts with the lengths
 * (their division between ->klen and ->vlen has no meaning), so that the sequence can be walked. It ends with HEAP_END in
 * ->klen. The bitmap tells items from holes: bit I is set iff the I-th element is an item. It grows from the end of the
 * node downwards, so that the place of a bit does not depend on the number of elements. The directory is right below.
 *
 * The elements, the end mark and the bitmap are logged. The directory and the fields of hheader are not: they are
 * maintained in the node, hence, a node written in the normal course of events is complete. Replay marks the node stale,
 * and heap_load() rebuilds the rest from the sequence. The mark is stored in the node, because a node can be evicted in
 * the middle of a replay.
 *
 * Deletion turns an item into a hole by clearing the bit. Adjacent holes are joined when their space is reused.
 *
 * The number of the bit is the ordinal of the element, but the directory has only the offset. To avoid walking from the
 * start of the node, hindex, in memory, has the offset of every HSTEP-th element. It covers a prefix of the sequence, is
 * extended by the walks that go beyond it and is cut when an insertion changes the ordinals. It is only used under the
 * write lock. It is optional: without memory for it, the walks are longer.
 *
 * In a large node, elements are aligned, see nscale(). Lengths are in bytes and do not include the padding.
 */

struct hheader {
        struct header head;
        uint16_t      nr;
        uint16_t      end;  /* Offset of the end mark, in units, see nscale(). */
        uint16_t      used; /* Total size of the items, in units. */
        uint16_t      tail; /* Size of the bitmap in words, or HEAP_STALE. */
        uint16_t      cnt;  /* Number of elements. */
};

struct hrec { /* A directory entry. */
        uint16_t off; /* In units. */
};

struct hitem { /* The lengths, followed by the key and the value. */
        uint16_t klen;
        uint16_t vlen;
        uint8_t  data[0];
} PACKED;

struct hindex { /* In ->typedata. */
        uint16_t nr;
        uint16_t cap;
        uint16_t off[]; /* off[k] is the offset of the element k * HSTEP, in units. */
};

enum {
        HHSIZE = SOF(struct hheader),
        HRSIZE = SOF(struct hrec),
        HISIZE = SOF(struct hitem),
        HEND   = SOF(((struct hitem *)NULL)->klen), /* Size of the end mark. */
        HWORD  = SOF(uint64_t),
        HWBITS = 64,
        HSTEP  = 16, /* See hindex. */
        HXCAP  = 14, /* Initial capacity of hindex: 32 bytes. */

        HEAP_END      = UINT16_MAX, /* The end mark. */
        HEAP_STALE    = UINT16_MAX, /* The directory has to be rebuilt, see heap_load(). */
        HHOLE_MAX     = HISIZE + HEAP_END - 1 + VLEN_MAX /* The largest hole. */
};

SASSERT(offsetof(struct hitem, klen) == 0);

static struct hheader *hheader(const struct node *n) {
        return n->data;
}

static int32_t hnr(const struct node *n) {
        return hheader(n)->nr;
}

static int32_t hend(const struct node *n) {
        return hheader(n)->end << nscale(n);
}

static int32_t hstart(const struct node *n) { /* Of the elements. */
        return nalign(n, HHSIZE);
}

static int32_t hsize(const struct node *n, int32_t len) { /* The size of the element with the given lengths. */
        return nalign(n, HISIZE + len);
}

static int32_t hvlen(const struct hitem *it) {
        return it->vlen & VLEN_MAX;
}

static int32_t hlen(const struct node *n, const struct hitem *it) { /* The size of the element, including the lengths. */
        return hsize(n, it->klen + hvlen(it));
}

static struct hitem hhole(int32_t size) {
        int32_t vlen = min_32(size - HISIZE, VLEN_MAX);
        ASSERT(HISIZE <= size && size <= HHOLE_MAX);
        return (struct hitem) { .klen = size - HISIZE - vlen, .vlen = vlen };
}

static int32_t hcnt(const struct node *n) {
        return hheader(n)->cnt;
}

static int32_t htail(int32_t cnt) { /* Size of the bitmap. */
        return (cnt + HWBITS - 1) / HWBITS * HWORD;
}

static int32_t hused(const struct node *n, int32_t nr) { /* As if the node were compacted. */
        return hstart(n) + HEND + (hheader(n)->used << nscale(n)) + hnr(n) * HRSIZE + htail(nr);
}

static int32_t htop(const struct node *n) { /* The end of the directory. */
        return nsize(n) - hheader(n)->tail * HWORD;
}

static int32_t hdirend(const struct node *n) {
        return htop(n) - hnr(n) * HRSIZE;
}

static struct hrec *hat_with(void *top, int32_t idx) {
        return (struct hrec *)top - idx - 1;
}

static struct hrec *hat(const struct node *n, int32_t idx) {
        return hat_with(n->data + htop(n), idx);
}

static int32_t hoff(const struct node *n, int32_t idx) {
        return hat(n, idx)->off << nscale(n);
}

static struct hitem *hitem(const struct node *n, int32_t idx) {
        return n->data + hoff(n, idx);
}

/* For racing readers: top and idx can be arbitrary, but the result is within the node. */
static struct hrec *hrec_clip(const struct node *n, int32_t top, int32_t idx, uint32_t mask) {
        return n->data + ((top - (idx + 1) * HRSIZE) & mask);
}

static struct hitem *hitem_clip(const struct node *n, int32_t top, int32_t idx, uint32_t mask) {
        return n->data + min_32((hrec_clip(n, top, idx, mask)->off << nscale(n)) & mask, mask + 1 - HISIZE);
}

static uint64_t *hword(void *terminus, int32_t w) { /* Big-endian, to make a range of bits a range of bytes. */
        return (uint64_t *)terminus - w - 1;
}

static bool hlive_with(void *terminus, int32_t i) {
        return ((uint8_t *)terminus)[-i / 8 - 1] >> (i % 8) & 1;
}

static bool hlive(const struct node *n, int32_t i) {
        return hlive_with(n->data + nsize(n), i);
}

static void hset(struct node *n, int32_t i, bool live) {
        uint8_t *byte = n->data + nsize(n) - i / 8 - 1;
        *byte = (*byte & ~(1 << (i % 8))) | live << (i % 8);
}

static void hlog(struct node *n, int32_t start, int32_t end, struct cap *cap) { /* The range of bits. */
        ext_merge(&cap->ext[DIR], nsize(n) - (end - 1) / 8 - 1, nsize(n) - start / 8);
}

static uint64_t hbits(void *terminus, int32_t pos) {
        int32_t  shift = pos % HWBITS;
        uint64_t word  = be64toh(*hword(terminus, pos / HWBITS)) >> shift;
        return shift == 0 ? word : word | be64toh(*hword(terminus, pos / HWBITS + 1)) << (HWBITS - shift);
}

/* Moves the bits [from, cnt) to start at the given position, which is at most one above from. */
static void hmove(struct node *n, int32_t from, int32_t to, int32_t cnt) {
        void    *terminus = n->data + nsize(n);
        uint64_t keep     = (1ull << (to % HWBITS)) - 1; /* In the first word. */
        int32_t  first    = to / HWBITS;
        int32_t  last     = (cnt + to - from - 1) / HWBITS;
        int32_t  up       = to > from;
        ASSERT(to <= from + 1);
        if (from == to || from == cnt) {
                return;
        }
        for (int32_t w = up ? last : first; first <= w && w <= last; w += up ? -1 : +1) {
                uint64_t old = be64toh(*hword(terminus, w));
                uint64_t new = up ? old << 1 | (w > 0 ? be64toh(*hword(terminus, w - 1)) >> (HWBITS - 1) : 0) :
                                    hbits(terminus, w * HWBITS + from - to);
                *hword(terminus, w) = htobe64(w == first ? (old & keep) | (new & ~keep) : new);
        }
}

static int32_t hgap(const struct node *n) { /* Between the end mark and the directory. */
        return hdirend(n) - hend(n) - HEND;
}

static void hshadow(struct node *n) { /* Not captured. */
        int32_t dend = hdirend(n);
        shadow_update(n, SOF(struct header), HHSIZE - SOF(struct header));
        shadow_update(n, dend, nsize(n) - (hcnt(n) + 7) / 8 - dend); /* With the unused part of the bitmap. */
}

static void htail_set(struct node *n, int32_t cnt) { /* Moves the directory, to have the place for so many bits. */
        int32_t dend = hdirend(n);
        int32_t tail = htail(cnt) / HWORD;
        int32_t diff = hheader(n)->tail - tail;
        if (UNLIKELY(diff != 0)) {
                memmove(n->data + dend + diff * HWORD, n->data + dend, hnr(n) * HRSIZE);
                hheader(n)->tail = tail;
                hshadow(n);
        }
}

static int32_t hgrow(const struct node *n, int32_t cnt) { /* By how much the bitmap must grow, to hold so many bits. */
        return max_32(htail(cnt) - hheader(n)->tail * HWORD, 0);
}

static void hend_set(struct node *n, int32_t off, struct cap *cap) {
        ((struct hitem *)(n->data + off))->klen = HEAP_END;
        hheader(n)->end = off >> nscale(n);
        ext_merge(&cap->ext[VAL], off, off + HEND);
}

static void hindex_add(struct node *n, int32_t i, int32_t off) { /* Called for the elements that a walk visits. */
        struct hindex *x  = n->typedata;
        int32_t        nr = x != NULL ? x->nr : 0;
        if (LIKELY(i != nr * HSTEP)) {
                return;
        }
        if (UNLIKELY(x == NULL || nr == x->cap)) {
                int32_t cap = x != NULL ? 2 * nr + 2 : HXCAP; /* With the header, a power of 2 bytes. */
                x = mem_alloc(sizeof *x + cap * sizeof x->off[0]);
                if (UNLIKELY(x == NULL)) {
                        return;
                }
                if (nr > 0) {
                        memcpy(x->off, ((struct hindex *)n->typedata)->off, nr * sizeof x->off[0]);
                }
                x->nr  = nr;
                x->cap = cap;
                mem_free(n->typedata);
                n->typedata = x;
        }
        x->off[x->nr++] = off >> nscale(n);
}

static void hindex_cut(struct node *n, int32_t nr) { /* Keeps the first nr entries. */
        struct hindex *x = n->typedata;
        if (LIKELY(x != NULL)) {
                x->nr = min_32(x->nr, nr);
        }
}

static void hindex_fini(struct node *n) {
        mem_free(n->typedata);
        n->typedata = NULL;
}

static int32_t hordinal(struct node *n, int32_t at) { /* Of the element at the given offset. */
        struct hindex *x   = n->typedata;
        int32_t        i   = 0;
        int32_t        off = hstart(n);
        if (LIKELY(x != NULL && x->nr > 0)) {
                int32_t lo = 0;
                int32_t hi = x->nr;
                while (hi - lo > 1) {
                        int32_t mid = (lo + hi) / 2;
                        if (x->off[mid] << nscale(n) <= at) {
                                lo = mid;
                        } else {
                                hi = mid;
                        }
                }
                i   = lo * HSTEP;
                off = x->off[lo] << nscale(n);
        }
        for (; off < at; off += hlen(n, n->data + off), ++i) {
                hindex_add(n, i, off);
        }
        ASSERT(off == at && i < hcnt(n));
        return i;
}

/* Walks the elements. The end mark is visited too, with i == cnt. */
#define HEAP_FOR(n, i, off) for (int32_t i = 0, off = hstart(n); i <= hcnt(n); off += i < hcnt(n) ? hlen(n, (n)->data + off) : 0, ++i)

static bool heap_invariant(const struct node *n) {
        struct hheader *oh   = n->data;
        struct hindex  *x    = n->typedata;
        int32_t         size = nsize(n);
        int32_t         used = 0;
        int32_t         nr   = 0;
        uint8_t         item[size]; /* VLA. */
        memset(item, 0, sizeof item);
        if (oh->tail == HEAP_STALE || htail(hcnt(n)) > oh->tail * HWORD || hgap(n) < 0) {
                printf("Wrong header: %i %i %i %i.\n", oh->tail, hcnt(n), oh->nr, oh->end);
                return false;
        }
        if (x != NULL && (x->nr > x->cap || x->nr > hcnt(n) / HSTEP + 1)) {
                printf("Wrong index: %i %i %i.\n", x->nr, x->cap, hcnt(n));
                return false;
        }
        HEAP_FOR(n, i, off) {
                struct hitem *it = n->data + off;
                if (x != NULL && i % HSTEP == 0 && i / HSTEP < x->nr && x->off[i / HSTEP] << nscale(n) != off) {
                        printf("Wrong index at %d: %d %d.\n", i, x->off[i / HSTEP], off);
                        return false;
                }
                if (i == hcnt(n) ? off != hend(n) || it->klen != HEAP_END : off + hlen(n, it) > hend(n)) {
                        printf("Wrong element %d at %d: %d %d.\n", i, off, it->klen, it->vlen);
                        return false;
                }
                if (i < hcnt(n) && hlive(n, i)) {
                        item[off] = 1;
                        used += hlen(n, it);
                        ++nr;
                }
        }
        if (nr != oh->nr || used >> nscale(n) != oh->used || hused(n, nr) > size) {
                printf("Wrong items: nr: %d %d, used: %d %d.\n", nr, oh->nr, used, oh->used);
                return false;
        }
        for (int32_t i = 0; i < nr; ++i) {
                int32_t off = hoff(n, i);
                if (off >= hend(n) || item[off] != 1) {
                        printf("Wrong rec at %d: %d.\n", i, off);
                        return false;
                }
                item[off] = 0;
                if (n->heads != NULL && n->heads->valid &&
                    (i >= n->heads->cap || n->heads->h[i] != heads_head(n->heads, hitem(n, i)->data, hitem(n, i)->klen))) {
                        printf("Wrong head at %d.\n", i);
                        return false;
                }
        }
        return true;
}

/* Slides the items down, closing the holes. The items below the first hole do not move and are not logged. */
static int heap_compact(struct node *n, struct cap *cap) {
        int32_t  to   = hstart(n);
        int32_t  cnt  = hcnt(n);
        int32_t  from = 0; /* The first moved item. */
        int32_t  len;
        uint16_t *idx = compact_area(n); /* Indices of the items in the directory. */
        NINC(n, compact);
        if (UNLIKELY(idx == NULL)) {
                return ERROR(-ENOMEM);
        }
        for (int32_t i = 0; i < hnr(n); ++i) {
                idx[hoff(n, i) / HISIZE] = i;
        }
        hindex_cut(n, 0);
        for (int32_t i = 0, live = 0, off = hstart(n); i < cnt; ++i, off += len) {
                len = hlen(n, n->data + off);
                if (hlive(n, i)) {
                        hindex_add(n, live++, to);
                        if (off != to) {
                                from = from ?: to;
                                memmove(n->data + to, n->data + off, len); /* Down: the elements still to visit are above. */
                                hat(n, idx[off / HISIZE])->off = to >> nscale(n);
                        }
                        to += len;
                }
        }
        cnt = hnr(n);
        htail_set(n, cnt);
        hheader(n)->cnt = cnt;
        if (cnt > 0) {
                memset(n->data + nsize(n) - (cnt - 1) / 8 - 1, 0xff, (cnt - 1) / 8 + 1);
                hlog(n, 0, cnt, cap);
        }
        hend_set(n, to, cap);
        ext_merge(&cap->ext[VAL], from ?: to, to);
        hshadow(n);
        return 0;
}

static int32_t heap_append(struct node *n, int32_t i, int32_t off, int32_t len, struct cap *cap) { /* As the i-th element. */
        htail_set(n, max_32(i + 1, hcnt(n)));
        hindex_cut(n, i / HSTEP + 1);
        hheader(n)->cnt = i + 1;
        hset(n, i, true);
        hlog(n, i, i + 1, cap);
        hend_set(n, off + len, cap);
        return off;
}

/* Replaces the holes [start, end), of the given total length, with an item and, if needed, a shorter hole. */
static int32_t heap_reuse(struct node *n, int32_t start, int32_t end, int32_t off, int32_t total, int32_t len, struct cap *cap) {
        int32_t rest = total - len;
        int32_t next = start + 1 + (rest > 0);
        int32_t cnt  = hcnt(n) + next - end;
        NINC(n, hole_reuse);
        htail_set(n, max_32(cnt, hcnt(n)));
        hmove(n, end, next, hcnt(n));
        if (rest > 0 || cnt != hcnt(n)) {
                hindex_cut(n, start / HSTEP + 1);
        }
        hheader(n)->cnt = cnt;
        hset(n, start, true);
        if (rest > 0) {
                hset(n, start + 1, false);
                *(struct hitem *)(n->data + off + len) = hhole(rest);
                ext_merge(&cap->ext[VAL], off + len, off + len + HISIZE);
        }
        hlog(n, start, next == end ? next : max_32(cnt, next), cap);
        return off;
}

/* Finds the space for an item of the given size, first fit. Leaves dir bytes in the gap. */
static int32_t heap_place(struct node *n, int32_t len, int32_t dir, struct cap *cap) {
        int32_t cnt = hcnt(n);
        int32_t gap = hgap(n) - dir - hgrow(n, cnt + 1);
        int32_t run = 0; /* The first of the current run of holes... */
        int32_t at  = hstart(n); /* ... and its offset. */
        int     result;
        if (gap >= len) {
                return heap_append(n, cnt, hend(n), len, cap);
        }
        NINC(n, hole_scan);
        HEAP_FOR(n, i, off) {
                hindex_add(n, i, off);
                if (i == cnt) {
                        if (off - at + gap >= len) {
                                return heap_append(n, run, at, len, cap);
                        }
                } else {
                        bool    live = hlive(n, i);
                        int32_t size = hlen(n, n->data + off);
                        if (live || off + size - at > HHOLE_MAX) {
                                if (gap >= 0 && (off - at == len || off - at >= len + HISIZE)) {
                                        return heap_reuse(n, run, i, at, off - at, len, cap);
                                }
                                run = i + live;
                                at  = off + (live ? size : 0);
                        }
                }
        }
        result = heap_compact(n, cap);
        if (UNLIKELY(result != 0)) {
                return ERROR(result);
        }
        ASSERT(hgap(n) >= len + dir + hgrow(n, hcnt(n) + 1));
        return heap_append(n, hcnt(n), hend(n), len, cap);
}

static void heap_put(struct node *n, int32_t off, const struct slot *s, struct cap *cap) {
        const struct t2_rec *rec = &s->rec;
        struct hitem *it   = n->data + off;
        int32_t       klen = buf_len(rec->key);
        int32_t       vlen = buf_len(rec->val);
        ASSERT(vlen <= VLEN_MAX);
        it->klen = klen;
        it->vlen = vlen | (s->ext ? VLEN_EXT : 0);
        memcpy(it->data,        rec->key->addr, klen);
        memcpy(it->data + klen, rec->val->addr, vlen);
        ext_merge(&cap->ext[VAL], off, off + HISIZE + klen + vlen);
}

static void heap_drop(struct node *n, int32_t at, struct cap *cap) {
        int32_t i = hordinal(n, at);
        ASSERT(hlive(n, i));
        hset(n, i, false);
        hlog(n, i, i + 1, cap);
}

static int heap_insert(struct slot *s, struct cap *cap) {
        int             idx  = s->idx;
        struct node    *n    = s->node;
        struct hheader *oh   = hheader(n);
        int32_t         len  = hsize(n, rec_len(&s->rec));
        struct hrec    *rec;
        int32_t         at;
        ASSERT(idx <= oh->nr);
        ASSERT(heap_invariant(n));
        NINC(n, insert);
        nrec(n, '+');
        if (!heap_can_insert(s)) {
                NINC(n, nospc);
                return -ENOSPC;
        }
        at = heap_place(n, len, HRSIZE, cap);
        if (UNLIKELY(at < 0)) {
                return at;
        }
        rec = hat(n, idx); /* heap_place() can move the directory. */
        lmove(n->data + hdirend(n), rec + 1, -HRSIZE);
        *rec = (struct hrec){ .off = at >> nscale(n) };
        heap_put(n, at, s, cap);
        heads_insert(n, idx, oh->nr, s->rec.key->addr, buf_len(s->rec.key));
        ++oh->nr;
        oh->used += len >> nscale(n);
        hshadow(n);
        update_utmost(n, hnr(n), idx);
        ASSERT(heap_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
        return 0;
}

/* The directory entry does not move. An item of the same size is overwritten. */
static int heap_replace(struct slot *s, struct cap *cap) {
        int             idx  = s->idx;
        struct node    *n    = s->node;
        struct hheader *oh   = hheader(n);
        int32_t         len  = hsize(n, rec_len(&s->rec));
        int32_t         old  = hlen(n, hitem(n, idx));
        int32_t         at   = hoff(n, idx);
        ASSERT(idx < oh->nr);
        ASSERT(heap_invariant(n));
        if (len != old) {
                if (nsize(n) - hused(n, oh->nr + 1) < len) { /* The old item is still there when the new one is written. */
                        NINC(n, nospc);
                        return -ENOSPC;
                }
                at = heap_place(n, len, 0, cap);
                if (UNLIKELY(at < 0)) {
                        return at;
                }
        }
        heap_put(n, at, s, cap);
        if (len != old) {
                heap_drop(n, hoff(n, idx), cap); /* heap_place() can move it. hordinal() can walk over the new item. */
                hat(n, idx)->off = at >> nscale(n);
        }
        oh->used += (len >> nscale(n)) - (old >> nscale(n));
        hshadow(n);
        heads_set(n, idx, s->rec.key->addr, buf_len(s->rec.key));
        update_utmost(n, hnr(n), idx);
        ASSERT(heap_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
        return 0;
}

static void heap_delete(struct slot *s, struct cap *cap) {
        int             idx  = s->idx;
        struct node    *n    = s->node;
        struct hheader *oh   = hheader(n);
        int32_t         dend = hdirend(n);
        ASSERT(idx < oh->nr);
        ASSERT(heap_invariant(n));
        NINC(n, delete);
        nrec(n, '-');
        oh->used -= hlen(n, hitem(n, idx)) >> nscale(n);
        heap_drop(n, hoff(n, idx), cap);
        move(n->data, dend, (void *)hat(n, idx) - n->data, HRSIZE);
        heads_delete(n, idx, oh->nr);
        --oh->nr;
        hshadow(n);
        update_utmost(n, hnr(n), idx);
        ASSERT(heap_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
}

static int32_t heap_free(const struct node *n) {
        return nsize(n) - hused(n, hnr(n));
}

static bool heap_can_merge(const struct node *n0, const struct node *n1) {
        return hused(n0, hnr(n0) + hnr(n1)) + (hheader(n1)->used << nscale(n1)) + hnr(n1) * HRSIZE <= nsize(n0);
}

static int heap_can_insert(const struct slot *s) {
        return nsize(s->node) - hused(s->node, hnr(s->node) + 1) >= hsize(s->node, rec_len(&s->rec)) + HRSIZE;
}

static bool heap_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add) {
        int32_t nr   = add->nr - del->nr;
        int32_t need = add->nr == 1 ? hsize(n, add->klen + add->vlen) :
                add->klen + add->vlen + add->nr * (HISIZE + MASK(nscale(n))); /* The padding is not known: assume the worst. */
        return nsize(n) - hused(n, hnr(n) + nr) >= need - (del->klen + del->vlen + del->nr * HISIZE) + nr * HRSIZE;
}

struct hsort {
        uint64_t      head;
        struct hitem *it;
};

static int hsort_cmp(const void *a0, const void *a1) {
        const struct hsort *h0 = a0;
        const struct hsort *h1 = a1;
        return (h0->head > h1->head) - (h0->head < h1->head) ?: mcmp(h0->it->data, h0->it->klen, h1->it->data, h1->it->klen);
}

/* The sequence comes from the disk and the log: check everything. n->ntype is not set yet. */
static int heap_walk(struct node *n, int32_t size, struct hsort *sort, int32_t *nr, int32_t *end, int32_t *used, int32_t *out, uint64_t *sum) {
        int32_t cnt = 0;
        int32_t off = hstart(n);
        hindex_cut(n, 0);
        *nr   = 0;
        *sum  = 0;
        *used = 0;
        while (true) {
                struct hitem *it = n->data + off;
                if (UNLIKELY(off + HEND > size - htail(cnt))) {
                        break;
                } else if (it->klen == HEAP_END) {
                        *end = off;
                        *out = cnt;
                        return 0;
                } else if (UNLIKELY(off + HISIZE > size || off + hlen(n, it) + HEND > size - htail(cnt + 1))) {
                        break;
                } else if (hlive_with(n->data + size, cnt)) {
                        if (sort != NULL) {
                                sort[*nr] = (struct hsort){ .head = hhead(it->data, it->klen), .it = it };
                        }
                        ++*nr;
                        *sum  += (uint64_t)off * off;
                        *used += hlen(n, it);
                }
                hindex_add(n, cnt, off);
                ++cnt;
                off += hlen(n, it);
        }
        return ERROR_INFO(-EBADMSG, "Corrupt heap element %i at %i.", cnt, off);
}

static int heap_rebuild(struct node *n, int32_t size) {
        struct hheader *oh   = n->data;
        struct hsort   *sort = mem_alloc(size / HISIZE * sizeof sort[0]);
        void           *dir;
        int32_t         nr;
        int32_t         end;
        int32_t         used;
        int32_t         cnt;
        uint64_t        sum;
        int             result;
        if (sort == NULL) {
                return ERROR(-ENOMEM);
        }
        result = heap_walk(n, size, sort, &nr, &end, &used, &cnt, &sum);
        if (result == 0 && end + HEND + nr * HRSIZE > size - htail(cnt)) {
                result = ERROR_INFO(-EBADMSG, "Corrupt heap node: nr: %i, end: %i.", nr, end);
        }
        if (result == 0) {
                dir = n->data + size - htail(cnt);
                qsort(sort, nr, sizeof sort[0], &hsort_cmp);
                for (int32_t i = 0; i < nr; ++i) {
                        if (i > 0 && hsort_cmp(&sort[i - 1], &sort[i]) == 0) {
                                result = ERROR_INFO(-EBADMSG, "Duplicate heap key: %i of %i.", i, nr);
                                break;
                        }
                        hat_with(dir, i)->off = ((void *)sort[i].it - n->data) >> nscale(n);
                }
        }
        mem_free(sort);
        if (result == 0) {
                oh->nr   = nr;
                oh->end  = end >> nscale(n);
                oh->used = used >> nscale(n);
                oh->tail = htail(cnt) / HWORD;
                oh->cnt  = cnt;
        }
        return result;
}

static int heap_validate(struct node *n, int32_t size) { /* Checks everything that updates rely on. */
        struct hheader *oh   = n->data;
        void           *dir  = n->data + size - oh->tail * HWORD;
        uint64_t        got  = 0;
        uint64_t        sum;
        int32_t         nr;
        int32_t         end;
        int32_t         used;
        int32_t         cnt;
        int             result;
        result = heap_walk(n, size, NULL, &nr, &end, &used, &cnt, &sum);
        if (UNLIKELY(result != 0)) {
                return result;
        }
        if (UNLIKELY(oh->nr != nr || hend(n) != end)) {
                return ERROR_INFO(-EBADMSG, "Corrupt heap header: nr: %i, end: %i.", oh->nr, oh->end);
        }
        if (UNLIKELY(oh->cnt != cnt)) {
                return ERROR_INFO(-EBADMSG, "Corrupt heap header: cnt: %i (%i).", oh->cnt, cnt);
        }
        if (UNLIKELY(oh->used != used >> nscale(n) || oh->tail * HWORD < htail(cnt) ||
                     end + HEND + nr * HRSIZE > size - oh->tail * HWORD)) {
                return ERROR_INFO(-EBADMSG, "Corrupt heap header: used: %i, tail: %i.", oh->used, oh->tail);
        }
        /*
         * The directory must have the live items, each once. Compare the sums of the squares of the offsets: unlike the total
         * length, they differ when an entry refers to another item, to a hole or inside of an item. The order is not checked.
         */
        for (int32_t i = 0; i < nr; ++i) {
                uint64_t off = hat_with(dir, i)->off << nscale(n);
                got += off * off;
        }
        return LIKELY(got == sum) ? 0 : ERROR_INFO(-EBADMSG, "Corrupt heap directory: %"PRIx64" (%"PRIx64").", got, sum);
}

static int heap_load(struct node *n, const struct t2_node_type *nt) {
        int32_t size   = 1 << nt->shift;
        int     result = UNLIKELY(hheader(n)->tail == HEAP_STALE) ? heap_rebuild(n, size) : heap_validate(n, size);
        if (UNLIKELY(result != 0)) {
                hindex_fini(n); /* get() does not set ->ntype, hence, heap_fini() is not called. */
        }
        return result;
}

static int heap_make(struct node *n, struct cap *cap) {
        hheader(n)->tail = 0;
        hheader(n)->nr   = 0;
        hheader(n)->used = 0;
        hheader(n)->cnt  = 0;
        hend_set(n, hstart(n), cap);
        if (TRANSACTIONS) {
                cap->ext[HDR].start = 0;
                cap->ext[HDR].end = HHSIZE;
        }
        ASSERT(heap_invariant(n));
        NINC(n, make);
        return 0;
}

static void heap_replay(struct node *n) {
        hheader(n)->tail = HEAP_STALE;
}

static void heap_get(struct slot *s) {
        struct node  *n  = s->node;
        struct hitem *it = hitem(n, s->idx);
        s->rec.key->addr = it->data;
        s->rec.key->len  = it->klen;
        s->rec.val->addr = it->data + it->klen;
        s->rec.val->len  = hvlen(it);
        s->ext = it->vlen & VLEN_EXT;
        NINC(n, recget);
}

static int32_t heap_nr_nolock(const struct node *n) {
        return min_32(hnr(n), (nsize(n) - HHSIZE) / HRSIZE);
}

static void heap_get_nolock(struct slot *s) {
        struct node  *n    = s->node;
        uint32_t      mask = nsize(n) - 1;
        struct hitem *it   = hitem_clip(n, htop(n), s->idx, mask);
        s->rec.key->addr = it->data;
        s->rec.key->len  = it->klen;
        buf_clip(s->rec.key, mask, n->data);
        s->rec.val->addr = it->data + it->klen;
        s->rec.val->len  = hvlen(it);
        s->ext = it->vlen & VLEN_EXT;
        buf_clip(s->rec.val, mask, n->data);
}

static bool heap_check(struct node *n) {
        return ncheck(n);
}

static void heap_print(struct node *n) {
        int32_t size = nsize(n);
        header_print(n);
        for (int32_t i = 0; i < hnr(n); ++i) {
                struct hitem *it = hitem(n, i);
                printf("        %4d %4d %4d %4d: ", i, hoff(n, i), it->klen, it->vlen);
                range_print(n->data, size, it->data, it->klen);
                printf(" ");
                range_print(n->data, size, it->data + it->klen, hvlen(it));
                printf("\n");
        }
}

static void heap_fini(struct node *n) {
        SET0(hheader(n));
        hindex_fini(n);
}

static int32_t heap_nr(const struct node *n) {
        return hnr(n);
}

static int hkeycmp(struct node *n, int32_t top, int32_t idx, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        struct hitem *it    = hitem_clip(n, top, idx, mask);
        int32_t       koff  = ((void *)it->data - n->data + prefix) & mask;
        int32_t       ksize = min_32((it->klen - prefix) & mask, mask + 1 - koff);
        return mcmp(n->data + koff, ksize, key + prefix, klen - prefix);
}

static int hkeycmph(struct node *n, int32_t top, const struct heads *hb, int32_t idx, uint64_t head, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        if (hb != NULL && LIKELY((uint32_t)idx < (uint32_t)hb->cap)) { /* Compare heads, see heads_update(). */
                uint64_t h = READ_ONCE(hb->h[idx]);
                if (LIKELY(h != head)) {
                        CINC(heads_hit);
                        return h < head ? -1 : +1;
                }
        }
        CINC(heads_miss);
        return hkeycmp(n, top, idx, prefix, key, klen, mask);
}

static bool heap_search(struct node *n, struct path *p, struct slot *out) {
        struct t2_rec  *rec   = p->rec;
        bool            found = false;
        int             low   = rec_first(n) - 1; /* The rest of a split record is not searched. */
        int             l     = low;
        void           *kaddr = rec->key->addr;
        int32_t         klen  = rec->key->len;
        int             cmp   = -1;
        uint32_t        mask  = nsize(n) - 1;
        int32_t         plen  = 0;
        int32_t         nr    = hnr(n);
        int32_t         top   = htop(n);
        int             delta = nr - low;
        struct heads   *hb;
        uint64_t        head  = 0;
        int32_t         span;
        ASSERT((nsize(n) & mask) == 0);
        ASSERT(((uint64_t)n->data & mask) == 0);
        if (UNLIKELY(nr == 0)) {
                goto here;
        } else if (LIKELY(n->radix != NULL && n->radix->prefix.len != -1)) {
                int16_t ch;
                plen = n->radix->prefix.len;
                cmp = memcmp(n->radix->prefix.addr, kaddr, min_32(plen, klen)) ?: klen < plen ? +1 : 0;
                if (UNLIKELY(cmp != 0)) {
                        l = cmp > 0 ? low : nr - 1;
                        goto here;
                }
                ch = LIKELY(klen > plen) ? ((uint8_t *)kaddr)[plen] : -1;
                l     = n->radix->idx[ch].l;
                delta = n->radix->idx[ch].delta;
                if (UNLIKELY(l <= low)) {
                        goto here;
                }
                hb = heads_get(n, plen, kaddr, klen, &head);
                cmp = hkeycmph(n, top, hb, l, head, plen, kaddr, klen, mask);
                if (cmp > 0) {
                        l--;
                } else if (cmp == 0) {
                        found = true;
                        goto here;
                }
                l = max_32(min_32(nr - 1, l), low);
                delta = min_32(delta, nr - l);
        } else {
                hb = heads_get(n, 0, kaddr, klen, &head);
        }
        node_counters(n, p, &out->rec, heap_free(n), nr, l, delta);
        span = 1 << ilog2(delta);
        if (span != delta && hkeycmph(n, top, hb, l + span, head, plen, kaddr, klen, mask) <= 0) {
                l += delta - span;
        }
#define RANGE(x, prefetchp)                                                  \
        case 1 << (x):                                                       \
                span >>= 1;                                                  \
                if (prefetchp) {                                             \
                        __builtin_prefetch(hb != NULL ? (void *)&hb->h[l + span + (span >> 1)] : (void *)hrec_clip(n, top, l + span + (span >> 1), mask)); \
                        __builtin_prefetch(hb != NULL ? (void *)&hb->h[l + span - (span >> 1)] : (void *)hrec_clip(n, top, l + span - (span >> 1), mask)); \
                }                                                            \
                cmp = hkeycmph(n, top, hb, l + span, head, plen, kaddr, klen, mask); \
                if (cmp <= 0) {                                              \
                        l += span;                                           \
                        if (cmp == 0) {                                      \
                                found = true;                                \
                                goto here;                                   \
                        }                                                    \
                }                                                            \
                __attribute__((fallthrough));
        switch (span) {
        default:
                IMMANENTISE("Impossible span: %i.", span);
                RANGE(16,  true)
                RANGE(15,  true)
                RANGE(14,  true)
                RANGE(13,  true)
                RANGE(12,  true)
                RANGE(11,  true)
                RANGE(10,  true)
                RANGE( 9,  true)
                RANGE( 8,  true)
                RANGE( 7,  true)
                RANGE( 6,  true)
                RANGE( 5,  true)
                RANGE( 4, false)
                RANGE( 3, false)
                RANGE( 2, false)
                RANGE( 1, false)
        case 1:
                ;
        }
#undef RANGE
 here:
        out->idx = l;
        if (0 <= l && l < nr) {
                struct t2_buf *key  = out->rec.key;
                struct t2_buf *val  = out->rec.val;
                void          *orig = n->data;
                struct hitem  *it   = hitem_clip(n, top, l, mask);
                key->addr = it->data;
                key->len  = it->klen;
                buf_clip(key, mask, orig);
                val->addr = it->data + it->klen;
                val->len  = hvlen(it);
                out->ext  = it->vlen & VLEN_EXT;
                buf_clip(val, mask, orig);
                nrec(n, found ? '!' : '/');
        }
        return found;
}

static struct node_type_ops heap_ops = {
        .insert     = &heap_insert,
        .delete     = &heap_delete,
        .replace    = &heap_replace,
        .get        = &heap_get,
        .load       = &heap_load,
        .check      = &heap_check,
        .make       = &heap_make,
        .print      = &heap_print,
        .fini       = &heap_fini,
        .search     = &heap_search,
        .can_merge  = &heap_can_merge,
        .can_insert = &heap_can_insert,
        .can_fit    = &heap_can_fit,
        .nr         = &heap_nr,
        .free       = &heap_free,
        .nr_nolock  = &heap_nr_nolock,
        .get_nolock = &heap_get_nolock,
        .replay     = &heap_replay,
        .inline_max = VLEN_MAX
};

/* @internal */

/*
 * The format of internal nodes is optimised for lookups and for the size of the log.
 *
 *     | iheader | key | key | ... | key | free | slot | ... | slot | slot |
 *
 * Keys and slots are in the order of insertion, which appends one of each. Deletion clears the address in the slot: ->koff
 * stays, because a key ends where the key of the next slot starts. Cleared slots and their keys are removed by compaction,
 * in place, when there is no space to append, except that the cleared slots at the end are removed at once.
 *
 * The order of keys is kept in memory: iorder has the indices of the slots with addresses, sorted by key. It is built on
 * load, after which there is no way to work without it, hence, it is allocated in advance, for as many slots as fit in the
 * node. As the radixmap and the heads, it stays with the struct node when that is recycled, because of racing readers.
 *
 * In a large node, keys are aligned, see nscale(). There, the last byte before the next key is the length of the padding,
 * without this byte.
 *
 * Lookup finds the position in the heads (see heads_update()), then goes to iorder and to the slot.
 */

struct iheader {
        struct header head;
        uint16_t      nr;  /* Number of slots, including the cleared ones. */
        uint16_t      end; /* Offset of the end of the last key, in units, see nscale(). */
};

struct islot {
        uint16_t koff; /* In units. */
        taddr_t  addr; /* 0: cleared. */
} PACKED;

struct iorder {
        int32_t  nr;    /* Number of records. */
        int32_t  dead;  /* Size of the cleared slots and their keys. */
        uint16_t idx[];
};

enum {
        IHSIZE = SOF(struct iheader),
        ISSIZE = SOF(struct islot)
};

SASSERT(sizeof(struct islot) == 10);
SASSERT(TADDR_MIN_SHIFT + TADDR_SIZE_MASK - 16 <= 8); /* The length of the padding is one byte. */

static struct iheader *iheader(const struct node *n) {
        return n->data;
}

static struct islot *islot_with(void *terminus, int32_t i) {
        return (struct islot *)terminus - i - 1;
}

static struct islot *islot(const struct node *n, int32_t i) {
        return islot_with(n->data + nsize(n), i);
}

static struct islot *islot_clip(const struct node *n, int32_t i, uint32_t mask) { /* For racing readers. */
        return n->data + min_32((mask + 1 - (i + 1) * ISSIZE) & mask, mask + 1 - ISSIZE);
}

static int32_t istart(const struct node *n) { /* Of the keys. */
        return nalign(n, IHSIZE);
}

static int32_t iend(const struct node *n) {
        return iheader(n)->end << nscale(n);
}

static int32_t ikoff(const struct node *n, int32_t i) {
        return islot(n, i)->koff << nscale(n);
}

static int32_t ikend(const struct node *n, int32_t i) { /* With the padding. */
        return i + 1 < iheader(n)->nr ? ikoff(n, i + 1) : iend(n);
}

static int32_t ispace(const struct node *n, int32_t i) { /* Taken by the key of the i-th slot, which can be cleared. */
        return ikend(n, i) - ikoff(n, i);
}

static int32_t ineed(const struct node *n, int32_t klen) { /* The space for a key. */
        return LIKELY(nscale(n) == 0) ? klen : nalign(n, klen + 1);
}

static int32_t ipad(const struct node *n, int32_t end) { /* Of the key with the given end. */
        return LIKELY(nscale(n) == 0) ? 0 : ((uint8_t *)n->data)[end - 1] + 1;
}

static int32_t iklen(const struct node *n, int32_t i) {
        int32_t end = ikend(n, i);
        return end - ipad(n, end) - ikoff(n, i);
}

static int32_t iorder_cap(int32_t size) {
        return size / ISSIZE;
}

static int32_t iorder_at(const struct node *n, int32_t idx, uint32_t mask) { /* For racing readers. */
        const struct iorder *o = rcu_dereference(n->order);
        return LIKELY(o != NULL && (uint32_t)idx < (uint32_t)iorder_cap(mask + 1)) ? READ_ONCE(o->idx[idx]) : 0;
}

static int iorder_init(struct node *n, int32_t size) {
        if (n->order == NULL) {
                struct iorder *o = mem_alloc(sizeof *o + iorder_cap(size) * sizeof o->idx[0]);
                if (UNLIKELY(o == NULL)) {
                        return ERROR(-ENOMEM);
                }
                rcu_assign_pointer(n->order, o);
        }
        n->order->nr   = 0;
        n->order->dead = 0;
        return 0;
}

static bool internal_valid(const struct node *n, int32_t size) { /* n->ntype can be not set yet. */
        const struct iheader *ih    = iheader(n);
        int32_t               start = istart(n);
        int32_t               end   = iend(n);
        if (end < start || end + ih->nr * ISSIZE > size) {
                return false;
        }
        for (int32_t i = ih->nr - 1; i >= 0; --i) {
                int32_t koff = islot_with(n->data + size, i)->koff << nscale(n);
                if (koff < start || koff + ineed(n, 0) > end || koff + ipad(n, end) > end) {
                        return false;
                }
                end = koff;
        }
        return end == start;
}

static bool internal_invariant(const struct node *n) {
        const struct heads  *hb   = n->heads;
        const struct iorder *o    = n->order;
        int32_t              nr   = iheader(n)->nr;
        int32_t              live = 0;
        int32_t              dead = 0;
        uint8_t              seen[nr + 1]; /* VLA. */
        if (!internal_valid(n, nsize(n)) || o == NULL || o->nr > nr) {
                return false;
        }
        memset(seen, 0, sizeof seen);
        for (int32_t i = 0; i < nr; ++i) {
                if (islot(n, i)->addr != 0) {
                        ++live;
                } else {
                        dead += ISSIZE + ispace(n, i);
                }
        }
        for (int32_t i = 0; i < o->nr; ++i) {
                int32_t x = o->idx[i];
                if (x >= nr || islot(n, x)->addr == 0 || seen[x]++ != 0) {
                        return false;
                }
                if (hb != NULL && hb->valid &&
                    (i >= hb->cap || hb->h[i] != heads_head(hb, n->data + ikoff(n, x), iklen(n, x)))) {
                        return false;
                }
        }
        return live == o->nr && dead == o->dead && (nr == 0 || islot(n, nr - 1)->addr != 0);
}

static int32_t igap(const struct node *n) { /* Between the keys and the slots. */
        return nsize(n) - iend(n) - iheader(n)->nr * ISSIZE;
}

static int32_t internal_free(const struct node *n) { /* As if compacted. */
        return igap(n) + n->order->dead;
}

static int32_t internal_nr(const struct node *n) {
        const struct iorder *o = rcu_dereference(n->order);
        return LIKELY(o != NULL) ? READ_ONCE(o->nr) : 0; /* NULL only for a racing reader. */
}

static bool internal_can_merge(const struct node *n0, const struct node *n1) {
        return internal_free(n0) >= nsize(n1) - istart(n1) - internal_free(n1);
}

static int internal_can_insert(const struct slot *s) {
        return internal_free(s->node) >= ineed(s->node, buf_len(s->rec.key)) + ISSIZE;
}

static bool internal_can_fit(const struct node *n, const struct rec_batch *del, const struct rec_batch *add) {
        int32_t need = add->nr == 1 ? ineed(n, add->klen) :
                add->klen + (nscale(n) > 0 ? add->nr << nscale(n) : 0); /* The padding is not known: assume the worst. */
        return internal_free(n) >= need - del->klen + (add->nr - del->nr) * ISSIZE;
}

static void ilog(struct node *n, enum ext_id id, int32_t start, int32_t end, struct cap *cap) { /* The slots [start, end). */
        ext_merge(&cap->ext[id], nsize(n) - end * ISSIZE, nsize(n) - start * ISSIZE);
}

/* Slides the remaining keys and slots over the cleared ones. Those before the first cleared slot do not move. */
static void internal_compact(struct node *n, struct cap *cap) {
        struct iheader *ih    = iheader(n);
        struct iorder  *o     = n->order;
        int32_t         nr    = ih->nr;
        int32_t         to    = 0;
        int32_t         end   = istart(n);
        int32_t         first = -1;
        int32_t         start = 0;
        int32_t         words = nr / 64 + 1;
        uint64_t        hole[words]; /* VLA: the cleared slots... */
        uint16_t        sum[words];  /* ... and their number below each word. */
        memset(hole, 0, sizeof hole);
        for (int32_t i = 0; i < nr; ++i) {
                struct islot slot = *islot(n, i);
                int32_t      klen = ispace(n, i); /* The next slot is not overwritten yet. */
                if (slot.addr == 0) {
                        hole[i / 64] |= 1ull << (i % 64);
                        if (first < 0) {
                                first = to;
                                start = end;
                        }
                        continue;
                } else if (first >= 0) {
                        memmove(n->data + end, n->data + (slot.koff << nscale(n)), klen);
                        *islot(n, to) = (struct islot){ .koff = end >> nscale(n), .addr = slot.addr };
                }
                ++to;
                end += klen;
        }
        for (int32_t w = 0, count = 0; w < words; ++w) {
                sum[w] = count;
                count += __builtin_popcountll(hole[w]);
        }
        for (int32_t i = 0; i < o->nr; ++i) {
                int32_t x = o->idx[i];
                o->idx[i] = x - sum[x / 64] - __builtin_popcountll(hole[x / 64] & ((1ull << (x % 64)) - 1));
        }
        ASSERT(first >= 0 && to == o->nr);
        ih->nr  = to;
        ih->end = end >> nscale(n);
        o->dead = 0;
        ext_merge(&cap->ext[HDR], SOF(struct header), IHSIZE);
        ext_merge(&cap->ext[KEY], start, end);
        ilog(n, DIR, first, to, cap);
        NINC(n, compact);
}

static void iadd(struct node *n, int32_t idx, const struct t2_rec *rec, struct cap *cap) {
        struct iheader *ih   = iheader(n);
        struct iorder  *o    = n->order;
        int32_t         klen = buf_len(rec->key);
        int32_t         need = ineed(n, klen);
        struct islot    slot = {};
        int32_t         koff;
        ASSERT(buf_len(rec->val) <= SOF(slot.addr)); /* Without the high zeroes, see addr_buf(). */
        if (UNLIKELY(igap(n) < need + ISSIZE)) {
                internal_compact(n, cap);
        }
        ASSERT(igap(n) >= need + ISSIZE && o->nr < iorder_cap(nsize(n)));
        koff      = iend(n); /* After compaction. */
        slot.koff = ih->end;
        memcpy(&slot.addr, rec->val->addr, buf_len(rec->val));
        ASSERT(slot.addr != 0);
        memcpy(n->data + koff, rec->key->addr, klen);
        if (need > klen) {
                ((uint8_t *)n->data)[koff + need - 1] = need - klen - 1;
        }
        *islot(n, ih->nr) = slot;
        memmove(&o->idx[idx + 1], &o->idx[idx], (o->nr - idx) * sizeof o->idx[0]);
        o->idx[idx] = ih->nr;
        ++o->nr;
        ext_merge(&cap->ext[HDR], SOF(struct header), IHSIZE);
        ext_merge(&cap->ext[KEY], koff, koff + need);
        ilog(n, DIR, ih->nr, ih->nr + 1, cap);
        ++ih->nr;
        ih->end += need >> nscale(n);
}

static void idel(struct node *n, int32_t idx, struct cap *cap) {
        struct iheader *ih = iheader(n);
        struct iorder  *o  = n->order;
        int32_t         x  = o->idx[idx];
        o->dead += ISSIZE + ispace(n, x);
        --o->nr;
        memmove(&o->idx[idx], &o->idx[idx + 1], (o->nr - idx) * sizeof o->idx[0]);
        if (x + 1 < ih->nr) {
                islot(n, x)->addr = 0;
                ilog(n, VAL, x, x + 1, cap); /* Far from the slots that iadd() logs. */
        } else {
                do {
                        o->dead -= ISSIZE + ispace(n, ih->nr - 1);
                        ih->end  = islot(n, ih->nr - 1)->koff;
                        --ih->nr;
                } while (ih->nr > 0 && islot(n, ih->nr - 1)->addr == 0);
                ext_merge(&cap->ext[HDR], SOF(struct header), IHSIZE);
        }
}

static int internal_insert(struct slot *s, struct cap *cap) {
        int          idx = s->idx;
        struct node *n   = s->node;
        ASSERT(0 <= idx && idx <= n->order->nr);
        ASSERT(internal_invariant(n));
        NINC(n, insert);
        nrec(n, '+');
        if (UNLIKELY(!internal_can_insert(s))) {
                NINC(n, nospc);
                return -ENOSPC;
        }
        iadd(n, idx, &s->rec, cap);
        heads_insert(n, idx, n->order->nr - 1, s->rec.key->addr, buf_len(s->rec.key));
        update_utmost(n, n->order->nr, idx);
        ASSERT(internal_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
        return 0;
}

static void internal_delete(struct slot *s, struct cap *cap) {
        int          idx = s->idx;
        struct node *n   = s->node;
        ASSERT(0 <= idx && idx < n->order->nr);
        ASSERT(internal_invariant(n));
        NINC(n, delete);
        nrec(n, '-');
        idel(n, idx, cap);
        heads_delete(n, idx, n->order->nr + 1);
        update_utmost(n, n->order->nr, idx);
        ASSERT(internal_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
}

static int internal_replace(struct slot *s, struct cap *cap) {
        int          idx = s->idx;
        struct node *n   = s->node;
        ASSERT(0 <= idx && idx < n->order->nr);
        ASSERT(internal_invariant(n));
        if (UNLIKELY(internal_free(n) < ineed(n, buf_len(s->rec.key)) - ispace(n, n->order->idx[idx]))) {
                NINC(n, nospc);
                return -ENOSPC;
        }
        idel(n, idx, cap);
        iadd(n, idx, &s->rec, cap);
        heads_set(n, idx, s->rec.key->addr, buf_len(s->rec.key));
        update_utmost(n, n->order->nr, idx);
        ASSERT(internal_invariant(n));
        EXPENSIVE_ASSERT(is_sorted(n));
        return 0;
}

static void internal_get(struct slot *s) {
        struct node  *n    = s->node;
        int32_t       x    = n->order->idx[s->idx];
        struct islot *slot = islot(n, x);
        s->rec.key->addr = n->data + ikoff(n, x);
        s->rec.key->len  = iklen(n, x);
        s->rec.val->addr = &slot->addr;
        s->rec.val->len  = SOF(slot->addr);
        NINC(n, recget);
}

static int32_t internal_nr_nolock(const struct node *n) {
        return min_32(internal_nr(n), iorder_cap(nsize(n)));
}

static void ikey_clip(const struct node *n, int32_t x, uint32_t mask, struct t2_buf *key) { /* Of the x-th slot. */
        const struct iheader *ih    = iheader(n);
        int32_t               scale = nscale(n);
        int32_t               koff  = islot_clip(n, x, mask)->koff << scale;
        int32_t               end   = (x + 1 < ih->nr ? islot_clip(n, x + 1, mask)->koff : ih->end) << scale;
        if (UNLIKELY(scale > 0)) {
                end -= ((uint8_t *)n->data)[(end - 1) & mask] + 1; /* See ipad(). */
        }
        key->addr = n->data + koff;
        key->len  = end - koff;
        buf_clip(key, mask, n->data);
}

static void internal_get_nolock(struct slot *s) {
        struct node *n    = s->node;
        uint32_t     mask = nsize(n) - 1;
        int32_t      x    = iorder_at(n, s->idx, mask);
        ikey_clip(n, x, mask, s->rec.key);
        s->rec.val->addr = &islot_clip(n, x, mask)->addr;
        s->rec.val->len  = SOF(taddr_t);
}

struct isort {
        uint64_t head;
        void    *key;
        uint16_t klen;
        uint16_t idx;
};

static int isort_cmp(const void *a0, const void *a1) {
        const struct isort *s0 = a0;
        const struct isort *s1 = a1;
        return (s0->head > s1->head) - (s0->head < s1->head) ?: mcmp(s0->key, s0->klen, s1->key, s1->klen);
}

static int internal_load(struct node *n, const struct t2_node_type *nt) { /* n->ntype is not set yet. */
        struct iheader *ih       = n->data;
        int32_t         size     = 1 << nt->shift;
        void           *terminus = n->data + size;
        int32_t         end      = iend(n);
        struct iorder  *o;
        struct isort   *sort;
        int             result;
        if (UNLIKELY(!internal_valid(n, size))) {
                return ERROR_INFO(-EBADMSG, "Corrupt internal node: nr: %i, end: %i.", ih->nr, ih->end);
        }
        result = iorder_init(n, size);
        if (UNLIKELY(result != 0)) {
                return result;
        }
        sort = mem_alloc((ih->nr + 1) * sizeof sort[0]);
        if (UNLIKELY(sort == NULL)) {
                return ERROR(-ENOMEM);
        }
        o = n->order;
        for (int32_t i = ih->nr - 1; i >= 0; --i) {
                struct islot *slot = islot_with(terminus, i);
                int32_t       koff = slot->koff << nscale(n);
                int32_t       klen = end - ipad(n, end) - koff;
                void         *key  = n->data + koff;
                if (LIKELY(slot->addr != 0)) {
                        sort[o->nr++] = (struct isort){ .head = hhead(key, klen), .key = key, .klen = klen, .idx = i };
                } else {
                        o->dead += ISSIZE + end - koff;
                }
                end = koff;
        }
        qsort(sort, o->nr, sizeof sort[0], &isort_cmp);
        for (int32_t i = 0; i < o->nr; ++i) {
                if (UNLIKELY(i > 0 && isort_cmp(&sort[i - 1], &sort[i]) == 0)) {
                        result = ERROR_INFO(-EBADMSG, "Duplicate internal key: %i of %i.", i, o->nr);
                        o->nr = 0;
                        break;
                }
                o->idx[i] = sort[i].idx;
        }
        mem_free(sort);
        return result;
}

static bool internal_check(struct node *n) {
        return ncheck(n);
}

static int internal_make(struct node *n, struct cap *cap) {
        int result = iorder_init(n, nsize(n));
        if (LIKELY(result == 0)) {
                iheader(n)->nr  = 0;
                iheader(n)->end = istart(n) >> nscale(n);
                ext_merge(&cap->ext[HDR], 0, IHSIZE);
                ASSERT(internal_invariant(n));
                NINC(n, make);
        }
        return result;
}

static void internal_print(struct node *n) {
        nprint(n);
}

static void internal_fini(struct node *n) {
        SET0(iheader(n));
        if (n->order != NULL) {
                n->order->nr = 0;
        }
}

static int ikeycmp(struct node *n, int32_t idx, int32_t prefix, void *key, int32_t klen, uint32_t mask) {
        struct t2_buf k;
        ikey_clip(n, iorder_at(n, idx, mask), mask, &k);
        CINC(heads_miss);
        prefix = min_32(prefix, k.len); /* Shorter only when racing. */
        return mcmp(k.addr + prefix, k.len - prefix, key + prefix, klen - prefix);
}

/*
 * The result is between l and l + delta: the key at l, if any, is not greater than the target and the key at l + delta, if
 * any, is greater. First, bisects the heads, without looking at the keys. Keys are only compared when their heads are equal
 * to the head of the target, or when there are no heads.
 */
static bool internal_search(struct node *n, struct path *p, struct slot *out) {
        struct t2_rec   *rec   = p->rec;
        void            *kaddr = rec->key->addr;
        int32_t          klen  = rec->key->len;
        uint32_t         mask  = nsize(n) - 1;
        struct radixmap *m     = n->radix;
        bool             found = false;
        int32_t          nr    = internal_nr_nolock(n);
        int32_t          l     = -1;
        int32_t          delta = nr + 1;
        int32_t          plen  = 0;
        uint64_t         head  = 0;
        struct heads    *hb;
        ASSERT(((uint64_t)n->data & mask) == 0);
        if (UNLIKELY(nr == 0)) {
                goto here;
        }
        if (LIKELY(m != NULL && m->prefix.len != -1)) {
                int     cmp;
                int16_t ch;
                plen = m->prefix.len;
                cmp = memcmp(m->prefix.addr, kaddr, min_32(plen, klen)) ?: klen < plen ? +1 : 0;
                if (UNLIKELY(cmp != 0)) {
                        l = cmp > 0 ? -1 : nr - 1;
                        goto here;
                }
                ch = LIKELY(klen > plen) ? ((uint8_t *)kaddr)[plen] : -1;
                l = m->idx[ch].l;
                if (UNLIKELY(l < 0)) {
                        goto here;
                }
                delta = m->idx[ch].delta + 1;
                l = min_32(l, nr) - 1; /* The key at idx[ch].l can be greater. */
                delta = min_32(delta, nr - l);
        }
        hb = heads_get(n, plen, kaddr, klen, &head);
        node_counters(n, p, &out->rec, internal_free(n), nr, l, delta);
        if (LIKELY(hb != NULL && l + delta <= hb->cap)) {
                int32_t end = l + delta;
                while (delta > 1) {
                        int32_t half = delta / 2;
                        l += READ_ONCE(hb->h[l + half]) < head ? half : 0;
                        delta -= half;
                }
                if (LIKELY(l + 1 >= end || READ_ONCE(hb->h[l + 1]) != head)) {
                        CINC(heads_hit);
                        goto here;
                }
                delta = end - l;
        } else {
                hb = NULL;
        }
        while (delta > 1) {
                int32_t half = delta / 2;
                int     cmp  = hb != NULL && READ_ONCE(hb->h[l + half]) != head ? +1 : ikeycmp(n, l + half, plen, kaddr, klen, mask);
                if (cmp > 0) {
                        delta = half;
                } else {
                        l     += half;
                        delta -= half;
                        if (cmp == 0) {
                                found = true;
                                break;
                        }
                }
        }
 here:
        out->idx = l;
        if (0 <= l && l < nr) {
                internal_get_nolock(out);
                nrec(n, found ? '!' : '/');
        }
        return found;
}

static struct node_type_ops internal_ops = {
        .insert     = &internal_insert,
        .delete     = &internal_delete,
        .replace    = &internal_replace,
        .get        = &internal_get,
        .load       = &internal_load,
        .check      = &internal_check,
        .make       = &internal_make,
        .print      = &internal_print,
        .fini       = &internal_fini,
        .search     = &internal_search,
        .can_merge  = &internal_can_merge,
        .can_insert = &internal_can_insert,
        .can_fit    = &internal_can_fit,
        .nr         = &internal_nr,
        .free       = &internal_free,
        .nr_nolock  = &internal_nr_nolock,
        .get_nolock = &internal_get_nolock
};

/* @wal */

#if ON_DARWIN
static int fd_sync(int fd) {
        return fcntl(fd, F_FULLFSYNC, 0) < 0 ? ERROR(-errno) : 0;
}

static int fd_prune(int fd, uint64_t start, uint64_t len) {
        struct fpunchhole hole = {
                .fp_offset = start,
                .fp_length = len
        };
        return fcntl(fd, F_PUNCHHOLE, &hole) ? ERROR(-errno) : 0;
}

static int fd_barrier(int fd) {
        return fcntl(fd, F_BARRIERFSYNC, 0) ? ERROR(-errno) : 0;
}

#elif ON_LINUX
static int fd_sync(int fd) {
        return fdatasync(fd) ? ERROR(-errno) : 0;
}

static int fd_prune(int fd, uint64_t start, uint64_t len) {
        return fallocate(fd, FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE, start, len) ? ERROR(-errno) : 0;
}

static int fd_barrier(int fd) {
        return fd_sync(fd) ? ERROR(-errno) : 0;
}

#endif

#if TRANSACTIONS

void t2_lsnset(struct t2_node *node, lsn_t lsn) {
        struct node *n = (void *)node;
        ASSERT(lsn >= n->lsn_hi);
        ASSERT(lsn >= n->lsn_lo);
        ASSERT(lsn != 0);
        n->lsn_hi = lsn;
        if (n->lsn_lo == 0) {
                n->lsn_lo = lsn;
        }
        ASSERT(n->lsn_lo <= n->lsn_hi);
}

lsn_t t2_lsnget(const struct t2_node *node) {
        struct node *n = (void *)node;
        return n->lsn_hi;
}

taddr_t t2_addr(const struct t2_node *node) {
        struct node *n = (void *)node;
        return n->addr;
}

struct t2_node *t2_apply(struct t2 *mod, const struct t2_txrec *txr) { /* Replay: txr comes from the log. */
        if (UNLIKELY(!taddr_is_valid(txr->addr) || txr->off < 0 || txr->part.len < 0 ||
                     txr->off > taddr_ssize(txr->addr) - txr->part.len)) {
                return EPTR(ERROR_INFO(-EIO, "Update out of the node: %"PRIx64" %i.", txr->addr, txr->off));
        } else if (LIKELY(IS_IN(txr->ntype, mod->ntypes) && mod->ntypes[txr->ntype] != NULL &&
                          ntype_fits(mod->ntypes[txr->ntype], txr->addr))) {
                struct node *n = take(mod, txr->addr, mod->ntypes[txr->ntype]);
                if (EISOK(n)) {
                        int result = lock(n, WRITE);
                        if (LIKELY(result == 0)) {
                                if (UNLIKELY(n->flags & HEARD_BANSHEE)) { /* Evicted before it was locked, see put_final(). */
                                        unlock_unsafe(n, true); /* Replayed, but not loaded: see cache_load(). */
                                        put(n);
                                        return t2_apply(mod, txr);
                                }
                                memcpy(n->data + txr->off, txr->part.addr, txr->part.len);
                                if (NCALLD(n, replay) != NULL) {
                                        NCALLD(n, replay(n));
                                }
                                return (void *)n; /* Return locked. */
                        } else {
                                return EPTR(result);
                        }
                } else {
                        return EPTR(n);
                }
        } else {
                return EPTR(-EIO);
        }
}

struct wal_tx {
        struct t2_tx        base;
        lsn_t               id;
        lsn_t               reserved;
        struct t2_ll_tx     ll;
        struct t2_tx_updates attach;
};

struct wal_buf {
        alignas(MAX_CACHELINE) pthread_mutex_t lock;
        int32_t                                free;
        int32_t                                off;
        int                                    pinned;
        void                                  *data;
        lsn_t                                  lsn;
        alignas(MAX_CACHELINE) pthread_cond_t  signal;
        struct cds_list_head                   link;
        struct t2_ll_buf                      *ll;     /* Accumulates the logical log records. */
        int64_t                                lltail; /* Where ll_buf_end() placed them. */
};

struct wal_layout { /* Where the groups are, and whose. In every header. */
        uint64_t id; /* See struct sb. */
        uint8_t  log_shift;
        uint8_t  log_size_shift;
        uint8_t  buf_size_shift;
        uint8_t  pad[5];
} PACKED;

struct wal_prec { /* The boundaries recorded in buffer lsn, see wal_log_sync(). */
        lsn_t lsn;
        lsn_t start;
        lsn_t end;
};

struct wal_te {
        struct t2_te                           base;
        alignas(MAX_CACHELINE) pthread_mutex_t curlock;
        alignas(MAX_CACHELINE) lsn_t           reserved;
        int32_t                                open_waiting; /* Under ->curlock: wal_open() calls waiting for space. */
        struct wal_buf                        *cur;
        alignas(MAX_CACHELINE) pthread_mutex_t lock;
        alignas(MAX_CACHELINE) lsn_t           lsn;
        struct cds_list_head                   ready;
        struct cds_list_head                   full;
        struct cds_list_head                   inflight;
        int                                    full_nr;
        int                                    ready_nr;
        int                                    inflight_nr;
        int                                    direct_write;
        alignas(MAX_CACHELINE) pthread_cond_t  logwait;
        alignas(MAX_CACHELINE) pthread_cond_t  bufwait;
        alignas(MAX_CACHELINE) pthread_cond_t  bufwrite;
        lsn_t                                  max_wait;
        lsn_t                                  max_inflight;
        lsn_t                                  max_written;
        lsn_t                                  max_synced;
        lsn_t                                  max_persistent;
        lsn_t                                  max_paged;
        lsn_t                                  start;
        lsn_t                                  start_written;
        lsn_t                                  start_synced;
        lsn_t                                  start_persistent;
        int                                    persisted_shift;
        struct wal_prec                       *persisted;
        uint64_t                               last_log_sync;
        uint64_t                               last_page_sync;
        uint64_t                               cur_age;
        uint64_t                               age_limit;
        uint64_t                               sync_age;
        int                                    log_shift;
        int                                   *fd;
        int                                    buf_size;
        int                                    buf_size_shift;
        lsn_t                                  log_size;
        int                                    log_size_shift;
        int64_t                                sync_nob;
        int                                    reserve_quantum;
        int                                    ready_lo;
        int                                    threshold_log_syncd;
        int                                    threshold_log_sync;
        int                                    threshold_paged;
        int                                    threshold_page;
        int                                    node_throttle;
        bool                                   log_syncing;
        bool                                   snapshotting;
        bool                                   page_syncing;
        bool                                   use_barrier;
        bool                                   directio;
        bool                                   crc;
        int                                    compression; /* zstd level of log buffers, 0: none. */
        struct t2                             *mod;
        struct wal_layout                      layout;
        int                                    snapshot_hand;
        struct wal_header                     *snapbuf;
        int                                    snapbuf_size;
        pthread_t                              aux_worker;
        int                                    nr_workers;
        pthread_t                             *worker;
        const char                            *logname;
        bool                                   recovered;
        bool                                   replaying; /* Recovery replays the log: write-back may write any node. */
        int                                    nr_bufs;
        bool                                   shutdown;
        bool                                   quiesce;
        uint32_t                               flags;
        double                                 log_sleep;
        uint64_t                               lock_stamp;
        uint64_t                               lock_longest;
        uint64_t                               lock_wait_longest;
};

static lsn_t wal_log_free(const struct wal_te *en) {
        return en->log_size - (en->max_inflight - en->start_persistent);
}

static lsn_t wal_log_need(const struct wal_te *en) {
        /*
         * Starting a group consumes a reservation, and closing it moves it from ->cur to ->full. Hence, a group can be
         * closed at any time. One more is spared for wal_quiesce().
         */
        return en->reserved + en->full_nr + (en->cur != NULL) + !en->quiesce;
}

static bool wal_invariant(const struct wal_te *en) {
        return
                cds_list_length(&en->full) == en->full_nr &&
                cds_list_length(&en->ready) == en->ready_nr &&
                cds_list_length(&en->inflight) == en->inflight_nr &&
                en->full_nr + en->inflight_nr + en->ready_nr + (en->cur != NULL) == en->nr_bufs &&
                (1 << en->buf_size_shift) == en->buf_size &&
                (1 << en->log_size_shift) == en->log_size &&
                (en->flags & ~(STEAL|FORCE|MAKE|KEEP|FILL)) == 0 &&
                en->start_persistent <= en->start_synced &&
                en->start_synced     <= en->start_written &&
                en->start_written    <= en->start &&
                en->start            <= en->max_paged &&
                en->max_paged        <= en->max_persistent &&
                en->max_persistent   <= en->max_synced &&
                en->max_synced       <= en->max_written &&
                en->max_written      <= en->max_inflight &&
                en->max_inflight     <= en->lsn &&
                (en->cur != NULL ? en->lsn == en->cur->lsn : true) &&
                wal_log_free(en) >= wal_log_need(en) &&
                wal_log_need(en) <= en->log_size;
}

enum { WAL_LOCK_PROFILE = false };

static void wal_lock_start(struct wal_te *en, uint64_t *out) {
        if (WAL_LOCK_PROFILE) {
                *out = now();
        }
}

static void wal_lock_enter(struct wal_te *en, uint64_t *stamp) {
        if (WAL_LOCK_PROFILE) {
                en->lock_stamp = now();
                uint64_t wait = en->lock_stamp - *stamp;
                if (wait > en->lock_wait_longest) {
                        printf("longest wait: %"PRId64"\n", wait);
                        stacktrace();
                        en->lock_wait_longest = wait;
                }
        }
}

static void wal_lock_leave(struct wal_te *en) {
        if (WAL_LOCK_PROFILE) {
                uint64_t duration = now() - en->lock_stamp;
                if (duration > en->lock_longest) {
                        printf("longest hold: %"PRId64"\n", duration);
                        stacktrace();
                        en->lock_longest = duration;
                }
        }
}

static void wal_lock(struct wal_te *en) {
        uint64_t stamp;
        wal_lock_start(en, &stamp);
        mutex_lock(&en->lock);
        wal_lock_enter(en, &stamp);
        ASSERT(wal_invariant(en));
}

static void wal_unlock(struct wal_te *en) {
        wal_lock_leave(en);
        ASSERT(wal_invariant(en));
        mutex_unlock(&en->lock);
}

static void wal_cond_wait(struct wal_te *en, pthread_cond_t *cond) {
        uint64_t stamp;
        wal_lock_leave(en);
        NOFAIL(pthread_cond_wait(cond, &en->lock));
        wal_lock_start(en, &stamp);
        wal_lock_enter(en, &stamp);
}

static int wal_cond_timedwait(struct wal_te *en, pthread_cond_t *cond, const struct timespec *deadline) {
        uint64_t stamp;
        int result;
        wal_lock_leave(en);
        result = pthread_cond_timedwait(cond, &en->lock, deadline);
        wal_lock_start(en, &stamp);
        wal_lock_enter(en, &stamp);
        return result;
}

static void *wal_space_get(struct wal_buf *buf, int32_t size) {
        void *area;
        ASSERT(size <= buf->free);
        CMOD(wal_buf_pinned, buf->pinned);
        mutex_lock(&buf->lock);
        area = buf->data + buf->off;
        buf->free -= size;
        buf->off  += size;
        ++buf->pinned;
        mutex_unlock(&buf->lock);
        return area;
}

static void wal_space_put(struct wal_buf *buf) {
        mutex_lock(&buf->lock);
        if (--buf->pinned == 0) {
                NOFAIL(pthread_cond_signal(&buf->signal));
        }
        mutex_unlock(&buf->lock);
}

struct wal_header {
        struct wal_rec_header h;
        struct hdata {
                lsn_t             start;
                lsn_t             end;
                struct wal_layout layout;
                int32_t           nob;
                uint32_t          crc;  /* Of the records, see t2_param::wal_crc. */
                uint32_t          hcrc; /* Of the header: recovery trusts its lsn, start and end. */
        } data;
} PACKED;

SASSERT(offsetof(struct wal_header, data) == offsetof(struct wal_header, h.data));

static uint32_t wal_header_crc(const struct wal_header *h) {
        struct wal_header copy = *h;
        copy.data.hcrc = 0;
        return crc32(crc32(0L, Z_NULL, 0), (void *)&copy, sizeof copy);
}

enum { DIRECTIO_ALIGNMENT = 512 };

static int wal_buf_alloc(struct wal_te *en) {
        struct wal_buf   *buf  = mem_alloc_align(sizeof *buf, alignof(struct wal_buf));
        void             *data = en->directio ? mem_alloc_align(en->buf_size, DIRECTIO_ALIGNMENT) : mem_alloc(en->buf_size);
        struct t2_ll_buf *lb   = ll_buf_alloc();
        if (LIKELY(buf != NULL && data != NULL && lb != NULL)) {
                buf->data = data;
                buf->ll   = lb;
                NOFAIL(pthread_mutex_init(&buf->lock, NULL));
                NOFAIL(pthread_cond_init(&buf->signal, NULL));
                cds_list_add(&buf->link, &en->ready);
                buf->off  = sizeof(struct wal_header);
                buf->free = en->buf_size - sizeof(struct wal_rec_header) - sizeof(struct wal_header);
                ++en->ready_nr;
                return 0;
        } else {
                ll_buf_free(en->mod, lb);
                mem_free(buf);
                mem_free(data);
                return ERROR(-ENOMEM);
        }
}

static void wal_buf_fini(struct wal_te *en, struct wal_buf *buf) {
        ll_buf_free(en->mod, buf->ll);
        cds_list_del_init(&buf->link);
        NOFAIL(pthread_mutex_destroy(&buf->lock));
        NOFAIL(pthread_cond_destroy(&buf->signal));
        mem_free(buf->data);
        mem_free(buf);
}

#define COND(cond, counter) ((cond) ? (CINC(counter), true) : false)

static bool wal_should_sync_log(const struct wal_te *en, uint32_t flags) {
        int threshold = (flags & DAEMON) ? en->threshold_log_syncd : en->threshold_log_sync;
        return  !COND(en->log_syncing, wal_log_already) &&
                (COND(en->max_written - en->max_synced > en->sync_nob, wal_sync_log_head) ||
                 COND(en->max_synced - en->max_persistent > en->sync_nob, wal_sync_log_head2) ||
                 COND(wal_log_free(en) < wal_log_need(en) + ((threshold << en->log_size_shift) >> 10), wal_sync_log_lo) ||
                 COND(en->max_wait >= en->max_persistent, wal_sync_log_want) ||
                 COND(READ_ONCE(en->mod->tick) - en->last_log_sync > en->sync_age, wal_sync_log_time));
}

static bool wal_should_page(const struct wal_te *en, uint32_t flags) {
        int threshold = (flags & DAEMON) ? en->threshold_paged : en->threshold_page;
        return  !COND(en->max_paged == en->max_persistent, wal_page_wal) &&
                (COND(en->max_paged - en->start < wal_log_need(en) + ((threshold << en->log_size_shift) >> 10), wal_page_lo));
}

static bool wal_should_sync_page(const struct wal_te *en, uint32_t flags) {
        return  !COND(en->page_syncing, wal_page_already) &&
                (COND(en->max_paged - en->start > wal_log_need(en) + en->sync_nob, wal_sync_page_nob) ||
                 COND(READ_ONCE(en->mod->tick) - en->last_page_sync > en->sync_age, wal_sync_page_time));
}

static int wal_map(struct wal_te *en, lsn_t lsn, off_t *off) {
        *off = ((lsn & (en->log_size - 1)) >> en->log_shift) << en->buf_size_shift;
        return lsn & MASK(en->log_shift);
}

static void wal_broadcast(struct wal_te *en) {
        NOFAIL(pthread_cond_broadcast(&en->logwait));
        sh_broadcast(en->mod);
}

static ssize_t (*ut_pwrite)(int fd, const void *buf, size_t count, off_t offset) = NULL;

static ssize_t wal_pwrite(int fd, const void *buf, size_t count, off_t offset) {
        return (UT && ut_pwrite != NULL ? ut_pwrite : pwrite)(fd, buf, count, offset);
}

struct wal_writer_ctx {
        ZSTD_CCtx *cctx;
        size_t     buf_len;
        void      *buf;
        int        level;
};

static __thread struct wal_writer_ctx wal_writer_ctx = {};

static int32_t wal_compress(ZSTD_CCtx *cctx, void *dst, int32_t dst_len, const void *src, int32_t src_len, int level) {
        ASSERT(dst_len >= src_len);
        return ZSTD_compressCCtx(cctx, dst, dst_len, src, src_len, level);
}

static int32_t wal_decompress(void *dst, int32_t dst_len, const void *src, int32_t src_len) {
        ASSERT(dst_len >= src_len);
        return ZSTD_decompress(dst, dst_len, src, src_len); /* TODO: Use ZSTD_decompressDCtx(). */
}

static uint32_t wal_head(int rtype, int32_t len) {
        ASSERT(0 <= len && len < 1 << WAL_LEN_BITS);
        return (uint32_t)rtype << WAL_LEN_BITS | len;
}

static uint32_t wal_head_get(const void *rec) { /* Records are not aligned. */
        uint32_t head;
        memcpy(&head, rec, sizeof head);
        return head;
}

static void wal_head_set(void *rec, int rtype, int32_t len) {
        uint32_t head = wal_head(rtype, len);
        memcpy(rec, &head, sizeof head);
}

static int wal_rtype(const void *rec) {
        return wal_head_get(rec) >> WAL_LEN_BITS;
}

static int32_t wal_len(const void *rec) {
        return wal_head_get(rec) & MASK(WAL_LEN_BITS);
}

static bool wal_is_header(const void *rec) {
        return wal_rtype(rec) == HEADER || wal_rtype(rec) == COMPRS;
}

static int32_t wal_rec_hsize(const void *rec) {
        switch (wal_rtype(rec)) {
        case UNDO:
        case REDO:
                return SOF(struct wal_rec_update);
        case CONT:
                return SOF(struct wal_rec_cont);
        case LOGLOG:
                return SOF(struct wal_rec_ll);
        default:
                return SOF(struct wal_rec_header);
        }
}

static void *wal_rec_data(const void *rec) {
        return (void *)rec + wal_rec_hsize(rec);
}

static void *wal_next(void *rec) {
        return wal_rec_data(rec) + wal_len(rec);
}

static void wal_rec_print(const void *rec) {
        const struct wal_rec_header *h = rec;
        const struct wal_rec_update *u = rec;
        const struct wal_rec_cont   *c = rec;
        const struct wal_rec_ll     *l = rec;
        printf("%c %5i ", wal_rtype(rec), wal_len(rec));
        switch (wal_rtype(rec)) {
        case HEADER:
        case COMPRS:
        case FOOTER:
                printf("lsn: %08"PRIx64"\n", h->lsn);
                break;
        case UNDO:
        case REDO:
                printf("node: %08"PRIx64" off: %5i ntype: %4i\n", u->node, u->off, u->ntype);
                break;
        case CONT:
                printf("off: %5i\n", c->off);
                break;
        case LOGLOG:
                printf("user: %4i\n", l->user);
                break;
        default:
                printf("illegible.\n");
        }
}

static void wal_buf_print(struct wal_te *en, void *data) ATTRIBUTE_RETAIN;
static void wal_buf_print(struct wal_te *en, void *data) {
        for (void *rec = data; rec < data + en->buf_size; rec = wal_next(rec)) {
                wal_rec_print(rec);
        }
}

static bool wal_rec_invariant(const void *rec);

static bool wal_buf_invariant(struct wal_te *en, void *data) {
        void *rec;
        for (rec = data + SOF(struct wal_header); rec < data + en->buf_size; rec = wal_next(rec)) {
                if (wal_is_header(rec)) {
                        return false;
                }
                if (!wal_rec_invariant(rec)) {
                        return false;
                }
        }
        return rec == data + en->buf_size;
}

static void wal_log_sync_at(struct wal_te *en, lsn_t start, lsn_t end, lsn_t max_written, lsn_t start_synced) {
        en->max_persistent   = max_64(en->max_persistent, end);
        en->max_synced       = max_64(en->max_synced, max_written);
        en->start_persistent = max_64(en->start_persistent, start_synced);
        en->start_synced     = max_64(en->start_synced, start);
}

static int wal_write(struct wal_te *en, struct wal_buf *buf) {
        int                result;
        int                fd;
        off_t              off;
        lsn_t              bstart       = en->start;
        lsn_t              bend         = en->max_synced;
        lsn_t              max_written  = en->max_written;
        lsn_t              start_synced = en->start_synced;
        void              *data;
        struct wal_header *header;
        int                nob;
        enum rec_type      rt;
        uint32_t           crc;
        uint64_t __attribute__((unused)) start;
        ASSERT(wal_log_free(en) > 0);
        ASSERT(buf->off + SOF(struct wal_rec_header) <= en->buf_size);
        ASSERT(en->cur != buf);
        cds_list_move(&buf->link, &en->inflight);
        --en->full_nr;
        ++en->inflight_nr;
        CMOD(wal_full, en->full_nr);
        CMOD(wal_ready, en->ready_nr);
        CMOD(wal_inflight, en->inflight_nr);
        en->max_inflight = max_64(en->max_inflight, buf->lsn + 1);
        wal_unlock(en);
        CINC(wal_write);
        rt = HEADER;
        data = buf->data;
        *(struct wal_rec_header *)(data + buf->off) = (struct wal_rec_header) {
                .head  = wal_head(FOOTER, buf->free),
                .magix = REC_MAGIX,
                .lsn   = buf->lsn
        };
        ASSERT(buf->lsn != 0);
        EXPENSIVE_ASSERT(wal_buf_invariant(en, data));
        nob = en->buf_size - buf->free;
        crc = en->crc ? crc32(crc32(0L, Z_NULL, 0), data + SOF(*header), nob - SOF(*header)) : 0;
        if (wal_writer_ctx.cctx != NULL) {
                nob = wal_compress(wal_writer_ctx.cctx,
                                   wal_writer_ctx.buf + SOF(*header), wal_writer_ctx.buf_len - SOF(*header),
                                   data + SOF(*header), nob - SOF(*header), wal_writer_ctx.level);
                if (UNLIKELY(ZSTD_isError(nob))) {
                        LOG(en->mod, "Compression error: %"PRIx64" '%s' (%i)", buf->lsn, ZSTD_getErrorName(nob), nob);
                        wal_lock(en); /* TODO: put the buffer on some list. */
                        return ERROR(-EIO);
                }
                nob += SOF(*header);
                if (UNLIKELY(nob > en->buf_size)) { /* Overflow. */
                        nob = en->buf_size - buf->free;
                } else {
                        data = wal_writer_ctx.buf;
                        rt = COMPRS;
                }
        }
        *(header = data) = (struct wal_header) {
                .h = {
                        .head  = wal_head(rt, sizeof(struct hdata)),
                        .magix = REC_MAGIX,
                        .lsn   = buf->lsn,
                        .ll    = buf->lltail
                },
                .data = {
                        .start  = bstart,
                        .end    = bend,
                        .layout = en->layout,
                        .nob    = nob,
                        .crc    = crc
                }
        };
        header->data.hcrc = wal_header_crc(header);
        if (en->directio) {
                nob = (nob + DIRECTIO_ALIGNMENT - 1) / DIRECTIO_ALIGNMENT * DIRECTIO_ALIGNMENT;
        }
        ASSERT(nob <= en->buf_size);
        CMOD(wal_write_nob, nob);
        fd = en->fd[wal_map(en, buf->lsn, &off)];
        start = COUNTERS ? READ_ONCE(en->mod->tick) : 0;
        result = wal_pwrite(fd, data, nob, off);
        if (LIKELY(result == nob)) {
                lsn_t              lsn;
                struct wal_buf    *scan;
                CMOD(wal_write_rate, (READ_ONCE(en->mod->tick) - start) / result);
                result = 0;
                wal_lock(en);
                cds_list_move(&buf->link, &en->ready);
                --en->inflight_nr;
                ++en->ready_nr;
                /* On every completion: an earlier buffer can complete later, and advance the prefix past this one. */
                en->persisted[buf->lsn & MASK(en->persisted_shift)] = (struct wal_prec) { .lsn = buf->lsn, .start = bstart, .end = bend };
                lsn = cds_list_empty(&en->full) ? en->lsn : COF(en->full.prev, struct wal_buf, link)->lsn;
                cds_list_for_each_entry(scan, &en->inflight, link) {
                        lsn = min_64(lsn, scan->lsn);
                }
                ASSERT(lsn >= en->max_written);
                if (lsn > en->max_written) {
                        en->max_written = lsn;
                        en->start_written = max_64(en->start_written, bstart);
                        if (en->directio) {
                                wal_log_sync_at(en, bstart, bend, max_written, start_synced);
                        }
                        wal_broadcast(en);
                }
                NOFAIL(pthread_cond_broadcast(&en->bufwait));
        } else { /* TODO: Handle list linkage. */
                LOG(en->mod, "Log write failure %s+%"PRId64"+%"PRId64": %i/%i.", en->logname, buf->lsn, nob, result, errno);
                result = ERROR(result < 0 ? -errno : -EIO);
                wal_lock(en);
        }
        return result;
}

static bool wal_fits(struct wal_te *en, struct wal_buf *buf, int32_t size) {
        return buf->free >= size;
}

static void wal_buf_start(struct wal_te *en) {
        struct wal_buf *buf = en->cur = COF(en->ready.next, struct wal_buf, link);
        cds_list_del(&buf->link);
        --en->ready_nr;
        buf->lsn  = en->lsn;
        buf->off  = sizeof(struct wal_header);
        buf->free = en->buf_size - sizeof(struct wal_header) - sizeof(struct wal_rec_header);
        en->cur_age = READ_ONCE(en->mod->tick);
}

static void wal_buf_end_locked(struct wal_te *en) {
        struct wal_buf *buf = en->cur;
        ASSERT(en->lsn == buf->lsn);
        mutex_lock(&buf->lock);
        while (buf->pinned != 0) {
                /*
                 * Sleeping with ->curlock held. Safe, unless it or
                 * the WAL lock are taken while a buffer is pinned.
                 */
                NOFAIL(pthread_cond_wait(&buf->signal, &buf->lock));
        }
        mutex_unlock(&buf->lock);
        buf->ll = ll_buf_end(en->mod, buf->ll, buf->lsn, &buf->lltail);
        cds_list_add(&buf->link, &en->full);
        WRITE_ONCE(en->lsn, en->lsn + 1);
        ++en->full_nr;
        en->cur = NULL;
        NOFAIL(pthread_cond_signal(&en->bufwrite));
}

static void wal_buf_end(struct wal_te *en) {
        mutex_lock(&en->curlock);
        wal_buf_end_locked(en);
        mutex_unlock(&en->curlock);
}

static void wal_get(struct wal_te *en, int32_t size) {
        if (LIKELY(en->cur != NULL && wal_fits(en, en->cur, size))) {
                return;
        }
        while (true) {
                while (UNLIKELY(en->cur == NULL)) {
                        if (en->ready_nr > 0) {
                                CINC(wal_get_ready);
                                wal_buf_start(en);
                                ASSERT(wal_fits(en, en->cur, size));
                                CMOD(wal_get_wait_time, 0);
                                return;
                        } else {
                                CINC(wal_get_wait);
                                mutex_unlock(&en->curlock);
                                TIMED_VOID(wal_cond_wait(en, &en->bufwait), en->mod, wal_get_wait_time);
                                mutex_lock(&en->curlock);
                        }
                }
                if (LIKELY(wal_fits(en, en->cur, size))) {
                        break;
                }
                wal_buf_end_locked(en);
        }
}

enum {
        LOG_WRITE  = 1 << 0,
        LOG_SYNC   = 1 << 1,
        PAGE_WRITE = 1 << 2,
        PAGE_SYNC  = 1 << 3,
        BUF_CLOSE  = 1 << 4
};

static bool wal_progress(struct wal_te *en, uint32_t allowed, int max, uint32_t flags);

static bool wal_tx_stable(struct wal_te *en, lsn_t tx) {
        return ((en->flags & FORCE) ? en->start_persistent : en->max_persistent) > tx;
}

static void wal_wait_for(struct t2_te *engine, lsn_t lsn, bool force) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        ASSERT(lsn != 0);
        wal_lock(en);
        en->max_wait = max_64(en->max_wait, lsn);
        if (force && en->cur != NULL && en->cur->lsn <= lsn) {
                wal_buf_end(en);
        }
        wal_broadcast(en);
        while (!wal_tx_stable(en, lsn)) {
                wal_cond_wait(en, &en->logwait);
        }
        wal_unlock(en);
}

static void *wal_txr_put(void *rec, struct t2_txrec *txr, int32_t rtype, void *end) {
        int32_t len = txr->part.len;
        if (txr->cont) {
                *(struct wal_rec_cont *)rec = (struct wal_rec_cont) {
                        .head = wal_head(CONT, len),
                        .off  = txr->off
                };
        } else {
                *(struct wal_rec_update *)rec = (struct wal_rec_update) {
                        .head  = wal_head(rtype, len),
                        .node  = txr->addr,
                        .off   = txr->off,
                        .ntype = txr->node != NULL ? ((struct node *)txr->node)->ntype->id : 0
                };
        }
        ASSERT(wal_rec_data(rec) + len <= end);
        memcpy(wal_rec_data(rec), txr->part.addr, len);
        return wal_next(rec);
}

static int wal_node_put(struct wal_te *en, struct node *n, struct node *prev, int added, struct node **unique) {
        if (!(n->flags & DIRTY)) {
                ASSERT(n->lsn_lo == 0 && n->lsn_hi == 0);
                n->flags |= DIRTY;
                CINC(wal_dirty_clean);
                unique[added++] = n;
        } else {
                if (COUNTERS && prev != n) {
                        CINC(wal_redirty);
                        CMOD(wal_redirty_lsn, en->lsn - n->lsn_hi);
#if COUNTERS
                        ++n->dirty_nr;
#endif
                }
        }
        return added;
}

static int wal_diff(struct t2_te *engine, struct t2_tx *trax, int nr_updates, struct t2_tx_updates *u, int32_t rtype) {
        struct wal_te  *en = COF(engine, struct wal_te, base);
        struct wal_tx  *tx = COF(trax, struct wal_tx, base);
        void           *rec;
        struct wal_buf *buf;
        struct node    *n;
        struct node    *prev = NULL;
        void           *space;
        bool            slow;
        int             ll_nr  = 0;
        int32_t         ll_nob = ll_space(&tx->ll, &ll_nr);
        int             added  = 0;
        int32_t         size   = ll_nob + ll_nr * SOF(struct wal_rec_ll);
        int32_t         nr     = 0;
        for (int32_t i = 0; i < nr_updates; i++) {
                size += u[i].nob;
                nr   += u[i].nr;
        }
        struct node    *add[nr]; /* VLA */
        ASSERT(en->recovered);
        CINC(wal_space);
        CMOD(wal_space_nr, nr);
        CMOD(wal_space_nob, size);
        mutex_lock(&en->curlock);
        slow = UNLIKELY(en->cur == NULL || !wal_fits(en, en->cur, size));
        if (slow) {
                mutex_unlock(&en->curlock);
                wal_lock(en);
                if (en->ready_nr + en->direct_write <= en->ready_lo && en->inflight_nr == en->nr_workers) {
                        ++en->direct_write;
                        wal_progress(en, LOG_WRITE, 1, 0);
                        --en->direct_write;
                }
                mutex_lock(&en->curlock);
                wal_get(en, size);
        }
        ASSERT(en->cur != NULL && wal_fits(en, en->cur, size));
        buf = en->cur;
        rec = space = wal_space_get(buf, size);
        tx->id = en->lsn;
        ASSERT(en->reserved > 0);
        --en->reserved;
        mutex_unlock(&en->curlock);
        if (slow) {
                wal_unlock(en);
        }
        for (int i = 0; i < nr_updates; ++i) {
                for (int j = 0; j < u[i].nr; ++j) {
                        rec = wal_txr_put(rec, &u[i].txr[j], rtype, space + size);
                }
        }
        for (int i = 0; i < ARRAY_SIZE(tx->ll.user); ++i) {
                int32_t len = tx->ll.user[i].len;
                if (len != 0) {
                        struct wal_rec_ll *l = rec;
                        *l = (struct wal_rec_ll) {
                                .head = wal_head(LOGLOG, len),
                                .user = i
                        };
                        ASSERT(wal_rec_data(rec) + len <= space + size);
                        memcpy(wal_rec_data(rec), tx->ll.user[i].addr, len);
                        rec = wal_next(rec);
                }
        }
        ASSERT(rec == space + size);
        for (int i = 0; i < nr_updates; ++i) {
                for (int j = 0; j < u[i].nr; ++j) {
                        n = (void *)u[i].txr[j].node;
                        if (LIKELY(n != NULL)) {
                                added = wal_node_put(en, n, prev, added, add);
                                t2_lsnset((void *)n, tx->id);
                                prev = n;
                        }
                }
        }
        sh_add(en->mod, add, added);
        if (ll_nr > 0) {
                ll_merge(&en->mod->ll, buf->ll, &tx->ll);
        }
        wal_space_put(buf); /* Release the buf. This must be last. */
        ASSERT(tx->reserved > 0);
        tx->reserved--;
        return 0;
}

static int wal_ante(struct t2_te *engine, struct t2_tx *trax, int nr, struct t2_tx_updates *u) {
        return wal_diff(engine, trax, nr, u, UNDO);
}

static int wal_post(struct t2_te *engine, struct t2_tx *trax, int nr, struct t2_tx_updates *u) {
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        struct t2_tx_updates uu[2] = { *u, tx->attach };
        return wal_diff(engine, trax, ARRAY_SIZE(uu), uu, REDO);
}

static void wal_log_sync(struct wal_te *en) {
        int   result          = 0;
        lsn_t max_written     = en->max_written;
        lsn_t start_synced    = en->start_synced;
        struct wal_prec prec  = en->persisted[(max_written - 1) & MASK(en->persisted_shift)]; /* A copy: unlocked below. */
        if (UNLIKELY(prec.lsn != max_written - 1)) { /* Not recorded: max_64() in wal_log_sync_at() ignores zeros. */
                prec = (struct wal_prec) {};
        }
        en->last_log_sync = READ_ONCE(en->mod->tick);
        en->log_syncing = true;
        if (!en->directio) {
                wal_unlock(en);
                for (int i = 0; i < (1 << en->log_shift); ++i) {
                        int rc = (en->use_barrier ? fd_barrier : fd_sync)(en->fd[i]);
                        result = result ?: rc;
                }
                CMOD(wal_log_sync_time, READ_ONCE(en->mod->tick) - en->last_log_sync);
                CINC(wal_write_sync);
                wal_lock(en);
        }
        if (LIKELY(result == 0)) {
                wal_log_sync_at(en, prec.start, prec.end, max_written, start_synced);
                wal_broadcast(en);
        } else {
                LOG(en->mod, "Cannot sync log: %i.", errno);
                wal_print(&en->base);
        }
        en->log_syncing = false;
}

static void wal_page_sync(struct wal_te *en) {
        lsn_t max_paged = en->max_paged;
        int   result;
        en->last_page_sync = READ_ONCE(en->mod->tick);
        en->page_syncing = true;
        wal_unlock(en);
        result = SCALL(en->mod, sync, en->use_barrier);
        CMOD(wal_page_sync_time, READ_ONCE(en->mod->tick) - en->last_page_sync);
        wal_lock(en);
        CINC(wal_page_sync);
        if (LIKELY(result == 0)) {
                en->start = max_64(en->start, max_paged);
                wal_broadcast(en);
        } else {
                LOG(en->mod, "Cannot sync pages: %i.", errno);
                wal_print(&en->base);
        }
        en->page_syncing = false;
}

static int wal_page(struct wal_te *en) {
        sh_broadcast(en->mod);
        return 0;
}

/*
 * Promotes only the boundaries captured before the lock is dropped: the live ones can have moved past what this
 * snapshot covers. Called under the WAL lock.
 */
static void wal_snapshot(struct wal_te *en) {
        int   rc1;
        int   rc2;
        lsn_t start;
        lsn_t start_written;
        lsn_t start_synced;
        lsn_t max_synced;
        lsn_t max_written;
        int   idx;
        while (UNLIKELY(en->snapshotting)) { /* en->snapbuf is shared: wal_quiesce() calls this directly. */
                wal_cond_wait(en, &en->logwait);
        }
        start         = en->start;
        start_written = en->start_written;
        start_synced  = en->start_synced;
        max_synced    = en->max_synced;
        max_written   = en->max_written;
        idx           = en->snapshot_hand++ & MASK(en->log_shift);
        en->snapshotting = true;
        wal_unlock(en);
        en->snapbuf->data.start = start;
        en->snapbuf->data.end   = max_synced;
        en->snapbuf->data.hcrc  = wal_header_crc(en->snapbuf);
        ASSERT(wal_rec_invariant((void *)en->snapbuf));
        CINC(wal_snapshot);
        rc1 = wal_pwrite(en->fd[idx], en->snapbuf, en->snapbuf_size, (en->log_size << en->buf_size_shift) >> en->log_shift);
        rc2 = en->directio ? 0 : fd_sync(en->fd[idx]);
        if (LIKELY(rc1 == en->snapbuf_size && rc2 == 0)) {
                wal_lock(en);
                en->start_written    = max_64(en->start_written,    start);
                en->max_persistent   = max_64(en->max_persistent,   max_synced);
                en->start_persistent = max_64(en->start_persistent, start_synced);
                if (en->directio) { /* What is written is synced. */
                        en->max_synced   = max_64(en->max_synced,   max_written);
                        en->start_synced = max_64(en->start_synced, max_64(start_written, start));
                } else { /* Only this snapshot's file is synced: the log buffers are synced by wal_log_sync(). */
                        en->start_synced = max_64(en->start_synced, start);
                }
        } else {
                LOG(en->mod, "Snapshot failure %s: %i/%i/%i.", en->logname, rc1, rc2, errno);
                wal_print(&en->base);
                wal_lock(en);
        }
        en->snapshotting = false;
        wal_broadcast(en);
}

static bool wal_progress(struct wal_te *en, uint32_t allowed, int max, uint32_t flags) {
        struct cds_list_head *tail;
        int                   done = 0;
        CINC(wal_progress);
        tail = en->full.prev;
        if (done < max && allowed&LOG_WRITE && tail != &en->full) {
                wal_write(en, COF(tail, struct wal_buf, link));
                ++done;
        }
        if (done < max && allowed&LOG_SYNC && wal_should_sync_log(en, flags)) {
                if (en->max_written != en->max_synced) {
                        wal_log_sync(en);
                        ++done;
                } else if (en->full_nr == 0 && en->inflight_nr == 0 && !en->snapshotting &&
                           (en->start != en->start_written || en->start_persistent != en->start_synced || en->start_synced != en->start_written ||
                            en->max_persistent != en->max_synced || en->max_written != en->max_synced)) {
                        wal_snapshot(en);
                        ++done;
                } else {
                        CINC(wal_sync_log_skip);
                }
        }
        if (done < max && allowed&PAGE_WRITE && wal_should_page(en, flags)) {
                done += wal_page(en);
        }
        if (done < max && allowed&PAGE_SYNC && wal_should_sync_page(en, flags)) {
                wal_page_sync(en);
                ++done;
        }
        if (done < max && allowed&BUF_CLOSE && UNLIKELY(en->cur != NULL && READ_ONCE(en->mod->tick) - en->cur_age > en->age_limit &&
                                                        en->cur->off > SOF(struct wal_header))) {
                wal_buf_end(en);
                CINC(wal_cur_aged);
                ++done;
        }
        cache_sync(en->mod);
        counters_fold();
        return done > 0;
}

static void wal_pulse(struct t2 *mod) { /* TODO: Periodically check that lsn is not about to overflow. */
}

static void wal_sync_all(struct wal_te *en) {
        for (int i = 0; i < (1 << en->log_shift); ++i) {
                fd_sync(en->fd[i]); /* Force sync, not barrier. */
        }
}
static void wal_buf_drain(struct wal_te *en) { /* Closes the current group and waits until all are written. */
        if (en->cur != NULL) {
                wal_buf_end(en);
        }
        while (en->full_nr + en->inflight_nr > 0) {
                wal_cond_wait(en, &en->bufwait);
        }
        ASSERT(cds_list_empty(&en->full));
}

static void wal_quiesce(struct t2_te *engine) {
        struct wal_te *en    = COF(engine, struct wal_te, base);
        bool           first = !en->quiesce;
        if (!en->recovered) { /* t2_init() failed before the replay: nothing to write, and no snapshot to overwrite. */
                return;
        }
        wal_lock(en);
        en->quiesce = true;
        wal_buf_drain(en);
        wal_unlock(en);
        ll_drain(en->mod); /* Serialise the last buffers' logical records, before the nodes are paged out. */
        wal_lock(en);
        if (first) {
                /*
                 * The nodes just written by ll_drain() have the lsn of the next group. Write it, empty, or they remain
                 * pinned. See wal_log_need() for the space.
                 */
                WITH_LOCK_VOID(wal_buf_start(en), &en->curlock);
                wal_buf_drain(en);
        }
        if (!en->directio) { /* Nothing else would sync the last groups: the clock of wal_should_sync_log() is stopped. */
                while (en->log_syncing) {
                        wal_cond_wait(en, &en->logwait);
                }
                wal_log_sync(en);
        }
        wal_snapshot(en);
        wal_snapshot(en);
        wal_unlock(en);
        sh_wait_idle(en->mod);
        wal_lock(en);
        wal_page_sync(en);
        wal_snapshot(en);
        wal_snapshot(en);
        wal_sync_all(en);
        wal_unlock(en);
}

#define WITH_LOGNAME(en, i, f, ...)                                     \
({                                                                      \
        int   __len   = strlen((en)->logname) + 10;                     \
        char *scratch = mem_alloc(__len + 1);                           \
        typeof (f(scratch , ## __VA_ARGS__)) __result;                  \
        if (LIKELY(scratch != NULL)) {                                  \
                snprintf(scratch, __len, "%s.%04x", (en)->logname, i);  \
                __result = f(scratch , ## __VA_ARGS__);                 \
                mem_free(scratch);                                      \
        } else {                                                        \
                __result = (typeof(__result))ERROR(-ENOMEM);            \
        }                                                               \
        __result;                                                       \
})

static void wal_fini(struct t2_te *engine) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        wal_lock(en);
        en->mod->te = NULL;
        en->shutdown = true;
        NOFAIL(pthread_cond_broadcast(&en->bufwrite));
        wal_broadcast(en);
        wal_unlock(en);
        pthread_join(en->aux_worker, NULL);
        for (int i = 0; i < en->nr_workers; ++i) {
                pthread_join(en->worker[i], NULL);
        }
        for (int i = 0; i < (1 << en->log_shift); ++i) {
                if (en->fd[i] >= 0) {
                        close(en->fd[i]);
                }
                if (!(en->flags & KEEP) && en->recovered) { /* Otherwise, the log is still the only copy of the changes. */
                        WITH_LOGNAME(en, i, unlink);
                }
        }
}

static void wal_destroy(struct t2_te *engine) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        ASSERT(cds_list_empty(&en->inflight));
        if (en->cur != NULL) {
                wal_buf_fini(en, en->cur);
        }
        while (!cds_list_empty(&en->ready)) {
                wal_buf_fini(en, COF(en->ready.next, struct wal_buf, link));
        }
        mem_free(en->persisted);
        mem_free(en->worker);
        mem_free(en->snapbuf);
        mem_free(en->fd);
        NOFAIL(pthread_cond_destroy(&en->bufwrite));
        NOFAIL(pthread_cond_destroy(&en->bufwait));
        NOFAIL(pthread_cond_destroy(&en->logwait));
        NOFAIL(pthread_mutex_destroy(&en->lock));
        NOFAIL(pthread_mutex_destroy(&en->curlock));
        mem_free(en);
}

static int wal_fill(struct wal_te *en) {
        int   result = 0;
        void *buf;
        buf = mem_alloc(en->buf_size);
        if (buf != NULL) {
                for (lsn_t cur = 0; result == 0 && cur < en->log_size; ++cur) {
                        off_t off;
                        int   idx = wal_map(en, cur, &off);
                        result = pwrite(en->fd[idx], buf, en->buf_size, off);
                        if (result == en->buf_size) {
                                result = 0;
                        }
                }
                mem_free(buf);
        } else {
                result = ERROR(-ENOMEM);
        }
        return result;
}

static struct t2_te *wal_prep(const char *logname, int nr_bufs, int buf_size, int32_t flags, int workers,
                              int log_shift, double log_sleep, uint64_t age_limit, uint64_t sync_age,
                              uint64_t sync_nob, lsn_t log_size, int reserve_quantum,
                              int threshold_paged, int threshold_page, int threshold_log_syncd,
                              int threshold_log_sync, int ready_lo, bool directio, bool crc) {
        struct wal_te   *en     = mem_alloc_align(sizeof *en, alignof(struct wal_te));
        pthread_t       *ws     = mem_alloc(workers * sizeof ws[0]);
        int             *fd     = mem_alloc((1 << log_shift) * sizeof fd[0]);
        int              pshift = ilog2(nr_bufs) + 1;
        struct wal_prec *pers   = mem_alloc((1 << pshift) * sizeof pers[0]);
        int              nob    = (sizeof *en->snapbuf + sizeof (struct wal_rec_header) + DIRECTIO_ALIGNMENT - 1) / DIRECTIO_ALIGNMENT * DIRECTIO_ALIGNMENT;
        void            *snap   = mem_alloc_align(nob, DIRECTIO_ALIGNMENT);
        int              result = 0;
        ASSERT(nr_bufs > 0);
        ASSERT((buf_size & (buf_size - 1)) == 0);
        ASSERT(workers > 0);
        ASSERT(log_sleep > 0);
        ASSERT(directio ? HAS_O_DIRECT : true);
        ASSERT((buf_size & (DIRECTIO_ALIGNMENT - 1)) == 0);
        if (en == NULL || ws == NULL || fd == NULL || snap == NULL || pers == NULL) {
                mem_free(en);
                mem_free(ws);
                mem_free(fd);
                mem_free(snap);
                mem_free(pers);
                return EPTR(-ENOMEM);
        }
        for (int i = 0; i < (1 << log_shift); ++i) {
                fd[i] = -1;
        }
        en->base.ante     = &wal_ante;
        en->base.init     = &wal_init;
        en->base.recover  = &wal_recover;
        en->base.post     = &wal_post;
        en->base.quiesce  = &wal_quiesce;
        en->base.fini     = &wal_fini;
        en->base.destroy  = &wal_destroy;
        en->base.lsn      = &wal_lsn;
        en->base.make     = &wal_make;
        en->base.open     = &wal_open;
        en->base.close    = &wal_close;
        en->base.wait_for = &wal_wait_for;
        en->base.stop     = &wal_stop;
        en->base.maxpaged = &wal_maxpaged;
        en->base.floor    = &wal_floor;
        en->base.clean    = &wal_clean;
        en->base.room     = &wal_room;
        en->base.wait     = &wal_wait;
        en->base.done     = &wal_done;
        en->base.pinned   = &wal_pinned;
        en->base.throttle = &wal_throttle;
        en->base.print    = &wal_print;
        en->base.ll_reserve = &wal_ll_reserve;
        en->base.ll_add     = &wal_ll_add;
        en->base.name     = "wal";

        CDS_INIT_LIST_HEAD(&en->ready);
        CDS_INIT_LIST_HEAD(&en->full);
        CDS_INIT_LIST_HEAD(&en->inflight);
        NOFAIL(pthread_mutex_init(&en->lock, NULL));
        mutex_adaptive_init(&en->curlock);
        NOFAIL(pthread_cond_init(&en->logwait, NULL));
        NOFAIL(pthread_cond_init(&en->bufwait, NULL));
        NOFAIL(pthread_cond_init(&en->bufwrite, NULL));
        en->flags               = flags;
        en->worker              = ws;
        en->nr_workers          = workers;
        en->fd                  = fd;
        en->log_shift           = log_shift;
        en->log_sleep           = log_sleep;
        en->sync_age            = sync_age;
        en->age_limit           = age_limit;
        en->sync_nob            = sync_nob;
        en->log_size            = log_size;
        en->log_size_shift      = ilog2(log_size);
        en->buf_size            = buf_size;
        en->buf_size_shift      = ilog2(buf_size);
        en->reserve_quantum     = reserve_quantum;
        en->ready_lo            = ready_lo;
        en->logname             = logname;
        en->threshold_paged     = threshold_paged;
        en->threshold_page      = threshold_page;
        en->threshold_log_syncd = threshold_log_syncd;
        en->threshold_log_sync  = threshold_log_sync;
        en->directio            = directio;
        en->crc                 = crc;
        en->compression         = ZSTD_CLEVEL_DEFAULT - 1; /* See wal_compression_set(). */
        en->persisted_shift     = pshift;
        en->persisted           = pers;
        en->snapbuf             = snap;
        en->snapbuf_size        = nob;
        en->snapbuf[0]          = (struct wal_header) {
                .h = {
                        .head  = wal_head(HEADER, sizeof (struct hdata)),
                        .magix = REC_MAGIX
                }
        };
        *((struct wal_rec_header *)&en->snapbuf[1]) = (struct wal_rec_header) {
                .head  = wal_head(FOOTER, en->buf_size - sizeof *en->snapbuf - sizeof (struct wal_rec_header)),
                .magix = REC_MAGIX
        };
        for (int i = 0; result == 0 && i < (1 << en->log_shift); ++i) {
                if (flags & MAKE) {
                        WITH_LOGNAME(en, i, unlink); /* Do not bother checking for errors. */
                }
                en->fd[i] = WITH_LOGNAME(en, i, open, O_RDWR);
                if (en->fd[i] < 0) {
                        if (errno == ENOENT) {
                                en->fd[i] = WITH_LOGNAME(en, i, open,
                                                         O_RDWR | O_CREAT | (en->directio ? O_DIRECT : 0), S_IRUSR | S_IWUSR);
                                if (en->fd[i] < 0) {
                                        result = ERROR(-errno);
                                }
                        } else {
                                result = ERROR(-errno);
                        }
                }
        }
        if (result == 0 && ((flags & (FILL|MAKE)) == (FILL|MAKE))) {
                result = wal_fill(en);
        }
        if (result == 0) {
                en->nr_bufs = nr_bufs;
                for (int i = 0; result == 0 && i < nr_bufs; ++i) {
                        result = wal_buf_alloc(en);
                }
        }
        if (result != 0) { /* Not wal_fini(): no threads to stop, and existing logs must stay. */
                for (int i = 0; i < (1 << en->log_shift); ++i) {
                        if (en->fd[i] >= 0) {
                                close(en->fd[i]);
                        }
                }
                wal_destroy(&en->base);
        }
        return result == 0 ? &en->base : EPTR(result);
}

static bool wal_rec_invariant(const void *rec) {
        const struct wal_header *h     = rec;
        int                      rtype = wal_rtype(rec);
        lsn_t                    lsn   = h->h.lsn;
        bool                     frame = rtype == HEADER || rtype == COMPRS || rtype == FOOTER;
        return  (frame ? h->h.magix == REC_MAGIX : rtype == UNDO || rtype == REDO || rtype == CONT || rtype == LOGLOG) &&
                (wal_is_header(rec) ? (wal_len(rec) == sizeof (struct hdata) && /* Snapshot's lsn is 0. */
                                       h->data.start > 0 && (lsn == 0 || h->data.start <= lsn) &&
                                       h->data.end   > 0 && (lsn == 0 || h->data.end   <= lsn) &&
                                       h->data.start <= h->data.end) : true);
}

static bool wal_buf_is_valid(struct wal_te *en, void *rec) {
        return wal_rec_invariant(rec) && wal_is_header(rec);
}

static int wal_buf_replay(struct wal_te *en, void *space, void *scratch, int len, struct t2_ll_buf *accum) {
        void                  *rec;
        struct wal_header     *h      = space;
        int                    result = 0;
        lsn_t                  lsn    = -1;
        struct wal_rec_update *upd    = NULL; /* The node of a CONT. */
        bool                   footer = false;
        ASSERT((en->flags & (FORCE|STEAL)) == 0); /* Redo-Noundo */
        if (wal_rtype(&h->h) == COMPRS) {
                if (h->data.nob < SOF(*h) || h->data.nob > len) { /* The last group in the file can be short. */
                        LOG(en->mod, "Wrong compressed buffer: %i %i", len, h->data.nob);
                        return ERROR(-EIO);
                }
                len = wal_decompress(scratch + SOF(*h), en->buf_size - SOF(*h),
                                     space   + SOF(*h), h->data.nob  - SOF(*h));
                if (UNLIKELY(ZSTD_isError(len))) {
                        LOG(en->mod, "Decompression error: %"PRIx64" '%s' (%i)", h->h.lsn, ZSTD_getErrorName(len), len);
                        return ERROR(-EIO);
                }
                *(struct wal_header *)scratch = *h;
                space = scratch;
                len += SOF(*h);
        } else if (LIKELY(h->data.nob <= len)) {
                len = h->data.nob;
        } else {
                LOG(en->mod, "Short log buffer: %"PRIx64" %i < %i.", h->h.lsn, len, h->data.nob);
                return ERROR(-EIO);
        }
        if (UNLIKELY(len < SOF(*h) || len > en->buf_size)) {
                LOG(en->mod, "Wrong buffer length: %"PRIx64" %i.", h->h.lsn, len);
                return ERROR(-EIO);
        }
        if (UNLIKELY(en->crc && h->data.crc != crc32(crc32(0L, Z_NULL, 0), space + SOF(struct wal_header), len - SOF(struct wal_header)))) {
                LOG(en->mod, "CRC32 mismatch.");
                return ERROR(-EIO);
        }
        EXPENSIVE_ASSERT(wal_buf_invariant(en, space));
        for (rec = space; result == 0 && rec < space + len; rec = wal_next(rec)) {
                const struct wal_rec_header *hdr   = rec;
                int                          rtype;
                int32_t                      off   = 0;
                /* Bounds first. Records lie within the data, the footer's header ends it, see wal_write(). */
                if (UNLIKELY(rec + SOF(uint32_t) > space + len || wal_rec_data(rec) > space + len ||
                             (wal_rtype(rec) == FOOTER ? wal_rec_data(rec) != space + len || wal_next(rec) != space + en->buf_size :
                                                         wal_next(rec) > space + len) ||
                             !wal_rec_invariant(rec))) {
                        result = ERROR(-EIO);
                        break;
                }
                rtype = wal_rtype(rec);
                if (rtype == UNDO || rtype == REDO) {
                        upd = rec;
                        off = upd->off;
                } else if (rtype == CONT) {
                        if (upd == NULL) {
                                LOG(en->mod, "Continuation without update: %"PRIx64, lsn);
                                result = ERROR(-EIO);
                                break;
                        }
                        off = ((struct wal_rec_cont *)rec)->off;
                } else {
                        upd = NULL;
                }
                if (wal_is_header(rec)) {
                        lsn = hdr->lsn;
                        accum->tail = hdr->ll;
                        /* For pageout(): a node replayed again while written must have lsn_hi >= req->lsn. */
                        WRITE_ONCE(en->lsn, max_64(en->lsn, lsn));
                } else if (rtype == FOOTER) {
                        if (lsn == -1) {
                                LOG(en->mod, "Footer without header: %"PRIx64, lsn);
                                return ERROR(-EIO);
                        }
                        if (hdr->lsn != lsn) {
                                LOG(en->mod, "Mismatch: header: %"PRIx64" footer: %"PRIx64, lsn, hdr->lsn);
                                return ERROR(-EIO);
                        }
                        footer = true;
                        break;
                } else if (upd != NULL && wal_rtype(upd) == REDO) {
                        if (lsn == -1) {
                                LOG(en->mod, "Redo without header: %"PRIx64, lsn);
                                return ERROR(-EIO);
                        }
                        if (off == T2_TXR_ALLOC || off == T2_TXR_DEALLOC) {
                                result = SCALL(en->mod, replay, upd->node, off);
                        } else {
                                struct t2_txrec txr = {
                                        .addr  = upd->node,
                                        .off   = off,
                                        .ntype = upd->ntype,
                                        .part  = {
                                                .len  = wal_len(rec),
                                                .addr = wal_rec_data(rec)
                                        }
                                };
                                struct node *n = (void *)t2_apply(en->mod, &txr);
                                if (EISOK(n)) {
                                        t2_lsnset((void *)n, lsn);
                                        n->flags |= REPLAYED;
                                        if (!(n->flags & DIRTY)) {
                                                n->flags |= DIRTY;
                                                /*
                                                 * At this point, the node might contain an inconsistent combination of updates from
                                                 * lsn and later updates. It is safe to write, because WAL.
                                                 */
                                                sh_add(n->mod, &n, 1);
                                        }
                                        unlock_unsafe(n, true);
                                        put(n);
                                } else {
                                        result = ERROR(ERRCODE(n));
                                }
                        }
                } else if (rtype == LOGLOG) {
                        int16_t user = ((struct wal_rec_ll *)rec)->user;
                        if (user < 0 || user >= T2_LL_USER_NR || en->mod->ll.user[user] == NULL) {
                                LOG(en->mod, "Loglog record of an unknown user: %"PRIx64" %i.", lsn, user);
                                result = ERROR(-EPROTO);
                        } else {
                                struct t2_ll_tx ltx = { . reserved = INT32_MAX };
                                ltx.user[user] = (struct t2_buf) { .addr = wal_rec_data(rec), .len = wal_len(rec) };
                                ll_merge(&en->mod->ll, accum, &ltx);
                        }
                }
        }
        if (result == 0) {
                if (UNLIKELY(!footer)) {
                        LOG(en->mod, "Malformed buffer: %"PRIx64": no footer.", lsn);
                        result = ERROR(-EIO);
                } else {
                        accum->lsn = lsn;
                        ll_buf_write(en->mod, accum, lsn); /* In the log order: the buffer's lsn is safe. */
                }
        }
        return result;
}

/*
 * wal_init() reopens existing log files without O_DIRECT: recovery reads and cleans them with small, unaligned
 * buffers. Before the first snapshot, switch them, or fall back to buffered io, which syncs: with en->directio set,
 * a completed write counts as synced.
 */
static void wal_directio_enable(struct wal_te *en) {
        bool ok = true;
        if (!en->directio) {
                return;
        }
        for (int i = 0; ok && i < (1 << en->log_shift); ++i) {
                int flags = fcntl(en->fd[i], F_GETFL);
                ok = flags >= 0 && ((flags & O_DIRECT) != 0 || fcntl(en->fd[i], F_SETFL, flags | O_DIRECT) == 0) &&
                        (fcntl(en->fd[i], F_GETFL) & O_DIRECT) != 0;
        }
        if (UNLIKELY(!ok)) { /* All buffered: an O_DIRECT descriptor needs the aligned io of the direct protocol. */
                LOG(en->mod, "Cannot set O_DIRECT on the log (%i): buffered io.", errno);
                for (int i = 0; i < (1 << en->log_shift); ++i) {
                        int flags = fcntl(en->fd[i], F_GETFL);
                        if (flags >= 0) {
                                (void)fcntl(en->fd[i], F_SETFL, flags & ~O_DIRECT);
                        }
                }
                en->directio = false;
        }
}

struct rbuf {
        int     idx;
        int64_t off;
        lsn_t   lsn;
        lsn_t   start;
        lsn_t   end;
};

static int wal_recovery_clean(struct wal_te *en, struct rbuf *index, int nr, lsn_t end);

/*
 * The place of a header depends on the layout, except for offset 0. Until the first group is written there, keep a
 * snapshot in it, so that wal_layout_check() finds the layout of every file. Files in the index already have it.
 */
static int wal_layout_write(struct wal_te *en, lsn_t start, lsn_t end, struct rbuf *index, int nr) {
        bool *has = alloca(sizeof has[0] << en->log_shift);
        memset(has, 0, sizeof has[0] << en->log_shift);
        for (int i = 0; i < nr; ++i) {
                has[index[i].idx] |= index[i].off == 0;
        }
        en->snapbuf->data.start = start;
        en->snapbuf->data.end   = end;
        en->snapbuf->data.hcrc  = wal_header_crc(en->snapbuf);
        for (int i = 0; i < (1 << en->log_shift); ++i) {
                if (!has[i]) {
                        ssize_t rc = wal_pwrite(en->fd[i], en->snapbuf, en->snapbuf_size, 0);
                        if (UNLIKELY(rc != en->snapbuf_size)) {
                                LOG(en->mod, "Cannot write log layout %s.%04x: %zi/%i.", en->logname, i, rc, errno);
                                return ERROR(rc < 0 ? -errno : -EIO);
                        }
                }
        }
        return 0;
}

/* Only reads: a refused log can be opened again with the right parameters. */
static int wal_layout_check(struct wal_te *en, const int64_t *size) {
        for (int i = 0; i < (1 << en->log_shift); ++i) {
                struct wal_header        hdr;
                const struct wal_layout *l = &hdr.data.layout;
                if (size[i] == 0 || pread(en->fd[i], &hdr, sizeof hdr, 0) != sizeof hdr ||
                    hdr.h.magix != REC_MAGIX || !wal_is_header(&hdr) || hdr.data.hcrc != wal_header_crc(&hdr)) {
                        continue; /* A crash while the log was being created, or a corrupt log, see wal_index_build(). */
                }
                if (memcmp(l, &en->layout, sizeof *l) != 0) {
                        LOG(en->mod, "Log %s.%04x does not match: database: %016"PRIx64" != %016"PRIx64", files: %u != %u, "
                            "groups: %u != %u, group size: %u != %u.", en->logname, i, l->id, en->layout.id,
                            1u << (l->log_shift & 31),      1u << en->layout.log_shift,
                            1u << (l->log_size_shift & 31), 1u << en->layout.log_size_shift,
                            1u << (l->buf_size_shift & 31), 1u << en->layout.buf_size_shift);
                        return ERROR(-EINVAL);
                }
        }
        return 0;
}

static int wal_recovery_done(struct wal_te *en, lsn_t start, lsn_t end, struct rbuf *index, int nr) {
        int result = wal_layout_write(en, start, end, index, nr);
        if (UNLIKELY(result != 0)) {
                return ERROR(result);
        }
        wal_lock(en);
        en->replaying = false;
        en->max_persistent = en->max_synced = en->max_written = en->max_inflight = end;
        WRITE_ONCE(en->lsn, end);
        en->start_persistent = en->start = en->start_synced = en->start_written = en->max_paged = start;
        if (index != NULL) {
                /*
                 * A group after the end can be the only evidence of the end. Record the interval before erasing such
                 * groups, or a crash would make the next recovery stop earlier. The files are not in O_DIRECT mode yet.
                 */
                bool directio = en->directio;
                en->directio = false;
                wal_snapshot(en);
                en->directio = directio;
                wal_unlock(en);
                result = wal_recovery_clean(en, index, nr, end);
                if (result != 0) {
                        return ERROR(result);
                }
                wal_lock(en);
        }
        wal_unlock(en);
        wal_directio_enable(en);
        wal_lock(en);
        wal_snapshot(en);
        wal_snapshot(en);
        en->recovered = true;
        wal_broadcast(en);
        wal_unlock(en);
        return 0;
}

static int rbuf_cmp(const void *a0, const void *a1) {
        const struct rbuf *r0 = a0;
        const struct rbuf *r1 = a1;
        if (r0->lsn == r1->lsn) {
                if (r0->off == INT64_MAX || r1->off == INT64_MAX) {
                        return 0; /* bsearch() key has offset of INT64_MAX. */
                }
                if (r0->lsn != 0) {
                        LOG(NULL, "Duplicate lsn-s %8"PRId64" in the logs %04x+%"PRId64" and %04x+%"PRId64".",
                            r0->lsn, r0->idx, r0->off, r1->idx, r1->off);
                }
                return r0->end - r1->end;
        }
        return r0->lsn - r1->lsn;
}

static void rbuf_print(const struct rbuf *rbuf) {
        printf("%04x+%"PRId64": %8"PRId64" [%8"PRId64" .. %8"PRId64"]\n", rbuf->idx, rbuf->off, rbuf->lsn, rbuf->start, rbuf->end);
}

static int wal_index_replay(struct wal_te *en, int nr, struct rbuf *index, lsn_t start, lsn_t end, void *buf0, void *buf1) {
        int result = 0;
        printf("Replaying %i groups from %"PRId64" to %"PRId64" [", nr, start, end);
        for (int i = 0; result == 0 && i < nr; ++i) {
                struct rbuf *r = &index[i];
                if (start <= r->lsn && r->lsn < end) {
                        struct t2_ll_buf accum  = {};
                        result = pread(en->fd[r->idx], buf0, en->buf_size, r->off);
                        if (result < SOF(struct wal_header)) {
                                LOG(en->mod, "Cannot read log buffer %04x+%"PRId64": %i/%i.", r->idx, r->off, result, errno);
                                return ERROR(result < 0 ? -errno : -EIO);
                        }
                        ll_buf_init(&accum);
                        result = wal_buf_replay(en, buf0, buf1, result, &accum);
                        ll_buf_fini(en->mod, &accum);
                }
                if (i % (nr/50 + 1) == 0) {
                        printf(".");
                }
        }
        printf("]\n");
        return result;
}

static int wal_index_build(struct wal_te *en, int *nr, struct rbuf *index, int64_t *size, struct rbuf *out) {
        int result;
        int snapend;
        int pos = 0;
        struct rbuf *start;
        struct rbuf *end;
        struct rbuf  key = { .off = INT64_MAX };
        ASSERT(*nr > 0);
        for (int i = 0; i < (1 << en->log_shift); ++i) {
                for (int64_t off = 0; off < size[i]; off += en->buf_size) {
                        struct wal_header hdr;
                        lsn_t             lsn;
                        result = pread(en->fd[i], &hdr, sizeof hdr, off);
                        if (off == 0 && IS0(&hdr)) { /* A crash while the log was being created. */
                                continue;
                        }
                        if (result != sizeof hdr) {
                                LOG(en->mod, "Cannot read log record %04x+%"PRId64": %i/%i.", i, off, result, errno);
                                return ERROR(result < 0 ? -errno : -EIO);
                        }
                        if (IS0(&hdr)) {
                                continue; /* Skip hole due to a snapshot at the end of the log. */
                        }
                        if (hdr.h.magix != REC_MAGIX || !wal_is_header(&hdr.h)) {
                                LOG(en->mod, "Wrong record in log %04x+%"PRId64": %016"PRIx64" != %016"PRIx64
                                    " or %016"PRIx32" != %016"PRIx32" and %016"PRIx32" != %016"PRIx32".",
                                    i, off, hdr.h.magix, REC_MAGIX, wal_rtype(&hdr.h), (int32_t)HEADER, wal_rtype(&hdr.h), (int32_t)COMPRS);
                                return ERROR(-EIO);
                        }
                        if (hdr.data.hcrc != wal_header_crc(&hdr)) {
                                LOG(en->mod, "Corrupt header in log %04x+%"PRId64": %08x != %08x.",
                                    i, off, hdr.data.hcrc, wal_header_crc(&hdr));
                                return ERROR(-EIO);
                        }
                        lsn = hdr.h.lsn;
                        ASSERT(pos < *nr);
                        index[pos++] = (struct rbuf) {
                                .idx   = i,
                                .off   = off,
                                .lsn   = lsn,
                                .start = hdr.data.start,
                                .end   = hdr.data.end
                        };
                }
        }
        ASSERT(pos <= *nr);
        qsort(index, pos, sizeof(struct rbuf), &rbuf_cmp);
        for (snapend = 0; snapend < pos && index[snapend].lsn == 0; ++snapend) {
                ;
        }
        *nr  = pos;
        if (pos == 0) {
                return 0;
        }
        *out = index[pos - 1];
        if (snapend > 0 && index[snapend - 1].end > out->end) {
                *out = index[snapend - 1];
        }
        if (out->start == out->end) { /* Nothing to replay: neither boundary has to exist. */
                return 0;
        }
        key.lsn = out->start;
        start = bsearch(&key, index, pos, sizeof(struct rbuf), &rbuf_cmp);
        if (start == NULL || start->lsn != out->start) {
                LOG(en->mod, "Start record is missing.");
                rbuf_print(out);
                return ERROR(-EIO);
        }
        key.lsn = out->end - 1;
        end = bsearch(&key, index, pos, sizeof(struct rbuf), &rbuf_cmp);
        if (end == NULL || end->lsn != out->end - 1) {
                LOG(en->mod, "End record is missing.");
                rbuf_print(out);
                return ERROR(-EIO);
        }
        for (struct rbuf *scan = start; scan < end; ++scan) {
                struct rbuf *next = scan + 1;
                if (next->lsn != scan->lsn + 1 || next->start < scan->start || next->end < scan->end) {
                        LOG(en->mod, "Non-sequential records.");
                        rbuf_print(scan);
                        rbuf_print(next);
                        return ERROR(-EIO);
                }
        }
        return 0;
}

static int wal_recovery_clean(struct wal_te *en, struct rbuf *index, int nr, lsn_t end) {
        bool erased = false;
        /* Replace unrecovered records with the snapshot just written, lest they confuse the next recovery. */
        for (int i = 0; i < nr; ++i) {
                const struct rbuf *r = &index[i];
                if (r->lsn >= end) {
                        int result = pwrite(en->fd[r->idx], en->snapbuf, sizeof *en->snapbuf, r->off);
                        if (result != sizeof *en->snapbuf) {
                                LOG(en->mod, "Cannot erase buffer.");
                                rbuf_print(r);
                                return ERROR(result < 0 ? -errno : -EIO);
                        }
                        erased = true;
                }
        }
        if (erased) {
                wal_sync_all(en);
        }
        return 0;
}

static int wal_recover_log(struct wal_te *en) {
        int          buf_nr = 0;
        int          buf_nr0;
        int          result;
        struct rbuf *index;
        int64_t     *size = alloca(sizeof size[0] * (1 << en->log_shift));
        en->layout = (struct wal_layout) {
                .id             = en->mod->seg.id,
                .log_shift      = en->log_shift,
                .log_size_shift = en->log_size_shift,
                .buf_size_shift = en->buf_size_shift
        };
        en->snapbuf->data.layout = en->layout;
        for (int i = 0; i < (1 << en->log_shift); ++i) {
                struct stat st;
                result = fstat(en->fd[i], &st);
                if (result != 0) {
                        LOG(en->mod, "Cannot stat log %04x.", i);
                        return ERROR(result);
                }
                size[i] = st.st_size;
                buf_nr += (st.st_size + en->buf_size - 1) >> en->buf_size_shift;
        }
        if (buf_nr == 0 || (en->flags & MAKE)) {
                return wal_recovery_done(en, 1, 1, NULL, 0);
        }
        result = wal_layout_check(en, size);
        if (UNLIKELY(result != 0)) {
                return ERROR(result);
        }
        index = mem_alloc(sizeof index[0] * buf_nr);
        if (index != NULL) {
                struct rbuf last = {};
                buf_nr0 = buf_nr;
                result = wal_index_build(en, &buf_nr, index, size, &last);
                if (result == 0 && buf_nr == 0) { /* The files have no groups. */
                        result = wal_recovery_done(en, 1, 1, NULL, 0);
                } else if (result == 0) {
                        void *buf0 = mem_alloc(en->buf_size);
                        void *buf1 = mem_alloc(en->buf_size);
                        if (buf0 != NULL && buf1 != NULL) {
                                /*
                                 * Let write-back write replayed nodes, so that a replay that dirties more nodes than the
                                 * cache holds can evict them. Everything replayed is in the durable log, and the start
                                 * of the log does not move before wal_recovery_done() (the WAL threads wait for
                                 * en->recovered), so an interrupted recovery replays the same records again.
                                 */
                                wal_lock(en);
                                en->replaying = true;
                                wal_unlock(en);
                                result = wal_index_replay(en, buf_nr, index, last.start, last.end, buf0, buf1) ?:
                                         cache_load(en->mod) ?:
                                         wal_recovery_done(en, last.start, last.end, index, buf_nr);
                        } else {
                                result = ERROR(-ENOMEM);
                        }
                        mem_free(buf1);
                        mem_free(buf0);
                } else {
                        for (int i = 0; i < buf_nr0; ++i) {
                                rbuf_print(&index[i]);
                        }
                }
                mem_free(index);
        } else {
                result = ERROR(-ENOMEM);
        }
        return result;
}

static struct t2_tx *wal_make(struct t2_te *engine) {
        struct wal_tx *tx = mem_alloc(sizeof *tx);
        if (LIKELY(tx != NULL)) {
                return &tx->base;
        } else {
                return NULL;
        }
}

static int wal_wait(struct t2_te *engine, struct t2_tx *trax, bool force) {
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        wal_wait_for(engine, tx->id, force);
        return 0;
}

static int wal_open(struct t2_te *engine, struct t2_tx *trax) {
        struct wal_te *en    = COF(engine, struct wal_te, base);
        struct wal_tx *tx    = COF(trax, struct wal_tx, base);
        uint64_t       start = COUNTERS ? READ_ONCE(en->mod->tick) : 0;
        int            delta = en->reserve_quantum;
        if (tx->reserved == 0) {
                if (UNLIKELY(en->log_size < wal_log_need(en) + delta)) {
                        return ERROR_INFO(-EAGAIN, "Concurrency is too high. Increase the log size", 0, 0);
                }
                tx->reserved = delta;
                wal_lock(en);
                mutex_lock(&en->curlock);
                while (wal_log_free(en) < wal_log_need(en) + delta) {
                        ++en->open_waiting; /* With the failed check under ->curlock: see wal_done(). */
                        mutex_unlock(&en->curlock);
                        if (!wal_progress(en, LOG_WRITE|LOG_SYNC|PAGE_WRITE|PAGE_SYNC|BUF_CLOSE, INT_MAX, 0)) {
                                wal_cond_wait(en, &en->logwait);
                        }
                        mutex_lock(&en->curlock);
                        --en->open_waiting;
                }
                en->reserved += delta;
                mutex_unlock(&en->curlock);
                wal_unlock(en);
        }
        CMOD(wal_open_wait_time, READ_ONCE(en->mod->tick) - start);
        ASSERT(en->reserved > 0); /* No locking is needed. */
        (void)start;
        return 0;
}

static void wal_close(struct t2_te *engine, struct t2_tx *trax) {
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        SET0(&tx->attach);
        SET0(&tx->ll.user); /* Records of a change that was not posted, e.g., of a duplicate insert. */
}

static void wal_unreserve(struct wal_te *en, struct wal_tx *tx) {
        if (tx->reserved > 0) {
                bool waiting;
                mutex_lock(&en->curlock);
                en->reserved -= tx->reserved;
                tx->reserved = 0;
                waiting = en->open_waiting > 0;
                mutex_unlock(&en->curlock);
                /*
                 * Either the waiter's check, under ->curlock, sees the release, or the release sees the waiter, which
                 * holds the WAL lock until it waits. ->curlock is dropped first: the WAL lock is taken before it.
                 */
                if (UNLIKELY(waiting)) {
                        WITH_LOCK_VOID(NOFAIL(pthread_cond_broadcast(&en->logwait)), &en->lock);
                }
        }
}

static void wal_tx_unreserve(struct t2 *mod, struct t2_tx *trax) {
        if (mod->te != NULL) {
                wal_unreserve(COF(mod->te, struct wal_te, base), COF(trax, struct wal_tx, base));
        }
}

static void wal_done(struct t2_te *engine, struct t2_tx *trax) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        wal_unreserve(en, tx);
        ll_tx_release(en->mod, &tx->ll);
        mem_free(tx);
}

static int wal_ll_reserve(struct t2_te *engine, struct t2_tx *trax, int32_t nodes) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        return ll_tx_reserve(en->mod, &tx->ll, nodes);
}

static void wal_ll_add(struct t2_te *engine, struct t2_tx *trax, int16_t user, const struct t2_buf *rec) {
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        ASSERT(IS_IN(user, tx->ll.user) && 0 < rec->len && rec->len <= T2_LL_REC_MAX);
        ASSERT(tx->ll.user[user].len == 0); /* One record of a user until the transaction is closed. */
        tx->ll.user[user] = *rec;
}

static void wal_tx_attach(struct t2 *mod, struct t2_tx *trax, int32_t nob, struct t2_txrec *txr, int32_t nr)
{
        struct wal_tx *tx = COF(trax, struct wal_tx, base);
        tx->attach = (struct t2_tx_updates) { .nob = nob, .nr = nr, .txr = txr };
}

static bool wal_pinned(const struct t2_te *engine, struct t2_node *n) {
        const struct wal_te *en = COF(engine, struct wal_te, base);
        return !READ_ONCE(en->replaying) && t2_lsnget(n) >= en->max_persistent;
}

static bool wal_throttle(const struct t2_te *engine, struct t2_node *nn) {
        const struct wal_te *en     = COF(engine, struct wal_te, base);
        struct node         *n      = (void *)nn;
        lsn_t                size   = en->log_size;
        lsn_t                spread = n->lsn_hi - n->lsn_lo;
        return spread >= (size >> 1) || (n->lsn_lo == en->start && spread >= (size >> 2)) || wal_log_free(en) < (size >> 1);
}

static lsn_t wal_limit(const struct wal_te *en) {
        struct cache *c = &en->mod->cache;
        lsn_t lim = en->max_paged + (cache_used(c) * (en->max_persistent - en->max_paged) >> c->shift);
        if (wal_log_free(en) < (en->log_size >> 1) || READ_ONCE(en->open_waiting) > 0 || atomic_load(&c->pool.waiting) > 0) {
                lim += (en->max_persistent - lim + 1) >> 1; /* Round up, to reach ->max_persistent eventually. */
        }
        return lim;
}

static bool wal_stop(struct t2_te *engine, struct t2_node *nn) {
        struct wal_te *en  = COF(engine, struct wal_te, base);
        struct node   *n   = (void *)nn;
        return n->lsn_lo >= wal_limit(en) && LIKELY(!en->quiesce) && !READ_ONCE(en->replaying);
}

static void wal_clean(struct t2_te *engine, struct t2_node **nodes, int nr) {
}

static int32_t wal_room(const struct t2_te *engine) {
        const struct wal_te *en = COF(engine, struct wal_te, base);
        return en->buf_size - SOF(struct wal_header) - SOF(struct wal_rec_header); /* See wal_buf_start(). */
}

/*
 * Nodes that are not queued for write-back yet will have at least this lsn. wal_diff() queues nodes before it unpins the
 * group, so all nodes of a persistent group are queued. ll_dirty() queues nodes before the group leaves ll_floor(), which
 * must be called last: a group is parked before it is written.
 */
static lsn_t wal_floor(struct t2_te *engine) {
        struct wal_te *en  = COF(engine, struct wal_te, base);
        lsn_t          max = __atomic_load_n(&en->max_persistent, __ATOMIC_ACQUIRE);
        return max != 0 ? min_64(max, ll_floor(en->mod)) : 0; /* 0: the log is not started, en->mod can be not set. */
}

static void wal_maxpaged(struct t2_te *te, lsn_t min) {
        struct wal_te *en = COF(te, struct wal_te, base);
        min = min_64(min, ll_floor(en->mod)); /* Before wal_lock(): ll->lock nests inside the log locks. */
        wal_lock(en);
        min = min_64(min, en->max_persistent);
        if (min > en->max_paged) {
                en->max_paged = min;
                wal_broadcast(en);
        }
        wal_unlock(en);
}

static lsn_t wal_lsn(struct t2_te *engine) { /* en->lsn changes under both ->lock and ->curlock, or in the replay. */
        struct wal_te *en = COF(engine, struct wal_te, base);
        return READ_ONCE(en->lsn);
}

static void wal_print(struct t2_te *engine) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        printf("start-persistent: %8"PRId64" | start-synced: %8"PRId64" | start-written: %8"PRId64" | start:        %8"PRId64" | max-paged: %8"PRId64"\n"
               "max-persistent:   %8"PRId64" | max-synced:   %8"PRId64" | max-written:   %8"PRId64" | max-inflight: %8"PRId64" | lsn:       %8"PRId64"\n"
               "ready:            %8"PRId32" | full:         %8"PRId32" | inflight:      %8"PRId32" | lim:          %8"PRId64" | max-wait   %8"PRId64"\n"
               "snapshot-hand:    %8"PRId32" | reserved:     %8"PRId64" | free:          %8"PRId64" (%3"PRId64"%%)\n",
               en->start_persistent, en->start_synced, en->start_written, en->start, en->max_paged,
               en->max_persistent, en->max_synced, en->max_written, en->max_inflight, en->lsn,
               en->ready_nr, en->full_nr, en->inflight_nr, wal_limit(en), en->max_wait,
               en->snapshot_hand, en->reserved, wal_log_free(en), (wal_log_free(en) * 100) >> en->log_size_shift);
}

static uint64_t sleep_sec_nsec(double duration, uint64_t *nsec) {
        uint64_t sec = duration;
        *nsec = (duration - sec) * BILLION;
        return sec;
}

static void wal_work(struct wal_te *en, uint32_t mask, int ops, pthread_cond_t *cond) {
        uint64_t sleep_nsec;
        uint64_t sleep_sec = sleep_sec_nsec(en->log_sleep, &sleep_nsec);
        wal_lock(en);
        while (!en->recovered && !en->shutdown) { /* t2_init() can fail before the replay. */
                wal_cond_wait(en, &en->logwait);
        }
        while (en->recovered) {
                struct timespec end;
                int             result;
                while (wal_progress(en, mask, ops, DAEMON)) {
                        ;
                }
                if (en->shutdown) {
                        break;
                }
                result = wal_cond_timedwait(en, cond, deadline(sleep_sec, sleep_nsec, &end));
                ASSERT(result == 0 || result == ETIMEDOUT);
        }
        wal_unlock(en);
}

static void wal_compression_set(struct t2_te *engine, int level) { /* t2_param::wal_compression: 0 default, < 0 none. */
        struct wal_te *en = COF(engine, struct wal_te, base);
        en->compression = level < 0 ? 0 : level ?: ZSTD_CLEVEL_DEFAULT - 1; /* TODO: ZSTD_defaultCLevel() in zstd v1.5.0. */
}

static void wal_writer_ctx_init(struct wal_te *en) {
        wal_writer_ctx.cctx    = en->compression > 0 ? ZSTD_createCCtx() : NULL;
        wal_writer_ctx.level   = en->compression;
        wal_writer_ctx.buf_len = ZSTD_compressBound(en->buf_size - sizeof (struct wal_header)) + sizeof (struct wal_header);
        wal_writer_ctx.buf     = en->directio ? mem_alloc_align(wal_writer_ctx.buf_len, DIRECTIO_ALIGNMENT) : mem_alloc(wal_writer_ctx.buf_len);
        if (UNLIKELY(wal_writer_ctx.cctx != NULL && wal_writer_ctx.buf == NULL)) { /* wal_write() compresses only with both. */
                ZSTD_freeCCtx(wal_writer_ctx.cctx);
                wal_writer_ctx.cctx = NULL;
        }
        ASSERT(en->directio ? (en->buf_size & (DIRECTIO_ALIGNMENT - 1)) == 0 : true);
}

static void wal_writer_ctx_fini() {
        if (wal_writer_ctx.cctx != NULL) {
                ZSTD_freeCCtx(wal_writer_ctx.cctx);
        }
        mem_free(wal_writer_ctx.buf);
}

static void *wal_aux_worker(void *arg) {
        struct wal_te *en = arg;
        t2_thread_register(en->mod, "t2.walauxworker");
        wal_writer_ctx_init(en);
        wal_work(en, LOG_SYNC|PAGE_WRITE|PAGE_SYNC|BUF_CLOSE, INT_MAX, &en->logwait);
        wal_writer_ctx_fini();
        t2_thread_degister(en->mod);
        return NULL;
}

static void *wal_worker(void *arg) {
        struct wal_te *en = arg;
        t2_thread_register(en->mod, "t2.walworker");
        wal_writer_ctx_init(en);
        wal_work(en, LOG_WRITE, INT_MAX, &en->bufwrite);
        wal_writer_ctx_fini();
        t2_thread_degister(en->mod);
        return NULL;
}

static bool wal_is(const struct t2_te *engine) {
        return engine->post == &wal_post;
}

static bool wal_is_valid(const struct t2_te *engine) {
        const struct wal_te *en = COF(engine, struct wal_te, base);
        return !wal_is(engine) || (en->buf_size >= WAL_BUF_MIN && en->log_shift <= en->log_size_shift &&
                                   en->log_size / WAL_LOG_MIN >= en->reserve_quantum);
}

static int wal_init(struct t2_te *engine, struct t2 *mod) {
        struct wal_te *en = COF(engine, struct wal_te, base);
        int            result;
        en->mod = mod;
        en->use_barrier = FORALL(i, 1 << en->log_shift, SCALL(mod, same, en->fd[i]));
        result = thread_start(&en->aux_worker, &wal_aux_worker, en);
        if (result == 0) { /* TODO: Fix error cleanup. */
                for (int i = 0; result == 0 && i < en->nr_workers; ++i) {
                        NOFAIL(thread_start(&en->worker[i], &wal_worker, en));
                }
                if (result == 0 && (en->flags & MAKE)) { /* A new log is empty: transactions can be used at once. */
                        result = wal_recover_log(en);
                        ASSERT(result == 0 ? wal_invariant(en) : true);
                }
        }
        return result;
}

static int wal_recover(struct t2_te *engine) { /* After seg_init() and ll_init(), see t2_init(). */
        struct wal_te *en     = COF(engine, struct wal_te, base);
        int            result = ll_pool(en->mod, en->log_size) ?: (en->recovered ? 0 : wal_recover_log(en));
        ASSERT(result == 0 ? wal_invariant(en) : true);
        return result;
}

#else /* TRANSACTIONS */
static struct t2_te *wal_prep(const char *logname, int nr_bufs, int buf_size, int32_t flags, int workers, int log_shift, double log_sleep,
                              uint64_t age_limit, uint64_t sync_age, uint64_t sync_nob, lsn_t max_log, int reserve_quantum,
                              int threshold_paged, int threshold_page, int threshold_log_syncd, int threshold_log_sync, int ready_lo, bool directio, bool crc) {
        return NULL; /* TODO: For bn.c. */
}

static void wal_pulse(struct t2 *mod) {
}

static void wal_compression_set(struct t2_te *engine, int level) {
}

static void wal_tx_unreserve(struct t2 *mod, struct t2_tx *trax) {
}

static bool wal_is(const struct t2_te *engine) {
        return false;
}

static bool wal_is_valid(const struct t2_te *engine) {
        return true;
}

#endif /* TRANSACTIONS */

#if UT || BN

/* @mock */

struct mock_storage {
        struct t2_storage gen;
};

static int mso_init(struct t2_storage *storage, bool make) {
        return 0;
}

static void mso_fini(struct t2_storage *storage) {
}

static taddr_t mso_alloc(struct t2_storage *storage, int shift_min, int shift_max) {
        void *addr;
        taddr_t result = posix_memalign(&addr, 1ul << TADDR_MIN_SHIFT,
                                        1ul << shift_max);
        if (LIKELY(result == 0)) {
                ASSERT(((uint64_t)addr & TADDR_ADDR_MASK) == (uint64_t)addr);
                memset(addr, 0, 1ul << shift_max);
                result = taddr_make((uint64_t)addr, shift_max);
        } else {
                result = ERROR(-result);
        }
        return result;
}

static void mso_free(struct t2_storage *storage, taddr_t addr) {
        free((void *)taddr_saddr(addr));
}

static int mso_read(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *dst) {
        void *src = (void *)taddr_saddr(addr);
        ASSERT(taddr_ssize(addr) == REDUCE(i, nr, 0, + dst[i].iov_len));
        if (taddr_ssize(addr) <= 4096 && FORALL(i, taddr_ssize(addr) / 8, addr_is_valid((void *)taddr_saddr(addr) + 8 * i))) {
                for (int i = 0; i < nr; ++i) {
                        memcpy(dst[i].iov_base, src, dst[i].iov_len);
                        src += dst[i].iov_len;
                }
                return 0;
        } else {
                return -ESTALE;
        }
}

static struct t2_io_ctx *mso_create(struct t2_storage *storage, int queue) {
        return NULL;
}

static int mso_write(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *src, struct t2_io_ctx *ctx, void *arg) {
        void *dst = (void *)taddr_saddr(addr);
        ASSERT(taddr_ssize(addr) == REDUCE(i, nr, 0, + src[i].iov_len));
        for (int i = 0; i < nr; ++i) {
                memcpy(dst, src[i].iov_base, src[i].iov_len);
                dst += src[i].iov_len;
        }
        return 0;
}

static void *mso_end(struct t2_storage *storage, struct t2_io_ctx *ioctx, int32_t *nob, bool wait) {
        return NULL;
}

static void mso_done(struct t2_storage *storage, struct t2_io_ctx *ctx) {
}

static int mso_sync(struct t2_storage *storage, bool barrier) {
        return 0;
}

static bool mso_same(struct t2_storage *storage, int fd) {
        return false;
}

static int mso_replay(struct t2_storage *storage, taddr_t addr, enum t2_txr_op op) {
        return 0;
}

static struct t2_storage_op mock_storage_op = {
        .name     = "mock-storage-op",
        .init     = &mso_init,
        .fini     = &mso_fini,
        .create   = &mso_create,
        .done     = &mso_done,
        .alloc    = &mso_alloc,
        .free     = &mso_free,
        .read     = &mso_read,
        .write    = &mso_write,
        .end      = &mso_end,
        .sync     = &mso_sync,
        .same     = &mso_same,
        .replay   = &mso_replay
};

static __attribute__((unused)) struct t2_storage mock_storage = {
        .op = &mock_storage_op
};

#endif /* UT || BN */

/* @file */

#if !defined(T2_FRAG_SHIFT)
#define T2_FRAG_SHIFT (8) /* Files of the storage, see frag_select(): more of them contend less for the inode lock. */
#endif

enum {
        FRAG_SHIFT  = T2_FRAG_SHIFT,
        FRAG_NR     = 1 << FRAG_SHIFT,
        FRAG_MASK   = FRAG_NR - 1,
        BASE_SHIFT  = 64 - 8 - 16
};

SASSERT(FRAG_SHIFT <= 16);
SASSERT(BASE_SHIFT + FRAG_SHIFT < 64 - 8);

struct file_storage {
        struct t2_storage gen;
        const char       *filename;
        pthread_mutex_t   lock;
        int               fd[FRAG_NR];
        int               hand;
        uint64_t          frag_free[FRAG_NR];
        bool              allsame;
        dev_t             device;
        bool              kill_switch;
        pthread_mutex_t   sync_lock; /* Serialises the users of sync_ring. */
        struct io_uring  *sync_ring; /* For file_sync_async(), NULL if not available. */
};

enum { FREE0 = 2 * 1024 * 1024 };
SASSERT((long)FREE0 >= (long)SB_SIZE + ((long)SB_LL_SIZE << LL_NODE_SHIFT));
static const char file_fmt[] = "%s.%03x";

static void file_kill_check(struct file_storage *fs) {
        if (UNLIKELY(fs->kill_switch)) { /* Racy on purpose: io racing with file_kill() may or may not get through. */
                wait_forever();
        }
}

static void file_kill(struct file_storage *fs) {
        mutex_lock(&fs->lock);
        fs->kill_switch = true;
        /* Leave with the mutex held. */
}

static void file_sync_init(struct file_storage *fs);
static void file_sync_fini(struct file_storage *fs);

static int file_init(struct t2_storage *storage, bool make) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        struct stat st;
        int namesize = strlen(fs->filename) + 10;
        char name[namesize]; /* VLA */
        NOFAIL(pthread_mutex_init(&fs->lock, NULL));
        NOFAIL(pthread_mutex_init(&fs->sync_lock, NULL));
        fs->sync_ring = NULL;
        fs->allsame = true;
        for (int i = 0; i < ARRAY_SIZE(fs->frag_free); ++i) {
                snprintf(name, namesize, file_fmt, fs->filename, i);
                fs->fd[i] = open(name, O_RDWR | O_CREAT, 0777);
                if (fs->fd[i] < 0) {
                        return ERROR(-errno);
                }
                NOFAIL(fstat(fs->fd[i], &st));
                if ((st.st_mode & S_IFMT) != S_IFREG) {
                        return ERROR(-EINVAL);
                }
                if (make) {
                        int result = ftruncate(fs->fd[i], FREE0);
                        if (result != 0) {
                                return ERROR(result);
                        }
                        fs->frag_free[i] = FREE0;
                } else {
                        /* Rounded up: file_replay() used to leave files with unaligned sizes. */
                        fs->frag_free[i] = max_64((st.st_size + MASK(TADDR_MIN_SHIFT)) & ~(uint64_t)MASK(TADDR_MIN_SHIFT), FREE0);
                }
                if (i == 0) {
                        fs->device = st.st_dev;
                }
                fs->allsame &= (st.st_dev == fs->device);
        }
        file_sync_init(fs);
        return 0;
}

static void file_fini(struct t2_storage *storage) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        NOFAIL(pthread_mutex_destroy(&fs->lock));
        file_sync_fini(fs);
        NOFAIL(pthread_mutex_destroy(&fs->sync_lock));
        for (int i = 0; i < FRAG_NR; ++i) {
                if (fs->fd[i] > 0) {
                        fsync(fs->fd[i]);
                        close(fs->fd[i]);
                        fs->fd[i] = -1;
                }
        }
}

static int frag(struct file_storage *fs, taddr_t addr) {
        return (addr >> BASE_SHIFT) & 0xffff;
}

static int frag_select(struct file_storage *fs) {
        return fs->hand++ & FRAG_MASK;
}

static uint64_t frag_off(uint64_t off) {
        return off & ~(0xffffull << BASE_SHIFT);
}

static taddr_t file_alloc(struct t2_storage *storage, int shift_min, int shift_max) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        taddr_t              result;
        int                  hand;
        uint64_t             lim;
        file_kill_check(fs);
        mutex_lock(&fs->lock);
        hand = frag_select(fs);
        lim = fs->frag_free[hand] + (1ull << shift_min);
        if (UNLIKELY(lim >= 1ull << BASE_SHIFT)) {
                result = ERROR(-ENOSPC);
        } else {
                result = taddr_make(fs->frag_free[hand] | ((uint64_t)hand << BASE_SHIFT), shift_min);
                fs->frag_free[hand] = lim;
        }
        mutex_unlock(&fs->lock);
        return result;
}

static void file_free(struct t2_storage *storage, taddr_t addr) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        file_kill_check(fs);
        if (!TRANSACTIONS) { /* TODO: Must be WALed. */
                mutex_lock(&fs->lock);
                fd_prune(fs->fd[frag(fs, addr)], frag_off(taddr_saddr(addr)), taddr_ssize(addr));
                mutex_unlock(&fs->lock);
        }
}

static int file_read(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *dst) {
        struct file_storage *fs    = COF(storage, struct file_storage, gen);
        uint64_t             off   = frag_off(taddr_saddr(addr));
        int                  fr    = frag(fs, addr);
        int                  result;
        ASSERT(taddr_ssize(addr) == REDUCE(i, nr, 0, + dst[i].iov_len));
        file_kill_check(fs);
        if (UNLIKELY(fr > FRAG_NR)) {
                return -ESTALE;
        }
        if (UNLIKELY(off >= fs->frag_free[fr])) {
                return -ESTALE;
        }
        CINC(file_read);
        CADD(file_read_bytes, taddr_ssize(addr));
        result = preadv(fs->fd[fr], dst, nr, off);
        if (LIKELY(result == taddr_ssize(addr))) {
                return 0;
        } else if (result < 0) {
                return ERROR(result);
        } else {
                return -ESTALE;
        }
}

#if USE_URING

/* @uring */
#include <liburing.h>

enum {
        URING_FLAGS = 0
};

struct file_ctx {
        struct io_uring ring;
};

static int file_async_start(struct file_storage *fs, taddr_t addr, int nr, struct iovec *src, struct t2_io_ctx *ioctx, void *arg) {
        uint64_t             off = frag_off(taddr_saddr(addr));
        int                  fr  = frag(fs, addr);
        struct file_ctx     *ctx = (void *)ioctx;
        struct io_uring_sqe *sqe = io_uring_get_sqe(&ctx->ring);
        if (LIKELY(sqe != NULL)) {
                io_uring_prep_writev(sqe, fs->fd[fr], src, nr, off);
                io_uring_sqe_set_data(sqe, arg);
                io_uring_submit(&ctx->ring);
                return 0;
        } else {
                return ERROR(-EAGAIN);
        }
}

static struct t2_io_ctx *file_create(struct t2_storage *storage, int queue) {
        struct file_ctx *ctx = mem_alloc(sizeof *ctx);
        file_kill_check((void *)storage);
        if (ctx != NULL) {
                int result = io_uring_queue_init(queue, &ctx->ring, URING_FLAGS);
                if (result < 0) {
                        return EPTR(result);
                } else {
                        return (void *)ctx;
                }
        } else {
                return EPTR(-ENOMEM);
        }
}

static void file_done(struct t2_storage *storage, struct t2_io_ctx *arg) {
        struct file_ctx *ctx = (void *)arg;
        file_kill_check((void *)storage);
        io_uring_queue_exit(&ctx->ring);
        mem_free(ctx);
}

static void *file_end(struct t2_storage *storage, struct t2_io_ctx *ioctx, int32_t *nob, bool wait) {
        struct io_uring_cqe *cqe;
        struct file_ctx     *ctx = (void *)ioctx;
        int                  result;
        file_kill_check((void *)storage);
        if (ctx == NULL) {
                return NULL;
        }
        do { /* A signal (e.g., from a profiler) interrupts the wait, but not the io. */
                result = (wait ? io_uring_wait_cqe : io_uring_peek_cqe)(&ctx->ring, &cqe);
        } while (UNLIKELY(result == -EINTR));
        if (LIKELY(result == 0)) {
                void *arg = io_uring_cqe_get_data(cqe);
                *nob = cqe->res;
                io_uring_cqe_seen(&ctx->ring, cqe);
                return arg;
        } else if (result == -EAGAIN) {
                return NULL;
        } else {
                return EPTR(result);
        }
}

enum {
        SYNC_QUEUE = 256
};

static void file_sync_init(struct file_storage *fs) {
        if (FRAG_NR > 1) {
                struct io_uring *ring = mem_alloc(sizeof *ring);
                if (ring != NULL && io_uring_queue_init(min_32(FRAG_NR, SYNC_QUEUE), ring, URING_FLAGS) == 0) {
                        fs->sync_ring = ring;
                } else {
                        mem_free(ring);
                }
        }
}

static void file_sync_fini(struct file_storage *fs) {
        if (fs->sync_ring != NULL) {
                io_uring_queue_exit(fs->sync_ring);
                mem_free(fs->sync_ring);
                fs->sync_ring = NULL;
        }
}

static bool file_sync_async(struct file_storage *fs, int *result) {
        struct io_uring *ring;
        int              queue = min_32(FRAG_NR, SYNC_QUEUE);
        bool             broken = false;
        mutex_lock(&fs->sync_lock);
        ring = fs->sync_ring;
        if (ring == NULL) {
                mutex_unlock(&fs->sync_lock);
                return false;
        }
        *result = 0;
        for (int i = 0; i < FRAG_NR && *result == 0; i += queue) {
                int nr = min_32(FRAG_NR - i, queue);
                int submitted;
                for (int j = 0; j < nr; ++j) {
                        struct io_uring_sqe *sqe = io_uring_get_sqe(ring);
                        ASSERT(sqe != NULL);
                        io_uring_prep_fsync(sqe, fs->fd[i + j], IORING_FSYNC_DATASYNC);
                }
                submitted = io_uring_submit(ring);
                if (UNLIKELY(submitted != nr)) {
                        *result = ERROR(submitted < 0 ? submitted : -EIO);
                        broken = true;
                }
                for (int j = 0; j < submitted; ++j) {
                        struct io_uring_cqe *cqe;
                        int                  rc;
                        do { /* A signal (e.g., from a profiler) interrupts the wait, but not the io. */
                                rc = io_uring_wait_cqe(ring, &cqe);
                        } while (UNLIKELY(rc == -EINTR));
                        if (UNLIKELY(rc < 0)) {
                                *result = *result ?: ERROR(rc);
                                broken = true;
                                break;
                        }
                        if (UNLIKELY(cqe->res < 0)) {
                                *result = *result ?: ERROR(cqe->res);
                        }
                        io_uring_cqe_seen(ring, cqe);
                }
        }
        if (UNLIKELY(broken)) { /* Unsubmitted or uncollected requests would confuse the next sync: fall back to fdatasync(). */
                file_sync_fini(fs);
        }
        mutex_unlock(&fs->sync_lock);
        return true;
}

#elif USE_AIO

/* @aio */

struct iorec {
        struct aiocb  cb;
        void         *arg;
};

struct aio_ctx {
        int          nr;
        int          scan;
        struct iorec queue[0];
};

static int file_async_start(struct file_storage *fs, taddr_t addr, int nr, struct iovec *src, struct t2_io_ctx *ioctx, void *arg) {
        struct aio_ctx *ctx = (void *)ioctx;
        int             result;
        ASSERT(arg != NULL);
        ASSERT(nr == 1);
        for (int i = 0; i < ctx->nr; ++i) {
                struct iorec *ior = &ctx->queue[ctx->scan++ & (ctx->nr - 1)];
                if (ior->arg == NULL) {
                        ior->cb = (struct aiocb) {
                                .aio_fildes = fs->fd[frag(fs, addr)],
                                .aio_offset = frag_off(taddr_saddr(addr)),
                                .aio_buf    = src[0].iov_base,
                                .aio_nbytes = taddr_ssize(addr),
                        };
                        result = aio_write(&ior->cb);
                        ior->arg = result == 0 ? arg : NULL;
                        return result != 0 ? ERROR(-errno) : 0;
                }
        }
        return ERROR(-EAGAIN);
}

static struct t2_io_ctx *file_create(struct t2_storage *storage, int nr) {
        ASSERT((nr & (nr - 1)) == 0);
        nr = min_32(nr, IO_QUEUE);
        struct aio_ctx *ctx = mem_alloc(sizeof *ctx + nr * sizeof ctx->queue[0]);
        file_kill_check((void *)storage);
        if (ctx != NULL) {
                ctx->nr = nr;
                return (void *)ctx;
        } else {
                return EPTR(-ENOMEM);
        }
}

static void file_done(struct t2_storage *storage, struct t2_io_ctx *arg) {
        struct aio_ctx *ctx = (void *)arg;
        file_kill_check((void *)storage);
        ASSERT(FORALL(i, ctx->nr, ctx->queue[i].arg == NULL));
        mem_free(ctx);
}

static void *file_end(struct t2_storage *storage, struct t2_io_ctx *ioctx, int32_t *nob, bool wait) {
        struct aio_ctx *ctx = (void *)ioctx;
        file_kill_check((void *)storage);
        if (ctx == NULL) {
                return NULL;
        }
        while (true) {
                struct iorec *ior;
                int           result;
                for (int i = 0; i < ctx->nr; ++i) {
                        ior = &ctx->queue[i];
                        if (ior->arg != NULL) {
                                result = aio_error(&ior->cb);
                                if (result != EINPROGRESS) {
                                        void *arg = ior->arg;
                                        result = aio_return(&ior->cb);
                                        *nob = result >= 0 ? result : ERROR(-errno);
                                        ior->arg = NULL;
                                        return arg;
                                }
                        }
                }
                if (!wait) {
                        return NULL;
                } else {
                        const struct aiocb *wait[COUNT(i, ctx->nr, ctx->queue[i].arg != NULL)]; /* VLA! */
                        int                 pos = 0;
                        for (int i = 0; i < ctx->nr; ++i) {
                                if (ctx->queue[i].arg != NULL) {
                                        wait[pos++] = &ctx->queue[i].cb;
                                }
                        }
                        ASSERT(pos == ARRAY_SIZE(wait));
                        result = aio_suspend(wait, ARRAY_SIZE(wait), NULL);
                        if (result != 0 && errno != EINTR) { /* On EINTR, re-scan the queue. */
                                return EPTR(-errno);
                        }
                }
        }
}

#endif

#if !USE_URING
static void file_sync_init(struct file_storage *fs) {
}

static void file_sync_fini(struct file_storage *fs) {
}
#endif


static int file_write(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *src, struct t2_io_ctx *ioctx, void *arg) {
        struct file_storage *fs  = COF(storage, struct file_storage, gen);
        uint64_t             off = frag_off(taddr_saddr(addr));
        int                  fr  = frag(fs, addr);
        int                  result;
        file_kill_check(fs);
        ASSERT(taddr_ssize(addr) == REDUCE(i, nr, 0, + src[i].iov_len));
        if (UNLIKELY(fr > FRAG_NR)) {
                return -ESTALE;
        }
        if (UNLIKELY(off >= fs->frag_free[fr])) {
                return -ESTALE;
        }
        CINC(file_write);
        CADD(file_write_bytes, taddr_ssize(addr));
        if (UNLIKELY(ioctx == NULL)) {
                result = pwritev(fs->fd[fr], src, nr, off);
                if (LIKELY(result == taddr_ssize(addr))) {
                        return +1; /* Sync IO. */
                } else if (result < 0) {
                        return ERROR(-errno);
                } else {
                        return ERROR(-EIO);
                }
        } else {
                result = file_async_start(fs, addr, nr, src, ioctx, arg);
                if (UNLIKELY(result == -EAGAIN)) { /* Recurse synchronously. */
                        result = file_write(storage, addr, nr, src, NULL, NULL);
                }
                return result;
        }
}

static int file_sync(struct t2_storage *storage, bool barrier) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        int result = 0;
        file_kill_check(fs);
#if USE_URING /* On Linux, a barrier is a full sync, see fd_barrier(). */
        if (file_sync_async(fs, &result)) {
                return result;
        }
#endif
        for (int i = 0; i < FRAG_NR; ++i) {
                int rc = (barrier ? fd_barrier : fd_sync)(fs->fd[i]);
                result = result ?: rc;
        }
        return result;
}

static bool file_same(struct t2_storage *storage, int fd) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        struct stat st;
        NOFAIL(fstat(fd, &st));
        return fs->allsame && st.st_dev == fs->device;
}

static int file_replay(struct t2_storage *storage, taddr_t addr, enum t2_txr_op op) {
        struct file_storage *fs = COF(storage, struct file_storage, gen);
        int      fr  = frag(fs, addr);
        uint64_t off = frag_off(taddr_saddr(addr));
        ASSERT(op ==  T2_TXR_ALLOC || op ==  T2_TXR_DEALLOC);
        mutex_lock(&fs->lock);
        if (op == T2_TXR_ALLOC) {
                uint64_t end = off + taddr_ssize(addr);
                if (end > fs->frag_free[fr]) {
                        int result = ftruncate(fs->fd[fr], end);
                        (void)result; /* Suppress 'warn_unused_result'. */
                        fs->frag_free[fr] = end;
                }
        } else {
                /* fd_prune(fs->fd[fr], off, taddr_ssize(addr)); */
        }
        mutex_unlock(&fs->lock);
        return 0;
}

static struct t2_storage_op file_storage_op = {
        .name     = "file-storage-op",
        .init     = &file_init,
        .fini     = &file_fini,
        .create   = &file_create,
        .done     = &file_done,
        .alloc    = &file_alloc,
        .free     = &file_free,
        .read     = &file_read,
        .write    = &file_write,
        .end      = &file_end,
        .sync     = &file_sync,
        .same     = &file_same,
        .replay   = &file_replay
};

static struct file_storage file_storage = {
        .gen      = { .op = &file_storage_op },
        .filename = "./pages/p"
};

static struct t2_storage *file_storage_prep(const char *path, int32_t frag_nr) { /* For t2_init_with(). */
        if (frag_nr != 0 && frag_nr != FRAG_NR) {
                return NULL;
        }
        file_storage.filename = path;
        return &file_storage.gen;
}

#if UT || BN

/* @cached */

#if UT

/*
 * Cached storage: a volatile write cache over a substrate, as a device or the page cache has.
 *
 * A write is copied into the cache in units of 1 << shift bytes, keeping the latest contents of each unit, and
 * completes at once: its completion says nothing about durability. A daemon writes random cached units to the
 * substrate at random times; a sync writes all units cached when it starts, in random order, then syncs the substrate.
 * Reads see the cache over the substrate. Killing the process loses the cache, leaving in the substrate an arbitrary
 * subset of the writes since the last sync, torn at unit boundaries: a crash as after a power failure.
 */

struct cached_unit {
        struct cached_unit *next;    /* Hash chain. */
        uint64_t            key;     /* Storage address of the unit, see taddr_saddr(). */
        int32_t             pos;     /* Index in cached_storage::dirty. */
        uint64_t            version; /* Bumped by every write of the unit. */
        char                data[];
};

struct cached_storage {
        struct t2_storage    gen;
        struct t2_storage   *substrate;
        int                  shift;       /* Unit size: the granularity of torn writes. */
        int                  hshift;
        int                  sleep_range; /* Daemon pauses, microseconds. */
        int                  batch;       /* Units written by the daemon at once, at most. */
        uint64_t             seed;        /* 0: from the time. */
        struct cached_unit **hash;
        struct cached_unit **dirty;       /* All cached units, for random choice. */
        int32_t              nr;
        int32_t              cap;
        uint64_t             version;
        uint64_t             rnd;
        pthread_mutex_t      lock;        /* Protects the fields above. */
        pthread_mutex_t      wlock;       /* Serialises write-outs: an older unit never overwrites a newer one. */
        pthread_t            daemon;
        bool                 shutdown;
};

struct cached_done { /* A completed asynchronous write, returned by ->end(). */
        struct cds_list_head linkage;
        void                *arg;
        int32_t              nob;
};

struct cached_ctx {
        pthread_mutex_t      lock;
        pthread_cond_t       cond; /* Signalled when a completion is added. */
        struct cds_list_head done;
};

static uint64_t cached_rand(struct cached_storage *cs) { /* Under cs->lock. */
        cs->rnd ^= cs->rnd << 13;
        cs->rnd ^= cs->rnd >> 7;
        cs->rnd ^= cs->rnd << 17;
        return cs->rnd;
}

static struct cached_unit **cached_link(struct cached_storage *cs, uint64_t key) {
        struct cached_unit **link = &cs->hash[ht_hash64(key >> cs->shift) & MASK(cs->hshift)];
        while (*link != NULL && (*link)->key != key) {
                link = &(*link)->next;
        }
        return link;
}

static void cached_remove(struct cached_storage *cs, struct cached_unit *u) {
        struct cached_unit **link = cached_link(cs, u->key);
        ASSERT(*link == u);
        *link = u->next;
        cs->dirty[u->pos] = cs->dirty[--cs->nr];
        cs->dirty[u->pos]->pos = u->pos;
        mem_free(u);
}

static void iov_copy(const struct iovec *iov, int nr, int64_t off, void *buf, int64_t len, bool out) {
        /* Copies len bytes between buf and the iov at offset off: out of the iov if out, else into it. */
        for (int i = 0; i < nr && len > 0; ++i) {
                if (off >= (int64_t)iov[i].iov_len) {
                        off -= iov[i].iov_len;
                } else {
                        int64_t n = min_64(len, iov[i].iov_len - off);
                        if (out) {
                                memcpy(buf, iov[i].iov_base + off, n);
                        } else {
                                memcpy(iov[i].iov_base + off, buf, n);
                        }
                        buf += n;
                        len -= n;
                        off = 0;
                }
        }
        ASSERT(len == 0);
}

static int cached_writeout(struct cached_storage *cs, uint64_t key) { /* Under cs->wlock, not cs->lock. */
        int32_t             size = 1 << cs->shift;
        char                buf[size];
        struct iovec        vec  = { .iov_base = buf, .iov_len = size };
        struct cached_unit *u;
        uint64_t            version;
        int                 result;
        mutex_lock(&cs->lock);
        u = *cached_link(cs, key);
        if (u == NULL) {
                mutex_unlock(&cs->lock);
                return 0;
        }
        memcpy(buf, u->data, size);
        version = u->version;
        mutex_unlock(&cs->lock);
        result = cs->substrate->op->write(cs->substrate, taddr_make(key, cs->shift), 1, &vec, NULL, NULL);
        mutex_lock(&cs->lock);
        u = *cached_link(cs, key);
        if (u != NULL && u->version == version) { /* Not written again meanwhile: now in the substrate. */
                cached_remove(cs, u);
        }
        mutex_unlock(&cs->lock);
        return result < 0 ? result : 0;
}

static void *cached_daemon(void *arg) {
        struct cached_storage *cs = arg;
        while (!READ_ONCE(cs->shutdown)) {
                uint64_t r;
                WITH_LOCK_VOID(r = cached_rand(cs), &cs->lock);
                usleep(r % cs->sleep_range);
                mutex_lock(&cs->wlock);
                for (int i = 1 + (r >> 32) % cs->batch; i > 0; --i) {
                        uint64_t key  = 0;
                        bool     some = false;
                        mutex_lock(&cs->lock);
                        if (cs->nr > 0) {
                                key  = cs->dirty[cached_rand(cs) % cs->nr]->key;
                                some = true;
                        }
                        mutex_unlock(&cs->lock);
                        if (!some) {
                                break;
                        }
                        NOFAIL(cached_writeout(cs, key));
                }
                mutex_unlock(&cs->wlock);
        }
        return NULL;
}

static int cached_sync(struct t2_storage *storage, bool barrier) {
        struct cached_storage *cs   = COF(storage, struct cached_storage, gen);
        uint64_t              *keys = NULL;
        int32_t                nr;
        int                    result = 0;
        mutex_lock(&cs->wlock);
        mutex_lock(&cs->lock);
        nr = cs->nr;
        if (nr > 0) {
                keys = mem_alloc(nr * sizeof keys[0]);
                if (keys == NULL) {
                        result = ERROR(-ENOMEM);
                } else {
                        for (int32_t i = 0; i < nr; ++i) { /* All units cached when the sync starts, in random order. */
                                int32_t j = cached_rand(cs) % (i + 1);
                                keys[i] = keys[j];
                                keys[j] = cs->dirty[i]->key;
                        }
                }
        }
        mutex_unlock(&cs->lock);
        for (int32_t i = 0; i < nr && result == 0; ++i) {
                result = cached_writeout(cs, keys[i]);
        }
        mutex_unlock(&cs->wlock);
        mem_free(keys);
        return result ?: cs->substrate->op->sync(cs->substrate, barrier);
}

static int cached_init(struct t2_storage *storage, bool make) {
        struct cached_storage *cs = COF(storage, struct cached_storage, gen);
        int                    result;
        ASSERT((int)TADDR_MIN_SHIFT <= cs->shift && cs->shift <= (int)TADDR_MIN_SHIFT + 3 && cs->sleep_range > 0 && cs->batch > 0 &&
               cs->hshift > 0 && cs->hshift < 32);
        cs->hash  = mem_alloc((1ull << cs->hshift) * sizeof cs->hash[0]);
        cs->cap   = 1024;
        cs->dirty = mem_alloc(cs->cap * sizeof cs->dirty[0]);
        if (cs->hash == NULL || cs->dirty == NULL) {
                mem_free(cs->hash);
                mem_free(cs->dirty);
                return ERROR(-ENOMEM);
        }
        cs->nr       = 0;
        cs->version  = 0;
        cs->rnd      = cs->seed ?: (uint64_t)time(NULL) ^ getpid() ^ 0x5851f42d4c957f2dull;
        cs->shutdown = false;
        printf("Cached storage: unit %i, seed %"PRIu64".\n", 1 << cs->shift, cs->rnd);
        NOFAIL(pthread_mutex_init(&cs->lock, NULL));
        NOFAIL(pthread_mutex_init(&cs->wlock, NULL));
        result = cs->substrate->op->init(cs->substrate, make);
        if (result == 0) {
                NOFAIL(thread_start(&cs->daemon, &cached_daemon, cs));
        }
        return result;
}

static void cached_fini(struct t2_storage *storage) {
        struct cached_storage *cs = COF(storage, struct cached_storage, gen);
        WRITE_ONCE(cs->shutdown, true);
        NOFAIL(pthread_join(cs->daemon, NULL));
        NOFAIL(cached_sync(storage, false)); /* A clean shutdown writes everything. */
        ASSERT(cs->nr == 0);
        mem_free(cs->hash);
        mem_free(cs->dirty);
        NOFAIL(pthread_mutex_destroy(&cs->wlock));
        NOFAIL(pthread_mutex_destroy(&cs->lock));
        cs->substrate->op->fini(cs->substrate);
}

static struct t2_io_ctx *cached_create(struct t2_storage *storage, int queue) {
        struct cached_ctx *ctx = mem_alloc(sizeof *ctx);
        if (ctx != NULL) {
                NOFAIL(pthread_mutex_init(&ctx->lock, NULL));
                NOFAIL(pthread_cond_init(&ctx->cond, NULL));
                CDS_INIT_LIST_HEAD(&ctx->done);
                return (void *)ctx;
        } else {
                return EPTR(-ENOMEM);
        }
}

static void cached_done(struct t2_storage *storage, struct t2_io_ctx *arg) {
        struct cached_ctx *ctx = (void *)arg;
        ASSERT(cds_list_empty(&ctx->done));
        NOFAIL(pthread_cond_destroy(&ctx->cond));
        NOFAIL(pthread_mutex_destroy(&ctx->lock));
        mem_free(ctx);
}

static taddr_t cached_alloc(struct t2_storage *storage, int shift_min, int shift_max) {
        struct cached_storage *cs = COF(storage, struct cached_storage, gen);
        return cs->substrate->op->alloc(cs->substrate, shift_min, shift_max);
}

static void cached_free(struct t2_storage *storage, taddr_t addr) {
        struct cached_storage *cs = COF(storage, struct cached_storage, gen);
        cs->substrate->op->free(cs->substrate, addr);
}

static int cached_read(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *dst) {
        struct cached_storage *cs     = COF(storage, struct cached_storage, gen);
        int32_t                size   = taddr_ssize(addr);
        int32_t                unit   = 1 << cs->shift;
        int32_t                hit    = 0;
        int                    result = cs->substrate->op->read(cs->substrate, addr, nr, dst);
        if (result != 0) { /* Perhaps never written to the substrate: the cache can still cover it. */
                for (int i = 0; i < nr; ++i) {
                        memset(dst[i].iov_base, 0, dst[i].iov_len);
                }
        }
        mutex_lock(&cs->lock);
        for (int32_t off = 0; off < size; off += unit) {
                struct cached_unit *u = *cached_link(cs, taddr_saddr(addr) + off);
                if (u != NULL) {
                        iov_copy(dst, nr, off, u->data, unit, false);
                        ++hit;
                }
        }
        mutex_unlock(&cs->lock);
        return result != 0 && hit * unit < size ? result : 0;
}

static int cached_write(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *src, struct t2_io_ctx *ioctx, void *arg) {
        struct cached_storage *cs   = COF(storage, struct cached_storage, gen);
        struct cached_ctx     *ctx  = (void *)ioctx;
        int32_t                size = taddr_ssize(addr);
        int32_t                unit = 1 << cs->shift;
        struct cached_done    *done = NULL;
        ASSERT(size % unit == 0 && size == REDUCE(i, nr, 0, + src[i].iov_len));
        if (ctx != NULL && (done = mem_alloc(sizeof *done)) == NULL) {
                return ERROR(-ENOMEM);
        }
        mutex_lock(&cs->lock);
        for (int32_t off = 0; off < size; off += unit) {
                uint64_t            key  = taddr_saddr(addr) + off;
                struct cached_unit **link = cached_link(cs, key);
                struct cached_unit  *u    = *link;
                if (u == NULL) {
                        if (cs->nr == cs->cap) {
                                struct cached_unit **dirty = mem_alloc(2 * cs->cap * sizeof dirty[0]);
                                if (dirty == NULL) {
                                        mutex_unlock(&cs->lock);
                                        mem_free(done);
                                        return ERROR(-ENOMEM);
                                }
                                memcpy(dirty, cs->dirty, cs->nr * sizeof dirty[0]);
                                mem_free(cs->dirty);
                                cs->dirty = dirty;
                                cs->cap *= 2;
                        }
                        u = mem_alloc(sizeof *u + unit);
                        if (u == NULL) {
                                mutex_unlock(&cs->lock);
                                mem_free(done);
                                return ERROR(-ENOMEM);
                        }
                        u->key  = key;
                        u->next = NULL;
                        u->pos  = cs->nr;
                        *link   = u;
                        cs->dirty[cs->nr++] = u;
                }
                iov_copy(src, nr, off, u->data, unit, true);
                u->version = ++cs->version;
        }
        mutex_unlock(&cs->lock);
        if (ctx == NULL) {
                return +1; /* Sync IO, see file_write(). */
        } else {
                done->arg = arg;
                done->nob = size;
                mutex_lock(&ctx->lock);
                cds_list_add_tail(&done->linkage, &ctx->done);
                NOFAIL(pthread_cond_signal(&ctx->cond));
                mutex_unlock(&ctx->lock);
                return 0;
        }
}

static void *cached_end(struct t2_storage *storage, struct t2_io_ctx *ioctx, int32_t *nob, bool wait) {
        struct cached_ctx  *ctx  = (void *)ioctx;
        struct cached_done *done = NULL;
        void               *arg  = NULL;
        if (ctx == NULL) {
                return NULL;
        }
        mutex_lock(&ctx->lock);
        while (wait && cds_list_empty(&ctx->done)) { /* As io_uring_wait_cqe(): a write is outstanding. */
                NOFAIL(pthread_cond_wait(&ctx->cond, &ctx->lock));
        }
        if (!cds_list_empty(&ctx->done)) {
                done = COF(ctx->done.next, struct cached_done, linkage);
                cds_list_del(&done->linkage);
        }
        mutex_unlock(&ctx->lock);
        if (done != NULL) {
                arg  = done->arg;
                *nob = done->nob;
                mem_free(done);
        }
        return arg;
}

static bool cached_same(struct t2_storage *storage, int fd) {
        struct cached_storage *cs = COF(storage, struct cached_storage, gen);
        return cs->substrate->op->same(cs->substrate, fd);
}

static int cached_replay(struct t2_storage *storage, taddr_t addr, enum t2_txr_op op) {
        struct cached_storage *cs = COF(storage, struct cached_storage, gen);
        return cs->substrate->op->replay(cs->substrate, addr, op);
}

static struct t2_storage_op cached_storage_op = {
        .name   = "cached-storage-op",
        .init   = &cached_init,
        .fini   = &cached_fini,
        .create = &cached_create,
        .done   = &cached_done,
        .alloc  = &cached_alloc,
        .free   = &cached_free,
        .read   = &cached_read,
        .write  = &cached_write,
        .end    = &cached_end,
        .sync   = &cached_sync,
        .same   = &cached_same,
        .replay = &cached_replay
};

static struct cached_storage cached_storage = {
        .gen         = { .op = &cached_storage_op },
        .substrate   = &file_storage.gen,
        .shift       = TADDR_MIN_SHIFT,
        .hshift      = 16,
        .sleep_range = 2000,
        .batch       = 16
};

#endif /* UT */

/* @disorder */

#if UT

struct disorder_storage {
        struct t2_storage    gen;
        struct t2_storage   *substrate;
        struct cds_list_head reqs;
        uint64_t             seq;
        pthread_mutex_t      lock;
        pthread_cond_t       cond;
        pthread_t            daemon;
        bool                 shutdown;
        int                  randomness;
        int                  sleep_min;
        int                  sleep_range;
};

struct disorder_ctx {
        struct cds_list_head done; /* Completed requests, under disorder_storage::lock, see disorder_end(). */
};

struct disorder_req {
        struct cds_list_head linkage;
        uint64_t             seq;
        taddr_t              addr;
        int                  nr;
        struct iovec        *src;
        struct disorder_ctx *ctx;
        void                *arg;
        int32_t              nob;
        bool                 inflight;
};

static void *disorder_daemon(void *arg);

static int disorder_init(struct t2_storage *storage, bool make) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        NOFAIL(pthread_mutex_init(&dis->lock, NULL));
        NOFAIL(pthread_cond_init(&dis->cond, NULL));
        CDS_INIT_LIST_HEAD(&dis->reqs);
        dis->shutdown = false;
        dis->seq = 0;
        NOFAIL(thread_start(&dis->daemon, &disorder_daemon, dis));
        return dis->substrate->op->init(dis->substrate, make);
}

static void disorder_fini(struct t2_storage *storage) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        NOFAIL(WITH_LOCK((dis->shutdown = true,
                          pthread_cond_broadcast(&dis->cond)), &dis->lock));
        NOFAIL(pthread_join(dis->daemon, NULL));
        ASSERT(cds_list_empty(&dis->reqs));
        NOFAIL(pthread_cond_destroy(&dis->cond));
        NOFAIL(pthread_mutex_destroy(&dis->lock));
        dis->substrate->op->fini(dis->substrate);
}

static taddr_t disorder_alloc(struct t2_storage *storage, int shift_min, int shift_max) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        return dis->substrate->op->alloc(dis->substrate, shift_min, shift_max);
}

static void disorder_free(struct t2_storage *storage, taddr_t addr) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        dis->substrate->op->free(dis->substrate, addr);
}

static int disorder_read(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *dst) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        return dis->substrate->op->read(dis->substrate, addr, nr, dst);
}

static struct t2_io_ctx *disorder_create(struct t2_storage *storage, int queue) {
        /*
         * The daemon writes to the substrate synchronously and queues the completions here: the contexts of the
         * substrate belong to one thread each (e.g., POSIX aio in file_end()), and its asynchronous writes can complete
         * synchronously (file_write() when the queue is full).
         */
        struct disorder_ctx *ctx = mem_alloc(sizeof *ctx);
        if (ctx != NULL) {
                CDS_INIT_LIST_HEAD(&ctx->done);
                return (void *)ctx;
        } else {
                return EPTR(-ENOMEM);
        }
}

static void disorder_done(struct t2_storage *storage, struct t2_io_ctx *arg) {
        struct disorder_ctx *ctx = (void *)arg;
        ASSERT(cds_list_empty(&ctx->done));
        mem_free(ctx);
}

static void disorder_post(struct disorder_storage *dis, struct disorder_req *req);

static int disorder_write(struct t2_storage *storage, taddr_t addr, int nr, struct iovec *src, struct t2_io_ctx *ioctx, void *arg) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        struct disorder_ctx     *ctx = (void *)ioctx;
        if (ctx == NULL) { /* Synchronous write. */
                return dis->substrate->op->write(dis->substrate, addr, nr, src, NULL, arg);
        } else {
                struct disorder_req *req  = mem_alloc(sizeof *req);
                struct iovec        *copy = mem_alloc(nr * sizeof src[0]);
                if (req != NULL && copy != NULL) {
                        req->addr = addr;
                        req->nr = nr;
                        req->src = copy;
                        req->ctx = ctx;
                        req->arg = arg;
                        memcpy(copy, src, nr * sizeof src[0]);
                        disorder_post(dis, req);
                        return 0;
                } else {
                        mem_free(req);
                        mem_free(copy);
                        return ERROR(-ENOMEM);
                }
        }
}

static void *disorder_end(struct t2_storage *storage, struct t2_io_ctx *ioctx, int32_t *nob, bool wait) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        struct disorder_ctx     *ctx = (void *)ioctx;
        struct disorder_req     *req = NULL;
        void                    *arg = NULL;
        if (ctx == NULL) {
                return NULL;
        }
        mutex_lock(&dis->lock);
        while (wait && cds_list_empty(&ctx->done)) { /* As io_uring_wait_cqe(): a write is outstanding. */
                NOFAIL(pthread_cond_wait(&dis->cond, &dis->lock));
        }
        if (!cds_list_empty(&ctx->done)) {
                req = COF(ctx->done.next, struct disorder_req, linkage);
                cds_list_del(&req->linkage);
        }
        mutex_unlock(&dis->lock);
        if (req != NULL) {
                arg  = req->arg;
                *nob = req->nob;
                mem_free(req->src);
                mem_free(req);
        }
        return arg;
}

static struct disorder_req *disorder_scan(struct disorder_storage *dis, uint64_t *min, uint64_t *max) {
        struct disorder_req *scan;
        struct disorder_req *select = NULL;
        uint64_t             order  = MAX_LSN;
        static uint64_t      salt   = 0;
        *min = MAX_LSN;
        *max = 0;
        cds_list_for_each_entry(scan, &dis->reqs, linkage) {
                uint64_t rorder = scan->seq ^ (ht_hash64(scan->seq + salt++) & MASK(dis->randomness));
                *min = min_64(*min, scan->seq);
                *max = max_64(*max, scan->seq);
                if (!scan->inflight && rorder < order) {
                        select = scan;
                        order = rorder;
                }
        }
        return select;
}

static int disorder_sync(struct t2_storage *storage, bool barrier) {
        /*
         * A sync covers the writes whose completions were returned (disorder_end()), as fsync(2) covers completed
         * writes: those are no longer queued here. Waiting for queued writes would also wait for their submitters to
         * collect completions, which can wait for this sync (a buhund in wal_wait_for() during wal_page_sync()).
         */
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        return dis->substrate->op->sync(dis->substrate, barrier);
}

static bool disorder_same(struct t2_storage *storage, int fd) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        return dis->substrate->op->same(dis->substrate, fd);
}

static int disorder_replay(struct t2_storage *storage, taddr_t addr, enum t2_txr_op op) {
        struct disorder_storage *dis = COF(storage, struct disorder_storage, gen);
        return dis->substrate->op->replay(dis->substrate, addr, op);
}

static void disorder_process(struct disorder_storage *dis, struct disorder_req *req) { /* Under dis->lock. */
        int result;
        ASSERT(!req->inflight);
        req->inflight = true;
        mutex_unlock(&dis->lock);
        result = dis->substrate->op->write(dis->substrate, req->addr, req->nr, req->src, NULL, NULL);
        mutex_lock(&dis->lock);
        req->nob = result < 0 ? result : taddr_ssize(req->addr);
        cds_list_del(&req->linkage);
        cds_list_add_tail(&req->linkage, &req->ctx->done);
        NOFAIL(pthread_cond_broadcast(&dis->cond));
}

static void disorder_post(struct disorder_storage *dis, struct disorder_req *req) {
        mutex_lock(&dis->lock);
        cds_list_add(&req->linkage, &dis->reqs);
        req->seq = dis->seq++;
        NOFAIL(pthread_cond_broadcast(&dis->cond));
        mutex_unlock(&dis->lock);
}

static void *disorder_daemon(void *arg) {
        struct disorder_storage *dis = arg;
        uint64_t                 dummy;

        mutex_lock(&dis->lock);
        while (true) {
                struct disorder_req *req;
                while ((req = disorder_scan(dis, &dummy, &dummy)) != NULL) {
                        struct timespec delay = { .tv_nsec = dis->sleep_min + rand() % dis->sleep_range };
                        disorder_process(dis, req);
                        mutex_unlock(&dis->lock);
                        nanosleep(&delay, NULL);
                        mutex_lock(&dis->lock);
                }
                if (dis->shutdown) {
                        break;
                } else {
                        NOFAIL(pthread_cond_wait(&dis->cond, &dis->lock));
                }
        }
        mutex_unlock(&dis->lock);
        return NULL;
}

static struct t2_storage_op disorder_storage_op = {
        .name   = "disorder-storage-op",
        .init   = &disorder_init,
        .fini   = &disorder_fini,
        .create = &disorder_create,
        .done   = &disorder_done,
        .alloc  = &disorder_alloc,
        .free   = &disorder_free,
        .read   = &disorder_read,
        .write  = &disorder_write,
        .end    = &disorder_end,
        .sync   = &disorder_sync,
        .same   = &disorder_same,
        .replay = &disorder_replay
};

static struct disorder_storage disorder_storage = {
        .gen         = { .op = &disorder_storage_op },
        .substrate   = &file_storage.gen, /* Or the cached storage, see main(). */
        .randomness  = 10,
        .sleep_min   = 0,
        .sleep_range = 100000
};

#endif /* UT */

/* non-static */ struct t2_storage *bn_storage = &file_storage.gen;

void bn_counters_fold(void) {
        counters_fold();
}

void bn_counters_clear(void) {
        counters_clear();
}

static bool is_sorted(struct node *n) {
        if (n->ntype->id >= SB_NTYPE_ID) { /* Not a tree node. */
                return true;
        }
        SLOT_DEFINE(ss, n);
        char   *keyarea = NULL;
        int32_t keysize = 0;
        for (int32_t i = 0; i < nr(n); ++i) {
                rec_get(&ss, i);
                if (i > 0) {
                        int cmp = mcmp(ss.rec.key->addr, ss.rec.key->len, keyarea, keysize);
                        if (cmp <= 0) {
                                printf("Misordered at %i: ", i);
                                range_print(keyarea, keysize,
                                            keyarea, keysize);
                                printf(" %c ", cmpch(cmp));
                                range_print(n->data, nsize(n),
                                            ss.rec.key->addr,
                                            ss.rec.key->len);
                                printf("\n");
                                nprint(n);
                                return false;
                        }
                }
                keyarea = ss.rec.key->addr;
                keysize = ss.rec.key->len;
        }
        return true;
}

#endif /* UT || BN */

/* @ut */

#if UT

static int ut_mem_alloc_fail_N = 0;

static __thread int ut_mem_alloc_safe = 0;

static __thread int ut_mem_alloc_fail_here = 0; /* As ut_mem_alloc_fail_N, but only for the calling thread. */

static bool ut_mem_alloc_fail() {
        return ut_mem_alloc_safe == 0 &&
                ((ut_mem_alloc_fail_N    != 0 && rand() % ut_mem_alloc_fail_N    == 0) ||
                 (ut_mem_alloc_fail_here != 0 && rand() % ut_mem_alloc_fail_here == 0));
}

#define FAIL_ALLOC(rate, expr) ({               \
        typeof (expr) __e;                      \
        ut_mem_alloc_fail_here = (rate);        \
        __e = (expr);                           \
        ut_mem_alloc_fail_here = 0;             \
        __e;                                    \
})

#define SAFE_ALLOC(expr) ({                     \
        typeof (expr) __e;                      \
        ++ut_mem_alloc_safe;                    \
        __e = (expr);                           \
        --ut_mem_alloc_safe;                    \
        __e;                                    \
})

static __thread struct plan_ut { /* See plan_ut(). */
        struct node *other;
        int          rate;
        int          stale; /* Expected result of plan_enter(). */
        int          nr[2]; /* Unrelated node copied, node of the path copied. */
        int          load;
} *plan_gap;

static void ut_plan_copy(struct node *n) { /* What a writer and pageout do, when the writer finds PAGING. */
        int32_t size = taddr_ssize(n->addr);
        void   *area = SAFE_ALLOC(mem_alloc_align(size, size));
        void   *old  = NULL;
        ASSERT(area != NULL);
        node_lock(n);
        if (!(n->flags & PAGING)) { /* Otherwise, pageout frees the image. */
                old = n->data;
                memcpy(area, old, size);
                n->data = area;
        } else {
                mem_free(area);
        }
        n->seq += 2;
        node_unlock(n);
        if (old != NULL) {
                urcu_memb_synchronize_rcu();
                memset(old, 0xa5, size);
                mem_free(old);
        }
}

static void ut_plan_gap(struct path *p, bool load) {
        struct plan_ut *u = plan_gap;
        if (u != NULL) {
                u->stale = 0;
                u->load += load;
                if (rand() % u->rate == 0) {
                        bool own = rand() % 2;
                        u->stale = own ? -ESTALE : 0;
                        ++u->nr[own];
                        ut_plan_copy(own ? p->rung[rand() % (p->used + 1)].page.node : u->other);
                }
        }
}

static void ut_plan_enter(struct path *p, int result) {
        ASSERT(plan_gap == NULL || result == plan_gap->stale);
}

#define UT_NOFAIL(expr)                                                                 \
({                                                                                      \
        int result = (expr);                                                            \
        if (UNLIKELY(result != 0 && (result != -ENOMEM || ut_mem_alloc_fail_N == 0))) { \
                IMMANENTISE("UT: " #expr " failed with %i.", result);                   \
        }                                                                               \
})

#define EOOM(result) ((result) == -ENOMEM && ut_mem_alloc_fail_N != 0)

static struct t2_storage *ut_storage = &disorder_storage.gen;

struct ut_vec {
        const char *suite[1024];
        int         nr;
};

static struct ut_vec enabled = {};
static struct ut_vec disabled = {};

static void ut_vec_add(struct ut_vec *v, const char *suite) {
        ASSERT(IS_IN(v->nr, v->suite));
        v->suite[v->nr++] = suite;
}

static bool ut_vec_find(struct ut_vec *v, const char *suite) {
        return EXISTS(i, v->nr, strcmp(v->suite[i], suite) == 0);
}

static bool usuite(const char *suite) {
        bool en = (enabled.nr == 0 || ut_vec_find(&enabled, suite)) && !ut_vec_find(&disabled, suite);
        if (en) {
                printf("        %s\n", suite);
        }
        return en;
}

static const char *test = NULL;

static void utestdone() {
        printf("done.\n");
        test = NULL;
}

static void utest(const char *t) {
        if (test != NULL) {
                utestdone();
        }
        printf("                . %-15s ", t);
        test = t;
}

static void populate(struct slot *s, struct t2_buf *key, struct t2_buf *val) {
        struct cap cap = {};
        struct sheader *sh = simple_header(s->node);
        for (int32_t i = 0; simple_free(s->node) >=
                     buf_len(key) + buf_len(val) + SOF(struct dir_element); ++i) {
                UT_NOFAIL(simple_insert(s, &cap));
                radixmap_update(s->node);
                ASSERT(sh->nr == i + 1);
                ((char *)key->addr)[1]++;
                ((char *)val->addr)[1]++;
                s->idx = (s->idx + 7) % sh->nr;
        }
}

static void buf_init_str(struct t2_buf *b, const char *s) {
        b->len  = (int32_t)strlen(s) + 1;
        b->addr = (void *)s;
}

static struct t2_node_type ntype = {
        .id    = 8,
        .name  = "ut-ntype",
        .shift = 9,
        .ops   = &CONCAT(DEFAULT_LEAF_FORMAT, _ops),
        .iops  = &CONCAT(DEFAULT_INTERNAL_FORMAT, _ops)
};

static struct t2_node_type *tree_ntype(struct t2_tree *t, int level) {
        return &ntype;
}

static struct t2_tree_type ttype = {
        .id       = 7,
        .name     = "tree-type-ut",
        .ntype    = &tree_ntype
};

static void simple_ut() {
        struct t2 mod = { .min_radix_level = DEFAULT_MIN_RADIX_LEVEL };
        struct node n = {
                .ntype = &ntype,
                .addr  = taddr_make(0x100000, ntype.shift),
                .data  = SAFE_ALLOC(mem_alloc_align(1ul << ntype.shift, 1ul << ntype.shift)),
                .seq   = 1,
                .mod   = &mod
        };
        ASSERT(n.data != NULL);
        struct sheader *sh = simple_header(&n);
        char key0[] = "KEY0";
        char val0[] = "VAL0--";
        struct t2_buf val;
        struct t2_buf key;
        struct slot s = {
                .node = &n,
                .idx = 0,
                .rec = {
                        .key = &key,
                        .val = &val
                }
        };
        struct cap m = {};
        int result;
        buf_init_str(&key, key0);
        buf_init_str(&val, val0);
        if (!usuite("simple-node"))
                return;
        utest("make");
        simple_make(&n, &m);
        ASSERT(sh->nr == 0);
        utest("insert");
        populate(&s, &key, &val);
        result = simple_insert(&s, &m);
        ASSERT(result == -ENOSPC || EOOM(result));
        radixmap_update(&n);
        utest("get");
        for (int32_t i = 0; i < sh->nr; ++i) {
                s.idx = i;
                simple_get(&s);
                ASSERT(buf_len(s.rec.key) == (int32_t)strlen(key0) + 1);
                ASSERT(buf_len(s.rec.val) == (int32_t)strlen(val0) + 1);
        }
        utest("delete");
        for (int32_t i = sh->nr - 1; i >= 0; --i) {
                s.idx = (s.idx + 7) % sh->nr;
                simple_delete(&s, &m);
                radixmap_update(&n);
                ASSERT(sh->nr == i);
        }
        s.idx = 0;
        while (simple_nr(&n) > 0) {
                simple_delete(&s, &m);
                radixmap_update(&n);
        }
        utest("search");
        key0[1] = 'a';
        while (simple_free(&n) > buf_len(&key) + buf_len(&val) + SOF(struct dir_element)) {
                struct path p = { .rec = &s.rec };
                result = simple_search(&n, &p, &s);
                ASSERT(!result);
                ASSERT(-1 <= s.idx && s.idx < simple_nr(&n));
                s.idx++;
                key = BUF_VAL(key0);
                val = BUF_VAL(val0);
                UT_NOFAIL(simple_insert(&s, &m));
                radixmap_update(&n);
                key0[1] += 251; /* Co-prime with 256. */
                if (key0[1] == 'a') {
                        key0[2]++;
                }
                val0[1]++;
        }
        utestdone();
}

static struct node *node_alloc_ut(struct t2 *mod, uint64_t blk) {
        struct node *n = SAFE_ALLOC(mem_alloc(sizeof *n));
        n->addr = taddr_make(blk & TADDR_ADDR_MASK, 9);
        n->mod = mod;
        return n;
}

static void ht_ut() {
        const uint64_t N = 10000;
        const int shift = 24;
        struct t2 mod = {};
        int *table;
        int c1 = 0;
        int c2 = 0;
        taddr_t addr;
        if (!usuite("ht"))
                return;
        utest("collision");
        for (uint64_t i = 0; i < N; ++i) {
                for (uint64_t j = 0; j < i; ++j) {
                        uint64_t I = i << TADDR_MIN_SHIFT;
                        uint64_t J = j << TADDR_MIN_SHIFT;
                        c1 += ht_hash(I) == ht_hash(J);
                        c2 += ht_hash(2 * N + I * I * I) == ht_hash(2 * N + J * J * J);
                }
        }
        printf("%i/%i ", c1, c2);
        ht_init(&mod.ht, 10);
        utest("insert");
        for (uint64_t i = 0; i < N; ++i) {
                struct node *n = node_alloc_ut(&mod, ht_hash64(i));
                ht_insert(&mod.ht, n, ht_bucket(&mod.ht, n->addr));
        }
        utest("lookup");
        for (uint64_t i = 0; i < N; ++i) {
                taddr_t blk = taddr_make(ht_hash64(i) & TADDR_ADDR_MASK, 9);
                struct node *n = ht_lookup(&mod.ht, blk, ht_bucket(&mod.ht, blk));
                ASSERT(n != NULL);
                ASSERT(n->addr == blk);
        }
        utest("delete");
        for (uint64_t i = 0; i < N; ++i) {
                taddr_t blk = taddr_make(ht_hash64(i) & TADDR_ADDR_MASK, 9);
                struct node *n = ht_lookup(&mod.ht, blk, ht_bucket(&mod.ht, blk));
                ht_delete(n);
        }
        utest("uniform");
        table = SAFE_ALLOC(mem_alloc(sizeof table[0] << shift));
        addr = 0;
        for (int i = 0; i < (10 << shift); ++i, addr += 1 << TADDR_MIN_SHIFT) {
                ++table[ht_hash(addr) & MASK(shift)];
        }
        printf("zeroes: %i/%i ", COUNT(i, 1 << shift, table[i] == 0), 1 << shift);
        mem_free(table);
        utest("fini");
        ht_fini(&mod.ht);
        utestdone();
}

enum {
        HT_SHIFT = 20,
        CA_SHIFT = 20
};

static struct t2_node_type *ntypes[] = {
        &ntype,
        NULL
};

static struct t2_tree_type *ttypes[] = {
        &ttype,
        NULL
};

#define T2_INIT_MAKE(s, t, h, c, tt, nt, mak) ({                            \
        struct t2_te *_te = (t);                                        \
        struct t2 *_mod = t2_init_with(0, &(struct t2_param) { .conf = { .storage = s, .te = _te, .hshift = h, .cshift = c, \
                                                               .ttypes = tt, .ntypes = nt, .make = (mak) }, .no_te = (_te == NULL) });     \
        ASSERT(EISOK(_mod));                                            \
        _mod;                                                           \
})

#define T2_INIT(s, t, h, c, tt, nt) T2_INIT_MAKE(s, t, h, c, tt, nt, true)

static void traverse_ut() {
        taddr_t addr = taddr_make(0x100000, ntype.shift);
        struct node n = {
                .ntype = &ntype,
                .addr  = addr,
                .data  = SAFE_ALLOC(mem_alloc_align(1ul << ntype.shift, 1ul << ntype.shift)),
                .seq   = 1
        };
        ASSERT(n.data != NULL);
        struct header *h = nheader(&n);
        *h = (struct header) {
                .magix = NODE_MAGIX,
                .ntype = ntype.id,
                .level = 0,
        };
        char key0[] = "0";
        char val0[] = "+";
        char copy[] = " ";
        struct t2_buf val;
        struct t2_buf key;
        struct t2_buf cpy;
        struct slot s = {
                .node = &n,
                .idx = 0,
                .rec = {
                        .key = &key,
                        .val = &val,
                        .scr = &cpy
                }
        };
        struct t2_tree t = {
                .ttype = &ttype,
                .root  = addr
        };
        struct path p = {};
        struct cap m = {};
        int result;
        if (!usuite("traverse"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        ttype.mod = mod;
        buf_init_str(&key, key0);
        buf_init_str(&val, val0);
        buf_init_str(&cpy, copy);
        n.mod = mod;
        utest("prepare");
        UT_NOFAIL(NCALL(&n, make(&n, &m)));
        ht_insert(&mod->ht, &n, ht_bucket(&mod->ht, n.addr));
        for (int i = 0; i < 20; ++i, key0[0] += 2) {
                struct path p = { .rec = &s.rec };
                result = NCALL(&n, search(&n, &p, &s));
                ASSERT(!result);
                s.idx++;
                buf_init_str(&key, key0);
                buf_init_str(&val, val0);
                buf_init_str(&cpy, copy);
                SET0(&m);
                cap_init(&m, nsize(&n));
                UT_NOFAIL(NCALL(&n, insert(&s, &m)));
                radixmap_update(&n);
                ASSERT(is_sorted(&n));
        }
        n.seq = 2;
        utest("existing");
        key0[0] = '0';
        SET0(&p);
        path_init(&p, &t, &s.rec, NULL, LOOKUP);
        UT_NOFAIL(traverse(&p));
        key0[0] = '2';
        SET0(&p);
        path_init(&p, &t, &s.rec, NULL, LOOKUP);
        UT_NOFAIL(traverse(&p));
        key0[0] = '8';
        SET0(&p);
        path_init(&p, &t, &s.rec, NULL, LOOKUP);
        UT_NOFAIL(traverse(&p));
        utest("too-small");
        key0[0] = ' ';
        SET0(&p);
        path_init(&p, &t, &s.rec, NULL, LOOKUP);
        result = traverse(&p);
        ASSERT(result == -ENOENT || EOOM(result));
        utest("non-existent");
        key0[0] = '1';
        SET0(&p);
        path_init(&p, &t, &s.rec, NULL, LOOKUP);
        result = traverse(&p);
        ASSERT(result == -ENOENT || EOOM(result));
        ht_delete(&n);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void insert_ut() {
        if (!usuite("insert"))
                return;
        utest("init");
        char key0[] = "0";
        char val0[] = "+";
        char key1[] = " ";
        struct t2_buf val;
        struct t2_buf key;
        struct t2_buf copy;
        struct t2_tree t = {
                .ttype = &ttype
        };
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct t2_rec r = {
                .key = &key,
                .val = &val,
                .scr = &copy
        };
        int result;
        struct cap m = {};
        buf_init_str(&key,  key0);
        buf_init_str(&val,  val0);
        buf_init_str(&copy, key1);
        struct node *n = SAFE_ALLOC(alloc(&t, 0, &m));
        ASSERT(n != NULL && EISOK(n));
        t.root = n->addr;
        n->flags |= DIRTY;
        sh_add(n->mod, &n, 1);
        put(n);
        utest("insert-1");
        UT_NOFAIL(t2_insert(&t, &r, NULL));
        utest("eexist");
        result = t2_insert(&t, &r, NULL);
        ASSERT(result == -EEXIST || EOOM(result));
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void tree_ut() {
        if (!usuite("tree"))
                return;
        utest("init");
        char key0[] = "0";
        char val0[] = "+";
        char key1[] = " ";
        struct t2_buf val;
        struct t2_buf key;
        struct t2_buf copy;
        struct t2_tree *t;
        struct t2 *mod;
        struct t2_rec r = {
                .key = &key,
                .val = &val,
                .scr = &copy
        };
        uint64_t k64;
        uint64_t v64;
        uint64_t c64;
        int result;
        mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t = t2_tree_create(&ttype, NULL);
        ASSERT(EISOK(t));
        buf_init_str(&key,  key0);
        buf_init_str(&val,  val0);
        buf_init_str(&copy, key1);
        utest("insert-1");
        UT_NOFAIL(t2_insert(t, &r, NULL));
        utest("eexist");
        result = t2_insert(t, &r, NULL);
        ASSERT(result == -EEXIST || EOOM(result));
        utest("5K");
        key  = BUF_VAL(k64);
        val  = BUF_VAL(v64);
        copy = BUF_VAL(c64);
        for (k64 = 0; k64 < 5000; ++k64) {
                UT_NOFAIL(t2_insert(t, &r, NULL));
        }
        utest("20K");
        key  = BUF_VAL(k64);
        val  = BUF_VAL(v64);
        copy = BUF_VAL(c64);
        for (int i = 0; i < 20000; ++i) {
                k64 = ht_hash64(i);
                v64 = ht_hash64(i + 1);
                UT_NOFAIL(t2_insert(t, &r, NULL));
        }
        utest("50K");
        for (int i = 0; i < 50000; ++i) {
                k64 = ht_hash64(i);
                v64 = ht_hash64(i + 1);
                result = t2_insert(t, &r, NULL);
                ASSERT(result == (i < 20000 ? -EEXIST : 0) || EOOM(result));
        }
        utest("check");
        for (int i = 0; i < 50000; ++i) {
                k64 = ht_hash64(i);
                UT_NOFAIL(t2_lookup(t, &r));
                ASSERT(v64 == ht_hash64(i + 1));
        }
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void fill(char *x, int nr) {
        for (int i = 0; i < nr; ++i) {
                x[i] = rand() & 0xff;
        }
}

static void tx_begin(struct t2 *mod, struct t2_tx *tx) {
        if (tx != NULL) {
                UT_NOFAIL(t2_tx_open(mod, tx));
        }
}

static void tx_end(struct t2 *mod, struct t2_tx *tx) {
        if (tx != NULL) {
                t2_tx_close(mod, tx);
        }
}

#define WITH_TX(mod, tx, ...) ({ tx_begin(mod, tx); typeof(__VA_ARGS__) __result = (__VA_ARGS__); tx_end(mod, tx); __result; })

static void stress_ut_with(struct t2 *mod, struct t2_tx *tx) {
        char key[1ul << ntype.shift];
        char val[1ul << ntype.shift];
        char scr[1ul << ntype.shift];
        struct t2_buf keyb = BUF_VAL(key);
        struct t2_buf valb = BUF_VAL(val);
        struct t2_buf copy = BUF_VAL(scr);
        struct t2_rec r = {
                .key = &keyb,
                .val = &valb,
                .scr = &copy
        };
        int32_t maxsize = ((int32_t)1 << (ntype.shift - 3)) - 10;
        int exist = 0;
        int32_t ksize;
        int32_t vsize;
        int     result;
        struct t2_tree *t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        utest("probe");
        long U = 200000;
        for (long i = 0; i < U; ++i) {
                ksize = sizeof i;
                vsize = rand() % maxsize;
                ASSERT(ksize < SOF(key));
                ASSERT(vsize < SOF(val));
                ASSERT(4 * (ksize + vsize) < ((int32_t)1 << ntype.shift));
                *(long *)key = i;
                fill(val, vsize);
                keyb = (struct t2_buf){ .len = ksize, .addr = &key };
                valb = (struct t2_buf){ .len = vsize, .addr = &val };
                copy = (struct t2_buf){ .len = ksize, .addr = &scr };
                UT_NOFAIL(WITH_TX(mod, tx, t2_insert(t, &r, tx)));
                for (int j = 0; j < 10; ++j) {
                        long probe = rand();
                        *(long *)key = probe;
                        keyb = (struct t2_buf){ .len = ksize, .addr = &key };
                        copy = (struct t2_buf){ .len = ksize, .addr = &scr };
                        valb = BUF_VAL(val);
                        result = t2_lookup(t, &r);
                        ASSERT((result ==       0) == (probe <= i) &&
                               (result == -ENOENT) == (probe >  i));
                }
                if ((i % (U/10)) == 0 && i > 0) {
                        struct node *r = get(mod, t->root);
                        printf("\n        %10li: %5i / %4.2f%%", i, level(r) + 1,
                               100.0 * exist / (U/10));
                        put(r);
                        exist = 0;
                }
        }
        for (long j = 0; j < U; ++j) {
                *(long *)key = j;
                keyb = (struct t2_buf){ .len = ksize,    .addr = &key };
                valb = (struct t2_buf){ .len = SOF(val), .addr = &val };
                copy = (struct t2_buf){ .len = ksize,    .addr = &scr };
                result = t2_lookup(t, &r);
                ASSERT(result == 0 || EOOM(result) || (result == -ENOENT && ut_mem_alloc_fail_N != 0));
        }
        utest("rand");
        U *= 1;
        for (int i = 0; i < U; ++i) {
                ksize = rand() % (maxsize - 1) + 1;
                vsize = rand() % maxsize;
                ASSERT(ksize < SOF(key));
                ASSERT(vsize < SOF(val));
                ASSERT(4 * (ksize + vsize) < ((int32_t)1 << ntype.shift));
                fill(key, ksize);
                fill(val, vsize);
                keyb = (struct t2_buf){ .len = ksize, .addr = &key };
                valb = (struct t2_buf){ .len = vsize, .addr = &val };
                copy = (struct t2_buf){ .len = ksize, .addr = &scr };
                result = WITH_TX(mod, tx, t2_insert(t, &r, tx));
                ASSERT(result == 0 || result == -EEXIST || EOOM(result));
                if (result == -EEXIST) {
                        exist++;
                }
                if ((i % (U/10)) == 0 && i > 0) {
                        struct node *r = get(mod, t->root);
                        printf("\n        %10i: %5i / %4.2f%%", i, level(r) + 1,
                               100.0 * exist / (U/10));
                        put(r);
                        exist = 0;
                }
        }
}

static void stress_ut() {
        struct t2      *mod;
        if (!usuite("stress"))
                return;
        utest("init");
        mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        stress_ut_with(mod, NULL);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void delete_ut_with(struct t2 *mod, struct t2_tx *tx) {
        struct t2_tree *t;
        char key[1ul << ntype.shift];
        char val[1ul << ntype.shift];
        char scr[1ul << ntype.shift];
        struct t2_buf keyb = BUF_VAL(key);
        struct t2_buf copy = BUF_VAL(scr);
        struct t2_buf valb = BUF_VAL(val);
        struct t2_rec r = {
                .key = &keyb,
                .val = &valb,
                .scr = &copy
        };
        int32_t maxsize = ((int32_t)1 << (ntype.shift - 3)) - 10;
        int exist = 0;
        int noent = 0;
        int32_t ksize;
        int32_t vsize;
        int     result;
        t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        utest("1K*1K");
        long U = 1000;
        for (long i = 0; i < U; ++i) {
                ksize = sizeof i;
                vsize = rand() % maxsize;
                ASSERT(ksize < SOF(key));
                ASSERT(vsize < SOF(val));
                ASSERT(4 * (ksize + vsize) < ((int32_t)1 << ntype.shift));
                *(long *)key = i;
                fill(val, vsize);
                keyb = (struct t2_buf){ .len = ksize, .addr = &key };
                valb = (struct t2_buf){ .len = vsize, .addr = &val };
                copy = (struct t2_buf){ .len = ksize, .addr = &scr };
                UT_NOFAIL(WITH_TX(mod, tx, t2_insert(t, &r, tx)));
        }
        for (long i = U - 1; i >= 0; --i) {
                for (long j = 0; j < U; ++j) {
                        ksize = sizeof i;
                        *(long *)key = j;
                        keyb = (struct t2_buf){ .len = ksize,    .addr = &key };
                        valb = (struct t2_buf){ .len = SOF(val), .addr = &val };
                        copy = (struct t2_buf){ .len = ksize,    .addr = &scr };
                        result = t2_lookup(t, &r);
                        ASSERT((result == 0) == (j <= i) && (result == -ENOENT) == (j > i));
                }
                ksize = sizeof i;
                vsize = rand() % maxsize;
                ASSERT(ksize < SOF(key));
                ASSERT(vsize < SOF(val));
                ASSERT(4 * (ksize + vsize) < ((int32_t)1 << ntype.shift));
                *(long *)key = i;
                keyb = (struct t2_buf){ .len = ksize, .addr = &key };
                valb = (struct t2_buf){ .len = vsize, .addr = &val };
                copy = (struct t2_buf){ .len = ksize, .addr = &scr };
                UT_NOFAIL(WITH_TX(mod, tx, t2_delete(t, &r, tx)));
        }
        for (long i = 0; i < U; ++i) {
                ksize = sizeof i;
                vsize = rand() % maxsize;
                *(long *)key = i;
                keyb = (struct t2_buf){ .len = ksize,    .addr = &key };
                valb = (struct t2_buf){ .len = SOF(val), .addr = &val };
                copy = (struct t2_buf){ .len = ksize,    .addr = &scr };
                result = t2_lookup(t, &r);
                ASSERT(result == -ENOENT || EOOM(result));
        }
        utest("rand");
        U = 100000;
        int inserts = 0;
        int deletes = 0;
        for (int i = 0; i < U; ++i) {
                ksize = rand() % maxsize + (ht_hash(i) & 1) + 1; /* Beat prng cycles. */
                vsize = rand() % maxsize + (ht_hash(i) & 3);
                ASSERT(ksize < SOF(key));
                ASSERT(vsize < SOF(val));
                ASSERT(4 * (ksize + vsize) < ((int32_t)1 << ntype.shift));
                fill(key, ksize);
                keyb = (struct t2_buf){ .len = ksize,    .addr = &key };
                copy = (struct t2_buf){ .len = ksize,    .addr = &scr };
                if (rand() & 1) {
                        fill(val, vsize);
                        valb = (struct t2_buf){ .len = vsize, .addr = &val };
                        result = WITH_TX(mod, tx, t2_insert(t, &r, tx));
                        ASSERT(result == 0 || result == -EEXIST || EOOM(result));
                        if (result == -EEXIST) {
                                exist++;
                        }
                        inserts++;
                } else {
                        result = WITH_TX(mod, tx, t2_delete(t, &r, tx));
                        ASSERT(result == 0 || result == -ENOENT || EOOM(result));
                        if (result == -ENOENT) {
                                noent++;
                        }
                        deletes++;
                }
                if ((i % (U/10)) == 0 && i > 0) {
                        struct node *r = get(mod, t->root);
                        printf("\n        %10i: %5i / %4.2f%% / %4.2f%%", i, level(r) + 1,
                               100.0 * exist / inserts, 100.0 * noent / deletes);
                        put(r);
                        exist = 0;
                        noent = 0;
                        inserts = 0;
                        deletes = 0;
                }
        }
        t2_tree_close(t);
        utest("all");
        t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        for (int i = 0; i < U; ++i) {
                int copy;
                result = WITH_TX(mod, tx, t2_insert_ptr(t, &i, &copy, sizeof i, &i, sizeof i, tx));
                ASSERT(result == 0);
        }
        for (int i = 0; i < U; ++i) {
                int copy;
                result = WITH_TX(mod, tx, t2_delete_ptr(t, &i, &copy, sizeof i, tx));
                ASSERT(result == 0);
        }
        t2_lookup_ptr(t, key, scr, SOF(key), val, SOF(val));
        t2_tree_close(t);
}

static void delete_ut() {
        if (!usuite("delete"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        delete_ut_with(mod, NULL);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

/*
 * Tree structure check: walk the tree from the root and check that
 *
 *     - the level decreases by one from a node to its children;
 *     - no node is empty, except the only leaf of the tree;
 *     - the keys of a node are sorted;
 *     - the keys of a sub-tree are within the bounds that its separators set: not less than the separator of the
 *       sub-tree and less than the separator of the next sub-tree (the key of the first record of an internal node is
 *       not a separator);
 *     - valid key heads (see heads_update()) match the keys.
 *
 * Return the number of records in the leaves.
 */
#define TREE_CHECK(n, cond)                                     \
({                                                              \
        if (UNLIKELY(!(cond))) {                                \
                nprint(n);                                      \
                IMMANENTISE("Tree check failed: %s.", #cond);   \
        }                                                       \
})

static struct { /* The last record of the previous leaf. */
        bool    tail;
        int32_t len;
        uint8_t key[1 << 14];
} tree_check_last;

static int64_t tree_check_node(struct t2 *mod, taddr_t addr, int lev, const struct t2_buf *lo, const struct t2_buf *hi, bool only) {
        struct node  *n   = get(mod, addr);
        int64_t       cnt = 0;
        struct t2_buf prev;
        if (EISERR(n)) {
                IMMANENTISE("Tree check: cannot get %"PRIx64": %i.", addr, ERRCODE(n));
        }
        struct heads *hb;
        SLOT_DEFINE(s, n);
        TREE_CHECK(n, lev < 0 || level(n) == lev);
        TREE_CHECK(n, nr(n) > 0 || (is_leaf(n) && only));
        hb = (void *)((uintptr_t)n->heads & ~HEADS_SKIP);
        if (hb != NULL && !hb->valid) {
                hb = NULL;
        }
        for (int32_t i = 0; i < nr(n); ++i) {
                struct t2_buf key;
                rec_get(&s, i);
                key = *s.rec.key;
                TREE_CHECK(n, i == 0 || buf_cmp(&prev, &key) < 0);
                TREE_CHECK(n, i > 0 || is_leaf(n) || buf_len(&key) == 0);
                TREE_CHECK(n, hb == NULL || (i < hb->cap && hb->h[i] == heads_head(hb, key.addr, key.len)));
                if (is_leaf(n) && i < rec_first(n)) {
                        TREE_CHECK(n, buf_len(&key) == 0 && buf_len(s.rec.val) > 0 && !s.ext);
                } else if (i > 0 || is_leaf(n)) {
                        TREE_CHECK(n, lo == NULL || buf_cmp(lo, &key) <= 0);
                        TREE_CHECK(n, hi == NULL || buf_cmp(&key, hi) < 0);
                }
                if (is_leaf(n) && s.ext) {
                        struct dref  ref = data_ref(s.rec.val);
                        struct node *d   = get(mod, ref.addr);
                        TREE_CHECK(n, EISOK(d) && d->ntype == &mod->seg.data_ntype && buf_len(s.rec.val) == SOF(ref) &&
                                   0 < ref.size && ref.size + SOF(struct header) <= nsize(d));
                        put(d);
                }
                if (!is_leaf(n)) {
                        struct t2_buf next = {};
                        if (i + 1 < nr(n)) {
                                SLOT_DEFINE(t, n);
                                rec_get(&t, i + 1);
                                next = *t.rec.key;
                        }
                        cnt += tree_check_node(mod, child_get(n, i), level(n) - 1, i == 0 ? lo : &key, i + 1 < nr(n) ? &next : hi, only && nr(n) == 1);
                }
                prev = key;
        }
        if (is_leaf(n)) {
                TREE_CHECK(n, tree_check_last.tail == !!(split_flags(n) & SPLIT_HEAD));
                if (tree_check_last.tail) { /* The separator is the split key and a zero byte. */
                        TREE_CHECK(n, lo != NULL && buf_len(lo) == tree_check_last.len + 1 &&
                                   memcmp(lo->addr, tree_check_last.key, tree_check_last.len) == 0 &&
                                   ((uint8_t *)lo->addr)[tree_check_last.len] == 0);
                }
                cnt = nr(n) - rec_first(n);
                tree_check_last.tail = split_flags(n) & SPLIT_TAIL;
                if (tree_check_last.tail) {
                        TREE_CHECK(n, cnt > 0);
                        rec_get(&s, nr(n) - 1);
                        ASSERT(!s.ext && buf_len(s.rec.key) <= SOF(tree_check_last.key));
                        tree_check_last.len = buf_len(s.rec.key);
                        memcpy(tree_check_last.key, s.rec.key->addr, tree_check_last.len);
                }
        } else {
                TREE_CHECK(n, split_flags(n) == 0);
        }
        put(n);
        return cnt;
}

static int64_t tree_check(struct t2_tree *t) {
        int64_t cnt;
        tree_check_last.tail = false;
        cnt = tree_check_node(t->ttype->mod, t->root, -1, NULL, NULL, true);
        ASSERT(!tree_check_last.tail);
        return cnt;
}

/*
 * Generic delete: remove empty nodes, merge with siblings and cousins, insert new separators, with splits and new roots.
 * Half of the keys are short and half are long, so that new separators can be much longer than the old ones. As
 * separators are cut after the first byte where neighbours differ, the root test makes keys in pairs that differ only
 * in the last byte (gd.pair). Check the tree structure and the contents after every few operations, that a delete
 * can split the root and (with counters) that every kind of rebalancing happened.
 */
enum {
        GD_N        = 20000,
        GD_EXTRA    = 60,
        GD_LONG     = 115, /* For the root test: with an 8-byte value, 4 longest records fit in a 512-byte node. */
        GD_MIXED    = 200000,
        GD_WINDOW   = 1000,
        GD_ATTEMPTS = 2000
};

static struct {
        struct t2      *mod;
        struct t2_tree *t;
        struct t2_tx   *tx;
        uint8_t        *present;
        int64_t         nr;
        int32_t         extra;
        bool            pair;  /* Keys 2m and 2m + 1 differ only in the last byte, see gd_op(). */
} gd;

static int gd_op(uint32_t i, int op) { /* op: 0 lookup, 1 insert, 2 delete. */
        uint8_t       key[4 + GD_LONG];
        uint8_t       scr[sizeof key];
        uint64_t      val = i;
        uint64_t      got = 0;
        uint32_t      h    = (uint32_t)(((uint64_t)i + 1) * 0x9e3779b97f4a7c15ull >> 40);
        int32_t       len  = 4 + (h % 2 == 0 || gd.pair ? gd.extra : (int32_t)(h % 4)); /* Pairs: all long. */
        struct t2_buf keyb = { .len = len, .addr = key };
        struct t2_buf copy = { .len = len, .addr = scr };
        struct t2_buf valb = op == 0 ? BUF_VAL(got) : BUF_VAL(val);
        struct t2_rec r    = { .key = &keyb, .val = &valb, .scr = &copy };
        int           result;
        if (gd.pair) { /* A separator between the keys of a pair keeps all but the last byte, so it is long. */
                *(uint32_t *)key = __builtin_bswap32(i >> 1);
                memset(key + 4, (i >> 1) & 0xff, len - 5);
                key[len - 1] = i & 1;
        } else {
                *(uint32_t *)key = __builtin_bswap32(i); /* Key order is numeric order. */
                memset(key + 4, i & 0xff, len - 4);
        }
        switch (op) {
        case 0:
                result = t2_lookup(gd.t, &r);
                if (result == 0 && (valb.len != sizeof val || got != val)) {
                        IMMANENTISE("Wrong value for %"PRIu32": %"PRIx64".", i, got);
                }
                break;
        case 1:
                result = WITH_TX(gd.mod, gd.tx, t2_insert(gd.t, &r, gd.tx));
                break;
        default:
                result = WITH_TX(gd.mod, gd.tx, t2_delete(gd.t, &r, gd.tx));
        }
        if (result != (gd.present[i] ? (op == 1 ? -EEXIST : 0) : (op == 1 ? 0 : -ENOENT))) {
                IMMANENTISE("Op %i on %"PRIu32" (%s): %i.", op, i, gd.present[i] ? "present" : "absent", result);
        }
        if (result == 0 && op != 0) {
                gd.present[i] = op == 1;
                gd.nr += op == 1 ? +1 : -1;
        }
        return result;
}

static void gd_check(bool lookups) {
        int64_t cnt = tree_check(gd.t);
        if (cnt != gd.nr + 1) { /* Plus the sentinel record that t2_tree_create() inserts. */
                IMMANENTISE("Tree has %"PRId64" records, expected %"PRId64".", cnt, gd.nr + 1);
        }
        for (uint32_t i = 0; lookups && i < GD_N; ++i) {
                gd_op(i, 0);
        }
}

static void gd_shuffle(uint32_t *perm) {
        for (uint32_t i = 0; i < GD_N; ++i) {
                perm[i] = i;
        }
        for (uint32_t i = GD_N - 1; i > 0; --i) {
                uint32_t j = rand() % (i + 1);
                uint32_t x = perm[i];
                perm[i] = perm[j];
                perm[j] = x;
        }
}

static void gd_run(const char *label, const uint32_t *ins, const uint32_t *del) {
        utest(label);
        for (uint32_t i = 0; i < GD_N; ++i) {
                gd_op(ins[i], 1);
        }
        gd_check(true);
        for (uint32_t i = 0; i < GD_N; ++i) {
                gd_op(del[i], 2);
                if (i % (GD_N / 16) == 0) {
                        gd_check(i % (GD_N / 4) == 0);
                }
        }
        gd_check(true);
}

static int gd_height(void) {
        struct node *n = get(gd.mod, gd.t->root);
        int          h;
        ASSERT(EISOK(n));
        h = level(n);
        put(n);
        return h;
}

static bool gd_root_try(void) {
        /*
         * Fill a small tree until its root is nearly full, find a short separator in the root and delete the keys
         * around it, until the leaves on both sides merge and a longer separator replaces the short one. Return true
         * if a delete split the root.
         */
        struct node *root;
        uint32_t     sep   = 0;
        bool         found = false;
        bool         grown = false;
        for (int i = 0; i < 4 * GD_WINDOW; ++i) {
                uint32_t key = rand() % GD_WINDOW;
                bool     full;
                root = get(gd.mod, gd.t->root);
                full = level(root) >= 2 && NCALL(root, free(root)) < gd.extra - 5;
                put(root);
                if (full) {
                        break;
                } else if (!gd.present[key]) {
                        gd_op(key, 1);
                }
        }
        root = get(gd.mod, gd.t->root);
        for (int32_t k = 1; k < nr(root) && level(root) >= 2 && !found; ++k) {
                SLOT_DEFINE(s, root);
                rec_get(&s, k);
                if (buf_len(s.rec.key) < 8) {
                        uint32_t head = 0;
                        memcpy(&head, s.rec.key->addr, min_32(buf_len(s.rec.key), SOF(head)));
                        sep = __builtin_bswap32(head) << gd.pair;
                        found = true;
                }
        }
        put(root);
        for (int d = 0; found && !grown && d < 100; ++d) {
                uint32_t key = d % 2 == 0 ? sep + d / 2 : sep - 1 - d / 2;
                if (key < GD_WINDOW && gd.present[key]) {
                        int height = gd_height();
                        gd_op(key, 2);
                        grown = gd_height() > height;
                }
        }
        for (uint32_t i = 0; i < GD_WINDOW; ++i) {
                if (gd.present[i]) {
                        gd_op(i, 2);
                }
        }
        gd_check(false);
        return grown;
}

static void gdelete_ut_with(struct t2 *mod, struct t2_tx *tx) {
        uint32_t *asc  = mem_alloc(GD_N * sizeof asc[0]);
        uint32_t *desc = mem_alloc(GD_N * sizeof asc[0]);
        uint32_t *mid  = mem_alloc(GD_N * sizeof asc[0]);
        uint32_t *rnd0 = mem_alloc(GD_N * sizeof asc[0]);
        uint32_t *rnd1 = mem_alloc(GD_N * sizeof asc[0]);
#if COUNTERS
        struct counters c0;
        counters_fold();
        c0 = __g_counters;
#endif
        ASSERT(asc != NULL && desc != NULL && mid != NULL && rnd0 != NULL && rnd1 != NULL);
        gd = (typeof(gd)) { .mod = mod, .tx = tx, .present = mem_alloc(GD_N), .extra = GD_EXTRA };
        ASSERT(gd.present != NULL);
        gd.t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(gd.t));
        for (uint32_t i = 0; i < GD_N; ++i) {
                asc[i]  = i;
                desc[i] = GD_N - 1 - i;
                mid[i]  = i % 2 == 0 ? GD_N / 2 + i / 2 : GD_N / 2 - 1 - i / 2; /* From the middle outwards. */
        }
        gd_shuffle(rnd0);
        gd_shuffle(rnd1);
        gd_run("ascending", asc, asc);
        gd_run("descending", rnd0, desc);
        gd_run("random", asc, rnd1);
        gd_run("middle", desc, mid);
        utest("mixed");
        for (int64_t i = 0; i < GD_MIXED; ++i) { /* Grow and shrink the tree in waves. */
                int64_t phase = i / (GD_MIXED / 8);
                gd_op(rand() % GD_N, rand() % 100 < (phase % 2 == 0 ? 70 : 25) ? 1 : 2);
                if (i % (GD_MIXED / 20) == 0) {
                        gd_check(i % (GD_MIXED / 4) == 0);
                }
        }
        for (uint32_t i = 0; i < GD_N; ++i) {
                if (gd.present[i]) {
                        gd_op(i, 2);
                }
        }
        gd_check(true);
        utest("root");
        t2_tree_close(gd.t); /* Start with a new tree: the old one is a chain of single children. */
        gd.t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(gd.t));
        gd.extra = GD_LONG;
        gd.pair  = true; /* Every separator is cut after the first differing byte: pairs keep some long. */
        for (int i = 0; !gd_root_try(); ++i) {
                if (i == GD_ATTEMPTS) {
                        IMMANENTISE("No delete split the root.");
                }
                t2_tree_close(gd.t); /* The tree never loses height: start each attempt with a new one. */
                gd.t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
                ASSERT(EISOK(gd.t));
        }
        gd.pair  = false;
#if COUNTERS
        counters_fold();
        printf("empty: %"PRId64" merge: %"PRId64" cousin: %"PRId64" sepchg: %"PRId64" split: %"PRId64" root: %"PRId64" ",
               GVAL(delete_empty) - c0.delete_empty, GVAL(delete_merge) - c0.delete_merge, GVAL(delete_cousin) - c0.delete_cousin,
               GVAL(delete_sepchg) - c0.delete_sepchg, GVAL(delete_split) - c0.delete_split, GVAL(delete_root) - c0.delete_root);
        /*
         * Not required: a separator a merge passes up was cut against the same leaf keys when it was made, so
         * delete_prefix() shortens it only if that leaf has lost its last keys since.
         */
        printf("prefix: %"PRId64" ", GVAL(delete_prefix) - c0.delete_prefix);
        if (GVAL(delete_empty) == c0.delete_empty || GVAL(delete_merge) == c0.delete_merge || GVAL(delete_cousin) == c0.delete_cousin ||
            GVAL(delete_sepchg) == c0.delete_sepchg || GVAL(delete_split) == c0.delete_split) {
                IMMANENTISE("Some rebalancing did not happen.");
        }
#endif
        t2_tree_close(gd.t);
        mem_free(gd.present);
        mem_free(asc);
        mem_free(desc);
        mem_free(mid);
        mem_free(rnd0);
        mem_free(rnd1);
}

static void gdelete_ut() {
        if (!usuite("delete-generic"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        gdelete_ut_with(mod, NULL);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

/*
 * Node formats: run the operations of every format on stand-alone leaves and internal nodes, against a model (a sorted
 * array of records), and check that
 *
 *     - make() creates an empty node that check() accepts and nr() and free() agree;
 *     - insert() puts the record at the given index, and fails (with -ENOSPC) if and only if can_insert() is false;
 *     - can_fit() agrees with can_insert() for one record and with can_merge() for all the records of another node (in a
 *       large node, can_fit() can overestimate the padding, see nscale());
 *     - delete() removes the record at the given index;
 *     - replace(), if any, changes the record at the given index, or fails (with -ENOSPC) and changes nothing;
 *     - get() returns the records of the model;
 *     - search() finds every present key and, for an absent key, returns the index of the last smaller key (or -1);
 *     - free() decreases on insert and increases on delete;
 *     - after compact_reserve(), insert() and replace() do not allocate (except for lazy);
 *     - can_merge() is true if and only if the records of another node fit, and then shifting them all succeeds;
 *     - for heap and internal, a replay of the captured updates over any image of the node written since the first of them, and the
 *       load after it, produce the same node;
 *     - fini() leaves a node that check() rejects.
 *
 * Radix maps and key heads are updated as unlock() does. They are built through NCALL(), that is, only for the default
 * formats, if there are any.
 */
enum {
        NF_KEY = 40,
        NF_VAL = 24,
        NF_MAX = 1024,
        NF_OPS = 20000,
        NF_LOG = 1000,
        NF_MUL = 37 /* Odd, so that all paddings happen. */
};

struct nf_rec {
        int32_t klen;
        int32_t vlen;
        uint8_t key[NF_KEY];
        uint8_t val[NF_VAL];
        bool    ext;
};

struct nf_log { /* Captured updates. */
        int32_t off;
        int32_t len;
        void   *data;
};

struct nf_node {
        struct node   n;
        struct cap    cap;
        struct nf_log log[NF_LOG];
        int32_t       log_nr;
        void         *image; /* The node as written at some moment since the start of the log. */
        struct nf_rec rec[NF_MAX];
        int32_t       nr;
        int32_t       empty; /* free() of the empty node. */
};

static struct t2_node_type nf_types[] = {
        { .id = 9,  .name = "ut-simple",     .shift = 9,  .ops = &simple_ops, .iops = &simple_ops   },
        { .id = 10, .name = "ut-lazy",       .shift = 9,  .ops = &lazy_ops,   .iops = &lazy_ops     },
        { .id = 11, .name = "ut-odir",       .shift = 9,  .ops = &odir_ops,   .iops = &odir_ops     },
        { .id = 12, .name = "ut-heap",       .shift = 9,  .ops = &heap_ops,   .iops = &heap_ops     },
        { .id = 13, .name = "ut-heap-4",     .shift = 12, .ops = &heap_ops,   .iops = &heap_ops     }, /* Enough elements for hindex. */
        { .id = 14, .name = "ut-internal",   .shift = 9,  .ops = &heap_ops,   .iops = &internal_ops },
        { .id = 15, .name = "ut-internal-4", .shift = 12, .ops = &heap_ops,   .iops = &internal_ops },
        { .id = 16, .name = "ut-heap-128",     .shift = 17, .ops = &heap_ops, .iops = &heap_ops     }, /* Scaled offsets. */
        { .id = 17, .name = "ut-heap-512",     .shift = 19, .ops = &heap_ops, .iops = &heap_ops     },
        { .id = 18, .name = "ut-internal-128", .shift = 17, .ops = &heap_ops, .iops = &internal_ops },
        { .id = 19, .name = "ut-internal-512", .shift = 19, .ops = &heap_ops, .iops = &internal_ops }
};

static struct t2_node_type *nf_ntypes[] = {
        &ntype,
        &nf_types[0],
        &nf_types[1],
        &nf_types[2],
        &nf_types[3],
        &nf_types[4],
        &nf_types[5],
        &nf_types[6],
        &nf_types[7],
        &nf_types[8],
        &nf_types[9],
        &nf_types[10],
        NULL
};

#define NF_ASSERT(cond)                                                                                         \
({                                                                                                              \
        if (UNLIKELY(!(cond))) {                                                                                \
                IMMANENTISE("Node format %s level %i: %s.", nf.nt->name, nf.level, #cond);                      \
        }                                                                                                       \
})

static struct {
        struct t2           *mod;
        struct t2_node_type *nt;
        const struct node_type_ops *ops; /* Of nt, at this level. */
        int                  level;
        int32_t              plen; /* The prefix common to most keys. */
        uint8_t              kbuf[NF_KEY * NF_MUL]; /* See nf_stretch(). */
        uint8_t              vbuf[NF_VAL * NF_MUL];
} nf;

static bool nf_native(void) { /* Does NCALL() call nf.ops? */
        return !HAS_DEFAULT_FORMAT ||
                nf.ops == (nf.level == 0 ? &CONCAT(DEFAULT_LEAF_FORMAT, _ops) : &CONCAT(DEFAULT_INTERNAL_FORMAT, _ops));
}

static void nf_sync(struct nf_node *x) { /* As unlock() does. */
        if (nf_native()) { /* Both read keys through NCALL(). */
                radixmap_update(&x->n);
                heads_update(&x->n);
        }
}

static void nf_log(struct nf_node *x, int32_t off, const void *data, int32_t len) {
        struct nf_log *l = &x->log[x->log_nr++];
        ASSERT(IS_IN(x->log_nr - 1, x->log) && 0 < len);
        l->off  = off;
        l->len  = len;
        l->data = SAFE_ALLOC(mem_alloc(len));
        memcpy(l->data, data, len);
}

static void nf_commit(struct nf_node *x) { /* As txadd() does. */
        struct cap      *cap = &x->cap;
        cap_normalise(cap, nsize(&x->n));
        for (int i = 0; i < ARRAY_SIZE(cap->ext); ++i) {
                struct ext *e = &cap->ext[i];
                if (e->end > e->start) {
                        nf_log(x, e->start, x->n.data + e->start, e->end - e->start);
                }
        }
        SET0(cap);
        cap_init(cap, nsize(&x->n));
}

static void nf_heap_same(struct node *n, struct node *m) {
        NF_ASSERT(heap_invariant(n));
        NF_ASSERT(hnr(n) == hnr(m) && hheader(n)->used == hheader(m)->used);
        NF_ASSERT(hend(n) == hend(m) && hcnt(n) == hcnt(m)); /* Tails can differ. */
        NF_ASSERT(FORALL(i, hcnt(n), hlive(n, i) == hlive(m, i)));
        NF_ASSERT(FORALL(i, hnr(n), hat(n, i)->off == hat(m, i)->off));
        for (int32_t i = 0; i < hnr(n); ++i) {
                NF_ASSERT(memcmp(hitem(n, i), hitem(m, i), hlen(n, hitem(n, i))) == 0);
        }
        hindex_fini(n);
}

static void nf_internal_same(struct node *n, struct node *m) {
        int32_t nr = iheader(n)->nr;
        NF_ASSERT(internal_invariant(n));
        NF_ASSERT(iheader(n)->nr == iheader(m)->nr && iheader(n)->end == iheader(m)->end);
        NF_ASSERT(memcmp(n->data + IHSIZE, m->data + IHSIZE, iend(n) - IHSIZE) == 0);
        NF_ASSERT(memcmp(islot(n, nr - 1), islot(m, nr - 1), nr * ISSIZE) == 0);
        NF_ASSERT(n->order->nr == m->order->nr && n->order->dead == m->order->dead);
        NF_ASSERT(memcmp(n->order->idx, m->order->idx, n->order->nr * sizeof n->order->idx[0]) == 0);
        mem_free(n->order);
}

/*
 * Replays the log, over an image of the node taken after some of the logged updates, and checks that this produces the
 * same node. Starts the log again.
 */
static void nf_replay(struct nf_node *x) {
        struct node n    = x->n;
        nf_commit(x);
        if ((nf.ops == &heap_ops || nf.ops == &internal_ops) && x->image != NULL) {
                n.data     = x->image;
                n.typedata = NULL;
                n.radix    = NULL;
                n.heads    = NULL;
                n.order    = NULL;
                for (int32_t i = 0; i < x->log_nr; ++i) {
                        memcpy(n.data + x->log[i].off, x->log[i].data, x->log[i].len);
                        if (nf.ops->replay != NULL) {
                                nf.ops->replay(&n);
                        }
                }
                NF_ASSERT(SAFE_ALLOC(nf.ops->load(&n, nf.nt)) == 0);
                (nf.ops == &heap_ops ? nf_heap_same : nf_internal_same)(&n, &x->n);
        }
        for (int32_t i = 0; i < x->log_nr; ++i) {
                mem_free(x->log[i].data);
        }
        mem_free(x->image);
        x->image  = NULL;
        x->log_nr = 0;
}

static void nf_write(struct nf_node *x) { /* An image cannot have updates that are not in the log. */
        nf_commit(x);
        if (x->image == NULL) {
                x->image = SAFE_ALLOC(mem_alloc_align(nsize(&x->n), nsize(&x->n)));
        }
        memcpy(x->image, x->n.data, nsize(&x->n));
}

static bool nf_insert(struct nf_node *x, struct nf_rec *r);

static void nf_make(struct nf_node *x) {
        struct header *h;
        SET0(x);
        x->n = (struct node) {
                .ntype = nf.nt,
                .addr  = taddr_make(0x100000, nf.nt->shift),
                .data  = SAFE_ALLOC(mem_alloc_align(1ul << nf.nt->shift, 1ul << nf.nt->shift)),
                .seq   = 1,
                .mod   = nf.mod
        };
        memset(x->n.data, 0, 1ul << nf.nt->shift);
        h = nheader(&x->n);
        h->magix = NODE_MAGIX;
        h->ntype = nf.nt->id;
        h->level = nf.level;
        cap_init(&x->cap, nsize(&x->n));
        NF_ASSERT(SAFE_ALLOC(nf.ops->make(&x->n, &x->cap)) == 0);
        NF_ASSERT(SAFE_ALLOC(nf.ops->load(&x->n, nf.nt)) == 0);
        nf_sync(x);
        NF_ASSERT(nf.ops->check(&x->n));
        NF_ASSERT(nf.ops->nr(&x->n) == 0);
        x->empty = nf.ops->free(&x->n);
        NF_ASSERT(0 < x->empty && x->empty < nsize(&x->n));
        if (nf.level > 0) { /* As in a tree, the first key of an internal node is empty. */
                struct nf_rec first = { .klen = 0, .vlen = sizeof(taddr_t), .val = { 1 } }; /* 0 is not an address. */
                NF_ASSERT(nf_insert(x, &first));
        }
}

static void nf_fini(struct nf_node *x) {
        nf_replay(x);
        nf.ops->fini(&x->n);
        NF_ASSERT(!nf.ops->check(&x->n));
        mem_free(x->n.radix);
        mem_free((void *)((uintptr_t)x->n.heads & ~HEADS_SKIP));
        mem_free(x->n.order);
        mem_free(x->n.data);
}

/* To fill a large node with few records, repeats every byte. This keeps the order of keys. */
static struct t2_buf nf_stretch(uint8_t *data, int32_t len, uint8_t *buf) {
        if (nf.nt->shift <= 16) {
                return (struct t2_buf) { .len = len, .addr = data };
        }
        for (int32_t i = 0; i < len * NF_MUL; ++i) {
                buf[i] = data[i / NF_MUL];
        }
        return (struct t2_buf) { .len = len * NF_MUL, .addr = buf };
}

static struct t2_buf nf_key(struct nf_rec *r) { /* Valid until the next call. */
        return nf_stretch(r->key, r->klen, nf.kbuf);
}

static struct t2_buf nf_val(struct nf_rec *r) { /* Valid until the next call. */
        return nf.ops == &internal_ops ? (struct t2_buf) { .len = r->vlen, .addr = r->val } : nf_stretch(r->val, r->vlen, nf.vbuf);
}

static int nf_cmp(const struct nf_rec *a, const struct nf_rec *b) {
        return mcmp((void *)a->key, a->klen, (void *)b->key, b->klen);
}

static int32_t nf_vlen(void) {
        return nf.ops == &internal_ops ? SOF(taddr_t) : rand() % (NF_VAL + 1);
}

static bool nf_ext(void) { /* For the format, an external value differs only by the flag. */
        return nf.ops->inline_max != 0 && rand() % 4 == 0;
}

static void nf_random(struct nf_rec *r) { /* Few distinct first bytes, so that keys share prefixes. */
        int32_t plen = rand() % 64 != 0 ? nf.plen : rand() % (nf.plen + 1); /* Now and then, break the common prefix. */
        r->klen = plen + 1 + rand() % (NF_KEY - plen);
        r->vlen = nf_vlen();
        r->ext  = nf_ext();
        for (int32_t i = 0; i < r->klen; ++i) {
                r->key[i] = i < plen ? 'p' : i < plen + 2 ? 'a' + rand() % 4 : rand();
        }
        for (int32_t i = 0; i < r->vlen; ++i) {
                r->val[i] = rand();
        }
}

static int32_t nf_search(struct nf_node *x, struct nf_rec *r, bool *found) { /* Search the node. */
        struct t2_buf key = nf_key(r);
        struct t2_buf val = {};
        struct t2_buf scr = key;
        struct t2_rec rec = { .key = &key, .val = &val, .scr = &scr };
        struct path   p   = { .rec = &rec };
        SLOT_DEFINE(s, &x->n);
        *found = nf.ops->search(&x->n, &p, &s);
        NF_ASSERT(!*found || s.ext == r->ext);
        return s.idx;
}

static int32_t nf_position(struct nf_node *x, struct nf_rec *r, bool *found) { /* Search the model. */
        int32_t i;
        for (i = 0; i < x->nr && nf_cmp(&x->rec[i], r) <= 0; ++i) {
                ;
        }
        *found = i > 0 && nf_cmp(&x->rec[i - 1], r) == 0;
        return i - 1;
}

static bool nf_at(int32_t got, int32_t want) { /* Below the radix prefix an internal node returns -1: the first child. */
        return got == want || (nf.level > 0 && want == 0 && got == -1);
}

static void nf_verify(struct nf_node *x) {
        struct heads *hb = (void *)((uintptr_t)x->n.heads & ~HEADS_SKIP);
        SLOT_DEFINE(s, &x->n);
        if (hb != NULL && !hb->valid) {
                hb = NULL;
        }
        NF_ASSERT((hb != NULL) == (nf_native() && has_heads(nf.ops) && nf.level >= HEADS_MIN_LEVEL));
        NF_ASSERT(hb == NULL || hb->plen == heads_prefix(&x->n));
        NF_ASSERT(nf.ops->nr(&x->n) == x->nr);
        NF_ASSERT(nf.ops->free(&x->n) >= 0);
        for (int32_t i = 0; i < x->nr; ++i) {
                struct t2_buf key = nf_key(&x->rec[i]);
                struct t2_buf val = nf_val(&x->rec[i]);
                bool          found;
                s.idx = i;
                nf.ops->get(&s);
                NF_ASSERT(buf_cmp(s.rec.key, &key) == 0);
                NF_ASSERT(buf_cmp(s.rec.val, &val) == 0);
                NF_ASSERT(s.ext == x->rec[i].ext);
                s.ext = !s.ext;
                nf.ops->get_nolock(&s);
                NF_ASSERT(buf_cmp(s.rec.key, &key) == 0 && buf_cmp(s.rec.val, &val) == 0);
                NF_ASSERT(s.ext == x->rec[i].ext || nf.ops == &internal_ops);
                s.ext = false;
                NF_ASSERT(hb == NULL || (i < hb->cap && hb->h[i] == heads_head(hb, key.addr, key.len)));
                NF_ASSERT(nf_at(nf_search(x, &x->rec[i], &found), i) && (found || (nf.level > 0 && i == 0)));
        }
        for (int i = 0; i < 16; ++i) {
                struct nf_rec r;
                bool          mfound;
                bool          found;
                int32_t       pos;
                nf_random(&r);
                pos = nf_position(x, &r, &mfound);
                if (!mfound) {
                        NF_ASSERT(nf_at(nf_search(x, &r, &found), pos) && !found);
                }
        }
}

static bool nf_insert(struct nf_node *x, struct nf_rec *r) {
        struct t2_buf key = nf_key(r);
        struct t2_buf val = nf_val(r);
        struct slot   s   = { .node = &x->n, .ext = r->ext, .rec = { .key = &key, .val = &val } };
        struct rec_batch none = {};
        struct rec_batch one  = { .nr = 1, .klen = key.len, .vlen = val.len };
        bool          found;
        int32_t       free = nf.ops->free(&x->n);
        int           can;
        bool          fit;
        int           result;
        s.idx = nf_position(x, r, &found) + 1;
        if (found) {
                return true;
        }
        can = nf.ops->can_insert(&s);
        fit = nf.ops->can_fit(&x->n, &none, &one);
        NF_ASSERT(!!can == fit);
        NF_ASSERT(SAFE_ALLOC(compact_reserve(&x->n)) == 0);
        result = FAIL_ALLOC(nf.ops != &lazy_ops, nf.ops->insert(&s, &x->cap)); /* lazy_grow() allocates. */
        NF_ASSERT(result == 0 || result == -ENOSPC);
        NF_ASSERT((result == 0) == !!can);
        if (result == 0) {
                memmove(&x->rec[s.idx + 1], &x->rec[s.idx], (x->nr - s.idx) * sizeof x->rec[0]);
                x->rec[s.idx] = *r;
                x->nr++;
                NF_ASSERT(nf.ops->free(&x->n) < free);
                nf_sync(x);
        }
        return result == 0;
}

static void nf_delete(struct nf_node *x, int32_t idx) {
        struct slot s    = { .node = &x->n, .idx = idx };
        int32_t     free = nf.ops->free(&x->n);
        nf.ops->delete(&s, &x->cap);
        memmove(&x->rec[idx], &x->rec[idx + 1], (x->nr - idx - 1) * sizeof x->rec[0]);
        x->nr--;
        NF_ASSERT(nf.ops->free(&x->n) > free);
        nf_sync(x);
}

static void nf_replace(struct nf_node *x, int32_t idx) { /* Another value for the same key. */
        struct nf_rec r   = x->rec[idx];
        struct t2_buf key = nf_key(&r);
        struct t2_buf val;
        struct slot   s   = { .node = &x->n, .idx = idx, .rec = { .key = &key, .val = &val } };
        int           result;
        r.vlen = nf_vlen();
        r.ext  = nf_ext();
        for (int32_t i = 0; i < r.vlen; ++i) {
                r.val[i] = rand();
        }
        val   = nf_val(&r);
        s.ext = r.ext;
        NF_ASSERT(SAFE_ALLOC(compact_reserve(&x->n)) == 0);
        result = FAIL_ALLOC(1, nf.ops->replace(&s, &x->cap));
        NF_ASSERT(result == 0 || result == -ENOSPC);
        if (result == 0) {
                x->rec[idx] = r;
        }
        nf_sync(x);
}

static void nf_merge(struct nf_node *x, struct nf_node *y) { /* Move all records of y to x (keys of y are greater). */
        struct rec_batch none = {};
        struct rec_batch all  = { .nr = y->nr };
        bool             can  = nf.ops->can_merge(&x->n, &y->n);
        bool             fit;
        for (int32_t i = 0; i < y->nr; ++i) {
                all.klen += nf_key(&y->rec[i]).len;
                all.vlen += nf_val(&y->rec[i]).len;
        }
        fit = nf.ops->can_fit(&x->n, &none, &all);
        NF_ASSERT(can == fit || (can && nscale(&x->n) > 0));
        if (can && nscale(&x->n) > 0 && y->nr > 1) { /* All the space that y leaves in x and a bit more, for the bitmap. */
                all.klen += nf.ops->free(&x->n) - (y->empty - nf.ops->free(&y->n)) + HWORD + 1;
                NF_ASSERT(!nf.ops->can_fit(&x->n, &none, &all));
        }
        while (can && y->nr > 0) { /* As merge() does, through the operations of the format. */
                struct nf_rec r = y->rec[0];
                nf_delete(y, 0);
                NF_ASSERT(nf_insert(x, &r)); /* The empty first key of an internal y is already in x. */
        }
}

static void nf_format(void) {
        struct nf_node *x = SAFE_ALLOC(mem_alloc(sizeof *x));
        struct nf_node *y = SAFE_ALLOC(mem_alloc(sizeof *y));
        struct nf_rec   r;
        int             full = 0;
        int32_t         base = nf.level > 0; /* The empty first key of an internal node stays. */
        nf_make(x);
        nf_verify(x);
        for (int i = 0; i < NF_OPS; ++i) { /* Random inserts and deletes, the node mostly full. */
                if (x->nr > base && (rand() % 3 == 0 || full > 0)) {
                        nf_delete(x, base + rand() % (x->nr - base));
                        full = max_32(full - 1, 0);
                } else {
                        nf_random(&r);
                        if (!nf_insert(x, &r)) {
                                full = 2;
                        }
                }
                if (nf.ops->replace != NULL && x->nr > base && rand() % 4 == 0) {
                        nf_replace(x, base + rand() % (x->nr - base));
                }
                if (rand() % 4 == 0) { /* Otherwise, the next operation is in the same transaction. */
                        nf_commit(x);
                }
                if (rand() % 64 == 0) {
                        nf_write(x);
                }
                if (i % 100 == 0) {
                        nf_verify(x);
                        nf_replay(x);
                }
        }
        for (int32_t left = 1; left >= 0; --left) {
                while (x->nr > base + left) { /* Delete from both ends and the middle. */
                        nf_delete(x, base + ((x->nr - base) % 3) * (x->nr - base - 1) / 2);
                }
                nf_verify(x);
                for (int i = 0; i < 20 * left; ++i) { /* In a large node, the total length of the holes is over HHOLE_MAX. */
                        nf_random(&r);
                        NF_ASSERT(nf_insert(x, &r) || nf.nt->shift == 9);
                }
                nf_verify(x);
                nf_replay(x);
        }
        for (int i = 0; i < 100; ++i) { /* Merges: the keys of y are greater than the keys of x. */
                int32_t nx = rand() % 20;
                int32_t ny = rand() % 20;
                nf_fini(x);
                nf_make(x);
                nf_make(y);
                for (int32_t j = 0; j < nx + ny; ++j) {
                        nf_random(&r);
                        r.key[0] = j < nx ? 'A' : 'z';
                        (void)nf_insert(j < nx ? x : y, &r);
                }
                nf_merge(x, y);
                nf_verify(x);
                nf_verify(y);
                nf_fini(y);
        }
        nf_fini(x);
        mem_free(x);
        mem_free(y);
}

/* A replayed node is loaded while its image is being written: the image must not change. */
static void nf_cache_load(void) {
        enum { NR = 10 };
        struct t2_node_type *nt   = nf.nt;
        int32_t              size = 1 << nt->shift;
        struct cap           cap  = {};
        void                *copy = SAFE_ALLOC(mem_alloc(size));
        void                *image;
        taddr_t              addr = SCALL(nf.mod, alloc, nt->shift, nt->shift);
        struct node         *n;
        ASSERT(EISOK(addr));
        n = SAFE_ALLOC(allocat(1, 0, nf.mod, nt, addr, &cap));
        ASSERT(EISOK(n) && copy != NULL);
        for (int32_t i = 0; i < NR; ++i) {
                struct t2_buf buf = BUF_VAL(i);
                struct slot   s   = { .node = n, .idx = i, .rec = { .key = &buf, .val = &buf } };
                NOFAIL(SAFE_ALLOC(heap_insert(&s, &cap)));
        }
        heap_replay(n);
        image = n->data;
        memcpy(copy, image, size);
        n->flags |= REPLAYED|PAGING; /* Not queued: nothing writes it. */
        NOFAIL(SAFE_ALLOC(cache_load(nf.mod)));
        ASSERT(!(n->flags & (REPLAYED|PAGING)));
        ASSERT(n->data != image && memcmp(image, copy, size) == 0);
        ASSERT(nr(n) == NR && ncheck(n) && is_sorted(n));
        mem_free(image);
        mem_free(copy);
        ndelete(n);
        put(n);
}

static void nf_heap_directory(void) { /* Entries that keep the total length of the records. */
        enum { NR = 8, HOLE = NR };
        struct nf_node *x = SAFE_ALLOC(mem_alloc(sizeof *x));
        struct node     n;
        int32_t         off[NR + 1];
        ASSERT(x != NULL);
        nf_make(x);
        for (int32_t i = 0; i < NR + 1; ++i) {
                struct nf_rec r = { .klen = 4, .vlen = 4, .key = { 'k', 'e', 'y', 'a' + i }, .val = { i } };
                NF_ASSERT(nf_insert(x, &r));
        }
        for (int32_t i = 0; i < NR + 1; ++i) {
                off[i] = hat(&x->n, i)->off;
        }
        nf_delete(x, HOLE);
        n = x->n;
        n.typedata = NULL;
        for (int32_t i = 0; i < NR; ++i) {
                for (int32_t j = -1; j < NR + 1; ++j) {
                        hat(&n, i)->off = j < 0 ? off[i] + HISIZE : off[j];
                        NF_ASSERT(SAFE_ALLOC(heap_load(&n, nf.nt)) == (i == j ? 0 : -EBADMSG));
                        hindex_fini(&n);
                }
                hat(&n, i)->off = off[i];
        }
        eclear();
        nf_fini(x);
        mem_free(x);
}

static void node_format_ut() {
        if (!usuite("node-format"))
                return;
        utest("init");
        nf.mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, nf_ntypes);
        for (int i = 0; i < ARRAY_SIZE(nf_types); ++i) {
                nf.nt = &nf_types[i];
                for (nf.level = nf.nt->iops == &internal_ops; nf.level < 3; ++nf.level) { /* internal has no leaves. */
                        char label[32];
                        nf.ops = nf.level == 0 ? nf.nt->ops : nf.nt->iops;
                        snprintf(label, sizeof label, "%s/%i", nf.nt->name + 3, nf.level);
                        utest(label);
                        for (int j = 0; j < 3; ++j) {
                                nf.plen = (int[]){ 0, 12, MAX_PREFIX + 2 }[j];
                                nf_format();
                        }
                }
        }
        nf.nt    = &nf_types[4];
        nf.ops   = nf.nt->ops;
        nf.level = 0;
        utest("heap-directory");
        nf_heap_directory();
        if (nf_native()) {
                utest("cache-load");
                nf_cache_load();
        }
        utest("fini");
        t2_fini(nf.mod);
        utestdone();
}

/*
 * Cursors: check that iterations in both directions, from present and absent keys, from before the first and after
 * the last key, return exactly the records of a model in order, with their values, also after deletes that empty and
 * remove leaves; that a call-back can stop an iteration or fail it; and that a key longer than the cursor buffer fails
 * the iteration with -ENAMETOOLONG.
 */
enum {
        CU_N     = 20000,  /* Keys 0, 2, ..., 2 * (CU_N - 1). */
        CU_SCANS = 200
};

static struct {
        uint8_t *present;
        uint64_t prev;
        int64_t  nr;
        int64_t  stop;     /* Stop after this many records (-1: never). */
        int      fail;     /* Return this after the first record (0: do not). */
        bool     sentinel; /* The sentinel (empty key) was seen. */
        enum t2_dir dir;
} cu;

static int cu_next(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        uint64_t key;
        uint64_t val;
        ASSERT(round == 0); /* Nothing modifies the tree concurrently. */
        if (buf_len(rec->key) == 0) { /* The sentinel: the smallest key. */
                if (cu.dir != T2_LESS || cu.sentinel) {
                        IMMANENTISE("Unexpected sentinel.");
                }
                cu.sentinel = true;
                return +1;
        }
        if (buf_len(rec->key) != sizeof key || buf_len(rec->val) != sizeof val || cu.sentinel) {
                IMMANENTISE("Wrong record: %i %i.", buf_len(rec->key), buf_len(rec->val));
        }
        memcpy(&key, rec->key->addr, sizeof key);
        memcpy(&val, rec->val->addr, sizeof val);
        key = __builtin_bswap64(key);
        if (key >= 2 * CU_N || !cu.present[key / 2] || val != key * 3 ||
            (cu.nr > 0 && (cu.dir == T2_MORE ? key <= cu.prev : key >= cu.prev))) {
                IMMANENTISE("Wrong key: %"PRIu64" (val: %"PRIu64", prev: %"PRIu64").", key, val, cu.prev);
        }
        cu.prev = key;
        if (++cu.nr == cu.stop) {
                return 0;
        }
        return cu.fail != 0 ? cu.fail : +1;
}

static int cu_count(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        cu.nr++;
        return +1;
}

static void cu_long(struct t2 *mod, struct t2_tx *tx) { /* Keys longer than the cursor buffer. */
        struct t2_tree     *t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        uint64_t            key[2] = {};
        uint64_t            kscr[2];
        uint64_t            val = 0;
        uint8_t             cbuf[sizeof key[0]];
        uint8_t             sbuf[sizeof key[0]];
        struct t2_buf       start = BUF_VAL(key[0]);
        struct t2_cursor_op cop   = { .next = &cu_count };
        struct t2_cursor    c     = {
                .curkey = BUF_VAL(cbuf),
                .scr    = BUF_VAL(sbuf),
                .tree   = t,
                .op     = &cop,
                .dir    = T2_MORE
        };
        int                 result;
        ASSERT(EISOK(t));
        for (uint64_t i = 0; i < 1000; ++i) { /* More than a leaf. */
                struct t2_buf keyb = BUF_VAL(key);
                struct t2_buf valb = BUF_VAL(val);
                struct t2_buf copy = BUF_VAL(kscr);
                struct t2_rec r    = { .key = &keyb, .val = &valb, .scr = &copy };
                key[0] = __builtin_bswap64(i);
                UT_NOFAIL(WITH_TX(mod, tx, t2_insert(t, &r, tx)));
        }
        key[0] = 0;
        cu.nr = 0;
        t2_cursor_init(&c, &start);
        while ((result = t2_cursor_next(&c)) > 0) {
                ;
        }
        t2_cursor_fini(&c);
        if (result != -ENAMETOOLONG || cu.nr == 0) {
                IMMANENTISE("Long keys: %i, %"PRId64" records.", result, cu.nr);
        }
        t2_tree_close(t);
}

static int cu_op(struct t2 *mod, struct t2_tree *t, struct t2_tx *tx, uint64_t i, bool insert) {
        uint64_t      key  = __builtin_bswap64(2 * i);
        uint64_t      val  = 2 * i * 3;
        uint64_t      kscr;
        struct t2_buf keyb = BUF_VAL(key);
        struct t2_buf valb = BUF_VAL(val);
        struct t2_buf copy = BUF_VAL(kscr);
        struct t2_rec r    = { .key = &keyb, .val = &valb, .scr = &copy };
        int           result = insert ? WITH_TX(mod, tx, t2_insert(t, &r, tx)) : WITH_TX(mod, tx, t2_delete(t, &r, tx));
        if (result != 0) {
                IMMANENTISE("Cursor op failed: %i.", result);
        }
        cu.present[i] = insert;
        return result;
}

static int64_t cu_expect(uint64_t from, enum t2_dir dir) { /* Number of present keys from the given one on. */
        int64_t n = 0;
        for (uint64_t i = 0; i < CU_N; ++i) {
                n += cu.present[i] && (dir == T2_MORE ? 2 * i >= from : 2 * i <= from);
        }
        return n;
}

static int cu_scan(struct t2_tree *t, uint64_t from, enum t2_dir dir, int64_t stop, int fail) {
        uint64_t            key  = __builtin_bswap64(from);
        uint8_t             cbuf[sizeof key];
        uint8_t             sbuf[sizeof key];
        struct t2_buf       kb   = BUF_VAL(key);
        struct t2_cursor_op cop  = { .next = &cu_next };
        struct t2_cursor    c    = {
                .curkey = BUF_VAL(cbuf),
                .scr    = BUF_VAL(sbuf),
                .tree   = t,
                .op     = &cop,
                .dir    = dir
        };
        int                 result;
        cu.nr       = 0;
        cu.prev     = from;
        cu.stop     = stop;
        cu.fail     = fail;
        cu.sentinel = false;
        cu.dir      = dir;
        t2_cursor_init(&c, &kb);
        while ((result = t2_cursor_next(&c)) > 0) {
                ;
        }
        t2_cursor_fini(&c);
        return result;
}

static void cu_check(struct t2_tree *t) {
        for (int i = 0; i < CU_SCANS; ++i) {
                uint64_t    from   = i == 0 ? 0 : i == 1 ? 2 * CU_N : rand() % (2 * CU_N + 2); /* Even keys are present. */
                enum t2_dir dir    = i % 2 == 0 ? T2_MORE : T2_LESS;
                int64_t     expect = cu_expect(from, dir);
                int         result = cu_scan(t, from, dir, -1, 0);
                if (result != 0 || cu.nr != expect || cu.sentinel != (dir == T2_LESS)) {
                        IMMANENTISE("Scan from %"PRIu64" %s: %i, %"PRId64" records, expected %"PRId64".", from, dir == T2_MORE ? "up" : "down", result, cu.nr, expect);
                }
                if (expect > 1) { /* Stop in the middle. */
                        int64_t stop = 1 + rand() % (expect - 1);
                        result = cu_scan(t, from, dir, stop, 0);
                        if (result != 0 || cu.nr != stop) {
                                IMMANENTISE("Stopped scan: %i, %"PRId64" records, expected %"PRId64".", result, cu.nr, stop);
                        }
                        result = cu_scan(t, from, dir, -1, -EINVAL);
                        if (result != -EINVAL || cu.nr != 1) {
                                IMMANENTISE("Failed scan: %i, %"PRId64" records.", result, cu.nr);
                        }
                }
        }
}

static void cursor_ut_with(struct t2 *mod, struct t2_tx *tx) {
        struct t2_tree *t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        cu.present = SAFE_ALLOC(mem_alloc(CU_N));
        memset(cu.present, 0, CU_N);
        utest("empty");
        cu_check(t);
        utest("populate");
        for (uint64_t i = 0; i < CU_N; ++i) {
                cu_op(mod, t, tx, (i * 7919) % CU_N, true); /* 7919 is a prime: a permutation. */
        }
        cu_check(t);
        utest("holes");
        for (uint64_t i = 0; i < CU_N; ++i) {
                if ((i / 500) % 3 == 1 || rand() % 4 == 0) { /* Ranges that empty leaves, and random keys. */
                        cu_op(mod, t, tx, i, false);
                }
        }
        cu_check(t);
        utest("drain");
        for (uint64_t i = 0; i < CU_N; ++i) {
                if (cu.present[i]) {
                        cu_op(mod, t, tx, i, false);
                }
                if (i % (CU_N / 8) == 0) {
                        cu_check(t);
                }
        }
        cu_check(t);
        utest("long");
        cu_long(mod, tx);
        t2_tree_close(t);
        mem_free(cu.present);
}

static void cursor_ut() {
        if (!usuite("cursor"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        cursor_ut_with(mod, NULL);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static long cit;
static int cnext(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        ++cit;
        return +1;
}

static void next_ut_with(struct t2 *mod, struct t2_tx *tx) {
        struct t2_tree *t;
        char key[1ul << ntype.shift];
        char val[1ul << ntype.shift];
        char scr[1ul << ntype.shift];
        struct t2_buf keyb = BUF_VAL(key);
        struct t2_buf valb = BUF_VAL(val);
        struct t2_buf copy = BUF_VAL(scr);
        struct t2_rec r = {
                .key = &keyb,
                .val = &valb,
                .scr = &copy
        };
        t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        struct t2_cursor_op cop = {
                .next = &cnext
        };
        struct t2_cursor c = {
                .curkey = keyb,
                .scr    = copy,
                .tree   = t,
                .op     = &cop,
                .maxlen = SOF(key)
        };
        utest("populate");
        long U = 10000;
        for (long i = 0; i < U; ++i) {
                long copyi;
                keyb = BUF_VAL(i);
                valb = BUF_VAL(i);
                copy = BUF_VAL(copyi);
                UT_NOFAIL(WITH_TX(mod, tx, t2_insert(t, &r, tx)));
        }
        utest("smoke");
        for (long i = 0, del = 0; i < U; ++i, del += 7, del %= U) {
                unsigned long ulongmax = ~0ul;
                long copydel;
                struct t2_buf maxkey = BUF_VAL(ulongmax);
                int result;
                keyb = BUF_VAL(del);
                valb = BUF_VAL(del);
                copy = BUF_VAL(copydel);
                UT_NOFAIL(WITH_TX(mod, tx, t2_delete(t, &r, tx)));
                c.dir = T2_MORE;
                t2_cursor_init(&c, &zero);
                cit = 0;
                while ((result = t2_cursor_next(&c)) > 0) {
                        ;
                }
                ASSERT(result == 0);
                t2_cursor_fini(&c);
                ASSERT(cit == U - i);
                c.dir = T2_LESS;
                t2_cursor_init(&c, &maxkey);
                cit = 0;
                while ((result = t2_cursor_next(&c)) > 0) {
                        ;
                }
                ASSERT(result == 0);
                t2_cursor_fini(&c);
                ASSERT(cit == U - i);
        }
}

static void next_ut() {
        if (!usuite("next"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        next_ut_with(mod, NULL);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void cookie_ut() {
        uint64_t v[10];
        struct t2_cookie k;
        int result;
        if (!usuite("cookie"))
                return;
        utest("init");
        UT_NOFAIL(signal_init());
        cookie_make(&v[0]);
        cookie_load(&v[0], &k);
        result = cookie_is_valid(&k);
        ASSERT(result);
#if !defined(__SANITIZE_ADDRESS__)
        utest("addr-is-valid");
        for (uint64_t b = 0; b <= 0xff; ++b) {
                void *addr = (void *)((b << 20) ^ (uint64_t)&v[0]);
                addr_is_valid(addr);
        }
        if (!ON_DARWIN) { /* Code segment is not writable. */
                result = addr_is_valid((void *)&cookie_ut);
                ASSERT(result);
                result = addr_is_valid((void *)&t2_init);
                ASSERT(result);
        }
        result = addr_is_valid((void *)&edepth); /* TLS */
        ASSERT(result);
        result = addr_is_valid((void *)&cit);
        ASSERT(result);
        signal_fini();
#endif
        utest("stacktrace");
        stacktrace(); /* Test it here. */
        utestdone();
}

/*
 * Copies a node, as by copy-on-write, and frees the old image each time planning leaves RCU. A copied node of the path
 * restarts the operation, another node does not.
 */
static void ut_sb_dirty(struct t2 *mod) { /* Without an engine, t2_tree_create() does not queue the super-block. */
        struct page g = { .node = mod->seg.sb, .lm = WRITE };
        lock_nofail(g.node);
        dirty(&g, false);
        unlock(g.node, WRITE);
}

static void plan_abandon_ut(struct t2_tree *t) { /* Only an executed plan changes ->seq. */
        struct t2_rec rec = { .key = &zero, .val = &zero, .scr = &(struct t2_buf) { .addr = &(uint64_t){ 0 } } };
        for (int modify = 0; modify < 2; ++modify) {
                struct path  p = {};
                struct node *n;
                uint64_t     seq;
                path_init(&p, t, &rec, NULL, INSERT);
                n = SAFE_ALLOC(get(t->ttype->mod, t->root));
                ASSERT(EISOK(n));
                seq = n->seq;
                rcu_lock();
                path_add(&p, n, PINNED);
                page_write(&p.rung[0].page, NULL);
                NOFAIL(path_lock(&p));
                ASSERT(path_is_valid(&p) && n->seq == seq);
                if (modify) {
                        NOFAIL(SAFE_ALLOC(path_modify(&p)));
                        ASSERT(path_is_valid(&p) && n->seq == seq + 1);
                }
                ref(n);
                path_fini(&p, true);
                ASSERT(n->seq == seq + 2 * modify);
                put(n);
        }
}

static void plan_ut() {
        enum { PLAN_KEYS = 20000, PLAN_OPS = 200000 };
        struct t2      *mod;
        struct t2_tree *t;
        struct t2_tree *o;
        uint8_t        *present;
        struct plan_ut  u     = { .rate = 2 };
        int64_t         total;
        uint32_t        id[2];
        if (!usuite("plan")) {
                return;
        }
        utest("init");
        mod     = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        present = SAFE_ALLOC(mem_alloc(PLAN_KEYS));
        ASSERT(EISOK(mod) && present != NULL);
        t = SAFE_ALLOC(t2_tree_create(&ttype, NULL));
        o = SAFE_ALLOC(t2_tree_create(&ttype, NULL));
        ASSERT(EISOK(t) && EISOK(o));
        total   = SAFE_ALLOC(tree_check(t));
        u.other = SAFE_ALLOC(get(mod, o->root));
        ASSERT(EISOK(u.other));
        utest("abandon");
        plan_abandon_ut(t);
        utest("ops");
        for (int i = 0; i < PLAN_OPS; ++i) {
                uint64_t id      = rand() % PLAN_KEYS;
                int32_t  klen    = SOF(id) + ht_hash(id) % 40;
                char     key[64] = {};
                char     scr[64];
                char     val[64] = {};
                bool     insert  = rand() % 8 < ((i / (PLAN_OPS / 4)) % 2 == 0 ? 7 : 1);
                int      result;
                *(uint64_t *)key = __builtin_bswap64(id * 0x100000001ull);
                plan_gap = &u;
                result = SAFE_ALLOC(insert ? t2_insert_ptr(t, key, scr, klen, val, 1 + rand() % SOF(val), NULL) :
                                    t2_delete_ptr(t, key, scr, klen, NULL));
                plan_gap = NULL;
                ASSERT(result == (present[id] == insert ? (insert ? -EEXIST : -ENOENT) : 0));
                if (result == 0) {
                        present[id] = insert;
                        total += insert ? +1 : -1;
                }
                if (i % (PLAN_OPS / 50) == 0) {
                        ASSERT(SAFE_ALLOC(tree_check(t)) == total);
                }
        }
        ASSERT(SAFE_ALLOC(tree_check(t)) == total && u.nr[0] > 0 && u.nr[1] > 0);
        utest("reopen");
        put(u.other);
        id[0] = t->id;
        id[1] = o->id;
        ut_sb_dirty(mod);
        t2_tree_close(o);
        t2_tree_close(t);
        t2_fini(mod);
        mod = T2_INIT_MAKE(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
        ASSERT(EISOK(mod));
        t = t2_tree_open(&ttype, id[0]);
        o = t2_tree_open(&ttype, id[1]);
        ASSERT(EISOK(t) && EISOK(o));
        u = (struct plan_ut) { .rate = 2, .other = SAFE_ALLOC(get(mod, o->root)) };
        utest("load"); /* The right brothers are not cached. */
        for (uint64_t i = 0; i < PLAN_KEYS; ++i) {
                uint64_t key[8] = { __builtin_bswap64(i * 0x100000001ull) };
                char     scr[64];
                int      result;
                plan_gap = &u;
                result = SAFE_ALLOC(t2_delete_ptr(t, key, scr, SOF(i) + ht_hash(i) % 40, NULL));
                plan_gap = NULL;
                ASSERT(result == (present[i] ? 0 : -ENOENT));
                total -= present[i];
        }
        ASSERT(SAFE_ALLOC(tree_check(t)) == total && u.nr[0] > 0 && u.nr[1] > 0 && u.load > 0);
        utest("fini");
        put(u.other);
        mem_free(present);
        t2_tree_close(o);
        t2_tree_close(t);
        t2_fini(mod);
        utestdone();
}

/*
 * External values, see @data. A value is determined by its version: the size and every byte. Most operations are checked
 * against du.version[], concurrent ones check only that a value is whole.
 */
enum {
        DU_KEYS    = 300,
        DU_OPS     = 3000,
        DU_SMALL   = 100,    /* Mostly inline. */
        DU_MAX     = 200000,
        DU_CSHIFT  = 15,     /* Few large nodes: evict them. */
        DU_SPLIT   = 12,
        DU_THREADS = 8,
        DU_MT_OPS  = 1000
};

static struct du {
        struct t2      *mod;
        struct t2_tree *t;
        uint64_t        version[DU_KEYS]; /* 0: absent. */
        uint64_t        next;
        int64_t         nr;
        int64_t         prev;
        bool            exact;
        bool            split; /* Test records split between leaves. */
} du;

static int32_t du_size(uint64_t version) {
        uint64_t h = ht_hash64(version);
        if (du.split) { /* Mostly large inline. */
                return SOF(version) + (h >> 8) % (h % 8 == 0 ? DU_SMALL : h % 8 == 1 ? 3 << DU_SPLIT : rec_big(DU_SPLIT) - 2 * SOF(version));
        }
        return SOF(version) + (h >> 8) % (h % 3 == 0 ? DU_SMALL : h % 3 == 1 ? DU_MAX / 50 : DU_MAX);
}

/* Split: 4 keys that differ only in the number of zero bytes at the end, as do a split key and the separator after it. */
static int32_t du_key(uint64_t id, uint64_t *key) {
        *key = du.split ? htobe32(id >> 2) : htobe64(id);
        return du.split ? 4 + (id & 3) : SOF(*key);
}

static uint64_t du_id(const struct t2_buf *key) {
        uint64_t id = 0;
        memcpy(&id, key->addr, buf_len(key));
        return du.split ? ((uint64_t)be32toh((uint32_t)id) << 2) + buf_len(key) - 4 : be64toh(id);
}

static uint8_t du_byte(uint64_t version, int32_t i) {
        return (version * 31 + i * 7) ^ (i >> 8);
}

static int32_t du_fill(uint8_t *val, uint64_t version) {
        int32_t size = du_size(version);
        for (int32_t i = SOF(version); i < size; ++i) {
                val[i] = du_byte(version, i);
        }
        memcpy(val, &version, sizeof version);
        return size;
}

static uint64_t du_check_val(const struct t2_buf *val) {
        uint64_t version = 0;
        uint8_t  bad     = 0;
        ASSERT(buf_len(val) >= SOF(version));
        memcpy(&version, val->addr, sizeof version);
        ASSERT(version != 0 && buf_len(val) == du_size(version));
        for (int32_t i = SOF(version); i < buf_len(val); ++i) {
                bad |= ((uint8_t *)val->addr)[i] ^ du_byte(version, i);
        }
        ASSERT(bad == 0);
        return version;
}

static void du_vcb(struct t2_buf *val, void *arg) {
        struct t2_buf *out = arg;
        memcpy(out->addr, val->addr, buf_len(val));
        out->len = val->len;
}

static int du_lookup(uint64_t id, uint8_t *area, int32_t size, struct t2_buf *val) {
        uint64_t      key;
        uint64_t      scr;
        struct t2_buf kb  = { .addr = &key, .len = du_key(id, &key) };
        struct t2_buf sb  = { .addr = &scr, .len = kb.len };
        struct t2_rec rec = { .key = &kb, .scr = &sb, .val = val };
        int           result;
        *val = (struct t2_buf) { .addr = area, .len = size };
        if (size >= DU_MAX + DU_SMALL && rand() % 2 == 0) {
                rec.val = NULL;
                rec.vcb = &du_vcb;
                rec.arg = val;
                result  = t2_lookup(du.t, &rec);
        } else {
                result = t2_lookup(du.t, &rec);
                if (result == 0) { /* A successful lookup does not change ->len. */
                        uint64_t version;
                        memcpy(&version, area, sizeof version);
                        val->len = du_size(version);
                }
        }
        return result;
}

static int du_insert(uint64_t id, uint8_t *area, uint64_t version, struct t2_tx *tx) {
        uint64_t key;
        uint64_t scr;
        int32_t  klen = du_key(id, &key);
        int32_t  size = du_fill(area, version);
        return WITH_TX(du.mod, tx, t2_insert_ptr(du.t, &key, &scr, klen, area, size, tx));
}

static int du_delete(uint64_t id, struct t2_tx *tx) {
        uint64_t key;
        uint64_t scr;
        int32_t  klen = du_key(id, &key);
        return WITH_TX(du.mod, tx, t2_delete_ptr(du.t, &key, &scr, klen, tx));
}

static int du_next(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        uint64_t id;
        if (buf_len(rec->key) == 0) { /* Inserted by t2_tree_create(). */
                return +1;
        }
        if (du.exact) { /* Otherwise, the record can be inconsistent, until the round is known to be valid. */
                ASSERT(round == 0);
                id = du_id(rec->key);
                ASSERT(id < DU_KEYS && du.version[id] == du_check_val(rec->val));
                ASSERT(du.nr == 0 || (c->dir == T2_MORE ? du.prev < (int64_t)id : du.prev > (int64_t)id));
                du.prev = id;
                ++du.nr;
        }
        return +1;
}

static int du_scan(enum t2_dir dir) {
        uint64_t            start = dir == T2_MORE ? 0 : ~0ull;
        uint64_t            cur;
        uint64_t            scr;
        struct t2_buf       kb    = BUF_VAL(start);
        struct t2_cursor_op op    = { .next = &du_next };
        struct t2_cursor    c     = { .dir = dir, .curkey = BUF_VAL(cur), .scr = BUF_VAL(scr), .tree = du.t, .op = &op };
        int                 result;
        if (du.split) {
                kb.len = dir == T2_MORE ? 4 : 7; /* The longest key: a cursor has no room for a byte more. */
                c.curkey.len = c.scr.len = 7;
        }
        if (du.exact) {
                du.nr = 0;
        }
        t2_cursor_init(&c, &kb);
        while ((result = t2_cursor_next(&c)) > 0) {
                ;
        }
        t2_cursor_fini(&c);
        return result;
}

static void du_check(uint8_t *area) {
        int64_t nr = COUNT(i, DU_KEYS, du.version[i] != 0);
        for (int i = 0; i < DU_KEYS; ++i) {
                struct t2_buf val;
                int           result = du_lookup(i, area, DU_MAX + DU_SMALL, &val);
                ASSERT(result == (du.version[i] != 0 ? 0 : -ENOENT));
                ASSERT(result == 0 ? du_check_val(&val) == du.version[i] : true);
        }
        ASSERT(du_scan(T2_MORE) == 0 && du.nr == nr);
        ASSERT(du_scan(T2_LESS) == 0 && du.nr == nr);
        ASSERT(tree_check(du.t) == nr + 1);
}

static void du_ops(uint8_t *area, struct t2_tx *tx, int fail, struct plan_ut *gap) {
        for (int i = 0; i < DU_OPS; ++i) {
                uint64_t id     = rand() % DU_KEYS;
                bool     has    = du.version[id] != 0;
                bool     insert = rand() % 2;
                int      rate   = fail > 0 ? 1 + rand() % fail : 0;
                int      result;
                if (rand() % 4 == 0) {
                        struct t2_buf val;
                        int32_t       size = has ? du_size(du.version[id]) : 0;
                        bool          cut  = has && rand() % 2;
                        result = SAFE_ALLOC(du_lookup(id, area, cut ? size - 1 : rand() % 2 ? size : DU_MAX + DU_SMALL, &val));
                        ASSERT(result == (has ? cut ? -ENAMETOOLONG : 0 : -ENOENT));
                        ASSERT(has ? buf_len(&val) == size && (cut || du_check_val(&val) == du.version[id]) : true);
                        continue;
                }
                plan_gap = gap;
                result = FAIL_ALLOC(rate, insert ? du_insert(id, area, ++du.next, tx) : du_delete(id, tx));
                plan_gap = NULL;
                ASSERT(result == (has == insert ? (insert ? -EEXIST : -ENOENT) : 0) || (fail > 0 && result == -ENOMEM));
                if (result == 0) {
                        du.version[id] = insert ? du.next : 0;
                }
                if (i % (DU_OPS / 4) == 0) {
                        SAFE_ALLOC((du_check(area), 0));
                }
        }
        SAFE_ALLOC((du_check(area), 0));
        eclear();
}

static void *du_thread(void *arg) {
        int           idx  = (long)arg;
        unsigned      seed = idx + 1;
        uint8_t      *area = SAFE_ALLOC(mem_alloc(DU_MAX + DU_SMALL));
        struct t2_tx *tx   = NULL;
        t2_thread_register(du.mod, "ut");
        if (TRANSACTIONS && du.mod->te != NULL) {
                tx = t2_tx_make(du.mod);
        }
        for (int i = 0; i < DU_MT_OPS; ++i) {
                uint64_t id = rand_r(&seed) % 40; /* Contention. */
                int      op = rand_r(&seed) % 8;
                int      result;
                if (op < 3) {
                        result = du_insert(id, area, ((uint64_t)idx + 1) << 32 | i, tx);
                        ASSERT(result == 0 || result == -EEXIST);
                } else if (op < 5) {
                        result = du_delete(id, tx);
                        ASSERT(result == 0 || result == -ENOENT);
                } else if (op < 7 || i % 16 != 0) {
                        struct t2_buf val;
                        result = du_lookup(id, area, DU_MAX + DU_SMALL, &val);
                        ASSERT(result == 0 || result == -ENOENT);
                        ASSERT(result == 0 ? du_check_val(&val) != 0 : true);
                } else {
                        result = du_scan(i % 32 == 0 ? T2_MORE : T2_LESS);
                        ASSERT(result == 0);
                }
        }
        if (tx != NULL) {
                t2_tx_done(du.mod, tx);
        }
        t2_thread_degister(du.mod);
        mem_free(area);
        return NULL;
}

static void data_ut_with(struct t2_te *(*te)(bool make), bool split) {
        uint8_t        *area = SAFE_ALLOC(mem_alloc((1 << (TADDR_MIN_SHIFT + TADDR_SIZE_MASK)) + 1));
        struct t2_tx   *tx   = NULL;
        struct plan_ut  gap  = { .rate = 2 };
        struct t2_tree *other;
        pthread_t       tid[DU_THREADS];
        uint32_t        id;
        int             shift = ntype.shift;
        ASSERT(area != NULL);
        utest("init");
        du     = (struct du) { .exact = true, .split = split };
        if (split) {
                ntype.shift = DU_SPLIT;
        }
        du.mod = T2_INIT(ut_storage, te != NULL ? (*te)(true) : NULL, HT_SHIFT, DU_CSHIFT, ttypes, ntypes);
        if (te != NULL) {
                tx = t2_tx_make(du.mod);
        }
        du.t = WITH_TX(du.mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(du.t));
        other = WITH_TX(du.mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(other));
        utest("limit");
        {
                uint64_t      key;
                uint64_t      scr;
                int32_t       klen = du_key(0, &key);
                int32_t       vmax = du.mod->vmax;
                ASSERT(vmax > DU_MAX);
                ASSERT(WITH_TX(du.mod, tx, t2_insert_ptr(du.t, &key, &scr, klen, area, vmax + 1, tx)) == -E2BIG);
                eclear();
                memset(area, '#', vmax);
                ASSERT(WITH_TX(du.mod, tx, t2_insert_ptr(du.t, &key, &scr, klen, area, vmax, tx)) == 0);
                memset(area, 0, vmax);
                ASSERT(t2_lookup_ptr(du.t, &key, &scr, klen, area, vmax) == 0 && FORALL(i, vmax, area[i] == '#'));
                ASSERT(du_delete(0, tx) == 0);
        }
        utest("ops");
        du_ops(area, tx, 0, NULL);
        utest("gaps");
        gap.other = SAFE_ALLOC(get(du.mod, other->root));
        du_ops(area, tx, 0, &gap);
        put(gap.other);
        t2_tree_close(other);
        if (te == NULL) { /* The log does not expect failures. */
                utest("alloc");
                du_ops(area, tx, 4, NULL);
        }
        utest("reopen");
        id = du.t->id;
        if (te != NULL) {
                t2_tx_done(du.mod, tx);
        } else {
                ut_sb_dirty(du.mod);
        }
        t2_tree_close(du.t);
        t2_fini(du.mod);
        du.mod = T2_INIT_MAKE(ut_storage, te != NULL ? (*te)(false) : NULL, HT_SHIFT, DU_CSHIFT, ttypes, ntypes, false);
        du.t   = t2_tree_open(&ttype, id);
        ASSERT(EISOK(du.t));
        ASSERT(du_scan(T2_LESS) == 0 && du.nr == COUNT(i, DU_KEYS, du.version[i] != 0)); /* Nothing is cached. */
        du_check(area);
        utest("mt");
        du.exact = false;
        for (int i = 0; i < DU_THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &du_thread, (void *)(long)i));
        }
        for (int i = 0; i < DU_THREADS; ++i) {
                NOFAIL(pthread_join(tid[i], NULL));
        }
        (void)tree_check(du.t);
        utest("fini");
        t2_tree_close(du.t);
        t2_fini(du.mod);
        ntype.shift = shift;
        mem_free(area);
        utestdone();
}

static void data_ut() {
        if (!usuite("data")) {
                return;
        }
        data_ut_with(NULL, false);
}

static void split_ut() {
        if (!usuite("split")) {
                return;
        }
        data_ut_with(NULL, true);
#if COUNTERS
        ASSERT(GVAL(rec_cut) > 0 && GVAL(rec_join) > 0);
#endif
}

enum { POOL_UT_SHIFT = 14 };

enum { POOL_UT_THREADS = 8, POOL_UT_OPS = 1000, POOL_UT_CLASSES = 7 };

/* Nodes of different sizes compete for the memory that can hold one node of the largest size per thread. */
static void *pool_ut_mix(void *arg) {
        static _Atomic(int) id  = 0;
        struct t2          *mod = arg;
        unsigned            rnd = atomic_fetch_add(&id, 1);
        uint64_t            pos = 0x1000000ull * (rnd + 1);
        t2_thread_register(mod, "ut");
        for (int i = 0; i < POOL_UT_OPS; ++i) {
                int          shift = TADDR_MIN_SHIFT + rand_r(&rnd) % POOL_UT_CLASSES;
                struct node *n     = ninit(mod, taddr_make(pos + ((uint64_t)(i % 64) << (TADDR_MIN_SHIFT + POOL_UT_CLASSES)), shift));
                ASSERT(EISOK(n));
                memset(n->data + SOF(struct header), i, (1 << shift) - SOF(struct header)); /* Counters use the header. */
                ndelete(n);
                put(n);
        }
        t2_thread_degister(mod);
        return NULL;
}

static int64_t pool_ut_units(struct pool *p) {
        return atomic_load(&p->budget) + REDUCE(i, ARRAY_SIZE(p->free), 0ll, + (p->free[i].total << i));
}

static void pool_ut_cycle(struct t2 *mod, int shift, int nr) { /* Gets nr nodes at once and frees them. */
        struct node *n[256];
        ASSERT(nr <= ARRAY_SIZE(n));
        for (int i = 0; i < nr; ++i) {
                n[i] = SAFE_ALLOC(ninit(mod, taddr_make(0x40000000 + ((uint64_t)i << 20), shift)));
                ASSERT(EISOK(n[i]));
        }
        for (int i = 0; i < nr; ++i) {
                ndelete(n[i]);
                put(n[i]);
        }
        urcu_memb_barrier();
}

static void *pool_ut_wait(void *arg) {
        struct t2      *mod  = arg;
        taddr_t         addr = taddr_make(0x200000, POOL_UT_SHIFT);
        struct node    *n;
        t2_thread_register(mod, "ut");
        n = SAFE_ALLOC(ninit(mod, addr));
        ASSERT(EISOK(n));
        ndelete(n);
        put(n);
        t2_thread_degister(mod);
        return NULL;
}

/* A failed allocation of a node does not use up the capacity of the cache, and wakes up a thread waiting for it. */
/* An evicted node is not valid, even though it is not modified and is protected by RCU. */
static void retire_ut() {
        struct t2      *mod;
        struct t2_tree *t;
        struct path     p[2] = {};
        struct t2_rec   rec  = { .key = &zero, .scr = &(struct t2_buf) { .addr = &(uint64_t){ 0 } } };
        struct node    *n;
        uint32_t        id;
        if (!usuite("retire")) {
                return;
        }
        utest("init");
        mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t   = SAFE_ALLOC(t2_tree_create(&ttype, NULL));
        ASSERT(EISOK(t));
        id = t2_tree_id(t);
        ut_sb_dirty(mod);
        t2_tree_close(t);
        t2_fini(mod);
        mod = T2_INIT_MAKE(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
        t   = t2_tree_open(&ttype, id);
        ASSERT(EISOK(t));
        n   = SAFE_ALLOC(get(mod, t->root));
        ASSERT(EISOK(n));
        utest("get-failure");
        {
                struct cap   cap   = {};
                struct node *spare = SAFE_ALLOC(alloc(t, 0, &cap)); /* Fill the pool: get() must fail in lock(). */
                ASSERT(EISOK(spare));
                dealloc(spare);
                put(spare);
                urcu_memb_barrier();
                n->flags |= PAGING;
                ASSERT(FAIL_ALLOC(1, ERRCODE(get(mod, n->addr))) == -ENOMEM);
                ASSERT((n->flags & (HEARD_BANSHEE|NOCACHE)) == 0 && peek(mod, n->addr) == n && n->ref == 1);
                n->flags &= ~PAGING;
        }
        eclear();
        utest("evict");
        rcu_lock();
        put(n);
        path_init(&p[0], t, &rec, NULL, LOOKUP);
        path_init(&p[1], t, &rec, NULL, LOOKUP);
        path_add(&p[0], n, 0);
        ASSERT(path_is_valid(&p[0]));
        ASSERT(WITH_LOCK(put_final(n), ht_lock(&mod->ht, ht_bucket(&mod->ht, n->addr))));
        path_add(&p[1], n, 0);
        ASSERT(!path_is_valid(&p[0]));
        ASSERT(!path_is_valid(&p[1]));
        rcu_unlock();
        utest("fini");
        t2_tree_close(t);
        t2_fini(mod);
        utestdone();
}

static void pool_ut() {
        struct t2       *mod;
        struct pool     *p;
        struct freelist *free;
        struct freelist *small;
        int64_t          budget;
        int64_t          units;
        int64_t          used;
        pthread_t        waiter;
        pthread_t        mix[POOL_UT_THREADS];
        if (!usuite("pool")) {
                return;
        }
        utest("fail");
        mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        ASSERT(EISOK(mod));
        p      = &mod->cache.pool;
        free   = &p->free[POOL_UT_SHIFT - TADDR_MIN_SHIFT]; /* No other nodes of this size. */
        small  = &p->free[1];                               /* Nor of this. */
        budget = atomic_load(&p->budget);
        units  = pool_ut_units(p);
        used   = cache_used(&mod->cache); /* The super-block and the logical log. */
        ASSERT(budget > 0 && free->nr == 0 && free->total == 0 && small->total == 0);
        for (int i = 0; i < 10; ++i) {
                struct node *n = FAIL_ALLOC(1, ninit(mod, taddr_make(0x100000, POOL_UT_SHIFT)));
                ASSERT(EISERR(n) && ERRCODE(n) == -ENOMEM);
                ASSERT(atomic_load(&p->budget) == budget && free->total == 0);
        }
        utest("wait");
        urcu_memb_barrier();
        pool_clean(mod); /* Nodes freed by the initialisation. */
        budget = atomic_exchange(&p->budget, 0);
        ASSERT(pool_have(p) == 0);
        NOFAIL(pthread_create(&waiter, NULL, &pool_ut_wait, mod));
        while (atomic_load(&p->want) == 0) {
                usleep(1000);
        }
        ASSERT(atomic_load(&p->waiting) == 1);
        pool_grow(mod, 64);
        NOFAIL(pthread_join(waiter, NULL));
        urcu_memb_barrier();
        ASSERT(free->nr == 1 && free->total == 1 && atomic_load(&p->budget) == 32);
        utest("convert");
        pool_ut_cycle(mod, TADDR_MIN_SHIFT + 1, 32); /* 16 from the budget, 16 from the large node. */
        ASSERT(small->nr == 32 && small->total == 32 && free->total == 0 && atomic_load(&p->budget) == 0);
        pool_ut_cycle(mod, POOL_UT_SHIFT, 1);
        ASSERT(small->nr == 16 && small->total == 16 && free->nr == 1 && free->total == 1 && atomic_load(&p->budget) == 0);
        pool_ut_cycle(mod, POOL_UT_SHIFT, 2);
        ASSERT(small->total == 0 && free->nr == 2 && free->total == 2);
        utest("mix");
        pool_grow(mod, ((int64_t)POOL_UT_THREADS << (POOL_UT_CLASSES - 1)) - 64);
        for (int i = 0; i < POOL_UT_THREADS; ++i) {
                NOFAIL(pthread_create(&mix[i], NULL, &pool_ut_mix, mod));
        }
        for (int i = 0; i < POOL_UT_THREADS; ++i) {
                NOFAIL(pthread_join(mix[i], NULL));
        }
        urcu_memb_barrier();
        pool_grow(mod, budget - ((int64_t)POOL_UT_THREADS << (POOL_UT_CLASSES - 1)));
        ASSERT(pool_ut_units(p) == units && atomic_load(&p->waiting) == 0);
        ASSERT(cache_used(&mod->cache) == used);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

/*
 * Fails memory allocations of tree operations at random. An operation either succeeds or returns -ENOMEM and does not
 * change the tree.
 */
static void oom_ut() {
        enum { OOM_KEYS = 2000, OOM_OPS = 400000 };
        struct t2      *mod;
        struct t2_tree *t;
        uint8_t        *present;
        int64_t         total;
        int             failed = 0;
        if (!usuite("oom")) {
                return;
        }
        utest("init");
        mod     = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        present = SAFE_ALLOC(mem_alloc(OOM_KEYS));
        ASSERT(EISOK(mod) && present != NULL);
        t = SAFE_ALLOC(t2_tree_create(&ttype, NULL));
        ASSERT(EISOK(t));
        total = SAFE_ALLOC(tree_check(t)); /* Creation inserts a record. */
        utest("ops");
        for (int i = 0; i < OOM_OPS; ++i) {
                uint64_t id   = rand() % OOM_KEYS;
                int32_t  klen = SOF(id) + ht_hash(id) % 40;
                char     key[64] = {};
                char     scr[64];
                char     val[64];
                char     out[64];
                bool     grow   = (i / (OOM_OPS / 8)) % 2 == 0; /* Grow and shrink, so that the root is split many times. */
                bool     insert = rand() % 8 < (grow ? 6 : 1);
                int      expect = present[id] == insert ? (insert ? -EEXIST : -ENOENT) : 0;
                int      rate   = 1 + rand() % 4;
                int      result;
                *(uint64_t *)key = __builtin_bswap64(id * 0x100000001ull);
                fill(val, SOF(val));
                if (insert) {
                        int32_t vlen = 1 + rand() % (SOF(val) - 1);
                        val[0] = vlen;
                        result = FAIL_ALLOC(rate, t2_insert_ptr(t, key, scr, klen, val, vlen, NULL));
                } else {
                        result = FAIL_ALLOC(rate, t2_delete_ptr(t, key, scr, klen, NULL));
                }
                ASSERT(result == expect || result == -ENOMEM);
                if (result == 0) {
                        present[id] = insert;
                        total += insert ? +1 : -1;
                }
                failed += result == -ENOMEM;
                result = SAFE_ALLOC(t2_lookup_ptr(t, key, scr, klen, out, SOF(out)));
                ASSERT(result == (present[id] ? 0 : -ENOENT));
                ASSERT(insert && expect == 0 && result == 0 ? memcmp(out, val, val[0]) == 0 : true);
                if (i % (OOM_OPS / 100) == 0) {
                        ASSERT(SAFE_ALLOC(tree_check(t)) == total);
                }
        }
        printf(" %i failed ", failed);
        ASSERT(SAFE_ALLOC(tree_check(t)) == total && failed > 0);
        utest("fini");
        mem_free(present);
        t2_tree_close(t);
        t2_fini(mod);
        utestdone();
}

static void error_ut() {
        if (!usuite("error"))
                return;
        utest("macros");
        int e0 = ERROR(-ENOMEM);
        int e1 = ERROR_INFO(e0, "error: %i", 6, 0);
        int e2 = ERROR_INFO(-EINVAL, "bump!", 0, 0);
        int e3 = ERROR_INFO(e2, "at: %s (%p)", "fowl", &error_ut);
        char buf[256];
        (void)e1;
        eprint(NULL);
        for (int i = -1; i < 5; ++i) {
                int err = 0;
                int result = t2_error(i, buf, sizeof buf, &err);
                printf("%i: %i %i %s\n", i, result, err, buf);
        }
        t2_error_print(NULL);
        eclear();
        eprint(NULL);
        for (int i = 0; i < 100; ++i) {
                e3 = ERROR_INFO(e3, "More! %i", i, 0);
        }
        eprint(NULL);
        utestdone();
}

static void inc(char *key, int len) {
        int i;
        ASSERT(FORALL(j, len, '0' <= key[j] && key[j] <= '9'));
        for (i = len - 1; i >= 0 && key[i] == '9'; --i) {
                ;
        }
        if (i >= 0) {
                key[i]++;
        }
        while (++i < len) {
                key[i] = '0';
        }
}

static void seq_ut_with(struct t2 *mod, struct t2_tx *tx) {
        char key[] = "999999999";
        char val[] = "*VALUE*";
        char scr[sizeof key] = {};
        struct t2_buf keyb;
        struct t2_buf valb;
        struct t2_buf copy;
        struct t2_rec r = {};
        struct t2_tree *t;
        t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        utest("populate");
        long U = 1000000;
        for (long i = 0; i < U; ++i) {
                keyb = BUF_VAL(key);
                valb = BUF_VAL(val);
                copy = BUF_VAL(scr);
                r.key = &keyb;
                r.val = &valb;
                r.scr = &copy;
                UT_NOFAIL(WITH_TX(mod, tx, t2_insert(t, &r, tx)));
                inc(key, (sizeof key) - 1);
        }
}

static struct t2_node_type *prefix_nt;

static struct t2_node_type *prefix_ntype(struct t2_tree *t, int level) {
        return prefix_nt;
}

static int32_t prefix_key_len(int order, int32_t i, int32_t nr) { /* A permutation of 1 .. nr, nr + 1 is prime. */
        return order == 0 ? i + 1 : order == 1 ? nr - i : (i + 1) * 37 % (nr + 1);
}

/*
 * Keys that are prefixes of each other, so that the first separator of an internal node can equal its radix prefix. Zero
 * keys also have the head of the empty first key.
 */
static void prefix_ut_with(struct t2_node_type *nt, uint8_t fill, int order) {
        enum { NR = 100, REC = 110 };
        struct t2_tree_type  tt      = { .id = 7, .name = "tree-type-prefix", .ntype = &prefix_ntype };
        struct t2_tree_type *tts[]   = { &tt, NULL };
        struct t2_node_type *nts[]   = { nt,  NULL };
        struct t2_tx        *tx      = NULL;
        char                 key[NR];
        char                 scr[NR];
        char                 val[REC];
        struct t2           *mod;
        struct t2_tree      *t;
        prefix_nt = nt;
        mod = t2_init_with(0, &(struct t2_param) { .conf = { .storage = ut_storage, .hshift = HT_SHIFT, .cshift = CA_SHIFT,
                                                             .ttypes = tts, .ntypes = nts, .min_radix_level = 1, .make = true },
                                                   .no_te = true });
        ASSERT(EISOK(mod));
        t = WITH_TX(mod, tx, t2_tree_create(&tt, tx));
        ASSERT(EISOK(t));
        for (int32_t i = 0; i < NR; ++i) {
                int32_t len = prefix_key_len(order, i, NR);
                memset(key, fill, sizeof key);
                memset(val, len, sizeof val);
                UT_NOFAIL(WITH_TX(mod, tx, t2_insert_ptr(t, key, scr, len, val, REC - len, tx)));
                for (int32_t j = 0; j <= i && ut_mem_alloc_fail_N == 0; ++j) {
                        int32_t klen = prefix_key_len(order, j, NR);
                        memset(key, fill, sizeof key);
                        if (t2_lookup_ptr(t, key, scr, klen, val, sizeof val) != 0 || val[0] != klen) {
                                IMMANENTISE("Key %02x*%i is lost after insert %i, order: %i, format: %s.",
                                            fill, klen, i, order, nt->name);
                        }
                }
        }
        t2_tree_close(t);
        t2_fini(mod);
}

static void prefix_ut() {
        if (!usuite("prefix-keys"))
                return;
        for (int i = 0; i < ARRAY_SIZE(nf_types); ++i) {
                if (!HAS_DEFAULT_FORMAT || (nf_types[i].ops  == &CONCAT(DEFAULT_LEAF_FORMAT, _ops) &&
                                             nf_types[i].iops == &CONCAT(DEFAULT_INTERNAL_FORMAT, _ops))) {
                        utest(nf_types[i].name);
                        for (int order = 0; order < 3; ++order) {
                                prefix_ut_with(&nf_types[i], 0,   order);
                                prefix_ut_with(&nf_types[i], 'a', order);
                        }
                }
        }
        utestdone();
}

static void seq_ut() {
        if (!usuite("seq"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void lib_ut() {
        if (!usuite("lib"))
                return;
        utest("minmax");
#define MINMAX(l, g) (min_32(l, g) == l && min_32(g, l) == l && max_32(l, g) == g && max_32(g, l) == g)
        ASSERT(MINMAX(0, 1));
        ASSERT(MINMAX(0, 1000));
        ASSERT(MINMAX(0, INT_MAX));
        ASSERT(MINMAX(-1, 0));
        ASSERT(MINMAX(-1000, 0));
        ASSERT(MINMAX(INT_MIN / 2, 0));
        ASSERT(MINMAX(1, 1));
        ASSERT(MINMAX(-1000, 1));
        ASSERT(MINMAX(INT_MIN / 2, 1000));
        ASSERT(MINMAX(INT_MIN / 2, INT_MAX / 2));
#undef MINMAX
        utest("ilog2");
        ASSERT(ilog2  (0) == -1);
        ASSERT(ilog2  (1) ==  0);
        ASSERT(ilog2  (2) ==  1);
        ASSERT(ilog2  (3) ==  1);
        ASSERT(ilog2  (4) ==  2);
        ASSERT(ilog2  (5) ==  2);
        ASSERT(ilog2  (8) ==  3);
        ASSERT(ilog2(256) ==  8);
        ASSERT(ilog2(257) ==  8);
        for (int32_t i = 2; i < 31; ++i) {
                ASSERT(ilog2(1 << i)       == i);
                ASSERT(ilog2((1 << i) - 1) == i - 1);
                ASSERT(ilog2((1 << i) + 1) == i);
        }
        utestdone();
}

enum { THREADS = 17, OPS = 50000 };

#define MAXSIZE (((int32_t)1 << (ntype.shift - 3)) - 10)

static void random_buf(char *buf, int32_t max, int32_t *out) {
        *out = rand() % max;
        fill(buf, *out);
}

static void *lookup_worker(void *arg) {
        struct t2_tree *t = arg;
        char kbuf[8];
        char copy[8];
        char vbuf[MAXSIZE];
        int32_t ksize;
        t2_thread_register(t->ttype->mod, "lookup-worker");
        for (long i = 0; i < OPS; ++i) {
                random_buf(kbuf, sizeof kbuf, &ksize);
                int result = t2_lookup_ptr(t, kbuf, copy, ksize, vbuf, sizeof vbuf);
                ASSERT(result == 0 || result == -ENOENT || EOOM(result));
        }
        t2_thread_degister(t->ttype->mod);
        return NULL;
}

static void *insert_worker(void *arg) {
        struct t2_tree *t = arg;
        struct t2_tx *tx = t->ttype->mod->te != NULL ? t2_tx_make(t->ttype->mod) : NULL;
        char kbuf[8];
        char copy[8];
        char vbuf[MAXSIZE];
        int32_t ksize;
        int32_t vsize;
        t2_thread_register(t->ttype->mod, "insert-worker");
        for (long i = 0; i < OPS; ++i) {
                random_buf(kbuf, sizeof kbuf, &ksize);
                random_buf(vbuf, sizeof vbuf, &vsize);
                int result = WITH_TX(t->ttype->mod, tx, t2_insert_ptr(t, kbuf, copy, ksize, vbuf, vsize, tx));
                ASSERT(result == 0 || result == -EEXIST || EOOM(result));
        }
        if (tx != NULL) {
                t2_tx_done(t->ttype->mod, tx);
        }
        t2_thread_degister(t->ttype->mod);
        return NULL;
}

static void *delete_worker(void *arg) {
        struct t2_tree *t = arg;
        struct t2_tx *tx = t->ttype->mod->te != NULL ? t2_tx_make(t->ttype->mod) : NULL;
        char kbuf[8];
        char copy[8];
        int32_t ksize;
        t2_thread_register(t->ttype->mod, "delete-worker");
        for (long i = 0; i < OPS; ++i) {
                random_buf(kbuf, sizeof kbuf, &ksize);
                int result = WITH_TX(t->ttype->mod, tx, t2_delete_ptr(t, kbuf, copy, ksize, tx));
                ASSERT(result == 0 || result == -ENOENT || EOOM(result));
        }
        if (tx != NULL) {
                t2_tx_done(t->ttype->mod, tx);
        }
        t2_thread_degister(t->ttype->mod);
        return NULL;
}

static void *next_worker(void *arg) {
        struct t2_tree *t = arg;
        char key[8];
        char copy[8];
        struct t2_cursor_op cop = {
                .next = &cnext
        };
        struct t2_cursor c = {
                .curkey = BUF_VAL(key),
                .scr    = BUF_VAL(copy),
                .tree   = t,
                .op     = &cop
        };
        t2_thread_register(t->ttype->mod, "next-worker");
        for (long i = 0; i < OPS; ++i) {
                char start[8];
                struct t2_buf startkey = BUF_VAL(start);
                random_buf(startkey.addr, sizeof key, &startkey.len);
                c.dir = (i % 2 == 0) ? T2_MORE : T2_LESS;
                t2_cursor_init(&c, &startkey);
                for (int i = 0; i < 10 && t2_cursor_next(&c) > 0; ++i) {
                        ;
                }
                t2_cursor_fini(&c);
        }
        t2_thread_degister(t->ttype->mod);
        return NULL;
}

void mt_ut_with(struct t2 *mod, struct t2_tx *tx) {
        struct t2_tree *t;
        pthread_t tid[4*THREADS];
        char kbuf[8];
        char copy[8];
        char vbuf[MAXSIZE];
        int32_t ksize;
        int32_t vsize;
        int     result;
        t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(t));
        utest("populate");
        for (long i = 0; i < OPS; ++i) {
                random_buf(kbuf, sizeof kbuf, &ksize);
                random_buf(vbuf, sizeof vbuf, &vsize);
                result = WITH_TX(mod, tx, t2_insert_ptr(t, kbuf, copy, ksize, vbuf, vsize, tx));
                ASSERT(result == 0 || result == -EEXIST || EOOM(result));
        }
        utest("lookup");
        for (int i = 0; i < THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &lookup_worker, t));
        }
        for (int i = 0; i < THREADS; ++i) {
                pthread_join(tid[i], NULL);
        }
        utest("insert");
        for (int i = 0; i < THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &insert_worker, t));
        }
        for (int i = 0; i < THREADS; ++i) {
                pthread_join(tid[i], NULL);
        }
        utest("insert+lookup");
        for (int i = 0; i < THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &lookup_worker, t));
        }
        for (int i = THREADS; i < 2*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &insert_worker, t));
        }
        for (int i = 0; i < 2*THREADS; ++i) {
                pthread_join(tid[i], NULL);
        }
        utest("all");
        for (int i = 0; i < THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &delete_worker, t));
        }
        for (int i = THREADS; i < 2*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &insert_worker, t));
        }
        for (int i = 2*THREADS; i < 3*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &next_worker, t));
        }
        for (int i = 3*THREADS; i < 4*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &lookup_worker, t));
        }
        for (int i = 0; i < 4*THREADS; ++i) {
                pthread_join(tid[i], NULL);
        }
}

static void mt_ut() {
        if (!usuite("mt"))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        mt_ut_with(mod, NULL);
        utest("fini");
        t2_fini(mod);
        utestdone();
}

static void open_ut() {
        struct t2      *mod;
        struct t2_tree *t;
        pthread_t tid[4*THREADS];
        char kbuf[8];
        char copy[8];
        char vbuf[MAXSIZE];
        int32_t ksize;
        int32_t vsize;
        int     result;
        uint32_t id;
        uint64_t bolt;
        if (!usuite("open"))
                return;
        utest("populate");
        mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t = t2_tree_create(&ttype, NULL);
        ASSERT(EISOK(t));
        for (long i = 0; i < 4*OPS; ++i) {
                random_buf(kbuf, sizeof kbuf, &ksize);
                random_buf(vbuf, sizeof vbuf, &vsize);
                result = t2_insert_ptr(t, kbuf, copy, ksize, vbuf, vsize, NULL);
                ASSERT(result == 0 || result == -EEXIST || EOOM(result));
        }
        id = t->id;
        bolt = mod->cache.bolt;
        t2_tree_close(t);
        t2_fini(mod);
        utest("open");
        mod = T2_INIT_MAKE(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
        mod->cache.bolt = bolt;
        t = t2_tree_open(&ttype, id);
        ASSERT(EISOK(t));
        utest("ops");
        for (int i = 0; i < THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &delete_worker, t));
        }
        for (int i = THREADS; i < 2*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &insert_worker, t));
        }
        for (int i = 2*THREADS; i < 3*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &next_worker, t));
        }
        for (int i = 3*THREADS; i < 4*THREADS; ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &lookup_worker, t));
        }
        for (int i = 0; i < 4*THREADS; ++i) {
                pthread_join(tid[i], NULL);
        }
        utest("fini");
        t2_fini(mod);
        utestdone();
}

#if TRANSACTIONS

enum {
        NODE_SHIFT = 10,
        NODE_SIZE  = 1 << NODE_SHIFT,
        OFF        = NODE_SIZE / 7,
        SIZE       = NODE_SIZE / 3,
        NR_BUFS    = 200,
        BUF_SIZE   = 1 << 20,
        FLAGS      = 0, /* noforce-nosteal == redo only. */
        NOPS       = 20000 /* Must fit in the log. */
};

static const char logname[] = "./log/l";

static uint64_t prev_key;
static uint64_t keys;

static int wal_cnext(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        uint64_t key = be64toh(*(uint64_t *)rec->key->addr);
        uint64_t val = *(uint64_t *)rec->val->addr;
        ASSERT(round == 0); /* Nothing modifies the tree concurrently. */
        ASSERT(rec->key->len == sizeof key);
        ASSERT(rec->val->len == sizeof val);
        ASSERT(prev_key == 0 || key == prev_key + 2);
        ASSERT(key == val);
        ++keys;
        prev_key = key;
        return +1;
}

static void wal_ut_verify(struct t2_tree *t) {
        uint64_t key;
        uint64_t scr;
        uint64_t start = 0;
        struct t2_buf startkey = BUF_VAL(start);
        struct t2_cursor_op cop = {
                .next = &wal_cnext
        };
        struct t2_cursor c = {
                .curkey = BUF_VAL(key),
                .scr    = BUF_VAL(scr),
                .tree   = t,
                .dir    = T2_MORE,
                .op     = &cop
        };
        keys = 0;
        prev_key = 0;
        t2_cursor_init(&c, &startkey);
        while (t2_cursor_next(&c) > 0) {
                        ;
        }
        ASSERT(keys == NOPS / 2);
        t2_cursor_fini(&c);
}

enum {
        WAL_WORKERS             =         16,
        WAL_LOG_SHIFT           =          0,
        WAL_AGE_LIMIT           =    BILLION,
        WAL_SYNC_AGE            =    BILLION,
        WAL_SYNC_NOB            = 1ull <<  9,
        WAL_LOG_SIZE            = 1ull << 14,
        WAL_RESERVE_QUANTUM     =         64,
        WAL_THRESHOLD_PAGED     =        512,
        WAL_THRESHOLD_PAGE      =        128,
        WAL_THRESHOLD_LOG_SYNCD =         64,
        WAL_THRESHOLD_LOG_SYNC  =         32,
        WAL_READY_LO            =          2,
        WAL_DIRECTIO            = HAS_O_DIRECT,
        WAL_CRC                 =       true
};

const double WAL_LOG_SLEEP = 1.0;

static uint64_t ut_wal_log_size = WAL_LOG_SIZE; /* Groups in the log, see ct(). */

static struct t2_te *wprep(int32_t flags) {
        struct t2_te *engine = wal_prep(logname, NR_BUFS, BUF_SIZE, flags, WAL_WORKERS, WAL_LOG_SHIFT, WAL_LOG_SLEEP, WAL_AGE_LIMIT, WAL_SYNC_AGE, WAL_SYNC_NOB, ut_wal_log_size, WAL_RESERVE_QUANTUM,
                                        WAL_THRESHOLD_PAGE, WAL_THRESHOLD_PAGED, WAL_THRESHOLD_LOG_SYNCD, WAL_THRESHOLD_LOG_SYNC, WAL_READY_LO, WAL_DIRECTIO, WAL_CRC);
        ASSERT(EISOK(engine));
        return engine;
}

static bool wal_ut_log_exists(void) {
        char name[256];
        snprintf(name, sizeof name, "%s.%04x", logname, 0);
        return access(name, F_OK) == 0;
}

static void wal_ut_empty(struct t2 *mod) { /* Pretend that everything logged is checkpointed. */
        struct wal_te *en = COF(mod->te, struct wal_te, base);
        wal_lock(en);
        ASSERT(en->cur == NULL && en->full_nr == 0 && en->inflight_nr == 0);
        en->max_paged = en->start = en->max_persistent;
        wal_snapshot(en);
        wal_snapshot(en);
        wal_snapshot(en);
        wal_unlock(en);
}

/* Few groups, one reserved at a time: the log is always almost full. */
static void wal_ut_small_log() {
        enum { NR = 10, LOG = 8, TX = LOG + 1 };
        struct t2_te   *te = wal_prep(logname, NR_BUFS, BUF_SIZE, FLAGS|MAKE, WAL_WORKERS, 0, 0.001, BILLION / 1000, BILLION / 1000,
                                      1, LOG, 1, WAL_THRESHOLD_PAGE, WAL_THRESHOLD_PAGED, WAL_THRESHOLD_LOG_SYNCD, WAL_THRESHOLD_LOG_SYNC,
                                      WAL_READY_LO, WAL_DIRECTIO, WAL_CRC);
        ASSERT(EISOK(te));
        struct t2      *mod = T2_INIT(ut_storage, te, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct t2_tx   *tx[TX];
        struct t2_tree *t;
        tx[0] = t2_tx_make(mod);
        t = WITH_TX(mod, tx[0], t2_tree_create(&ttype, tx[0]));
        ASSERT(EISOK(t));
        for (int64_t i = 0; i < NR; ++i) { /* The same leaf: other write-back queues stay empty. */
                int64_t key = 1;
                int64_t scr;
                int     result = WITH_TX(mod, tx[0], (i & 1) == 0 ? t2_insert_ptr(t, &key, &scr, SOF(key), &i, SOF(i), tx[0]) :
                                                                    t2_delete_ptr(t, &key, &scr, SOF(key), tx[0]));
                ASSERT(result == 0);
                int nr = 1;
                do { /* Reserve the rest. */
                        ASSERT(nr < TX);
                        tx[nr] = t2_tx_make(mod);
                        result = t2_tx_open(mod, tx[nr]);
                } while (++nr, result == 0);
                ASSERT(result == -EAGAIN);
                t2_tx_wait(mod, tx[0], true);
                for (int j = 1; j < nr; ++j) {
                        t2_tx_close(mod, tx[j]);
                        t2_tx_done(mod, tx[j]); /* Release the reservation. */
                }
        }
        t2_tx_done(mod, tx[0]);
        t2_tree_close(t);
        t2_fini(mod);
}

/* The size of a node, encoded in its address, must not get into the offsets of the later nodes. */
static void wal_ut_replay_alloc(void) {
        struct t2 *mod   = T2_INIT(ut_storage, wprep(FLAGS|MAKE|KEEP), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        int        shift = TADDR_MIN_SHIFT + 3;
        taddr_t    addr  = file_alloc(&file_storage.gen, shift, shift);
        int        fr    = frag(&file_storage, addr);
        uint64_t   end   = file_storage.frag_free[fr];
        ASSERT(EISOK(addr));
        NOFAIL(file_replay(&file_storage.gen, addr, T2_TXR_ALLOC));
        ASSERT(file_storage.frag_free[fr] == end);
        NOFAIL(ftruncate(file_storage.fd[fr], end + 3));
        t2_fini(mod);
        mod = T2_INIT_MAKE(ut_storage, wprep(FLAGS), HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
        ASSERT(file_storage.frag_free[fr] == end + (1 << TADDR_MIN_SHIFT));
        t2_fini(mod);
}

/* Only the compressed bytes of a group are written: the last one in a file is shorter than the buffer. */
static void wal_ut_short_group(void) {
        enum { RAW = SOF(struct wal_header) + SOF(struct wal_rec_header) };
        struct t2         *mod     = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct wal_te     *en      = COF(mod->te, struct wal_te, base);
        ZSTD_CCtx         *cctx    = ZSTD_createCCtx();
        uint8_t            raw[RAW] = {};
        void              *group   = SAFE_ALLOC(mem_alloc(BUF_SIZE));
        void              *scratch = SAFE_ALLOC(mem_alloc(BUF_SIZE));
        struct t2_ll_buf   accum   = {};
        struct wal_header *h       = group;
        int                nob;
        ASSERT(cctx != NULL && group != NULL && scratch != NULL);
        *(struct wal_rec_header *)(raw + SOF(*h)) = (struct wal_rec_header) {
                .head  = wal_head(FOOTER, BUF_SIZE - RAW),
                .magix = REC_MAGIX,
                .lsn   = 1
        };
        nob = wal_compress(cctx, group + SOF(*h), BUF_SIZE - SOF(*h), raw + SOF(*h), RAW - SOF(*h), 1);
        ASSERT(!ZSTD_isError(nob));
        nob += SOF(*h);
        *h = (struct wal_header) {
                .h    = { .head = wal_head(COMPRS, sizeof(struct hdata)), .magix = REC_MAGIX, .lsn = 1 },
                .data = { .start = 1, .end = 1, .nob = nob, .crc = crc32(crc32(0L, Z_NULL, 0), raw + SOF(*h), RAW - SOF(*h)) }
        };
        ll_buf_init(&accum);
        ASSERT(wal_buf_replay(en, group, scratch, BUF_SIZE, &accum) == 0);
        ASSERT(wal_buf_replay(en, group, scratch, nob, &accum) == 0);
        ASSERT(wal_buf_replay(en, group, scratch, nob - 1, &accum) == -EIO);
        ll_buf_fini(mod, &accum);
        ZSTD_freeCCtx(cctx);
        mem_free(scratch);
        mem_free(group);
        t2_fini(mod);
}

static struct t2 *wal_ut_public(int sh, int br, int bu, int buf_size, int log_nr, int log_size, int flags, int quantum) {
        return t2_init_with(0, &(struct t2_param) { .conf = { .storage = ut_storage, .hshift = HT_SHIFT, .cshift = CA_SHIFT,
                                                              .cache_shepherd_shift = sh, .cache_briard_shift = br, .cache_buhund_shift = bu,
                                                              .ttypes = ttypes, .ntypes = ntypes, .make = true },
                                                    .te_type = "wal", .wal_logname = logname, .wal_nr_bufs = 4, .wal_workers = 2,
                                                    .wal_log_nr = log_nr, .wal_buf_size = buf_size, .wal_log_size = log_size, .wal_flags = flags,
                                                    .wal_reserve_quantum = quantum ?: 1 });
}

/* t2_init() with the final parameters. */
static struct t2 *wal_ut_direct(int sh, int br, int bu, int buf_size, int log_shift, int log_size, int quantum) {
        struct t2_te *te  = wal_prep(logname, NR_BUFS, buf_size, FLAGS, WAL_WORKERS, log_shift, WAL_LOG_SLEEP, WAL_AGE_LIMIT, WAL_SYNC_AGE,
                                     WAL_SYNC_NOB, log_size, quantum, WAL_THRESHOLD_PAGE, WAL_THRESHOLD_PAGED, WAL_THRESHOLD_LOG_SYNCD,
                                     WAL_THRESHOLD_LOG_SYNC, WAL_READY_LO, WAL_DIRECTIO, WAL_CRC);
        struct t2    *mod = t2_init(&(struct t2_conf) { .storage = ut_storage, .te = te, .hshift = HT_SHIFT, .cshift = CA_SHIFT, .ishift = CA_SHIFT,
                                                        .cache_shepherd_shift = sh, .cache_briard_shift = br, .cache_buhund_shift = bu,
                                                        .ttypes = ttypes, .ntypes = ntypes });
        ASSERT(EISERR(mod));
        for (int i = 0; i < (1 << log_shift); ++i) {
                close(COF(te, struct wal_te, base)->fd[i]);
        }
        te->destroy(te);
        return mod;
}

static int64_t wal_ut_log_size(void) {
        char        name[256];
        struct stat st;
        snprintf(name, sizeof name, "%s.%04x", logname, 0);
        return stat(name, &st) == 0 ? st.st_size : 0;
}

static void wal_ut_parameters(void) {
        static const struct { int8_t sh, br, bu; bool ok; } shift[] = {
                { 0, 1, 1, false }, { 0, 0, 1, false }, { 0, 0, 0, true }, { 1, 2, 0, true }, { 2, 1, 3, false }, { 1, 1, 1, true }
        };
        static const struct { int buf_size, log_nr, log_size, flags, quantum; bool ok; } log[] = {
                {     SB_SIZE,   1, 128, 0,     0,  false },
                { 2 * SB_SIZE,   1, 128, 0,     0,  true  },
                { 3 * SB_SIZE,   1, 128, 0,     0,  false },
                { 2 * SB_SIZE, 256, 128, 0,     0,  false },
                { 2 * SB_SIZE, 128, 128, 0,     0,  true  },
                { 2 * SB_SIZE,   1, 128, FORCE, 0,  false },
                { 2 * SB_SIZE,   1, 128, STEAL, 0,  false },
                { 2 * SB_SIZE,   1, 128, MAKE,  0,  false },
                { 2 * SB_SIZE,   1, 128, KEEP,  0,  true  },
                { 2 * SB_SIZE,   1, 128, 0,     33, false },
                { 2 * SB_SIZE,   1, 128, 0,     32, true  }
        };
        struct t2 *mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE|KEEP), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t2_fini(mod);
        for (int i = 0; i < 2; ++i) { /* First check that nothing is deleted when the parameters are refused. */
                for (int j = 0; j < ARRAY_SIZE(shift) + ARRAY_SIZE(log); ++j) {
                        int  k  = j - ARRAY_SIZE(shift);
                        bool ok = k < 0 ? shift[j].ok : log[k].ok;
                        if (ok == (i == 0)) {
                                continue;
                        }
                        mod = k < 0 ? wal_ut_public(shift[j].sh, shift[j].br, shift[j].bu, BUF_SIZE, 1, 128, 0, 0) :
                                wal_ut_public(1, 1, 1, log[k].buf_size, log[k].log_nr, log[k].log_size, log[k].flags, log[k].quantum);
                        if (ok) {
                                ASSERT(EISOK(mod));
                                t2_fini(mod);
                        } else {
                                ASSERT(EISERR(mod) && ERRCODE(mod) == -EINVAL);
                                ASSERT(wal_ut_log_size() > 0);
                        }
                }
        }
        ASSERT(ERRCODE(wal_ut_direct(3, 1, 1, BUF_SIZE,    0, 128, 1))  == -EINVAL);
        ASSERT(ERRCODE(wal_ut_direct(3, 3, 1, BUF_SIZE,    0, 128, 1))  == -EINVAL);
        ASSERT(ERRCODE(wal_ut_direct(1, 1, 1, SB_SIZE,     0, 128, 1))  == -EINVAL);
        ASSERT(ERRCODE(wal_ut_direct(1, 1, 1, 2 * SB_SIZE, 3, 4, 1))    == -EINVAL);
        ASSERT(ERRCODE(wal_ut_direct(1, 1, 1, 2 * SB_SIZE, 0, 128, 33)) == -EINVAL);
        eclear();
        mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t2_fini(mod);
}

static int wal_ut_trees(struct t2 *mod) {
        int nr = 0;
        for (uint32_t id = SB_TREE_ID + 1; id < MAX_TREE_NR; ++id) {
                nr += seg_root_get(&mod->seg, id) != 0;
        }
        return nr;
}

/* A failed creation leaves nothing behind, and creation needs only one reservation. */
static void wal_ut_tree_create(void) {
        enum { LOG = 8, NR = 100, TX = LOG + 1 };
        struct t2_te   *te = wal_prep(logname, NR_BUFS, BUF_SIZE, FLAGS|MAKE, WAL_WORKERS, 0, 0.001, BILLION / 1000, BILLION / 1000,
                                      1, LOG, 1, WAL_THRESHOLD_PAGE, WAL_THRESHOLD_PAGED, WAL_THRESHOLD_LOG_SYNCD, WAL_THRESHOLD_LOG_SYNC,
                                      WAL_READY_LO, WAL_DIRECTIO, WAL_CRC);
        ASSERT(EISOK(te));
        struct t2      *mod = T2_INIT(ut_storage, te, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct t2_tx   *tx[TX];
        struct t2_tree *t;
        uint32_t        id;
        int             nr = 0;
        int             done = 0;
        int             result;
        do {
                ASSERT(nr < TX);
                tx[nr] = t2_tx_make(mod);
                result = t2_tx_open(mod, tx[nr]);
        } while (++nr, result == 0);
        ASSERT(result == -EAGAIN && nr > 1);
        t = t2_tree_create(&ttype, tx[0]);
        ASSERT(EISOK(t));
        id = t2_tree_id(t);
        ASSERT(tree_check(t) == 1);
        t2_tree_close(t);
        for (int i = 0; i < nr; ++i) {
                if (i != nr - 1) {
                        t2_tx_close(mod, tx[i]);
                }
                t2_tx_done(mod, tx[i]);
        }
        t2_fini(mod);
        mod   = T2_INIT_MAKE(ut_storage, wprep(FLAGS), HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
        t     = t2_tree_open(&ttype, id);
        ASSERT(EISOK(t) && tree_check(t) == 1 && wal_ut_trees(mod) == 1);
        t2_tree_close(t);
        tx[0] = t2_tx_make(mod);
        for (int i = 0; i < NR; ++i) {
                t = WITH_TX(mod, tx[0], FAIL_ALLOC(1 + i % 8, t2_tree_create(&ttype, tx[0])));
                ASSERT(EISOK(t) || ERRCODE(t) == -ENOMEM);
                if (EISOK(t)) {
                        ++done;
                        t2_tree_close(t);
                }
                ASSERT(wal_ut_trees(mod) == 1 + done);
        }
        ASSERT(0 < done && done < NR);
        t2_tx_done(mod, tx[0]);
        eclear();
        t2_fini(mod);
}

/* Buffered io: a shutdown does not wait until the log is old enough to be synced. */
static void wal_ut_buffered_fini(void) {
        for (int i = 0; i < 2; ++i) {
                struct t2_te   *te  = wal_prep(logname, NR_BUFS, BUF_SIZE, FLAGS|(i == 0 ? MAKE : 0), WAL_WORKERS, 0, WAL_LOG_SLEEP, WAL_AGE_LIMIT,
                                               1000000ull * BILLION, WAL_SYNC_NOB, WAL_LOG_SIZE, 1, WAL_THRESHOLD_PAGE, WAL_THRESHOLD_PAGED,
                                               WAL_THRESHOLD_LOG_SYNCD, WAL_THRESHOLD_LOG_SYNC, WAL_READY_LO, false, WAL_CRC);
                struct t2      *mod = T2_INIT_MAKE(ut_storage, te, HT_SHIFT, CA_SHIFT, ttypes, ntypes, i == 0);
                struct t2_tx   *tx  = t2_tx_make(mod);
                struct t2_tree *t   = i == 0 ? WITH_TX(mod, tx, t2_tree_create(&ttype, tx)) : t2_tree_open(&ttype, SB_TREE_ID + 1);
                uint64_t        key = 1;
                uint64_t        scr;
                ASSERT(EISOK(t));
                if (i == 0) {
                        t2_tx_wait(mod, tx, true);
                        ASSERT(WITH_TX(mod, tx, t2_insert_ptr(t, &key, &scr, SOF(key), &key, SOF(key), tx)) == 0);
                } else {
                        ASSERT(tree_check(t) == 2);
                }
                t2_tx_done(mod, tx);
                t2_tree_close(t);
                t2_fini(mod);
        }
}

enum { LAYOUT_FILES = 4 };

static struct t2 *wal_ut_layout_open(int log_shift, lsn_t log_size, int buf_size, bool make) {
        struct t2_te *te = wal_prep(logname, 4, buf_size, FLAGS|KEEP|(make ? MAKE : 0), WAL_WORKERS, log_shift, WAL_LOG_SLEEP, WAL_AGE_LIMIT,
                                    WAL_SYNC_AGE, WAL_SYNC_NOB, log_size, 1, WAL_THRESHOLD_PAGE, WAL_THRESHOLD_PAGED, WAL_THRESHOLD_LOG_SYNCD,
                                    WAL_THRESHOLD_LOG_SYNC, WAL_READY_LO, WAL_DIRECTIO, WAL_CRC);
        ASSERT(EISOK(te));
        return t2_init_with(0, &(struct t2_param) { .conf = { .storage = ut_storage, .te = te, .hshift = HT_SHIFT, .cshift = CA_SHIFT,
                                                              .ttypes = ttypes, .ntypes = ntypes, .make = make } });
}

static uint32_t wal_ut_layout_crc(void) {
        uint32_t crc = crc32(0L, Z_NULL, 0);
        void    *buf = SAFE_ALLOC(mem_alloc(BUF_SIZE));
        ASSERT(buf != NULL);
        for (int i = 0; i < LAYOUT_FILES; ++i) {
                char    name[256];
                int     fd;
                ssize_t nob;
                snprintf(name, sizeof name, "%s.%04x", logname, i);
                fd = open(name, O_RDONLY);
                ASSERT(fd >= 0);
                while ((nob = read(fd, buf, BUF_SIZE)) > 0) {
                        crc = crc32(crc, buf, nob);
                }
                ASSERT(nob == 0);
                close(fd);
        }
        mem_free(buf);
        return crc;
}

static void wal_ut_layout_refused(int log_shift, lsn_t log_size, int buf_size) {
        uint32_t   crc = wal_ut_layout_crc();
        struct t2 *mod = wal_ut_layout_open(log_shift, log_size, buf_size, false);
        ASSERT(EISERR(mod) && ERRCODE(mod) == -EINVAL);
        ASSERT(wal_ut_layout_crc() == crc);
        eclear();
}

static void wal_ut_layout_flip(off_t off) { /* The low bit of ->start. */
        char              name[256];
        int               fd;
        ssize_t           nob;
        struct wal_header h = {};
        snprintf(name, sizeof name, "%s.%04x", logname, 0);
        fd = open(name, O_RDWR);
        ASSERT(fd >= 0);
        nob = pread(fd, &h, sizeof h, off);
        ASSERT(nob == sizeof h && h.h.magix == REC_MAGIX);
        h.data.start ^= 1;
        nob = pwrite(fd, &h, sizeof h, off);
        ASSERT(nob == sizeof h);
        close(fd);
}

/* A log is opened only with its own database and with the parameters it was created with. */
static void wal_ut_layout(void) {
        enum { SHIFT = 2, LOG = 128, BUF = BUF_SIZE / 2 };
        const char     *saved = file_storage.filename;
        struct t2      *mod;
        struct t2_tx   *tx;
        struct t2_tree *t;
        uint32_t        id = 0;
        SASSERT(LAYOUT_FILES == 1 << SHIFT);
        mod = wal_ut_layout_open(SHIFT, LOG, BUF, true);
        ASSERT(EISOK(mod));
        tx = t2_tx_make(mod);
        for (int i = 0; i < 4; ++i) {
                /* The first iteration has files without groups, the last has a log that wrapped around. */
                for (int j = 0; j < (i == 3 ? 2 * LOG : i); ++j) {
                        t = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
                        ASSERT(EISOK(t));
                        t2_tx_wait(mod, tx, true);
                        id = t2_tree_id(t);
                        t2_tree_close(t);
                }
                t2_tx_done(mod, tx);
                t2_fini(mod);
                wal_ut_layout_refused(0,         LOG,     BUF);
                wal_ut_layout_refused(SHIFT - 1, LOG,     BUF);
                wal_ut_layout_refused(SHIFT + 1, LOG,     BUF);
                wal_ut_layout_refused(SHIFT,     LOG / 2, BUF);
                wal_ut_layout_refused(SHIFT,     LOG * 2, BUF);
                wal_ut_layout_refused(SHIFT,     LOG,     BUF / 2);
                wal_ut_layout_refused(SHIFT,     LOG,     BUF * 2);
                file_storage.filename = "./pages/wq";
                mod = T2_INIT(ut_storage, NULL, HT_SHIFT, CA_SHIFT, ttypes, ntypes);
                t2_fini(mod);
                wal_ut_layout_refused(SHIFT, LOG, BUF);
                file_storage.filename = saved;
                for (int j = 0; j < 2; ++j) { /* The header at offset 0 and the snapshot. */
                        wal_ut_layout_flip(j * LOG / LAYOUT_FILES * BUF);
                        mod = wal_ut_layout_open(SHIFT, LOG, BUF, false);
                        ASSERT(EISERR(mod) && ERRCODE(mod) == -EIO);
                        wal_ut_layout_flip(j * LOG / LAYOUT_FILES * BUF);
                }
                eclear();
                mod = wal_ut_layout_open(SHIFT, LOG, BUF, false);
                ASSERT(EISOK(mod));
                tx = t2_tx_make(mod);
        }
        t = t2_tree_open(&ttype, id);
        ASSERT(EISOK(t) && tree_check(t) == 1);
        t2_tree_close(t);
        t2_tx_done(mod, tx);
        t2_fini(mod);
        for (int i = 0; i < 2 * LAYOUT_FILES; ++i) {
                char name[256];
                snprintf(name, sizeof name, "%s.%04x", logname, i);
                unlink(name);
        }
}

/* Opens and closes with different states of the log. */
static void wal_open_ut() {
        struct t2_te *te;
        struct t2    *mod;
        if (!usuite("wal-open"))
                return;
        utest("failed-open");
        mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE|KEEP), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t2_fini(mod);
        ASSERT(wal_ut_log_exists());
        te = wprep(FLAGS);
        mod = t2_init_with(0, &(struct t2_param) { .conf = { .storage = ut_storage, .te = te, .hshift = HT_SHIFT, .cshift = CA_SHIFT,
                                                             .ttypes = (struct t2_tree_type *[]) { NULL }, /* Refused. */
                                                             .ntypes = (struct t2_node_type *[]) { NULL } } });
        ASSERT(EISERR(mod));
        ASSERT(wal_ut_log_exists());
        utest("empty-interval");
        for (int i = 0; i < 3; ++i) {
                mod = T2_INIT_MAKE(ut_storage, wprep(FLAGS|KEEP), HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
                wal_ut_empty(mod);
                t2_fini(mod);
        }
        utest("public-make");
        mod = t2_init_with(0, &(struct t2_param) { .conf = { .storage = ut_storage, .hshift = HT_SHIFT, .cshift = CA_SHIFT,
                                                             .ttypes = ttypes, .ntypes = ntypes, .make = true },
                                                   .te_type = "wal", .wal_logname = logname, .wal_nr_bufs = 4, .wal_workers = 2,
                                                   .wal_log_nr = 1, .wal_buf_size = BUF_SIZE });
        ASSERT(EISOK(mod));
        t2_fini(mod);
        ASSERT(!wal_ut_log_exists());
        mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE|KEEP), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t2_fini(mod);
        utest("parameters");
        wal_ut_parameters();
        utest("small-cache");
        for (int shift = 8; shift < 12; ++shift) {
                mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, shift, ttypes, ntypes);
                t2_fini(mod);
        }
        utest("small-log");
        wal_ut_small_log();
        utest("tree-create");
        wal_ut_tree_create();
        utest("buffered-fini");
        wal_ut_buffered_fini();
        utest("layout");
        wal_ut_layout();
        utest("short-group");
        wal_ut_short_group();
        utest("replay-alloc");
        wal_ut_replay_alloc();
        utest("no-groups");
        for (int i = 0; i < 2; ++i) {
                struct t2_tx   *tx;
                struct t2_tree *t;
                char            name[256];
                int             fd;
                snprintf(name, sizeof name, "%s.%04x", logname, 0);
                fd = open(name, O_RDWR|O_CREAT, S_IRUSR|S_IWUSR);
                ASSERT(fd >= 0);
                NOFAIL(ftruncate(fd, 0));
                NOFAIL(ftruncate(fd, 4 * BUF_SIZE));
                close(fd);
                mod = T2_INIT_MAKE(ut_storage, wprep(FLAGS|KEEP), HT_SHIFT, CA_SHIFT, ttypes, ntypes, false);
                tx  = t2_tx_make(mod);
                t   = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
                ASSERT(EISOK(t));
                t2_tree_close(t);
                t2_tx_done(mod, tx);
                t2_fini(mod);
        }
        utestdone();
}

static void wal_ut() {
        struct t2 *mod;
        struct t2_tx *tx;
        struct t2_tree *t;
        int result;
        if (!usuite("wal"))
                return;
        /* Re-assign it in case file_storage.filename points to a device, that cannot be truncated. */
        file_storage.filename = "./pages/wp";
        utest("init");
        mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        t2_fini(mod);
        utest("tree-create");
        mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        tx = t2_tx_make(mod);
        ASSERT(EISOK(tx));
        result = t2_tx_open(mod, tx);
        ASSERT(result == 0 || EOOM(result));
        t = t2_tree_create(&ttype, tx);
        ASSERT(EISOK(t));
        t2_tx_close(mod, tx);
        t2_tree_close(t);
        t2_tx_done(mod, tx);
        t2_fini(mod);
        utestdone();
        return; /* TODO: Restore. */
}

static struct t2_te *data_ut_te(bool make) {
        return wprep(FLAGS | (make ? MAKE : 0));
}

static void data_tx_ut() {
        if (!usuite("data-tx")) {
                return;
        }
        data_ut_with(&data_ut_te, false);
        data_ut_with(&data_ut_te, true);
}

static void ut_with_tx(void (*ut)(struct t2 *, struct t2_tx *), const char *label) {
        if (!usuite(label))
                return;
        utest("init");
        struct t2 *mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct t2_tx *tx = t2_tx_make(mod);
        (*ut)(mod, tx);
        utest("fini");
        t2_tx_done(mod, tx);
        t2_fini(mod);
        utestdone();
}

enum ct_mode {
        FIXED,
        GROWING,
        CHECK
};

struct seg_state {
        enum ct_mode         mode;
        struct t2_tree      *tree;
        struct t2           *mod;
        struct file_storage *file;
        int                  iter;
        int                  nr_threads;
        uint64_t            *idx;
        uint64_t            *lo;
        int                  sleep_min;
        int                  sleep_max;
        uint64_t             nr_ops;
        _Atomic(int32_t)     initialised;
        bool                 shutdown;
};

static struct seg_state cseg = {};

struct ct_val {
        uint64_t h;
        int32_t  nr;
        char     load[6000]; /* Some of the values are external, see ct_val_nr(). */
};

struct ct_key {
        uint64_t h;
        uint64_t idx;
        uint16_t tno;
        int8_t   nr;
        char     load[7];
};

static int32_t ct_val_nr(uint64_t h) {
        int rate = cseg.mode == CHECK ? 1 << 12 : 1 << 4; /* The emulated storage is slow with many large nodes. */
        return h % rate != 0 ? h % 7 : (h >> 8) % SOF(((struct ct_val *)NULL)->load);
}

static void makerec(uint64_t threadno, uint64_t idx, struct ct_key *key, int *ksize, struct ct_val *val, int *vlen) {
        memset(key, 0, sizeof *key);
        key->tno = htobe16(threadno);
        key->idx = htobe64(idx);
        key->h   = ht_hash64(6 + threadno + (idx << 17));
        key->nr  = idx % SOF(key->load);
        val->h   = key->h;
        val->nr  = ct_val_nr(val->h);
        memset(val->load, (uint8_t)(val->h >> 24), val->nr);
        *vlen = offsetof(struct ct_val, load[val->nr]);
        *ksize = offsetof(struct ct_key, load[key->nr]);
}

static bool checkrec(struct ct_key *key, struct ct_val *val) {
        uint64_t idx = be64toh(key->idx);
        return  key->h == ht_hash64(6 + be16toh(key->tno) + (idx << 17)) &&
                val->h == key->h &&
                key->nr == (int8_t)(idx    % SOF(key->load)) &&
                val->nr == ct_val_nr(val->h) && FORALL(i, val->nr, (uint8_t)val->load[i] == (uint8_t)(val->h >> 24));
}

/* Assertion checked in an optimised build. */
#define CT_ASSERT(x) ({                         \
        if (UNLIKELY(!(x))) {                   \
                IMMANENTISE(#x);                \
        }                                       \
})

static _Atomic(int32_t) failed;

static void *ct_scan(void *arg) {
        int               tno = (long)arg;
        struct t2_tree   *t   = cseg.tree;
        bool              got = false;
        bool              ok;
        uint64_t          idx = cseg.lo[tno]; /* Records below the last check's lower bound are gone for good. */
        uint64_t          lo = cseg.lo[tno];
        uint64_t          half;
        int               result;
        struct ct_key     key;
        struct ct_key     scr;
        struct ct_val     val;
        int               klen;
        int               vlen;
        t2_thread_register(t->ttype->mod, "scan");
        ASSERT(cseg.iter != 0);
        while (true) {
                makerec(tno, idx, &key, &klen, &val, &vlen);
                result = t2_lookup_ptr(t, &key, &scr, klen, &val, sizeof val);
                if (result == -ENOENT) {
                        if (got) {
                                break;
                        }
                } else if (result == 0) {
                        if (!checkrec(&key, &val)) {
                                printf("    .... Thread %3i corrupt record: %i.\n", tno, result);
                                exit(1);
                        } else if (!got) {
                                lo = idx;
                        }
                        got = true;
                } else  {
                        printf("    .... Thread %3i scan error: %i.\n", tno, result);
                        exit(1);
                }
                ++idx;
        }
        half = idx >> 1;
        ok = cseg.mode == FIXED ? (idx - lo == cseg.nr_ops || idx - lo == cseg.nr_ops + 1) :
                                  (lo == half || lo == half + (idx & 1));
        printf("    .... Thread %3i found: %10"PRIu64" .. %10"PRIu64": %s\n", tno, lo, idx, ok ? "correct" : "wrong");
        cseg.idx[tno] = idx;
        cseg.lo[tno] = lo;
        if (!ok) {
                ++failed;
        }
        t2_thread_degister(t->ttype->mod);
        return NULL;
}

static bool todelete(uint64_t idx) {
        return  ((cseg.mode == GROWING || cseg.mode == CHECK) && !(idx & 1)) ||
                (cseg.mode == FIXED && idx >= cseg.nr_ops);
}

static uint64_t victim(uint64_t idx) {
        return cseg.mode == FIXED ? idx - cseg.nr_ops : (idx >> 1);
}

static void *busy(void *arg) {
        int             tno = (long)arg;
        struct t2_tree *t   = cseg.tree;
        struct t2_tx   *tx;
        int             result;
        uint64_t        idx = cseg.idx[tno];
        struct ct_key   key;
        struct ct_key   kcopy;
        struct ct_val   val;
        struct ct_val   vcopy;
        int             klen;
        int             vlen;
        t2_thread_register(t->ttype->mod, "busy");
        tx = t2_tx_make(t->ttype->mod);
        ASSERT(EISOK(tx));
        if (idx > 0 && todelete(idx - 1)) {
                makerec(tno, victim(idx - 1), &key, &klen, &val, &vlen);
                WITH_TX(t->ttype->mod, tx, t2_delete_ptr(t, &key, &kcopy, klen, tx));
        }
        while (!cseg.shutdown) {
                if (cseg.mode == CHECK && idx == cseg.nr_ops) {
                        break;
                }
                makerec(tno, idx, &key, &klen, &val, &vlen);
                result = WITH_TX(t->ttype->mod, tx, t2_insert_ptr(t, &key, &kcopy, klen, &val, vlen, tx));
                CT_ASSERT(result == 0);
                if (cseg.mode == CHECK) {
                        makerec(tno, idx, &key, &klen, &val, &vlen);
                        result = t2_lookup_ptr(t, &key, &kcopy, klen, &vcopy, sizeof vcopy);
                        CT_ASSERT(result == 0 || result == -ENAMETOOLONG);
                }
                if (todelete(idx)) {
                        makerec(tno, victim(idx), &key, &klen, &val, &vlen);
                        result = WITH_TX(t->ttype->mod, tx, t2_delete_ptr(t, &key, &kcopy, klen, tx));
                        CT_ASSERT(result == 0 || (result == -ENOENT && idx == cseg.idx[tno]));
                }
                if (cseg.mode == FIXED && cseg.iter == 0 && idx == cseg.nr_ops - 1) {
                        t2_tx_wait(cseg.mod, tx, false);
                        printf("    .... Thread %3i synched at %"PRId64".\n", tno, ((struct wal_tx *)tx)->id);
                        cseg.initialised++;
                }
                ++idx;
        }
        t2_tx_done(t->ttype->mod, tx);
        t2_thread_degister(t->ttype->mod);
        return NULL;
}

static void mt_check_ut() {
        enum { CT_SHIFT = 24 };
        uint64_t      idx[9 * THREADS] = {};
        uint64_t      lo [9 * THREADS] = {};
        pthread_t     tid[ARRAY_SIZE(idx)];
        struct t2_tx *tx = NULL;
        if (!usuite("mt-check"))
                return;
        utest("init");
        struct t2 *mod  = T2_INIT(ut_storage, NULL, CT_SHIFT, CT_SHIFT, ttypes, ntypes);
        cseg.nr_threads = ARRAY_SIZE(idx);
        cseg.idx        = idx;
        cseg.lo         = lo;
        cseg.nr_ops     = OPS;
        cseg.tree       = WITH_TX(mod, tx, t2_tree_create(&ttype, tx));
        cseg.mode       = CHECK;
        ASSERT(EISOK(cseg.tree));
        utest("check");
        for (int i = 0; i < ARRAY_SIZE(idx); ++i) {
                NOFAIL(pthread_create(&tid[i], NULL, &busy, (void *)(long)i));
        }
        for (int i = 0; i < ARRAY_SIZE(idx); ++i) {
                NOFAIL(pthread_join(tid[i], NULL));
        }
        utest("fini");
        t2_fini(mod);
        utestdone();
}

#include <sys/types.h>
#include <sys/wait.h>

static void seg_save() {
        uint64_t lo  = MAX_LSN;
        FILE    *seg = fopen("ct.seg", "w");
        ASSERT(seg != NULL);
        for (int i = 0; i < cseg.nr_threads; ++i) {
                lo = min_64(lo, cseg.lo[i]);
        }
        fprintf(seg, "%"PRId64, lo);
        fflush(seg);
        fclose(seg);
}

static void seg_load() {
        uint64_t lo;
        FILE    *seg = fopen("ct.seg", "r");
        int      nr;
        ASSERT(seg != NULL);
        nr = fscanf(seg, "%"PRId64, &lo);
        ASSERT(nr == 1);
        for (int i = 0; i < cseg.nr_threads; ++i) {
                cseg.lo[i] = lo;
        }
        fclose(seg);
}

#if COVERAGE
void __gcov_dump(void);

static void coverage_dump() {
        __gcov_dump(); /* Counters are lost on SIGKILL, write them out. */
}

static void coverage_exit(int signo) {
        coverage_dump();
        _exit(128 + signo);
}

static void coverage_init() {
        signal(SIGINT,  &coverage_exit);
        signal(SIGTERM, &coverage_exit);
}
#else
static void coverage_dump() {
}

static void coverage_init() {
}
#endif

static void ct(int argc, char **argv) {
        /*
         * ui cf$NR c $NR_THREADS $SLEEP_MIN $SLEEP_MAX
         * ui cf$NR i $NR_THREADS $SLEEP_MIN $SLEEP_MAX
         * ui cg    c $NR_THREADS $SLEEP_MIN $SLEEP_MAX
         * ui cg    i $NR_THREADS $SLEEP_MIN $SLEEP_MAX
         *
         * The cache (CT_CACHE_SHIFT, in nodes) and the log (CT_LOG_SHIFT, in groups) are small, so that write-back
         * advances the start of the log and recovery depends on the pages written before it, not only on the log;
         * the environment variables of the same names override them. A recovery dirties every node it replays, so
         * an iteration must be long enough for write-back to catch up, or the start of the log barely moves: with
         * UT_CACHED, for example, "ui cf20000 i 8 10 30".
         */
        enum { CT_SHIFT = 24, CT_CACHE_SHIFT = 16, CT_LOG_SHIFT = 10 };
        int cshift = getenv("CT_CACHE_SHIFT") != NULL ? atoi(getenv("CT_CACHE_SHIFT")) : CT_CACHE_SHIFT;
        ut_wal_log_size = 1ull << (getenv("CT_LOG_SHIFT") != NULL ? atoi(getenv("CT_LOG_SHIFT")) : CT_LOG_SHIFT);
        ASSERT(argc > 5);
        ut_storage = &disorder_storage.gen;
        ASSERT(ut_storage == &file_storage.gen ||
               (ut_storage == &disorder_storage.gen &&
                (disorder_storage.substrate == &file_storage.gen ||
                 (disorder_storage.substrate == &cached_storage.gen && cached_storage.substrate == &file_storage.gen))));
        cseg.mode = argv[1][1] == 'f' ? FIXED : GROWING;
        cseg.iter = argv[2][0] == 'c'; /* Skip iteration 0, when 'c'ontinuing. */
        cseg.nr_threads = atoi(argv[3]);
        cseg.sleep_min = atoi(argv[4]);
        cseg.sleep_max = atoi(argv[5]);
        cseg.nr_ops = cseg.mode == FIXED ? atol(&argv[1][2]) : 0;
        ASSERT(cseg.sleep_min < cseg.sleep_max);
        bool crash = argv[1][0] == 'c'; /* Crash or repeat? */
        uint64_t idx[cseg.nr_threads];
        uint64_t lo [cseg.nr_threads];
        memset(idx, 0, sizeof idx);
        memset(lo , 0, sizeof lo);
        cseg.idx = idx;
        cseg.lo  = lo;
        coverage_init();
        while (true) {
                pid_t child = crash ? fork() : 0;
                int   status;
                while (child == 0) {
                        pthread_t       tid[cseg.nr_threads + 1];
                        struct t2      *mod;
                        struct t2_tree *t;
                        int32_t         flags = FLAGS;
                        int             sec;
                        srand(time(NULL) ^ getpid());
                        printf("    Iteration %5i.\n", cseg.iter);
                        if (cseg.iter == 0) {
                                flags |= MAKE;
                        }
                        cseg.shutdown = false;
                        mod = T2_INIT_MAKE(ut_storage, wprep(flags), CT_SHIFT, cshift, ttypes, ntypes, cseg.iter == 0);
                        if (cseg.iter == 0) {
                                struct t2_tx *tx = t2_tx_make(mod);
                                ASSERT(EISOK(tx));
                                int result = t2_tx_open(mod, tx);
                                ASSERT(result == 0 || EOOM(result));
                                t = t2_tree_create(&ttype, tx);
                                ASSERT(t->id == 1);
                                t2_tx_close(mod, tx);
                                t2_tx_done(mod, tx);
                        } else {
                                t = t2_tree_open(&ttype, 1);
                                if (cseg.iter > 1) {
                                        seg_load();
                                }
                        }
                        ASSERT(EISOK(t));
                        cseg.mod  = mod;
                        cseg.tree = t;
                        cseg.file = &file_storage;
                        cseg.initialised = 0;
                        if (cseg.iter != 0) {
                                printf("    .... Checking from %10"PRId64".\n", cseg.lo[0]);
                                failed = 0;
                                for (int i = 0; i < cseg.nr_threads; ++i) {
                                        NOFAIL(pthread_create(&tid[i], NULL, &ct_scan, (void *)(long)i));
                                }
                                for (int i = 0; i < cseg.nr_threads; ++i) {
                                        NOFAIL(pthread_join(tid[i], NULL));
                                }
#if COUNTERS
                                printf("    .... Stale hints: %"PRId64".\n", GVAL(hint_stale)); /* Folded by ct_scan(). */
#endif
                                if (failed > 0) {
                                        puts("Scan failed.");
                                        debugger_attach();
                                        exit(1);
                                }
                                if (DEBUG) {
                                        int64_t found = 1; /* The empty record that t2_tree_create() inserts. */
                                        int64_t nr    = tree_check(t);
                                        for (int i = 0; i < cseg.nr_threads; ++i) {
                                                found += cseg.idx[i] - cseg.lo[i];
                                        }
                                        printf("    .... Tree check: %10"PRId64" records, scans: %10"PRId64": %s\n", nr, found, nr == found ? "correct" : "wrong");
                                        if (nr != found) {
                                                debugger_attach();
                                                exit(1);
                                        }
                                }
                                seg_save();
                        }
                        puts("    .... Inserting.");
                        for (int i = 0; i < cseg.nr_threads; ++i) {
                                NOFAIL(pthread_create(&tid[i], NULL, &busy, (void *)(long)i));
                        }
                        do {
                                sec = cseg.sleep_min + rand() % (cseg.sleep_max - cseg.sleep_min);
                                printf("    .... Sleeping for %2i.\n", sec);
                                sleep(sec);
                        } while (cseg.iter == 0 && cseg.mode == FIXED && cseg.initialised < cseg.nr_threads);
                        if (debugger_attached > 0) {
                                wait_forever();
                        } else if (crash) {
                                puts("    .... Crashing.");
                                coverage_dump();
                                kill(getpid(), SIGKILL);
                        } else {
                                cseg.shutdown = true;
                                for (int i = 0; i < cseg.nr_threads; ++i) {
                                        NOFAIL(pthread_join(tid[i], NULL));
                                }
                        }
                        t2_fini(mod);
                        ++ cseg.iter;
                }
                ASSERT(child > 0); /* Parent. */
                pid_t deceased = wait(&status);
                ASSERT(deceased == child);
                puts("    .... Child terminated.");
                if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGKILL) {
                        printf("    .... Child wasn't aborted properly: %o.\n", status);
                        break;
                }
                ++ cseg.iter;
        }
}

/*
 * Delete patterns: a black-box test.
 *
 * Empty whole subtrees through ordinary deletes, in different orders, sequentially and concurrently, with a cache that
 * holds the whole tree and with one much smaller than the tree, and check through the public interface only that:
 *
 *     - every delete returns 0 for a present key and -ENOENT for an absent one;
 *     - every present key is found by a lookup, and no deleted key is;
 *     - cursor scans in both directions return exactly the present keys, in order;
 *     - no operation stalls (DP_STALL seconds without progress fail the test).
 *
 * Keys are 8-byte big-endian integers, so that key order is numeric order and deletes can target contiguous ranges.
 */
enum {
        DP_N       = 20000, /* Keys without cache pressure. */
        DP_N_PRESS = 8000,  /* Keys under cache pressure: slow, run fewer patterns. */
        DP_THREADS = 8,
        DP_STALL   = 60,
        DP_BLOCK   = 1000,
        DP_CHECKS  = 4
};

static struct {
        struct t2         *mod;
        struct t2_tree    *t;
        uint8_t           *present;
        uint64_t           n;
        _Atomic(uint64_t)  progress;
        volatile bool      done;
        const char        *what;
        uint64_t           scan_prev;
        int64_t            scan_nr;
        bool               scan_first;
} dp;

static uint64_t dp_be(uint64_t i) {
        return __builtin_bswap64(i);
}

static int dp_op(uint64_t i, int op, struct t2_tx *tx) { /* op: 0 lookup, 1 insert, 2 delete. */
        uint64_t key  = dp_be(i);
        uint64_t val  = i;
        uint64_t kscr;
        uint64_t vbuf = 0;
        struct t2_buf keyb = BUF_VAL(key);
        struct t2_buf valb = op == 0 ? BUF_VAL(vbuf) : BUF_VAL(val);
        struct t2_buf copy = BUF_VAL(kscr);
        struct t2_rec r = { .key = &keyb, .val = &valb, .scr = &copy };
        int result = op == 0 ? t2_lookup(dp.t, &r) :
                     op == 1 ? WITH_TX(dp.mod, tx, t2_insert(dp.t, &r, tx)) :
                               WITH_TX(dp.mod, tx, t2_delete(dp.t, &r, tx));
        ++dp.progress;
        if (op == 0 && result == 0 && vbuf != i) {
                printf("delete-pattern %s: lookup of %"PRIu64" returned value %"PRIu64".\n", dp.what, i, vbuf);
                IMMANENTISE("delete-pattern failed.");
        }
        return result;
}

static void dp_delete(uint64_t i, struct t2_tx *tx) {
        int result = dp_op(i, 2, tx);
        int expect = dp.present[i] ? 0 : -ENOENT;
        if (result != expect) {
                printf("delete-pattern %s: delete of %"PRIu64" returned %i, expected %i.\n", dp.what, i, result, expect);
                IMMANENTISE("delete-pattern failed.");
        }
        dp.present[i] = 0;
}

static int dp_scan_next(struct t2_cursor *c, const struct t2_rec *rec, int32_t round, int32_t idx) {
        uint64_t k;
        ASSERT(round == 0); /* dp_check() runs after the workers are joined. */
        if (rec->key->len == 0) { /* The sentinel inserted by t2_tree_create(). */
                ++dp.progress;
                return +1;
        } else if (rec->key->len != SOF(k)) {
                printf("delete-pattern %s: scan returned a key of %i bytes.\n", dp.what, rec->key->len);
                IMMANENTISE("delete-pattern failed.");
        }
        memcpy(&k, rec->key->addr, SOF(k));
        k = dp_be(k);
        if (k >= dp.n || !dp.present[k] || (!dp.scan_first && (c->dir == T2_MORE ? k <= dp.scan_prev : k >= dp.scan_prev))) {
                printf("delete-pattern %s: scan %s returned %"PRIu64" (present %i) after %"PRIu64".\n",
                       dp.what, c->dir == T2_MORE ? "up" : "down", k, k < dp.n ? dp.present[k] : -1, dp.scan_prev);
                IMMANENTISE("delete-pattern failed.");
        }
        dp.scan_prev  = k;
        dp.scan_first = false;
        ++dp.scan_nr;
        ++dp.progress;
        return +1;
}

static void dp_scan(enum t2_dir dir, int64_t expect) {
        uint64_t key  = dir == T2_MORE ? 0 : ~0ull;
        uint64_t kbuf = 0;
        uint64_t scr  = 0;
        struct t2_buf start = BUF_VAL(key);
        struct t2_cursor_op op = { .next = &dp_scan_next };
        struct t2_cursor c = {
                .dir    = dir,
                .curkey = BUF_VAL(kbuf),
                .scr    = BUF_VAL(scr),
                .tree   = dp.t,
                .op     = &op,
                .maxlen = SOF(kbuf)
        };
        int result;
        dp.scan_nr    = 0;
        dp.scan_first = true;
        t2_cursor_init(&c, &start);
        while ((result = t2_cursor_next(&c)) > 0) {
                ;
        }
        t2_cursor_fini(&c);
        if (result != 0 || dp.scan_nr != expect) {
                printf("delete-pattern %s: scan %s returned %i after %"PRId64" keys, expected %"PRId64".\n",
                       dp.what, dir == T2_MORE ? "up" : "down", result, dp.scan_nr, expect);
                IMMANENTISE("delete-pattern failed.");
        }
}

static void dp_check(void) {
        int64_t nr = 0;
        for (uint64_t i = 0; i < dp.n; ++i) {
                int result = dp_op(i, 0, NULL);
                if (result != (dp.present[i] ? 0 : -ENOENT)) {
                        printf("delete-pattern %s: lookup of %"PRIu64" returned %i, present %i.\n", dp.what, i, result, dp.present[i]);
                        IMMANENTISE("delete-pattern failed.");
                }
                nr += dp.present[i];
        }
        dp_scan(T2_MORE, nr);
        dp_scan(T2_LESS, nr);
}

static void *dp_watchdog(void *arg) {
        uint64_t last  = ~0ull;
        int      still = 0;
        while (!dp.done) {
                uint64_t cur = dp.progress;
                sleep(1);
                still = cur == last ? still + 1 : 0;
                last  = cur;
                if (still >= DP_STALL && !dp.done) {
                        printf("delete-pattern %s: no progress for %i seconds.\n", dp.what, still);
                        IMMANENTISE("delete-pattern failed.");
                }
        }
        return NULL;
}

static void dp_populate(struct t2_tx *tx) {
        uint64_t *order = mem_alloc(dp.n * SOF(order[0]));
        ASSERT(order != NULL);
        dp.t = WITH_TX(dp.mod, tx, t2_tree_create(&ttype, tx));
        ASSERT(EISOK(dp.t));
        for (uint64_t i = 0; i < dp.n; ++i) {
                order[i] = i;
        }
        for (uint64_t i = dp.n - 1; i > 0; --i) { /* Random insertion order, for varied splits. */
                uint64_t j = rand() % (i + 1);
                uint64_t x = order[i];
                order[i] = order[j];
                order[j] = x;
        }
        for (uint64_t i = 0; i < dp.n; ++i) {
                UT_NOFAIL(dp_op(order[i], 1, tx));
                dp.present[order[i]] = 1;
        }
        mem_free(order);
}

enum dp_pattern { DP_UP, DP_DOWN, DP_RANDOM, DP_MIDDLE, DP_ALTERNATE, DP_BLOCKS, DP_PATTERN_NR };

static const char *dp_name[] = { "ascending", "descending", "random", "middle", "alternate", "blocks" };

static void dp_sequential(enum dp_pattern pat, struct t2_tx *tx) {
        uint64_t *order = mem_alloc(dp.n * SOF(order[0]));
        uint64_t  n     = 0;
        ASSERT(order != NULL);
        switch (pat) {
        case DP_UP:
                for (uint64_t i = 0; i < dp.n; ++i) order[n++] = i;
                break;
        case DP_DOWN:
                for (uint64_t i = dp.n; i > 0; --i) order[n++] = i - 1;
                break;
        case DP_RANDOM:
                for (uint64_t i = 0; i < dp.n; ++i) order[n++] = i;
                for (uint64_t i = dp.n - 1; i > 0; --i) {
                        uint64_t j = rand() % (i + 1);
                        uint64_t x = order[i];
                        order[i] = order[j];
                        order[j] = x;
                }
                break;
        case DP_MIDDLE: /* The middle half ascending, then the rest descending. */
                for (uint64_t i = dp.n / 4; i < 3 * dp.n / 4; ++i) order[n++] = i;
                for (uint64_t i = dp.n; i > 0; --i) if (i - 1 < dp.n / 4 || i - 1 >= 3 * dp.n / 4) order[n++] = i - 1;
                break;
        case DP_ALTERNATE: /* Even keys, then odd keys. */
                for (uint64_t i = 0; i < dp.n; i += 2) order[n++] = i;
                for (uint64_t i = 1; i < dp.n; i += 2) order[n++] = i;
                break;
        case DP_BLOCKS: /* Alternate blocks, then the rest. */
                for (uint64_t i = 0; i < dp.n; ++i) if ((i / DP_BLOCK) % 2 == 0) order[n++] = i;
                for (uint64_t i = 0; i < dp.n; ++i) if ((i / DP_BLOCK) % 2 == 1) order[n++] = i;
                break;
        default:
                IMMANENTISE("delete-pattern failed.");
        }
        ASSERT(n == dp.n);
        for (uint64_t i = 0; i < dp.n; ++i) {
                dp_delete(order[i], tx);
                if ((i + 1) % (dp.n / DP_CHECKS) == 0) {
                        dp_check();
                }
        }
        mem_free(order);
}

static _Atomic(int) dp_mt_mode;

static void *dp_mt_worker(void *arg) {
        int           idx = (long)arg;
        struct t2_tx *tx  = t2_tx_make(dp.mod);
        uint64_t      lo  = idx * (dp.n / DP_THREADS);
        uint64_t      hi  = idx == DP_THREADS - 1 ? dp.n : lo + dp.n / DP_THREADS;
        t2_thread_register(dp.mod, "dp-mt-worker");
        if (dp_mt_mode == 0) { /* Contiguous slices, alternating directions. */
                for (uint64_t i = lo; i < hi; ++i) {
                        dp_delete(idx % 2 == 0 ? i : hi - 1 - (i - lo), tx);
                }
        } else { /* Interleaved keys. */
                for (uint64_t i = idx; i < dp.n; i += DP_THREADS) {
                        dp_delete(i, tx);
                }
        }
        t2_tx_done(dp.mod, tx);
        t2_thread_degister(dp.mod);
        return NULL;
}

static void delete_pattern_with(int cshift, uint64_t n, bool all, const char *label) {
        pthread_t     watchdog;
        pthread_t     tid[DP_THREADS];
        struct t2_tx *tx;
        char          what[64];
        if (!usuite(label))
                return;
        utest("init");
        dp.mod     = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, cshift, ttypes, ntypes);
        dp.n       = n;
        dp.present = mem_alloc(dp.n);
        ASSERT(dp.present != NULL);
        dp.done    = false;
        dp.what    = label;
        tx = t2_tx_make(dp.mod);
        NOFAIL(pthread_create(&watchdog, NULL, &dp_watchdog, NULL));
        for (int pat = 0; pat < DP_PATTERN_NR; ++pat) {
                if (!all && pat != DP_RANDOM && pat != DP_MIDDLE) {
                        continue;
                }
                snprintf(what, sizeof what, "%s/%s", label, dp_name[pat]);
                dp.what = what;
                utest(dp_name[pat]);
                dp_populate(tx);
                dp_check();
                dp_sequential(pat, tx);
        }
        for (int mode = all ? 0 : 1; mode < 2; ++mode) {
                snprintf(what, sizeof what, "%s/mt-%s", label, mode == 0 ? "slices" : "interleaved");
                dp.what = what;
                utest(mode == 0 ? "mt-slices" : "mt-interleaved");
                dp_populate(tx);
                dp_mt_mode = mode;
                for (long i = 0; i < DP_THREADS; ++i) {
                        NOFAIL(pthread_create(&tid[i], NULL, &dp_mt_worker, (void *)i));
                }
                for (int i = 0; i < DP_THREADS; ++i) {
                        NOFAIL(pthread_join(tid[i], NULL));
                }
                dp_check();
        }
        dp.done = true;
        NOFAIL(pthread_join(watchdog, NULL));
        utest("fini");
        t2_tx_done(dp.mod, tx);
        t2_fini(dp.mod);
        mem_free(dp.present);
        utestdone();
}

static void delete_pattern_ut() {
        delete_pattern_with(CA_SHIFT, DP_N, true, "delete-pattern");
        if (getenv("UT_PRESSURE") != NULL) {
                /*
                 * TODO: Fails intermittently (about once in 3 runs): a present key is not found or a deleted key is
                 * found, with the old delete code too. Probably a stale node image under cache pressure.
                 */
                delete_pattern_with(8, DP_N_PRESS, false, "delete-pattern-pressure"); /* 256 nodes: fewer than the tree. */
        }
}

#else /* TRANSACTIONS */

static void wal_ut() {
}

static void wal_open_ut() {
}

static void data_tx_ut() {
}

static void ut_with_tx(void (*ut)(struct t2 *, struct t2_tx *), const char *label) {
}

static void ct() {
        puts("Crash test is not compiled in.");
}

static void mt_check_ut() {
}

static void delete_pattern_ut() {
}

#endif /* TRANSACTIONS */

static void stress_ut_tx() {
        ut_with_tx(&stress_ut_with, "stress-tx");
}

static void delete_ut_tx() {
        ut_with_tx(&delete_ut_with, "delete-tx");
}

static void gdelete_ut_tx() {
        ut_with_tx(&gdelete_ut_with, "delete-generic-tx");
}

static void next_ut_tx() {
        ut_with_tx(&next_ut_with, "next-tx");
}

static void seq_ut_tx() {
        ut_with_tx(&seq_ut_with, "seq-tx");
}

static void mt_ut_tx() {
        ut_with_tx(&mt_ut_with, "mt-tx");
}

/*
 * Super-block: a new store records the magic, the version and the names of the registered types; it opens with the same
 * types and with additional ones, but not if a recorded type is missing or registered under another name, or if the
 * version or the magic is wrong.
 */
static struct t2_node_type sb_ut_renamed = {
        .id    = 8, /* As ntype. */
        .name  = "ut-ntype-renamed",
        .shift = 9,
        .ops   = &CONCAT(DEFAULT_LEAF_FORMAT, _ops),
        .iops  = &CONCAT(DEFAULT_INTERNAL_FORMAT, _ops)
};

static struct t2_node_type sb_ut_extra = {
        .id    = 12,
        .name  = "ut-ntype-extra",
        .shift = 9,
        .ops   = &CONCAT(DEFAULT_LEAF_FORMAT, _ops),
        .iops  = &CONCAT(DEFAULT_INTERNAL_FORMAT, _ops)
};

static struct t2_node_type *sb_ut_with_extra[] = { &ntype, &sb_ut_extra, NULL };
static struct t2_node_type *sb_ut_with_renamed[] = { &sb_ut_renamed, NULL };

static struct t2 *sb_ut_init(struct t2_node_type **nt, bool make) {
        return t2_init_with(0, &(struct t2_param) { .conf = { .storage = ut_storage, .te = NULL, .hshift = HT_SHIFT, .cshift = CA_SHIFT,
                                                               .ttypes = ttypes, .ntypes = nt, .make = make }, .no_te = true });
}

static void sb_ut_corrupt(struct t2 *mod, void (*corrupt)(struct sb *)) { /* Written at t2_fini(), with a valid checksum. */
        struct node *n = mod->seg.sb;
        struct page  g = { .node = n, .lm = WRITE };
        lock(n, WRITE);
        corrupt(seg_sb(n));
        dirty(&g, false);
        unlock(n, WRITE);
}

static void sb_ut_version(struct sb *sb) {
        sb->version = SB_VER + 1;
}

static void sb_ut_magic(struct sb *sb) {
        sb->magic[0] = 'T';
}

static void sb_ut_refused(struct t2_node_type **nt) {
        struct t2 *mod = sb_ut_init(nt, false);
        ASSERT(EISERR(mod) && ERRCODE(mod) == -EINVAL);
        eclear();
}

static void sb_ut() {
        struct t2 *mod;
        struct sb *sb;
        if (!usuite("super-block"))
                return;
        utest("make");
        mod = sb_ut_init(ntypes, true);
        ASSERT(EISOK(mod));
        sb = seg_sb(mod->seg.sb);
        ASSERT(memcmp(sb->magic, SB_MAGIC, sizeof SB_MAGIC) == 0 && sb->version == SB_VER);
        ASSERT(strcmp(sb->nt[ntype.id].name, ntype.name) == 0);
        ASSERT(strcmp(sb->tt[ttype.id].name, ttype.name) == 0);
        ASSERT(strcmp(sb->nt[SB_NTYPE_ID].name, "sb") == 0);
        ASSERT(sb->nt[sb_ut_extra.id].name[0] == 0);
        t2_fini(mod);
        utest("open");
        mod = sb_ut_init(ntypes, false);
        ASSERT(EISOK(mod));
        t2_fini(mod);
        utest("new-type");
        mod = sb_ut_init(sb_ut_with_extra, false);
        ASSERT(EISOK(mod));
        t2_fini(mod);
        utest("renamed");
        sb_ut_refused(sb_ut_with_renamed);
        utest("missing");
        mod = sb_ut_init(sb_ut_with_extra, true);
        ASSERT(EISOK(mod));
        ASSERT(strcmp(seg_sb(mod->seg.sb)->nt[sb_ut_extra.id].name, sb_ut_extra.name) == 0);
        t2_fini(mod);
        sb_ut_refused(ntypes);
        utest("version");
        mod = sb_ut_init(ntypes, true);
        ASSERT(EISOK(mod));
        sb_ut_corrupt(mod, &sb_ut_version);
        t2_fini(mod);
        sb_ut_refused(ntypes);
        utest("magic");
        mod = sb_ut_init(ntypes, true);
        ASSERT(EISOK(mod));
        sb_ut_corrupt(mod, &sb_ut_magic);
        t2_fini(mod);
        sb_ut_refused(ntypes);
        utestdone();
}

struct utll_op {
        int8_t  step;
        int64_t delta;
};

static struct utll_op *utll_op(struct t2_ll_accum *src) {
        return src->data;
}

static int32_t utll_merge(struct t2_ll_accum *src, const struct t2_buf *payload) {
        int32_t delta = 0;
        struct utll_op *op = payload->addr;
        ASSERT(payload->len == SOF(*op));
        if (UNLIKELY(src->data == NULL)) {
                delta     = SOF(*op);
                src->data = mem_alloc(SOF(*op));
                ASSERT(src->data != NULL); /* TODO: Handle allocation failure. */
        }
        src->nr = 1;
        utll_op(src)->delta += op->delta;
        return delta;
}

static void utll_prep(struct t2_ll_accum *src, struct t2_buf *payload) {
        ASSERT(src->nr == 1);
        payload->addr = src->data;
        payload->len  = SOF(struct utll_op);
}

static void utll_clean(struct t2_ll_accum *dst) {
        utll_op(dst)->delta = 0;
        dst->nr = 0;
}

static void utll_fini(struct t2_ll_accum *dst) {
        mem_free(dst->data);
}

static struct t2_tree *utll_tree = NULL;

static uint64_t utll_key = 0x1122334455667788;
static int64_t  utll_sum  = 0; /* Of the inserted deltas, see ll_ut(). */
static int64_t  utll_last = 0; /* The last inserted delta. */

static enum t2_ll_step utll_strategy(struct t2 *mod, struct t2_buf *payload, void **cookie) {
        struct utll_op *op = payload->addr;
        ASSERT(SOF(*op) == payload->len);
        return op->step++ == 0 ? T2_LL_CONTINUE : T2_LL_DONE;
}

static int utll_exec(struct t2 *mod, struct t2_tx *tx, struct t2_buf *payload, void *cookie) {
        struct utll_op *op = payload->addr;
        ASSERT(payload->len == SOF(*op));
        int result;
        uint64_t scr;
        ASSERT(op->step == 1 || op->step == 2);
        if (op->step == 1) {
                result = t2_delete_ptr(utll_tree, &utll_key, &scr, SOF(utll_key), tx);
        } else {
                result = t2_insert_ptr(utll_tree, &utll_key, &scr, SOF(utll_key), &op->delta, SOF(op->delta), tx);
                utll_sum += op->delta;
                utll_last = op->delta;
        }
        ASSERT(result == 0);
        return 0;
}

static struct t2_ll_user utll = {
        .id       = 1,
        .name     = "utll",
        .merge    = &utll_merge,
        .prep     = &utll_prep,
        .clean    = &utll_clean,
        .fini     = &utll_fini,
        .strategy = &utll_strategy,
        .exec     = &utll_exec
};

/* A state machine: a record makes UTSM_STEPS insertions, one per step. */
struct utsm_op {
        int64_t value;
        int32_t id;   /* State: assigned by the first step. */
        int32_t step; /* State. */
};

enum { UTSM_STEPS = 5 };
enum { UTSM_PREFIX = 0x5566778899aabbcc };

static int32_t utsm_id = 0;

static struct utsm_op *utsm_op(struct t2_ll_accum *src) {
        return src->data;
}

static int32_t utsm_merge(struct t2_ll_accum *src, const struct t2_buf *payload) { /* Combines, as an allocator would. */
        int32_t delta = 0;
        struct utsm_op *op = payload->addr;
        ASSERT(payload->len == SOF(*op));
        if (UNLIKELY(src->data == NULL)) {
                delta     = SOF(*op);
                src->data = mem_alloc(SOF(*op));
                ASSERT(src->data != NULL); /* TODO: Handle allocation failure. */
        }
        src->nr = 1;
        utsm_op(src)->value += op->value;
        return delta;
}

static void utsm_prep(struct t2_ll_accum *src, struct t2_buf *payload) {
        ASSERT(src->nr == 1);
        utsm_op(src)->id   = 0; /* Room for the state. */
        utsm_op(src)->step = 0;
        payload->addr = src->data;
        payload->len  = SOF(struct utsm_op);
}

static void utsm_clean(struct t2_ll_accum *dst) {
        utsm_op(dst)->value = 0;
        dst->nr = 0;
}

static void utsm_fini(struct t2_ll_accum *dst) {
        mem_free(dst->data);
}

static enum t2_ll_step utsm_strategy(struct t2 *mod, struct t2_buf *payload, void **cookie) {
        struct utsm_op *op = payload->addr;
        ASSERT(payload->len == SOF(*op) && 0 <= op->step && op->step < UTSM_STEPS);
        if (op->step == 0) {
                op->id = utsm_id++;
        }
        return ++op->step < UTSM_STEPS ? T2_LL_CONTINUE : T2_LL_DONE;
}

struct utsm_key {
        uint64_t prefix;
        int32_t  id;
        int32_t  step;
};

static int utsm_exec(struct t2 *mod, struct t2_tx *tx, struct t2_buf *payload, void *cookie) { /* One tree operation per step. */
        struct utsm_op  *op  = payload->addr;
        struct utsm_key  key = { .prefix = UTSM_PREFIX, .id = op->id, .step = op->step }, scratch = {};
        int result = t2_insert_ptr(utll_tree, &key, &scratch, SOF(key), &op->value, SOF(op->value), tx);
        ASSERT(result == 0);
        return 0;
}

static struct t2_ll_user utsm = {
        .id       = 2,
        .name     = "utsm",
        .merge    = &utsm_merge,
        .prep     = &utsm_prep,
        .clean    = &utsm_clean,
        .fini     = &utsm_fini,
        .exec     = &utsm_exec,
        .strategy = &utsm_strategy
};

enum { UTLLS_NR = 256, UTLLS_NODES = 64 };

static struct utlls_rec { /* Where ll_stream_put() placed a record. */
        int64_t idx0;
        int32_t off0;
        int64_t idx1;
        int32_t off1;
        int32_t len;
} utlls[UTLLS_NR];

static int32_t utlls_nr;

static void utlls_fill(int32_t k, int32_t len, uint8_t *data) {
        for (int32_t j = 0; j < len; j++) {
                data[j] = (uint8_t)(k * 31 + j);
        }
}

static void utlls_put(struct ll_stream *s, int32_t len) {
        int32_t           k = utlls_nr++;
        struct utlls_rec *r = &utlls[k];
        uint8_t           data[T2_LL_REC_MAX];
        ASSERT(k < UTLLS_NR && 0 <= len && len <= T2_LL_REC_MAX);
        utlls_fill(k, len, data);
        if (s->offset == nsize(s->cur)) { /* ll_stream_put() starts the next node. */
                r->idx0 = s->idx + 1;
                r->off0 = SOF(struct ll_header);
        } else {
                r->idx0 = s->idx;
                r->off0 = s->offset;
        }
        NOFAIL(ll_stream_put(s, k % T2_LL_USER_NR, len, data));
        r->idx1 = s->idx;
        r->off1 = s->offset;
        r->len  = len;
}

static int32_t utlls_room(const struct ll_stream *s) { /* Free bytes in the node where the next record starts. */
        return s->offset == nsize(s->cur) ? LL_NODE_SPACE : nsize(s->cur) - s->offset;
}

static void utlls_steer(struct ll_stream *s, int32_t room) { /* Writes fillers until exactly room bytes are free. */
        int32_t rem;
        while ((rem = utlls_room(s) - room) != 0) {
                if (rem < SOF(struct ll_rec)) { /* Unreachable in this node: overflow into the next one. */
                        utlls_put(s, T2_LL_REC_MAX);
                } else if (rem <= T2_LL_REC_MAX + SOF(struct ll_rec)) {
                        utlls_put(s, rem - SOF(struct ll_rec));
                } else {
                        utlls_put(s, min_32(T2_LL_REC_MAX, rem - 2 * SOF(struct ll_rec)));
                }
        }
}

static void utlls_check(struct ll_stream *s, int32_t k) {
        struct ll_rec rec;
        uint8_t       data[T2_LL_REC_MAX];
        uint8_t       expected[T2_LL_REC_MAX];
        NOFAIL(ll_stream_get(s, &rec, data));
        utlls_fill(k, utlls[k].len, expected);
        ASSERT(rec.user == k % T2_LL_USER_NR);
        ASSERT(rec.size == utlls[k].len + SOF(rec));
        ASSERT(memcmp(data, expected, utlls[k].len) == 0);
        ASSERT(s->idx == utlls[k].idx1 && s->offset == utlls[k].off1);
}

/* Two pending nodes, on both sides of the wrap of the ring. */
static void ll_ut_scan(struct t2 *mod) {
        struct ll    *ll   = &mod->ll;
        int64_t       seq  = ll_nr(ll) - 1;
        struct node  *n[2] = { ll_at(ll, seq), ll_at(ll, seq + 1) };
        uint64_t      old[2];
        int64_t       head;
        int64_t       tail;
        ASSERT(ll->head == 0 && ll->last == 0);
        for (int i = 0; i < 2; ++i) {
                lock_nofail(n[i]);
                old[i] = ll_header(n[i])->seq;
                ll_header(n[i])->seq = seq + i;
                ll_header(n[i])->tail++;
        }
        mutex_lock(&ll->lock);
        NOFAIL(ll_scan(mod));
        head = ll->head;
        tail = ll->tail;
        ll->head = ll->tail = ll->last = ll->flushed = 0;
        mutex_unlock(&ll->lock);
        for (int i = 0; i < 2; ++i) {
                ll_header(n[i])->seq = old[i];
                ll_header(n[i])->tail--;
                unlock(n[i], WRITE);
        }
        ASSERT(head == seq && tail == seq + 2);
}

static void ll_stream_ut() {
        if (!usuite("ll-stream"))
                return;
        static const struct {
                int32_t room;
                int32_t len;
        } probe[] = {
                { SOF(struct ll_rec) + 20,    20 },          /* Exactly fills the node. */
                { SOF(struct ll_rec),          0 },          /* An empty record exactly fills the node. */
                { SOF(struct ll_rec),         20 },          /* The header fills the node, the data are in the next. */
                { SOF(struct ll_rec) - 3,     20 },          /* The header is split. */
                { 1,                          20 },          /* The header is split after the first byte. */
                { SOF(struct ll_rec) + 5,     20 },          /* The data are split. */
                { SOF(struct ll_rec) + 1,     T2_LL_REC_MAX } /* The largest record overflows. */
        };
        utest("init");
        struct t2        *mod   = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct ll        *ll    = &mod->ll;
        int64_t           first = ll->last;
        lsn_t             lsn   = 1;
        struct ll_stream  s     = {};
        struct ll_stream  r     = {};
        utlls_nr = 0;
        utest("scan");
        ll_ut_scan(mod);
        /* Nothing is parked and the tail is never advanced, so neither ll_writer() nor ll_worker() touches the nodes. */
        for (int64_t i = first; i < first + UTLLS_NODES; i++) { /* As ll_buf_write() does. */
                lock_nofail(ll_at(ll, i));
        }
        NOFAIL(ll_stream_init(&s, ll, first, lsn));
        utest("put");
        for (int32_t len = 0; len <= T2_LL_REC_MAX; len += 7) {
                utlls_put(&s, len);
        }
        utest("boundary");
        for (int32_t i = 0; i < ARRAY_SIZE(probe); i++) {
                utlls_steer(&s, probe[i].room);
                utlls_put(&s, probe[i].len);
                utlls_put(&s, 3);
        }
        ASSERT(s.idx < first + UTLLS_NODES);
        utest("release");
        ll_stream_leave(&s);
        for (int64_t i = first; i < first + UTLLS_NODES; i++) { /* As ll_buf_write() does, but keep the tail. */
                unlock(ll_at(ll, i), WRITE);
        }
        utest("read");
        NOFAIL(ll_stream_open(&r, ll, first));
        for (int32_t k = 0; k < utlls_nr; k++) {
                utlls_check(&r, k);
        }
        ll_stream_leave(&r);
        utest("header+open");
        for (int64_t i = first; i <= s.idx; i++) {
                NOFAIL(ll_stream_open(&r, ll, i)); /* As ll_rec_read() does: at the first record begun in the node. */
                struct ll_header *h     = ll_header(r.cur);
                int32_t           head  = SOF(*h);
                int32_t           tail  = SOF(*h);
                bool              over  = false;
                int32_t           begin = -1;
                for (int32_t k = 0; k < utlls_nr; k++) {
                        struct utlls_rec *u = &utlls[k];
                        if (u->idx0 == i - 1 && u->idx1 == i) {
                                head = u->off1;
                        }
                        if (u->idx1 == i) {
                                tail = max_32(tail, u->off1);
                        }
                        if (u->idx0 == i && u->idx1 == i + 1) {
                                over = true;
                                tail = nsize(r.cur);
                        }
                        if (u->idx0 == i && begin < 0) {
                                begin = k;
                        }
                }
                ASSERT(h->seq == (uint64_t)i && h->lsn == lsn);
                ASSERT(h->head == head && h->tail == tail);
                ASSERT(!!(h->flags & LL_NODE_OVERFLOW) == over);
                ASSERT(begin >= 0 && utlls[begin].off0 == head && r.offset == head);
                utlls_check(&r, begin);
                ll_stream_leave(&r);
        }
        utest("fini");
        for (int64_t i = first; i <= s.idx; i++) { /* Empty the nodes, lest anything process the records. */
                struct node *n = ll_get(mod, ll, i);
                ASSERT(EISOK(n));
                struct ll_header *h = ll_header(n);
                NOFAIL(lock(n, WRITE));
                h->flags = 0;
                h->head  = SOF(*h);
                h->tail  = SOF(*h);
                unlock(n, WRITE);
                put(n);
        }
        t2_fini(mod);
        utestdone();
}

static void ll_ut() {
        if (!usuite("ll"))
                return;
        struct t2    *mod = T2_INIT(ut_storage, wprep(FLAGS|MAKE), HT_SHIFT, CA_SHIFT, ttypes, ntypes);
        struct t2_tx *tx  = t2_tx_make(mod);
        ASSERT(EISOK(tx));
        int result = t2_tx_open(mod, tx);
        ASSERT(result == 0);
        struct t2_tree *t = t2_tree_create(&ttype, tx);
        ASSERT(EISOK(t));
        t2_tx_close(mod, tx);
        result = t2_tx_open(mod, tx);
        ASSERT(result == 0);
        utll_tree = t2_tree_create(&ttype, tx);
        ASSERT(EISOK(utll_tree));
        t2_tx_close(mod, tx);
        { /* For the first deletion, see utll_exec(). */
                uint64_t scr;
                int64_t  val = 0;
                result = WITH_TX(mod, tx, t2_insert_ptr(utll_tree, &utll_key, &scr, SOF(utll_key), &val, SOF(val), tx));
                ASSERT(result == 0);
        }
        ll_user_register(mod, &utll);
        ll_user_register(mod, &utsm);
        utll_sum  = 0;
        utll_last = 0;
        utsm_id   = 0;
        utest("put");
        for (int32_t i = 0; i < 1000; i++) {
                int32_t scratch;
                result = t2_tx_open(mod, tx);
                ASSERT(result == 0);
                struct utll_op op  = { .delta = i * i };
                struct utsm_op sm  = { .value = i };
                struct t2_buf  rec = BUF_VAL(op);
                struct t2_buf  smr = BUF_VAL(sm);
                t2_ll_add(mod, tx, utll.id, &rec);
                t2_ll_add(mod, tx, utsm.id, &smr);
                NOFAIL(t2_ll_reserve(mod, tx, 1));
                int result = t2_insert_ptr(t, &i, &scratch, SOF(i), &i, SOF(i), tx);
                ASSERT(result == 0);
                t2_tx_close(mod, tx);
        }
        utest("not-posted");
        for (int32_t i = 0; i < 2; i++) { /* A duplicate, then an unrelated change in the same transaction object. */
                int32_t        key = i == 0 ? 0 : 1000;
                int32_t        scratch;
                struct utsm_op sm  = { .value = 1000000 }; /* Would change the sum below. */
                struct t2_buf  smr = BUF_VAL(sm);
                result = t2_tx_open(mod, tx);
                ASSERT(result == 0);
                if (i == 0) {
                        t2_ll_add(mod, tx, utsm.id, &smr);
                        NOFAIL(t2_ll_reserve(mod, tx, 1));
                }
                result = t2_insert_ptr(t, &key, &scratch, SOF(key), &key, SOF(key), tx);
                ASSERT(result == (i == 0 ? -EEXIST : 0));
                t2_tx_close(mod, tx);
        }
        utest("execute");
        struct ll *ll = &mod->ll;
        t2_tx_wait(mod, tx, true); /* Closes the last log buffer, which parks its records. */
        mutex_lock(&ll->lock);
        while (ll->head < ll->last) {
                NOFAIL(pthread_cond_wait(&ll->progress, &ll->lock));
        }
        mutex_unlock(&ll->lock);
        { /* The idle worker returns its reservation. */
                struct wal_te *en   = COF(mod->te, struct wal_te, base);
                lsn_t          mine = COF(tx, struct wal_tx, base)->reserved;
                for (int i = 0; i < 1000 && READ_ONCE(en->reserved) != mine; i++) {
                        usleep(10000);
                }
                ASSERT(READ_ONCE(en->reserved) == mine);
        }
        utest("check");
        uint64_t key = utll_key;
        uint64_t scr;
        int64_t  val;
        result = t2_lookup_ptr(utll_tree, &key, &scr, SOF(key), &val, SOF(val));
        ASSERT(result == 0 && val == utll_last); /* Each record resets the key to its delta. */
        ASSERT(utll_sum == 999ll * 1000 * 1999 / 6); /* All records reached the insertion: sum of i * i. */
        int64_t sum = 0;
        for (int32_t id = 0; id < utsm_id; id++) { /* Each record made all its steps, the last with the final state. */
                for (int32_t step = 1; step <= UTSM_STEPS; step++) {
                        struct utsm_key key = { .prefix = UTSM_PREFIX, .id = id, .step = step }, scratch;
                        int64_t         val;
                        result = t2_lookup_ptr(utll_tree, &key, &scratch, SOF(key), &val, SOF(val));
                        ASSERT(result == 0);
                        sum += step == UTSM_STEPS ? val : 0;
                }
        }
        ASSERT(utsm_id > 0 && sum == 999ll * 1000 / 2); /* Sum of i. */
        utest("fini");
        { /* Leave logical records in the last group. */
                int32_t        key = 1001;
                int32_t        scratch;
                struct utsm_op sm  = { .value = 0 };
                struct t2_buf  smr = BUF_VAL(sm);
                NOFAIL(t2_tx_open(mod, tx));
                t2_ll_add(mod, tx, utsm.id, &smr);
                NOFAIL(t2_ll_reserve(mod, tx, 1));
                NOFAIL(t2_insert_ptr(t, &key, &scratch, SOF(key), &key, SOF(key), tx));
                t2_tx_close(mod, tx);
        }
        t2_tx_done(mod, tx);
        t2_tree_close(utll_tree);
        t2_tree_close(t);
        t2_fini(mod); /* Uses utsm: do not unregister. */
        utestdone();
}

static void ut() {
        lib_ut();
        simple_ut();
        node_format_ut();
        ht_ut();
        traverse_ut();
        insert_ut();
        tree_ut();
        stress_ut();
        delete_ut();
        gdelete_ut();
        next_ut();
        cursor_ut();
        cookie_ut();
        error_ut();
        plan_ut();
        data_ut();
        split_ut();
        retire_ut();
        pool_ut();
        oom_ut();
        prefix_ut();
        seq_ut();
        mt_ut();
        open_ut();
        sb_ut();
        wal_ut();
        wal_open_ut();
        data_tx_ut();
        stress_ut_tx();
        delete_ut_tx();
        gdelete_ut_tx();
        next_ut_tx();
        seq_ut_tx();
        mt_ut_tx();
        mt_check_ut();
        delete_pattern_ut();
        ll_stream_ut();
        ll_ut();
}

int main(int argc, char **argv) {
        argv0 = argv[0];
        setbuf(stdout, NULL);
        setbuf(stderr, NULL);
        if (getenv("UT_CACHED") != NULL) { /* The disordered storage on a volatile write cache, see cached_storage. */
                disorder_storage.substrate = &cached_storage.gen;
        }
        if (argc > 1 && tolower(argv[1][0]) == 'c') {
                ct(argc, argv);
        } else {
                for (int i = 1; i < argc; i++) {
                        if (argv[i][0] == '+') {
                                ut_vec_add(&enabled, &argv[i][1]);
                        } else if (argv[i][0] == '-') {
                                ut_vec_add(&disabled, &argv[i][1]);
                        }
                }
                ut();
                if (argc > 1 && argv[1][0] == 'd') {
                        printf("Re-running with disordered storage.\n");
                        ut_storage = &disorder_storage.gen;
                        ut();
                        ut_storage = &file_storage.gen;
                        for (int i = 100000; i != 0; i /= 2) {
                                printf("Re-running with every %i memory allocation failing.\n", i);
                                ut_mem_alloc_fail_N = i;
                                ut();
                        }
                }
        }
        return 0;
}

#else  /* UT */

static bool ut_mem_alloc_fail() {
        return false;
}

static void ut_plan_gap(struct path *p, bool load) {
}

static void ut_plan_enter(struct path *p, int result) {
}

#endif /* UT */

/*
 * To do:
 *
 * - integrate rcu: https://github.com/urcu/userspace-rcu/blob/master/include/urcu/rculist.h (rculfhash.c)
 *
 * - prefix compression for keys
 *
 * - checksums (re-use user-supplied ones)
 *
 * - other node formats: fixed-sized keys and values. Key prefixes in the directory
 *
 * - large keys and values stored outside of nodes
 *
 * - "streams" (sequential, random)
 *
 * - tools: dump, load, repair; node-level dump-restore (defrag, vacuum)
 *
 * - in-place operations
 *
 * - single-move shift
 *
 * - invariants for key data-strctures
 *
 * - simple node: expand and shrink directory left or right, as cheaper
 *
 * - update value (and key?) in place
 *
 * - pre-allocated struct path (to reduce stack pressure)
 *
 * - balancing policies (per-level?)
 *
 * - check validity of user input (4 records in a node, etc.)
 *
 * - handle IO failures
 *
 * - avoid dynamic allocations in *_balance(), pre-allocate in *_prepare()
 *
 * - consider recording the largest key in the sub-tree rooted at an internal node. This allows separating keys at internal levels
 *
 * - preallocate log and pages
 *
 * - speed up and parallelise replay
 *
 * - general multi-operation transactions
 *
 * - simplify rung flags
 *
 * - execute inserts and deletes under RCU when possible: no IO, no allocator calls, trylocks succeed
 *
 * - clustered pageout
 *
 * Done:
 *
 * + path locking and re-checking (allocate new nodes outside of the lock)
 *
 * + error reporting: per-thread error propagation stack, (mostly) static error descriptors
 *
 * + metrics
 *
 * + iterator, cursor
 *
 * + variably-sized taddr_t encoding in internal nodes
 *
 * + binary search is inefficient (infinity keys)
 *
 * + cookies to avoid tree traversal
 *
 * + simple node functions should be robust in the face of concurrent modifications
 *
 * + decaying node temperature (see bits/avg.c)
 *
 * + cache replacement (arc, clock?)
 *
 * ! replace cookie with get(), benchmark (sigprocmask is expensive).
 *
 * + abstract node and tree type operations (no direct simple_* calls)
 *
 * ! multi-segment buffers
 *
 * + transaction engine hooks
 *
 * + node format that avoids memmove (always add at the end, compact as needed)
 *
 * ! simple node: store key offsets separately from value offsets
 *
 * + cursor benchmark
 *
 * + asynchronous pageout
 *
 * + meta-index, call-backs for root relocation
 *
 * + record block allocation and de-allocation in the log
 *
 * + support pageout during recovery for logs larger than memory
 *
 * References:
 *
 * - D. Knuth, The Art of Computer Programming, Volume 3: Sorting and
 *   Searching; 6.2.4. Multiway Trees.
 *
 * - D. Lomet, The evolution of effective B-tree: page organization and
 *   techniques: a personal account (https://dl.acm.org/doi/pdf/10.1145/603867.603878)
 *
 * - R. Bayer, K. Unterauer, Prefix B-Trees (https://dl.acm.org/doi/abs/10.1145/320521.320530)
 *
 * - C. Mohan et al., ARIES: a transaction recovery method supporting
 *   fine-granularity locking and partial rollbacks using write-ahead logging
 *   (https://dl.acm.org/doi/10.1145/128765.128770)
 *
 * - J. Gray, A. Reuter, Transaction Processing: Concepts and Techniques
 *
 * - P. E. O'Neil, The Escrow Transactional Method
 *   (https://dl.acm.org/doi/10.1145/7239.7265)
 */

/*
 *  Local variables:
 *  c-indentation-style: "K&R"
 *  c-basic-offset: 8
 *  tab-width: 8
 *  scroll-step: 1
 *  indent-tabs-mode: nil
 *  End:
 */
