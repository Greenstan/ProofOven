/*
 * Benchmark v2 B9: Native C (gcc -O3) Reference for:
 *   1. Wesolowski VDF (128-bit modular squaring + prime challenge + verification)
 *   2. RSW Time-Lock Puzzle (sequential lock/unlock + Euler trapdoor unlock)
 *   3. Stefanov Path ORAM (64 accesses = 32 writes + 32 reads on 32-block tree, Z=4)
 */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

static inline u128 add_mod128(u128 a, u128 b, u128 m) {
    a %= m;
    b %= m;
    if (a >= m - b) return a - (m - b);
    return a + b;
}

static u128 mul_mod128(u128 a, u128 b, u128 m) {
    u128 res = 0;
    a %= m;
    while (b > 0) {
        if (b & 1) res = add_mod128(res, a, m);
        a = add_mod128(a, a, m);
        b >>= 1;
    }
    return res;
}

static u128 pow_mod128(u128 base, u128 exp, u128 m) {
    u128 res = 1 % m;
    base %= m;
    while (exp > 0) {
        if (exp & 1) res = mul_mod128(res, base, m);
        base = mul_mod128(base, base, m);
        exp >>= 1;
    }
    return res;
}

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static bool is_prime64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (size_t i = 0; i < sizeof(small) / sizeof(small[0]); i++) {
        if (n == small[i]) return true;
        if (n % small[i] == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        s++;
    }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (size_t i = 0; i < sizeof(bases) / sizeof(bases[0]); i++) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        u128 x = pow_mod128(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; r++) {
            x = mul_mod128(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static uint64_t vdf_challenge_prime(u128 g, u128 y, uint64_t t) {
    uint64_t seed = (uint64_t)g ^ (uint64_t)(y) ^ (uint64_t)(y >> 64) ^ (t * 0x9e3779b97f4a7c15ULL);
    for (uint64_t ctr = 0;; ctr++) {
        uint64_t st = seed ^ (ctr * 0xbf58476d1ce4e5b9ULL);
        uint64_t cand = (splitmix64(&st) | (1ULL << 62) | 1ULL) & ~(1ULL << 63);
        if (is_prime64(cand)) return cand;
    }
}

static void vdf_eval(u128 g, uint64_t t, u128 n_mod, u128 *out_y, u128 *out_pi) {
    u128 y = g % n_mod;
    for (uint64_t i = 0; i < t; i++) {
        y = mul_mod128(y, y, n_mod);
    }
    uint64_t ell = vdf_challenge_prime(g, y, t);
    u128 pi = 1;
    uint64_t rem = 1;
    for (uint64_t i = 0; i < t; i++) {
        rem <<= 1;
        uint64_t bit = 0;
        if (rem >= ell) {
            rem -= ell;
            bit = 1;
        }
        pi = mul_mod128(pi, pi, n_mod);
        if (bit) pi = mul_mod128(pi, g, n_mod);
    }
    *out_y = y;
    *out_pi = pi;
}

static bool vdf_verify(u128 g, u128 y, u128 pi, uint64_t t, u128 n_mod) {
    uint64_t ell = vdf_challenge_prime(g, y, t);
    u128 r = pow_mod128(2, t, ell);
    u128 lhs = mul_mod128(pow_mod128(pi, ell, n_mod), pow_mod128(g, r, n_mod), n_mod);
    return lhs == (y % n_mod);
}

static uint64_t derive_tlp_mask(u128 secret) {
    uint64_t st = (uint64_t)secret ^ (uint64_t)(secret >> 64) ^ 0x544c504d41534b21ULL;
    return splitmix64(&st);
}

/* Stefanov Path ORAM: 32 blocks, height=5, 32 leaves, 63 nodes, Z=4 */
#define ORAM_BLOCKS 32
#define ORAM_HEIGHT 5
#define ORAM_LEAVES 32
#define ORAM_NODES  63
#define ORAM_Z      4

typedef struct {
    int id;
    int64_t val;
} OramBlock;

typedef struct {
    OramBlock slots[ORAM_Z];
    int count;
} OramBucket;

typedef struct {
    int pos_map[ORAM_BLOCKS];
    OramBucket tree[ORAM_NODES + 1];
    OramBlock stash[ORAM_BLOCKS * 4];
    int stash_len;
    uint64_t rng;
} PathOram;

static void oram_init(PathOram *o) {
    memset(o, 0, sizeof(*o));
    o->rng = 0x504154484f52414dULL;
    for (int i = 0; i < ORAM_BLOCKS; i++) {
        o->pos_map[i] = (int)(splitmix64(&o->rng) & (ORAM_LEAVES - 1));
    }
}

static inline int node_at_level(int leaf, int level) {
    return (ORAM_LEAVES + leaf) >> (ORAM_HEIGHT - level);
}

static int64_t oram_access(PathOram *o, bool is_write, int addr, int64_t data, int *out_stash) {
    int old_leaf = o->pos_map[addr];
    o->pos_map[addr] = (int)(splitmix64(&o->rng) & (ORAM_LEAVES - 1));

    int path[ORAM_HEIGHT + 1];
    for (int lvl = 0; lvl <= ORAM_HEIGHT; lvl++) {
        path[lvl] = node_at_level(old_leaf, lvl);
        OramBucket *b = &o->tree[path[lvl]];
        for (int k = 0; k < b->count; k++) {
            o->stash[o->stash_len++] = b->slots[k];
        }
        b->count = 0;
    }

    int found = -1;
    for (int i = 0; i < o->stash_len; i++) {
        if (o->stash[i].id == addr) {
            found = i;
            break;
        }
    }
    int64_t ret = 0;
    if (is_write) {
        if (found >= 0) {
            o->stash[found].val = data;
        } else {
            o->stash[o->stash_len].id = addr;
            o->stash[o->stash_len].val = data;
            o->stash_len++;
        }
        ret = data;
    } else if (found >= 0) {
        ret = o->stash[found].val;
    }

    for (int lvl = ORAM_HEIGHT; lvl >= 0; lvl--) {
        int node = path[lvl];
        OramBucket *b = &o->tree[node];
        b->count = 0;
        int w = 0;
        for (int i = 0; i < o->stash_len; i++) {
            if (b->count < ORAM_Z && node_at_level(o->pos_map[o->stash[i].id], lvl) == node) {
                b->slots[b->count++] = o->stash[i];
            } else {
                o->stash[w++] = o->stash[i];
            }
        }
        o->stash_len = w;
    }

    *out_stash = o->stash_len;
    return ret;
}

int main(int argc, char **argv) {
    uint64_t delay_t = (argc > 1) ? (uint64_t)strtoull(argv[1], NULL, 10) : 64ULL;

    u128 p = (u128)10000000000000000051ULL;
    u128 q = (u128)10000000000000000099ULL;
    u128 n_rsa = p * q;
    u128 phi_n = (p - 1) * (q - 1);
    u128 g = 7;

    /* 1) Wesolowski VDF */
    u128 y = 0, pi = 0;
    vdf_eval(g, delay_t, n_rsa, &y, &pi);
    assert(vdf_verify(g, y, pi, delay_t, n_rsa));
    assert(!vdf_verify(g, y, (pi + 1) % n_rsa, delay_t, n_rsa));

    /* 2) RSW TLP */
    u128 a = 0x13579bdf2468ace1ULL;
    u128 s_lock = a % n_rsa;
    for (uint64_t i = 0; i < delay_t; i++) s_lock = mul_mod128(s_lock, s_lock, n_rsa);
    uint64_t payload = 0x6230397365616c64ULL;
    uint64_t ct = payload ^ derive_tlp_mask(s_lock);

    u128 s_seq = a % n_rsa;
    for (uint64_t i = 0; i < delay_t; i++) s_seq = mul_mod128(s_seq, s_seq, n_rsa);
    assert((ct ^ derive_tlp_mask(s_seq)) == payload);

    u128 exp_fast = pow_mod128(2, delay_t, phi_n);
    u128 s_fast = pow_mod128(a, exp_fast, n_rsa);
    assert((ct ^ derive_tlp_mask(s_fast)) == payload);

    /* 3) Stefanov Path ORAM (64 accesses = 32 writes + 32 reads) */
    PathOram oram;
    oram_init(&oram);
    int stash_sz = 0;
    for (int i = 0; i < ORAM_BLOCKS; i++) {
        int64_t v = oram_access(&oram, true, i, (int64_t)i * 100 + 7, &stash_sz);
        assert(v == (int64_t)i * 100 + 7);
        assert(stash_sz < ORAM_BLOCKS);
    }
    for (int i = 0; i < ORAM_BLOCKS; i++) {
        int64_t v = oram_access(&oram, false, i, 0, &stash_sz);
        assert(v == (int64_t)i * 100 + 7);
        assert(stash_sz < ORAM_BLOCKS);
    }

    return 0;
}
