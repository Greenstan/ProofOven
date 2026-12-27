/* C B2: Full FIPS 197 AES-128 From Scratch (GF(2^8) inv + NIST Appendix C.1) */
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static const uint8_t RCON[10] = {0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36};

static inline uint8_t gf_mul(uint8_t x, uint8_t y) {
    uint8_t p = 0;
    for (int i = 0; i < 8; i++) {
        if (y & 1) p ^= x;
        uint8_t hi = x & 0x80;
        x = (uint8_t)(x << 1);
        if (hi) x ^= 0x1B;
        y >>= 1;
    }
    return p;
}

static uint8_t gf_inv(uint8_t a) {
    if (a == 0) return 0;
    uint8_t res = 1, base = a, exp = 254;
    while (exp > 0) {
        if (exp & 1) res = gf_mul(res, base);
        base = gf_mul(base, base);
        exp >>= 1;
    }
    return res;
}

static inline uint8_t rotl8(uint8_t x, int n) {
    return (uint8_t)((x << n) | (x >> (8 - n)));
}

static uint8_t sbox(uint8_t x) {
    uint8_t b = gf_inv(x);
    return (uint8_t)(b ^ rotl8(b, 1) ^ rotl8(b, 2) ^ rotl8(b, 3) ^ rotl8(b, 4) ^ 0x63);
}

static void shift_rows(uint8_t s[16]) {
    uint8_t t[16] = {
        s[0], s[5], s[10], s[15],
        s[4], s[9], s[14], s[3],
        s[8], s[13], s[2], s[7],
        s[12], s[1], s[6], s[11]
    };
    memcpy(s, t, 16);
}

static void mix_columns(uint8_t s[16]) {
    for (int c = 0; c < 4; c++) {
        int i = 4 * c;
        uint8_t a0 = s[i], a1 = s[i + 1], a2 = s[i + 2], a3 = s[i + 3];
        s[i]     = (uint8_t)(gf_mul(2, a0) ^ gf_mul(3, a1) ^ a2 ^ a3);
        s[i + 1] = (uint8_t)(a0 ^ gf_mul(2, a1) ^ gf_mul(3, a2) ^ a3);
        s[i + 2] = (uint8_t)(a0 ^ a1 ^ gf_mul(2, a2) ^ gf_mul(3, a3));
        s[i + 3] = (uint8_t)(gf_mul(3, a0) ^ a1 ^ a2 ^ gf_mul(2, a3));
    }
}

static void add_round_key(uint8_t s[16], const uint8_t rks[176], int rnd) {
    int off = 16 * rnd;
    for (int i = 0; i < 16; i++) s[i] ^= rks[off + i];
}

static void expand_key(const uint8_t key[16], uint8_t w[176]) {
    memcpy(w, key, 16);
    for (int i = 4; i < 44; i++) {
        int off = 4 * i;
        uint8_t t0 = w[off - 4], t1 = w[off - 3], t2 = w[off - 2], t3 = w[off - 1];
        if (i % 4 == 0) {
            uint8_t n0 = (uint8_t)(sbox(t1) ^ RCON[(i / 4) - 1]);
            uint8_t n1 = sbox(t2);
            uint8_t n2 = sbox(t3);
            uint8_t n3 = sbox(t0);
            t0 = n0; t1 = n1; t2 = n2; t3 = n3;
        }
        w[off]     = (uint8_t)(w[off - 16] ^ t0);
        w[off + 1] = (uint8_t)(w[off - 15] ^ t1);
        w[off + 2] = (uint8_t)(w[off - 14] ^ t2);
        w[off + 3] = (uint8_t)(w[off - 13] ^ t3);
    }
}

static void aes128_encrypt(const uint8_t pt[16], const uint8_t key[16], uint8_t out[16]) {
    uint8_t rks[176];
    expand_key(key, rks);
    memcpy(out, pt, 16);
    add_round_key(out, rks, 0);
    for (int rnd = 1; rnd < 10; rnd++) {
        for (int i = 0; i < 16; i++) out[i] = sbox(out[i]);
        shift_rows(out);
        mix_columns(out);
        add_round_key(out, rks, rnd);
    }
    for (int i = 0; i < 16; i++) out[i] = sbox(out[i]);
    shift_rows(out);
    add_round_key(out, rks, 10);
}

int main(int argc, char **argv) {
    long n = (argc > 1) ? strtol(argv[1], NULL, 10) : 5;
    const uint8_t pt[16] = {0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff};
    const uint8_t key[16] = {0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f};
    const uint8_t expected[16] = {0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a};

    uint8_t state[16], next[16];
    memcpy(state, pt, 16);
    for (long i = 0; i < n; i++) {
        aes128_encrypt(state, key, next);
        memcpy(state, next, 16);
        if (i == 0) assert(memcmp(state, expected, 16) == 0);
    }
    assert(memcmp(state, pt, 16) != 0);
    return 0;
}
