/* C B1: Classical Ciphers (Caesar + Vigenere + 4-Round Feistel from scratch) */
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static const uint8_t PT[30] = {
    0, 19, 19, 0, 2, 10, 0, 19, 3, 0, 22, 13, 15, 17, 14,
    14, 5, 14, 21, 4, 13, 1, 4, 13, 2, 7, 12, 0, 17, 10
};
static const uint8_t K_VIG[5] = {11, 4, 12, 14, 13};
static const uint32_t KS[4] = {0x01020304u, 0x11121314u, 0x21222324u, 0x31323334u};

static void caesar_enc(const uint8_t *pt, uint8_t *out, size_t len, uint8_t k) {
    for (size_t i = 0; i < len; i++) out[i] = (uint8_t)((pt[i] + k) % 26);
}

static void caesar_dec(const uint8_t *ct, uint8_t *out, size_t len, uint8_t k) {
    uint8_t s = (uint8_t)(26 - (k % 26));
    for (size_t i = 0; i < len; i++) out[i] = (uint8_t)((ct[i] + s) % 26);
}

static void vigenere_enc(const uint8_t *pt, uint8_t *out, size_t len, const uint8_t *key, size_t m) {
    for (size_t i = 0; i < len; i++) out[i] = (uint8_t)((pt[i] + key[i % m]) % 26);
}

static void vigenere_dec(const uint8_t *ct, uint8_t *out, size_t len, const uint8_t *key, size_t m) {
    for (size_t i = 0; i < len; i++) out[i] = (uint8_t)((ct[i] + 26 - (key[i % m] % 26)) % 26);
}

static inline uint32_t rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32u - n));
}

static inline uint32_t f_round(uint32_t x, uint32_t k) {
    uint32_t v = x ^ k;
    v = (v + rotl32(v, 7u)) ^ rotl32(v, 13u);
    v = v * 0x045D9F3Bu;
    return v ^ (v >> 16u);
}

static void feistel_enc(uint32_t l, uint32_t r, const uint32_t *keys, size_t nkeys, uint32_t *ol, uint32_t *or_) {
    for (size_t i = 0; i < nkeys; i++) {
        uint32_t nr = l ^ f_round(r, keys[i]);
        l = r;
        r = nr;
    }
    *ol = l;
    *or_ = r;
}

static void feistel_dec(uint32_t l, uint32_t r, const uint32_t *keys, size_t nkeys, uint32_t *ol, uint32_t *or_) {
    for (size_t i = 0; i < nkeys; i++) {
        uint32_t k = keys[nkeys - 1 - i];
        uint32_t nl = r ^ f_round(l, k);
        r = l;
        l = nl;
    }
    *ol = l;
    *or_ = r;
}

int main(int argc, char **argv) {
    long n = (argc > 1) ? strtol(argv[1], NULL, 10) : 50;
    uint32_t l = 0x01234567u;
    uint32_t r = 0x89ABCDEFu;
    uint8_t ct[30], dt[30], vct[30], vdt[30], kv[5];

    for (long i = 0; i < n; i++) {
        uint8_t k = (uint8_t)((3 + i) % 26);
        caesar_enc(PT, ct, 30, k);
        caesar_dec(ct, dt, 30, k);
        assert(memcmp(dt, PT, 30) == 0);

        kv[0] = (uint8_t)((K_VIG[0] + i) % 26);
        kv[1] = K_VIG[1]; kv[2] = K_VIG[2]; kv[3] = K_VIG[3]; kv[4] = K_VIG[4];
        vigenere_enc(PT, vct, 30, kv, 5);
        vigenere_dec(vct, vdt, 30, kv, 5);
        assert(memcmp(vdt, PT, 30) == 0);

        uint32_t cl, cr, dl, dr;
        feistel_enc(l, r, KS, 4, &cl, &cr);
        feistel_dec(cl, cr, KS, 4, &dl, &dr);
        assert(dl == l && dr == r);

        if (i == 0) {
            assert(ct[0] == 3 && ct[1] == 22 && ct[29] == 13);
            assert(vct[0] == 11 && vct[1] == 23 && vct[2] == 5);
            assert(cl == 0xCE79DD78u && cr == 0x52F73CB3u);
        }
        l = cl ^ (uint32_t)ct[i % 30] ^ (uint32_t)vct[i % 30];
        r = cr;
    }
    assert((l | r) != 0u);
    return 0;
}
