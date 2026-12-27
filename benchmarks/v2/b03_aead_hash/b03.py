# Python B3: Modern AEAD + Hash Batch (PyCA AES-128-GCM + ChaCha20-Poly1305 + SHA-256)
import hashlib
import sys
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    k16 = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
    k32 = bytes.fromhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
    aad = bytes.fromhex("feedfacedeadbeeffeedfacedeadbeef")
    pt = bytes.fromhex("00112233445566778899aabbccddeeff" * 4)
    n_prefix = bytes.fromhex("00010203040506070000")

    kat_tag1 = bytes.fromhex("07b902da2090657e7aef6e124de6cea0")
    kat_tag2 = bytes.fromhex("41f6c9c5122aaee8725027d41c9595fc")
    kat_hash = bytes.fromhex("7e1198bd8c1256a9dab54a128d3809224a234e9a1c8b70c61c9418e766a992ad")

    aes_gcm = AESGCM(k16)
    chacha = ChaCha20Poly1305(k32)

    for i in range(n):
        nonce = n_prefix + bytes([(i // 256) % 256, i % 256])
        c1 = aes_gcm.encrypt(nonce, pt, aad)
        ct1, tag1 = c1[:-16], c1[-16:]
        assert aes_gcm.decrypt(nonce, c1, aad) == pt

        c2 = chacha.encrypt(nonce, pt, aad)
        ct2, tag2 = c2[:-16], c2[-16:]
        assert chacha.decrypt(nonce, c2, aad) == pt

        h = hashlib.sha256(ct1 + tag1 + ct2 + tag2).digest()
        assert len(h) == 32
        if i == 0:
            assert tag1 == kat_tag1 and tag2 == kat_tag2 and h == kat_hash


if __name__ == "__main__":
    main()
