// Exercise the original statically linked public BIGNUM API.
typedef unsigned long Size;
typedef struct Bn Bn;
typedef struct Context Context;

extern Context *BN_CTX_new(void);
extern Bn *BN_new(void), *BN_bin2bn(const unsigned char *, int, Bn *);
extern void BN_free(Bn *), BN_set_flags(Bn *, int);
extern int BN_mod_exp(Bn *, const Bn *, const Bn *, const Bn *, Context *);
extern int BN_bn2binpad(const Bn *, unsigned char *, int);
extern long read(int, void *, Size), write(int, const void *, Size);

int run_case(void) {
    Context *ctx = BN_CTX_new();
    Bn *out = BN_new();
    unsigned char packet[145], result[48];
    if (!ctx || !out) return 1;

    for (;;) {
        Size used = 0;
        while (used < sizeof(packet)) {
            long read_count = read(0, packet + used, sizeof(packet) - used);
            if (!read_count && !used) return 0;
            if (read_count <= 0) return 2;
            used += (Size)read_count;
        }
        Bn *base = BN_bin2bn(packet + 1, 48, 0);
        Bn *power = BN_bin2bn(packet + 49, 48, 0);
        Bn *prime = BN_bin2bn(packet + 97, 48, 0);
        if (!base || !power || !prime) return 3;
        if (packet[0] & 1) BN_set_flags(power, 4);
        if (packet[0] & 2) BN_set_flags(base, 4);
        if (packet[0] & 4) BN_set_flags(prime, 4);
        if (BN_mod_exp(out, base, power, prime, ctx) != 1) return 4;
        if (BN_bn2binpad(out, result, sizeof(result)) != sizeof(result)) return 5;
        if (write(1, result, sizeof(result)) != sizeof(result)) return 6;
        BN_free(base);
        BN_free(power);
        BN_free(prime);
    }
}
