// Public arbitrary-width numerators, using the original selected ARM64 BIGNUM functions.
typedef unsigned long size_type;
extern long read(int, void *, size_type);
extern long write(int, const void *, size_type);
extern void *EC_GROUP_new_by_curve_name(int);
extern const void *EC_GROUP_get0_order(const void *);
extern void EC_GROUP_free(void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern void *BN_bin2bn(const unsigned char *, int, void *);
extern void BN_free(void *);
extern int BN_div(void *, void *, const void *, const void *, void *);
extern int BN_bn2binpad(const void *, unsigned char *, int);
extern int BN_is_negative(const void *);

int run_case(void) {
    void *group = EC_GROUP_new_by_curve_name(715);
    void *ctx = BN_CTX_new();
    if (!group || !ctx) return 1;
    const void *order = EC_GROUP_get0_order(group);
    if (!order) return 2;
    for (;;) {
        unsigned char input[96], output[152];
        size_type used = 0;
        while (used < sizeof(input)) {
            long n = read(0, input + used, sizeof(input) - used);
            if (n == 0 && used == 0) {
                BN_CTX_free(ctx);
                EC_GROUP_free(group);
                return 0;
            }
            if (n <= 0) return 3;
            used += (size_type)n;
        }
        void *x = BN_bin2bn(input, sizeof(input), 0);
        void *r = BN_bin2bn(input, sizeof(input), 0);
        void *q = BN_bin2bn(input, sizeof(input), 0);
        if (!x || !r || !q) return 4;
        if (!BN_div(0, r, x, order, ctx) || BN_is_negative(r)) return 5;
        if (BN_bn2binpad(r, output, 48) != 48) return 6;
        if (!BN_div(q, r, x, order, ctx) || BN_is_negative(r) || BN_is_negative(q)) return 7;
        if (BN_bn2binpad(r, output + 48, 48) != 48 || BN_bn2binpad(q, output + 96, 56) != 56) return 8;
        if (write(1, output, sizeof(output)) != sizeof(output)) return 9;
        BN_free(q);
        BN_free(r);
        BN_free(x);
    }
}
