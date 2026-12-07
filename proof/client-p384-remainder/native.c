// Ordinary public values enter the real selected client’s in-place reducer.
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
extern int BN_nnmod(void *, const void *, const void *, void *);
extern int BN_bn2binpad(const void *, unsigned char *, int);
extern int BN_is_negative(const void *);

int run_case(void) {
    void *group = EC_GROUP_new_by_curve_name(715);
    void *ctx = BN_CTX_new();
    if (!group || !ctx) return 10;
    const void *order = EC_GROUP_get0_order(group);
    if (!order) return 11;
    for (;;) {
        unsigned char bytes[48];
        size_type filled = 0;
        while (filled != sizeof(bytes)) {
            long n = read(0, bytes + filled, sizeof(bytes) - filled);
            if (n == 0 && filled == 0) {
                BN_CTX_free(ctx);
                EC_GROUP_free(group);
                return 0;
            }
            if (n <= 0) return 12;
            filled += (size_type)n;
        }
        void *x = BN_bin2bn(bytes, sizeof(bytes), 0);
        void *result = BN_bin2bn(bytes, sizeof(bytes), 0);
        if (!x || !result || !BN_nnmod(result, x, order, ctx)) return 13;
        if (BN_is_negative(result) || BN_bn2binpad(result, bytes, sizeof(bytes)) != sizeof(bytes)) return 14;
        if (write(1, bytes, sizeof(bytes)) != sizeof(bytes)) return 15;
        BN_free(result);
        // The callback uses two context slots. Also replay the supported alias layout.
        if (!BN_nnmod(x, x, order, ctx)) return 16;
        if (BN_is_negative(x) || BN_bn2binpad(x, bytes, sizeof(bytes)) != sizeof(bytes)) return 14;
        if (write(1, bytes, sizeof(bytes)) != sizeof(bytes)) return 15;
        BN_free(x);
    }
}
