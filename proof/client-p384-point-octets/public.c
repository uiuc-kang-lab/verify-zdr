// Invoke both entry points on identical public bytes. A successful raw decode
// is independently observable as the uncompressed encoding of the result.
typedef unsigned long size_t;
extern long read(int, void *, size_t), write(int, const void *, size_t);
extern _Bool application_encoding(const unsigned char *, size_t);
extern void *EC_GROUP_new_by_curve_name(int), *EC_POINT_new(const void *), *BN_CTX_new(void);
extern int EC_POINT_oct2point(const void *, void *, const unsigned char *, size_t, void *);
extern size_t EC_POINT_point2oct(const void *, const void *, int, unsigned char *, size_t, void *);
extern void EC_GROUP_free(void *), EC_POINT_free(void *), BN_CTX_free(void *), ERR_clear_error(void);

int run_case(void) {
    void *group = EC_GROUP_new_by_curve_name(715), *ctx = BN_CTX_new();
    if (!group || !ctx) return 1;
    void *point = EC_POINT_new(group);
    if (!point) return 2;
    for (;;) {
        unsigned char input[100], output[100] = {0};
        size_t used = 0;
        while (used < sizeof(input)) {
            long got = read(0, input + used, sizeof(input) - used);
            if (!got && !used) {
                EC_POINT_free(point);
                BN_CTX_free(ctx);
                EC_GROUP_free(group);
                return 0;
            }
            if (got <= 0) return 3;
            used += (size_t)got;
        }
        size_t width = input[0];
        if (width > sizeof(input) - 1) return 4;
        output[0] = application_encoding(input + 1, width);
        int decoded = EC_POINT_oct2point(group, point, input + 1, width, ctx);
        if (decoded != 0 && decoded != 1) return 5;
        output[1] = (unsigned char)decoded;
        if (decoded) {
            size_t n = EC_POINT_point2oct(group, point, 4, output + 3, 97, ctx);
            if (n != 1 && n != 97) return 6;
            output[2] = (unsigned char)n;
        }
        ERR_clear_error();
        used = 0;
        while (used < sizeof(output)) {
            long sent = write(1, output + used, sizeof(output) - used);
            if (sent <= 0) return 7;
            used += (size_t)sent;
        }
    }
}
