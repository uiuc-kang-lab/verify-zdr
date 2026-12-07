/* Fixed public arithmetic and signature examples in the original load segments. */
typedef unsigned long size_type;
extern long read(int, void *, size_type);
extern long write(int, const void *, size_type);
extern void *EC_GROUP_new_by_curve_name(int);
extern int EC_GROUP_get_curve(const void *, void *, void *, void *, void *);
extern void *EC_POINT_new(const void *);
extern int EC_POINT_oct2point(const void *, void *, const unsigned char *, size_type, void *);
extern void *EC_KEY_new(void);
extern int EC_KEY_set_group(void *, const void *);
extern int EC_KEY_set_public_key(void *, const void *);
extern void *BN_CTX_new(void);
extern void *BN_new(void);
extern void *BN_bin2bn(const unsigned char *, int, void *);
extern int BN_bn2binpad(const void *, unsigned char *, int);
extern int BN_sqr(void *, const void *, void *);
extern int BN_mod_sqr(void *, const void *, const void *, void *);
extern void *ECDSA_SIG_new(void);
extern int ECDSA_SIG_set0(void *, void *, void *);
extern int ECDSA_do_verify(const unsigned char *, int, const void *, void *);
extern void ECDSA_SIG_free(void *);

int run_case(void) {
    void *group = EC_GROUP_new_by_curve_name(715);
    void *ctx = BN_CTX_new(), *prime = BN_new(), *result = BN_new(), *x = BN_new();
    if (!group || !ctx || !prime || !result || !x) return 1;
    if (EC_GROUP_get_curve(group, prime, 0, 0, ctx) != 1) return 2;
    void *key = EC_KEY_new(), *point = EC_POINT_new(group);
    if (!key || !point || EC_KEY_set_group(key, group) != 1) return 3;
    for (;;) {
        unsigned char request[49+48*3], response[144];
        size_type size = 0;
        while (size < sizeof(request)) {
            long n = read(0, request+size, sizeof(request)-size);
            if (n == 0 && size == 0) return 0;
            if (n <= 0) return 4;
            size += n;
        }
        if (request[0] == 0) {
            if (!BN_bin2bn(request+1, 48, x) || BN_sqr(result, x, ctx) != 1 ||
                BN_bn2binpad(result, response, 96) != 96 ||
                BN_mod_sqr(result, x, prime, ctx) != 1 ||
                BN_bn2binpad(result, response+96, 48) != 48) return 5;
            if (write(1, response, sizeof(response)) != sizeof(response)) return 6;
        } else {
            if (EC_POINT_oct2point(group, point, request, 49, ctx) != 1 ||
                EC_KEY_set_public_key(key, point) != 1) return 7;
            void *signature = ECDSA_SIG_new();
            void *r = BN_bin2bn(request+97, 48, 0), *s = BN_bin2bn(request+145, 48, 0);
            if (!signature || !r || !s || ECDSA_SIG_set0(signature, r, s) != 1) return 8;
            int status = ECDSA_do_verify(request+49, 48, signature, key);
            if (write(1, &status, 4) != 4) return 9;
            ECDSA_SIG_free(signature);
        }
    }
}
