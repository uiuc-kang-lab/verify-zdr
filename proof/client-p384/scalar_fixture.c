// Test entry installed by the existing musl startup harness. Each declared
// function resolves to its original address in the authenticated client ELF.
typedef unsigned long size_type;
extern long read(int, void *, size_type);
extern void *EC_KEY_new_by_curve_name_ex(void *, const char *, int);
extern void *EC_KEY_new(void);
extern const void *EC_KEY_get0_group(const void *);
extern void *EC_POINT_new(const void *);
extern int EC_POINT_oct2point(const void *, void *, const unsigned char *, size_type, void *);
extern int EC_KEY_set_public_key(void *, const void *);
extern void *ECDSA_SIG_new(void);
extern int ECDSA_SIG_set0(void *, void *, void *);
extern void *BN_bin2bn(const unsigned char *, int, void *);
extern void BN_set_negative(void *, int);
extern void BN_set_flags(void *, int);
extern int ossl_ecdsa_simple_verify_sig(const unsigned char *, int, const void *, void *);

int run_case(void) {
    unsigned char input[242];
    size_type used = 0;
    while (used < sizeof(input)) {
        long n = read(0, input + used, sizeof(input) - used);
        if (n <= 0) return 120;
        used += (size_type)n;
    }
    unsigned int mode = input[0];
    void *key = EC_KEY_new_by_curve_name_ex(0, 0, 715);
    if (!key) return 121;
    const void *group = EC_KEY_get0_group(key);
    void *point = EC_POINT_new(group);
    if (!point || !EC_POINT_oct2point(group, point, input + 1, 97, 0)) return 122;
    if (!(mode & 64) && !EC_KEY_set_public_key(key, point)) return 123;
    void *r = BN_bin2bn(input + 146, 48, 0);
    void *s = BN_bin2bn(input + 194, 48, 0);
    void *sig = ECDSA_SIG_new();
    if (!r || !s || !sig || !ECDSA_SIG_set0(sig, r, s)) return 124;
    if (mode & 1) BN_set_negative(r, 1);
    if (mode & 2) BN_set_negative(s, 1);
    if (mode & 4) BN_set_flags(r, 4);
    if (mode & 8) BN_set_flags(s, 4);
    if (mode & 16) sig = 0;
    if (mode & 32) key = 0;
    if (mode & 128) {
        key = EC_KEY_new();
        if (!key) return 125;
    }
    // Use distinct exit statuses for 1, 0 and -1. Each invocation is a
    // short-lived test process with separately allocated OpenSSL objects.
    return 10 + ossl_ecdsa_simple_verify_sig(input + 98, 48, sig, key);
}
