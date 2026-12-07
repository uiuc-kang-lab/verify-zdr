/* Only public secp384r1 points are supplied by the replay. */
typedef unsigned long size_type;
extern long read(int, void *, size_type), write(int, const void *, size_type);
extern void *EC_GROUP_new_by_curve_name(int), *EC_KEY_new(void), *EC_POINT_new(const void *);
extern int EC_KEY_set_group(void *, const void *), EC_KEY_set_public_key(void *, const void *);
extern const void *EC_KEY_get0_group(const void *), *EC_KEY_get0_public_key(const void *);
extern void *BN_new(void), *BN_CTX_new(void), *BN_bin2bn(const unsigned char *, int, void *);
extern int BN_set_word(void *, unsigned long), BN_bn2binpad(const void *, unsigned char *, int);
extern int EC_POINT_is_on_curve(const void *, const void *, void *), EC_POINT_set_to_infinity(const void *, void *);
extern int EC_POINT_set_Jprojective_coordinates_GFp(const void *, void *, const void *, const void *, const void *, void *);
extern int ossl_ec_GFp_mont_field_decode(const void *, void *, const void *, void *);
extern int EC_POINT_get_affine_coordinates(const void *, const void *, void *, void *, void *);

int run_case(void) {
    unsigned char input[145], answer[197];
    size_type used = 0;
    while (used < sizeof(input)) {
        long got = read(0, input+used, sizeof(input)-used);
        if (got <= 0) return 1;
        used += (size_type)got;
    }
    void *key = EC_KEY_new(), *source = EC_GROUP_new_by_curve_name(715), *ctx = BN_CTX_new();
    if (!key || !source || !ctx || !EC_KEY_set_group(key, source)) return 2;
    const void *group = EC_KEY_get0_group(key);
    if (!group) return 3;
    void *point = EC_POINT_new(group), *out = BN_new(), *z = BN_new();
    if (!point || !out || !z || !BN_set_word(out, 42)) return 4;
    if (input[0]) {
        if (!EC_POINT_set_to_infinity(group, point)) return 5;
    } else {
        void *x_in = BN_bin2bn(input+1, 48, 0), *y_in = BN_bin2bn(input+49, 48, 0);
        void *z_in = BN_bin2bn(input+97, 48, 0);
        if (!x_in || !y_in || !z_in ||
            !EC_POINT_set_Jprojective_coordinates_GFp(group, point, x_in, y_in, z_in, ctx) ||
            EC_POINT_is_on_curve(group, point, ctx) != 1) return 6;
    }
    if (!EC_KEY_set_public_key(key, point)) return 7;
    const void *attached = EC_KEY_get0_public_key(key);
    if (!attached) return 8;
    const void *encoded_z = ((const void *const *)attached)[4];
    if (!ossl_ec_GFp_mont_field_decode(group, z, encoded_z, ctx)) return 8;
    answer[0] = (unsigned char)EC_POINT_get_affine_coordinates(group, attached, out, 0, ctx);
    if (BN_bn2binpad(out, answer+1, 48) != 48 || BN_bn2binpad(z, answer+49, 48) != 48) return 9;
    const unsigned char *g = group;
    const unsigned char *mont = *(const unsigned char *const *)(g+120);
    const void *field = *(const void *const *)(g+64);
    if (!mont || !field || BN_bn2binpad(field, answer+97, 48) != 48 ||
        BN_bn2binpad(mont+24, answer+145, 48) != 48) return 11;
    for (int i=0; i<4; i++) answer[193+i]=mont[88+i];
    return write(1, answer, sizeof(answer)) == sizeof(answer) ? 0 : 10;
}
