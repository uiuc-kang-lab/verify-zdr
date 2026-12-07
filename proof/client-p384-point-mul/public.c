/* All inputs are public secp384r1 group points and verification scalars. */
typedef unsigned long size_type;
extern long read(int, void *, size_type), write(int, const void *, size_type);
extern void *EC_GROUP_new_by_curve_name(int), *EC_KEY_new(void), *EC_POINT_new(const void *);
extern int EC_KEY_set_group(void *, const void *), EC_KEY_set_public_key(void *, const void *);
extern const void *EC_KEY_get0_group(const void *), *EC_KEY_get0_public_key(const void *);
extern void *BN_new(void), *BN_CTX_new(void), *BN_bin2bn(const unsigned char *, int, void *);
extern int BN_bn2binpad(const void *, unsigned char *, int);
extern int EC_POINT_set_affine_coordinates(const void *, void *, const void *, const void *, void *);
extern int EC_POINT_get_affine_coordinates(const void *, const void *, void *, void *, void *);
extern int EC_POINT_is_on_curve(const void *, const void *, void *), EC_POINT_is_at_infinity(const void *, const void *);
extern int EC_POINT_mul(const void *, void *, const void *, const void *, const void *, void *);

int run_case(void) {
    unsigned char input[192], output[97] = {0};
    size_type used = 0;
    while (used < sizeof(input)) {
        long n = read(0,input+used,sizeof(input)-used);
        if (n<=0) return 1;
        used+=(size_type)n;
    }
    void *key=EC_KEY_new(), *original=EC_GROUP_new_by_curve_name(715), *ctx=BN_CTX_new();
    if (!key || !original || !ctx || !EC_KEY_set_group(key,original)) return 2;
    const unsigned char *group=EC_KEY_get0_group(key);
    if (!group || *(void *const *)(group+160)) return 3;
    void *q=EC_POINT_new(group), *out=EC_POINT_new(group);
    void *x=BN_bin2bn(input,48,0), *y=BN_bin2bn(input+48,48,0);
    void *u1=BN_bin2bn(input+96,48,0), *u2=BN_bin2bn(input+144,48,0);
    if (!q || !out || !x || !y || !u1 || !u2 || !EC_POINT_set_affine_coordinates(group,q,x,y,ctx) ||
        EC_POINT_is_on_curve(group,q,ctx)!=1 || !EC_KEY_set_public_key(key,q)) return 4;
    const void *pub=EC_KEY_get0_public_key(key);
    if (!pub || !EC_POINT_mul(group,out,u1,pub,u2,ctx) || *(void *const *)(group+160)) return 5;
    if (EC_POINT_is_at_infinity(group,out)) {
        if (EC_POINT_get_affine_coordinates(group,out,x,0,ctx)) return 6;
    } else {
        output[0]=1;
        if (EC_POINT_is_on_curve(group,out,ctx)!=1 || !EC_POINT_get_affine_coordinates(group,out,x,y,ctx) ||
            BN_bn2binpad(x,output+1,48)!=48 || BN_bn2binpad(y,output+49,48)!=48) return 7;
    }
    return write(1,output,sizeof(output))==sizeof(output)?0:8;
}
