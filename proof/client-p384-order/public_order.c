/* The linked client owns every constructor and BIGNUM primitive invoked here.
 * Emit only public parameter bytes, normalized counts, flags and widths. */
typedef unsigned long usize;
extern void *EC_GROUP_new_by_curve_name(int);
extern void *EC_KEY_new(void);
extern int EC_KEY_set_group(void *, const void *);
extern const void *EC_KEY_get0_group(const void *);
extern const void *EC_GROUP_get0_order(const void *);
extern int EC_GROUP_get_order(const void *, void *, void *);
extern void *BN_new(void);
extern void *BN_dup(const void *);
extern void BN_set_flags(void *, int);
extern int BN_num_bits(const void *);
extern long write(int, const void *, usize);

static int report(const void *bn) {
    if (!bn) return 0;
    const unsigned char *p = bn;
    unsigned int header[5];
    __builtin_memcpy(header, p+8, 16);
    header[4] = BN_num_bits(bn);
    if (header[0] != 6 || header[1] < 6 || header[1] > 0x7fffffffU) return 0;
    const void *digits;
    __builtin_memcpy(&digits, p, sizeof(digits));
    return write(1, header, 20) == 20 && write(1, digits, 48) == 48;
}

static int ordinary_group(const void *group) {
    const unsigned char *p = group;
    const void *generator, *mont, *seed;
    unsigned int precomp, nid;
    usize seed_bytes;
    __builtin_memcpy(&generator, p+8, 8);
    __builtin_memcpy(&nid, p+32, 4);
    __builtin_memcpy(&seed, p+48, 8);
    __builtin_memcpy(&seed_bytes, p+56, 8);
    __builtin_memcpy(&mont, p+144, 8);
    __builtin_memcpy(&precomp, p+152, 4);
    return generator && nid == 715 && seed && seed_bytes == 20 && mont && precomp == 0;
}

int run_case(void) {
    void *group = EC_GROUP_new_by_curve_name(715);
    void *key = EC_KEY_new();
    if (!group || !key || !EC_KEY_set_group(key, group)) return 1;
    const void *attached = EC_KEY_get0_group(key);
    if (!attached || attached == group || !ordinary_group(group) || !ordinary_group(attached)) return 2;
    const void *borrow = EC_GROUP_get0_order(attached);
    if (!report(EC_GROUP_get0_order(group)) || !report(borrow)) return 3;
    void *owned = BN_new();
    if (!owned || !EC_GROUP_get_order(attached, owned, 0) || !report(owned)) return 4;
    void *flagged = BN_dup(owned);
    if (!flagged) return 5;
    BN_set_flags(flagged, 4);
    return report(flagged) ? 0 : 6;
}
