/* Run ordinary, public SEC1 inputs through the original linked OpenSSL code. */
typedef unsigned long usize;
typedef unsigned char byte;
extern long read(int, void *, usize), write(int, const void *, usize);
extern void *EC_GROUP_new_by_curve_name(int), *BN_CTX_new(void), *EC_KEY_new(void);
extern void *EC_POINT_new(const void *);
extern int EC_KEY_set_group(void *, const void *), EC_KEY_set_public_key(void *, const void *);
extern int EC_KEY_check_key(const void *);
extern const void *EC_KEY_get0_public_key(const void *);
extern int EC_POINT_oct2point(const void *, void *, const byte *, usize, void *);
extern int EC_POINT_set_to_infinity(const void *, void *);
extern usize EC_POINT_point2oct(const void *, const void *, int, byte *, usize, void *);
extern void EC_KEY_free(void *), EC_POINT_free(void *);

struct bn { usize *words; int top, capacity, sign, flags; };
struct point { const void *method; int nid; struct bn *coord[3]; int hint; };

int run_case(void) {
    byte wire[97], row[108];
    void *group = EC_GROUP_new_by_curve_name(715), *context = BN_CTX_new();
    if (!group || !context) return 2;
    for (;;) {
        usize size = 0;
        while (size < sizeof wire) {
            long n = read(0, wire + size, sizeof wire - size);
            if (!n && !size) return 0;
            if (n <= 0) return 3;
            size += (usize)n;
        }
        struct point *source = EC_POINT_new(group);
        void *key = EC_KEY_new();
        if (!key || !source || !EC_KEY_set_group(key, group)
                || !EC_POINT_oct2point(group, source, wire, sizeof wire, context)
                || !EC_KEY_set_public_key(key, source) || !EC_KEY_check_key(key)) return 4;
        const struct point *copy = EC_KEY_get0_public_key(key);
        if (!copy || copy == source || copy->method != source->method
                || copy->nid != source->nid || copy->hint != source->hint) return 5;
        for (int j=0; j<3; ++j) {
            const struct bn *s = source->coord[j], *d = copy->coord[j];
            if (!s || !d || s == d || s->top != d->top || s->sign || d->sign
                    || d->capacity < d->top || (s->top && s->words == d->words)) return 6;
            for (int i=0; i<s->top; ++i) if (s->words[i] != d->words[i]) return 7;
            row[3*j] = (byte)s->top;
            row[3*j+1] = (byte)(s->flags & 4);
            row[3*j+2] = (byte)d->capacity;
        }
        row[9] = (byte)copy->hint;
        row[10] = (byte)(copy->nid == 715);
        if (!EC_POINT_set_to_infinity(group, source)
                || EC_POINT_point2oct(group, copy, 4, row+11, 97, context) != 97) return 8;
        if (write(1, row, sizeof row) != sizeof row) return 9;
        EC_POINT_free(source);
        EC_KEY_free(key);
    }
}
