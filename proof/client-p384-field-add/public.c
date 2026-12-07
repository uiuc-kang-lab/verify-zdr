// Public positive field elements and alias modes, in the original client image.
typedef unsigned long word;
typedef struct { word *d; int top, capacity, neg, flags; } BN;
extern BN *BN_new(void), *BN_bin2bn(const unsigned char *, int, BN *);
extern int BN_bn2binpad(const BN *, unsigned char *, int);
extern int BN_mod_add_quick(BN *, const BN *, const BN *, const BN *);
extern void BN_free(BN *);
extern long read(int, void *, word), write(int, const void *, word);

int run_case(void) {
    unsigned char packet[145], result[50];
    for (;;) {
        word count = 0;
        while (count < sizeof(packet)) {
            long n = read(0, packet + count, sizeof(packet) - count);
            if (n == 0 && count == 0) return 0;
            if (n <= 0) return 1;
            count += (word)n;
        }
        BN *m = BN_bin2bn(packet + 1, 48, 0), *x = BN_bin2bn(packet + 49, 48, 0);
        BN *y = BN_bin2bn(packet + 97, 48, 0), *fresh = BN_new();
        if (!m || !x || !y || !fresh) return 2;
        BN *right = packet[0] >= 3 ? x : y;
        BN *out = packet[0] == 1 || packet[0] == 4 ? x : packet[0] == 2 ? right : fresh;
        if (BN_mod_add_quick(out, x, right, m) != 1 || BN_bn2binpad(out, result + 2, 48) != 48) return 3;
        result[0] = (unsigned char)out->top;
        result[1] = (unsigned char)out->neg;
        if (write(1, result, sizeof(result)) != sizeof(result)) return 4;
        BN_free(fresh); BN_free(y); BN_free(x); BN_free(m);
    }
}
