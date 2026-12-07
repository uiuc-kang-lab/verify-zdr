// Public inputs use a mode, the field prime, and an unsigned seven-word magnitude.
typedef unsigned long word;
typedef struct { word *d; int top, capacity, neg, flags; } BN;
extern BN *BN_new(void), *BN_bin2bn(const unsigned char *, int, BN *);
extern int BN_bn2binpad(const BN *, unsigned char *, int);
extern int BN_is_odd(const BN *), BN_add(BN *, const BN *, const BN *), BN_rshift1(BN *, const BN *);
extern void BN_free(BN *);
extern long read(int, void *, word), write(int, const void *, word);

static int record(BN *a, unsigned char *out) {
    out[0]=(unsigned char)a->top;
    out[1]=(unsigned char)a->neg;
    return BN_bn2binpad(a,out+2,56)==56;
}

int run_case(void) {
    unsigned char input[105], output[116];
    for (;;) {
        word used=0;
        while (used<sizeof(input)) {
            long n=read(0,input+used,sizeof(input)-used);
            if (n==0 && used==0) return 0;
            if (n<=0) return 1;
            used+=(word)n;
        }
        BN *prime=BN_bin2bn(input+1,48,0), *arg=BN_bin2bn(input+49,56,0), *fresh=BN_new();
        if (!prime || !arg || !fresh) return 2;
        unsigned mode=input[0];
        BN *dest=mode&1?arg:fresh;
        if (mode<2 && BN_is_odd(arg) && !BN_add(arg,arg,prime)) return 3;
        if (!record(arg,output) || !BN_rshift1(dest,arg) || !record(dest,output+58)) return 4;
        if (write(1,output,sizeof(output))!=sizeof(output)) return 5;
        BN_free(fresh);BN_free(arg);BN_free(prime);
    }
}
