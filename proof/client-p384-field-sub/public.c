// A record is mode, comparison flag, prime, left and right, all public.
typedef unsigned long word;
typedef struct { word *d; int top, capacity, neg, flags; } BN;
extern BN *BN_new(void), *BN_bin2bn(const unsigned char *, int, BN *);
extern int BN_bn2binpad(const BN *, unsigned char *, int);
extern int BN_mod_sub_quick(BN *, const BN *, const BN *, const BN *);
extern int BN_usub(BN *, const BN *, const BN *);
extern void BN_free(BN *);
extern long read(int, void *, word), write(int, const void *, word);

int run_case(void) {
    unsigned char packet[146], result[50];
    for (;;) {
        word count=0;
        while (count<sizeof(packet)) {
            long n=read(0,packet+count,sizeof(packet)-count);
            if (!n && !count) return 0;
            if (n<=0) return 1;
            count+=(word)n;
        }
        BN *p=BN_bin2bn(packet+2,48,0), *a=BN_bin2bn(packet+50,48,0);
        BN *b=BN_bin2bn(packet+98,48,0), *fresh=BN_new();
        if (!p || !a || !b || !fresh) return 2;
        p->flags|=packet[1]; a->flags|=packet[1]; b->flags|=packet[1];
        unsigned mode=packet[0];
        BN *right=(mode==3 || mode==4)?a:b;
        BN *out=(mode==1 || mode==4)?a:mode==2?right:fresh;
        int success;
        if (mode==5) {
            // The nonzero-y inversion callback has this precise alias shape.
            out=b;
            success=BN_usub(out,p,b);
        } else {
            success=BN_mod_sub_quick(out,a,right,p);
        }
        if (success!=1 || BN_bn2binpad(out,result+2,48)!=48) return 3;
        result[0]=(unsigned char)out->top;result[1]=(unsigned char)out->neg;
        if (write(1,result,sizeof(result))!=sizeof(result)) return 4;
        BN_free(fresh);BN_free(b);BN_free(a);BN_free(p);
    }
}
