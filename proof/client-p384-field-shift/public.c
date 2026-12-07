// Public ARM64 calls into the original client load segments.
typedef unsigned long word;
typedef struct {word *d; int top,capacity,neg,flags;} BN;
extern BN *BN_new(void),*BN_bin2bn(const unsigned char *,int,BN *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern int BN_mod_lshift1_quick(BN *,const BN *,const BN *);
extern int BN_mod_lshift_quick(BN *,const BN *,int,const BN *);
extern void BN_free(BN *);
extern long read(int,void *,word),write(int,const void *,word);

int run_case(void) {
    unsigned char record[97], output[50], scratch[48];
    for (;;) {
        word used=0;
        while (used<sizeof(record)) {
            long n=read(0,record+used,sizeof(record)-used);
            if (n==0 && used==0) return 0;
            if (n<=0) return 1;
            used+=(word)n;
        }
        unsigned mode=record[0],k=mode&3;
        BN *p=BN_bin2bn(record+1,48,0);
        BN *a=(mode&8)?BN_bin2bn(record+1,56,0):BN_new();
        BN *other=(mode&8)?BN_bin2bn(record+1,56,0):BN_new();
        if (!p || !a || !other || !BN_bin2bn(record+49,48,a)) return 2;
        BN *out=(mode&4)?a:other;
        if (mode&8) {p->flags|=4;a->flags|=4;other->flags|=4;}
        int ok=k==1?BN_mod_lshift1_quick(out,a,p):BN_mod_lshift_quick(out,a,k,p);
        if (ok!=1 || BN_bn2binpad(out,output+2,48)!=48) return 3;
        if (out!=a) {
            if (BN_bn2binpad(a,scratch,48)!=48) return 4;
            for (int i=0;i<48;i++) if (scratch[i]!=record[49+i]) return 5;
        }
        if (BN_bn2binpad(p,scratch,48)!=48) return 6;
        for (int i=0;i<48;i++) if (scratch[i]!=record[1+i]) return 7;
        output[0]=(unsigned char)out->top;output[1]=(unsigned char)out->neg;
        if (write(1,output,sizeof(output))!=sizeof(output)) return 8;
        BN_free(other);BN_free(a);BN_free(p);
    }
}
