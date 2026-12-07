// Original functions are linked at their selected client addresses by the harness.
typedef unsigned long u64;
typedef struct {u64 *d;int top, dmax, neg, flags;} Bignum;
extern long read(int,void *,u64);
extern long write(int,const void *,u64);
extern Bignum *BN_bin2bn(const unsigned char *,int,Bignum *);
extern void BN_free(Bignum *);
extern void *BN_CTX_new(void);
extern void BN_CTX_start(void *);
extern Bignum *BN_CTX_get(void *);
extern void BN_CTX_end(void *);
extern void BN_CTX_free(void *);

int run_case(void) {
    unsigned char input[49], output[50], filled[48];
    for (int i=0;i<48;++i) filled[i]=255;
    for (;;) {
        unsigned long n=0;
        while (n<sizeof(input)) {
            long got=read(0,input+n,sizeof(input)-n);
            if (got==0 && !n) return 0;
            if (got<=0) return 1;
            n+=(unsigned long)got;
        }
        Bignum *destination=0;
        void *ctx=0;
        if (input[0]==1) {
            destination=BN_bin2bn(filled,48,0);
            if (!destination) return 2;
        } else if (input[0]==2) {
            ctx=BN_CTX_new();
            if (!ctx) return 3;
            BN_CTX_start(ctx);
            destination=BN_CTX_get(ctx);
            if (!destination) return 4;
        }
        Bignum *b=BN_bin2bn(input+1,48,destination);
        if (!b || (destination && b!=destination) || b->top<0 || b->top>6 || b->top>b->dmax
            || (b->top>0 && b->d[b->top-1]==0) || b->neg!=0) return 5;
        output[0]=(unsigned char)b->top;
        output[1]=(unsigned char)b->neg;
        for (int i=0;i<48;++i)
            output[i+2]=i/8<b->top ? (unsigned char)(b->d[i/8]>>(8*(i%8))) : 0;
        if (write(1,output,sizeof(output))!=sizeof(output)) return 6;
        if (ctx) {BN_CTX_end(ctx);BN_CTX_free(ctx);} else {BN_free(b);}
    }
}
