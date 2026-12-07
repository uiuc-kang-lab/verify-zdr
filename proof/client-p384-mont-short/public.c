// Input limbs are ordinary public arithmetic fixtures. The original ELF supplies all calls.
typedef unsigned long Word;
typedef struct {Word *d;int top,cap,neg,flags;} BN;
extern long read(int,void *,Word);
extern long write(int,const void *,Word);
extern void *EC_GROUP_new_by_curve_name(int);
extern void EC_GROUP_free(void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern BN *BN_new(void);
extern void BN_free(BN *);
extern BN *BN_bin2bn(const unsigned char *,int,BN *);
extern BN *bn_wexpand(BN *,int);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern int bn_mul_mont_fixed_top(BN *,const BN *,const BN *,void *,void *);
extern int BN_mod_mul_montgomery(BN *,const BN *,const BN *,void *,void *);
extern int ossl_ec_GFp_mont_field_mul(const void *,BN *,const BN *,const BN *,void *);
extern int ossl_ec_GFp_mont_field_sqr(const void *,BN *,const BN *,void *);

static int fill(BN *x,const unsigned char *bytes,int width) {
    if (!BN_bin2bn(bytes,48,x) || x->top>width || width>6 || !bn_wexpand(x,width)) return 0;
    for (int i=x->top;i<width;i++) x->d[i]=0;
    x->top=width;
    return 1;
}

int run_case(void) {
    unsigned char row[101],out[50];Word n=0;
    void *group=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    BN *a=BN_new(),*b=BN_new(),*d=BN_new();
    if (!group || !ctx || !a || !b || !d) return 1;
    for (;;) {
        long count=read(0,row+n,sizeof(row)-n);
        if (count==0 && n==0) break;
        if (count<=0) return 2;
        n+=(Word)count;
        if (n<sizeof(row)) continue;
        n=0;
        unsigned char which=row[0],entry=row[1],layout=row[2];
        if (!fill(a,row+5,row[3]) || !fill(b,row+53,row[4])) return 3;
        BN *right=layout>=3 ? a : b;
        BN *dest=(layout==1 || layout==4) ? a : layout==2 ? b : d;
        void *mont=*(void **)((unsigned char *)group+(which ? 120 : 144));
        int status;
        if (entry==0) status=bn_mul_mont_fixed_top(dest,a,right,mont,ctx);
        else if (entry==1) status=BN_mod_mul_montgomery(dest,a,right,mont,ctx);
        else if (entry==2) status=ossl_ec_GFp_mont_field_mul(group,dest,a,right,ctx);
        else status=ossl_ec_GFp_mont_field_sqr(group,dest,a,ctx);
        if (!status || dest->top<0 || dest->top>6 || dest->top>dest->cap || dest->neg) return 4;
        out[0]=(unsigned char)dest->top;out[1]=(unsigned char)dest->neg;
        if (BN_bn2binpad(dest,out+2,48)!=48 || write(1,out,50)!=50) return 5;
    }
    BN_free(a);BN_free(b);BN_free(d);BN_CTX_free(ctx);EC_GROUP_free(group);return 0;
}
