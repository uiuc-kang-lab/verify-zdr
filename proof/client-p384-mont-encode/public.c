// The original linked client supplies every OpenSSL function.
typedef unsigned long Size;
typedef struct {Size *d;int top,cap,neg,flags;} BN;
extern long read(int,void *,Size);
extern long write(int,const void *,Size);
extern void *EC_GROUP_new_by_curve_name(int);
extern void EC_GROUP_free(void *);
extern void bn_correct_top(BN *);
extern void *BN_MONT_CTX_new(void);
extern void BN_MONT_CTX_free(void *);
extern int BN_MONT_CTX_set(void *,const BN *,void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern BN *BN_new(void);
extern void BN_free(BN *);
extern BN *BN_bin2bn(const unsigned char *,int,BN *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern int BN_mul(BN *,const BN *,const BN *,void *);
extern int bn_to_mont_fixed_top(BN *,const BN *,void *,void *);
extern int BN_to_montgomery(BN *,const BN *,void *,void *);

static int next(unsigned char *p,Size n) {
    Size at=0;
    while (at<n) {
        long count=read(0,p+at,n-at);
        if (!count && at==0) return 0;
        if (count<=0) return -1;
        at+=(Size)count;
    }
    return 1;
}

int run_case(void) {
    unsigned char packet[51],out[146],field[48];
    void *group=EC_GROUP_new_by_curve_name(715), *ctx=BN_CTX_new(), *fm=BN_MONT_CTX_new();
    BN *a=BN_new(), *d=BN_new(), *t=BN_new(), *p=BN_new();
    if (!group || !ctx || !fm || !a || !d || !t || !p || next(field,48)!=1) return 1;
    if (!BN_bin2bn(field,48,p) || !BN_MONT_CTX_set(fm,p,ctx)) return 2;
    void *order=*(void **)((unsigned char *)group+144);
    void *selected_field=*(void **)((unsigned char *)group+120);
    if (!order || !selected_field || ((BN *)order)->top!=6 || ((BN *)selected_field)->top!=6
        || ((BN *)selected_field)->d[5]!=0 || ((BN *)fm)->top!=6) return 7;
    bn_correct_top((BN *)fm);
    if (((BN *)fm)->top!=5) return 8;
    unsigned char shapes[3]={(unsigned char)((BN *)order)->top,(unsigned char)((BN *)selected_field)->top,
                             (unsigned char)((BN *)fm)->top};
    if (write(1,shapes,3)!=3) return 9;
    int status;
    while ((status=next(packet,sizeof(packet)))==1) {
        void *mont=packet[0]==0 ? order : packet[0]==1 ? selected_field : fm;
        if (!BN_bin2bn(packet+3,48,a) || !mont) return 3;
        const BN *base=packet[2]==2 ? (const BN *)mont : a;
        BN *dest=packet[2]==1 ? a : d;
        if (!BN_mul(t,base,(const BN *)mont,ctx) || BN_bn2binpad(t,out,96)!=96) return 4;
        int ok=packet[1] ? BN_to_montgomery(dest,base,mont,ctx) : bn_to_mont_fixed_top(dest,base,mont,ctx);
        if (!ok || dest->top<0 || dest->top>6 || dest->top>dest->cap || dest->neg) return 5;
        out[96]=(unsigned char)dest->top;out[97]=(unsigned char)dest->neg;
        if (BN_bn2binpad(dest,out+98,48)!=48 || write(1,out,sizeof(out))!=sizeof(out)) return 6;
    }
    BN_free(a);BN_free(d);BN_free(t);BN_free(p);BN_MONT_CTX_free(fm);BN_CTX_free(ctx);EC_GROUP_free(group);
    return status==0 ? 0 : 7;
}
