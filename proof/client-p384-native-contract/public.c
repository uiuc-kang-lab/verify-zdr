/* Use the original order, inverse, import and modular product entries.
   Dump descriptor top/sign before and after each original operation. */
typedef unsigned long size_t;
extern long read(int,void *,size_t),write(int,const void *,size_t);
extern void *EC_GROUP_new_by_curve_name(int),*EC_GROUP_get0_order(void *);
extern void *BN_CTX_new(void),*BN_CTX_get(void *),*BN_bin2bn(const unsigned char *,int,void *);
extern void BN_CTX_start(void *),BN_CTX_end(void *),BN_CTX_free(void *),EC_GROUP_free(void *),BN_free(void *);
extern int ossl_ec_group_do_inverse_ord(void *,void *,void *,void *);
extern int BN_mod_mul(void *,void *,void *,void *,void *),BN_bn2binpad(void *,unsigned char *,int);

static int emit(void *bn,unsigned char *out) {
    unsigned top,negative;
    __builtin_memcpy(&top,(char *)bn+8,4);
    __builtin_memcpy(&negative,(char *)bn+16,4);
    if (top>6 || negative>1) return 0;
    out[0]=(unsigned char)top; out[1]=(unsigned char)negative;
    return BN_bn2binpad(bn,out+2,48)==48;
}
int run_case(void) {
    unsigned char data[144],out[200];
    void *g=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    if (!g||!ctx) return 1;
    for (;;) {
        unsigned n=0;
        while (n<sizeof(data)) {
            long got=read(0,data+n,sizeof(data)-n);
            if (!got && !n) { BN_CTX_free(ctx); EC_GROUP_free(g); return 0; }
            if (got<=0) return 2;
            n+=(unsigned)got;
        }
        void *s=BN_bin2bn(data,48,0),*r=BN_bin2bn(data+48,48,0);
        void *e=BN_bin2bn(data+96,48,0),*order=EC_GROUP_get0_order(g);
        BN_CTX_start(ctx);
        void *u=BN_CTX_get(ctx),*w=BN_CTX_get(ctx);
        if (!s||!r||!e||!order||!u||!w) return 3;
        if (!ossl_ec_group_do_inverse_ord(g,w,s,ctx)||!emit(w,out)) return 4;
        if (!BN_mod_mul(u,e,w,order,ctx)||!emit(w,out+50)||!emit(u,out+100)) return 5;
        if (!BN_mod_mul(w,r,w,order,ctx)||!emit(w,out+150)) return 6;
        if (write(1,out,sizeof(out))!=sizeof(out)) return 7;
        BN_free(s); BN_free(r); BN_free(e); BN_CTX_end(ctx);
    }
}
