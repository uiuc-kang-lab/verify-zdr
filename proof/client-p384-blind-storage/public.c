/* Observes only ordinary public curve and storage parameters. */
typedef unsigned long W;
typedef struct {W *d; int top,cap,neg,flags;} BN;
typedef struct {void *head,*current,*last; unsigned used,total; unsigned *indexes;
                unsigned depth,allocated,objects,err,blocked;} Pool;
extern void *EC_GROUP_new_by_curve_name(int), *EC_POINT_dup(const void *,const void *);
extern const void *EC_GROUP_get0_generator(const void *);
extern void EC_GROUP_free(void *),EC_POINT_free(void *);
extern Pool *BN_CTX_new(void);
extern void BN_CTX_start(Pool *),BN_CTX_end(Pool *),BN_CTX_free(Pool *);
extern BN *BN_CTX_get(Pool *),*bn_wexpand(BN *,int),*BN_bin2bn(const unsigned char *,int,BN *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern int ossl_ec_GFp_mont_field_encode(const void *,BN *,const BN *,Pool *);
extern int ossl_ec_GFp_mont_field_mul(const void *,BN *,const BN *,const BN *,Pool *);
extern int ossl_ec_GFp_mont_field_sqr(const void *,BN *,const BN *,Pool *);
extern long read(int,void *,W),write(int,const void *,W);

int run_case(void) {
    unsigned char draw[48],out[144];
    for (;;) {
        W got=0;
        while (got<48) {
            long n=read(0,draw+got,48-got);
            if (!n && !got) return 0;
            if (n<=0) return 1;
            got+=(W)n;
        }
        void *g=EC_GROUP_new_by_curve_name(715),*p=g?EC_POINT_dup(EC_GROUP_get0_generator(g),g):0;
        Pool *c=BN_CTX_new();
        if (!c || !p || c->allocated || c->total) return 2;
        BN_CTX_start(c);
        BN *x=*(BN **)((char *)p+16),*y=*(BN **)((char *)p+24),*z=*(BN **)((char *)p+32);
        BN *lambda=BN_CTX_get(c),*t=BN_CTX_get(c);
        if (!t || !lambda || !BN_bin2bn(draw,48,lambda)) return 3;
        BN_CTX_start(c);
        BN *scratch=BN_CTX_get(c),*extra=BN_CTX_get(c);
        if (!extra || !scratch) return 4;
        unsigned cold[5]={x->cap,y->cap,z->cap,t->cap,scratch->cap};
        if (t->cap || scratch->cap || write(1,cold,sizeof(cold))!=sizeof(cold)) return 5;
        if (!bn_wexpand(scratch,12)) return 6;
        BN_CTX_end(c);
        BN *all[6]={x,y,z,lambda,t,scratch};
        W *backing[6];
        for (int j=0;j<6;j++) {
            if (!bn_wexpand(all[j],j==5?12:6)) return 7;
            backing[j]=all[j]->d;
        }
        const void *block=c->current,*indexes=c->indexes;
        if (c->used!=2 || c->objects!=2 || c->depth!=1 || c->allocated<3 || c->total<4) return 8;
        if (!ossl_ec_GFp_mont_field_encode(g,lambda,lambda,c) ||
            !ossl_ec_GFp_mont_field_mul(g,z,z,lambda,c) ||
            !ossl_ec_GFp_mont_field_sqr(g,t,lambda,c) ||
            !ossl_ec_GFp_mont_field_mul(g,x,x,t,c) ||
            !ossl_ec_GFp_mont_field_mul(g,t,t,lambda,c) ||
            !ossl_ec_GFp_mont_field_mul(g,y,y,t,c)) return 9;
        if (c->used!=2 || c->objects!=2 || c->depth!=1 || c->current!=block || c->indexes!=indexes ||
            c->err || c->blocked) return 10;
        for (int j=0;j<6;j++) if (all[j]->d!=backing[j] || all[j]->cap<(j==5?12:6)) return 11;
        for (int j=0;j<3;j++) if (BN_bn2binpad(all[j],out+48*j,48)!=48) return 12;
        if (write(1,out,144)!=144) return 13;
        BN_CTX_end(c);BN_CTX_free(c);EC_POINT_free(p);EC_GROUP_free(g);
    }
}
