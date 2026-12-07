// Link only to functions already present in the selected ARM64 client.
typedef unsigned long Word;
typedef struct { Word *d; int top, cap, neg, flags; } BN;
extern long write(int,const void *,Word);
extern void *EC_GROUP_new_by_curve_name(int);
extern void EC_GROUP_free(void *);
extern const void *EC_GROUP_get0_generator(const void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern void *EC_POINT_new(const void *);
extern void EC_POINT_free(void *);
extern int EC_POINT_copy(void *,const void *);
extern int EC_POINT_dbl(const void *,void *,const void *,void *);
extern int EC_POINT_invert(const void *,void *,void *);
extern int EC_POINT_set_to_infinity(const void *,void *);
extern int ossl_ec_point_blind_coordinates(const void *,void *,void *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);

static int snapshot(void *point,unsigned char *out) {
    unsigned char *p=point;
    for (int i=0;i<3;i++) {
        BN *v=*(BN **)(p+16+i*8);
        if (!v || v->neg || v->top<0 || v->top>6 || v->top>v->cap || BN_bn2binpad(v,out+i*48,48)!=48) return 0;
    }
    int one=*(int *)(p+40);
    if (one!=0 && one!=1) return 0;
    out[144]=(unsigned char)one;
    return 1;
}
int run_case(void) {
    void *group=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    if (!group || !ctx) return 1;
    const void *g=EC_GROUP_get0_generator(group);
    void *p=EC_POINT_new(group);
    if (!g || !p) return 2;
    for (int k=0;k<5;k++) {
        unsigned char row[290];
        if ((k==0 || k==3) && !EC_POINT_copy(p,g)) return 3;
        if (k==2 && !EC_POINT_dbl(group,p,g,ctx)) return 4;
        if (k==3 && !EC_POINT_invert(group,p,ctx)) return 5;
        if (k==4 && !EC_POINT_set_to_infinity(group,p)) return 6;
        if (!snapshot(p,row) || !ossl_ec_point_blind_coordinates(group,p,ctx) || !snapshot(p,row+145)) return 7;
        if (write(1,row,290)!=290) return 8;
    }
    EC_POINT_free(p);BN_CTX_free(ctx);EC_GROUP_free(group);
    return 0;
}
