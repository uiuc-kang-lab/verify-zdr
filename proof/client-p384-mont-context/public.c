// Compare public parameters and disjoint storage in three genuine named-curve groups.
typedef unsigned long word;
typedef struct {word *d; int top,cap,neg,flags;} BN;
typedef struct {BN rr,n,ni;word n0[2];int ri,flags;} Mont;
extern void *EC_GROUP_new_by_curve_name(int);
extern void *EC_GROUP_dup(const void *);
extern void EC_GROUP_free(void *);
extern void *EC_KEY_new(void);
extern int EC_KEY_set_group(void *,const void *);
extern const void *EC_KEY_get0_group(const void *);
extern void EC_KEY_free(void *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern long write(int,const void *,word);

static const void *slot(const void *g,word offset) {
    return *(const void *const *)((const unsigned char *)g+offset);
}
static int emit_bn(const BN *x) {
    unsigned char raw[48];
    return x && x->top>=0 && x->top<=6 && x->cap>=x->top && x->neg==0 &&
        BN_bn2binpad(x,raw,48)==48 && write(1,&x->top,4)==4 && write(1,&x->cap,4)==4 &&
        write(1,&x->neg,4)==4 && write(1,raw,48)==48;
}
static int emit_group(const void *g) {
    for (int i=0;i<2;i++) {
        const Mont *m=slot(g,i?144:120);
        if (!m || !emit_bn(&m->rr) || !emit_bn(&m->n) ||
            write(1,m->n0,16)!=16 || write(1,&m->ri,4)!=4) return 0;
    }
    return emit_bn(slot(g,128)) && emit_bn(slot(g,64)) && emit_bn(slot(g,16)) &&
        emit_bn(slot(g,96)) && emit_bn(slot(g,104)) && write(1,(const unsigned char *)g+112,4)==4 &&
        write(1,(const unsigned char *)g+152,4)==4 && slot(g,160)==0;
}
static int distinct(const void *a,const void *b) {
    for (int i=0;i<2;i++) {
        const Mont *x=slot(a,i?144:120),*y=slot(b,i?144:120);
        if (!x || !y || x==y || x->rr.d==y->rr.d || x->n.d==y->n.d) return 0;
    }
    return a!=b;
}
int run_case(void) {
    void *g=EC_GROUP_new_by_curve_name(715),*copy=g?EC_GROUP_dup(g):0,*key=EC_KEY_new();
    if (!g || !copy || !key || !EC_KEY_set_group(key,g)) return 1;
    const void *attached=EC_KEY_get0_group(key);
    if (!attached || !distinct(g,copy) || !distinct(g,attached) || !distinct(copy,attached)) return 2;
    if (!emit_group(g) || !emit_group(copy) || !emit_group(attached)) return 3;
    EC_KEY_free(key);EC_GROUP_free(copy);EC_GROUP_free(g);
    return 0;
}
