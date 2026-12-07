// Ordinary named-group contexts and public scalars of all six normalized widths.
typedef unsigned long U;
typedef struct {U *d; int top,capacity,negative,flags;} BN;
extern void *EC_GROUP_new_by_curve_name(int);
extern void *EC_GROUP_dup(const void *);
extern void EC_GROUP_free(void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern BN *BN_new(void);
extern void BN_free(BN *);
extern BN *BN_bin2bn(const unsigned char *,int,BN *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern int bn_to_mont_fixed_top(BN *,const BN *,void *,void *);
extern long write(int,const void *,U);

static int emit_bn(BN *value) {
    unsigned char out[50];
    if (value->top<0 || value->top>value->capacity || value->top>6 || value->negative<0 || value->negative>1)
        return 0;
    out[0]=(unsigned char)value->top;
    out[1]=(unsigned char)value->negative;
    return BN_bn2binpad(value,out+2,48)==48 && write(1,out,50)==50;
}

static int observe(void *group,void *ctx,BN *base,BN *residue) {
    unsigned char *mont=*(unsigned char **)((unsigned char *)group+144);
    if (!mont || !emit_bn((BN *)(mont+24)) || !emit_bn((BN *)mont) || write(1,mont+72,8)!=8) return 0;
    for (int width=1;width<=6;width++) {
        unsigned char bytes[48];
        for (int i=0;i<48;i++) bytes[i]=0;
        bytes[47-8*(width-1)]=1;
        if (BN_bin2bn(bytes,48,base)!=base || base->top!=width || base->negative
            || !bn_to_mont_fixed_top(residue,base,mont,ctx) || !emit_bn(residue)) return 0;
    }
    return 1;
}

int run_case(void) {
    void *group=EC_GROUP_new_by_curve_name(715);
    void *copy=group ? EC_GROUP_dup(group) : (void *)0;
    void *ctx=BN_CTX_new();
    BN *base=BN_new(), *residue=BN_new();
    int ok=copy && ctx && base && residue && observe(group,ctx,base,residue) && observe(copy,ctx,base,residue);
    BN_free(base); BN_free(residue); BN_CTX_free(ctx); EC_GROUP_free(copy); EC_GROUP_free(group);
    return ok ? 0 : 1;
}
