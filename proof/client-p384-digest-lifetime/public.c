/* Original group and context functions, four native borrows, original inverse. */
typedef unsigned long size_t;
extern long read(int,void *,size_t), write(int,const void *,size_t);
extern void *EC_GROUP_new_by_curve_name(int), *BN_CTX_new(void), *BN_CTX_get(void *);
extern void EC_GROUP_free(void *), BN_CTX_free(void *), BN_CTX_start(void *), BN_CTX_end(void *);
extern void *BN_bin2bn(const unsigned char *,int,void *);
extern void BN_free(void *);
extern int BN_bn2binpad(const void *,unsigned char *,int);
extern int ossl_ec_group_do_inverse_ord(const void *,void *,const void *,void *);

static unsigned field(void *p,unsigned off) {
    unsigned value;
    __builtin_memcpy(&value,(unsigned char *)p+off,sizeof(value));
    return value;
}

int run_case(void) {
    unsigned char input[48],result[48];
    void *group=EC_GROUP_new_by_curve_name(715);
    if (!group) return 1;
    for (;;) {
        unsigned have=0;
        while (have<48) {
            long got=read(0,input+have,48-have);
            if (got==0 && !have) { EC_GROUP_free(group); return 0; }
            if (got<=0) return 2;
            have+=(unsigned)got;
        }
        void *context=BN_CTX_new(), *scalar=BN_bin2bn(input,48,0);
        if (!context || !scalar) return 3;
        BN_CTX_start(context);
        unsigned char *slots[4];
        for (int i=0;i<4;i++) {
            slots[i]=BN_CTX_get(context);
            if (!slots[i] || (size_t)slots[i]!=(size_t)slots[0]+24*(unsigned)i) return 4;
        }
        for (int i=0;i<24;i++) if (slots[2][i]) return 5;
        if (!ossl_ec_group_do_inverse_ord(group,slots[1],scalar,context)) return 6;
        for (int i=0;i<24;i++) if (slots[2][i]) return 7;
        if (field(context,24)!=4 || field(context,40)!=1 || field(context,48)!=4) return 8;
        if (BN_bn2binpad(slots[1],result,48)!=48 || write(1,result,48)!=48) return 9;
        BN_free(scalar); BN_CTX_end(context); BN_CTX_free(context);
    }
}
