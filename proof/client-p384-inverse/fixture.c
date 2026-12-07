// The runner resolves each external entry to its unmodified PT_LOAD address.
typedef unsigned long Size;
typedef struct BigNum BN;
extern long read(int,void *,Size);
extern long write(int,const void *,Size);
extern void *EC_GROUP_new_by_curve_name(int);
extern void EC_GROUP_free(void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern BN *BN_new(void);
extern BN *BN_bin2bn(const unsigned char *,int,BN *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern void BN_free(BN *);
extern int ossl_ec_group_do_inverse_ord(const void *,BN *,const BN *,void *);

int run_case(void) {
    unsigned char input[48],output[48];
    void *group=EC_GROUP_new_by_curve_name(715), *ctx=BN_CTX_new();
    BN *s=BN_new(), *inverse=BN_new();
    if (!group || !ctx || !s || !inverse) return 1;
    for (;;) {
        Size have=0;
        while (have<sizeof(input)) {
            long count=read(0,input+have,sizeof(input)-have);
            if (count==0 && have==0) goto done;
            if (count<=0) return 2;
            have+=(Size)count;
        }
        if (BN_bin2bn(input,48,s)!=s || !ossl_ec_group_do_inverse_ord(group,inverse,s,ctx)) return 3;
        if (BN_bn2binpad(inverse,output,48)!=48 || write(1,output,48)!=48) return 4;
    }
done:
    BN_free(s); BN_free(inverse); BN_CTX_free(ctx); EC_GROUP_free(group);
    return 0;
}
