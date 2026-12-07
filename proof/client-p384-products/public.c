// Only public positive scalar arithmetic. Calls original image symbols through
// the existing public fixture loader; no signature/acceptance primitive is replaced.
typedef unsigned long size_type;
extern long read(int,void *,size_type);
extern long write(int,const void *,size_type);
extern void *EC_GROUP_new_by_curve_name(int);
extern const void *EC_GROUP_get0_order(const void *);
extern void EC_GROUP_free(void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern void *BN_bin2bn(const unsigned char *,int,void *);
extern int BN_mul(void *,const void *,const void *,void *);
extern int BN_mod_mul(void *,const void *,const void *,const void *,void *);
extern int BN_bn2binpad(const void *,unsigned char *,int);
extern int BN_is_negative(const void *);
extern void BN_free(void *);

int run_case(void){
    void *group=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    if(!group || !ctx)return 1;
    const void *order=EC_GROUP_get0_order(group);
    if(!order)return 2;
    for(;;){
        unsigned char in[96],out[192];size_type k=0;
        while(k<sizeof(in)){
            long n=read(0,in+k,sizeof(in)-k);
            if(!n && !k){BN_CTX_free(ctx);EC_GROUP_free(group);return 0;}
            if(n<=0)return 3;
            k+=(size_type)n;
        }
        void *a=BN_bin2bn(in,48,0),*w=BN_bin2bn(in+48,48,0),*p=BN_bin2bn(in,48,0);
        if(!a || !w || !p)return 4;
        if(!BN_mul(p,a,w,ctx) || BN_is_negative(p) || BN_bn2binpad(p,out,96)!=96)return 5;
        if(!BN_mod_mul(p,a,w,order,ctx) || BN_is_negative(p) || BN_bn2binpad(p,out+96,48)!=48)return 6;
        if(!BN_mod_mul(w,a,w,order,ctx) || BN_is_negative(w) || BN_bn2binpad(w,out+144,48)!=48)return 7;
        if(write(1,out,sizeof(out))!=(long)sizeof(out))return 8;
        BN_free(a);BN_free(w);BN_free(p);
    }
}
