/* Enter the linked public doubler on a known projective public point. */
typedef unsigned long count;
extern long read(int,void *,count),write(int,const void *,count);
extern void *BN_new(void), *BN_bin2bn(const unsigned char *,int,void *), *BN_CTX_new(void);
extern int BN_bn2binpad(const void *,unsigned char *,int);
extern void *EC_GROUP_new_by_curve_name(int), *EC_KEY_new(void), *EC_POINT_new(const void *);
extern int EC_KEY_set_group(void *,const void *);
extern const void *EC_KEY_get0_group(const void *);
extern int EC_POINT_set_Jprojective_coordinates_GFp(const void *,void *,const void *,const void *,const void *,void *);
extern int EC_POINT_set_to_infinity(const void *,void *),EC_POINT_is_at_infinity(const void *,const void *);
extern int EC_POINT_is_on_curve(const void *,const void *,void *), EC_POINT_dbl(const void *,void *,const void *,void *);
extern int EC_POINT_get_affine_coordinates(const void *,const void *,void *,void *,void *);
extern int ossl_ec_GFp_mont_field_decode(const void *,void *,const void *,void *);

int run_case(void) {
    unsigned char req[146],ans[242]={0};
    count n=0;
    while(n<sizeof(req)) {
        long read_n=read(0,req+n,sizeof(req)-n);
        if(read_n<=0) return 1;
        n+=(count)read_n;
    }
    void *key=EC_KEY_new(), *src=EC_GROUP_new_by_curve_name(715), *ctx=BN_CTX_new();
    if(!key||!src||!ctx||!EC_KEY_set_group(key,src)) return 2;
    const unsigned char *group=EC_KEY_get0_group(key);
    if(!group||!*(const unsigned *)(group+112)) return 3;
    unsigned char *in=EC_POINT_new(group), *out=req[1]?in:EC_POINT_new(group);
    void *x=BN_bin2bn(req+2,48,0),*y=BN_bin2bn(req+50,48,0),*z=BN_bin2bn(req+98,48,0);
    if(!in||!out||!x||!y||!z) return 4;
    if(req[0]) {
        if(!EC_POINT_set_to_infinity(group,in)) return 5;
    } else if(!EC_POINT_set_Jprojective_coordinates_GFp(group,in,x,y,z,ctx)||
              EC_POINT_is_on_curve(group,in,ctx)!=1) return 6;
    ans[0]=!!*(unsigned *)(in+40);
    if(EC_POINT_dbl(group,out,in,ctx)!=1||*(unsigned *)(out+40)!=0) return 7;
    if(EC_POINT_is_at_infinity(group,out)) {
        if(EC_POINT_get_affine_coordinates(group,out,x,0,ctx)) return 8;
    } else {
        ans[1]=1;
        if(EC_POINT_is_on_curve(group,out,ctx)!=1||!EC_POINT_get_affine_coordinates(group,out,x,y,ctx)||
           BN_bn2binpad(x,ans+2,48)!=48||BN_bn2binpad(y,ans+50,48)!=48) return 9;
        for(int i=0;i<3;i++) {
            const void *coord=*(void *const *)(out+16+8*i);
            if(!ossl_ec_GFp_mont_field_decode(group,x,coord,ctx)||
               BN_bn2binpad(x,ans+98+i*48,48)!=48) return 10;
        }
    }
    return write(1,ans,sizeof(ans))==sizeof(ans)?0:11;
}
