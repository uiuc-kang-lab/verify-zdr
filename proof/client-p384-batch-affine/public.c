/* Exercise the selected group's actual indirect batch method on public data. */
typedef unsigned long count;
extern long read(int,void *,count),write(int,const void *,count);
extern void *BN_new(void), *BN_bin2bn(const unsigned char *,int,void *), *BN_CTX_new(void);
extern int BN_bn2binpad(const void *,unsigned char *,int);
extern void *EC_GROUP_new_by_curve_name(int), *EC_KEY_new(void), *EC_POINT_new(const void *);
extern int EC_KEY_set_group(void *,const void *);
extern const void *EC_KEY_get0_group(const void *);
extern int EC_POINT_set_Jprojective_coordinates_GFp(const void *,void *,const void *,const void *,const void *,void *);
extern int EC_POINT_set_to_infinity(const void *,void *), EC_POINT_is_on_curve(const void *,const void *,void *);
extern int ossl_ec_GFp_mont_field_decode(const void *,void *,const void *,void *);

static int input(unsigned char *p,count n) {
    while(n) {
        long got=read(0,p,n);
        if(got<=0) return 0;
        p+=got; n-=(count)got;
    }
    return 1;
}

int run_case(void) {
    unsigned char n, req[145], ans[16*145];void *points[16];
    if(!input(&n,1)||n>16)return 1;
    void *key=EC_KEY_new(), *src=EC_GROUP_new_by_curve_name(715), *ctx=BN_CTX_new();
    if(!key||!src||!ctx||!EC_KEY_set_group(key,src))return 2;
    const unsigned char *group=EC_KEY_get0_group(key);
    void *x=BN_new(),*y=BN_new(),*z=BN_new();
    if(!group||!x||!y||!z)return 3;
    const unsigned char *method=*(const unsigned char *const *)group;
    typedef int (*batch_fn)(const void *,count,void **,void *);
    batch_fn batch=*(batch_fn const *)(method+216);
    if((count)batch!=0x3d4800UL)return 4;
    for(unsigned i=0;i<n;i++) {
        if(!input(req,sizeof(req)))return 5;
        points[i]=EC_POINT_new(group);
        if(!points[i]||!BN_bin2bn(req+1,48,x)||!BN_bin2bn(req+49,48,y)||!BN_bin2bn(req+97,48,z)||
           !EC_POINT_set_Jprojective_coordinates_GFp(group,points[i],x,y,z,ctx)||
           EC_POINT_is_on_curve(group,points[i],ctx)!=1)return 6;
        /* Preserve distinctive public X,Y even when setting the point to infinity. */
        if(req[0]&&!EC_POINT_set_to_infinity(group,points[i]))return 7;
    }
    if(batch(group,n,points,ctx)!=1)return 8;
    for(unsigned i=0;i<n;i++) {
        unsigned char *pt=points[i], *out=ans+145*i;
        if(EC_POINT_is_on_curve(group,pt,ctx)!=1)return 9;
        out[0]=(unsigned char)*(unsigned *)(pt+40);
        for(unsigned j=0;j<3;j++) {
            const void *coordinate=*(void *const *)(pt+16+8*j);
            if(!ossl_ec_GFp_mont_field_decode(group,x,coordinate,ctx)||BN_bn2binpad(x,out+1+48*j,48)!=48)return 10;
        }
    }
    return write(1,ans,145*n)==145*n?0:11;
}
