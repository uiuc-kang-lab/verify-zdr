/* One fixed-size public group-addition example per process, using the original
   group, point, conversion and arithmetic methods from the selected client. */
typedef unsigned long usize;
extern long read(int,void*,usize), write(int,const void*,usize);
extern void *EC_GROUP_new_by_curve_name(int), *EC_POINT_new(const void*), *BN_CTX_new(void), *BN_new(void);
extern void *BN_bin2bn(const unsigned char*,int,void*);
extern int BN_bn2binpad(const void*,unsigned char*,int);
extern int EC_POINT_is_on_curve(const void*,const void*,void*), EC_POINT_is_at_infinity(const void*,const void*);
extern int EC_POINT_set_to_infinity(const void*,void*), EC_POINT_add(const void*,void*,const void*,const void*,void*);
extern int EC_POINT_set_Jprojective_coordinates_GFp(const void*,void*,const void*,const void*,const void*,void*);
extern int EC_POINT_get_affine_coordinates(const void*,const void*,void*,void*,void*);
extern int ossl_ec_GFp_mont_field_decode(const void*,void*,const void*,void*);
static int set_point(void *g,void *point,void *ctx,const unsigned char *xyz,int infinity) {
    if (infinity) return EC_POINT_set_to_infinity(g,point);
    void *x=BN_bin2bn(xyz,48,0), *y=BN_bin2bn(xyz+48,48,0), *z=BN_bin2bn(xyz+96,48,0);
    return x && y && z && EC_POINT_set_Jprojective_coordinates_GFp(g,point,x,y,z,ctx)
           && EC_POINT_is_on_curve(g,point,ctx)==1;
}
int run_case(void) {
    unsigned char in[292], result[146]={0};
    for (usize i=0;i<sizeof(in);) {
        long n=read(0,in+i,sizeof(in)-i);
        if (n<=0) return 1;
        i+=(usize)n;
    }
    void *g=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    if (!g || !ctx) return 2;
    void *a=EC_POINT_new(g),*b=EC_POINT_new(g),*out=EC_POINT_new(g);
    if (!a || !b || !out || !set_point(g,a,ctx,in+4,in[0]) || !set_point(g,b,ctx,in+148,in[1])) return 3;
    if (in[2]) b=a;
    if (in[3]==1) out=a;
    else if (in[3]==2) out=b;
    if (EC_POINT_add(g,out,a,b,ctx)!=1 || EC_POINT_is_on_curve(g,out,ctx)!=1) return 4;
    result[0]=(unsigned char)EC_POINT_is_at_infinity(g,out);
    void *x=BN_new(),*y=BN_new(),*z=BN_new();
    if (!x || !y || !z) return 5;
    if (!result[0] && (!EC_POINT_get_affine_coordinates(g,out,x,y,ctx) ||
        BN_bn2binpad(x,result+2,48)!=48 || BN_bn2binpad(y,result+50,48)!=48)) return 6;
    result[1]=(unsigned char)*(const int*)((const unsigned char*)out+40);
    if (!ossl_ec_GFp_mont_field_decode(g,z,((const void*const*)out)[4],ctx) ||
        BN_bn2binpad(z,result+98,48)!=48) return 7;
    return write(1,result,sizeof(result))==sizeof(result)?0:8;
}
