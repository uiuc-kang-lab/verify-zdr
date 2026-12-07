// Observe native point storage after setting the affine coordinates of valid public points.
typedef unsigned long Size;
typedef struct { Size *limbs; int top, capacity, negative, flags; } BigNum;
extern long read(int,void *,Size);
extern long write(int,const void *,Size);
extern void *EC_GROUP_new_by_curve_name(int);
extern void EC_GROUP_free(void *);
extern void *EC_POINT_new(const void *);
extern void EC_POINT_free(void *);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern BigNum *BN_bin2bn(const unsigned char *,int,BigNum *);
extern int BN_bn2binpad(const BigNum *,unsigned char *,int);
extern void BN_free(BigNum *);
extern int EC_POINT_set_affine_coordinates(const void *,void *,const BigNum *,const BigNum *,void *);
extern int EC_POINT_is_on_curve(const void *,const void *,void *);
extern Size EC_POINT_point2oct(const void *,const void *,int,unsigned char *,Size,void *);

int run_case(void) {
    void *group=EC_GROUP_new_by_curve_name(715), *ctx=BN_CTX_new();
    if (!ctx || !group) return 1;
    for (;;) {
        unsigned char input[97], result[245];
        Size used=0;
        while (used<sizeof(input)) {
            long n=read(0,input+used,sizeof(input)-used);
            if (!n && !used) { BN_CTX_free(ctx); EC_GROUP_free(group); return 0; }
            if (n<=0) return 2;
            used+=(Size)n;
        }
        if (input[0]!=4) return 3;
        void *point=EC_POINT_new(group);
        BigNum *x=BN_bin2bn(input+1,48,(BigNum *)0);
        BigNum *y=BN_bin2bn(input+49,48,(BigNum *)0);
        if (!point || !x || !y) return 4;
        if (EC_POINT_set_affine_coordinates(group,point,x,y,ctx)!=1 ||
            EC_POINT_is_on_curve(group,point,ctx)!=1) return 5;
        for (int i=0;i<3;i++) {
            BigNum *coord=*(BigNum **)((unsigned char *)point+16+8*i);
            if (!coord || coord->negative || coord->top<0 || coord->top>6 || coord->top>coord->capacity) return 6;
            if (BN_bn2binpad(coord,result+i*49+1,48)!=48) return 7;
            result[i*49]=(unsigned char)coord->top;
        }
        result[147]=(unsigned char)*(int *)((unsigned char *)point+40);
        if (EC_POINT_point2oct(group,point,4,result+148,97,ctx)!=97) return 8;
        if (write(1,result,sizeof(result))!=(long)sizeof(result)) return 9;
        BN_free(y); BN_free(x); EC_POINT_free(point);
    }
}
