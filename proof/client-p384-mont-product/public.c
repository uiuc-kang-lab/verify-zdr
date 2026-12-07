// A public arithmetic harness linked to the original executable's load segments.
typedef unsigned long word;
extern long read(int,void *,word);
extern long write(int,const void *,word);
extern int bn_mul_mont(word *,const word *,const word *,const word *,const word *,int);
extern void *BN_CTX_new(void),*BN_MONT_CTX_new(void);
extern void BN_CTX_free(void *),BN_MONT_CTX_free(void *),BN_free(void *);
extern void *BN_bin2bn(const unsigned char *,int,void *);
extern int BN_bn2binpad(const void *,unsigned char *,int);
extern int BN_MONT_CTX_set(void *,const void *,void *);
extern int BN_mod_mul_montgomery(void *,const void *,const void *,void *,void *);
extern int bn_to_mont_fixed_top(void *,const void *,void *,void *);
extern int BN_from_montgomery(void *,const void *,void *,void *);
extern int BN_is_negative(const void *);
static void reverse(unsigned char *out,const word *a){
    const unsigned char *b=(const unsigned char *)a;
    for(int i=0;i<48;i++)out[i]=b[47-i];
}
int run_case(void){
    void *ctx=BN_CTX_new();
    if(!ctx)return 1;
    for(;;){
        struct {word mode,n0,m[6],a[6],b[6];} in;
        word k=0,distinct[6],*a=in.a,*b=in.b,*out=distinct;
        while(k<sizeof(in)){
            long n=read(0,(unsigned char *)&in+k,sizeof(in)-k);
            if(!n && !k){BN_CTX_free(ctx);return 0;}
            if(n<=0)return 2;
            k+=(word)n;
        }
        if(in.mode>=3)b=a;
        if(in.mode==1 || in.mode==4)out=a;
        if(in.mode==2)out=b;
        unsigned char m_be[48],a_be[48],b_be[48],result[192];
        reverse(m_be,in.m);reverse(a_be,a);reverse(b_be,b);
        if(!bn_mul_mont(out,a,b,in.m,&in.n0,6))return 3;
        reverse(result,out);
        void *m=BN_bin2bn(m_be,48,0),*x=BN_bin2bn(a_be,48,0),*y=BN_bin2bn(b_be,48,0);
        void *d=BN_bin2bn(a_be,48,0),*mont=BN_MONT_CTX_new();
        if(!m || !x || !y || !d || !mont || !BN_MONT_CTX_set(mont,m,ctx))return 4;
        void *l=x,*r=in.mode>=3?x:y;
        void *o=(in.mode==1 || in.mode==4)?l:(in.mode==2?r:d);
        if(!BN_mod_mul_montgomery(o,l,r,mont,ctx) || BN_is_negative(o) || BN_bn2binpad(o,result+48,48)!=48)return 5;
        void *original=BN_bin2bn(a_be,48,0);
        if(!original || !bn_to_mont_fixed_top(d,original,mont,ctx) || BN_is_negative(d) || BN_bn2binpad(d,result+96,48)!=48)return 7;
        if(!BN_from_montgomery(d,d,mont,ctx) || BN_is_negative(d) || BN_bn2binpad(d,result+144,48)!=48)return 8;
        BN_free(original);
        if(write(1,result,sizeof(result))!=(long)sizeof(result))return 6;
        BN_MONT_CTX_free(mont);BN_free(m);BN_free(x);BN_free(y);BN_free(d);
    }
}
