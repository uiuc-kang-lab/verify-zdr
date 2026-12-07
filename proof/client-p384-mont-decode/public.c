// Public arithmetic only, called via the selected image's original symbols.
typedef unsigned long word;
typedef struct { word *d;int top,dmax,neg,flags; } BN;
extern long read(int,void *,word),write(int,const void *,word);
extern void *BN_CTX_new(void),*BN_MONT_CTX_new(void);
extern void BN_MONT_CTX_free(void *),BN_CTX_free(void *),BN_free(BN *);
extern BN *BN_bin2bn(const unsigned char *,int,BN *),*bn_wexpand(BN *,int);
extern int BN_bn2binpad(const BN *,unsigned char *,int),BN_MONT_CTX_set(void *,const BN *,void *);
extern int bn_from_montgomery_word(BN *,BN *,void *);
extern int bn_from_mont_fixed_top(BN *,const BN *,void *,void *);
extern int BN_from_montgomery(BN *,const BN *,void *,void *);
static BN *fresh(const unsigned char *x,word used){
    BN *b=BN_bin2bn(x,96,0);
    if(!b || used>12 || used<(word)b->top || !bn_wexpand(b,12))return 0;
    for(int i=b->top;i<12;i++)b->d[i]=(word)i<used?0:0x53414d504c450011UL+(word)i;
    b->top=(int)used;return b;
}
int run_case(void){
    void *ctx=BN_CTX_new();if(!ctx)return 1;
    for(;;){
        struct {word top;unsigned char m[48],x[96];} in;
        unsigned char out[5*50+1];word k=0;
        while(k<sizeof(in)){
            long n=read(0,(unsigned char *)&in+k,sizeof(in)-k);
            if(!n && !k){BN_CTX_free(ctx);return 0;}if(n<=0)return 2;k+=(word)n;
        }
        void *mont=BN_MONT_CTX_new();BN *mod=BN_bin2bn(in.m,48,0);
        if(!mont || !mod || !BN_MONT_CTX_set(mont,mod,ctx))return 3;
        for(int mode=0;mode<5;mode++){
            BN *src=fresh(in.x,in.top),*other=BN_bin2bn(in.m,48,0);
            BN *dst=(mode==2 || mode==4)?src:other;
            if(!src || !other)return 4;
            int ok=mode==0?bn_from_montgomery_word(dst,src,mont):mode<=2?bn_from_mont_fixed_top(dst,src,mont,ctx):BN_from_montgomery(dst,src,mont,ctx);
            if(!ok || BN_bn2binpad(dst,out+50*mode,48)!=48)return 5;
            out[50*mode+48]=(unsigned char)dst->top;out[50*mode+49]=(unsigned char)dst->neg;
            if(!mode){
                if(src->top!=12)return 6;word any=0;
                for(int j=0;j<12;j++)any|=src->d[j];out[250]=(unsigned char)(any!=0);
            }
            BN_free(src);BN_free(other);
        }
        if(write(1,out,sizeof(out))!=(long)sizeof(out))return 7;
        BN_MONT_CTX_free(mont);BN_free(mod);
    }
}
