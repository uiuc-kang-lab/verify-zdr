// Public arithmetic in the ordinary named group on the selected client.
typedef unsigned long word;
typedef struct {word *d;int top,dmax,neg,flags;} BN;
extern long read(int,void *,word),write(int,const void *,word);
extern void *BN_CTX_new(void),*EC_GROUP_new_by_curve_name(int);
extern void BN_CTX_free(void *),EC_GROUP_free(void *),BN_free(BN *);
extern BN *BN_bin2bn(const unsigned char *,int,BN *),*BN_dup(const BN *),*BN_new(void);
extern int BN_bn2binpad(const BN *,unsigned char *,int),BN_sub_word(BN *,word);
extern int BN_mod_exp_mont(BN *,const BN *,const BN *,const BN *,void *,void *);
extern int BN_to_montgomery(BN *,const BN *,void *,void *);
extern int ossl_ec_GFp_mont_field_inv(const void *,BN *,const BN *,void *);
extern void BN_set_flags(BN *,int),ERR_clear_error(void);
int run_case(void){
    void *group=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    if(!group || !ctx)return 1;
    BN *field=*(BN **)((unsigned char *)group+64);void *mont=*(void **)((unsigned char *)group+120);
    for(;;){
        unsigned char in[50],out[148];word k=0;
        while(k<sizeof(in)){
            long n=read(0,in+k,sizeof(in)-k);
            if(!n && !k){BN_CTX_free(ctx);EC_GROUP_free(group);return 0;}
            if(n<=0)return 2;k+=(word)n;
        }
        BN *m=BN_dup(field),*e=BN_dup(field),*a=BN_bin2bn(in+2,48,0),*a2=BN_dup(a),*tmp=BN_new(),*d=BN_new();
        if(!m || !e || !a || !a2 || !tmp || !d || !BN_sub_word(e,2))return 3;
        if(in[0]&1)BN_set_flags(e,4);
        if(in[0]&2){BN_set_flags(a,4);BN_set_flags(a2,4);}
        if(in[0]&4)BN_set_flags(m,4);
        BN *out1=in[1]?a:tmp,*out2=in[1]?a2:d;
        if(!BN_mod_exp_mont(out1,a,e,m,ctx,mont) || BN_bn2binpad(out1,out+4,48)!=48)return 4;
        out[0]=(unsigned char)out1->top;out[1]=(unsigned char)out1->neg;
        out[2]=(unsigned char)ossl_ec_GFp_mont_field_inv(group,out2,a2,ctx);
        out[3]=(unsigned char)out2->top;
        if(out2->neg || BN_bn2binpad(out2,out+52,48)!=48)return 5;
        if(!BN_to_montgomery(out2,out2,mont,ctx) || !BN_to_montgomery(out2,out2,mont,ctx) || BN_bn2binpad(out2,out+100,48)!=48)return 6;
        if(write(1,out,sizeof(out))!=(long)sizeof(out))return 7;
        ERR_clear_error();BN_free(m);BN_free(e);BN_free(a);BN_free(a2);BN_free(tmp);BN_free(d);
    }
}
