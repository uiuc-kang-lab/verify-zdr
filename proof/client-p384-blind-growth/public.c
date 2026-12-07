/* Predetermined public integers exercise normal successful BIGNUM and pool
   allocation APIs. Only the deterministic number of completed cases is emitted. */
typedef unsigned long usize;
extern void *BN_new(void),*BN_secure_new(void),*BN_CTX_new(void);
extern void BN_free(void *), BN_CTX_start(void *), BN_CTX_end(void *), BN_CTX_free(void *);
extern void *BN_CTX_get(void *),*BN_bin2bn(const unsigned char *,int,void *),*bn_wexpand(void *,int);
extern int BN_bn2binpad(const void *,unsigned char *,int);
extern long write(int,const void *,usize);

static usize data_address(const void *number) {
    usize value;
    __builtin_memcpy(&value,number,sizeof(value));
    return value;
}

static int field(const void *number, usize offset) {
    int value;
    __builtin_memcpy(&value,(const unsigned char *)number+offset,sizeof(value));
    return value;
}

static int expand(int words, int secure) {
    unsigned char original[96], actual[96];
    for(int i=0;i<96;i++) original[i]=(unsigned char)(1+((i*13+words)%240));
    void *n=secure?BN_secure_new():BN_new();
    if(!n || (words && !BN_bin2bn(original,words*8,n)))return 0;
    usize old=data_address(n);
    if(bn_wexpand(n,12)!=n || data_address(n)==old || field(n,12)<12)return 0;
    if(BN_bn2binpad(n,actual,96)!=96)return 0;
    for(int i=0;i<96;i++) {
        int j=i-96+words*8;
        if(actual[i]!=(j<0?0:original[j]))return 0;
    }
    BN_free(n);
    return 1;
}

static int pool(int preexisting) {
    void *ctx=BN_CTX_new();
    if(!ctx)return 0;
    BN_CTX_start(ctx);
    for(int i=0;i<preexisting;i++)if(!BN_CTX_get(ctx))return 0;
    BN_CTX_start(ctx);
    void *a=BN_CTX_get(ctx);
    if(!a || bn_wexpand(a,12)!=a)return 0;
    usize data=data_address(a);
    BN_CTX_start(ctx);
    void *b=BN_CTX_get(ctx);
    if(!b || a==b)return 0;
    BN_CTX_end(ctx);
    BN_CTX_end(ctx);
    BN_CTX_start(ctx);
    void *again=BN_CTX_get(ctx);
    if(again!=a || data_address(again)!=data || field(again,12)<12 || field(again,8)!=0)return 0;
    BN_CTX_end(ctx);
    BN_CTX_end(ctx);
    BN_CTX_free(ctx);
    return 1;
}

int run_case(void) {
    unsigned char counts[2]={0,0};
    for(int secure=0;secure<2;secure++)for(int words=0;words<12;words++) {
        if(!expand(words,secure))return 2;
        counts[0]++;
    }
    for(int i=16;i<32;i++) {
        if(!pool(i))return 3;
        counts[1]++;
    }
    return write(1,counts,sizeof(counts))==sizeof(counts)?0:4;
}
