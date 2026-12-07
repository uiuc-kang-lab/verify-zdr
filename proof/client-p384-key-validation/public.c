// Snapshot only live public key fields across the real linked EC_KEY_check_key.
typedef unsigned long Size;
typedef unsigned char Byte;
typedef struct {Size *words; int top,capacity,negative,flags;} BN;
typedef struct {void *method; int nid; BN *coord[3]; int unit_z;} Point;
extern long read(int,void *,Size);
extern long write(int,const void *,Size);
extern void *EC_GROUP_new_by_curve_name(int);
extern const void *EC_KEY_get0_group(const void *);
extern const Point *EC_KEY_get0_public_key(const void *);
extern const void *EC_KEY_get0_private_key(const void *);
extern void *EC_GROUP_get0_cofactor(const void *);
extern int BN_is_one(const void *);
extern void *EC_KEY_new(void);
extern int EC_KEY_set_group(void *,const void *);
extern int EC_KEY_set_public_key(void *,const void *);
extern int EC_KEY_check_key(const void *);
extern void EC_KEY_free(void *);
extern Point *EC_POINT_new(const void *);
extern void EC_POINT_free(void *);
extern int EC_POINT_oct2point(const void *,void *,const Byte *,Size,void *);
extern int EC_POINT_get_affine_coordinates(const void *,const void *,BN *,BN *,void *);
extern BN *BN_new(void);
extern void BN_free(BN *);
extern int BN_bn2binpad(const BN *,Byte *,int);
extern void *BN_CTX_new(void);
extern void BN_CTX_free(void *);
extern void EC_GROUP_free(void *);

int run_case(void) {
    void *g=EC_GROUP_new_by_curve_name(715),*ctx=BN_CTX_new();
    if (!g || !ctx) return 1;
    for (;;) {
        Byte row[98],result[98],before[3][48],current[48];
        Size have=0;
        while (have<sizeof(row)) {
            long n=read(0,row+have,sizeof(row)-have);
            if (n==0 && have==0) { EC_GROUP_free(g); BN_CTX_free(ctx); return 0; }
            if (n<=0) return 2;
            have+=(Size)n;
        }
        Size size=row[0];
        if (size!=49 && size!=97) return 3;
        Point *source=EC_POINT_new(g);
        void *key=EC_KEY_new();
        BN *x=BN_new(),*y=BN_new();
        if (!source || !key || !x || !y || !EC_POINT_oct2point(g,source,row+1,size,ctx) ||
            !EC_KEY_set_group(key,g) || !EC_KEY_set_public_key(key,source)) return 4;
        const Point *point=EC_KEY_get0_public_key(key);
        const void *group=EC_KEY_get0_group(key);
        if (!point || !group || point==source || group==g || point->unit_z!=1 ||
            EC_KEY_get0_private_key(key) || !BN_is_one(EC_GROUP_get0_cofactor(group))) return 5;
        BN *saved[3]; Size *data[3]; int tops[3];
        for (int j=0;j<3;j++) {
            saved[j]=point->coord[j];data[j]=saved[j]->words;tops[j]=saved[j]->top;
            if (saved[j]->negative || BN_bn2binpad(saved[j],before[j],48)!=48) return 6;
        }
        if (EC_KEY_check_key(key)!=1 || EC_KEY_get0_public_key(key)!=point ||
            EC_KEY_get0_group(key)!=group || EC_KEY_get0_private_key(key) || point->unit_z!=1) return 7;
        for (int j=0;j<3;j++) {
            BN *now=point->coord[j];
            if (now!=saved[j] || now->words!=data[j] || now->top!=tops[j] || now->negative ||
                BN_bn2binpad(now,current,48)!=48) return 8;
            for (int i=0;i<48;i++) if (current[i]!=before[j][i]) return 9;
        }
        if (!EC_POINT_get_affine_coordinates(group,point,x,y,ctx) || x->negative || y->negative ||
            BN_bn2binpad(x,result+2,48)!=48 || BN_bn2binpad(y,result+50,48)!=48) return 10;
        result[0]=(Byte)x->top;result[1]=(Byte)y->top;
        if (write(1,result,sizeof(result))!=(long)sizeof(result)) return 11;
        EC_KEY_free(key);EC_POINT_free(source);BN_free(x);BN_free(y);
    }
}
