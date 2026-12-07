// Functional public vectors for the linked compressed setter and square root.
typedef unsigned long Size;
typedef struct BN BN;
typedef struct Group Group;
typedef struct Point Point;
typedef struct Context Context;
extern Group *EC_GROUP_new_by_curve_name(int);
extern Point *EC_POINT_new(const Group *);
extern Context *BN_CTX_new(void);
extern BN *BN_new(void), *BN_bin2bn(const unsigned char *,int,BN *);
extern int BN_bn2binpad(const BN *,unsigned char *,int);
extern BN *BN_mod_sqrt(BN *,const BN *,const BN *,Context *);
extern int EC_POINT_set_compressed_coordinates(const Group *,Point *,const BN *,int,Context *);
extern int EC_POINT_get_affine_coordinates(const Group *,const Point *,BN *,BN *,Context *);
extern int EC_POINT_is_on_curve(const Group *,const Point *,Context *);
extern long read(int,void *,Size),write(int,const void *,Size);

int run_case(void) {
    unsigned char packet[99],result[98];
    Group *g=EC_GROUP_new_by_curve_name(715);
    Point *point=EC_POINT_new(g);
    Context *ctx=BN_CTX_new();
    BN *x=BN_new(),*p=BN_new(),*u=BN_new(),*v=BN_new();
    if (!g || !point || !ctx || !x || !p || !u || !v) return 1;
    for (;;) {
        Size used=0;
        while (used<sizeof(packet)) {
            long n=read(0,packet+used,sizeof(packet)-used);
            if (!n && !used) return 0;
            if (n<=0) return 2;
            used+=(Size)n;
        }
        for (Size i=0;i<sizeof(result);i++) result[i]=0;
        if (!BN_bin2bn(packet+3,48,p) || !BN_bin2bn(packet+51,48,x)) return 3;
        if (packet[0]) {
            BN *root=BN_mod_sqrt(v,x,p,ctx);
            if (root) {
                if (root!=v || BN_bn2binpad(v,result+50,48)!=48) return 4;
                result[0]=1;
            }
        } else {
            int ok=EC_POINT_set_compressed_coordinates(g,point,x,packet[1],packet[2]?ctx:0);
            if (ok) {
                if (ok!=1 || EC_POINT_is_on_curve(g,point,ctx)!=1 ||
                    !EC_POINT_get_affine_coordinates(g,point,u,v,ctx) ||
                    BN_bn2binpad(u,result+2,48)!=48 || BN_bn2binpad(v,result+50,48)!=48)
                    return 5;
                result[0]=1;result[1]=1;
            }
        }
        if (write(1,result,sizeof(result))!=sizeof(result)) return 6;
    }
}
