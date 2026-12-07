// Included in the enrolled census helper, after peek(). Only fixed public
// categories are returned. None of the sampled addresses leave the process.
#include <sys/user.h>

static int worker_class(struct state *s) {
    struct user_regs_struct regs;
    if(ptrace(PTRACE_GETREGS,s->child,0,&regs)) return 0;
    uint64_t copy,search,main_id,leaf,height,size,page,minsig,aux,rseq_off;
    uint32_t rseq_size;
    unsigned char need;
#define GET(address,value) peek(s->child,(address),&(value),sizeof(value))
#define GLOBAL(off,value) GET(s->base+(off),value)
    if(!GLOBAL(0xeacb80,copy)||!GLOBAL(0xeacb90,search)||
       !GLOBAL(0xeb8c00,main_id)||!GLOBAL(0xeb8c58,need)||!GLOBAL(0xeb8c30,leaf)||
       !GLOBAL(0xeb8c38,height)||!GLOBAL(0xeb8c40,size)||!GLOBAL(0xeb8c60,page)||
       !GLOBAL(0xebe5f0,minsig)||!GLOBAL(0xebe5c8,aux)||
       !GLOBAL(0xeaaac0,rseq_off)||!GLOBAL(0xeaaab8,rseq_size)) return 0;
    // Include the page-contained EVEX implementation and other compiled IFUNC targets.
    static const uint32_t copies[]={0xdc6200,0xdc6240,0xdc3ac0,0xdc3b00,0xdc4240,0xdc4280,
                                    0xdc49b0,0xdc5140,0xdc5190,0xdc59c0,0xdc5a10};
    static const uint32_t searches[]={0xdcfa60,0xdcf480,0xdcf680,0xdcf880};
    unsigned char copy_class=0,search_class=0;
    for(size_t i=0;i<sizeof copies/sizeof *copies;i++)
        if(copy==s->base+copies[i]) copy_class=(unsigned char)(i+1);
    for(size_t i=0;i<sizeof searches/sizeof *searches;i++)
        if(search==s->base+searches[i]) search_class=(unsigned char)(i+1);
    int32_t cpu=-1;
    uint16_t leaf_size=0;
    uint64_t leaf_key=0,keys[4]={0};
    if(rseq_off==(uint64_t)-256 && !GET(regs.fs_base-252,cpu)) return 0;
    if(leaf && height==0 && size==1 &&
       (!GET(leaf+8,leaf_key)||!GET(leaf+0x21a,leaf_size))) return 0;
    if(aux && !GET(aux,keys)) return 0;
    s->report[5]=1;
    s->report[12]=copy_class;
    s->report[13]=search_class;
    s->report[14]=(main_id==1) | ((need==1)<<1) | ((page==4096)<<2) | ((minsig==3632)<<3)
        | ((rseq_size==28)<<4) | ((rseq_off==(uint64_t)-256)<<5) | ((cpu>=0)<<6);
    s->report[15]=(leaf && height==0 && size==1 && leaf_size==1 && leaf_key==regs.fs_base-56)
        | ((keys[0]==33 && keys[2]==51 && keys[3]==3632)<<1);
#undef GLOBAL
#undef GET
    return 1;
}
