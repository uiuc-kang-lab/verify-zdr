// Independently count the baseline backend's retired PCs in this test process.
// The caller checks the ELF pin before mapping the reviewed code and relocations.
#define _GNU_SOURCE
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <ucontext.h>
#include <unistd.h>

static unsigned char *image;
// Include repeated-string instructions once in the ISA count. The proof
// receipt records the iteration count for each public copy separately.
static volatile sig_atomic_t instructions, with_libc;
static uintptr_t previous;
static uintptr_t counted_start = 0x55140, counted_end = 0x5804f;
extern void measured9(void *target, const uintptr_t arguments[9]);
static void measured(void *target, void *dest, void *src, unsigned long flag) {
    uintptr_t args[9]={(uintptr_t)dest,(uintptr_t)src,flag,0,0,0};
    measured9(target,args);
}
extern char measured_return[];
__asm__(".text\n.global measured9\nmeasured9:\n"
        "mov %rdi,%rax\nmov %rsi,%r10\nmov 0(%r10),%rdi\nmov 8(%r10),%rsi\n"
        "mov 16(%r10),%rdx\nmov 24(%r10),%rcx\nmov 32(%r10),%r8\nmov 40(%r10),%r9\n"
        "pushq 64(%r10)\npushq 56(%r10)\npushq 48(%r10)\npushfq\norq $0x100,(%rsp)\npopfq\ncall *%rax\n"
        ".global measured_return\nmeasured_return:\nadd $24,%rsp\nret\n");

static void trace(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)info;
    ucontext_t *u = context;
    uintptr_t pc = u->uc_mcontext.gregs[REG_RIP];
    if (pc == (uintptr_t)measured_return) {
        u->uc_mcontext.gregs[REG_EFL] &= ~0x100;
    } else if (pc >= (uintptr_t)image + counted_start && pc < (uintptr_t)image + counted_end) {
        ++instructions; ++with_libc;
    } else if ((pc >= (uintptr_t)image+0xa8023 && pc < (uintptr_t)image+0xa8055)
               || (pc >= (uintptr_t)image+0xa807a && pc < (uintptr_t)image+0xa813e)) {
        if (pc!=previous) ++with_libc;
    } else if (pc < (uintptr_t)image || pc >= (uintptr_t)image + 0xbaa68) {
        _exit(3);
    }
    previous=pc;
}

static int detached(void) {
    _Alignas(32) unsigned char state[0x300], key[32], wire[1065], aad[32], tag[17], original[1065];
    void *(*initialize)(void *,void *)=(void *) (image+0x56ee0);
    counted_start=0x52c40;
    counted_end=0x58060;
    for (unsigned fixture=0; fixture<2; ++fixture) {
        for (unsigned i=0; i<sizeof(key); ++i) key[i]=fixture ? 47-i : 0;
        for (unsigned i=0; i<sizeof(aad); ++i) aad[i]=fixture ? 101+i : 0;
        for (unsigned i=0; i<sizeof(original); ++i) original[i]=fixture ? 17*i+3 : 0;
        const unsigned lengths[]={0,1065,30};
        for (unsigned j=0; j<3; ++j) {
            unsigned n=lengths[j], ad=n ? 0 : 32;
            memcpy(wire,original,n);
            unsigned char ciphertext[sizeof(wire)];
            for (unsigned mode=0; mode<3; ++mode) {
                memset(state,0,sizeof(state));
                initialize(state,key);
                memcpy(state+0x240,key,sizeof(key));
                state[0x240+48]=1;
                if (!mode) {
                    uintptr_t args[9]={(uintptr_t)tag,(uintptr_t)state,(uintptr_t)aad,ad,(uintptr_t)wire,n};
                    instructions=0;
                    measured9(image+0x54370,args);
                    if (tag[0]!=0) return 4;
                    memcpy(ciphertext,wire,n);
                } else {
                    memcpy(wire,ciphertext,n);
                    if (mode==2) tag[16]^=1;
                    uintptr_t args[9]={(uintptr_t)state,(uintptr_t)aad,ad,(uintptr_t)wire,n,(uintptr_t)(tag+1)};
                    instructions=0;
                    measured9(image+0x53980,args);
                    if (memcmp(wire,mode==1 ? original : ciphertext,n)) return 5;
                }
                printf("%d\n",instructions);
            }
        }
    }
    return 0;
}

static int provider(void) {
    _Alignas(32) unsigned char key[32], original[1065], aad[32], result[24], buf[1100], encrypted[1100];
    counted_start=0x50620; counted_end=0x58060;
    for(unsigned private_seed=0; private_seed<2;private_seed++) {
      for(unsigned i=0;i<32;i++) key[i]=aad[i]=private_seed?(77+i):0;
      for(unsigned i=0;i<1065;i++) original[i]=private_seed?(123+i):0;
      unsigned lengths[]={0,1065,30};
      for (unsigned k=0;k<3;k++) {
        unsigned n=lengths[k], ad=(n==0)?32:0;
        for (unsigned align=0;align<8;align++) {
          unsigned char *dest=buf+align;
          for (unsigned mode=0;mode<3;mode++) {
             uintptr_t args[9];
             if (!mode) {
                uintptr_t setup[]={ (uintptr_t)key, 9, (uintptr_t)aad,ad,(uintptr_t)original,n,(uintptr_t)dest,n+16,0 };
                memcpy(args,setup,sizeof(args)); instructions=with_libc=0;
                measured9(image+0x50970,args); memcpy(encrypted,dest,n+16);
             } else {
                if (mode==2) encrypted[n+15]^=1;
                uintptr_t setup[]={ (uintptr_t)result,(uintptr_t)key,9,(uintptr_t)aad,ad,(uintptr_t)encrypted,n+16,(uintptr_t)dest,n };
                memcpy(args,setup,sizeof(args)); instructions=with_libc=0;
                measured9(image+0x50620,args);
                if (result[0]!=(mode==2) || (mode==1 && memcmp(dest,original,n))) return 6;
             }
             printf("%u %u %u %d %d\n",k,align,mode,instructions,with_libc);
          }
        }
      }
    }
    return 0;
}

int main(int argc, char **argv) {
    struct stat file;
    if (argc < 2 || argc > 4) return 1;
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0 || fstat(fd,&file) || file.st_size < 0x9b2030) return 1;
    image = mmap(NULL,file.st_size,PROT_READ|PROT_WRITE,MAP_PRIVATE,fd,0);
    if (image == MAP_FAILED) return 1;
    close(fd);
    *(void **)(image+0x9b1940) = image+0x57a90;
    *(void **)(image+0x9b1ec8) = image+0xa8023;
    image[0x9b2029] = 1;
    if (argc>=3) {
        FILE *slots=fopen(argv[2],"r");
        unsigned long slot,target;
        if (!slots) return 1;
        while (fscanf(slots,"%lx %lx",&slot,&target)==2) {
            if (slot+8>(unsigned long)file.st_size || target>=(unsigned long)file.st_size) return 1;
            *(void **)(image+slot)=image+target;
        }
        fclose(slots);
        image[0x9b2028]=1;
    }
    if (mprotect(image,file.st_size,PROT_READ|PROT_EXEC)) return 1;
    struct sigaction action = {.sa_sigaction=trace, .sa_flags=SA_SIGINFO};
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGTRAP,&action,NULL)) return 1;
    if (argc==4) return strcmp(argv[3],"provider")==0 ? provider() : 1;
    if (argc==3) return detached();
    _Alignas(32) unsigned char state[576], key[32], block[64], tag[16];
    for (unsigned fixture=0; fixture<2; ++fixture) {
        for (unsigned i=0; i<sizeof(key); ++i) key[i]=fixture ? (unsigned char)(17*i+3) : 0;
        for (unsigned i=0; i<sizeof(block); ++i) block[i]=fixture ? (unsigned char)(211-3*i) : 0;
        unsigned groups,singles;
        while (scanf("%u %u",&groups,&singles)==2) {
            if (groups==0 && singles==0) break;
            if (groups>32 || singles>4) return 2;
            instructions=0;
            measured(image+0x56ee0,state,key,0);
            int setup=instructions;
            instructions=0;
            for (unsigned i=0; i<groups; ++i) measured(image+0x55790,state,block,0);
            for (unsigned i=0; i<singles; ++i) measured(image+0x551e0,state,block,0);
            int updates=instructions;
            instructions=0;
            measured(image+0x55cf0,tag,state,0);
            printf("%d %d %d\n",setup,updates,instructions);
        }
    }
    return 0;
}
