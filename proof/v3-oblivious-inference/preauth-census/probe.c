#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/audit.h>
#include <linux/futex.h>
#include <linux/prctl.h>
#include <linux/mman.h>
#include <openssl/sha.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#if !defined(__x86_64__) || defined(__ILP32__)
#error this probe audits the x86-64 syscall ABI only
#endif

#define CLIENT "/opt/v3/nitro-framed-client"
#define POLICY "/opt/v3/policy.json"
#define MAXFD 1024
#define EVENTS 1024
enum { NONE, INPUT, NULLDEV, FRAME, MAPS, CONFIG, RNG, NET, EXE, MISSING_SSL_CONFIG };
enum { OK, LAUNCH, STOP, OP, ARG, EARLY_EXIT, LIMIT, SITE };
static const unsigned char pin[32]={
    0xf9,0x55,0x0d,0xd6,0x51,0x1e,0x34,0x1c,0x77,0x45,0x27,0x2b,0x60,0xd0,0x46,0x7b,
    0xa2,0x77,0x9d,0xbe,0xb1,0x0a,0xb2,0xcd,0x26,0x63,0xff,0x69,0xd5,0x79,0x33,0xbe};
struct state {
    pid_t child;
    struct stat exe, pipe;
    int executable, port, connected, policy_read;
    unsigned char fd[MAXFD], report[16+4*EVENTS];
    unsigned count;
    unsigned long base;
};
struct event { int nr, fd, cls, newcls; };
static int exact_image(int fd,struct stat *sb) {
    unsigned char buf[16384],out[32];
    SHA256_CTX hash;
    if(fstat(fd,sb)||!S_ISREG(sb->st_mode)||sb->st_size!=16321680||!SHA256_Init(&hash)) return 0;
    ssize_t n;
    while((n=read(fd,buf,sizeof buf))>0) if(!SHA256_Update(&hash,buf,n)) return 0;
    return !n && SHA256_Final(out,&hash) && !memcmp(pin,out,32);
}
static int same(const struct stat *a,const struct stat *b) {
    return a->st_dev==b->st_dev && a->st_ino==b->st_ino;
}
static int observed_fd(struct state *s,int fd,struct stat *sb) {
    char path[64];
    snprintf(path,sizeof path,"/proc/%ld/fd/%d",(long)s->child,fd);
    return stat(path,sb)==0;
}
static int peek(pid_t child,uint64_t at,void *out,size_t n) {
    unsigned char *dst=out;
    while(n) {
        unsigned skip=at%sizeof(long);
        errno=0;
        long word=ptrace(PTRACE_PEEKDATA,child,(void *)(uintptr_t)(at-skip),NULL);
        if(errno) return 0;
        size_t take=sizeof word-skip;
        if(take>n) take=n;
        memcpy(dst,(unsigned char *)&word+skip,take);
        dst+=take; at+=take; n-=take;
    }
    return 1;
}
static int path_eq(pid_t child,uint64_t addr,const char *expected) {
    char proof[64];
    size_t n=strlen(expected)+1;
    return n<=sizeof proof && peek(child,addr,proof,n) && !memcmp(proof,expected,n);
}
static int mapping(struct state *s) {
    char path[64],line[1024];
    struct stat actual;
    snprintf(path,sizeof path,"/proc/%ld/exe",(long)s->child);
    if(stat(path,&actual)||!same(&actual,&s->exe)) return 0;
    snprintf(path,sizeof path,"/proc/%ld/maps",(long)s->child);
    FILE *f=fopen(path,"r");
    if(!f) return 0;
    unsigned long lo,hi,offset,inode;
    unsigned major_,minor_;
    char perms[5];
    int found=0;
    while(fgets(line,sizeof line,f)){
        if(sscanf(line,"%lx-%lx %4s %lx %x:%x %lu",&lo,&hi,perms,&offset,&major_,&minor_,&inode)!=7) continue;
        if(inode==s->exe.st_ino && makedev(major_,minor_)==s->exe.st_dev && !offset && !strcmp(perms,"r--p")){
            s->base=lo; found++;
        }
    }
    fclose(f);
    return found==1;
}
static int target(struct state *s,const struct __ptrace_syscall_info *info) {
    // RSP at the pinned glibc Single read syscall; all are linked callee return sites.
    static const struct {unsigned off,pc;} chain[]={
        {8,0xdb4eed},{40,0xde96b6},{72,0xd5c58f},{104,0xa82a05},{184,0xa77b66},{280,0xa7938d}};
    struct stat actual;
    const uint64_t *a=(const uint64_t *)info->entry.args;
    if(!s->connected || !s->policy_read || !observed_fd(s,(int)a[0],&actual) || !same(&actual,&s->pipe)
       || a[2]!=65 || info->instruction_pointer!=s->base+0xdb4ec7
       || a[1]!=info->stack_pointer+192) return 0;
    for(size_t i=0;i<sizeof chain/sizeof *chain;i++){
        uint64_t word;
        if(!peek(s->child,info->stack_pointer+chain[i].off,&word,sizeof word)||word!=s->base+chain[i].pc) return 0;
    }
    return 1;
}
static int check_poll(struct state *s,const uint64_t *a) {
    struct pollfd p[3];
    if(a[1]>3 || !a[1] || !peek(s->child,a[0],p,a[1]*sizeof *p)) return 0;
    if(a[1]==3 && (int)a[2]==0) {
        for(int i=0;i<3;i++) if(p[i].fd!=i || p[i].events!=0) return 0;
        return 1;
    }
    return a[1]==1 && p[0].fd>=0 && p[0].fd<MAXFD && (s->fd[p[0].fd]==NET || s->fd[p[0].fd]==RNG)
        && !(p[0].events & ~(POLLIN|POLLOUT));
}
static int enter(struct state *s,const struct __ptrace_syscall_info *info,struct event *e,int *at_target) {
    const uint64_t *a=(const uint64_t *)info->entry.args;
    if(info->entry.nr>INT_MAX) return OP;
    e->nr=(int)info->entry.nr; e->fd=(int)a[0]; e->newcls=NONE;
    e->cls=e->fd>=0 && e->fd<MAXFD?s->fd[e->fd]:NONE;
    switch(e->nr){
    case SYS_read:
        if(e->cls==INPUT){if(!target(s,info)) return SITE; *at_target=1; return OK;}
        return e->cls==MAPS || e->cls==CONFIG || e->cls==RNG || e->cls==NET ? OK:ARG;
    case SYS_write: return e->cls==NULLDEV || e->cls==NET ? OK:ARG;
    case SYS_openat:
        if((int)a[0]!=AT_FDCWD) return ARG;
        if(a[2]==O_RDONLY && path_eq(s->child,a[1],"/usr/local/ssl/openssl.cnf")){
            e->cls=MISSING_SSL_CONFIG;
            return OK;
        }
        if(a[2]!=(O_RDONLY|O_CLOEXEC)) return ARG;
        if(path_eq(s->child,a[1],"/proc/self/maps")) e->newcls=MAPS;
        else if(path_eq(s->child,a[1],POLICY)) e->newcls=CONFIG;
        else if(path_eq(s->child,a[1],"/dev/urandom") || path_eq(s->child,a[1],"/dev/random")) e->newcls=RNG;
        else return ARG;
        e->cls=e->newcls; return OK;
    case SYS_close: return e->cls?OK:ARG;
    case SYS_fcntl:
        if(!e->cls) return ARG;
        if(a[1]==F_DUPFD_CLOEXEC && a[2]<MAXFD){e->newcls=e->cls;return OK;}
        return a[1]==F_GETFD || a[1]==F_GETFL ? OK:ARG;
    case SYS_fstat: return e->cls?OK:ARG;
    case SYS_newfstatat: return e->cls && a[3]==AT_EMPTY_PATH && path_eq(s->child,a[1],"")?OK:ARG;
#ifdef SYS_statx
    case SYS_statx: return e->cls && (a[2]&~(AT_EMPTY_PATH|AT_NO_AUTOMOUNT))==0
                         && (a[2]&AT_EMPTY_PATH) && path_eq(s->child,a[1],"")?OK:ARG;
#endif
    case SYS_lseek: return e->cls==CONFIG || e->cls==MAPS ? OK:ARG;
    case SYS_poll: e->cls=NONE;return check_poll(s,a)?OK:ARG;
    case SYS_socket:
        if((int)a[0]!=AF_INET || (a[1]&~(SOCK_CLOEXEC|SOCK_NONBLOCK))!=SOCK_STREAM ||
           (a[2]!=0 && a[2]!=IPPROTO_TCP)) return ARG;
        e->cls=e->newcls=NET;return OK;
    case SYS_connect: {
        struct sockaddr_in peer;
        return e->cls==NET && a[2]==sizeof peer && peek(s->child,a[1],&peer,sizeof peer)
            && peer.sin_family==AF_INET && peer.sin_addr.s_addr==htonl(INADDR_LOOPBACK)
            && peer.sin_port==htons(s->port)?OK:ARG;
    }
    case SYS_setsockopt: return e->cls==NET && a[1]==SOL_SOCKET &&
        (a[2]==SO_RCVTIMEO || a[2]==SO_SNDTIMEO)?OK:ARG;
    case SYS_getsockopt: return e->cls==NET && a[1]==SOL_SOCKET && a[2]==SO_ERROR?OK:ARG;
    case SYS_recvfrom: return e->cls==NET && !a[4] && !a[5]?OK:ARG;
    case SYS_sendto: return e->cls==NET && !a[4] && !a[5]?OK:ARG;
    case SYS_readlinkat: e->cls=NONE;return (int)a[0]==AT_FDCWD && path_eq(s->child,a[1],"/proc/self/exe")?OK:ARG;
    case SYS_mmap:
        e->cls=NONE;
        return (a[3] & (MAP_ANONYMOUS|MAP_PRIVATE))==(MAP_ANONYMOUS|MAP_PRIVATE)
            && !(a[3] & ~(MAP_PRIVATE|MAP_ANONYMOUS|MAP_STACK|MAP_NORESERVE))
            && (int)a[4]==-1 && !(a[2]&PROT_EXEC)?OK:ARG;
    case SYS_mprotect: e->cls=NONE;return !(a[2]&PROT_EXEC)?OK:ARG;
    case SYS_prlimit64: e->cls=NONE;return !a[0] && a[1]==RLIMIT_STACK && !a[2]?OK:ARG;
    case SYS_arch_prctl: e->cls=NONE;return a[0]==0x1002?OK:ARG; // ARCH_SET_FS
    case SYS_sched_getaffinity: e->cls=NONE;return (a[0]==0 || a[0]==(unsigned long)s->child)?OK:ARG;
    case SYS_getrandom: case SYS_getpid: case SYS_gettid: case SYS_getuid: case SYS_geteuid:
    case SYS_brk: case SYS_munmap: case SYS_set_tid_address: case SYS_set_robust_list: case SYS_rseq:
    case SYS_rt_sigaction: case SYS_rt_sigprocmask: case SYS_sigaltstack:
        e->cls=NONE;return OK;
    case SYS_futex: {
        e->cls=NONE;unsigned cmd=(unsigned)a[1]&FUTEX_CMD_MASK;
        return cmd==FUTEX_WAIT || cmd==FUTEX_WAKE || cmd==FUTEX_WAIT_BITSET ? OK:ARG;
    }
    case SYS_clock_gettime: case SYS_exit: case SYS_exit_group:
        e->cls=NONE;return OK;
    default: return OP;
    }
}
static int record(struct state *s,int nr,int cls,int outcome){
    if(s->count>=EVENTS || nr<0 || nr>65535) return LIMIT;
    unsigned char *p=s->report+16+4*s->count++;
    p[0]=nr>>8;p[1]=nr;p[2]=cls;p[3]=outcome;return OK;
}
static int leave(struct state *s,const struct event *e,long ret){
    if(e->cls==MISSING_SSL_CONFIG && (e->nr!=SYS_openat || ret!=-ENOENT)) return ARG;
    if(e->nr==SYS_close){
        if(ret) return ARG;
        s->fd[e->fd]=NONE;
    }
    if(e->newcls && ret>=0){
        struct stat actual;
        if(ret>=MAXFD || s->fd[ret] || !observed_fd(s,(int)ret,&actual)
           || (e->newcls==INPUT)!=same(&s->pipe,&actual)) return ARG;
        if((e->newcls==CONFIG || e->newcls==MAPS) && !S_ISREG(actual.st_mode)) return ARG;
        if(e->newcls==NET && !S_ISSOCK(actual.st_mode)) return ARG;
        if(e->newcls==RNG && (!S_ISCHR(actual.st_mode) || major(actual.st_rdev)!=1 || (minor(actual.st_rdev)!=8 && minor(actual.st_rdev)!=9))) return ARG;
        s->fd[ret]=e->newcls;
    }
    if(e->nr==SYS_read && e->cls==CONFIG && ret>0) s->policy_read=1;
    if(e->nr==SYS_connect && !ret) s->connected=1;
    return record(s,e->nr,e->cls,ret>=0);
}
static volatile sig_atomic_t expired;
static void timeout_handler(int sig){(void)sig;expired=1;}
static int next_stop(pid_t child,int *status) {
    do {
        if(expired) return LIMIT;
        if(waitpid(child,status,0)==child) return WIFSTOPPED(*status)?OK:EARLY_EXIT;
    } while(errno==EINTR);
    return STOP;
}
static int collect(struct state *s,uint32_t *blame) {
    int status,res=next_stop(s->child,&status);
    if(res || WSTOPSIG(status)!=SIGSTOP) return res?res:STOP;
    if(ptrace(PTRACE_SETOPTIONS,s->child,NULL,PTRACE_O_TRACESYSGOOD|PTRACE_O_TRACEEXEC|PTRACE_O_EXITKILL)) return STOP;
    struct event event={0};
    int entered=0,seen_exec=0,exec_event=0;
    for(;;){
        if(ptrace(PTRACE_SYSCALL,s->child,NULL,NULL)) return STOP;
        res=next_stop(s->child,&status);
        if(res) return res;
        if((unsigned)status>>16){
            if((unsigned)status>>16!=PTRACE_EVENT_EXEC || WSTOPSIG(status)!=SIGTRAP ||
               !entered || event.nr!=SYS_execveat || seen_exec || exec_event || !mapping(s)) return STOP;
            exec_event=1;continue;
        }
        if(WSTOPSIG(status)!=(SIGTRAP|0x80)) return STOP;
        struct __ptrace_syscall_info info={0};
        long n=ptrace(PTRACE_GET_SYSCALL_INFO,s->child,sizeof info,&info);
        if(n<0 || info.arch!=AUDIT_ARCH_X86_64) return STOP;
        if(!entered){
            if(info.op!=PTRACE_SYSCALL_INFO_ENTRY || n<(long)(offsetof(struct __ptrace_syscall_info,entry.args)+sizeof info.entry.args)) return STOP;
            *blame=(uint32_t)info.entry.nr;
            if(!seen_exec){
                if(info.entry.nr!=SYS_execveat || (int)info.entry.args[0]!=s->executable ||
                   info.entry.args[4]!=AT_EMPTY_PATH || !path_eq(s->child,info.entry.args[1],"")) return STOP;
                event=(struct event){SYS_execveat,s->executable,EXE,NONE};
            }else{
                int at_target=0;
                res=enter(s,&info,&event,&at_target);
                if(res) return res;
                if(at_target){
                    *blame=UINT32_MAX;
                    return record(s,SYS_read,INPUT,2);
                }
            }
            entered=1;
        }else{
            if(info.op!=PTRACE_SYSCALL_INFO_EXIT || n<(long)(offsetof(struct __ptrace_syscall_info,exit.is_error)+1)) return STOP;
            if(!seen_exec){
                if(!exec_event || info.exit.rval!=0) return STOP;
                seen_exec=1;
            }
            res=leave(s,&event,info.exit.rval);
            if(res) return res;
            entered=0;*blame=UINT32_MAX;
        }
    }
}
static int numeric(const char *p,int min,int max) {
    if(!p || !*p) return -1;
    int value=0;
    for(;*p;p++){if(*p<'0'||*p>'9'||value>(max-(*p-'0'))/10) return -1;value=10*value+(*p-'0');}
    return value>=min && value<=max?value:-1;
}
static int close_except(int fd,int frame) {
    unsigned a=fd<frame?fd:frame,b=fd<frame?frame:fd;
    return (a==3 || !close_range(3,a-1,0)) && (a+1==b || !close_range(a+1,b-1,0))
           && !close_range(b+1,UINT_MAX,0);
}
static int run(struct state *s,int argc,char **argv,uint32_t *blame) {
    if(argc!=4 || strcmp(argv[1],POLICY) || strncmp(argv[2],"127.0.0.1:",10) || strcmp(argv[3],"2")) return LAUNCH;
    s->port=numeric(argv[2]+10,1,65535);
    int frame=numeric(getenv("V3_PRIVATE_FRAME_FD"),3,MAXFD-1);
    const char *role=getenv("V3_TRUSTED_CLIENT_ROLE");
    if(s->port<0 || frame<0 || !role || strcmp(role,"genuine")) return LAUNCH;
    struct stat f;
    struct pollfd pollfd={.fd=0,.events=POLLIN};
    int n;
    if(fstat(0,&s->pipe)||!S_ISFIFO(s->pipe.st_mode)||(fcntl(0,F_GETFL)&O_ACCMODE)!=O_RDONLY ||
       ioctl(0,FIONREAD,&n)||n!=65 || poll(&pollfd,1,0)!=1 || pollfd.revents!=(POLLIN|POLLHUP) ||
       fstat(frame,&f)||!S_ISFIFO(f.st_mode)||same(&f,&s->pipe)||
       (fcntl(frame,F_GETFL)&O_ACCMODE)!=O_WRONLY || fcntl(frame,F_GETFD)!=0) return LAUNCH;
    s->fd[0]=INPUT;s->fd[1]=s->fd[2]=NULLDEV;s->fd[frame]=FRAME;
    s->executable=open(CLIENT,O_RDONLY|O_NOFOLLOW|O_CLOEXEC);
    if(s->executable<3 || !exact_image(s->executable,&s->exe)) return LAUNCH;
    char *const child_args[]={CLIENT,argv[1],argv[2],argv[3],NULL};
    const char *const keys[]={"V3_TRUSTED_CLIENT_ROLE","V3_PRIVATE_FRAME_FD","V3_CHECKPOINT_SOCKET",
                              "V3_CHECKPOINT_MONOTONIC_NS","V3_NOTIFICATION_CPU"};
    char env[5][PATH_MAX];
    char *child_env[6]={NULL};
    for(unsigned i=0;i<5;i++){
        const char *value=getenv(keys[i]);
        if(!value || snprintf(env[i],sizeof env[i],"%s=%s",keys[i],value)>=(int)sizeof env[i]) return LAUNCH;
        child_env[i]=env[i];
    }
    s->child=fork();
    if(s->child<0) return LAUNCH;
    if(!s->child){
        int null=open("/dev/null",O_WRONLY|O_CLOEXEC);
        if(null<3 || dup2(null,1)!=1 || dup2(null,2)!=2 || !close_except(s->executable,frame)
           || ptrace(PTRACE_TRACEME,0,NULL,NULL) || raise(SIGSTOP)) _exit(125);
        syscall(SYS_execveat,s->executable,"",child_args,child_env,AT_EMPTY_PATH);
        _exit(126);
    }
    struct sigaction sa={.sa_handler=timeout_handler};
    sigemptyset(&sa.sa_mask);
    int result=LIMIT;
    if(!sigaction(SIGALRM,&sa,NULL)){alarm(120);result=collect(s,blame);alarm(0);}
    // No target read is resumed. A reaped early-exit status already consumed
    // this PID, so never signal it after waitpid has reported that terminal.
    if(result!=EARLY_EXIT){
        int st;
        if(kill(s->child,SIGKILL)) return STOP;
        do n=waitpid(s->child,&st,0); while(n<0 && errno==EINTR);
        if(n!=s->child || !WIFSIGNALED(st) || WTERMSIG(st)!=SIGKILL) return STOP;
    }
    return result;
}
int main(int argc,char **argv){
    struct state state={0};
    uint32_t blame=UINT32_MAX;
    int result=run(&state,argc,argv,&blame);
    unsigned char *p=state.report;
    memcpy(p,"PCS1",4);p[4]=result;p[6]=state.count>>8;p[7]=state.count;
    uint32_t be=htonl(blame);memcpy(p+8,&be,4);
    size_t left=sizeof state.report;
    while(left){ssize_t n=write(1,p,left);if(n<0 && errno==EINTR) continue;if(n<=0) return 99;
        p+=n;left-=(size_t)n;}
    return result;
}
