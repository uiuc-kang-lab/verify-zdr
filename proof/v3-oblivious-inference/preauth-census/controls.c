// Exercise the exact compiled entry classifier. These controls never call
// PTRACE_ATTACH or ask a process to execute any of the tested syscalls.
#define main probe_main
#include "probe.c"
#undef main
#include <assert.h>
int main(void) {
    struct state s={0};s.fd[0]=INPUT;s.fd[9]=FRAME;
    struct __ptrace_syscall_info i={0};
    struct event e={0};
    int at=0;
    i.entry.nr=SYS_fcntl;i.entry.args[1]=F_DUPFD_CLOEXEC;i.entry.args[2]=3;
    assert(enter(&s,&i,&e,&at)==OK && e.cls==INPUT && e.newcls==INPUT);
    i.entry.nr=SYS_read;i.entry.args[2]=65;
    assert(enter(&s,&i,&e,&at)==SITE && !at);
    int forbidden[]={SYS_readv,SYS_pread64,SYS_sendmsg,SYS_recvmsg,SYS_splice,SYS_tee,SYS_sendfile,
        SYS_dup,SYS_dup2,SYS_dup3,SYS_openat2,SYS_execve,SYS_execveat,SYS_clone,SYS_clone3,
        SYS_fork,SYS_vfork,SYS_pidfd_getfd,SYS_io_uring_setup,SYS_process_vm_readv};
    for(size_t j=0;j<sizeof forbidden/sizeof *forbidden;j++){
        i.entry.nr=forbidden[j];assert(enter(&s,&i,&e,&at)==OP && !at);
    }
    i.entry.nr=SYS_mmap; i.entry.args[3]=MAP_PRIVATE; i.entry.args[4]=0;
    assert(enter(&s,&i,&e,&at)==ARG);
    i.entry.nr=SYS_sendto;assert(enter(&s,&i,&e,&at)==ARG);
    i.entry.nr=SYS_read;i.entry.args[0]=9;assert(enter(&s,&i,&e,&at)==ARG);
    e=(struct event){SYS_openat,-1,MISSING_SSL_CONFIG,NONE};
    assert(leave(&s,&e,4)==ARG && leave(&s,&e,-EACCES)==ARG);
    assert(leave(&s,&e,-ENOENT)==OK && s.count==1 && s.report[18]==MISSING_SSL_CONFIG);
    s.count=EVENTS;assert(record(&s,SYS_read,INPUT,2)==LIMIT);
    return 0;
}
