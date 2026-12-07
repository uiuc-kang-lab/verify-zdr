"""Execute original AArch64 words in Triton. No Linux operation is executed."""
from struct import pack,unpack
from triton import ARCH, CPUSIZE, Instruction, MemoryAccess, TritonContext
from image import MASK,require

SP=0x800000; TLS=0x910000; BUF=0xa00100; VEC=0xa00200; ENV=0xa00300; STATUS=0xf00100


class Machine:
    def __init__(self,elf):
        self.img=elf
        self.t=TritonContext(ARCH.AARCH64)
        self.a=self.t.getAstContext()
        self.r=self.t.registers
        # Physical code words are fetched directly from the pinned PT_LOAD.
        # Loaded data are needed for linker addresses, argv literals and TLS.
        for flags,va,off,fs,_ in elf.segments:
            if flags & 1==0:
                self.t.setConcreteMemoryAreaValue(va,elf.data[off:off+fs])
        self.set('sp',SP);self.set('x30',0xdead0000);self.set('tpidr_el0',TLS)

    def set(self,r,n):
        reg=getattr(self.r,r);self.t.concretizeRegister(reg)
        self.t.setConcreteRegisterValue(reg,n&MASK)

    def get(self,r):
        return self.t.getConcreteRegisterValue(getattr(self.r,r))

    def ast(self,r):
        return self.t.getRegisterAst(getattr(self.r,r))

    def sym(self,r):
        reg=getattr(self.r,r);v=self.t.symbolizeRegister(reg,r)
        return self.a.variable(v)

    def put(self,addr,data):
        self.t.setConcreteMemoryAreaValue(addr,data)

    def at(self,addr,n):
        return bytes(self.t.getConcreteMemoryAreaValue(addr,n))

    def pointer(self,addr):
        return unpack('<Q',self.at(addr,8))[0]

    def inst(self,pc):
        op,_=self.img.op(pc)
        if op in ('bti','paciasp','autiasp'):
            # Ordinary authenticated call/return boundary, with valid SP and LR.
            self.set('pc',pc+4)
        else:
            ins=Instruction(pc,self.img.read(pc,4))
            require(self.t.processing(ins)==0,'unsupported instruction '+hex(pc))
        return self.get('pc')

    def block(self,lo,hi):
        for pc in range(lo,hi,4):
            self.inst(pc)

    def equals(self,x,y,label):
        # First disprove the negated equality. Also demand SAT on the tautology
        # so an unavailable or broken solver cannot qualify the obligation.
        x=self.a.unroll(x);y=self.a.unroll(y)
        require(not self.t.isSat(x!=y) and self.t.isSat(x==y),'symbolic machine theorem '+label)


def symbolic(elf):
    passed=[]
    def label(name,m,expr,value):
        m.equals(expr,value,name);passed.append(name)

    for name,start,stop,reg,condition,taken,fell in (
        ('fork_zero_to_child',0x4106d8,0x4106e4,'x0','zero',0x41073c,0x4106e4),
        ('fork_signed_error',0x4106dc,0x4106e8,'x0','lt',0x4108b0,0x4106e8),
        ('negative_wait_is_fatal',0x4106f0,0x4106f4,'x0','lt',0x410860,0x4106f4),
        ('wait_for_original_pid',0x4106f4,0x4106fc,'x0','other',0x4106e8,0x4106fc),
        ('status_low_seven',0x4106fc,0x410708,'mem','signal',0x4107dc,0x410708),
        ('status_exit_byte',0x410708,0x410710,'x0','error',0x410804,0x410710),
        ('putenv_failure_is_fatal',0x41077c,0x410780,'x0','zero',0x4107a8,0x410780)):
        m=Machine(elf);a=m.a
        if reg=='mem':
            v=m.t.symbolizeMemory(MemoryAccess(SP+0xf0,CPUSIZE.DWORD),'wait_status')
            low=a.variable(v)
        else:
            low=a.extract(31,0,m.sym(reg))
        if condition=='zero':guard=low==a.bv(0,32)
        elif condition=='lt':guard=a.extract(31,31,low)==a.bv(1,1)
        elif condition=='other':guard=low!=a.extract(31,0,m.sym('x19'))
        elif condition=='signal':guard=(low & a.bv(127,32))!=a.bv(0,32)
        else:guard=(low & a.bv(0xff00,32))!=a.bv(0,32)
        # For the negative fork classification, CMP sets flags; omit the child
        # CBZ instruction (does not set flags). Its preceding test is certified.
        if name=='fork_signed_error':m.inst(0x4106dc);m.inst(0x4106e4)
        else:m.block(start,stop)
        label(name,m,m.ast('pc'),a.ite(guard,a.bv(taken,64),a.bv(fell,64)))
        if name=='fork_zero_to_child':
            label('retain_exact_kernel_child_pid',m,a.extract(31,0,m.ast('x19')),low)

    m=Machine(elf);a=m.a;status=m.sym('x0')
    m.block(0x424a84,0x424a94);m.block(0x424aa4,0x424aac)
    for r,expected in [('x1',status),('x2',a.bv(0,64)),('x3',a.bv(0,64))]:
        label('wait_adapter_'+r,m,m.ast(r),expected)
    label('wait_any_signed_pid',m,a.extract(31,0,m.ast('x0')),a.bv(0xffffffff,32))
    for mode, sites in [('ordinary',range(0x424aec,0x424af8,4)),
                        ('cancel', [*range(0x424b20,0x424b2c,4),*range(0x424b30,0x424b48,4)])]:
        m=Machine(elf);a=m.a
        m.block(0x4106e8,0x4106f0)
        m.block(0x424a84,0x424a94);m.block(0x424aa4,0x424aac)
        m.block(0x424ac0,0x424ae4)
        for pc in sites:m.inst(pc)
        for reg, val in [('x0',MASK),('x1',SP+0xf0),('x2',0),('x3',0),('x8',260)]:
            label('wait4_'+mode+'_'+reg,m,m.ast(reg),a.bv(val,64))
    # Linux wait4 returned -EINTR. Run the linked errno conversion and
    # ordinary cancellation-reset return. The PID1 wait guard must be fatal.
    for mode, first in [('ordinary',0x424afc),('cancel',0x424b4c)]:
        m=Machine(elf);a=m.a;m.set('x0',-4);m.set('x23',TLS)
        m.put(SP+8,pack('<Q',0x4106f0))
        pc=first
        for _ in range(50):
            if pc==0x4479f0: # cancellation restoration on ordinary return
                m.set('x0',0);pc=m.get('x30');continue
            if pc==0x410860:break
            pc=m.inst(pc)
        require(pc==0x410860,'wait EINTR did not go to ordinary fatal path')
        errno=unpack('<I',m.at((TLS+m.pointer(0x4bfdd8))&MASK,4))[0]
        require(errno==4,'lost wait4 errno')
        label('wait4_'+mode+'_EINTR_returns_minus_one',m,a.extract(31,0,m.ast('x0')),a.bv(0xffffffff,32))
        label('wait4_'+mode+'_EINTR_fatal',m,m.ast('pc'),a.bv(0x410860,64))
    m=Machine(elf);a=m.a
    m.block(0x410420,0x41043c)
    label('fopen_env_path',m,m.ast('x0'),a.bv(0x4801d0,64))
    env_handle=m.sym('x0')
    m.block(0x41043c,0x41044c)
    label('fopen_cmd_path',m,m.ast('x0'),a.bv(0x4801d8,64))
    cmd_handle=m.sym('x0');m.block(0x41044c,0x410458)
    label('parse_original_env_handle',m,m.ast('x0'),env_handle)
    env_vec=m.sym('x0');m.block(0x410458,0x410464)
    label('parse_original_cmd_handle',m,m.ast('x0'),cmd_handle)
    argv=m.sym('x0');m.inst(0x410464)
    label('retain_parsed_cmd_vector',m,m.ast('x25'),argv)
    label('retain_parsed_env_vector',m,m.ast('x26'),env_vec)
    m=Machine(elf);a=m.a;m.block(0x410710,0x41071c);m.block(0x425e24,0x425e3c)
    for r,val in [('x0',0xfee1dead),('x1',0x28121969),('x2',0x01234567),('x8',142)]:
        label('reboot_linux_'+r,m,a.extract(31,0,m.ast(r)),a.bv(val,32))
    m=Machine(elf);a=m.a;m.sym('x0');saved=m.t.symbolizeMemory(MemoryAccess(SP+8,CPUSIZE.QWORD),'ret_lr')
    m.block(0x41071c,0x41073c)
    label('returned_reboot_main_status_zero',m,m.ast('x0'),a.bv(0,64))
    label('returned_to_saved_main_caller',m,m.ast('pc'),a.variable(saved))
    m=Machine(elf);a=m.a;m.block(0x46c9a4,0x46c9c8)
    for reg,val in [('x0',0x01200011),('x1',0),('x2',0),('x3',0),('x8',220)]:
        label('clone_linux_'+reg,m,m.ast(reg),a.bv(val,64))
    m=Machine(elf);a=m.a;argv=m.sym('x25');env=m.sym('x26');m.set('x22',0x480428)
    m.block(0x41073c,0x410748)
    label('null_command_vector_uses_sh',m,m.ast('x25'),a.ite(argv==a.bv(0,64),a.bv(0x480428,64),argv))
    label('null_environment_selects_default',m,m.ast('pc'),a.ite(env==a.bv(0,64),a.bv(0x4107fc,64),a.bv(0x410748,64)))
    m=Machine(elf);a=m.a;env=m.sym('x26');m.set('x25',VEC)
    v=m.t.symbolizeMemory(MemoryAccess(VEC,CPUSIZE.QWORD),'first_argv_pointer')
    m.block(0x4107a8,0x4107b8)
    for reg,want in [('x0',a.variable(v)),('x1',a.bv(VEC,64)),('x2',env),('pc',a.bv(0x425088,64))]:
        label('child_execvpe_'+reg,m,m.ast(reg),want)
    # Only ENOEXEC invokes the shell on the slash-containing file. Other
    # ordinary exec errors return through the saved epilogue.
    m=Machine(elf);a=m.a;m.set('w24',1);m.set('x1',TLS);m.set('x0',24)
    v=m.t.symbolizeMemory(MemoryAccess(TLS+24,CPUSIZE.DWORD),'errno')
    m.block(0x424e18,0x424e28)
    label('only_ENOEXEC_uses_interpreter',m,m.ast('pc'),a.ite(a.variable(v)==a.bv(8,32),a.bv(0x425048,64),a.bv(0x424e28,64)))
    return passed


def parser(m,data,through_feof=False,allocation=True):
    returned=0;reads=0;pc=0x410c20
    m.set('x0',0xba00);m.set('x30',0xdead0000)
    for _ in range(150):
        if pc==0xdead0000:
            return m.get('x0'),reads
        if pc==0x410ba0:return None,reads
        if pc==0x415340:r=int(through_feof and (returned>0 or data is None))
        elif pc==0x413200:
            require(m.get('x2')==10 and m.get('x3')==0xba00,'wrong getdelim input')
            if returned==0 and data is not None:
                m.put(BUF,data+b'\0');m.put(m.get('x0'),pack('<Q',BUF));r=len(data);returned+=1
            else:r=-1
            reads+=1
        elif pc==0x41f140:
            require(m.get('x0')==0 and m.get('x1')==80,'first realloc is not 10 pointers')
            r=VEC if allocation else 0
        else:
            pc=m.inst(pc);continue
        m.set('x0',r);pc=m.get('x30')
    raise ValueError('parser did not finish')


def path_shapes(elf):
    for eof,read_calls in [(False,2),(True,1)]:
        m=Machine(elf);vec,reads=parser(m,b'/service\n',eof)
        require(vec==VEC and reads==read_calls and m.pointer(vec)==BUF and m.pointer(vec+8)==0
                and m.at(BUF,9)==b'/service\0','wrong ordinary /cmd vector')
    m=Machine(elf);require(parser(m,b'/service\n',False,False)[0] is None,'allocation failure was not fatal')
    # Continue the ordinary selected argv/cmd through the actual child and libc.
    tested=[]
    for mode in ('direct_kernel_entry','returned_ENOENT','returned_ENOEXEC','default_sh_search'):
        m=Machine(elf);argv,_=parser(m,None if mode=='default_sh_search' else b'/service\n')
        m.set('sp',SP);m.set('x25',argv)
        m.set('x26',0 if mode=='default_sh_search' else ENV);m.set('x22',0x480428)
        pc=0x41073c;calls=[]
        for _ in range(500):
            if pc in (0x4117c0,0x411780,0x425100,0x4250c0,0x411800):
                if pc==0x411800:require(m.get('x0')==0x480298,'wrong putenv constant')
                m.set('x0',0);pc=m.get('x30');continue
            if pc==0x420540:
                file=m.get('x0');require(m.get('w1')==47,'wrong slash check')
                actual=m.at(file,16).split(b'\0')[0];i=actual.find(b'/')
                m.set('x0',0 if i<0 else file+i);pc=m.get('x30');continue
            if pc==0x424e68:
                require(mode=='default_sh_search' and m.get('x19')==0x480310 and m.get('x20')==0x480428
                        and m.get('x21')==0x480438,'unexpected filename search')
                break
            if pc==0x44bb88:
                require(m.get('x8')==221,'expected execve syscall')
                file=m.at(m.get('x0'),32).split(b'\0')[0].decode()
                vec=m.get('x1');vals=[]
                for j in range(4):
                    ptr=m.pointer(vec+8*j)
                    if ptr==0:break
                    vals.append(m.at(ptr,32).split(b'\0')[0].decode())
                calls.append([file,vals])
                require(m.get('x2')==ENV,'wrong child environment vector')
                if mode=='direct_kernel_entry' or len(calls)==2:break
                ptr=m.pointer(0x4bfdd8);m.put((TLS+ptr)&MASK,pack('<I',8 if mode=='returned_ENOEXEC' else 2))
                m.set('x0',-1);pc=m.get('x30');continue
            if pc==0x4107b8:
                require(mode=='returned_ENOENT','unexpected return without exec');break
            pc=m.inst(pc)
        else:raise ValueError('child edge failed to terminate')
        wanted=[] if mode=='default_sh_search' else [['/service',['/service']]]
        if mode=='returned_ENOEXEC':wanted.append(['/bin/sh',['/bin/sh','/service']])
        require(calls==wanted,'different executable path/argv: '+mode)
        tested.append({'path':mode,'execve_entries':calls})
    return tested
