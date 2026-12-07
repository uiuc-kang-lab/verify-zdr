"""Run the unmodified linked importer on ordinary public 48-byte inputs."""
from pathlib import Path
import hashlib
import subprocess
import tempfile


def replay(artifact,data,src,args,root,client):
    # Reuse just the ELF loader from the predecessor. This test does not
    # need a verification key, a signature, or any attestation material.
    import sys
    sys.path.insert(0,str(root/'experiments/static-sha256'))
    import check_integration
    import check_primitive_vectors
    elf=check_integration.native.elf
    rows,_=elf.machine.symbols(data)
    entries={}
    for name in ['BN_bin2bn','BN_free','BN_CTX_new','BN_CTX_start','BN_CTX_get','BN_CTX_end','BN_CTX_free','read','write','__libc_start_main']:
        row,=[r for r in rows if r['symbol']==name]
        pc,size=row['address'],row['size']
        entries['libc_start' if name=='__libc_start_main' else name]=dict(symbol=name,pc=hex(pc),bytes=size,
            aliases=[s['symbol'] for s in rows if s['address']==pc and s['symbol']!=name],
            sha256=hashlib.sha256(elf._linked_data(data,pc,size,5)).hexdigest())
    with tempfile.TemporaryDirectory(prefix='bn-import-native-') as tmp:
        work=Path(tmp)
        asm=work/'fixture.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',str(Path(__file__).with_name('fixture.c')),'-o',str(asm)],check=True)
        startup=(root/'proof/client-p384/fixture.S').read_text().split('run_case:\n')
        if len(startup)!=2:raise ValueError('changed loader entry')
        runner=check_primitive_vectors.build_linked_runner(artifact,work,args.clang,args.lld,entries,startup[0]+asm.read_text(),client)
        # SHA-384("abc") is a published NIST SHA-384 one-block known answer.
        abc=bytes.fromhex('cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7')
        if abc!=hashlib.sha384(b'abc').digest():raise ValueError('SHA-384 known answer')
        cases=[bytes(k)+bytes(((i*23+0xa1)%256 for i in range(48-k))) for k in range(49)]+[abc]
        wire=b''.join(bytes([kind])+b for kind in range(3) for b in cases)
        output=subprocess.run([args.qemu,str(runner)],input=wire,capture_output=True,check=True,timeout=60).stdout
        expected=b''.join(bytes([(int.from_bytes(b,'big').bit_length()+63)//64,0])+b[::-1] for _ in range(3) for b in cases)
        if output!=expected:raise ValueError('native limbs or metadata differ')
        return {'inputs_per_destination':len(cases),'destinations':['allocated','previously_six_limbs','BN_CTX_get'],
                'calls_compared':3*len(cases),'observations_sha256':hashlib.sha256(output).hexdigest()}
