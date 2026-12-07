"""Compile the split receiver on genuine Snow connections and deliver later feedback."""
from pathlib import Path
import subprocess


def same(text, old, new):
    if text.count(old) != 1:
        raise ValueError('changed upstream fixture: ' + old)
    return text.replace(old,new)


def check(root, work, p):
    upstream = p.dummy.server
    upstream.package(work, work/'boundary')
    src=(root/'proof/ideal-attestation/dummy_epoch_vectors.rs').read_text()
    # The caller supplies its public feedback only after actually writing
    # the request to its pipe. The server consumes the choice after its own
    # authenticated read. No admission acknowledgement is sent to the caller.
    src=same(src,'    let server=thread::spawn(move || {','''    let (feedback,after)=std::sync::mpsc::sync_channel::<usize>(1);
    let server=thread::spawn(move || {''')
    src=same(src,'let answer=dummy_epoch::answer(ready,&mut io,body);','''let answer=match dummy_epoch::receive(ready,&mut io){
            Ok(request)=>{
                assert!(io.emitted.is_empty() && io.attempted.is_empty());
                assert_eq!(request.public_length(),request_limit as usize);
                let selected=after.recv().unwrap();
                request.reply(&mut io,selected)
            },
            Err(e)=>Err(e),
        };''')
    # A too-large later response is now tested with valid preceding input:
    # its old vector sent no request because the fused answer prevalidated
    # response size before trying to read.
    src=same(src,'        Case::OversizedResponse => {},\n','')
    src=same(src,'    let mut received=vec![];client.read_to_end(&mut received).unwrap();','''    match case {
        Case::Good | Case::Cut(_) | Case::OversizedResponse => {
            // Independent public scheduling decision after actual request. Both
            // 0-byte and nonzero responses use the same 64-byte true wire length.
            feedback.send(body).unwrap();
        },
        _=>{},
    }
    let mut received=vec![];client.read_to_end(&mut received).unwrap();''')
    old = "fn session(case:Case, request_limit:u32,response_limit:u32,body:usize)->(usize,Vec<u8>) {"
    src = same(src, old, old + """
        session_with_length(case,request_limit,response_limit,body,request_limit as usize)
    }

    fn session_with_length(case:Case,request_limit:u32,response_limit:u32,body:usize,length:usize)->(usize,Vec<u8>){""")
    src = same(src, "assert_eq!(request.public_length(),request_limit as usize);",
                   "assert_eq!(request.public_length(),length);")
    src = same(src, "4+25+request_limit as usize", "4+25+length")
    old = """            let length=frame.len()-4;
            let n=dummy::send(Role::Request,&mut transport,length,&mut frame).unwrap();"""
    src = same(src,old,"""            let original=dummy::from_length(Role::Request,length+9);
            let mut record=vec![0u8;length+9];
            let n=confined_boundary::composition::send_request(&mut transport,&[0;8],&original[9..],
                &mut record,&mut frame[4..],request_limit as usize).unwrap();
            assert_eq!(n,length+25);
            frame[..4].copy_from_slice(&(n as u32).to_be_bytes());
            let n=n+4;""")
    src = same(src, '    println!("{calls} measured handshake sessions, {bytes} application bytes delivered");',
               """    let (short,first)=session_with_length(Case::Good,232,64,0,8);
    let (long,second)=session_with_length(Case::Good,232,64,0,232);
    assert_eq!(&first[..4],&[0,0,0,33]);assert_eq!(&second[..4],&[0,0,1,1]);
    bytes+=short+long;calls+=2;
    println!("{calls} measured handshake sessions, {bytes} application bytes delivered");""")
    path=work/'vectors.rs'
    path.write_text(src)
    manifest=work/'Cargo.toml'
    manifest.write_text(same(manifest.read_text(), str(upstream.VECTORS),str(path)))
    cmd=['cargo','build','--offline','--jobs','1','--release','--target-dir',work/'target','--bin','measured-handshake-vectors']
    proc=subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-4500:])
    if not upstream.registry(work/'Cargo.lock')<=upstream.registry(root/'tee/Cargo.lock'):
        raise ValueError('changed Cargo dependency')
    binary=work/'target/release/measured-handshake-vectors'
    out=subprocess.check_output([binary],cwd=work,text=True,timeout=150).strip()
    expected='26 measured handshake sessions, 66560 application bytes delivered'
    if out!=expected:
        raise ValueError(out)
    return {'sessions':26,'application_bytes_delivered':66560,'successful_or_cut_read_then_feedback':19,
            'oversized_post_read_reply_refused':1,'requests_without_read_capability':6,'private_acknowledgements_used_for_feedback':0,'same_limit_232_third_header_bytes':[0,1]}
