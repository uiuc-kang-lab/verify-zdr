from pathlib import Path
import shutil
import subprocess

from work import require


def compile_pair(work,entry,name,v,rustc,fixture):
    flags=[str(rustc),"--edition=2021","-L","dependency="+str(v.parent)]
    lib=work/("lib"+name+".rlib");app=work/(name+"_fixture")
    subprocess.run([*flags,"--crate-type","rlib","--crate-name",name,"--extern","vstd="+str(v.parent/"libvstd.rlib"),
                   "-o",lib,entry],check=True,cwd=work,capture_output=True)
    subprocess.run([*flags,"--extern",name+"="+str(lib),"-o",app,fixture],check=True,cwd=work,capture_output=True)
    return subprocess.check_output([app],text=True)


def runtime(work,root,sched,joined,v,rustc,here):
    # Instrument only the independent test backend of the ordinary metered
    # fixture. Print the actual received argument after the scheduler calls it.
    old=(root/"proof/packet-schedule-resources/vectors.rs").read_text()
    s=old.replace('self.q.tick(op)','self.q.sized_tick(op)')
    s=s.replace('fn respond(&mut self, call: Call, _: FirstFlight) -> Option<FirstFlight> {',
                'fn respond(&mut self, call: Call, flight: FirstFlight) -> Option<FirstFlight> {\n'
                '            println!("{} {}",call.channel.port_name(),flight.tag.len());')
    anchor='fn apply(&mut self, call: Call, input: In) -> Out {'
    s=s.replace(anchor,anchor+'''
            match &input {
                In::Finish(f)=>println!("{} {}",call.channel.port_name(),f.tag.len()),
                In::ReceiveResponse(b)|In::ReceiveRequest(b)=>println!("{} {}",call.channel.port_name(),b.len()),
                _=>()
            }
''')
    s=s[:s.index('fn main() {')]+'''fn main(){
        println!("complete");assert_eq!(fixture::mixed(false),[1,1,1,1,3,2,1]);
        println!("failed");assert_eq!(fixture::mixed(true),[0,0,0,0,3,2,1]);
        println!("stopped");fixture::stops();
    }'''
    p=work/"source_vectors.rs";p.write_text(s)
    shutil.copyfile(root/"proof/noise-packets/application_scheduler_vectors.rs",work/"application_scheduler_vectors.rs")
    log=compile_pair(work,sched,"application_scheduler",v,rustc,p)
    cases={}
    for l in log.splitlines():
        if l in ("complete","failed","stopped"):key=l;cases[key]=[]
        else:
            port,size=l.split();cases[key].append([port,int(size)])
    prefix=[["c_init2resp_recv",16],["c_init2resp_recv",16],["c_resp2init_recv",16]]
    require(cases=={"complete":prefix+[["c_N_resp_recv",33],["c_N_init_recv",26]],"failed":prefix,
                    "stopped":[["c_init2resp_recv",16]]},"different actual metered backend calls")
    out=compile_pair(work,joined,"driver_guard",v,rustc,here/"guard_vectors.rs").strip()
    require(out=="two arms: 61466 forwarded with silent reply, 61467 stopped, 15-byte second flight stopped, oversized unavailable receive refused",
            "different guarded experiment")
    return {"ordinary_backend_argument_lengths":cases,"typed_gate_observation":out}
