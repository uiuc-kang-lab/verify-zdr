import json,os,signal,socket,subprocess,sys,time
from contextlib import nullcontext
from receipt_cut import proxy
from pathlib import Path
from datetime import datetime,timezone
root=Path.cwd()
bundle=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
cut = sys.argv[3:] == ["--cut-receipt"]
if sys.argv[3:] and not cut:
    raise ValueError("unknown host capture option")
out.mkdir()
pool=Path('/sys/devices/system/node/node0/hugepages/hugepages-2048kB')
relay=root/'target/x86-nitro-test.oJT3D6zM/aws-6.6/nitro-relay'
def nitro(*args):
    return subprocess.run(['sudo','-n','nitro-cli',*args],capture_output=True,text=True,timeout=90)
def read_pool():
    return int((pool/'nr_hugepages').read_text())
def write_pool(n):
    subprocess.run(['sudo','-n','tee',str(pool/'nr_hugepages')],input=f'{n}\n',text=True,stdout=subprocess.DEVNULL,check=True)
def enclaves():
    p=nitro('describe-enclaves')
    p.check_returncode()
    return json.loads(p.stdout)
def interrupt(signum,frame):
    raise InterruptedError('stopping test')
signal.signal(signal.SIGTERM,interrupt)
def now():
    return datetime.now(timezone.utc).isoformat()
before=read_pool(); additional_pages=262 if cut else 512; requested=before+additional_pages
memory_mib=4620 if cut else 5120
enclave_id=None; relay_process=None; reserved=False
report={'started_utc':now(),'prompt':'hello','token_limit':2,'requested_mib':memory_mib,'vcpus':2,'initial_small_hugepages':before,'test_name':'public local client and non-debug Nitro service'}
try:
    initial=enclaves()
    report['initial_enclaves']=initial
    if initial:
        raise ValueError('another enclave is already present')
    reserved=True
    write_pool(requested)
    report['allocated_small_hugepages']=read_pool()
    if read_pool()!=requested or int((pool/'free_hugepages').read_text())<additional_pages:
        raise ValueError('could not reserve the additional huge pages')
    launch=nitro('run-enclave','--cpu-count','2','--memory',str(memory_mib),'--eif-path',str(bundle/'service.eif'),'--enclave-name','fv-zdr-local-'+out.name)
    (out/'launch.json').write_text(launch.stdout)
    (out/'launch.log').write_text(launch.stderr)
    launch.check_returncode()
    record=json.loads(launch.stdout); enclave_id=record['EnclaveID'];cid=record['EnclaveCID']
    report['launch']=record
    report['running']=enclaves()
    own=[x for x in report['running'] if x['EnclaveID']==enclave_id]
    policy=json.loads((bundle/'client-policy.json').read_bytes())
    if (len(own)!=1 or own[0]['Flags']!='NONE' or own[0]['State']!='RUNNING' or
        any(own[0]['Measurements'][k]!=policy[k.lower()] for k in ('PCR0','PCR1','PCR2'))):
        raise ValueError('development enclave launch identity differed')
    with socket.socket() as s:
        s.bind(('127.0.0.1',0));port=s.getsockname()[1]
    addr='127.0.0.1:'+str(port)
    with (out/'relay.log').open('wb') as log:
        relay_command = [relay,addr,str(cid)]
        if cut:
            relay_command = ["strace","-ff","-xx","-yy","-s","131072","-o",str(out/"relay.trace"),
                             "-e","trace=socket,setsockopt,bind,listen,accept4,connect,fcntl,clone,recvfrom,sendto,shutdown,close",
                             *relay_command]
        relay_process=subprocess.Popen(relay_command,stdout=log,stderr=log)
        for _ in range(100):
            if relay_process.poll() is not None:raise ValueError('relay could not listen')
            lines=Path('/proc/net/tcp').read_text().splitlines()[1:]
            if any(row.split()[1]==f'0100007F:{port:04X}' and row.split()[3]=='0A' for row in lines): break
            time.sleep(.05)
        else:raise ValueError('local TCP listener unavailable')
        command = ['sudo','-n','docker','run','--rm','--network','host','--user',f'{os.getuid()}:{os.getgid()}',
                   '-v',str(root)+':/work:ro','-v',str(bundle/'client-policy.json')+':/client-policy.json:ro',
                   '-v','/tmp/v2-replay/measured-client:/client:ro','-v',str(out)+':/result','-w','/work',
                   'fv-zdr-v2-cose-proof:local','python3','-B','proof/padded-x86-nitro/capture.py',
                   '/client','/client-policy.json',str(port),'/result/session']
        with (proxy(port) if cut else nullcontext(port)) as destination:
            command[-2]=str(destination)
            result=subprocess.run(command,capture_output=True,text=True,timeout=300)
        (out/'capture.log').write_text(result.stderr)
        result.check_returncode()
        check=json.loads((out/'session/summary.json').read_text())
        report['relay_exit']=relay_process.wait(timeout=30)
        report['answer']=check['answer']
        if cut: report['forwarded_receipt_bytes']=35
        report['passed']=report['relay_exit']==0 and check['receipt_matches_observed_response'] and check['client_exit']==0

except Exception as exc:
    report['error']=str(exc)
finally:
    if relay_process is not None and relay_process.poll() is None:
        relay_process.terminate()
        try:relay_process.wait(timeout=5)
        except subprocess.TimeoutExpired:relay_process.kill();relay_process.wait()
    try:
        current=enclaves(); report['state_after_request']=current
        if enclave_id is None:
            owned=[row['EnclaveID'] for row in current if row.get('EnclaveName')=='fv-zdr-local-'+out.name]
            if len(owned)==1:enclave_id=owned[0]
        if enclave_id and any(x['EnclaveID']==enclave_id for x in current):
            stopped=nitro('terminate-enclave','--enclave-id',enclave_id)
            (out/'cleanup.log').write_text(stopped.stdout+stopped.stderr)
        report['remaining_enclaves']=enclaves()
    finally:
        if reserved:
            current=read_pool()
            if current==requested:write_pool(before)
            elif before<current<requested and not report.get('remaining_enclaves'):write_pool(before)
        report['final_small_hugepages']=read_pool()
        report['finished_utc']=now()
        (out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps(report,indent=2),flush=True)
sys.exit(0 if report.get('passed') and report.get('final_small_hugepages')==before else 1)
