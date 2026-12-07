import hashlib,json,os,pathlib,resource,subprocess,time
exports=pathlib.Path('/mnt/zdr-export')
project=pathlib.Path.home()/'zdr-linux'
binary=project/'target/embedded/qwen-embedded'
receipt=json.loads((exports/'vm-receipt.json').read_text())
reference_path=exports/'reports/embedded-reference.json'
reference=json.loads(reference_path.read_text())
def digest(path):
    with path.open('rb') as file:return hashlib.file_digest(file,'sha256').hexdigest()
assert digest(binary)==receipt['executable_sha256']
assert digest(reference_path)==receipt['validation']['reports_sha256']['embedded-reference.json']
assert 'torch' not in __import__('sys').modules
records=[]
for case in reference['cases']:
    started=time.monotonic()
    parent_rss_before=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024
    process=subprocess.Popen([str(binary),'8'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,text=True,cwd='/tmp')
    process.stdin.write(case['user']);process.stdin.close()
    output=process.stdout.read();diagnostic=process.stderr.read()
    _,status,usage=os.wait4(process.pid,0)
    process.returncode=os.waitstatus_to_exitcode(status)
    assert process.returncode==0,(case['user'],process.returncode,diagnostic)
    assert output==case['output']+'\n',(case['user'],output,case['output'])
    records.append({'user':case['user'],'output':case['output'],'exact':True,
        'elapsed_seconds':time.monotonic()-started,'peak_rss_bytes':usage.ru_maxrss*1024,
        'user_cpu_seconds':usage.ru_utime,'system_cpu_seconds':usage.ru_stime,
        'parent_peak_rss_before_spawn_bytes':parent_rss_before,'process_summary':diagnostic.strip()})
    print(json.dumps(records[-1],ensure_ascii=False),flush=True)
report={'passed':True,'source_commit':receipt['source_commit'],
    'executable_sha256':receipt['executable_sha256'],
    'reference_report_sha256':digest(reference_path),
    'measurement_script_sha256':digest(pathlib.Path(__file__)),
    'measurement':'Linux wait4 per-child peak RSS, lightweight Python parent with no Torch/model imports',
    'guest':receipt['guest'],'cases':records,
    'maximum_case_peak_rss_bytes':max(case['peak_rss_bytes'] for case in records),
    'original_launch_inclusive_high_water_bytes':reference['max_child_rss_bytes'],
    'scope':'Supplemental public-fixture measurement of unchanged native Linux binary; not steady-state or TEE service memory proof.'}
(exports/'clean-launch.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
