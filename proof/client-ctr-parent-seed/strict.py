"""Full predecessor byte laws plus finite weighted support of the actual returned seed."""
import hashlib
import re
import subprocess


def require(ok,text):
    if not ok:raise ValueError(text)


def run(verus,root,here,work):
    dest=work/"strict";dest.mkdir()
    mods={name:root/"proof"/leaf/(name+".rs") for name,leaf in
          (("history","client-p384-native-blinding"),("law","client-p384-retained-draw"),
           ("support","client-ctr-block-state"),("scalar","client-reseed-scalar-continuity"))}
    mods["population"]=here/"population.rs"
    for n,p in mods.items():(dest/(n+".rs")).write_bytes(p.read_bytes())
    main=dest/"main.rs";main.write_text("mod history; mod law; mod support; mod scalar; mod population;\n")
    def check(extra):
        p=subprocess.run([verus,"--num-threads","1","--triggers-mode","silent","--crate-type","lib",
                          *extra,main],cwd=dest,capture_output=True,text=True,timeout=240)
        log=p.stdout+p.stderr
        m=re.search(r'verification results:: (\d+) verified, (\d+) errors?',log)
        require(m,"missing Verus diagnosis: "+log[-750:])
        return p.returncode,log,int(m[1]),int(m[2])
    code,log,n,errors=check(["--no-cheating"])
    require(code==errors==0 and n>=53 and 'partial verification' not in log,"incomplete full Verus proof")
    out={}
    for label,old,new,fn in (
        ("replace the repeated-block numerator by an extra ticket","==(3*support::b()-2)*law::alphabet()*weight(xs,false)",
         "==(3*support::b()-1)*law::alphabet()*weight(xs,false)","observable_seed_gap"),
        ("count every issued seed as unsupported","!unsupported_only || !support::supported(history::big_endian(bytes))",
         "!unsupported_only || support::supported(history::big_endian(bytes))","no_repeated_blocks")):
        source=mods["population"].read_text();require(source.count(old)==1,"ambiguous Verus mutation")
        (dest/"population.rs").write_text(source.replace(old,new))
        c,l,_,e=check(["--verify-only-module","population","--verify-function","*"+fn])
        require(c!=0 and e>0 and "postcondition not satisfied" in l and "population.rs:" in l and "timed out" not in l
                and "resource limit" not in l,"unexpected Verus negative control "+label+": "+l[-700:])
        out[label]="rejected postcondition"
    return dict(obligations=n,modules_sha256={n:hashlib.sha256(p.read_bytes()).hexdigest() for n,p in mods.items()},
                controls=out)
