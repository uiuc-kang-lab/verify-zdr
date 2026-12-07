"""Collect parent VSOCK metadata during the stopped-receipt Nitro qualification."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time
import uuid

HERE=Path(__file__).resolve().parent


def collect(bundle,out):
    instance=Path("/sys/kernel/tracing/instances")/("fv-zdr-"+uuid.uuid4().hex)
    def root(*args,**kwargs):
        return subprocess.run(["sudo","-n",*map(str,args)],check=True,**kwargs)
    def write(path,value):
        root("tee",path,input=value+"\n",text=True,stdout=subprocess.DEVNULL)
    if out.exists():
        raise ValueError("capture directory already exists")
    root("mkdir",instance)
    try:
        write(instance/"tracing_on","0")
        with subprocess.Popen([sys.executable,"-B",HERE/"host_capture.py",bundle,out,"--cut-receipt"]) as child:
            try:
                deadline=time.monotonic()+120
                launch=out/"launch.json"
                while not launch.exists() or launch.stat().st_size==0:
                    if child.poll() is not None or time.monotonic()>deadline:
                        raise ValueError("no enclave launch record")
                    time.sleep(.005)
                cid=int(json.loads(launch.read_bytes())["EnclaveCID"])
                for kind,side in (("alloc","dst"),("recv","src")):
                    event=instance/f"events/vsock/virtio_transport_{kind}_pkt"
                    write(event/"filter",f"{side}_cid == {cid} && {side}_port == 5000")
                    write(event/"enable","1")
                write(instance/"tracing_on","1")
                if child.wait(timeout=360):
                    raise ValueError("Nitro capture failed")
            finally:
                if child.poll() is None:
                    child.terminate()
                    child.wait(timeout=100)
        write(instance/"tracing_on","0")
        with (out/"vsock-events.txt").open("xb") as f:
            root("cat",instance/"trace",stdout=f)
    finally:
        root("rmdir",instance)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    collect(args.bundle.resolve(),args.output.resolve())
