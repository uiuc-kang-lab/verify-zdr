"""Synchronous pipe to the erased program, reporting only returned peer operations."""
import subprocess


def line(row):
    slot,kind,data,count=row
    return f"{slot} {kind} {data or '-'} {count}\n"


def parse(s):
    n,stop,terminal,a,b,early,late=s.split()
    return (int(n),int(stop),int(terminal),*(bytes.fromhex('' if v=='-' else v) for v in (a,b)),int(early),int(late))


class Feed:
    def __init__(self, exe):
        self.proc=subprocess.Popen([exe,'1000'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        self.last=parse(self.proc.stdout.readline())
        self.rows=[]
        self.acks=[self.last]

    def append(self,row):
        self.proc.stdin.write(line(row))
        self.proc.stdin.flush()
        self.last=parse(self.proc.stdout.readline())
        self.rows.append(row)
        self.acks.append(self.last)

    def finish(self):
        self.proc.stdin.close()
        self.proc.stdout.close()
        if self.proc.wait(timeout=15)!=0:
            raise ValueError('peer observer failed')

    def __enter__(self):
        return self

    def __exit__(self,typ,unused,tb):
        if typ is not None and self.proc.poll() is None:
            self.proc.terminate()
        self.finish()
