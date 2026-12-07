import socket
import threading
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import MagicMock,patch
import unittest
from time import perf_counter
from private_fixed_relay import read_frame,write_frame


class Input:
    def __init__(self,data):
        self.data=iter(data)
        self.count=0

    def recv_into(self,dst):
        if len(dst)!=1:
            raise AssertionError("nonunit read")
        self.count+=1
        value=next(self.data,None)
        if value is None:
            return 0
        dst[0]=value
        return 1


class Output:
    def __init__(self,stop=None):
        self.data=bytearray()
        self.stop=stop

    def send(self,src):
        if len(src)!=1:
            raise AssertionError("nonunit write")
        if len(self.data)==self.stop:
            return 0
        self.data.extend(src)
        return 1


class FixedRelay(unittest.TestCase):
    def test_counts_and_bytes(self):
        for n in (32,48,154,177,12438,16445):
            data=bytes((i%256 for i in range(n)))
            wire=n.to_bytes(4,"big")+data
            source,dest=Input(wire),Output()
            write_frame(dest,read_frame(source,n,n))
            self.assertEqual(source.count,n+4)
            self.assertEqual(dest.data,wire)

    def test_rejects_bad_width_before_body(self):
        for n in (153,155,2**32-1):
            source=Input(n.to_bytes(4,"big"))
            with self.assertRaisesRegex(ValueError,"protocol bounds"):
                read_frame(source,154,154)
            self.assertEqual(source.count,4)

    def test_failed_prefix(self):
        wire=(154).to_bytes(4,"big")+bytes(range(154))
        for n in (0,1,3,4,17,157):
            with self.assertRaisesRegex(ValueError,"truncated"):
                read_frame(Input(wire[:n]),154,154)
            dest=Output(n)
            with self.assertRaisesRegex(ValueError,"incomplete"):
                write_frame(dest,wire[4:])
            self.assertEqual(dest.data,wire[:n])

    def test_actual_submission_exchange(self):
        from private_completion_hardware import FIELDS
        from private_ingress_hardware import CLIENT,collect_profile
        from private_fixed_relay import PROFILE
        frames={name:bytes((i%251 for i in range(lo))) for _,name,lo,_ in FIELDS}
        sides={}
        for side in ("caller","guest"):
            chunks=[frames[name] for src,name,_,_ in FIELDS if src==side]
            sides[side]=b"".join(len(data).to_bytes(4,"big")+data for data in chunks)

        class Endpoint(Input,Output):
            def __init__(self,data):
                self.incoming=BytesIO(data)
                self.data=bytearray()
                self.stop=None
                self.count=0
            def recv_into(self,dst):
                self.count+=1
                self.assert_unit(dst)
                return self.incoming.readinto(dst)
            def assert_unit(self,dst):
                if len(dst)!=1:
                    raise AssertionError("wrong fixed request")
            def recv(self,n):
                return self.incoming.read(min(n,7))
            def sendall(self,data):
                self.data.extend(data)
            def settimeout(self,timeout):
                pass
            def __enter__(self):
                return self
            def __exit__(self,*args):
                pass

        for fixed in (False,True):
            with TemporaryDirectory() as tmp:
                out=Path(tmp)
                cli=out/"client"
                cli.write_bytes(b"fixture caller")
                peers={s:Endpoint(data) for s,data in sides.items()}
                listener=MagicMock()
                listener.__enter__.return_value=listener
                listener.accept.return_value=(peers["caller"],("127.0.0.1",12345))
                child=MagicMock()
                child.__enter__.return_value=child
                child.wait.return_value=0
                child.stdin=BytesIO()
                def run(service,guest,identity,cpus,mib,out,timeout,report,port,exchange):
                    self.assertEqual(report.get("ingress_relay"),PROFILE if fixed else None)
                    exchange(peers["guest"],out,report)
                with patch("private_ingress_hardware.run_exchange",run), \
                     patch("private_ingress_hardware.socket.socket",return_value=listener), \
                     patch("private_ingress_hardware.subprocess.Popen",return_value=child):
                    identity={"components":{"/usr/bin/v3-recipient-origin":{"sha256":"origin"},
                        "/opt/v3/nitro-framed-client":{"sha256":CLIENT}},"pcrs":{f"PCR{i}":"p" for i in range(3)}}
                    collect_profile(None,None,cli,set(),"admitted",out,identity,sha256(cli.read_bytes()).hexdigest(),
                                    "origin",FIELDS,export=True,fixed_relay=fixed)
                self.assertEqual(peers["guest"].data,sides["caller"])
                self.assertEqual(peers["caller"].data,sides["guest"])
                for side in sides:
                    self.assertEqual(peers[side].count,len(sides[side]) if fixed else 0)
                for name,data in frames.items():
                    self.assertEqual((out/f"{name}.bin").read_bytes(),data)

    def test_loopback_fragmented_submission(self):
        # Exercise Python timeout mode on the same TCP family as the host caller.
        data=bytes(i%251 for i in range(16445))
        wire=len(data).to_bytes(4,"big")+data
        with socket.socket() as listener:
            listener.bind(("127.0.0.1",0))
            listener.listen()
            with socket.create_connection(listener.getsockname(),timeout=5) as caller:
                conn,_=listener.accept()
                with conn:
                    conn.settimeout(5)
                    received=[]
                    def exchange():
                        payload=read_frame(conn,len(data),len(data))
                        received.append(payload)
                        write_frame(conn,payload)
                    start=perf_counter()
                    worker=threading.Thread(target=exchange)
                    worker.start()
                    try:
                        for i in range(0,len(wire),7):
                            caller.sendall(wire[i:i+7])
                        caller.shutdown(socket.SHUT_WR)
                        result=bytearray()
                        while len(result)<len(wire):
                            part=caller.recv(len(wire)-len(result))
                            if not part:
                                break
                            result.extend(part)
                    finally:
                        worker.join(timeout=6)
                    self.assertFalse(worker.is_alive())
                    self.assertEqual(received,[data])
                    self.assertEqual(result,wire)
                    print(f"16,449-byte loopback read and forward in {perf_counter()-start:.3f}s")


if __name__=="__main__":
    unittest.main()
