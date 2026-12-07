"""Run the unsigned ARM64 client until its peer closes after the challenge."""
import json
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

from build import ROOT, replay


def run(client):
    qemu = shutil.which('qemu-aarch64')
    if qemu is None:
        raise ValueError('qemu-aarch64 required')
    with tempfile.TemporaryDirectory() as tmp, socket.socket() as listener:
        ref = json.loads((ROOT/'tee/nitro/local-validation.json').read_bytes())
        policy = Path(tmp)/'policy.json'
        policy.write_text(json.dumps({'manifest':{'version':1,'model_bytes':1192099840,
            'executable_sha256':'01'*32,'model_sha256':ref['real_model_encrypted_session']['model_sha256'],
            'tokenizer_sha256':ref['tokenizer_sha256']}, **{f'pcr{i}':f'{i+1:02x}'*48 for i in range(3)}}))
        listener.bind(('127.0.0.1',0))
        listener.listen()
        listener.settimeout(20)
        addr = '127.0.0.1:' + str(listener.getsockname()[1])
        with subprocess.Popen([qemu,client,policy,addr,'1'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc:
            try:
                sock,_ = listener.accept()
                with sock:
                    sock.settimeout(20)
                    with sock.makefile('rb') as stream:
                        header = stream.read(4)
                        if header != (32).to_bytes(4,'big') or len(stream.read(32)) != 32:
                            raise ValueError('invalid challenge')
                        sock.shutdown(socket.SHUT_WR)
                        if stream.read(1):
                            raise ValueError('unexpected bytes following challenge')
                # Stdin remains open and empty throughout the wait.
                status = proc.wait(20)
                diagnostic = proc.stderr.read()
                if status != 1 or proc.stdout.read() or diagnostic.strip() != b'nitro-client: request failed':
                    raise ValueError((status,diagnostic))
            finally:
                if proc.poll() is None:
                    proc.kill()
    return {'client_sha256':replay.fixture.sha(client),'emulator':subprocess.check_output([qemu,'--version'],text=True).splitlines()[0],
            'challenge_frame_bytes':36,'following_client_bytes':0,'stdout_bytes':0,'exit_after_peer_eof':status}


if __name__=='__main__':
    print(json.dumps(run(Path(sys.argv[1]).resolve()),sort_keys=True,indent=2))
