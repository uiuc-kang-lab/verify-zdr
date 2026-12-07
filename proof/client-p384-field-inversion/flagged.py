"""Specialize the frozen 384-bit fixed-window scanner to the field modulus."""
import inspect
import ctypes
import hashlib
import json
import runpy
import sys
from unittest.mock import patch
from pathlib import Path
HERE=Path(__file__).resolve().parent
WINDOW=HERE.parent/'client-p384-inverse-window'
sys.path.insert(0,str(WINDOW))
window=runpy.run_path(str(WINDOW/'check.py'),run_name='fixed_window_source')
import schedule
from schedule import Runner
from dispatch import P
def run(elf):
    ctypes.CDLL('libLLVM.so.19.1')
    library,={Path(line.split()[-1]) for line in Path('/proc/self/maps').read_text().splitlines() if 'libLLVM' in line}
    with library.open('rb') as stream:decoder=hashlib.file_digest(stream,'sha256').hexdigest()
    if decoder!='3523f50f635d2a1ea47518a392451f2854b92823ceaf1345fb806099dd1a3b8a':raise ValueError('wrong fixed-path decoder')
    data,_,_=window['selected'](elf);src,rom=window['linked'](data);ops=window['code'](src)
    results=[]
    for output in (schedule.OUT,schedule.BASE):
        with patch.object(schedule,'OUT',output):
            results.extend(Runner(ops,src,P,rom,align).verify() for align in (0,16,32,48))
    if any(r!=results[0] for r in results[1:]):raise ValueError('alignment alters field fixed scan')
    return {**results[0],'llvm_decoder_sha256':decoder}
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1])),sort_keys=True))
