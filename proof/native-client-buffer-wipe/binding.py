"""Bind two destructors and their direct callers to executable bytes in the selected client ELF."""
import hashlib
from pathlib import Path
import runpy
import struct

BASE = {'vector': 0x389194, 'response': 0x389578}
MAIN = 0x38a354
DEALLOC = 0x38b0c8
CALLS = {
    'prompt_after_encode': (0x38aa80, 'vector'), 'body_after_request': (0x38aacc, 'vector'),
    'response_output_error': (0x38ab10, 'response'), 'prompt_at_error': (0x38ab34, 'vector'),
    'body_request_error': (0x38ab70, 'vector'), 'response_output_ok': (0x38ab8c, 'response'),
}
SYMBOLS = {
    BASE['vector']: (80, '7zeroize9ZeroizingINtNtCsiLzxPnDmzu0_5alloc3vec3VechE'),
    BASE['response']: (80, '_12confined_tee7channel8ResponseE'), MAIN: (2264, '_12nitro_client4main'),
    DEALLOC: (4, '___rustc14___rust_dealloc'), 0x38ed68: (196, '8protocol14encode_request'),
    0x389ff4: (856, '8protocol7requestN'), 0x3890a8: (236, '12nitro_client16release_response'),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def target(insn, pc):
    imm = insn & 0x3ffffff
    return pc + 4*(imm-(1 << 26) if imm & (1 << 25) else imm)


def bind(root, raw, work):
    functions, segments = runpy.run_path(str(root/'proof/machine/check.py'))['symbols'](raw)
    def code(pc, length):
        [segment] = [s for s in segments if s['address'] <= pc and pc+length <= s['address']+s['file_bytes']]
        start = segment['file_offset']+pc-segment['address']
        return raw[start:start+length]
    for pc, (size, name) in SYMBOLS.items():
        at = [f for f in functions if f['address'] == pc and f['size'] == size and name in f['symbol']]
        require(len(at) == 1, f'wrong linked function at {pc:x}')
    rows = {name: code(base,80) for name,base in BASE.items()}
    require(rows['vector'][:72] == rows['response'][:72] and rows['vector'][76:] == rows['response'][76:],
            'mismatched destructor bodies')
    env = {}
    def write(name, part):
        path = work/(name+'.bin')
        path.write_bytes(part)
        env[name] = str(path)
    write('ZDR_CLIENT_DROP_BODY', rows['vector'][:72])
    for tag, name in [('VEC','vector'),('RESPONSE','response')]:
        write('ZDR_'+tag+'_DROP_FULL', rows[name])
        write('ZDR_'+tag+'_DROP_EXIT', rows[name][68:])
        word = struct.unpack_from('<I',rows[name],72)[0]
        require(word>>26 == 5 and target(word, BASE[name]+72) == DEALLOC, 'wrong deallocator branch')
    found = {}
    for s in segments:
        for i,(word,) in enumerate(struct.iter_unpack('<I',code(s['address'],s['file_bytes']))):
            pc=s['address']+4*i
            if word>>26 in (5,37) and target(word,pc) in BASE.values():
                found[pc] = (word>>26,target(word,pc))
    expected = {pc:(37,BASE[name]) for pc,name in CALLS.values()}
    require(found==expected, 'direct branch census differs')
    for pc,dest in [(0x38aa50,0x38ed68),(0x38aa98,0x389ff4),(0x38aaf0,0x3890a8)]:
        word = int.from_bytes(code(pc,4),'little')
        require(word>>26 == 37 and target(word,pc)==dest, 'CLI source call differs')
    # The conditional immediately after release_response selects the success edge.
    require(int.from_bytes(code(0x38aaf4,4),'little') == 0xb40004a0, 'output decision differs')
    env['ZDR_CLIENT_DROP_CALLS']=str(work)
    for label,(pc,_) in CALLS.items():
        (work/(label+'.bin')).write_bytes(code(pc,4))
    return env, {
        'destructors': {name:{'entry':BASE[name],'bytes':80,'sha256':sha(data)} for name,data in rows.items()},
        'main_sha256':sha(code(MAIN,2264)), 'main':MAIN, 'deallocator':DEALLOC,
        'direct_calls':{label:{'pc':pc,'target':BASE[tag]} for label,(pc,tag) in CALLS.items()},
        'handoff':{'zero_capacity':'caller link','positive_capacity':'__rust_dealloc(pointer, capacity, 1)'},
        'architectural_write_offsets':{'initialized_pass_byte':20,'descriptor_length_reset':36,'capacity_pass_byte':60},
    }
