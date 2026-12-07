"""Find the selected source and linked instruction fragments used by the cancellation theorem."""
import runpy
import struct

RANGES = {'main':(0x38aad0,68), 'guard':(0x3890a8,28), 'body':(0x513518,56), 'construct':(0x513478,160)}
HELPERS = {'error_constructor':0x5271e8,'box_allocation':0x38ac2c,'response_destructor':0x389578,'deallocator':0x38b0c8}
SYMBOLS = {0x38a354:('12nitro_client4main',2264),0x3890a8:('12nitro_client16release_response',236),
           0x513518:('8Response4body',56),0x513478:('8Response18from_adapter_parts',160),
           0x5271e8:('5error5Error3new',216),0x38ac2c:('14box_new_uninit',60)}

def require(test, message):
    if not test:
        raise ValueError(message)


def bind(root,raw,work):
    from binding import bind as bind_parent, target, sha
    env, parent=bind_parent(root,raw,work)
    functions,mapped=runpy.run_path(str(root/'proof/machine/check.py'))['symbols'](raw)
    for pc,(marker,size) in SYMBOLS.items():
        matches=[f for f in functions if f['address']==pc and f['size']==size and marker in f['symbol']]
        require(len(matches)==1, f'changed symbol at {pc:x}')
    def at(pc,size):
        [segment]=[m for m in mapped if m['address']<=pc and pc+size<=m['address']+m['file_bytes']]
        i=segment['file_offset']+pc-segment['address']
        return raw[i:i+size]
    env['ZDR_CANCEL_CODE']=str(work)
    spans={}
    for tag,(pc,n) in RANGES.items():
        data=at(pc,n)
        (work/(tag+'.bin')).write_bytes(data)
        spans[tag]={'address':pc,'bytes':n,'sha256':sha(data)}
    edges={0x38aad8:0x513518,0x38aaf0:0x3890a8,0x38ab00:0x38ac2c,0x38ab10:0x389578,0x3890c0:0x5271e8}
    for pc,dest in edges.items():
        word=struct.unpack('<I',at(pc,4))[0]
        require(word>>26==(5 if pc==0x3890c0 else 37) and target(word,pc)==dest,'wrong linked call target')
    require(parent['direct_calls']['response_output_error']=={'pc':0x38ab10,'target':0x389578},
            'wrong parent destructor')
    return env, {'spans':spans,'helpers':HELPERS,'direct_edges':{hex(pc):dest for pc,dest in edges.items()},
                 'response_destructor_sha256':parent['destructors']['response']['sha256']}
