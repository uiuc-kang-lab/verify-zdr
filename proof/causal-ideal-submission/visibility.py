"""Type-check the public and protected API after erasure with the ordinary compiler."""
import subprocess


def check(work, verus):
    source = work/'api_probe.rs'
    command = ['rustc','--edition','2021','--crate-type','lib','--emit','metadata',
               '-L',f'dependency={verus.parent}','-L',f'dependency={work}',
               '--extern',f'confined_boundary={work}/libconfined_boundary.rlib',
               '--extern',f'confined_producer={work}/libconfined_producer.rlib',str(source)]
    prelude = """use confined_boundary::noise_nk::Primitives;
use confined_boundary::effects::measured_prelude::dummy_epoch::{Ready,AuthenticatedRequest};
use confined_boundary::artifact_loader::Primitives as Loader;
use confined_producer::ideal_private_completion::{Deferred,PrivateResult,Selection};
"""
    vectors = {
        'ordinary authenticated count': (
            'pub fn size<C:Primitives>(r:AuthenticatedRequest<C>)->usize{r.public_length()}',None),
        'no evaluation from deferred state':(
            "pub fn bad<'a,'q,K:Selection,C:Primitives>(r:Deferred<'a,'q,K,C>){r.evaluate();}",'E0599'),
        'no protected answer size accessor':(
            "pub fn bad<'a,L:Loader,K:Selection>(r:PrivateResult<'a,L,K>){let _=r.pending.response_length();}",'E0616'),
        'no read proof from original Ready':(
            'pub fn bad<C:Primitives>(r:Ready<C>)->usize{r.public_length()}','E0599'),
    }
    controls = {}
    for label,(code,diagnostic) in vectors.items():
        source.write_text(prelude+code+'\n')
        out = subprocess.run(command,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if diagnostic is None:
            if out.returncode:
                raise ValueError('baseline erasure failed\n'+out.stdout[-2500:])
        else:
            if out.returncode==0 or f'error[{diagnostic}]' not in out.stdout:
                raise ValueError('missing erasure control '+label+'\n'+out.stdout[-1800:])
            controls[label]=diagnostic
    return controls
