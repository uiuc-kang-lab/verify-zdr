"""Compose the native decoder's 28 hidden-state/cache transitions and final logits."""
import argparse
from pathlib import Path

from check_activation import check as activation
from check_cache import instructions
from check_cache_history import check as attention
from check_embedding_entry import check as embedding
from check_head_value import check as heads
from check_weight_slices import DECODER, LOGITS, check as dispatch
from check_wipe import block


def check_values(binary, layer_dispatch=dispatch):
    # Intern vector expressions. A shared ID denotes the same full canonical
    # vector; it has no numerical interpretation and no hash-collision axiom.
    expressions = {}
    def term(op,*args):
        key=(op,*args)
        return expressions.setdefault(key,len(expressions))
    def weight(byte_offset,byte_length):
        return term("BF16 slice",byte_offset,byte_length)

    hidden_addr = DECODER+0x68
    hidden = term("embedding", "token")
    cache = term("initial canonical cache")
    buffers = {hidden_addr:hidden}
    history = cache
    next_layer = 0

    def layer(index,events):
        nonlocal hidden,cache,history,next_layer
        if index != next_layer:
            raise ValueError("skipped layer")
        next_layer += 1
        # Actual producers and consumers at the measured call/block cuts.
        for kind,*args in events:
            if kind in ("norm","matrix"):
                off,size,_,_,src,dst = args
                buffers[dst] = term(kind,weight(off,size),buffers[src])
            elif kind=="heads":
                q,k,qw,kw=args
                for address,off in ((q,qw),(k,kw)):
                    buffers[address]=term("head",weight(off,256),buffers[address],"position")
            elif kind=="append":
                l,k,v=args
                history=term("append",history,l,buffers[k],buffers[v])
            elif kind=="attention":
                l,q,dst=args
                buffers[dst]=term("attention",buffers[q],history,l,"position")
            elif kind in ("silu","add"):
                dst,src=args
                buffers[dst]=term(kind,buffers[dst],buffers[src])
            else:
                raise ValueError("unmodeled layer operation "+kind)

        # Independent source split: consecutive BF16 elements in the order
        # of decoder_model::split; no native addresses enter this recurrence.
        offset=2*(155582464+15730944*index)
        slices=[]
        for count in (1024,2048*1024,1024**2,1024**2,1024*2048,128,128,
                      1024,3072*1024,3072*1024,1024*3072):
            slices.append(weight(offset,2*count))
            offset+=2*count
        pre,q,k,v,o,qs,ks,post,g,u,d=slices
        normalized=term("norm",pre,hidden)
        query=term("head",qs,term("matrix",q,normalized),"position")
        key=term("head",ks,term("matrix",k,normalized),"position")
        value=term("matrix",v,normalized)
        cache=term("append",cache,index,key,value)
        attended=term("attention",query,cache,index,"position")
        residual=term("add",hidden,term("matrix",o,attended))
        normalized=term("norm",post,residual)
        gated=term("silu",term("matrix",g,normalized),term("matrix",u,normalized))
        hidden=term("add",residual,term("matrix",d,gated))
        if (buffers[hidden_addr],history)!=(hidden,cache):
            raise ValueError(f"different hidden state or cache at layer {index}")

    layer_dispatch(binary,layer)
    expected=term("matrix",weight(0,2*155582464),
                  term("norm",weight(2*596048896,2048),hidden))
    if next_layer!=28 or buffers[LOGITS]!=expected:
        raise ValueError("different terminal logits")


def check(original,revised,z3):
    embedding(revised,z3)
    heads(original,revised,z3)
    attention(original,revised,z3)
    activation(revised,z3)
    check_values(revised)
    step=instructions(revised,"7decoderNtB4_7Decoder4step","T")
    block(step,0x48281,"""mov $0xff,%al
add $0x2b8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    print("bounded BF16 decoder step: 28 hidden states, chronological cache and canonical logits match the source")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original",type=Path)
    cli.add_argument("revised",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.original,args.revised,args.z3)
