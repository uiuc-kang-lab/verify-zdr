use vstd::prelude::*;
use crate::decoder_model as dm;
use crate::decoder_composition::layer_weights;

verus! {

proof fn nested(s: Seq<f32>, a: int, b: int, i: int, j: int)
    requires 0 <= a <= b <= s.len(), 0 <= i <= j <= b - a,
    ensures s.subrange(a,b).subrange(i,j) == s.subrange(a+i,a+j),
{
    assert(s.subrange(a,b).subrange(i,j) =~= s.subrange(a+i,a+j));
}

pub proof fn physical_bf16_layer_slices(w: Seq<f32>, l: int)
    requires w.len() == 596049920, 0 <= l < 28,
    ensures ({
        let b: int = 311164928 + 31461888*l;
        let v = dm::split(layer_weights(w,l));
        &&& v.pre == w.subrange(b/2,(b+2048)/2)
        &&& v.query == w.subrange((b+2048)/2,(b+4196352)/2)
        &&& v.key == w.subrange((b+4196352)/2,(b+6293504)/2)
        &&& v.value == w.subrange((b+6293504)/2,(b+8390656)/2)
        &&& v.output == w.subrange((b+8390656)/2,(b+12584960)/2)
        &&& v.query_norm == w.subrange((b+12584960)/2,(b+12585216)/2)
        &&& v.key_norm == w.subrange((b+12585216)/2,(b+12585472)/2)
        &&& v.post == w.subrange((b+12585472)/2,(b+12587520)/2)
        &&& v.gate == w.subrange((b+12587520)/2,(b+18878976)/2)
        &&& v.up == w.subrange((b+18878976)/2,(b+25170432)/2)
        &&& v.down == w.subrange((b+25170432)/2,(b+31461888)/2)
    }),
{
    let a = 155582464 + 15730944*l;
    let b = a + 15730944;
    nested(w,a,b,0,1024);
    nested(w,a,b,1024,2098176);
    nested(w,a,b,2098176,3146752);
    nested(w,a,b,3146752,4195328);
    nested(w,a,b,4195328,6292480);
    nested(w,a,b,6292480,6292608);
    nested(w,a,b,6292608,6292736);
    nested(w,a,b,6292736,6293760);
    nested(w,a,b,6293760,9439488);
    nested(w,a,b,9439488,12585216);
    nested(w,a,b,12585216,15730944);
}

} // verus!
