use vstd::prelude::*;
verus! {

// Each function below acts on canonical binary32 words. The linked numeric
// checker supplies the actual maximum, numerator, addition and division.
pub open spec fn left_fold(s: Seq<u32>, start: u32, combine: spec_fn(u32,u32)->u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { start } else { combine(left_fold(s, start, combine, (k-1) as nat), s[k-1]) }
}

pub proof fn maximum_trip(s: Seq<u32>, select: spec_fn(u32,u32)->u32, k: nat)
    requires k < s.len(),
    ensures left_fold(s,0xff800000u32,select,k+1)
        == select(left_fold(s,0xff800000u32,select,k),s[k as int]),
{}

pub open spec fn filled(original: Seq<u32>, values: Seq<u32>, k: nat) -> Seq<u32> {
    Seq::new(original.len(), |i:int| if i < k { values[i] } else { original[i] })
}

pub proof fn replace_next(original: Seq<u32>, values: Seq<u32>, k: nat)
    requires values.len() == original.len(), k < original.len(),
    ensures filled(original, values, k)[k as int] == original[k as int],
            filled(original, values, k).update(k as int, values[k as int])
                == filled(original, values, k+1),
{
    assert(filled(original, values, k).update(k as int, values[k as int])
        =~= filled(original, values, k+1));
}

pub open spec fn native_numerators(s: Seq<u32>, num: spec_fn(u32)->u32, add: spec_fn(u32,u32)->u32,
                                   k: nat) -> (Seq<u32>, u32)
    decreases k,
{
    if k == 0 { (s,0u32) } else {
        let (buf,sum) = native_numerators(s,num,add,(k-1) as nat);
        let p = num(buf[k-1]);
        (buf.update(k-1,p), add(sum,p))
    }
}

pub proof fn numerator_and_sum(s: Seq<u32>, num: spec_fn(u32)->u32, add: spec_fn(u32,u32)->u32, k:nat)
    requires k <= s.len(),
    ensures ({
        let expected = Seq::new(s.len(), |i:int| num(s[i]));
        let (buf,sum) = native_numerators(s,num,add,k);
        buf == filled(s,expected,k) && sum == left_fold(expected,0u32,add,k)
    }),
    decreases k,
{
    let expected = Seq::new(s.len(), |i:int| num(s[i]));
    if k == 0 {
        assert(s =~= filled(s,expected,0));
    } else {
        numerator_and_sum(s,num,add,(k-1) as nat);
        replace_next(s,expected,(k-1) as nat);
        assert(expected[k-1] == num(s[k-1]));
    }
}

// A vector trip reads eight old words then stores all eight quotients.
// A scalar trip reads and writes one. Distinct lanes use the same denominator.
pub open spec fn native_divide(buf:Seq<u32>, k:nat, width:nat, quotient:spec_fn(u32)->u32) -> Seq<u32> {
    Seq::new(buf.len(),|i:int| if k <= i < k+width { quotient(buf[i]) } else { buf[i] })
}

pub proof fn division_trip(s:Seq<u32>, k:nat, width:nat, quotient:spec_fn(u32)->u32)
    requires width == 1 || width == 8, k+width <= s.len(),
    ensures ({
        let values = Seq::new(s.len(),|i:int| quotient(s[i]));
        native_divide(filled(s,values,k),k,width,quotient) == filled(s,values,k+width)
    }),
{
    let values = Seq::new(s.len(),|i:int| quotient(s[i]));
    assert(native_divide(filled(s,values,k),k,width,quotient) =~= filled(s,values,k+width));
}

pub proof fn completed(s:Seq<u32>, values:Seq<u32>)
    requires s.len() == values.len(),
    ensures filled(s,values,0) == s, filled(s,values,s.len()) == values,
{
    assert(filled(s,values,0) =~= s);
    assert(filled(s,values,s.len()) =~= values);
}
}
