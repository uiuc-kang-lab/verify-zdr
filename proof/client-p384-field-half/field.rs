use vstd::prelude::*;
verus! {
pub open spec fn prime()->int { 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319int }
pub open spec fn radix384()->int { 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816int }
pub open spec fn lift(t:int)->int { if t%2==0 { t } else { t+prime() } }
pub open spec fn coordinate(t:int)->int { lift(t)/2 }

/// The native branch computes a canonical representative of t/2 in F_p.
pub proof fn field_half(t:int)
    requires 0<=t<prime()
    ensures 0<=lift(t)<2*prime(),lift(t)%2==0,
            0<=coordinate(t)<prime(),2*coordinate(t)==lift(t),
            (2*coordinate(t))%prime()==t
{
    if t%2==1 {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(t,prime());
    }
}

/// The seventh carry word is needed even though both field operands have at most six words.
pub proof fn storage(t:int)
    requires 0<=t<prime()
    ensures lift(t)/radix384()==(if t%2==1 && t>=radix384()-prime() {1int} else {0int}),
            coordinate(t)<radix384(),lift(t)<2*radix384()
{
    field_half(t);
}

pub proof fn exact_carry_boundary()
    ensures lift(radix384()-prime())==radix384(),
            coordinate(radix384()-prime())==radix384()/2
{}

/// The representative equation commutes with multiplication by a decoding factor.
pub proof fn decoded(t:int,factor:int)
    requires 0<=t<prime()
    ensures (2*coordinate(t)*factor)%prime()==(t*factor)%prime()
{
    field_half(t);
    if t%2==1 {
        assert(2*coordinate(t)*factor==t*factor+prime()*factor) by(nonlinear_arith)
            requires 2*coordinate(t)==t+prime();
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(factor,t*factor,prime());
    }
}
}
