//! Exact minimax calibration of the public weight in a two-component certificate.
use vstd::prelude::*;

verus! {

pub open spec fn probability(x: real) -> bool { 0real <= x <= 1real }

pub open spec fn lower(x: real, y: real) -> real { if x <= y { x } else { y } }

pub open spec fn larger(x: real, y: real) -> real { if x >= y { x } else { y } }

pub open spec fn abs(x: real) -> real { if x >= 0real { x } else { -x } }

pub open spec fn cost(p: real, m: real, df: real, ds: real) -> real {
    abs(p - m) + lower(p,m) * df + lower(1real - p,1real - m) * ds
}

pub open spec fn endpoint_cost(l: real, h: real, m: real, df: real, ds: real) -> real {
    larger(cost(l,m,df,ds),cost(h,m,df,ds))
}

pub open spec fn low_line(p: real, m: real, df: real, ds: real) -> real {
    ds + (1real-ds)*m - (1real-df)*p
}

pub open spec fn high_line(p: real, m: real, df: real, ds: real) -> real {
    ds + (1real-ds)*p - (1real-df)*m
}

pub proof fn two_lines(p: real, m: real, df: real, ds: real)
    requires probability(df), probability(ds),
    ensures cost(p,m,df,ds) == larger(low_line(p,m,df,ds),high_line(p,m,df,ds)),
{
    let a = 1real-df;
    let b = 1real-ds;
    if p <= m {
        assert(ds+b*m-a*p >= ds+b*p-a*m)
            by(nonlinear_arith) requires a >= 0real, b >= 0real, p <= m;
        assert(m-p+p*df+(1real-m)*ds == ds+b*m-a*p)
            by(nonlinear_arith) requires a == 1real-df, b == 1real-ds;
    } else {
        assert(ds+b*m-a*p <= ds+b*p-a*m)
            by(nonlinear_arith) requires a >= 0real, b >= 0real, m <= p;
        assert(p-m+m*df+(1real-p)*ds == ds+b*p-a*m)
            by(nonlinear_arith) requires a == 1real-df, b == 1real-ds;
    }
}

pub proof fn endpoints(l: real, h: real, p: real, m: real, df: real, ds: real)
    requires l <= p <= h, probability(df), probability(ds),
    ensures cost(p,m,df,ds) <= endpoint_cost(l,h,m,df,ds),
        endpoint_cost(l,h,m,df,ds) == larger(low_line(l,m,df,ds),high_line(h,m,df,ds)),
        endpoint_cost(l,h,m,df,ds) == cost(l,m,df,ds)
            || endpoint_cost(l,h,m,df,ds) == cost(h,m,df,ds),
{
    two_lines(l,m,df,ds);
    two_lines(h,m,df,ds);
    two_lines(p,m,df,ds);
    let a = 1real-df;
    let b = 1real-ds;
    assert(a*l <= a*p <= a*h && b*l <= b*p <= b*h)
        by(nonlinear_arith) requires a >= 0real, b >= 0real, l <= p <= h;
}

pub open spec fn weight(l: real, h: real, df: real, ds: real) -> real {
    let a = 1real-df;
    let b = 1real-ds;
    if a + b == 0real { l } else { (a*l+b*h)/(a+b) }
}

proof fn balance(l: real, h: real, df: real, ds: real)
    requires l <= h, probability(df), probability(ds), df < 1real || ds < 1real,
    ensures l <= weight(l,h,df,ds) <= h,
        low_line(l,weight(l,h,df,ds),df,ds) == high_line(h,weight(l,h,df,ds),df,ds),
{
    let a = 1real-df;
    let b = 1real-ds;
    let den = a+b;
    let m = weight(l,h,df,ds);
    assert(den > 0real);
    assert(m == (a*l+b*h)/den);
    assert(den*m == a*l+b*h) by(nonlinear_arith)
        requires den > 0real, m == (a*l+b*h)/den;
    assert(l <= m <= h) by(nonlinear_arith)
        requires a >= 0real, b >= 0real, den > 0real, den == a+b, den*m == a*l+b*h, l <= h;
    assert(ds+b*m-a*l == ds+b*h-a*m) by(nonlinear_arith)
        requires den == a+b, den*m == a*l+b*h;
}

pub proof fn unit_components(p: real, m: real)
    ensures cost(p,m,1real,1real) == 1real,
{
    two_lines(p,m,1real,1real);
}

pub proof fn minimax(l: real, h: real, p: real, m: real, df: real, ds: real)
    requires 0real <= l <= p <= h <= 1real, probability(m), probability(df), probability(ds),
    ensures ({
        let selected = weight(l,h,df,ds);
        let optimum = endpoint_cost(l,h,selected,df,ds);
        &&& l <= selected <= h
        &&& cost(p,selected,df,ds) <= optimum
        &&& cost(l,selected,df,ds) == optimum
        &&& cost(h,selected,df,ds) == optimum
        &&& optimum <= endpoint_cost(l,h,m,df,ds)
    }),
{
    let selected = weight(l,h,df,ds);
    if df == 1real && ds == 1real {
        unit_components(l,selected);
        unit_components(h,selected);
        unit_components(p,selected);
        unit_components(l,m);
        unit_components(h,m);
    } else {
        balance(l,h,df,ds);
        endpoints(l,h,p,selected,df,ds);
        endpoints(l,h,p,m,df,ds);
        two_lines(l,selected,df,ds);
        two_lines(h,selected,df,ds);
        let a = 1real-df;
        let b = 1real-ds;
        if selected <= m {
            assert(b*selected <= b*m) by(nonlinear_arith) requires b >= 0real, selected <= m;
        } else {
            assert(a*m <= a*selected) by(nonlinear_arith) requires a >= 0real, m <= selected;
        }
    }
}

}
