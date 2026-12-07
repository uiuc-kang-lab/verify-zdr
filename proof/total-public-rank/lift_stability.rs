proof fn equal_positive<X>(xs:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() && xs[i].1>0 ==> #[trigger]f(xs[i].0)==g(xs[i].0),
    ensures expectation(xs,f)==expectation(xs,g),decreases xs.len(),
{
    if xs.len() == 0 {
        assert(expectation(xs, f) == 0);
        assert(expectation(xs, g) == 0);
    } else {
        let pre = xs.drop_last();
        let i = xs.len() as int - 1;
        let (x, w) = xs.last();
        assert(pre.len() == i);
        assert(xs[i] == (x, w));
        assert forall|j: int| 0 <= j < pre.len() && pre[j].1 > 0
            implies #[trigger] f(pre[j].0) == g(pre[j].0) by {
            assert(pre[j] == xs[j]);
            assert(f(xs[j].0) == g(xs[j].0));
        }
        equal_positive(pre, f, g);
        if w == 0 {
            assert(w * f(x) == 0);
            assert(w * g(x) == 0);
        } else {
            assert(xs[i].1 > 0);
            assert(f(xs[i].0) == g(xs[i].0));
        }
        assert(w * f(x) == w * g(x));
        assert(expectation(xs, f) == expectation(pre, f) + w * f(x));
        assert(expectation(xs, g) == expectation(pre, g) + w * g(x));
    }
}
