use super::*;
verus! {
pub proof fn commute(s:Workers,w:Worker,f:spec_fn(Rows,nat)->nat)
    ensures integrate(s,|u:Rows|r::sum(w.law,|j:nat|f(u,j)))==
        r::sum(w.law,|j:nat|integrate(s,|u:Rows|f(u,j))),
    decreases s.len(),
{
    if s.len()==0 {
        let outer=|j:nat|integrate(s,|u:Rows|f(u,j));
        assert(outer =~= (|j:nat|f(seq![],j)));
    }else{
        let p=s.drop_last();let v=s.last();
        let middle=|u:Rows,j:nat|r::sum(v.law,|i:nat|f(u.push(i),j));
        commute(p,w,middle);
        let lhs=|u:Rows|r::sum(v.law,|i:nat|r::sum(w.law,|j:nat|f(u.push(i),j)));
        let rhs=|u:Rows|r::sum(w.law,|j:nat|middle(u,j));
        assert(lhs =~= rhs) by {
            assert forall|u:Rows|#[trigger] lhs(u)==rhs(u) by {
                let grid=|i:nat,j:nat|f(u.push(i),j);
                r::swap(v.law,w.law,grid);
                let col=|i:nat|r::sum(w.law,|j:nat|grid(i,j));
                assert(col =~=
                       (|i:nat|r::sum(w.law,|j:nat|f(u.push(i),j)))) by {
                    assert forall|i:nat|#[trigger] col(i)==r::sum(w.law,|j:nat|f(u.push(i),j)) by {
                        assert((|j:nat|grid(i,j)) =~= (|j:nat|f(u.push(i),j)));
                    }
                }
                assert((|j:nat|r::sum(v.law,|i:nat|grid(i,j))) =~= (|j:nat|middle(u,j))) by {
                    assert forall|j:nat|#[trigger] middle(u,j)==r::sum(v.law,|i:nat|grid(i,j)) by {
                        assert((|i:nat|grid(i,j)) =~= (|i:nat|f(u.push(i),j)));
                    }
                }
            }
        }
        let inner=|u:Rows|r::sum(w.law,|j:nat|f(u,j));
        unfold(s,inner);
        assert(fold(v,inner) =~= lhs) by {
            assert forall|u:Rows|#[trigger] fold(v,inner)(u)==lhs(u) by {
                assert((|i:nat|inner(u.push(i))) =~= (|i:nat|r::sum(w.law,|j:nat|f(u.push(i),j))));
            }
        }
        let outer=|j:nat|integrate(s,|u:Rows|f(u,j));
        assert(outer =~= (|j:nat|integrate(p,|u:Rows|middle(u,j)))) by {
            assert forall|j:nat|#[trigger] outer(j)==integrate(p,|u:Rows|middle(u,j)) by {
                let single=|u:Rows|f(u,j);
                unfold(s,single);
                assert(fold(v,single) =~= (|u:Rows|middle(u,j))) by {
                    assert forall|u:Rows|#[trigger] fold(v,single)(u)==middle(u,j) by {
                        assert((|i:nat|single(u.push(i))) =~= (|i:nat|f(u.push(i),j)));
                    }
                }
            }
        }
    }
}
pub proof fn gather(s:Workers,a:Values,b:Values,q:Values,k:nat)
    requires forall|u:Rows|t::dist(k*a(u),k*b(u))<=#[trigger] q(u),
    ensures t::dist(k*integrate(s,a),k*integrate(s,b))<=integrate(s,q),
    decreases s.len(),
{
    if s.len()>0 {
        let p=s.drop_last();let w=s.last();
        unfold(s,a);unfold(s,b);unfold(s,q);
        assert forall|u:Rows|t::dist(k*fold(w,a)(u),k*fold(w,b)(u))<=#[trigger] fold(w,q)(u) by {
            assert forall|j:nat|t::dist(k*a(u.push(j)),k*b(u.push(j)))<=#[trigger] q(u.push(j)) by {}
            r::collect(w.law,|j:nat|a(u.push(j)),|j:nat|b(u.push(j)),|j:nat|q(u.push(j)),k);
        }
        gather(p,fold(w,a),fold(w,b),fold(w,q),k);
    }
}
}
