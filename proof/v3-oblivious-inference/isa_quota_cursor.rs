//! Executable boundary selection over the ISA provider's task-mask and row widths.
use super::*;
use vstd::prelude::*;
verus! {
pub open spec fn shape<D>(t:epoch::Task,r:Seq<Row<D>>)->Seq<(bool,u64)> {
    r.map(|_,x:Row<D>|(on(t,x.run),if on(t,x.run) {x.run.n as u64} else {0u64}))
}
pub open spec fn cursor(s:Seq<(bool,u64)>,q:nat)->(nat,nat) decreases s.len() {
    if q==0 || s.len()==0 {(0,0)} else {
        let n=if s.first().0 {s.first().1 as nat} else {0};
        if q<n {(0,q)} else {
            let c=cursor(s.skip(1),(q-n) as nat);(1+c.0,c.1)
        }
    }
}
pub fn locate(rows:&[(bool,u64)],quota:u64)->(answer:(usize,u64))
    ensures cursor(rows@,quota as nat)==(answer.0 as nat,answer.1 as nat),
{
    let mut i=0usize;let mut q=quota;
    proof {assert(rows@.skip(0) =~= rows@);}
    while i<rows.len() && q!=0
        invariant i<=rows.len(),({
            let c=cursor(rows@.skip(i as int),q as nat);
            cursor(rows@,quota as nat)==(i as nat+c.0,c.1)
        }),
        decreases rows.len()-i,
    {
        let (selected,width)=rows[i];let n=if selected {width} else {0u64};
        proof {
            let s=rows@.skip(i as int);assert(s.first()==rows@[i as int]);
            assert(s.skip(1) =~= rows@.skip(i as int+1));
        }
        if q<n {return (i,q);}
        q-=n;i+=1;
    }
    (i,0)
}
pub open spec fn at<D>(r:Seq<Row<D>>,k:int,offset:nat)->Split<D> {
    if offset==0 {Split{head:r.take(k),tail:r.skip(k)}} else {
        let x=r[k];Split{head:r.take(k).push(part(x,0,offset as int)),
            tail:seq![part(x,offset as int,x.run.n as int)]+r.skip(k+1)}
    }
}
pub proof fn actual<D>(t:epoch::Task,r:Seq<Row<D>>,q:nat)
    requires forall|i:int| 0<=i<r.len() && on(t,(#[trigger] r[i]).run) ==> r[i].run.n<=u64::MAX,
    ensures ({
        let c=cursor(shape(t,r),q);
        &&& c.0<=r.len()
        &&& c.1>0 ==> c.0<r.len() && on(t,r[c.0 as int].run) && c.1<r[c.0 as int].run.n
        &&& at(r,c.0 as int,c.1)==cut(t,q,r)
    }),
    decreases r.len(),
{
    let s=shape(t,r);let c=cursor(s,q);
    if q==0 || r.len()==0 {assert(r.take(0) =~= seq![]);assert(r.skip(0) =~= r);}
    else {
        let x=r.first();let rest=r.skip(1);let n=if on(t,x.run) {x.run.n} else {0};
        assert(s.first()==s[0] && r.first()==r[0]);assert(s.skip(1) =~= shape(t,rest));
        if q<n {
            assert(r.take(0).push(part(x,0,q as int)) =~= seq![part(x,0,q as int)]);
        } else {
            assert forall|i:int| 0<=i<rest.len() implies (#[trigger] rest[i])==r[i+1] by {}
            let k=(q-n) as nat;let sub=cursor(shape(t,rest),k);actual(t,rest,k);
            let j=sub.0 as int;
            assert(r.take(1+j) =~= seq![x]+rest.take(j));assert(r.skip(1+j) =~= rest.skip(j));
            if sub.1>0 {
                assert(r[1+j]==rest[j]);assert(r.skip(2+j) =~= rest.skip(j+1));
                let a=part(rest[j],0,sub.1 as int);
                assert(r.take(1+j).push(a) =~= seq![x]+rest.take(j).push(a));
            }
        }
    }
}
}

#[cfg(test)]
mod tests {
    use super::locate;

    #[test]
    fn matches_one_instruction_at_a_time() {
        let choices = [(false, 8), (true, 0), (true, 1), (true, 2), (true, 4)];
        for pattern in 0..625 {
            let mut encoded = pattern;
            let mut rows = Vec::new();
            for _ in 0..4 {
                rows.push(choices[encoded % choices.len()]);
                encoded /= choices.len();
            }
            for quota in 0..19 {
                let (mut index, mut offset, mut left) = (0, 0, quota);
                while index < rows.len() && left > 0 {
                    let (selected, width) = rows[index];
                    if selected && width > 0 {
                        left -= 1;
                        offset += 1;
                        if offset < width {
                            continue;
                        }
                    }
                    index += 1;
                    offset = 0;
                }
                assert_eq!(locate(&rows, quota), (index, offset));
            }
        }
        assert_eq!(locate(&[(true, u64::MAX), (true, 1)], u64::MAX), (1, 0));
    }
}
