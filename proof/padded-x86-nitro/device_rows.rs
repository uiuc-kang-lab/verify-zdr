//! Locate two 32-byte responder seeds in a bounded device tape at a causal cut.
use vstd::prelude::*;
use confined_boundary::entropy;
use roster::noise::Secret;
use roster::{finite,noise,probability::Population,product::rows,split_law,workers as w,traffic,two,support};
use crate::{keys,launch,tickets,hybrid as h,normalized,overlap as z,prices,tester,native_rows as raw,sampled,timed_issuer as t,continuation as c};
verus! {

// The caller can retain any fixed earlier history in this rule. At each
// decision it sees only the prefix already consumed, including discarded bytes.
pub type Skip=spec_fn(Seq<u8>)->bool;
pub open spec fn cut(rule:Skip,seen:Seq<u8>,rest:Seq<u8>,budget:nat)->nat decreases budget {
    if budget==0 || rest.len()==0 || !rule(seen) {0}
    else {1+cut(rule,seen.push(rest[0]),rest.skip(1),(budget-1) as nat)}
}
proof fn prefix(rule:Skip,seen:Seq<u8>,l:Seq<u8>,r:Seq<u8>,d:nat)
    requires d<=l.len(),d<=r.len(),l.take(d as int)==r.take(d as int),
    ensures cut(rule,seen,l,d)<=d,cut(rule,seen,l,d)==cut(rule,seen,r,d),
    decreases d,
{
    if d>0 && rule(seen) {
        assert(l[0]==r[0]) by {assert(l.take(d as int)[0]==l[0]);assert(r.take(d as int)[0]==r[0]);}
        assert(l.skip(1).take(d as int-1) =~= l.take(d as int).skip(1));
        assert(r.skip(1).take(d as int-1) =~= r.take(d as int).skip(1));
        prefix(rule,seen.push(l[0]),l.skip(1),r.skip(1),(d-1) as nat);
    }
}
// Inserting the second seed precisely where scanning stopped cannot change the cut.
proof fn insert_at_cut(rule:Skip,seen:Seq<u8>,rest:Seq<u8>,insert:Seq<u8>,d:nat)
    requires d<=rest.len(),
    ensures ({
        let n=cut(rule,seen,rest,d) as int;
        &&& n<=d
        &&& cut(rule,seen,rest.take(n)+insert+rest.skip(n),d)==n
    }),decreases d,
{
    prefix(rule,seen,rest,rest,d);
    if d>0 && rule(seen) {
        let tail=rest.skip(1);let h=seen.push(rest[0]);
        insert_at_cut(rule,h,tail,insert,(d-1) as nat);
        let k=cut(rule,h,tail,(d-1) as nat) as int;
        let next=rest.take(k+1)+insert+rest.skip(k+1);
        assert(next[0]==rest[0]);assert(next.skip(1) =~= tail.take(k)+insert+tail.skip(k));
    }
}
pub struct Draws {pub stat:Seq<u8>,pub eph:Seq<u8>,pub padding:Seq<u8>}
pub open spec fn unpack(rule:Skip,tape:Seq<u8>,d:nat)->Draws {
    let b=tape.take(32);let rest=tape.skip(32);let n=cut(rule,b,rest,d) as int;
    Draws{stat:b,eph:rest.subrange(n,n+32),padding:rest.take(n)+rest.skip(n+32)}
}
pub open spec fn pack(rule:Skip,v:Draws)->Seq<u8> {
    let n=cut(rule,v.stat,v.padding,v.padding.len()) as int;
    v.stat+v.padding.take(n)+v.eph+v.padding.skip(n)
}
pub proof fn forward(rule:Skip,b:Seq<u8>,e:Seq<u8>,d:nat,i:nat)
    requires b.len()==32,e.len()==32,i<finite::power(256,d),
    ensures ({
        let v=Draws{stat:b,eph:e,padding:finite::bytes(i,d)};let tape=pack(rule,v);
        &&& tape.len()==64+d && unpack(rule,tape,d)==v && finite::rank(unpack(rule,tape,d).padding)==i
    }),
{
    finite::rank_roundtrip(i,d);
    let pad=finite::bytes(i,d);let n=cut(rule,b,pad,d) as int;
    insert_at_cut(rule,b,pad,e,d);
    let rest=pad.take(n)+e+pad.skip(n);let tape=b+rest;
    assert(pack(rule,Draws{stat:b,eph:e,padding:pad}) =~= tape);
    assert(tape.take(32) =~= b);assert(tape.skip(32) =~= rest);
    assert(rest.subrange(n,n+32) =~= e);assert(rest.take(n)+rest.skip(n+32) =~= pad);
}
// Removing the second word at a stopped cut also preserves the earlier decisions.
proof fn remove_at_cut(rule:Skip,h:Seq<u8>,rest:Seq<u8>,d:nat)
    requires d+32<=rest.len(),
    ensures ({
        let n=cut(rule,h,rest,d) as int;
        cut(rule,h,rest.take(n)+rest.skip(n+32),d)==n
    }),decreases d,
{
    prefix(rule,h,rest,rest,d);
    if d>0 && rule(h) {
        let tail=rest.skip(1);let next=h.push(rest[0]);let k=cut(rule,next,tail,(d-1) as nat) as int;
        remove_at_cut(rule,next,tail,(d-1) as nat);
        let pad=rest.take(k+1)+rest.skip(k+33);
        assert(pad[0]==rest[0]);assert(pad.skip(1) =~= tail.take(k)+tail.skip(k+32));
    }
}
pub proof fn reverse(rule:Skip,tape:Seq<u8>,d:nat)
    requires tape.len()==64+d,
    ensures ({
        let v=unpack(rule,tape,d);
        &&& v.stat.len()==32 && v.eph.len()==32 && v.padding.len()==d
        &&& finite::rank(v.padding)<finite::power(256,d) && finite::bytes(finite::rank(v.padding),d)==v.padding
        &&& pack(rule,v)==tape
    }),
{
    let b=tape.take(32);let rest=tape.skip(32);let n=cut(rule,b,rest,d) as int;
    prefix(rule,b,rest,rest,d);remove_at_cut(rule,b,rest,d);
    let pad=rest.take(n)+rest.skip(n+32);
    finite::byte_roundtrip(pad);
    assert(pad.take(n) =~= rest.take(n));assert(pad.skip(n) =~= rest.skip(n+32));
    assert(pack(rule,unpack(rule,tape,d)) =~= tape);
}

pub open spec fn ranks(n:nat)->Set<nat> {Set::<nat>::range(0,finite::power(256,n))}
pub open spec fn test_count(rule:Skip,d:nat,vote:spec_fn(Draws)->bool)->nat {
    ranks(64+d).filter(|j:nat|vote(unpack(rule,finite::bytes(j,64+d),d))).len()
}
// Count original tape ranks in the denominator, including unused padding.
pub proof fn exact_fiber(rule:Skip,b:Seq<u8>,e:Seq<u8>,d:nat)
    requires b.len()==32,e.len()==32,
    ensures test_count(rule,d,|v:Draws|v.stat==b && v.eph==e)==finite::power(256,d),
{
    let all=ranks(64+d);let from=ranks(d);
    let encode=|j:nat|finite::rank(pack(rule,Draws{stat:b,eph:e,padding:finite::bytes(j,d)}));
    let get=|k:nat|unpack(rule,finite::bytes(k,64+d),d);
    let vote=|v:Draws|v.stat==b && v.eph==e;
    let to=all.filter(|k:nat|vote(unpack(rule,finite::bytes(k,64+d),d)));
    vstd::set_lib::range_set_properties::<nat>(0,finite::power(256,64+d));
    vstd::set_lib::range_set_properties::<nat>(0,finite::power(256,d));
    assert forall|i:nat|from.contains(i) implies to.contains(#[trigger] encode(i)) && finite::rank(get(encode(i)).padding)==i by {
        forward(rule,b,e,d,i);finite::byte_roundtrip(pack(rule,Draws{stat:b,eph:e,padding:finite::bytes(i,d)}));
    }
    assert forall|i:nat,j:nat|from.contains(i) && from.contains(j) && #[trigger] encode(i)==#[trigger] encode(j)
        implies i==j by {}
    assert(from.map(encode) =~= to) by {
        assert forall|k:nat|from.map(encode).contains(k)==to.contains(k) by {
            from.lemma_map_contains(encode,k);
            if to.contains(k) {
                let tape=finite::bytes(k,64+d);
                finite::rank_roundtrip(k,64+d);reverse(rule,tape,d);
                let v=get(k);let i=finite::rank(v.padding);
                assert(v==Draws{stat:b,eph:e,padding:finite::bytes(i,d)});
                assert(encode(i)==k);assert(from.contains(i));
            }
        }
    }
    vstd::set_lib::lemma_map_size(from,to,encode);
    assert(from.len()==finite::power(256,d));
    assert(test_count(rule,d,vote)==to.len());
}

// The same permutation applies to every stopped vote, including votes that
// inspect the consumed surplus and the rest of the tape as auxiliary data.
pub proof fn votes(rule:Skip,d:nat,vote:spec_fn(Draws)->bool)
    ensures test_count(rule,d,vote)==test_count(|_:Seq<u8>|false,d,vote),
{
    let fixed=|_:Seq<u8>|false;
    let n=64+d;let all=ranks(n);
    vstd::set_lib::range_set_properties::<nat>(0,finite::power(256,n));
    let get=|r:Skip,k:nat|unpack(r,finite::bytes(k,n),d);
    let index=|r:Skip,v:Draws|finite::rank(pack(r,v));
    let move_to=|k:nat|index(fixed,get(rule,k));
    let back=|k:nat|index(rule,get(fixed,k));
    assert forall|r:Skip,v:Draws|v.stat.len()==32 && v.eph.len()==32 && v.padding.len()==d
        implies all.contains(#[trigger] index(r,v)) && get(r,index(r,v))==v by {
        finite::byte_roundtrip(v.padding);
        forward(r,v.stat,v.eph,d,finite::rank(v.padding));finite::byte_roundtrip(pack(r,v));
    }
    assert forall|r:Skip,k:nat|all.contains(k) implies index(r,#[trigger] get(r,k))==k &&
        get(r,k).stat.len()==32 && get(r,k).eph.len()==32 && get(r,k).padding.len()==d by {
        finite::rank_roundtrip(k,n);reverse(r,finite::bytes(k,n),d);
    }
    let a=all.filter(|k:nat|vote(get(rule,k)));let b=all.filter(|k:nat|vote(get(fixed,k)));
    assert forall|i:nat,j:nat| a.contains(i) && a.contains(j) && #[trigger] move_to(i)==#[trigger] move_to(j) implies i==j by {
        assert(get(fixed,move_to(i))==get(rule,i));assert(get(fixed,move_to(j))==get(rule,j));
    }
    assert(a.map(move_to) =~= b) by {
        assert forall|j:nat| a.map(move_to).contains(j)==b.contains(j) by {
            a.lemma_map_contains(move_to,j);
            if a.map(move_to).contains(j) {
                let i=choose|i:nat|a.contains(i) && move_to(i)==j;
                assert(get(fixed,j)==get(rule,i));
            } else if b.contains(j) {
                let i=back(j);
                assert(get(rule,i)==get(fixed,j));assert(a.contains(i) && move_to(i)==j);
            }
        }
    }
    vstd::set_lib::lemma_map_size(a,b,move_to);
    assert(a =~= all.filter(|k:nat|vote(unpack(rule,finite::bytes(k,n),d))));
    assert(b =~= all.filter(|k:nat|vote(unpack(fixed,finite::bytes(k,n),d))));
}

pub open spec fn row(l:raw::Law,context:nat,client:Seq<u8>,rule:Skip,tape:Seq<u8>,d:nat)->keys::Row {
    let v=unpack(rule,tape,d);raw::row(l,context,client,v.stat,v.eph)
}
pub proof fn reached(l:raw::Law,context:nat,client:Seq<u8>,rule:Skip,tape:Seq<u8>,d:nat)
    requires context<l.base.contexts,client.len()==32,tape.len()==64+d,
    ensures ({
        let j=row(l,context,client,rule,tape,d);let v=unpack(rule,tape,d);
        &&& j.row<rows::size(j.start.law) && rows::weight(j.start.law,j.row)==(l.base.weight)(context)
        &&& j.names()==(sampled::pubkey(l.public,client),sampled::pubkey(l.public,v.stat))
        &&& j.responder_ephemeral()==sampled::pubkey(l.public,v.eph)@
    }),
{reverse(rule,tape,d);let v=unpack(rule,tape,d);raw::identify(l,context,client,v.stat,v.eph);}

// Recover all three raw ticket ranks from the integer row, even when public
// keys collide after clamping. This fixes which context and client fill count.
proof fn coordinates(l:raw::Law,c:nat,a:Seq<u8>,b:Seq<u8>,e:Seq<u8>)
    requires c<l.base.contexts,a.len()==32,b.len()==32,e.len()==32,
    ensures ({
        let j=raw::row(l,c,a,b,e);let w=tickets::width();
        &&& j.index()/w==c && j.index()%w==finite::rank(e)
        &&& j.key()/w==finite::rank(b) && j.key()%w==finite::rank(a)
    }),
{
    finite::byte_roundtrip(a);finite::byte_roundtrip(b);finite::byte_roundtrip(e);
    let ia=finite::rank(a);let ib=finite::rank(b);let ie=finite::rank(e);
    let g=tickets::group(l.public,l.shared,l.equivalent);
    tickets::three(l.base,g,c,ia,ib,ie);
    let p=tickets::with_contexts(l.base,g);let w=tickets::width();let u=ib*w+ia;let index=c*w+ie;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((index*rows::width(p)+u) as int,rows::width(p) as int,index as int,u as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(u as int,w as int,ib as int,ia as int);
}

pub open spec fn hits(l:raw::Law,c:nat,a:Seq<u8>,target:nat)->spec_fn(Draws)->bool {
    |v:Draws|raw::row(l,c,a,v.stat,v.eph).row==target
}

pub proof fn row_fiber(l:raw::Law,c:nat,a:Seq<u8>,target_ctx:nat,ta:Seq<u8>,tb:Seq<u8>,te:Seq<u8>,rule:Skip,d:nat)
    requires c<l.base.contexts,target_ctx<l.base.contexts,a.len()==32,ta.len()==32,tb.len()==32,te.len()==32,
    ensures ({
        let j=raw::row(l,target_ctx,ta,tb,te);
        let count=test_count(rule,d,hits(l,c,a,j.row));
        (l.base.weight)(c)*count==if c==target_ctx && a==ta {rows::weight(j.start.law,j.row)*finite::power(256,d)}else{0}
    }),
{
    let j=raw::row(l,target_ctx,ta,tb,te);let all=ranks(64+d);
    let get=|k:nat|unpack(rule,finite::bytes(k,64+d),d);
    let bucket=all.filter(|k:nat|raw::row(l,c,a,get(k).stat,get(k).eph).row==j.row);
    let words=all.filter(|k:nat|get(k).stat==tb && get(k).eph==te);
    vstd::set_lib::range_set_properties::<nat>(0,finite::power(256,64+d));
    coordinates(l,target_ctx,ta,tb,te);raw::identify(l,target_ctx,ta,tb,te);
    assert forall|k:nat|all.contains(k) implies (#[trigger] bucket.contains(k) ==
            (c==target_ctx && a==ta && words.contains(k))) by {
        finite::rank_roundtrip(k,64+d);reverse(rule,finite::bytes(k,64+d),d);
        let v=get(k);coordinates(l,c,a,v.stat,v.eph);
        finite::byte_roundtrip(a);finite::byte_roundtrip(ta);finite::byte_roundtrip(tb);finite::byte_roundtrip(te);
        finite::byte_roundtrip(v.stat);finite::byte_roundtrip(v.eph);
    }
    let hit=hits(l,c,a,j.row);
    assert(bucket =~= all.filter(|k:nat|hit(unpack(rule,finite::bytes(k,64+d),d))));
    assert(test_count(rule,d,hit)==bucket.len());
    if c==target_ctx && a==ta {
        assert(bucket =~= words);
        let yes=|v:Draws|v.stat==tb && v.eph==te;
        assert(words =~= all.filter(|k:nat|yes(unpack(rule,finite::bytes(k,64+d),d))));
        exact_fiber(rule,tb,te,d);
        assert(test_count(rule,d,yes)==words.len());
        assert(test_count(rule,d,hit)==finite::power(256,d));
        assert(rows::weight(j.start.law,j.row)==(l.base.weight)(c));
    }else{
        assert(bucket =~= Set::empty());
        assert(test_count(rule,d,hit)==0);
        assert((l.base.weight)(c)*test_count(rule,d,hit)==0);
    }
}

pub type Rules=spec_fn(nat,Seq<u8>)->Skip;
pub open spec fn population(l:raw::Law)->Population {
    tickets::with_contexts(l.base,tickets::group(l.public,l.shared,l.equivalent))
}
pub open spec fn source_cell(l:raw::Law,rules:Rules,d:nat,k:nat,c:nat,i:nat)->nat {
    let a=tickets::word(i);
    (l.base.weight)(c)*test_count(rules(c,a),d,hits(l,c,a,k))
}
pub open spec fn source_mass(l:raw::Law,rules:Rules,d:nat,k:nat)->nat {
    finite::sum(l.base.contexts,|c:nat|finite::sum(tickets::width(),|i:nat|source_cell(l,rules,d,k,c,i)))
}
proof fn singleton(n:nat,index:nat,value:nat,f:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] f(i)==if i==index {value}else{0},
    ensures finite::sum(n,f)==if index<n {value}else{0}, decreases n,
{if n>0 {singleton((n-1) as nat,index,value,f);}}

proof fn quotient(x:nat,d:nat) requires d>0,ensures x==(x/d)*d+x%d,x%d<d,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int,d as int);
    let q=x/d;let r=x%d;
    assert(x==q*d+r) by(nonlinear_arith) requires x==d*q+r;
}
pub proof fn mass(l:raw::Law,rules:Rules,d:nat,k:nat)
    requires k<rows::size(population(l)),
    ensures source_mass(l,rules,d,k)==finite::power(256,d)*rows::weight(population(l),k),
{
    let p=population(l);let w=tickets::width();let u=rows::key(p,k);let j=rows::context(p,k);
    let ctx=j/w;let ai=u%w;let bi=u/w;let ei=j%w;
    let a=tickets::word(ai);let b=tickets::word(bi);let e=tickets::word(ei);
    finite::challenge_space();
    assert(w>0);assert(rows::width(p)==w*w);assert(rows::width(p)>0) by(nonlinear_arith) requires w>0,rows::width(p)==w*w;
    quotient(k,rows::width(p));quotient(j,w);quotient(u,w);
    assert(j<p.contexts) by(nonlinear_arith) requires k<p.contexts*rows::width(p),k==j*rows::width(p)+u,rows::width(p)>0;
    assert(ctx<l.base.contexts) by(nonlinear_arith) requires j<l.base.contexts*w,j==ctx*w+ei,w>0;
    assert(bi<w) by(nonlinear_arith) requires u<w*w,u==bi*w+ai,w>0;
    finite::rank_roundtrip(ai,32);finite::rank_roundtrip(bi,32);finite::rank_roundtrip(ei,32);
    let target=raw::row(l,ctx,a,b,e);
    assert(target.start.law==p);assert(target.row==(ctx*w+finite::rank(e))*rows::width(p)+(finite::rank(b)*w+finite::rank(a)));
    assert(target.row==k);let copies=rows::weight(p,k)*finite::power(256,d);
    let by_context=|c:nat|finite::sum(w,|i:nat|source_cell(l,rules,d,k,c,i));
    assert forall|c:nat|c<l.base.contexts implies #[trigger] by_context(c)==if c==ctx{copies}else{0} by {
        let f=|i:nat|source_cell(l,rules,d,k,c,i);
        assert forall|i:nat|i<w implies #[trigger] f(i)==if i==ai && c==ctx{copies}else{0} by {
            finite::rank_roundtrip(i,32);
            row_fiber(l,c,tickets::word(i),ctx,a,b,e,rules(c,tickets::word(i)),d);
        }
        singleton(w,ai,if c==ctx{copies}else{0},f);
    }
    singleton(l.base.contexts,ctx,copies,by_context);
    assert(by_context =~= (|c:nat|finite::sum(tickets::width(),|i:nat|source_cell(l,rules,d,k,c,i))));
    assert(copies==finite::power(256,d)*rows::weight(p,k)) by(nonlinear_arith)
        requires copies==rows::weight(p,k)*finite::power(256,d);
}

pub open spec fn physical_score(l:raw::Law,rules:Rules,d:nat,vote:spec_fn(nat)->nat)->nat {
    finite::sum(rows::size(population(l)),|k:nat|source_mass(l,rules,d,k)*vote(k))
}
pub proof fn weighted_score(l:raw::Law,rules:Rules,d:nat,vote:spec_fn(nat)->nat)
    ensures physical_score(l,rules,d,vote)==finite::power(256,d)*rows::sum(population(l),vote),
{
    let p=population(l);let n=rows::size(p);let m=finite::power(256,d);let terms=rows::terms(p,vote);
    let left=|k:nat|source_mass(l,rules,d,k)*vote(k);
    let right=|k:nat|m*terms(k);
    assert forall|k:nat|k<n implies #[trigger] left(k)==right(k) by {
        mass(l,rules,d,k);
        assert(left(k)==right(k)) by(nonlinear_arith)
            requires source_mass(l,rules,d,k)==m*rows::weight(p,k),terms(k)==rows::weight(p,k)*vote(k),
                left(k)==source_mass(l,rules,d,k)*vote(k),right(k)==m*terms(k);
    }
    rows::ext(n,left,right);split_law::scale(n,m,terms);
}

pub struct Source {pub law:raw::Law,pub budget:nat,pub rules:spec_fn(w::Rows)->Rules}
pub type Sources=Seq<Source>;
pub open spec fn roster(s:Sources)->h::Roster decreases s.len() {
    if s.len()==0{seq![]}else{
        let l=s.last().law;
        roster(s.drop_last()).push(tester::Worker{start:two::Start{law:population(l),callers:|i:nat|sampled::caller(l.contexts,i)},policy:l.policy})
    }
}
pub open spec fn factor(s:Sources)->nat decreases s.len() {
    if s.len()==0{1}else{factor(s.drop_last())*finite::power(256,s.last().budget)}
}
pub open spec fn integrate(s:Sources,v:w::Values)->nat decreases s.len() {
    if s.len()==0{v(seq![])}else{
        let last=s.last();
        integrate(s.drop_last(),|u:w::Rows|physical_score(last.law,(last.rules)(u),last.budget,|k:nat|v(u.push(k))))
    }
}
proof fn scaled(ws:w::Workers,v:w::Values,m:nat)
    ensures w::integrate(ws,|u:w::Rows|m*v(u))==m*w::integrate(ws,v),
    decreases ws.len(),
{
    if ws.len()>0 {
        let worker=ws.last();let p=worker.law;
        let mv=|u:w::Rows|m*v(u);let small=w::fold(worker,v);
        assert(w::fold(worker,mv) =~= (|u:w::Rows|m*small(u))) by {
            assert forall|u:w::Rows| #[trigger] w::fold(worker,mv)(u)==m*small(u) by {
                let a=rows::terms(p,|k:nat|mv(u.push(k)));let b=rows::terms(p,|k:nat|v(u.push(k)));
                assert forall|k:nat|k<rows::size(p) implies #[trigger] a(k)==m*b(k) by {
                    assert(a(k)==m*b(k)) by(nonlinear_arith)
                        requires a(k)==rows::weight(p,k)*(m*v(u.push(k))),b(k)==rows::weight(p,k)*v(u.push(k));
                }
                rows::ext(rows::size(p),a,|k:nat|m*b(k));split_law::scale(rows::size(p),m,b);
            }
        }
        scaled(ws.drop_last(),small,m);
    }
}

pub proof fn roster_mass(s:Sources,v:w::Values)
    ensures integrate(s,v)==factor(s)*w::integrate(h::laws(roster(s)),v),
    decreases s.len(),
{
    if s.len()>0 {
        let pre=s.drop_last();let last=s.last();let m=finite::power(256,last.budget);
        let ws=h::laws(roster(s));let old=h::laws(roster(pre));
        assert(roster(s).drop_last() =~= roster(pre));assert(ws.drop_last() =~= old);
        let small=w::fold(ws.last(),v);
        let next=|u:w::Rows|physical_score(last.law,(last.rules)(u),last.budget,|k:nat|v(u.push(k)));
        assert(next =~= (|u:w::Rows|m*small(u))) by {
            assert forall|u:w::Rows| #[trigger] next(u)==m*small(u) by {
                weighted_score(last.law,(last.rules)(u),last.budget,|k:nat|v(u.push(k)));
            }
        }
        roster_mass(pre,next);scaled(old,small,m);
        assert(integrate(s,v)==factor(s)*w::integrate(ws,v)) by(nonlinear_arith)
            requires integrate(s,v)==factor(pre)*w::integrate(old,next),
                w::integrate(old,next)==m*w::integrate(old,small),w::integrate(ws,v)==w::integrate(old,small),factor(s)==factor(pre)*m;
    }else{
        assert(roster(s) =~= seq![]);assert(h::laws(roster(s)) =~= seq![]);
        assert(integrate(s,v)==v(seq![]));
        assert(factor(s)==1);
        assert(integrate(s,v)==factor(s)*w::integrate(h::laws(roster(s)),v)) by(nonlinear_arith)
            requires integrate(s,v)==v(seq![]),factor(s)==1,w::integrate(h::laws(roster(s)),v)==v(seq![]);
    }
}
// Both acceptance counts and the reached issuer-risk count use complete source
// tapes. Multiplying the primitive price by that same denominator preserves it.
pub proof fn application<P:noise::Primitives,A,S>(s:Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>)
    requires start.issuer.rows.len()==start.issuer.grants.len(),
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        d>0,two::scale()>0,h::valid::<P,_>(roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
    ensures ({
        let cs=|u:w::Rows,bit:bool|h::channels::<P>(roster(s),u,bit)+seq![];
        let left=integrate(s,|u:w::Rows|h::vote(cs(u,true),z::driver(a,false,p,l),start,n));
        let right=integrate(s,|u:w::Rows|h::vote(cs(u,false),z::driver(a,true,p,r),start,n));
        let lost=integrate(s,|u:w::Rows|z::risk(a,p,cs(u,true),start,n,l,r));
        d*traffic::dist(left,right)<=d*lost+factor(s)*(support::mass(h::laws(roster(s)))*prices::total(caps))
    }),
{
    let rows=roster(s);let ws=h::laws(rows);let m=factor(s);
    let x=|u:w::Rows|h::vote(h::channels::<P>(rows,u,true)+seq![],z::driver(a,false,p,l),start,n);
    let y=|u:w::Rows|h::vote(h::channels::<P>(rows,u,false)+seq![],z::driver(a,true,p,r),start,n);
    let q=|u:w::Rows|z::risk(a,p,h::channels::<P>(rows,u,true)+seq![],start,n,l,r);
    roster_mass(s,x);roster_mass(s,y);roster_mass(s,q);
    z::comparison::<P,_,_>(rows,a,p,l,r,start,n,d,caps);
    let vx=w::integrate(ws,x);let vy=w::integrate(ws,y);let vq=w::integrate(ws,q);
    let price=support::mass(ws)*prices::total(caps);
    assert(d*traffic::dist(vx,vy)<=d*vq+price);
    assert(traffic::dist(m*vx,m*vy)==m*traffic::dist(vx,vy)) by(nonlinear_arith)
        requires traffic::dist(m*vx,m*vy)==if m*vx>m*vy{(m*vx-m*vy) as nat}else{(m*vy-m*vx) as nat},
                 traffic::dist(vx,vy)==if vx>vy{(vx-vy) as nat}else{(vy-vx) as nat};
    assert(d*traffic::dist(integrate(s,x),integrate(s,y))<=d*integrate(s,q)+m*price) by(nonlinear_arith)
        requires integrate(s,x)==m*vx,integrate(s,y)==m*vy,integrate(s,q)==m*vq,
            traffic::dist(m*vx,m*vy)==m*traffic::dist(vx,vy),d*traffic::dist(vx,vy)<=d*vq+price;
    let cs=|u:w::Rows,bit:bool|h::channels::<P>(roster(s),u,bit)+seq![];
    assert(x =~= (|u:w::Rows|h::vote(cs(u,true),z::driver(a,false,p,l),start,n)));
    assert(y =~= (|u:w::Rows|h::vote(cs(u,false),z::driver(a,true,p,r),start,n)));
    assert(q =~= (|u:w::Rows|z::risk(a,p,cs(u,true),start,n,l,r)));
}

// These entry points can be separated by application work or a refused first
// flight. A second draw is attributed only when it actually runs.
pub fn static_draw<S:entropy::Source>(s:&mut S,failed:&mut bool,word:&mut [u8;32])->(ok:bool)
    ensures *final(failed)==(*old(failed) || !ok),
        !ok ==> forall|i:int|0<=i<32 ==> #[trigger] final(word)@[i]==0,
        ok ==> ({
            let prior=old(s).supplied();let added=final(s).supplied().skip(prior.len() as int);
            added.len()>=32 && final(s).supplied()==prior+added && final(word)@==added.take(32)
        }),
{
    let ok=entropy::fill(s,failed,&mut word[..]);
    proof {if ok {
        let prior=old(s).supplied();let all=s.supplied();
        assert(all =~= prior+all.skip(prior.len() as int));
        assert(word@ =~= all.skip(prior.len() as int).take(32));
    }}
    ok
}

pub fn ephemeral_draw<S:entropy::Source>(s:&mut S,failed:&mut bool,word:&mut [u8;32],
    Ghost(prior):Ghost<Seq<u8>>,Ghost(added):Ghost<Seq<u8>>,Ghost(rule):Ghost<Skip>,Ghost(d):Ghost<nat>)->(ok:bool)
    requires old(s).supplied()==prior+added,added.len()>=32,
    ensures *final(failed)==(*old(failed) || !ok),
        !ok ==> forall|i:int|0<=i<32 ==> #[trigger] final(word)@[i]==0,
        ok ==> forall|tail:Seq<u8>| #![trigger unpack(rule,final(s).supplied().skip(prior.len() as int)+tail,d)] ({
            let tape=final(s).supplied().skip(prior.len() as int)+tail;
            let v=unpack(rule,tape,d);
            tape.len()==64+d && cut(rule,tape.take(32),tape.skip(32),d)+32==added.len()
                ==> v.stat==added.take(32) && v.eph==final(word)@
        }),
{
    let ok=entropy::fill(s,failed,&mut word[..]);
    proof {if ok {
        let before=old(s).supplied();let suffix=s.supplied().skip(before.len() as int);
        assert(s.supplied() =~= before+suffix);
        assert(s.supplied().skip(prior.len() as int) =~= added+suffix);
        assert(word@ =~= suffix.take(32));
        assert forall|tail:Seq<u8>| #![trigger unpack(rule,s.supplied().skip(prior.len() as int)+tail,d)] ({
            let tape=s.supplied().skip(prior.len() as int)+tail;
            let v=unpack(rule,tape,d);
            tape.len()==64+d && cut(rule,tape.take(32),tape.skip(32),d)+32==added.len()
                ==> v.stat==added.take(32) && v.eph==word@
        }) by {
            let tape=s.supplied().skip(prior.len() as int)+tail;
            assert(tape.take(32) =~= added.take(32));
            assert(tape.subrange(added.len() as int,added.len() as int+32) =~= word@);
            assert(tape.skip(32).subrange(added.len() as int-32,added.len() as int) =~= word@);
        }
    }}
    ok
}

// Establish the starting relation for every later ephemeral row. The actual
// startup consumes only the available service private key, public key and binding.
pub fn begin<P:noise::Primitives>(client:P,service:P,private:P::Secret,key:&[u8;32],binding:&[u8;32],
    first:&mut [u8;48],Ghost(l):Ghost<raw::Law>,Ghost(ctx):Ghost<nat>,Ghost(b):Ghost<Seq<u8>>)
    ->(out:Option<(noise::Initiator<P>,noise::Responder<P>)>)
    requires ctx<l.base.contexts,b.len()==32,private.view()==b,key@==P::public_model(b),
        *key==sampled::pubkey(l.public,b),binding@==((l.contexts)(ctx).binding)(*key),
    ensures out matches Some((i,r)) ==> i.first()==final(first)@ && r.private()==b &&
        forall|a:Seq<u8>,e:Seq<u8>|a.len()==32 && e.len()==32 ==> keys::starts(#[trigger] raw::row(l,ctx,a,b,e),i,r),
{
    let ghost refrow=raw::row(l,ctx,b,b,b);
    proof {raw::identify(l,ctx,b,b,b);}
    let (i,r)=keys::begin(client,service,private,key,binding,first,Ghost(refrow))?;
    proof {
        assert forall|a:Seq<u8>,e:Seq<u8>|a.len()==32 && e.len()==32 implies keys::starts(#[trigger] raw::row(l,ctx,a,b,e),i,r) by {
            raw::identify(l,ctx,a,b,e);
        }
    }
    Some((i,r))
}

pub fn finish<P:noise::Primitives>(i:noise::Initiator<P>,r:noise::Responder<P>,first:&[u8;48],
    Ghost(l):Ghost<raw::Law>,Ghost(ctx):Ghost<nat>,Ghost(a):Ghost<Seq<u8>>,Ghost(rule):Ghost<Skip>,
    Ghost(tape):Ghost<Seq<u8>>,Ghost(d):Ghost<nat>,Ghost(h):Ghost<t::TimedHistory>,Ghost(x):Ghost<c::Handoff>)
    ->(out:Option<keys::PairOfChannels<P>>)
    requires ctx<l.base.contexts,a.len()==32,tape.len()==64+d,first@==i.first(),
        keys::starts(row(l,ctx,a,rule,tape,d),i,r),
        ({
            let v=unpack(rule,tape,d);
            &&& i.ephemeral()==a && r.private()==v.stat && sampled::matches::<P>(l.public,l.shared,a,v.stat,v.eph)
            &&& l.base.h==roster::second_mix::mac::<P>()
            &&& P::dh_model(v.stat,P::public_model(a))==P::dh_model(a,P::public_model(v.stat))
            &&& P::dh_model(a,P::public_model(v.eph))==P::dh_model(v.eph,P::public_model(a))
            &&& forall|b:Seq<u8>| #[trigger] P::public_model(b).len()==32
            &&& forall|b:Seq<u8>| #[trigger] P::public_model(b)==P::public_model(v.eph) ==> P::dh_model(b,P::public_model(a))==P::dh_model(v.eph,P::public_model(a))
        }),
    ensures out matches Some(pair) ==> ({
        let j=row(l,ctx,a,rule,tape,d);let claim=launch::claim_at(h,x);
        c::handoff(h,x) && launch::reader(j,h,x) && i.session().key==claim.key && i.session().binding==claim.binding
        && first@==c::open_frame(h,x.first) && pair.second@==c::open_frame(h,x.second)
        && pair.second@.take(32)==P::public_model(unpack(rule,tape,d).eph)
            ==> launch::bound(pair,j,h,x)
    }),
{
    let ghost j=row(l,ctx,a,rule,tape,d);let ghost v=unpack(rule,tape,d);
    proof {reverse(rule,tape,d);raw::bindings::<P>(l,ctx,a,v.stat,v.eph,i,r);}
    launch::finish(i,r,first,Ghost(j),Ghost(h),Ghost(x))
}
}
