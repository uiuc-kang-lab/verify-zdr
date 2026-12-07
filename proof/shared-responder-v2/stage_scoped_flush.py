from pathlib import Path
import stage_certified_socket as base
from stage_live_rows import APPS
HERE=Path(__file__).resolve().parent
once=base.joined.once
WRITE=HERE/'scoped_publication.rs.in'
ROW=HERE/'observe_row.rs.in'
PUBLISH=HERE/'publish_row.rs.in'
INPUTS=(Path(__file__),WRITE,ROW,PUBLISH)

def attach(entries):
    p=entries['confined_boundary'][0].with_name('effects.rs');s=p.read_text()
    a='    pub fn write<I:Io>(self,io:&mut I)->(out:Option<SourceCompleted'
    s=once(s,a,'''    pub closed spec fn prepared_second(&self)->PendingSecond<K,H>{self.pending}
    pub fn wire_bytes(&self)->(b:[u8;48]) ensures b@==self.flight() && b@==self.prepared_second().flight() && self.prepared_second().worker()==self.worker(), {self.pending.wire_bytes()}
    pub fn accepts_flight(&self,loan:&SourceLoan<'run,'_>,ctx:usize,session:&Session,first:&[u8;48],second:&[u8;48])->(ok:bool)
        ensures ok==({let q=self.prepared_second();let w=q.worker();
            &&& self.address().0==ctx && roster_authorizes(loan.actual(),w.who()) && q.flight()==second@
            &&& !w.consumed() && w.channel().session()==*session && w.channel().transcript()==seq![first@,second@]
        }),
    {self.ctx==ctx && self.pending.allowed_socket(loan.roster,session,first,second)}
'''+a)
    a='requires source_record::<S,K,H>(self.original(),self.worker(),self.first(),self.flight()),\n        ensures flight_return('
    p.write_text(once(s,a,a.replace('ensures flight_return','ensures forall|a:&I| #[trigger] final(io).site(a)==old(io).site(a),\n            flight_return')))
    p=entries['run_custody'][0];s=p.read_text();a='    pub fn accepts_pending<K:nk::Primitives,F:WorkerHandler>'
    p.write_text(once(s,a,'''    pub fn accepts_scoped<'run,S:confined_boundary::server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,F:WorkerHandler>(
        &self,ctx:usize,p:&confined_boundary::effects::measured_prelude::owned::SourceSecond<'run,S,K,F>,
        loan:&confined_boundary::effects::measured_prelude::owned::SourceLoan<'run,'_>)->(ok:bool)
        ensures ok==(p.address().0==ctx && self.accepts(p.prepared_second(),loan.actual().list(),loan.actual().serial())),
    {
        let issued=match self.epoch.as_ref(){
            Some(Prepared::Standard(x))=>x,Some(Prepared::WithModel(m))=>m.issued_ref(),None=>return false,
        };
        let (first,second)=self.pending.flights();
        p.accepts_flight(loan,ctx,issued.public_session(),&first,&second)
    }
'''+a))
    for name in APPS:
        root=entries[name][0];p=root.with_name('external_flights.rs');s=p.read_text()
        a='    pub(crate) fn accepts_pending<K:confined_boundary::noise_nk::Primitives'
        p.write_text(once(s,a,'''    pub(crate) fn admits_scoped<'run,S:confined_boundary::server::Primitives<Handshake=confined_boundary::noise_nk::Handshake<K>>,
        K:confined_boundary::noise_nk::Primitives,F:confined_boundary::composition::Handler>(&self,ctx:usize,
        p:&confined_boundary::effects::measured_prelude::owned::SourceSecond<'run,S,K,F>,
        loan:&confined_boundary::effects::measured_prelude::owned::SourceLoan<'run,'_>)->(ok:bool)
        requires self.sound(),ensures ok==(self.phase()==Phase::Header && self.offset()==0 && p.address().0==ctx
            && self.origin().accepts(p.prepared_second(),loan.actual().list(),loan.actual().serial())),
    {
        if !matches!(self.phase,Phase::Header) || self.cursor!=0{return false;}
        self.pending.as_ref().unwrap().accepts_scoped(ctx,p,loan)
    }
'''+a))
        p=root.with_name('returned_socket_write.rs');s=p.read_text()
        s=once(s,"prior:Ghost<Sessions<'p,C,G,R,H,P>>,calls:Ghost<Calls>,","prior:Ghost<Sessions<'p,C,G,R,H,P>>,calls:Ghost<Calls>,defer:bool,")
        s=once(s,'==> f.phase()==p && f.offset()==n','==> f.phase()==(if self.defer && p==Phase::Flushed{Phase::Flush}else{p}) && f.offset()==n')
        s=once(s,'&& self.ctx==anchor.ctx &&', '&& self.defer==anchor.defer && self.ctx==anchor.ctx &&')
        s=once(s,'                flush(app,self.ctx,ok);','                if !self.defer || !ok {flush(app,self.ctx,ok);}')
        s=once(s,'Inline{app:Some(app),ctx,body,host,prior:', 'Inline{app:Some(app),ctx,body,host,defer:false,prior:')
        p.write_text(s+'\n'+WRITE.read_text())
        attach_row(root)

def attach_row(root):
    p=root.with_name('live_row_store.rs');s=p.read_text()
    s=once(s,'use super::*;','use super::*;\nuse super::returned_socket_write::{FlushReturn,ScopedFlush};')
    s=once(s,"Bound(usize,bool,BoundSource<'run,S,K,F>)","Bound(usize,Option<FlushReturn<'run>>,BoundSource<'run,S,K,F>)")
    a=s.index("    pub(crate) fn bind<'b,A>");z=s.index('\n}',a);part=s[a:z]
    part=once(part,"done:owned::SourceCompleted<'run,S,K,F>,pending:bool","pair:ScopedFlush<'run,S,K,F>")
    part=part.replace('done.', 'pair.done().')
    part=once(part,'self.next() matches Next::Bind(r) &&', 'self.next() matches Next::Bind(r) && pair.address()==self.address() &&')
    part=once(part,'&& p==pending','&& (p matches Some(t) && t.address()==self.address())')
    part=once(part,'finished()==done','finished()==pair.done()')
    part=once(part,'        let Next::Bind(r)=',"""        let (done,token)=pair.parts();
        if !token.belongs(self.slot,self.ctx){return false;}
        let Next::Bind(r)=""")
    part=once(part,'Row::Bound(self.ctx,pending,b)','Row::Bound(self.ctx,Some(token),b)')
    s=s[:a]+part+'\n'+PUBLISH.read_text()+s[z:]
    a=s.index('    pub(crate) fn awaiting(');z=s.index("    pub(crate) fn claim<'b,",a)
    s=s[:a]+ROW.read_text()+'\n'+s[z:]
    s=s.replace('Row::Bound(_,false,b)','Row::Bound(_,None,b)').replace('Row::Bound(_,false,_)','Row::Bound(_,None,_)')
    p.write_text(s)

def attach_native(entries):
    for name in APPS:
        root=entries[name][0]
        helper=root.with_name('issuer_game_fixture.rs')
        helper.write_text(once(helper.read_text(),"struct MeasuredHost<'a, H>(&'a mut H);",
                               "pub(super) struct MeasuredHost<'a, H>(pub(super) &'a mut H);"))
        p=root.with_name('live_mailbox.rs');s=p.read_text()
        s=once(s,"    rows: Rows<'run, S, K, F>,","    rows: Rows<'run, S, K, F>,\n    protected_returns:std::collections::BTreeMap<usize,usize>,")
        s=once(s,"        rows: Rows::new(),","        rows: Rows::new(),\n        protected_returns:Default::default(),")
        s=once(s,'        let mut deferred = false;','''        if self.parts.scheduler().external_phase(ctx).is_some() {
            let result=place.publish(&mut self.parts,pending,&mut super::source_join::MeasuredHost(host));
            return result.installed && (defer_successful_flush || self.rows.acknowledge(slot,&mut self.parts));
        }
        let mut deferred = false;''')
        s=once(s,'        let Some(done) = pending.write(&mut io) else {','        let Some(_protected) = pending.write(&mut io) else {')
        s=once(s,'        place.bind(&self.parts, done, deferred)','''        place.abandon();
        if deferred { assert!(self.protected_returns.insert(slot,ctx).is_none()); }
        true''')
        s=once(s,'''        let Some(ctx) = self.rows.awaiting(slot) else { return false; };
        assert!(self.parts.scheduler().second_return(ctx, true));
        self.rows.acknowledge(slot, ctx)''','''        if let Some(ctx)=self.protected_returns.remove(&slot){
            assert!(self.parts.scheduler().external_phase(ctx).is_none());
            return self.parts.scheduler().second_return(ctx,true);
        }
        self.rows.acknowledge(slot,&mut self.parts)''')
        p.write_text(s)

EXPECTED='Scoped external flush returns were consumed once and every failed physical write retained its exact prefix'

def fixture(src):
    # Only the live mailbox uses this compact Wire type and issuer Release.
    def both(old,new):
        nonlocal src
        if src.count(old)!=len(APPS):raise ValueError('different deferred host fixture '+old)
        src=src.replace(old,new)
    both('    struct Wire(Vec<u8>, usize, Option<usize>);','    struct Wire(Vec<u8>, usize, Option<usize>, Option<usize>, bool, Vec<Vec<u8>>);')
    both('            (n, n == v.len())','            (n, n == v.len() && self.3!=Some(self.0.len()))')
    both('            self.1 += 1;\n            true','            self.1 += 1;\n            !self.4')
    both('    for randomized in [false, true] {','''    for (randomized,cut,stop_full,fail_flush) in [
        (false,Some(3),None,false),(true,Some(3),None,false),(false,Some(0),None,false),
        (false,None,Some(4),false),(true,Some(17),None,false),(true,None,Some(52),false),(true,None,None,true),
    ] {''')
    both('            self.0.extend_from_slice(&v[..n]);','            self.5.push(v.to_vec());\n            self.0.extend_from_slice(&v[..n]);')
    both('                            host.2 = Some(3);','                            host.2=cut;host.3=stop_full;host.4=fail_flush;')
    both('                            assert_eq!(host.0, [0, 0, 0]);\n                            assert_eq!(host.1, 0);',
         '''                            assert_eq!(host.5[0],48u32.to_be_bytes());
                            let stopped_in_header=cut.is_some_and(|n|n<4) || stop_full==Some(4);
                            assert_eq!(host.5.len(),if stopped_in_header{1}else{2});
                            if !stopped_in_header {assert_eq!(host.5[1].len(),48);}
                            let bytes=host.5.concat();
                            assert_eq!(host.0,bytes[..cut.or(stop_full).unwrap_or(52)]);
                            assert_eq!(host.1,usize::from(fail_flush));''')
    anchor='    issued_outputs::issuer_submission_vectors::run();'
    return once(src,anchor,'    println!("'+EXPECTED+'");\n'+anchor)

CONTROLS=(
    ('drop_scoped_publication_context','confined_boundary','effects.rs','effects::measured_prelude::owned','SourceSecond::accepts_flight',
     'self.ctx==ctx && self.pending.allowed_socket(loan.roster,session,first,second)','self.pending.allowed_socket(loan.roster,session,first,second)'),
    ('observe_external_flush_before_token',APPS[0],'returned_socket_write.rs','returned_socket_write','publish_scoped',
     'ctx,body:&body,host,defer:true,prior:','ctx,body:&body,host,defer:false,prior:'),
    ('mint_deferred_flush_for_different_slot',APPS[1],'returned_socket_write.rs','returned_socket_write','publish_scoped',
     'token:FlushReturn{slot,ctx,run:', 'token:FlushReturn{slot:ctx,ctx,run:'),
    ('claim_without_applying_flush_return',APPS[0],'live_row_store.rs','live_row_store','Rows::acknowledge',
     'token.spend(parts);','let _=token;'),
    ('admit_row_before_token_spend',APPS[1],'live_row_store.rs','live_row_store','Rows::claim',
     '|| !matches!(&self.rows[slot],Row::Bound(_,None,_))','|| !matches!(&self.rows[slot],Row::Bound(..))'),
)
