"""Add private read observations to the selected CLI loop and to both independently scheduled callers."""


def once(text, before, after):
    if text.count(before) != 1:
        raise ValueError("different selected prompt source at " + before)
    return text.replace(before, after)


def traced_loop(template, source):
    text = source[source.index('#[verifier::exec_allows_no_decreases_clause]'):].removesuffix('}\n')
    text = once(text,'dst: &mut [u8])','dst: &mut [u8], trace: &mut Ghost<Seq<Call<S::Error>>>)')
    text = once(text,'    ensures\n','    ensures\n        finished(old(dst)@.len(),final(trace)@,result), final(source).received()==old(source).received()+prefix(final(trace)@),\n')
    text = once(text,'    let mut used','    proof { *trace=Ghost(Seq::empty()); }\n    let mut used')
    text = once(text,'            used <=','            history(dst@.len(),trace@), (trace@.len()==0 || trace@.last().continues()), prefix(trace@)==dst@.take(used as int),\n            used <=')
    text = once(text,'        let step =', '''        let ghost earlier=trace@;
        let ghost current=dst@.take(used as int);
        proof { at_read(dst@.len(),earlier,current,(dst.len()-used) as nat); }
        let step =''')
    text = once(text,'        match step {','''        proof {
            let ghost observed=step;
            let outcome=match observed {
                ReadStep::Bytes(n)=>Return::Bytes(dst@.subrange(used as int, used as int+n as int)),
                ReadStep::Interrupted=>Return::Interrupt, ReadStep::Error(e)=>Return::Error(e),
            };
            let row=Call{prior:current,offered:(dst.len()-used) as nat,outcome};
            *trace=Ghost(earlier.push(row));
            assert(trace@.drop_last() =~= earlier);
            assert(history(dst@.len(),trace@));
            if let ReadStep::Bytes(n)=observed {
                assert(prefix(trace@) =~= dst@.take(used as int+n as int));
            }
        }
        match step {''')
    text = once(text,'                    return Ok(Some(used));','                    proof { assert(dst@.subrange(used as int,used as int) =~= Seq::<u8>::empty()); assert(trace@.last().outcome == Return::<S::Error>::Bytes(Seq::empty())); }\n                    return Ok(Some(used));')
    return once(template,'// SELECTED READ LOOP',text)


def with_encoder(staged, cli):
    begin = cli.index('pub fn read_encoded<')
    end = cli.index('\npub struct Reader<',begin)
    code = cli[begin:end]
    code = once(code,'tokens:usize)->','tokens:usize, trace:&mut Ghost<Seq<Call<S::Error>>>)->')
    code = once(code,'    ensures read_return','''    ensures history((MAX_INPUT+1) as nat,final(trace)@),
        prefix(final(trace)@)==out.1@.bytes,
        match out.1@.end {
            End::Eof=> finished((MAX_INPUT+1) as nat,final(trace)@,Result::<Option<usize>,S::Error>::Ok(Some(out.1@.bytes.len() as usize))),
            End::Full=> finished((MAX_INPUT+1) as nat,final(trace)@,Result::<Option<usize>,S::Error>::Ok(None)),
            End::Error=> exists|e:S::Error| #[trigger] finished((MAX_INPUT+1) as nat,final(trace)@,Result::<Option<usize>,S::Error>::Err(e)),
        },
        read_return''')
    code = once(code,'prompt::read_to_limit(source,&mut storage)','read_to_limit(source,&mut storage,trace)')
    code = once(code,'        Err(_) => {','''        Err(e) => {
            proof { assert(finished((MAX_INPUT+1) as nat,trace@,Result::<Option<usize>,S::Error>::Err(e))); }''')
    return staged + '''
use super::{Cut,End,MAX_INPUT,MAX_TOKENS};
#[cfg(verus_keep_ghost)] use super::read_return;
use confined_boundary::offer;
use confined_inference::tokenizer;
verus! {
''' + code + '}\n'



def integrate(cli, src, template, caller):
    article = with_encoder(traced_loop(template, src), cli)
    cli = once(cli, 'use confined_boundary::', 'pub mod prompt_read_cuts;\nuse confined_boundary::')
    cli = once(cli, 'events:Ghost<Seq<Cut>>,', 'journal:Journal<S::Error>,')
    journal = """
struct Journal<E> {
    events:Ghost<Seq<Cut>>, traces:Ghost<Seq<Seq<prompt_read_cuts::Call<E>>>>,
}
impl<E> Journal<E> {
    #[verifier::type_invariant]
    spec fn linked(&self)->bool {
        &&& self.traces@.len()==self.events@.len()
        &&& forall|i:int| 0<=i<self.events@.len() ==> prompt_read_cuts::matches_cut(#[trigger] self.traces@[i],self.events@[i])
    }
}
"""
    cli = once(cli, 'pub struct Reader<S:Source> {', journal+'\npub struct Reader<S:Source> {')
    cli = once(cli,'Seq<Cut>{self.events@}','Seq<Cut>{self.journal.events@}')
    cli = once(cli, '    pub fn new(input:', """    pub closed spec fn traces(&self)->Seq<Seq<prompt_read_cuts::Call<S::Error>>>{self.journal.traces@}
    pub proof fn trace_for(tracked &self,i:int)
        requires 0<=i<self.events().len(),
        ensures self.traces().len()==self.events().len(),prompt_read_cuts::matches_cut(self.traces()[i],self.events()[i]),
    {use_type_invariant(&self.journal);}
    pub fn new(input:""")
    cli = once(cli, 'events:Ghost(Seq::empty())', 'journal:Journal{events:Ghost(Seq::empty()),traces:Ghost(Seq::empty())}')
    cli = once(cli, '        let (out,Ghost(cut))=read_encoded(&mut self.input,self.tokens);','''        proof {use_type_invariant(&self.journal);}
        let mut trace=Ghost(Seq::empty());
        let (out,Ghost(cut))=prompt_read_cuts::read_encoded(&mut self.input,self.tokens,&mut trace);''')
    cli = once(cli, 'proof{self.events=Ghost(self.events@.push(cut));}', '''let ghost inputs=self.events();let ghost traces=self.traces();
        proof {
            assert forall|i:int| 0<=i<inputs.push(cut).len() implies
                prompt_read_cuts::matches_cut(#[trigger] traces.push(trace@)[i],inputs.push(cut)[i]) by {
                if i<inputs.len(){assert(traces.push(trace@)[i]==traces[i] && inputs.push(cut)[i]==inputs[i]);}
            }
        }
        self.journal=Journal{events:Ghost(inputs.push(cut)),traces:Ghost(traces.push(trace@))};''')
    caller = once(caller,'after.events().last().record()==body','after.events().last().record()==body && after.traces().len()==after.events().len()\n        && cli_input::prompt_read_cuts::matches_cut(after.traces().last(),after.events().last())')
    for var in ('old_input','wire_input'):
        anchor = f'                assert({var}.returns().last()'
        caller = once(caller,anchor,f'                assert({var}.returns().len()=={var}.events().len());\n                assert({var}.returns().len()>0);\n                {var}.trace_for({var}.events().len() as int-1);\n'+anchor)
    return cli, article, caller
