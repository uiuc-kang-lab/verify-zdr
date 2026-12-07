// Additional proof in the scheduler's own crate, where Snapshot::eval and
// the private owner lookup are defined. No executable scheduler changes.
verus!{
pub proof fn public_context_label(s:Snapshot,cmd:Command)
    ensures match (cmd,s.eval(cmd).1) {
        (Command::Ask(ch,id),Action::Forward(c))=>c.channel==ch &&
            (!client(ch) ==> c.context==id && c.session==0),
        (Command::Ask(_, _),a)=>a==Action::Refused,
        (_,Action::Forward(_))=>false,
        _=>true,
    },
{}
}
