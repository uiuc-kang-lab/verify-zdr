verus! {
impl Driver {
    pub proof fn forward_projection(&self,cmd:Command)
        requires self.valid(),
        ensures ({
            let a=self.snapshot().eval(cmd).1;
            match cmd {
                Command::Ask(ch,i)=> (a is Forward)==self.permitted(ch,i)
                    && (a matches Action::Forward(c) ==> c.channel==ch),
                _=> !(a is Forward),
            }
        }) {
        match cmd {Command::Ask(ch,i)=>{match ch { _=>{} }},_=>{}}
    }
}
}
