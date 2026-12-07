// Check the slot while its pair still belongs to the pool.
verus! {
impl<P: Primitives> Pool<P> {
    pub fn fresh_ref(&self,id:usize)->(out:Option<&Pair<P>>)
        ensures out.is_some()==(id<self.rows().len() && (self.rows()[id as int] matches Resident::Application(p)
                    && p.stage()==Phase::Request)),
            out matches Some(p) ==> self.rows()[id as int]==Resident::Application(*p),
    {
        if id>=self.rows.len() {return None;}
        match &self.rows[id] {
            Resident::Application(p) if matches!(p.phase,Phase::Request) => Some(p),
            _ => None,
        }
    }
}
}
