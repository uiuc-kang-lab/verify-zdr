// Compiled inside the original bank module, alongside its retained lane fields.
verus! {
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Demand { Header(usize), Body(usize), Done }
pub open spec fn next_demand(x:State) -> Demand {
    if x.stopped { Demand::Done }
    else if let Some(n)=x.expected {
        if n==x.body.len(){ Demand::Done } else {Demand::Body((n-x.body.len()) as usize)}
    } else if x.header.len()<4 {Demand::Header((4-x.header.len()) as usize)} else {Demand::Done}
}
pub proof fn sound_lane<D:Hash>(l:Lane) requires l.valid::<D>(), ensures sound(l.state()), {}
impl<D:Hash> Bank<D> {
    pub fn demand(&self,i:usize)->(r:Demand)
        requires self.valid(),i<self.rows().len(),
        ensures r==next_demand(self.rows()[i as int].state()), {
        let lane=&self.rows[i];
        assert(lane.valid::<D>());
        if lane.stopped {return Demand::Done;}
        if let Some(c)=&lane.frame {
            let n=c.remaining::<D>();
            if n==0{Demand::Done}else{Demand::Body(n)}
        } else if lane.filled<4 {Demand::Header(4-lane.filled)} else {Demand::Done}
    }
}
}
