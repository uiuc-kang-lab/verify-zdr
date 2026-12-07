//! Extend the original public prefix in a fixed initialized descriptor buffer.
use alloc::vec::Vec;
use crate::{common, emission, ordinary, public_history as public, raw_driver as raw, raw_history as journal};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::{prelude::*, slice::slice_subrange};

verus! {

pub struct Reserved<'a,T:public::ApplicationRow> {
    storage:Vec<public::Row<'a,T>>,
    used:usize,
    remaining:usize,
}

impl<'a,T:public::ApplicationRow> Reserved<'a,T> {
    pub closed spec fn model(&self) -> raw::Public { public::modeled(self.storage@.take(self.used as int)) }
    pub closed spec fn length(&self) -> nat { self.used as nat }
    pub closed spec fn capacity(&self) -> nat { self.storage@.len() }
    pub closed spec fn fuel(&self) -> nat { self.remaining as nat }

    pub open spec fn valid(&self) -> bool { self.length()+self.fuel() <= self.capacity() }

    // The initialized suffix need not encode observations. It is
    // never exposed as part of the reached public history.
    pub fn from_initialized(
        storage:Vec<public::Row<'a,T>>, used:usize, fuel:usize, Ghost(before):Ghost<journal::Full>,
    ) -> (out:Option<Self>)
        requires used <= storage@.len(),
            public::modeled(storage@.take(used as int)) == public::project(before),
        ensures
            out.is_some() == (used as nat + fuel as nat <= storage@.len()),
            out matches Some(r) ==> r.valid() && r.model() == public::project(before)
                && r.length() == used && r.fuel() == fuel && r.capacity() == storage@.len(),
    {
        if fuel > storage.len()-used {
            None
        } else {
            Some(Reserved {storage,used,remaining:fuel})
        }
    }

    pub fn view(&self) -> (out:&[public::Row<'a,T>])
        requires self.valid(),
        ensures public::modeled(out@) == self.model(), out@.len() == self.length(),
    {
        slice_subrange(self.storage.as_slice(),0,self.used)
    }

    // One positive-fuel original step. A step may consume a unit
    // without appending a public row, as on held/internal transitions.
    pub fn accept(
        &mut self, next:Option<public::Row<'a,T>>,
        Ghost(before):Ghost<journal::Full>, Ghost(after):Ghost<journal::Full>,
    ) -> (pushed:bool)
        requires old(self).valid(), old(self).fuel()>0,
            old(self).model()==public::project(before), public::one_row(before,after),
            next.is_some()==(before!=after),
            next matches Some(r) ==> r.model()==public::row(after.last()),
        ensures final(self).valid(), final(self).capacity()==old(self).capacity(),
            final(self).fuel()+1 == old(self).fuel(),
            final(self).model()==public::project(after),
            final(self).model().take(old(self).length() as int)==old(self).model(),
            pushed==(before!=after),
            final(self).length()==old(self).length()+if pushed { 1nat } else { 0nat },
    {
        let ghost prior = self.storage@;
        let ghost n = self.used;
        self.remaining -= 1;
        if let Some(r) = next {
            let initialized = self.storage.len();
            let index = self.used;
            assert(index < initialized);
            let ghost descriptor = r;
            let ghost model = r.model();
            // Replace one existing descriptor without changing the backing Vec's length.
            self.storage[index] = r;
            self.used = index+1;
            proof {
                public::append_projection(before,after.last());
                let prefix = prior.take(n as int);
                let now = self.storage@.take(self.used as int);
                assert(now.len() == prefix.len()+1);
                assert(now =~= prefix.push(descriptor));
                assert(public::modeled(now) =~= public::modeled(prefix).push(model));
                assert(public::modeled(now).take(n as int) =~= public::modeled(prefix));
            }
            true
        } else {
            proof {
                assert(public::modeled(prior.take(n as int)).len() == n);
                assert(public::modeled(prior.take(n as int)).take(n as int) =~= public::modeled(prior.take(n as int)));
            }
            false
        }
    }

    pub fn sync_step<Seed,D:Hash,P:Primitives,G>(
        &mut self, observed:Option<public::Row<'a,T>>, Ghost(program):Ghost<common::Program<Seed,G>>,
        Ghost(seed):Ghost<Seed>, Ghost(epochs):Ghost<emission::Epochs>, Ghost(source):Ghost<common::Source<P,G>>,
        Ghost(current):Ghost<common::State<G>>,
    ) -> (pushed:bool)
        requires ({
            let before=current.app.history;
            let after=common::step::<_,D,_,_>(program,seed,epochs,source,current).app.history;
            &&& old(self).valid() && old(self).fuel()>0
            &&& ordinary::choice(source,current.app).is_some()
            &&& old(self).model()==public::project(before)
            &&& observed.is_some()==(before!=after)
            &&& observed matches Some(r) ==> r.model()==public::row(after.last())
        }),
        ensures ({
            let before=current.app.history;
            let after=common::step::<_,D,_,_>(program,seed,epochs,source,current);
            &&& final(self).valid() && final(self).capacity()==old(self).capacity()
            &&& final(self).fuel()+1==old(self).fuel()
            &&& final(self).model()==common::record(after,seq![]).history
            &&& final(self).model().take(old(self).length() as int)==old(self).model()
            &&& pushed==(before!=after.app.history)
            &&& final(self).length()==old(self).length()+if pushed { 1nat } else { 0nat }
        }),
    {
        let ghost before=current.app.history;
        let ghost after=common::step::<_,D,_,_>(program,seed,epochs,source,current).app.history;
        proof { public::transition::<_,_,D,_>(program,seed,epochs,source,current); }
        self.accept(observed,Ghost(before),Ghost(after))
    }
}

} // verus!
