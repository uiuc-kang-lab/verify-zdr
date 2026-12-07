use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

// The offset may equal the capacity when a full turn consumes the entire buffer.
// This branch form avoids adding two potentially large machine integers.
pub open spec fn slot(head:int, offset:int, capacity:int) -> int {
    if offset < capacity-head { head+offset } else { offset-(capacity-head) }
}

fn index(head:usize, offset:usize, capacity:usize) -> (result:usize)
    requires head<capacity, offset<=capacity,
    ensures result==slot(head as int,offset as int,capacity as int), result<capacity,
{
    let tail=capacity-head;
    if offset<tail {head+offset} else {offset-tail}
}

proof fn distinct(head:int, a:int, b:int, capacity:int)
    requires 0<=head<capacity, 0<=a<capacity, 0<=b<capacity, a!=b,
    ensures slot(head,a,capacity)!=slot(head,b,capacity),
{}

proof fn advance(head:int, consumed:int, offset:int, capacity:int)
    requires 0<=head<capacity, 0<=consumed<=capacity, 0<=offset, consumed+offset<capacity,
    ensures slot(slot(head,consumed,capacity),offset,capacity)==slot(head,consumed+offset,capacity),
{}

pub struct Ring { store:Vec<u8>, head:usize, occupied:usize }

impl Ring {
    pub closed spec fn capacity(&self) -> nat {self.store@.len()}
    pub closed spec fn valid(&self) -> bool {
        self.head<self.store.len() && self.occupied<=self.store.len()
    }
    pub closed spec fn unread(&self) -> Seq<u8> {
        Seq::new(self.occupied as nat,|j:int| self.store@[slot(self.head as int,j,self.store.len() as int)])
    }
    pub fn new(store:Vec<u8>) -> (q:Self)
        requires store.len()>0,
        ensures q.valid(), q.capacity()==store.len(), q.unread()==Seq::<u8>::empty(),
    {
        let q=Self{store,head:0,occupied:0};
        assert(q.unread() =~= Seq::<u8>::empty());
        q
    }
    pub proof fn fits(&self)
        requires self.valid(),
        ensures self.unread().len()<=self.capacity(),
    {}
    pub fn free(&self) -> (n:usize)
        requires self.valid(),
        ensures n==self.capacity()-self.unread().len(),
    { self.store.len()-self.occupied }
    pub fn length(&self) -> (n:usize)
        ensures n==self.unread().len(),
    { self.occupied }

    pub fn append(&mut self, data:&[u8]) -> (steps:usize)
        requires old(self).valid(), data.len()+old(self).unread().len()<=old(self).capacity(),
        ensures final(self).valid(), final(self).capacity()==old(self).capacity(),
            final(self).unread()==old(self).unread()+data@, steps==data.len(),
    {
        let capacity=self.store.len();
        let head=self.head;
        let used=self.occupied;
        let ghost saved=self.unread();
        let mut i=0usize;
        while i<data.len()
            invariant head==self.head, capacity==self.store.len(), used==self.occupied,
                head<capacity, data.len()+used<=capacity, saved.len()==used, i<=data.len(),
                forall|j:int| 0<=j<used ==> #[trigger] self.store@[slot(head as int,j,capacity as int)]==saved[j],
                forall|j:int| 0<=j<i ==> #[trigger] self.store@[slot(head as int,used+j,capacity as int)]==data@[j],
            decreases data.len()-i,
        {
            let target=index(head,used+i,capacity);
            self.store.set(target,data[i]);
            proof {
                assert forall|j:int| 0<=j<used implies #[trigger] self.store@[slot(head as int,j,capacity as int)]==saved[j] by {
                    distinct(head as int,j,used+i,capacity as int);
                }
                assert forall|j:int| 0<=j<i+1 implies #[trigger] self.store@[slot(head as int,used+j,capacity as int)]==data@[j] by {
                    if j<i {distinct(head as int,used+j,used+i,capacity as int);}
                }
            }
            i+=1;
        }
        self.occupied=used+i;
        assert forall|j:int| 0<=j<self.occupied implies #[trigger] self.unread()[j]==(saved+data@)[j] by {
            if j<used {
                assert(self.store@[slot(head as int,j,capacity as int)]==saved[j]);
            } else {
                let k=j-used;
                assert(0<=k<i);
                assert(self.store@[slot(head as int,used+k,capacity as int)]==data@[k]);
            }
        }
        assert(self.unread() =~= saved+data@);
        i
    }

    pub fn drain(&mut self, n:usize, out:&mut[u8]) -> (steps:usize)
        requires old(self).valid(), n<=old(self).unread().len(), n<=old(out).len(),
        ensures final(self).valid(), final(self).capacity()==old(self).capacity(), steps==n,
            final(self).unread()==old(self).unread().skip(n as int),
            final(out)@==old(self).unread().take(n as int)+old(out)@.skip(n as int),
    {
        let ghost saved=self.unread();
        let ghost initial=out@;
        let head=self.head;
        let capacity=self.store.len();
        let mut i=0usize;
        while i<n
            invariant i<=n<=self.occupied<=capacity, head==self.head, head<capacity,
                capacity==self.store.len(), self.unread()==saved, n<=out.len(), initial.len()==out.len(),
                forall|j:int| 0<=j<i ==> #[trigger] out@[j]==saved[j],
                forall|j:int| i<=j<out.len() ==> #[trigger] out@[j]==initial[j],
            decreases n-i,
        {
            out[i]=self.store[index(head,i,capacity)];
            i+=1;
        }
        self.head=index(head,n,capacity);
        self.occupied-=n;
        assert forall|j:int| 0<=j<self.occupied implies #[trigger] self.unread()[j]==saved[n+j] by {
            advance(head as int,n as int,j,capacity as int);
        }
        assert(self.unread() =~= saved.skip(n as int));
        assert(out@ =~= saved.take(n as int)+initial.skip(n as int));
        i
    }
}
}
