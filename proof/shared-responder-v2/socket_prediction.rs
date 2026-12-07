//! A public choice made when the comparison run starts. Each endpoint clips it
//! to the authenticated cap. The packet builder has no private-record input.
use vstd::prelude::*;
include!("canonical_record.rs.in");

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Prediction {
    pub request_body: u32,
    pub response_body: u32,
}
impl Prediction {
    pub open spec fn size(self, role: Role, cap: u32) -> nat {
        let (body, header) = match role {
            Role::Request => (self.request_body, 9nat),
            Role::Response => (self.response_body, 10nat),
        };
        (if body <= cap { body as nat } else { cap as nat }) + header
    }

    pub fn packet(self, role: Role, cap: u32) -> (record: Vec<u8>)
        requires cap <= 61440,
        ensures record@ == dummy(role, self.size(role, cap)),
    {
        let (body, header) = match role {
            Role::Request => (self.request_body, 9usize),
            Role::Response => (self.response_body, 10usize),
        };
        let count = if body <= cap { body } else { cap };
        from_length(role, count as usize + header)
    }
}
}
