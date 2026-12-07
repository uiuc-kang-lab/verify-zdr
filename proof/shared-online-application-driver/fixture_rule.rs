// Stopping policy for the compiled examples, verified together with the library.
pub mod fixture_rule {
use super::*;
use stopped_public_observer::{Item,PublicRule};
verus! {
pub struct UntilTerminal;
impl PublicRule<(),u32> for UntilTerminal {
    open spec fn test(&self,seed:(),seen:Seq<Item<u32>>)->bool { false }
    fn decide(&self,seed:&(),seen:&[Item<u32>])->bool { false }
}
}
}
