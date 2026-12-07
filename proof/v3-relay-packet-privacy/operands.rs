// Compiled inside the existing selected sender's module so the input vectors
// are the actual caller-supplied equal-width operands on both challenge arms.
verus! {
pub fn application_operands(original:Vec<u8>,alternate:Vec<u8>)->(m:Send)
    requires original.len()==alternate.len(),original.len()<=61454,
    ensures m.valid(),m.operand(true)==original@,m.operand(false)==alternate@,
{
    Send{real:original,alternate,use_original:false}
}
}
