//! Checked scalar A64 decoder and bounded execution model.
//! The instruction semantics are an explicit architecture contract, not a
//! verification of the CPU. No compiler or native_model axiom is introduced.
use vstd::prelude::*;
#[path = "../../src/native_float.rs"]
pub mod native_float;
// Reuse the existing, explicitly trusted Rust bit-conversion library contracts;
// this proof introduces no new assume_specification or architecture axiom.
#[cfg(verus_keep_ghost)]
#[path = "../../src/float_bits.rs"]
mod float_bits;

verus! {

#[derive(PartialEq, Eq)]
pub struct Instruction {
    pub kind: u8,
    pub d: u8,
    pub n: u8,
    pub m: u8,
    pub condition: u8,
}

// 0..3: FADD/FSUB/FMUL/FDIV; 4 FNEG; 5 FCMP; 6 CSET;
// 7 SCVTF; 8 FCVTZS; 9 RET X30.
pub open spec fn valid_instruction(i: Instruction) -> bool {
    &&& i.kind <= 9
    &&& i.d < 8 && i.n < 32 && i.m < 32
    &&& if i.kind <= 3 { i.condition == 0 }
        else if i.kind == 4 || i.kind == 7 || i.kind == 8 {
            i.m == 0 && i.condition == 0
        } else if i.kind == 5 { i.d == 0 && i.condition == 0 }
        else if i.kind == 6 {
            i.n == 0 && i.m == 0
                && (i.condition == 0 || i.condition == 1 || i.condition == 4
                    || i.condition == 5 || i.condition == 8 || i.condition == 9)
        } else { i.d == 0 && i.n == 0 && i.m == 0 && i.condition == 0 }
}

/// Independent constructor grammar: disjoint fixed opcode and operand fields.
pub open spec fn encoding(i: Instruction) -> u32 {
    let base: u32 = if i.kind == 0 { 0x1e202800 }
        else if i.kind == 1 { 0x1e203800 }
        else if i.kind == 2 { 0x1e200800 }
        else if i.kind == 3 { 0x1e201800 }
        else if i.kind == 4 { 0x1e214000 }
        else if i.kind == 5 { 0x1e202000 }
        else if i.kind == 6 { 0x1a9f07e0 }
        else if i.kind == 7 { 0x1e220000 }
        else if i.kind == 8 { 0x1e380000 }
        else { 0xd65f03c0 };
    if i.kind == 9 { base }
    else if i.kind == 6 { base | (((i.condition ^ 1) as u32) << 12) | (i.d as u32) }
    else if i.kind == 4 || i.kind == 7 || i.kind == 8 {
        base | ((i.n as u32) << 5) | (i.d as u32)
    } else if i.kind == 5 { base | ((i.m as u32) << 16) | ((i.n as u32) << 5) }
    else { base | ((i.m as u32) << 16) | ((i.n as u32) << 5) | (i.d as u32) }
}

pub open spec fn decoded(word: u32) -> Option<Instruction> {
    let d = (word & 31) as u8;
    let n = ((word >> 5) & 31) as u8;
    let m = ((word >> 16) & 31) as u8;
    let condition = (((word >> 12) & 15) ^ 1) as u8;
    if word == 0xd65f03c0 { Some(Instruction { kind: 9, d: 0, n: 0, m: 0, condition: 0 }) }
    else if d >= 8 { None }
    else if word & 0xffe0fc00 == 0x1e202800 { Some(Instruction { kind: 0, d, n, m, condition: 0 }) }
    else if word & 0xffe0fc00 == 0x1e203800 { Some(Instruction { kind: 1, d, n, m, condition: 0 }) }
    else if word & 0xffe0fc00 == 0x1e200800 { Some(Instruction { kind: 2, d, n, m, condition: 0 }) }
    else if word & 0xffe0fc00 == 0x1e201800 { Some(Instruction { kind: 3, d, n, m, condition: 0 }) }
    else if word & 0xfffffc00 == 0x1e214000 { Some(Instruction { kind: 4, d, n, m: 0, condition: 0 }) }
    else if word & 0xffe0fc1f == 0x1e202000 { Some(Instruction { kind: 5, d: 0, n, m, condition: 0 }) }
    else if word & 0xffff0fe0 == 0x1a9f07e0 && (condition == 0 || condition == 1
            || condition == 4 || condition == 5 || condition == 8 || condition == 9) {
        Some(Instruction { kind: 6, d, n: 0, m: 0, condition })
    }
    else if word & 0xfffffc00 == 0x1e220000 { Some(Instruction { kind: 7, d, n, m: 0, condition: 0 }) }
    else if word & 0xfffffc00 == 0x1e380000 { Some(Instruction { kind: 8, d, n, m: 0, condition: 0 }) }
    else { None }
}

/// Every accepted word has exactly its independently constructed encoding.
pub proof fn decoder_sound(word: u32)
    ensures match decoded(word) {
        Some(i) => valid_instruction(i) && encoding(i) == word,
        None => true,
    },
{
    assert(((word & 31) as u8) as u32 == (word & 31)
        && ((((word >> 5) & 31) as u8) as u32) == ((word >> 5) & 31)
        && ((((word >> 16) & 31) as u8) as u32) == ((word >> 16) & 31)
        && ((((((word >> 12) & 15) ^ 1) as u8) ^ 1) as u32) == ((word >> 12) & 15)) by(bit_vector);
    assert((word & 31) < 32 && ((word >> 5) & 31) < 32
        && ((word >> 16) & 31) < 32) by(bit_vector);
    assert((word & 0xffe0fc00) | (((word >> 16) & 31) << 16)
        | (((word >> 5) & 31) << 5) | (word & 31) == word) by(bit_vector);
    assert((word & 0xfffffc00) | (((word >> 5) & 31) << 5)
        | (word & 31) == word) by(bit_vector);
    assert((word & 0xffe0fc1f) | (((word >> 16) & 31) << 16)
        | (((word >> 5) & 31) << 5) == word) by(bit_vector);
    assert((word & 0xffff0fe0) | (((((word >> 12) & 15) ^ 1) ^ 1) << 12)
        | (word & 31) == word) by(bit_vector);
    if let Some(i) = decoded(word) {
        assert(valid_instruction(i));
        if i.kind <= 3 { assert(encoding(i) == word); }
        else if i.kind == 4 { assert(encoding(i) == word); }
        else if i.kind == 5 { assert(encoding(i) == word); }
        else if i.kind == 6 { assert(encoding(i) == word); }
        else if i.kind == 7 { assert(encoding(i) == word); }
        else if i.kind == 8 { assert(encoding(i) == word); }
        else { assert(encoding(i) == word); }
    }

}

/// Every member of the declared instruction grammar is accepted with its
/// original operands. This excludes a vacuous reject-everything validator.
pub proof fn decoder_complete(i: Instruction)
    requires valid_instruction(i),
    ensures decoded(encoding(i)) == Some(i),
{
    let d = i.d; let n = i.n; let m = i.m; let c = i.condition;
    if i.kind <= 3 {
        let base:u32 = if i.kind == 0 { 0x1e202800 } else if i.kind == 1 { 0x1e203800 }
            else if i.kind == 2 { 0x1e200800 } else { 0x1e201800 };
        let w = base | ((m as u32) << 16) | ((n as u32) << 5) | (d as u32);
        assert(w != 0xd65f03c0 && w & 0xffe0fc00 == base && (w & 31) == d
            && ((w >> 5) & 31) == n && ((w >> 16) & 31) == m) by(bit_vector)
            requires w == base | ((m as u32) << 16) | ((n as u32) << 5) | (d as u32),
                d < 8, n < 32, m < 32,
                base == 0x1e202800 || base == 0x1e203800 || base == 0x1e200800 || base == 0x1e201800;
        assert(decoded(w) == Some(i));
    } else if i.kind == 4 || i.kind == 7 || i.kind == 8 {
        let base:u32 = if i.kind == 4 { 0x1e214000 } else if i.kind == 7 { 0x1e220000 } else { 0x1e380000 };
        let w = base | ((n as u32) << 5) | (d as u32);
        assert(w != 0xd65f03c0 && w & 0xfffffc00 == base && (w & 31) == d && ((w >> 5) & 31) == n
            && w & 0xffe0fc00 != 0x1e202800 && w & 0xffe0fc00 != 0x1e203800
            && w & 0xffe0fc00 != 0x1e200800 && w & 0xffe0fc00 != 0x1e201800
            && w & 0xffe0fc1f != 0x1e202000 && w & 0xffff0fe0 != 0x1a9f07e0) by(bit_vector)
            requires w == base | ((n as u32) << 5) | (d as u32),
                d < 8, n < 32,
                base == 0x1e214000 || base == 0x1e220000 || base == 0x1e380000;
        assert(decoded(w) == Some(i));
    } else if i.kind == 5 {
        let w = 0x1e202000u32 | ((m as u32) << 16) | ((n as u32) << 5);
        assert(w != 0xd65f03c0 && w & 0xffe0fc1f == 0x1e202000 && w & 31 == 0
            && ((w >> 5) & 31) == n && ((w >> 16) & 31) == m
            && w & 0xffe0fc00 != 0x1e202800 && w & 0xffe0fc00 != 0x1e203800
            && w & 0xffe0fc00 != 0x1e200800 && w & 0xffe0fc00 != 0x1e201800
            && w & 0xfffffc00 != 0x1e214000) by(bit_vector)
            requires w == 0x1e202000u32 | ((m as u32) << 16) | ((n as u32) << 5),
                n < 32, m < 32;
        assert(decoded(w) == Some(i));
    } else if i.kind == 6 {
        let w = 0x1a9f07e0u32 | (((c ^ 1) as u32) << 12) | (d as u32);
        assert(w != 0xd65f03c0 && w & 0xffff0fe0 == 0x1a9f07e0 && w & 31 == d
            && (((w >> 12) & 15) ^ 1) == c
            && w & 0xffe0fc00 != 0x1e202800 && w & 0xffe0fc00 != 0x1e203800
            && w & 0xffe0fc00 != 0x1e200800 && w & 0xffe0fc00 != 0x1e201800
            && w & 0xfffffc00 != 0x1e214000 && w & 0xffe0fc1f != 0x1e202000) by(bit_vector)
            requires w == 0x1a9f07e0u32 | (((c ^ 1) as u32) << 12) | (d as u32),
                d < 8, c == 0 || c == 1 || c == 4 || c == 5 || c == 8 || c == 9;
        assert(decoded(w) == Some(i));
    }

}

pub struct Flags { pub n: bool, pub z: bool, pub c: bool, pub v: bool }
pub struct State {
    pub s: Seq<f32>,
    pub x: Seq<u64>,
    pub flags: Flags,
    pub flags_defined: bool,
    pub pc: u64,
    pub sp: u64,
    pub data: Map<u64, u8>,
    pub fetches: Seq<u64>,
    pub returned: bool,
}

pub open spec fn state_ok(s: State) -> bool { s.s.len() == 32 && s.x.len() == 31 }

pub open spec fn compare(a: f32, b: f32) -> Flags {
    if native_float::nan(a) || native_float::nan(b) {
        Flags { n: false, z: false, c: true, v: true }
    } else if native_float::eq_value(a, b) {
        Flags { n: false, z: true, c: true, v: false }
    } else if native_float::lt_value(a, b) {
        Flags { n: true, z: false, c: false, v: false }
    } else { Flags { n: false, z: false, c: true, v: false } }
}

pub open spec fn condition(c: u8, f: Flags) -> bool {
    if c == 0 { f.z } else if c == 1 { !f.z }
    else if c == 4 { f.n } else if c == 5 { !f.n }
    else if c == 8 { f.c && !f.z } else { !f.c || f.z }
}

pub proof fn comparison_bridge(a: f32, b: f32)
    ensures compare(a,b).n == native_float::lt_value(a,b),
        compare(a,b).z == native_float::eq_value(a,b),
        (!compare(a,b).c || compare(a,b).z) == native_float::le_value(a,b),
{
    let x = native_float::canonical(a);
    let y = native_float::canonical(b);
    assert(!spec_literal_decimal::<f32>("NaN").ieee_lt(y)
        && !spec_literal_decimal::<f32>("NaN").ieee_eq(y)
        && !spec_literal_decimal::<f32>("NaN").ieee_le(y)) by(bit_vector);
    assert(!x.ieee_lt(spec_literal_decimal::<f32>("NaN"))
        && !x.ieee_eq(spec_literal_decimal::<f32>("NaN"))
        && !x.ieee_le(spec_literal_decimal::<f32>("NaN"))) by(bit_vector);
    assert(x.ieee_eq(y) ==> !x.ieee_lt(y)) by(bit_vector);
    assert(x.ieee_le(y) == (x.ieee_lt(y) || x.ieee_eq(y))) by(bit_vector);

}

pub open spec fn read_w(s: State, n: u8) -> u32 {
    if n == 31 { 0 } else { s.x[n as int] as u32 }
}

/// Scalar result-value projection of A64 with FPCR=0. Upper SIMD register bits,
/// FPSR, microarchitecture and asynchronous effects are intentionally absent.
pub open spec fn step(s: State, i: Instruction) -> State {
    let a = s.s[i.n as int];
    let b = s.s[i.m as int];
    let floats = if i.kind == 0 { s.s.update(i.d as int, native_float::add_value(a, b)) }
        else if i.kind == 1 { s.s.update(i.d as int, native_float::sub_value(a, b)) }
        else if i.kind == 2 { s.s.update(i.d as int, native_float::mul_value(a, b)) }
        else if i.kind == 3 { s.s.update(i.d as int, native_float::div_value(a, b)) }
        else if i.kind == 4 { s.s.update(i.d as int, native_float::neg_value(a)) }
        else if i.kind == 7 { s.s.update(i.d as int, native_float::f32_value(read_w(s, i.n) as i32)) }
        else { s.s };
    let integers = if i.kind == 6 {
            s.x.update(i.d as int, if condition(i.condition, s.flags) { 1 } else { 0 })
        } else if i.kind == 8 {
            s.x.update(i.d as int, (native_float::i32_value(a) as u32) as u64)
        } else { s.x };
    State { s: floats, x: integers,
        flags: if i.kind == 5 { compare(a,b) } else { s.flags },
        flags_defined: s.flags_defined || i.kind == 5,
        pc: if i.kind == 9 { s.x[30] } else { (s.pc + 4) as u64 },
        sp: s.sp, data: s.data, fetches: s.fetches.push(s.pc), returned: i.kind == 9 }
}

pub open spec fn permitted(s: State, i: Instruction) -> bool {
    state_ok(s) && valid_instruction(i) && !s.returned
        && (i.kind == 9 || s.pc <= 0xffff_ffff_ffff_fffbu64)
        && (i.kind != 6 || s.flags_defined)
}

pub proof fn step_frame(s: State, i: Instruction)
    requires permitted(s, i),
    ensures state_ok(step(s,i)), step(s,i).data == s.data, step(s,i).sp == s.sp,
        step(s,i).x[30] == s.x[30],
        forall|r: int| 8 <= r < 32 ==> #[trigger] step(s,i).s[r] == s.s[r],
        forall|r: int| 8 <= r < 31 ==> #[trigger] step(s,i).x[r] == s.x[r],
        step(s,i).fetches == s.fetches.push(s.pc),
        i.kind == 9 ==> step(s,i).pc == s.x[30] && step(s,i).returned,
        i.kind != 9 ==> step(s,i).pc == s.pc + 4 && !step(s,i).returned,
{}

/// The instruction array is fetched from entry+4*k. It cannot execute an early
/// RET, unknown instruction, uninitialized condition, or fall off the end.
pub open spec fn execution(code: Seq<u32>, s: State) -> Option<State>
    decreases code.len(),
{
    if code.len() == 0 { None }
    else { match decoded(code[0]) {
        None => None,
        Some(i) => if !permitted(s,i) || (i.kind == 9) != (code.len() == 1) { None }
            else if code.len() == 1 { Some(step(s,i)) }
            else { execution(code.drop_first(), step(s,i)) },
    } }
}

/// Successful bounded execution returns through the original link register,
/// leaves all abstract data memory and the stack pointer untouched, and fetches
/// exactly one instruction at each consecutive address in the given program.
pub proof fn execution_frame(code: Seq<u32>, s: State)
    requires state_ok(s),
    ensures match execution(code,s) {
        None => true,
        Some(end) => state_ok(end) && end.returned && end.pc == s.x[30]
            && end.data == s.data && end.sp == s.sp && end.x[30] == s.x[30]
            && end.fetches.len() == s.fetches.len() + code.len()
            && end.fetches.take(s.fetches.len() as int) == s.fetches
            && (forall|k:int| 0 <= k < code.len() ==>
                #[trigger] end.fetches[s.fetches.len() + k] == s.pc + 4*k)
            && (forall|r:int| 8 <= r < 32 ==> #[trigger] end.s[r] == s.s[r])
            && (forall|r:int| 8 <= r < 31 ==> #[trigger] end.x[r] == s.x[r]),
    },
    decreases code.len(),
{
    if code.len() > 0 {
        match decoded(code[0]) {
            None => {},
            Some(i) => if permitted(s,i) && (i.kind == 9) == (code.len() == 1) {
                step_frame(s,i);
                if code.len() > 1 {
                    execution_frame(code.drop_first(),step(s,i));
                    if let Some(end) = execution(code,s) {
                        assert(end.fetches.take(s.fetches.len() as int) =~= s.fetches);
                        assert forall|k:int| 0 <= k < code.len() implies
                            #[trigger] end.fetches[s.fetches.len() + k] == s.pc + 4*k by {
                            if k == 0 {
                                assert(end.fetches[s.fetches.len() as int] == step(s,i).fetches[s.fetches.len() as int]);
                            } else {
                                assert(end.fetches[step(s,i).fetches.len() + (k-1)] == step(s,i).pc + 4*(k-1));
                            }
                        }
                    }
                }
            },
        }
    }
}

pub open spec fn loaded(instructions: Map<u64,u32>, code: Seq<u32>, entry: u64) -> bool {
    forall|k:int| 0 <= k < code.len() ==>
        entry + 4*k <= 0xffff_ffff_ffff_ffffu64
        && instructions.contains_key((entry+4*k) as u64)
        && #[trigger] instructions[(entry+4*k) as u64] == code[k]
}

/// Connect the exact consecutive fetch trace to instruction memory. Loading
/// the measured ELF into this map remains an explicit OS/loader premise.
pub proof fn fetched_words(instructions: Map<u64,u32>, code: Seq<u32>, s: State)
    requires state_ok(s), loaded(instructions,code,s.pc),
    ensures match execution(code,s) {
        None => true,
        Some(end) => forall|k:int| 0 <= k < code.len() ==>
            instructions.contains_key(#[trigger] end.fetches[s.fetches.len()+k])
            && instructions[end.fetches[s.fetches.len()+k]] == code[k],
    },
{
    execution_frame(code,s);
    if let Some(end) = execution(code,s) {
        assert forall|k:int| 0 <= k < code.len() implies
            instructions.contains_key(#[trigger] end.fetches[s.fetches.len()+k])
            && instructions[end.fetches[s.fetches.len()+k]] == code[k] by {
            assert(instructions[(s.pc+4*k) as u64] == code[k]);
            assert(end.fetches[s.fetches.len()+k] == s.pc+4*k);
        }
    }
}
}
