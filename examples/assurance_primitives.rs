//! Translation-validation pilot: these call the actual production wrappers.
//! See proof/compiler-pilot; this is not the whole service artifact.
use confined_inference::native_float as native;
use std::hint::black_box;

#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_add(a: f32, b: f32) -> f32 { native::add(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_sub(a: f32, b: f32) -> f32 { native::sub(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_mul(a: f32, b: f32) -> f32 { native::mul(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_div(a: f32, b: f32) -> f32 { native::div(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_neg(a: f32) -> f32 { native::neg(a) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_mul_add(a: f32, b: f32, c: f32) -> f32 {
    native::add(native::mul(a, b), c)
}
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_lt(a: f32, b: f32) -> bool { native::lt(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_le(a: f32, b: f32) -> bool { native::le(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_eq(a: f32, b: f32) -> bool { native::eq(a, b) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_to_i32(a: f32) -> i32 { native::to_i32(a) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn assurance_from_i32(a: i32) -> f32 { native::from_i32(a) }

fn main() {
    let (a, b, c) = (black_box(1.25f32), black_box(0.5f32), black_box(-0.25f32));
    black_box(assurance_add(a,b)); black_box(assurance_sub(a,b));
    black_box(assurance_mul(a,b)); black_box(assurance_div(a,b));
    black_box(assurance_neg(a)); black_box(assurance_mul_add(a,b,c));
    black_box(assurance_lt(a,b)); black_box(assurance_le(a,b)); black_box(assurance_eq(a,b));
    black_box(assurance_to_i32(a)); black_box(assurance_from_i32(black_box(7)));
}
