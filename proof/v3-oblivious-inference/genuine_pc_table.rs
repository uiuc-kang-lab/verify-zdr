//! Generated from the enrolled ELF by check_genuine_schedule.py.
use vstd::prelude::*;
verus! {
pub const TOTAL:u64=4982;
pub open spec fn wipe_head(second:bool)->int {
    if second { 3129 } else { 1167 }
}
pub open spec fn wipe_pc(second:bool,phase:int)->u64 {
    if phase==0 { if second { 0xa799f0 } else { 0xa796a0 } } else
    if phase==1 { if second { 0xa799f8 } else { 0xa796a8 } } else
    if phase==2 { if second { 0xa79a00 } else { 0xa796b0 } } else
    if phase==3 { if second { 0xa79a08 } else { 0xa796b8 } } else
    if phase==4 { if second { 0xa79a10 } else { 0xa796c0 } } else
    if phase==5 { if second { 0xa79a14 } else { 0xa796c4 } } else
    if phase==6 { if second { 0xa79a1a } else { 0xa796cb } } else
    { 0 }
}
#[verifier::opaque]
spec fn block_0(j:int)->u64 { seq![
    0xa79270u64, 0xa79271u64, 0xa79273u64, 0xa79275u64, 0xa79277u64, 0xa79279u64, 0xa7927au64, 0xa79281u64,
    0xa79284u64, 0xa79286u64, 0xa79289u64, 0xa7928eu64, 0xa79293u64, 0xa7929bu64, 0xa792a0u64,
][j] }
#[verifier::opaque]
spec fn block_18(j:int)->u64 { seq![
    0xa792b5u64, 0xa792bdu64,
][j] }
#[verifier::opaque]
spec fn block_20(j:int)->u64 { seq![
    0xa79321u64, 0xa79325u64, 0xa7932cu64,
][j] }
#[verifier::opaque]
spec fn block_24(j:int)->u64 { seq![
    0xa79336u64, 0xa7933eu64, 0xa79343u64,
][j] }
#[verifier::opaque]
spec fn block_28(j:int)->u64 { seq![
    0xa7934eu64, 0xa79353u64,
][j] }
#[verifier::opaque]
spec fn block_30(j:int)->u64 { seq![
    0xa79373u64, 0xa79377u64, 0xa7937bu64, 0xa79383u64,
][j] }
#[verifier::opaque]
spec fn block_35(j:int)->u64 { seq![
    0xa7938du64, 0xa79395u64,
][j] }
#[verifier::opaque]
spec fn block_37(j:int)->u64 { seq![
    0xa793e5u64, 0xa793ecu64, 0xa793f3u64, 0xa793fau64, 0xa79401u64, 0xa79409u64, 0xa79411u64, 0xa79419u64,
    0xa79421u64, 0xa79429u64, 0xa79431u64, 0xa79439u64, 0xa79441u64, 0xa79449u64, 0xa79451u64, 0xa79459u64,
    0xa79461u64, 0xa79469u64, 0xa79471u64,
][j] }
#[verifier::opaque]
spec fn block_57(j:int)->u64 { seq![
    0xa7947bu64, 0xa7947eu64, 0xa79486u64, 0xa7948eu64, 0xa79496u64, 0xa7949bu64, 0xa794a0u64, 0xa794a5u64,
    0xa794aau64, 0xa794afu64, 0xa794bbu64, 0xa794c3u64, 0xa794c6u64, 0xa794cbu64, 0xa794ceu64,
][j] }
#[verifier::opaque]
spec fn block_73(j:int)->u64 { seq![
    0xa794d6u64, 0xa794deu64, 0xa794e6u64, 0xa794ebu64, 0xa794eeu64,
][j] }
#[verifier::opaque]
spec fn block_79(j:int)->u64 { seq![
    0xa794f7u64, 0xa794fbu64, 0xa79500u64, 0xa7950cu64, 0xa79518u64, 0xa79524u64, 0xa79528u64, 0xa7952fu64,
][j] }
#[verifier::opaque]
spec fn block_87(j:int)->u64 { seq![
    0xa79500u64, 0xa7950cu64, 0xa79518u64, 0xa79524u64, 0xa79528u64, 0xa7952fu64,
][j] }
#[verifier::opaque]
spec fn block_597(j:int)->u64 { seq![
    0xa79500u64, 0xa7950cu64, 0xa79518u64, 0xa79524u64, 0xa79528u64, 0xa7952fu64, 0xa79531u64, 0xa79533u64,
    0xa79540u64, 0xa79545u64, 0xa7954au64, 0xa7954fu64, 0xa79554u64, 0xa79558u64, 0xa7955eu64,
][j] }
#[verifier::opaque]
spec fn block_612(j:int)->u64 { seq![
    0xa79540u64, 0xa79545u64, 0xa7954au64, 0xa7954fu64, 0xa79554u64, 0xa79558u64, 0xa7955eu64,
][j] }
#[verifier::opaque]
spec fn block_836(j:int)->u64 { seq![
    0xa79540u64, 0xa79545u64, 0xa7954au64, 0xa7954fu64, 0xa79554u64, 0xa79558u64, 0xa7955eu64, 0xa79560u64,
    0xa79568u64,
][j] }
#[verifier::opaque]
spec fn block_845(j:int)->u64 { seq![
    0xa7e190u64, 0xa7e193u64, 0xa7e197u64, 0xa7e19bu64, 0xa7e19fu64, 0xa7e1a3u64, 0xa7e1a7u64, 0xa7e1abu64,
    0xa7e1afu64, 0xa7e1b3u64, 0xa7e1b7u64, 0xa7e1bbu64, 0xa7e1bfu64, 0xa7e1c3u64, 0xa7e1c7u64, 0xa7e1cbu64,
    0xa7e1cfu64, 0xa7e1d3u64, 0xa7e1d7u64, 0xa7e1dbu64, 0xa7e1dfu64, 0xa7e1e3u64, 0xa7e1e7u64, 0xa7e1ebu64,
    0xa7e1efu64, 0xa7e1f3u64, 0xa7e1f7u64, 0xa7e1fbu64, 0xa7e1ffu64, 0xa7e203u64, 0xa7e207u64, 0xa7e20bu64,
    0xa7e20fu64, 0xa7e213u64, 0xa7e217u64, 0xa7e21bu64, 0xa7e21fu64, 0xa7e223u64, 0xa7e227u64, 0xa7e22bu64,
    0xa7e22fu64, 0xa7e233u64, 0xa7e237u64, 0xa7e23bu64, 0xa7e23fu64, 0xa7e243u64, 0xa7e247u64, 0xa7e24bu64,
    0xa7e24fu64, 0xa7e253u64, 0xa7e257u64, 0xa7e25bu64, 0xa7e25fu64, 0xa7e263u64, 0xa7e267u64, 0xa7e26bu64,
    0xa7e26fu64, 0xa7e273u64, 0xa7e277u64, 0xa7e27bu64, 0xa7e27fu64, 0xa7e283u64, 0xa7e287u64, 0xa7e28bu64,
    0xa7e28fu64, 0xa7e293u64,
][j] }
#[verifier::opaque]
spec fn block_913(j:int)->u64 { seq![
    0xa79577u64, 0xa7957au64,
][j] }
#[verifier::opaque]
spec fn block_915(j:int)->u64 { seq![
    0xa795f2u64, 0xa795f8u64, 0xa795fbu64, 0xa795feu64,
][j] }
#[verifier::opaque]
spec fn block_919(j:int)->u64 { seq![
    0xa839b0u64, 0xa839b3u64, 0xa839b8u64, 0xa839bdu64, 0xa839c2u64, 0xa839c6u64, 0xa839cau64, 0xa839cfu64,
    0xa839d4u64, 0xa839d8u64, 0xa839ddu64, 0xa839e2u64, 0xa839e7u64, 0xa839ebu64, 0xa839efu64, 0xa839f3u64,
    0xa839f8u64, 0xa839fcu64, 0xa83a00u64, 0xa83a05u64, 0xa83a0au64, 0xa83a0fu64, 0xa83a14u64, 0xa83a18u64,
    0xa83a1cu64, 0xa83a21u64, 0xa83a26u64, 0xa83a2bu64, 0xa83a30u64, 0xa83a34u64, 0xa83a38u64, 0xa83a3du64,
    0xa83a42u64, 0xa83a4au64, 0xa83a52u64, 0xa83a56u64, 0xa83a5au64, 0xa83a62u64, 0xa83a6au64, 0xa83a72u64,
    0xa83a7au64, 0xa83a7eu64, 0xa83a82u64, 0xa83a8au64, 0xa83a92u64, 0xa83a9au64, 0xa83aa2u64, 0xa83aa6u64,
    0xa83aaau64, 0xa83ab2u64, 0xa83abau64, 0xa83ac2u64, 0xa83acau64, 0xa83aceu64, 0xa83ad2u64, 0xa83adau64,
    0xa83ae2u64, 0xa83aeau64, 0xa83af2u64, 0xa83af6u64, 0xa83afau64, 0xa83b02u64, 0xa83b0au64, 0xa83b12u64,
    0xa83b1au64, 0xa83b1eu64, 0xa83b22u64, 0xa83b2au64, 0xa83b32u64, 0xa83b3au64, 0xa83b42u64, 0xa83b46u64,
    0xa83b4au64, 0xa83b52u64, 0xa83b5au64, 0xa83b62u64, 0xa83b6au64, 0xa83b6eu64, 0xa83b72u64, 0xa83b7au64,
    0xa83b82u64, 0xa83b8au64, 0xa83b92u64, 0xa83b96u64, 0xa83b9au64, 0xa83ba2u64, 0xa83baau64, 0xa83bb2u64,
    0xa83bbau64, 0xa83bbeu64, 0xa83bc2u64, 0xa83bcau64, 0xa83bd2u64, 0xa83bdau64, 0xa83be2u64, 0xa83be6u64,
    0xa83beau64, 0xa83bf2u64, 0xa83bfau64, 0xa83c02u64, 0xa83c0au64, 0xa83c0eu64, 0xa83c12u64, 0xa83c1au64,
    0xa83c22u64, 0xa83c2au64, 0xa83c32u64, 0xa83c36u64, 0xa83c3au64, 0xa83c42u64, 0xa83c4au64, 0xa83c52u64,
    0xa83c5au64, 0xa83c5eu64, 0xa83c62u64, 0xa83c6au64, 0xa83c72u64, 0xa83c7au64, 0xa83c82u64, 0xa83c86u64,
    0xa83c8au64, 0xa83c92u64, 0xa83c9au64, 0xa83ca2u64, 0xa83caau64, 0xa83caeu64, 0xa83cb2u64, 0xa83cbau64,
    0xa83cc2u64, 0xa83ccau64, 0xa83cd2u64, 0xa83cd6u64, 0xa83cdau64, 0xa83ce2u64, 0xa83ceau64, 0xa83cf2u64,
    0xa83cfau64, 0xa83cfeu64, 0xa83d02u64, 0xa83d0au64, 0xa83d12u64, 0xa83d1au64, 0xa83d22u64, 0xa83d26u64,
    0xa83d2au64, 0xa83d32u64, 0xa83d3au64, 0xa83d42u64, 0xa83d4au64, 0xa83d4eu64, 0xa83d52u64, 0xa83d5au64,
    0xa83d62u64, 0xa83d6au64, 0xa83d72u64, 0xa83d76u64, 0xa83d7au64, 0xa83d82u64, 0xa83d8au64, 0xa83d92u64,
    0xa83d9au64, 0xa83d9eu64, 0xa83da2u64, 0xa83daau64, 0xa83db2u64, 0xa83dbau64, 0xa83dc2u64, 0xa83dc6u64,
    0xa83dcau64, 0xa83dd2u64, 0xa83ddau64, 0xa83de2u64, 0xa83deau64, 0xa83deeu64, 0xa83df2u64, 0xa83dfau64,
    0xa83e02u64, 0xa83e0au64, 0xa83e12u64, 0xa83e16u64, 0xa83e1au64, 0xa83e22u64, 0xa83e2au64, 0xa83e32u64,
    0xa83e3au64, 0xa83e3eu64, 0xa83e42u64, 0xa83e4au64, 0xa83e52u64, 0xa83e5au64, 0xa83e62u64, 0xa83e66u64,
    0xa83e6au64, 0xa83e72u64, 0xa83e7au64, 0xa83e82u64, 0xa83e8au64, 0xa83e8eu64, 0xa83e92u64, 0xa83e9au64,
    0xa83ea2u64, 0xa83eaau64, 0xa83eaeu64, 0xa83eb6u64, 0xa83ebeu64, 0xa83ec2u64, 0xa83ecau64, 0xa83ed2u64,
    0xa83ed6u64, 0xa83edeu64, 0xa83ee6u64, 0xa83eeau64, 0xa83ef2u64, 0xa83efau64, 0xa83efeu64, 0xa83f06u64,
    0xa83f0eu64, 0xa83f12u64, 0xa83f1au64, 0xa83f22u64, 0xa83f26u64, 0xa83f2eu64,
][j] }
#[verifier::opaque]
spec fn block_1141(j:int)->u64 { seq![
    0xa79603u64, 0xa79607u64, 0xa7960eu64, 0xa79616u64, 0xa7961bu64,
][j] }
#[verifier::opaque]
spec fn block_1147(j:int)->u64 { seq![
    0xa79624u64, 0xa7962cu64, 0xa79638u64, 0xa7963du64, 0xa79645u64, 0xa79648u64,
][j] }
#[verifier::opaque]
spec fn block_1154(j:int)->u64 { seq![
    0xa79650u64, 0xa79655u64, 0xa7965au64, 0xa7965eu64, 0xa79664u64, 0xa79669u64, 0xa79671u64, 0xa79676u64,
    0xa7967eu64, 0xa79683u64, 0xa7968bu64, 0xa79693u64, 0xa79695u64,
][j] }
#[verifier::opaque]
spec fn block_3008(j:int)->u64 { seq![
    0xa796cdu64, 0xa796d0u64, 0xa796d8u64,
][j] }
#[verifier::opaque]
spec fn block_3012(j:int)->u64 { seq![
    0xa796e2u64, 0xa796e5u64,
][j] }
#[verifier::opaque]
spec fn block_3014(j:int)->u64 { seq![
    0xa79831u64, 0xa79839u64, 0xa7983cu64, 0xa7983eu64, 0xa79841u64, 0xa79844u64, 0xa79848u64, 0xa7984au64,
    0xa7984du64, 0xa79850u64, 0xa79853u64, 0xa79856u64,
][j] }
#[verifier::opaque]
spec fn block_3026(j:int)->u64 { seq![
    0xa7984du64, 0xa79850u64, 0xa79853u64, 0xa79856u64, 0xa79858u64, 0xa7985cu64, 0xa7985eu64, 0xa79861u64,
    0xa79864u64, 0xa79868u64, 0xa7986cu64, 0xa79870u64, 0xa79874u64, 0xa79878u64, 0xa7987cu64, 0xa79880u64,
    0xa79884u64, 0xa79887u64,
][j] }
#[verifier::opaque]
spec fn block_3044(j:int)->u64 { seq![
    0xa79861u64, 0xa79864u64, 0xa79868u64, 0xa7986cu64, 0xa79870u64, 0xa79874u64, 0xa79878u64, 0xa7987cu64,
    0xa79880u64, 0xa79884u64, 0xa79887u64,
][j] }
#[verifier::opaque]
spec fn block_3055(j:int)->u64 { seq![
    0xa79861u64, 0xa79864u64, 0xa79868u64, 0xa7986cu64, 0xa79870u64, 0xa79874u64, 0xa79878u64, 0xa7987cu64,
    0xa79880u64, 0xa79884u64, 0xa79887u64, 0xa79889u64, 0xa79895u64, 0xa79898u64, 0xa7989eu64, 0xa798a1u64,
    0xa798a4u64, 0xa798a8u64,
][j] }
#[verifier::opaque]
spec fn block_3073(j:int)->u64 { seq![
    0xa79973u64, 0xa79976u64, 0xa7997au64, 0xa7997cu64, 0xa79981u64, 0xa79987u64, 0xa7998du64, 0xa79993u64,
    0xa79999u64, 0xa7999fu64, 0xa799a5u64, 0xa799abu64, 0xa799afu64, 0xa799b2u64,
][j] }
#[verifier::opaque]
spec fn block_3087(j:int)->u64 { seq![
    0xa7997cu64, 0xa79981u64, 0xa79987u64, 0xa7998du64, 0xa79993u64, 0xa79999u64, 0xa7999fu64, 0xa799a5u64,
    0xa799abu64, 0xa799afu64, 0xa799b2u64,
][j] }
#[verifier::opaque]
spec fn block_3098(j:int)->u64 { seq![
    0xa7997cu64, 0xa79981u64, 0xa79987u64, 0xa7998du64, 0xa79993u64, 0xa79999u64, 0xa7999fu64, 0xa799a5u64,
    0xa799abu64, 0xa799afu64, 0xa799b2u64, 0xa799b4u64, 0xa799b7u64, 0xa799b9u64, 0xa799bcu64, 0xa799beu64,
    0xa799c2u64, 0xa799c5u64, 0xa799c8u64,
][j] }
#[verifier::opaque]
spec fn block_3117(j:int)->u64 { seq![
    0xa799beu64, 0xa799c2u64, 0xa799c5u64, 0xa799c8u64, 0xa799cau64, 0xa799cfu64, 0xa799d2u64,
][j] }
#[verifier::opaque]
spec fn block_3127(j:int)->u64 { seq![
    0xa799e5u64, 0xa799e7u64,
][j] }
#[verifier::opaque]
spec fn block_4970(j:int)->u64 { seq![
    0xa79a1cu64, 0xa79a1fu64,
][j] }
#[verifier::opaque]
spec fn block_4972(j:int)->u64 { seq![
    0xa79815u64, 0xa7981cu64, 0xa7981fu64, 0xa79826u64, 0xa79827u64, 0xa79829u64, 0xa7982bu64, 0xa7982du64,
    0xa7982fu64, 0xa79830u64,
][j] }
spec fn bounded(pc:u64,lo:u64,hi:u64)->u64 { if lo<=pc<=hi {pc} else {0} }
pub closed spec fn pc(i:int)->u64 {
    if 0<=i<15 { bounded(block_0((i-0)%15),0xa79270,0xa792a0) } else
    if 15<=i<16 { 0xa792a2u64 } else
    if 16<=i<17 { 0xa792a8u64 } else
    if 17<=i<18 { 0xa792b0u64 } else
    if 18<=i<20 { bounded(block_18((i-18)%2),0xa792b5,0xa792bd) } else
    if 20<=i<23 { bounded(block_20((i-20)%3),0xa79321,0xa7932c) } else
    if 23<=i<24 { 0xa79330u64 } else
    if 24<=i<27 { bounded(block_24((i-24)%3),0xa79336,0xa79343) } else
    if 27<=i<28 { 0xa79348u64 } else
    if 28<=i<30 { bounded(block_28((i-28)%2),0xa7934e,0xa79353) } else
    if 30<=i<34 { bounded(block_30((i-30)%4),0xa79373,0xa79383) } else
    if 34<=i<35 { 0xa79388u64 } else
    if 35<=i<37 { bounded(block_35((i-35)%2),0xa7938d,0xa79395) } else
    if 37<=i<56 { bounded(block_37((i-37)%19),0xa793e5,0xa79471) } else
    if 56<=i<57 { 0xa79475u64 } else
    if 57<=i<72 { bounded(block_57((i-57)%15),0xa7947b,0xa794ce) } else
    if 72<=i<73 { 0xa794d0u64 } else
    if 73<=i<78 { bounded(block_73((i-73)%5),0xa794d6,0xa794ee) } else
    if 78<=i<79 { 0xa794f1u64 } else
    if 79<=i<87 { bounded(block_79((i-79)%8),0xa794f7,0xa7952f) } else
    if 87<=i<597 { bounded(block_87((i-87)%6),0xa79500,0xa7952f) } else
    if 597<=i<612 { bounded(block_597((i-597)%15),0xa79500,0xa7955e) } else
    if 612<=i<836 { bounded(block_612((i-612)%7),0xa79540,0xa7955e) } else
    if 836<=i<845 { bounded(block_836((i-836)%9),0xa79540,0xa79568) } else
    if 845<=i<911 { bounded(block_845((i-845)%66),0xa7e190,0xa7e293) } else
    if 911<=i<912 { 0xa7956du64 } else
    if 912<=i<913 { 0xa79572u64 } else
    if 913<=i<915 { bounded(block_913((i-913)%2),0xa79577,0xa7957a) } else
    if 915<=i<919 { bounded(block_915((i-915)%4),0xa795f2,0xa795fe) } else
    if 919<=i<1141 { bounded(block_919((i-919)%222),0xa839b0,0xa83f2e) } else
    if 1141<=i<1146 { bounded(block_1141((i-1141)%5),0xa79603,0xa7961b) } else
    if 1146<=i<1147 { 0xa7961eu64 } else
    if 1147<=i<1153 { bounded(block_1147((i-1147)%6),0xa79624,0xa79648) } else
    if 1153<=i<1154 { 0xa7964bu64 } else
    if 1154<=i<1167 { bounded(block_1154((i-1154)%13),0xa79650,0xa79695) } else
    if 1167<=i<3008 { wipe_pc(false,(i-1167)%7) } else
    if 3008<=i<3011 { bounded(block_3008((i-3008)%3),0xa796cd,0xa796d8) } else
    if 3011<=i<3012 { 0xa796ddu64 } else
    if 3012<=i<3014 { bounded(block_3012((i-3012)%2),0xa796e2,0xa796e5) } else
    if 3014<=i<3026 { bounded(block_3014((i-3014)%12),0xa79831,0xa79856) } else
    if 3026<=i<3044 { bounded(block_3026((i-3026)%18),0xa7984d,0xa79887) } else
    if 3044<=i<3055 { bounded(block_3044((i-3044)%11),0xa79861,0xa79887) } else
    if 3055<=i<3073 { bounded(block_3055((i-3055)%18),0xa79861,0xa798a8) } else
    if 3073<=i<3087 { bounded(block_3073((i-3073)%14),0xa79973,0xa799b2) } else
    if 3087<=i<3098 { bounded(block_3087((i-3087)%11),0xa7997c,0xa799b2) } else
    if 3098<=i<3117 { bounded(block_3098((i-3098)%19),0xa7997c,0xa799c8) } else
    if 3117<=i<3124 { bounded(block_3117((i-3117)%7),0xa799be,0xa799d2) } else
    if 3124<=i<3125 { 0xa799d5u64 } else
    if 3125<=i<3126 { 0xa799dbu64 } else
    if 3126<=i<3127 { 0xa799dfu64 } else
    if 3127<=i<3129 { bounded(block_3127((i-3127)%2),0xa799e5,0xa799e7) } else
    if 3129<=i<4970 { wipe_pc(true,(i-3129)%7) } else
    if 4970<=i<4972 { bounded(block_4970((i-4970)%2),0xa79a1c,0xa79a1f) } else
    if 4972<=i<4982 { bounded(block_4972((i-4972)%10),0xa79815,0xa79830) } else
    { 0 }
}
pub open spec fn after_call(site:u64)->Option<nat> {
    if site==0xa792a2 { Some(16) } else
    if site==0xa792b0 { Some(18) } else
    if site==0xa79330 { Some(24) } else
    if site==0xa79348 { Some(28) } else
    if site==0xa79388 { Some(35) } else
    if site==0xa79475 { Some(57) } else
    if site==0xa794d0 { Some(73) } else
    if site==0xa794f1 { Some(79) } else
    if site==0xa79572 { Some(913) } else
    if site==0xa7961e { Some(1147) } else
    if site==0xa7964b { Some(1154) } else
    if site==0xa796dd { Some(3012) } else
    if site==0xa799d5 { Some(3125) } else
    if site==0xa799df { Some(3127) } else
    { None }
}
pub proof fn locate(i:int,site:u64)
    requires 0<=i<TOTAL,after_call(site).is_some(),
    ensures (pc(i)==site)==(i+1==after_call(site).unwrap()),
{}
pub proof fn locate_wipe(i:int,second:bool,phase:int)
    requires 0<=i<TOTAL,0<=phase<7,
    ensures (pc(i)==wipe_pc(second,phase))==({
        let d=i-wipe_head(second); 0<=d<1841 && d%7==phase
    }),
{}
}
