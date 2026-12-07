//! Range and occupancy of an accepted token prefix, for the enrolled tables.
use confined_inference::{qwen3::VOCAB,tokenizer::{self as tok,verified_bpe as bpe,
    verified_core::{word,word_value,pair_search,single_search},verified_encode as enc,
    verified_normalization as norm,verified_pieces::piece_model,
    verified_tables::{BYTE_TOKENS,MERGES,DECOMPOSITIONS}},v3_prompt};
use vstd::{prelude::*,utf8};

verus! {
pub open spec fn column(data:Seq<u8>,stride:int,col:int,lo:u32,hi:u32)->bool {
    forall|i:int| 0<=i<(data.len() as int)/(4*stride) ==>
        lo<=#[trigger] word_value(data,i*stride+col)<hi
}

fn check_column(data:&[u8],stride:usize,col:usize,lo:u32,hi:u32)->(valid:bool)
    requires 1<=stride<=6,col<stride,
    ensures valid==column(data@,stride as int,col as int,lo,hi),
{
    let mut i=0;
    while i<data.len()/(4*stride)
        invariant 1<=stride<=6,col<stride,i<=(data.len() as int)/(4*stride),
            forall|j:int| 0<=j<i ==> lo<=#[trigger] word_value(data@,j*stride+col)<hi,
        decreases (data.len() as int)/(4*stride)-i,
    {
        assert(i*stride+col<data.len()/4) by(nonlinear_arith)
            requires 1<=stride<=6,col<stride,i<(data.len() as int)/(4*stride);
        let v=word(data,i*stride+col);
        if v<lo || v>=hi { return false; }
        i+=1;
    }
    true
}

// Output IDs come from byte tokens, merge destinations, or the bounded added-token search.
// Every decomposition used by normalization must emit at least one scalar.
pub open spec fn tables()->bool {
    column(BYTE_TOKENS@,1,0,0,VOCAB as u32) &&
    column(MERGES@,4,3,0,VOCAB as u32) &&
    column(DECOMPOSITIONS@,6,1,1,5)
}

pub fn check_tables()->(ok:bool)
    ensures ok==tables(),
{
    check_column(BYTE_TOKENS,1,0,0,VOCAB as u32) && check_column(MERGES,4,3,0,VOCAB as u32)
        && check_column(DECOMPOSITIONS,6,1,1,5)
}

proof fn merge_index(x:u32,y:u32,l:int,h:int)
    requires 0<=l<=h,
    ensures pair_search(MERGES@,4,x,y,l,h) matches Some(k) ==> k%4==0 && l<=k/4<h,
    decreases h-l,
{
    reveal(pair_search);
    if l<h {
        let m=l+(h-l)/2;
        merge_index(x,y,l,m);
        merge_index(x,y,m+1,h);
    }
}

proof fn best_id(xs:Seq<u32>,n:nat)
    requires tables(),
    ensures bpe::best(xs,n) matches Some(m) ==> m.token<VOCAB,
    decreases n,
{
    reveal(bpe::best);
    if n>0 {
        best_id(xs,(n-1) as nat);
        let i=n as int-1;
        merge_index(xs[i],xs[i+1],0,MERGES@.len() as int/16);
        if let Some(k)=pair_search(MERGES@,4,xs[i],xs[i+1],0,MERGES@.len() as int/16) {
            assert(word_value(MERGES@,(k/4)*4+3)<VOCAB);
        }
    }
}

pub open spec fn ids(xs:Seq<u32>)->bool {
    forall|i:int| 0<=i<xs.len() ==> #[trigger] xs[i]<VOCAB
}

proof fn reduced(xs:Seq<u32>)
    requires tables(),ids(xs),
    ensures ids(bpe::reduced(xs)),(bpe::reduced(xs).len()>0)==(xs.len()>0),
    decreases xs.len(),
{
    reveal(bpe::reduced);
    if xs.len()>1 {
        let n=(xs.len()-1) as nat;
        best_id(xs,n);
        if let Some(m)=bpe::best(xs,n) {
            if 0<=m.at && m.at+2<=xs.len() {
                let next=bpe::merged(xs,m.at,m.token);
                assert forall|i:int| 0<=i<next.len() implies #[trigger] next[i]<VOCAB by {
                    if i<m.at {assert(next[i]==xs[i]);}
                    else if i>m.at {assert(next[i]==xs[i+1]);}
                }
                reduced(next);
            }
        }
    }
}

proof fn append(a:Seq<u32>,b:Seq<u32>)
    requires ids(a),ids(b),
    ensures ids(a+b),
{
    assert forall|i:int| 0<=i<(a+b).len() implies #[trigger] (a+b)[i]<VOCAB by {
        if i<a.len() {assert((a+b)[i]==a[i]);} else {assert((a+b)[i]==b[i-a.len()]);}
    }
}

proof fn plain(bytes:Seq<u8>,s:nat,o:nat)
    requires tables(),
    ensures enc::plain_tokens(bytes,s,o) matches Ok(xs) ==> ids(xs) && (xs.len()>0)==(bytes.len()>0),
    decreases bytes.len(),
{
    enc::plain_tokens_equation(bytes,s,o);
    let n=piece_model(bytes);
    if 0<n<=bytes.len() {
        let part=bytes.take(n as int);
        let init=bpe::initial(part);
        assert forall|i:int| 0<=i<init.len() implies #[trigger] init[i]<VOCAB by {
            assert(word_value(BYTE_TOKENS@,part[i] as int*1+0)<VOCAB);
        }
        reduced(init);
        let prefix=bpe::reduced(init);
        if prefix.len()<=o {
            let cap=(o-prefix.len()) as nat;
            plain(bytes.skip(n as int),s,cap);
            if let Ok(rest)=enc::plain_tokens(bytes.skip(n as int),s,cap) {append(prefix,rest);}
        }
    }
}

proof fn added_id(bytes:Seq<u8>,start:u32)
    ensures enc::added_search(bytes,start) matches Some((id,n)) ==> id<tok::VOCABULARY,
    decreases tok::VOCABULARY-start,
{
    reveal(enc::added_search);
    if start<tok::VOCABULARY {added_id(bytes,(start+1) as u32);}
}

proof fn tokens(bytes:Seq<u8>,s:nat,o:nat)
    requires tables(),
    ensures enc::encode_tokens(bytes,s,o) matches Ok(xs) ==> ids(xs) && (xs.len()>0)==(bytes.len()>0),
    decreases bytes.len(),
{
    enc::encode_tokens_equation(bytes,s,o);
    if bytes.len()>0 {
        match enc::added_model(bytes) {
            Some((id,n)) if 0<n<=bytes.len() && o>0=>{
                added_id(bytes,tok::BASE_VOCABULARY);
                tokens(bytes.skip(n as int),s,(o-1) as nat);
                if let Ok(rest)=enc::encode_tokens(bytes.skip(n as int),s,(o-1) as nat) {append(seq![id],rest);}
            },
            None=>{
                let n=enc::next_added(bytes,1);
                if 0<n<=bytes.len() {
                    plain(bytes.take(n),s,o);
                    if let Ok(prefix)=enc::plain_tokens(bytes.take(n),s,o) {
                        if prefix.len()<=o {
                            let cap=(o-prefix.len()) as nat;
                            tokens(bytes.skip(n),s,cap);
                            if let Ok(rest)=enc::encode_tokens(bytes.skip(n),s,cap) {append(prefix,rest);}
                        }
                    }
                }
            },
            _=>{},
        }
    }
}
}

verus! {
proof fn decomposition_index(cp:u32,l:int,h:int)
    requires 0<=l<=h,
    ensures single_search(DECOMPOSITIONS@,6,cp,l,h) matches Some(k) ==> k%6==0 && l<=k/6<h && word_value(DECOMPOSITIONS@,k)==cp,
    decreases h-l,
{
    reveal(single_search);
    if l<h {
        let m=l+(h-l)/2;
        decomposition_index(cp,l,m);
        decomposition_index(cp,m+1,h);
    }
}

proof fn insertion_index(xs:Seq<u32>,cp:u32,n:int)
    requires 0<=n<=xs.len(),
    ensures 0<=norm::insertion_at(xs,cp,n)<=n,
    decreases n,
{
    reveal(norm::insertion_at);
    if n>0 { insertion_index(xs,cp,n-1); }
}

proof fn inserted(xs:Seq<u32>,parts:Seq<u32>,n:nat)
    requires n<=parts.len(),
    ensures norm::insert_many(xs,parts,n).len()==xs.len()+n,
    decreases n,
{
    reveal(norm::insert_many);
    if n>0 {
        let i=(n-1) as nat;
        inserted(xs,parts,i);
        let prev=norm::insert_many(xs,parts,i);
        insertion_index(prev,parts[i as int],prev.len() as int);
        assert(norm::insert_many(xs,parts,n)==norm::insert_value(prev,parts[i as int]));
    }
}

// A nonempty chat template stays nonempty through decomposition, composition,
// and UTF-8 re-encoding on every successful normalization path.
proof fn decomposed(text:Seq<char>,xs:Seq<u32>,cap:nat)
    requires tables(),xs.len()+text.len()>0,
    ensures norm::decompose_from(text,xs,cap) matches Ok(result) ==> result.len()>0,
    decreases text.len(),
{
    reveal(norm::decompose_from);
    if text.len()>0 {
        let cp=text[0] as u32;
        decomposition_index(cp,0,DECOMPOSITIONS@.len() as int/24);
        if let Some(k)=single_search(DECOMPOSITIONS@,6,cp,0,DECOMPOSITIONS@.len() as int/24) {
            assert(word_value(DECOMPOSITIONS@,(k/6)*6+1)>=1);
        }
        if let Ok(parts)=norm::decomposition_value(cp) {
            inserted(xs,parts,parts.len());
            decomposed(text.drop_first(),norm::insert_many(xs,parts,parts.len()),cap);
        }
    }
}

proof fn composed(input:Seq<u32>,i:int,xs:Seq<u32>,starter:Option<int>,prev:u32)
    requires 0<=i<=input.len(),xs.len()>0 || (i<input.len() && starter.is_none()),
        starter matches Some(j) ==> 0<=j<xs.len(),
    ensures norm::compose_from(input,i,xs,starter,prev).len()>0,
    decreases input.len()-i,
{
    reveal(norm::compose_from);
    if i<input.len() {
        let next=norm::compose_step(xs,input[i],starter,prev);
        composed(input,i+1,next.0,next.1,next.2);
    }
}

proof fn encoded(input:Seq<u32>,i:int,bytes:Seq<u8>,cap:nat)
    requires 0<=i<=input.len(),i<input.len() || bytes.len()>0,
    ensures norm::encode_from(input,i,bytes,cap) matches Ok(result) ==> result.len()>0,
    decreases input.len()-i,
{
    reveal(norm::encode_from);
    if i<input.len() && utf8::is_scalar(input[i]) {
        encoded(input,i+1,bytes+utf8::encode_scalar(input[i]),cap);
    }
}

pub proof fn accepted(user:Seq<u8>,result:Seq<u32>)
    requires tables(),v3_prompt::prepared_model(user)==Ok(result),
    ensures ids(result),result.len()>0,
{
    let text=tok::format_bytes(None,user);
    let cap=v3_prompt::PREFILL_SLOTS as nat;
    let chars=utf8::decode_utf8(text);
    utf8::decode_utf8_encode_utf8(text);
    assert(chars.len()>0);
    decomposed(chars,Seq::empty(),cap);
    let input=norm::decompose_from(chars,Seq::empty(),cap).unwrap();
    composed(input,0,Seq::empty(),None,0);
    encoded(norm::compose_model(input),0,Seq::empty(),cap);
    tokens(norm::normalize_model(text,cap,cap).unwrap(),cap,cap);
}
}

use confined_inference::tokenizer::verified_pieces as pieces;
verus! {
proof fn scan_range(chars:Seq<char>, start:int, kind:u8)
    requires 0 <= start <= chars.len(),
    ensures start <= pieces::scan_end(chars,start,kind) <= chars.len(),
    decreases chars.len()-start,
{
    reveal(pieces::scan_end);
    if start < chars.len() { scan_range(chars,start+1,kind); }
}

// For plain text the pretokenizer always consumes at least one whole scalar.
proof fn piece_progress(bytes:Seq<u8>)
    requires utf8::valid_utf8(bytes), bytes.len()>0,
    ensures 0 < piece_model(bytes) <= bytes.len(),
            utf8::is_char_boundary(bytes,piece_model(bytes) as int),
{
    let c=utf8::decode_utf8(bytes);
    utf8::decode_utf8_encode_utf8(bytes);
    assert(c.len()>0);
    let n=pieces::contraction(c);
    if n!=0 { pieces::prefix_properties(c,n); }
    else {
        let f=c[0];
        let start=if !pieces::newline(f) && !pieces::letter(f) && !pieces::number(f) {1int} else {0int};
        scan_range(c,start,0);
        let letters=pieces::scan_end(c,start,0);
        if letters>start { pieces::prefix_properties(c,letters); }
        else if pieces::number(f) { pieces::prefix_properties(c,1); }
        else {
            let pos=if f==' ' {1int} else {0int};
            scan_range(c,pos,1);
            let punct=pieces::scan_end(c,pos,1);
            if punct>pos {
                scan_range(c,punct,2);
                pieces::prefix_properties(c,pieces::scan_end(c,punct,2));
            } else {
                scan_range(c,0,3);
                let spaces=pieces::scan_end(c,0,3);
                pieces::last_newline_properties(c,0,spaces);
                if pieces::last_newline(c,0,spaces)==0 {
                    let count=if spaces==0 {1int} else if spaces<c.len() && spaces>1 {spaces-1} else {spaces};
                    pieces::prefix_properties(c,count);
                }
            }
        }
    }
}

proof fn merge_length(xs:Seq<u32>)
    ensures bpe::reduced(xs).len()<=xs.len(),
    decreases xs.len(),
{
    reveal(bpe::reduced);
    if xs.len()>1 {
        if let Some(m)=bpe::best(xs,(xs.len()-1) as nat) {
            if 0<=m.at && m.at+2<=xs.len() { merge_length(bpe::merged(xs,m.at,m.token)); }
        }
    }
}

proof fn plain_total(bytes:Seq<u8>, scratch:nat, output:nat)
    requires utf8::valid_utf8(bytes), bytes.len()<=scratch, bytes.len()<=output,
    ensures enc::plain_tokens(bytes,scratch,output) matches Ok(xs) && xs.len()<=bytes.len(),
    decreases bytes.len(),
{
    enc::plain_tokens_equation(bytes,scratch,output);
    if bytes.len()>0 {
        piece_progress(bytes);
        let n=piece_model(bytes) as int;
        utf8::valid_utf8_split(bytes,n);
        let initial=bpe::initial(bytes.take(n));
        merge_length(initial);
        let used=bpe::reduced(initial).len();
        plain_total(bytes.skip(n),scratch,(output-used) as nat);
    }
}

proof fn added_progress(bytes:Seq<u8>, id:u32)
    ensures enc::added_search(bytes,id) matches Some((_,n)) ==>
        0<n<=bytes.len() && utf8::is_char_boundary(bytes,n as int),
    decreases tok::VOCABULARY-id,
{
    reveal(enc::added_search);
    if id<tok::VOCABULARY { added_progress(bytes,(id+1) as u32); }
}

proof fn next_progress(bytes:Seq<u8>, at:int)
    requires utf8::valid_utf8(bytes), 0<at<=bytes.len(),
    ensures at<=enc::next_added(bytes,at)<=bytes.len(),
            utf8::is_char_boundary(bytes,enc::next_added(bytes,at)),
    decreases bytes.len()-at,
{
    reveal(enc::next_added);
    if at==bytes.len() { utf8::is_char_boundary_start_end_of_seq(bytes); }
    else { next_progress(bytes,at+1); }
}

pub proof fn normalized_tokens_total(bytes:Seq<u8>, scratch:nat, output:nat)
    requires utf8::valid_utf8(bytes), bytes.len()<=scratch, bytes.len()<=output,
    ensures enc::encode_tokens(bytes,scratch,output) matches Ok(xs) && xs.len()<=bytes.len(),
    decreases bytes.len(),
{
    enc::encode_tokens_equation(bytes,scratch,output);
    if bytes.len()>0 {
        match enc::added_model(bytes) {
            Some((_,n))=>{
                added_progress(bytes,tok::BASE_VOCABULARY);
                utf8::valid_utf8_split(bytes,n as int);
                normalized_tokens_total(bytes.skip(n as int),scratch,(output-1) as nat);
            },
            None=>{
                next_progress(bytes,1);
                let n=enc::next_added(bytes,1);
                utf8::valid_utf8_split(bytes,n);
                plain_total(bytes.take(n),scratch,output);
                let used=enc::plain_tokens(bytes.take(n),scratch,output).unwrap().len();
                normalized_tokens_total(bytes.skip(n),scratch,(output-used) as nat);
            }
        }
    }
}

proof fn normalized_output(chars:Seq<u32>, i:int, bytes:Seq<u8>, cap:nat)
    requires 0<=i<=chars.len(), utf8::valid_utf8(bytes), bytes.len()<=cap,
    ensures norm::encode_from(chars,i,bytes,cap) matches Ok(out) ==>
        utf8::valid_utf8(out) && out.len()<=cap,
    decreases chars.len()-i,
{
    reveal(norm::encode_from);
    if i<chars.len() && utf8::is_scalar(chars[i]) {
        let encoded=utf8::encode_scalar(chars[i]);
        if bytes.len()+encoded.len()<=cap {
            let c=chars[i] as char;
            assert(c as u32==chars[i]);
            utf8::encode_utf8_valid_utf8(seq![c]);
            utf8::encode_utf8_push(Seq::empty(),c);
            assert(Seq::empty().push(c) =~= seq![c]);
            assert(utf8::encode_utf8(seq![c]) =~= encoded);
            utf8::valid_utf8_concat(bytes,encoded);
            normalized_output(chars,i+1,bytes+encoded,cap);
        }
    }
}

pub proof fn encode_after_normalization(text:Seq<u8>, scratch:nat, output:nat, cap:nat)
    requires cap<=scratch, cap<=output,
    ensures enc::encode_model(text,output,scratch,cap).is_ok()
                == norm::normalize_model(text,scratch,cap).is_ok(),
            enc::encode_model(text,output,scratch,cap) matches Ok(xs) ==> xs.len()<=cap,
{
    if let Ok(bytes)=norm::normalize_model(text,scratch,cap) {
        let chars=norm::decompose_from(utf8::decode_utf8(text),Seq::empty(),scratch).unwrap();
        normalized_output(norm::compose_model(chars),0,Seq::empty(),cap);
        normalized_tokens_total(bytes,scratch,output);
    }
}
}

use confined_inference::tokenizer::verified_tables::COMPOSITIONS;
verus! {
fn scalar_width(cp:u32)->(n:u32)
    ensures n<=4, (n>0)==utf8::is_scalar(cp),
            n>0 ==> n==utf8::encode_scalar(cp).len(),
{
    if cp<=0x7f {1} else if cp<=0x7ff {2}
    else if cp<=0xffff && !(0xd800<=cp && cp<=0xdfff) {3}
    else if 0xffff<cp && cp<=0x10ffff {4} else {0}
}

pub open spec fn fits_merge(a:u32,b:u32,c:u32)->bool {
    utf8::is_scalar(a) && utf8::is_scalar(b) && utf8::is_scalar(c) &&
    utf8::encode_scalar(c).len()<=utf8::encode_scalar(a).len()+utf8::encode_scalar(b).len()
}

pub open spec fn composition_rows()->bool {
    let d=COMPOSITIONS@;
    forall|i:int| 0<=i<d.len() as int/12 ==> fits_merge(
        #[trigger] word_value(d,3*i),word_value(d,3*i+1),word_value(d,3*i+2))
}

pub fn check_compositions()->(ok:bool)
    ensures ok==composition_rows(),
{
    let d=COMPOSITIONS;
    let mut i=0;
    while i<d.len()/12
        invariant d@==COMPOSITIONS@, i<=d.len()/12,
            forall|j:int| 0<=j<i ==> fits_merge(#[trigger] word_value(d@,3*j),
                word_value(d@,3*j+1),word_value(d@,3*j+2)),
        decreases d.len()/12-i,
    {
        let a=scalar_width(word(d,3*i));
        let b=scalar_width(word(d,3*i+1));
        let c=scalar_width(word(d,3*i+2));
        if a==0 || b==0 || c==0 || c>a+b {
            assert(!fits_merge(word_value(d@,3*i as int),word_value(d@,3*i as int+1),
                word_value(d@,3*i as int+2)));
            return false;
        }
        i+=1;
    }
    true
}

proof fn matching_row(a:u32,b:u32,l:int,h:int)
    requires 0<=l<=h,
    ensures pair_search(COMPOSITIONS@,3,a,b,l,h) matches Some(k) ==>
        l<=k/3<h && k==3*(k/3) && word_value(COMPOSITIONS@,k)==a &&
        word_value(COMPOSITIONS@,k+1)==b,
    decreases h-l,
{
    reveal(pair_search);
    if l<h {
        let m=l+(h-l)/2;
        matching_row(a,b,l,m);
        matching_row(a,b,m+1,h);
    }
}

proof fn merge_width(a:u32,b:u32)
    requires composition_rows(),
    ensures norm::compose_value(a,b) matches Some(c) ==> fits_merge(a,b,c),
{
    matching_row(a,b,0,COMPOSITIONS@.len() as int/12);
    if let Some(k)=pair_search(COMPOSITIONS@,3,a,b,0,COMPOSITIONS@.len() as int/12) {
        assert(fits_merge(word_value(COMPOSITIONS@,3*(k/3)),word_value(COMPOSITIONS@,k+1),
            word_value(COMPOSITIONS@,k+2)));
    }
}

pub open spec fn scalars(xs:Seq<u32>)->bool {
    forall|j:int| 0<=j<xs.len() ==> utf8::is_scalar(#[trigger] xs[j])
}

pub open spec fn weight(xs:Seq<u32>)->nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {utf8::encode_scalar(xs[0]).len()+weight(xs.drop_first())}
}

proof fn push_weight(xs:Seq<u32>,c:u32)
    ensures weight(xs.push(c))==weight(xs)+utf8::encode_scalar(c).len(),
    decreases xs.len(),
{
    reveal_with_fuel(weight,2);
    if xs.len()>0 {
        assert(xs.push(c).drop_first() =~= xs.drop_first().push(c));
        push_weight(xs.drop_first(),c);
    }
}

proof fn update_weight(xs:Seq<u32>,i:int,c:u32)
    requires 0<=i<xs.len(),
    ensures weight(xs.update(i,c))+utf8::encode_scalar(xs[i]).len()==
        weight(xs)+utf8::encode_scalar(c).len(),
    decreases xs.len(),
{
    if i==0 { assert(xs.update(i,c).drop_first() =~= xs.drop_first()); }
    else {
        assert(xs.update(i,c).drop_first() =~= xs.drop_first().update(i-1,c));
        update_weight(xs.drop_first(),i-1,c);
    }
}

proof fn composed_weight(input:Seq<u32>,i:int,xs:Seq<u32>,starter:Option<int>,previous:u32)
    requires composition_rows(),scalars(input),scalars(xs),0<=i<=input.len(),
        starter matches Some(k) ==> 0<=k<xs.len(),
    ensures scalars(norm::compose_from(input,i,xs,starter,previous)),
        weight(norm::compose_from(input,i,xs,starter,previous))<=weight(xs)+weight(input.skip(i)),
    decreases input.len()-i,
{
    reveal(norm::compose_from);
    if i<input.len() {
        let cp=input[i];
        let next=norm::compose_step(xs,cp,starter,previous);
        push_weight(xs,cp);
        if let Some(k)=starter {
            merge_width(xs[k],cp);
            if let Some(c)=norm::compose_value(xs[k],cp) {update_weight(xs,k,c);}
        }
        assert(input.skip(i).drop_first() =~= input.skip(i+1));
        composed_weight(input,i+1,next.0,next.1,next.2);
    }
}

proof fn encode_within_budget(input:Seq<u32>,i:int,bytes:Seq<u8>,cap:nat)
    requires scalars(input),0<=i<=input.len(),bytes.len()+weight(input.skip(i))<=cap,
    ensures norm::encode_from(input,i,bytes,cap).is_ok(),
    decreases input.len()-i,
{
    reveal(norm::encode_from);
    if i<input.len() {
        assert(input.skip(i).drop_first() =~= input.skip(i+1));
        encode_within_budget(input,i+1,bytes+utf8::encode_scalar(input[i]),cap);
    }
}

pub proof fn composition_fits(input:Seq<u32>,cap:nat)
    requires composition_rows(),scalars(input),weight(input)<=cap,
    ensures norm::encode_from(norm::compose_model(input),0,Seq::empty(),cap).is_ok(),
{
    assert(input.skip(0) =~= input);
    composed_weight(input,0,Seq::empty(),None,0);
    let result=norm::compose_model(input);
    assert(result.skip(0) =~= result);
    encode_within_budget(result,0,Seq::empty(),cap);
}

pub proof fn encode_after_decomposition(text:Seq<u8>,parts:Seq<u32>,cap:nat)
    requires composition_rows(),utf8::valid_utf8(text),
        norm::decompose_from(utf8::decode_utf8(text),Seq::empty(),cap)==Ok(parts),
        scalars(parts),weight(parts)<=cap,
    ensures enc::encode_model(text,cap,cap,cap) matches Ok(xs) && xs.len()<=cap,
{
    composition_fits(parts,cap);
    encode_after_normalization(text,cap,cap,cap);
}
}

verus! {
pub open spec fn allowance(cp:u32,ascii_cost:nat)->nat {
    if cp<128 {ascii_cost} else {3*utf8::encode_scalar(cp).len()}
}

pub open spec fn row_parts(data:Seq<u8>,i:int)->Seq<u32> {
    Seq::new(word_value(data,6*i+1) as nat, |j:int| word_value(data,6*i+2+j))
}

pub open spec fn good_row(data:Seq<u8>,i:int)->bool {
    let cp=word_value(data,6*i);
    let parts=row_parts(data,i);
    utf8::is_scalar(cp) && 1<=parts.len()<=4 && scalars(parts) && weight(parts)<=allowance(cp,1) && 2*parts.len()<=allowance(cp,2)
}

pub open spec fn decomposition_rows()->bool {
    forall|i:int| 0<=i<DECOMPOSITIONS@.len() as int/24 ==> #[trigger] good_row(DECOMPOSITIONS@,i)
}

fn check_row(data:&[u8],i:usize)->(ok:bool)
    requires i<data.len()/24,
    ensures ok==good_row(data@,i as int),
{
    let cp=word(data,6*i);
    let n=word(data,6*i+1);
    let w=scalar_width(cp);
    if w==0 || n==0 || n>4 {return false;}
    let ghost parts=row_parts(data@,i as int);
    let mut j=0usize;
    let mut total=0u32;
    while j<n as usize
        invariant j<=n<=4, i<data.len()/24, parts.len()==n,
            parts==row_parts(data@,i as int), total<=4*j,
            scalars(parts.take(j as int)), total==weight(parts.take(j as int)),
        decreases n-j,
    {
        let value=word(data,6*i+2+j);
        assert(value==parts[j as int]);
        let width=scalar_width(value);
        if width==0 {assert(!scalars(parts)); return false;}
        proof {
            assert(parts.take(j as int+1) =~= parts.take(j as int).push(value));
            push_weight(parts.take(j as int),value);
        }
        total+=width;
        j+=1;
    }
    assert(parts.take(j as int) =~= parts);
    total<=(if cp<128 {1} else {3*w}) && 2*n<=(if cp<128 {2} else {3*w})
}

pub fn check_decompositions()->(ok:bool)
    ensures ok==decomposition_rows(),
{
    let d=DECOMPOSITIONS;
    let mut i=0usize;
    while i<d.len()/24
        invariant d@==DECOMPOSITIONS@, i<=d.len()/24,
            forall|j:int| 0<=j<i ==> #[trigger] good_row(d@,j),
        decreases d.len()/24-i,
    {
        if !check_row(d,i) {return false;}
        i+=1;
    }
    true
}

proof fn scalar_expansion(cp:u32)
    requires utf8::is_scalar(cp),decomposition_rows(),
    ensures norm::decomposition_value(cp) matches Ok(parts) &&
        scalars(parts) && weight(parts)<=allowance(cp,1) && 2*parts.len()<=allowance(cp,2),
{
    reveal_with_fuel(weight,4);
    if 0xac00<=cp<0xac00+11172 {
        let s=(cp-0xac00) as u32;
        let a=(0x1100+s/588) as u32;
        let b=(0x1161+s%588/28) as u32;
        let c=(0x11a7+s%28) as u32;
        let xs=seq![a,b];
        assert(xs.drop_first() =~= seq![b]);
        assert(scalars(xs));
        push_weight(xs,c);
    } else {
        decomposition_index(cp,0,DECOMPOSITIONS@.len() as int/24);
        if let Some(k)=single_search(DECOMPOSITIONS@,6,cp,0,DECOMPOSITIONS@.len() as int/24) {
            assert(good_row(DECOMPOSITIONS@,k/6));
        }
    }
}

proof fn concat_weight(a:Seq<u32>,b:Seq<u32>)
    ensures weight(a+b)==weight(a)+weight(b),
    decreases a.len(),
{
    if a.len()>0 {
        assert((a+b).drop_first() =~= a.drop_first()+b);
        concat_weight(a.drop_first(),b);
    } else { assert(a+b =~= b); }
}

proof fn ordered_width(xs:Seq<u32>,parts:Seq<u32>,n:nat)
    requires scalars(xs),scalars(parts),n<=parts.len(),
    ensures norm::insert_many(xs,parts,n).len()==xs.len()+n, scalars(norm::insert_many(xs,parts,n)),
        weight(norm::insert_many(xs,parts,n))==weight(xs)+weight(parts.take(n as int)),
    decreases n,
{
    reveal(norm::insert_many);
    if n>0 {
        let i=n as int-1;
        ordered_width(xs,parts,i as nat);
        let prev=norm::insert_many(xs,parts,i as nat);
        let cp=parts[i];
        insertion_index(prev,cp,prev.len() as int);
        let at=norm::insertion_at(prev,cp,prev.len() as int);
        let a=prev.take(at);
        let b=prev.skip(at);
        assert(a+b =~= prev);
        concat_weight(a,b);
        assert(a+seq![cp] =~= a.push(cp));
        push_weight(a,cp);
        concat_weight(a.push(cp),b);
        assert(parts.take(n as int) =~= parts.take(i).push(cp));
        push_weight(parts.take(i),cp);
        let merged=a.push(cp)+b;
        assert forall|j:int| 0<=j<merged.len() implies utf8::is_scalar(#[trigger] merged[j]) by {
            if j<at {assert(merged[j]==prev[j]);}
            else if j>at {assert(merged[j]==prev[j-1]);}
        }
    }
}

pub open spec fn budget(text:Seq<char>,ascii_cost:nat)->nat
    decreases text.len(),
{
    if text.len()==0 {0} else {allowance(text[0] as u32,ascii_cost)+budget(text.drop_first(),ascii_cost)}
}

// Count in half-slots to preserve the tight 3/2 expansion across scalars.
proof fn decompose_fits(text:Seq<char>,xs:Seq<u32>,cap:nat)
    requires decomposition_rows(),scalars(xs),2*xs.len()+budget(text,2)<=2*cap,
    ensures norm::decompose_from(text,xs,cap) matches Ok(out) &&
        scalars(out) && weight(out)<=weight(xs)+budget(text,1) &&
        2*out.len()<=2*xs.len()+budget(text,2),
    decreases text.len(),
{
    reveal(norm::decompose_from);
    if text.len()>0 {
        let cp=text[0] as u32;
        utf8::char_is_scalar(text[0]);
        scalar_expansion(cp);
        let parts=norm::decomposition_value(cp).unwrap();
        ordered_width(xs,parts,parts.len());
        assert(parts.take(parts.len() as int) =~= parts);
        decompose_fits(text.drop_first(),norm::insert_many(xs,parts,parts.len()),cap);
    }
}
}

verus! {
proof fn join_budget(a:Seq<char>,b:Seq<char>,ascii_cost:nat)
    ensures budget(a+b,ascii_cost)==budget(a,ascii_cost)+budget(b,ascii_cost),
    decreases a.len(),
{
    if a.len()==0 { assert(a+b =~= b); }
    else {
        assert((a+b).drop_first() =~= a.drop_first()+b);
        join_budget(a.drop_first(),b,ascii_cost);
    }
}

proof fn input_budget(chars:Seq<char>,ascii_cost:nat)
    requires ascii_cost<=3,
    ensures budget(chars,ascii_cost)<=3*utf8::encode_utf8(chars).len(),
    decreases chars.len(),
{
    if chars.len()>0 {
        utf8::char_is_scalar(chars[0]);
        input_budget(chars.drop_first(),ascii_cost);
    }
}

pub open spec fn ascii(bytes:Seq<u8>)->bool {
    forall|i:int| 0<=i<bytes.len() ==> #[trigger] bytes[i]<128
}

proof fn ascii_budget(bytes:Seq<u8>,ascii_cost:nat)
    requires ascii(bytes),
    ensures utf8::valid_utf8(bytes),budget(utf8::decode_utf8(bytes),ascii_cost)==ascii_cost*bytes.len(),
    decreases bytes.len(),
{
    if bytes.len()>0 {
        assert forall|i:int| 0<=i<bytes.drop_first().len() implies
            #[trigger] bytes.drop_first()[i]<128 by { assert(bytes.drop_first()[i]==bytes[i+1]); }
        ascii_budget(bytes.drop_first(),ascii_cost);
        assert(ascii_cost*bytes.len()==ascii_cost+ascii_cost*bytes.drop_first().len())
            by(nonlinear_arith) requires bytes.len()==1+bytes.drop_first().len();
        assert(bytes.skip(1) =~= bytes.drop_first());
        assert(utf8::valid_utf8(bytes));
        let head=bytes[0];
        assert((head & 0x7fu8)==head) by(bit_vector) requires head<128u8;
        assert(utf8::decode_first_scalar(bytes) == bytes[0] as u32);
        assert(utf8::decode_utf8(bytes)[0] as u32 == bytes[0] as u32);
        assert(utf8::decode_utf8(bytes).drop_first() =~= utf8::decode_utf8(bytes.drop_first()));
    }
}

fn check_ascii(bytes:&[u8])->(ok:bool)
    ensures ok==ascii(bytes@),
{
    let mut i=0;
    while i<bytes.len()
        invariant i<=bytes.len(), forall|j:int| 0<=j<i ==> #[trigger] bytes@[j]<128,
        decreases bytes.len()-i,
    {
        if bytes[i]>=128 {return false;}
        i+=1;
    }
    true
}

pub open spec fn ascii_template()->bool {
    ascii(b"<|im_start|>user\n"@) && ascii(b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@)
}

pub fn check_ascii_template()->(ok:bool)
    ensures ok==ascii_template(),
{
    check_ascii(b"<|im_start|>user\n") && check_ascii(b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n")
}

pub proof fn bounded_ordering(user:Seq<u8>,cap:nat)
    requires ascii_template(),decomposition_rows(),cap>=165,utf8::valid_utf8(user),
        user.len()<=v3_prompt::INPUT_BYTES,
    ensures norm::decompose_from(utf8::decode_utf8(tok::format_bytes(None,user)),Seq::empty(),cap)
        matches Ok(parts) && parts.len()<=165 && scalars(parts) && weight(parts)<=261,
        utf8::valid_utf8(tok::format_bytes(None,user)),
{
    let a=b"<|im_start|>user\n"@;
    let b=b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@;
    ascii_budget(a,1);
    ascii_budget(a,2);
    ascii_budget(b,1);
    ascii_budget(b,2);
    let u=utf8::decode_utf8(user);
    let l=utf8::decode_utf8(a);
    let r=utf8::decode_utf8(b);
    utf8::decode_utf8_encode_utf8(user);
    utf8::decode_utf8_encode_utf8(a);
    utf8::decode_utf8_encode_utf8(b);
    utf8::encode_utf8_concat(l,u);
    utf8::encode_utf8_concat(l+u,r);
    let chars=l+u+r;
    let bytes=tok::format_bytes(None,user);
    assert(bytes =~= a+user+b);
    utf8::encode_utf8_decode_utf8(chars);
    utf8::encode_utf8_valid_utf8(chars);
    join_budget(l,u,1);
    join_budget(l,u,2);
    join_budget(l+u,r,1);
    join_budget(l+u,r,2);
    input_budget(u,1);
    input_budget(u,2);
    decompose_fits(chars,Seq::empty(),cap);
}

pub proof fn bounded_prompt(user:Seq<u8>)
    requires ascii_template(),decomposition_rows(),composition_rows(),tables(),utf8::valid_utf8(user),
        user.len()<=v3_prompt::INPUT_BYTES,
    ensures v3_prompt::prepared_model(user) matches Ok(ids_out) &&
        0<ids_out.len()<=v3_prompt::PREFILL_SLOTS && ids(ids_out),
{
    let bytes=tok::format_bytes(None,user);
    let chars=utf8::decode_utf8(bytes);
    let cap=v3_prompt::PREFILL_SLOTS as nat;
    bounded_ordering(user,cap);
    let parts=norm::decompose_from(chars,Seq::empty(),cap).unwrap();
    encode_after_decomposition(bytes,parts,cap);
    accepted(user,v3_prompt::prepared_model(user).unwrap());
}
}
