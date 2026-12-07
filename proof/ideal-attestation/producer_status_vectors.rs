// Execute the proved scheduled producer and the production FnMut path on the
// same checkpoint, request and issued decisions. Initial scratch bytes differ.
use confined_boundary::{composition::Handler, Completion};
use confined_inference::{qwen3, scheduled_external_polls::{NextPoll, Polls}, text, tokenizer};
use confined_producer::{Producer, ScheduledProducer};
use std::cell::Cell;

struct Decisions<'a> {
    tape: &'a [bool],
    count: &'a Cell<usize>,
}
impl Decisions<'_> {
    fn decision(&mut self) -> Option<bool> {
        let i = self.count.get();
        self.count.set(i + 1);
        self.tape.get(i).copied()
    }
}
impl NextPoll for Decisions<'_> {
    fn next(&mut self) -> Option<bool> { self.decision() }
}

struct Scratch {
    cache: Vec<u32>,
    template: Vec<u8>,
    prompt: Vec<u32>,
    produced: Vec<u32>,
    scratch: Vec<u32>,
    normalized: Vec<u8>,
    logits: Vec<f32>,
}

fn run(model: &[u8], space: &mut Scratch, request: &[u8], plan: &[bool],
       output_cap: usize, generated_cap: usize, poison: u8, scheduled: bool)
    -> (Completion, bool, usize, Vec<u8>) {
    let mut out = vec![poison; output_cap];
    space.prompt.fill(poison as u32);
    space.logits.fill(poison as f32);
    space.produced.fill(poison as u32);
    let buffers = text::Buffers {
        template: &mut space.template,
        prompt_tokens: &mut space.prompt,
        generated_tokens: &mut space.produced[..generated_cap],
        tokenizer_scratch: &mut space.scratch,
        normalized: &mut space.normalized,
        logits: &mut space.logits,
    };
    let count = Cell::new(0);
    let mut events = Decisions { tape: plan, count: &count };
    let (done, missing) = if scheduled {
        let mut p = ScheduledProducer::new(model, &mut space.cache, buffers, Polls::new(events)).unwrap();
        (p.invoke_scheduled(request, &mut out), p.exhausted())
    } else {
        let mut missing = false;
        let mut p = Producer::new(model, &mut space.cache, buffers, || {
            events.decision().unwrap_or_else(|| { missing = true; true })
        }).unwrap();
        let result = p.invoke(request, &mut out);
        (result, missing)
    };
    (done, missing, count.get(), out)
}

fn main() {
    let file = std::env::args().nth(1).unwrap();
    let weights = std::fs::read(file).unwrap();
    let scratch = tokenizer::scratch_capacity(32768).unwrap();
    let mut space = Scratch {
        cache: vec![0; qwen3::LAYERS * 2048 * 2 * qwen3::KV_HEADS * qwen3::HEAD_DIM],
        template: vec![0; 32768], prompt: vec![0; 2048], produced: vec![0; 256],
        scratch: vec![0; scratch], normalized: vec![0; scratch], logits: vec![0.0; qwen3::VOCAB],
    };
    let body = [&b"ZNR1"[..], &1u32.to_be_bytes(), b"hello"].concat();
    let invalid_utf8 = [&b"ZNR1"[..], &1u32.to_be_bytes(), &[255]].concat();
    let run_pair = |s: &mut Scratch, input: &[u8], plan: &[bool], out, gen| {
        let x = run(&weights, s, input, plan, out, gen, 0x51, true);
        let y = run(&weights, s, input, plan, out, gen, 0x89, false);
        assert_eq!(x,y);
        x
    };
    let success = run_pair(&mut space,&body,&[false;2304],32,1);
    assert_eq!(success.0,Completion::Complete(5));
    assert_eq!(&success.3[..5],b"Hello");
    assert!(success.2>3 && !success.1);
    let late=vec![false;success.2-1];
    let missing = run_pair(&mut space,&body,&late,32,1);
    assert_eq!(missing,(Completion::Cancelled,true,success.2,vec![0;32]));
    let mut cancelled=late.clone(); cancelled.push(true);
    let stop = run_pair(&mut space,&body,&cancelled,32,1);
    assert_eq!(stop,(Completion::Cancelled,false,success.2,vec![0;32]));
    let bad_output = run_pair(&mut space,&body,&[false;2304],1,1);
    assert_eq!(bad_output,(Completion::Rejected,false,success.2,vec![0;1]));
    for (input,gen) in [(&invalid_utf8[..],1),(&b"bad"[..],1),(&body[..],0)] {
        assert_eq!(run_pair(&mut space,input,&[true],32,gen),(Completion::Rejected,false,0,vec![0;32]));
    }
    assert_eq!(run_pair(&mut space,&body,&[true],32,1),(Completion::Cancelled,false,1,vec![0;32]));
    assert_eq!(run_pair(&mut space,&body,&[],32,1),(Completion::Cancelled,true,1,vec![0;32]));
    println!("9 paired source/scheduled runs, Hello in {} polls, genuine cancellation and missing at first and final poll",success.2);
}
