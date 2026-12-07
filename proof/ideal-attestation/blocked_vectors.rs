// Lockstep inspection of the erased service and candidate while operations
// are still pending. The scheduler alone can let a pending operation resume.
use std::sync::mpsc::{channel, Receiver, Sender};
use std::thread::{self, JoinHandle};

#[derive(Debug, PartialEq, Eq)]
enum Observation {
    ReadPending(usize),
    WritePending(usize),
    Written(u8),
    Flush,
    HandshakeBoundary,
    Returned,
}

#[derive(Clone, Copy)]
enum Answer { Byte(u8), Continue, Fail }

struct Stream {
    observations: Sender<Observation>,
    commands: Receiver<Answer>,
    flushes: usize,
}

impl Stream {
    fn rendezvous(&self, event: Observation) -> Option<Answer> {
        self.observations.send(event).ok()?;
        self.commands.recv().ok()
    }
}

impl confined_boundary::effects::Io for Stream {
    fn read_exact(&mut self, dst: &mut [u8]) -> bool {
        let length = dst.len();
        for (i, byte) in dst.iter_mut().enumerate() {
            match self.rendezvous(Observation::ReadPending(length - i)) {
                Some(Answer::Byte(value)) => *byte = value,
                _ => return false,
            }
        }
        true
    }

    fn write_all(&mut self, src: &[u8]) -> bool {
        for (i, &byte) in src.iter().enumerate() {
            if !matches!(self.rendezvous(Observation::WritePending(src.len() - i)), Some(Answer::Continue)) {
                return false;
            }
            if !matches!(self.rendezvous(Observation::Written(byte)), Some(Answer::Continue)) {
                return false;
            }
        }
        true
    }

    fn flush(&mut self) -> bool {
        self.flushes += 1;
        if !matches!(self.rendezvous(Observation::Flush), Some(Answer::Continue)) {
            return false;
        }
        self.flushes != 2 ||
            matches!(self.rendezvous(Observation::HandshakeBoundary), Some(Answer::Continue))
    }
}

#[allow(dead_code)]
mod fixture {
    include!("prelude_vectors.rs");

    pub fn traffic(epoch: usize) -> (Vec<u8>, Vec<u8>) {
        let challenge = [0x21 + epoch as u8; 32];
        (wire(challenge, [0x17; 48]), expected(challenge, deployment()))
    }

    pub fn run(candidate: bool, stream: &mut super::Stream) {
        let deploy = deployment();
        if candidate {
            let epoch = measured_prelude::provision(Provider(Mode::Ordinary), deploy, 64, 64);
            let _ = measured_prelude::respond(epoch, stream);
        } else {
            let _ = effects::serve(
                stream, &mut Provider(Mode::Ordinary), &mut Channel, &deploy, 64, 64,
                &mut [0; 176 + 16384], &mut [0; 61440 + 26], &mut [0; 64 + 9],
                &mut [0; 64 + 10], &mut [0; 64 + 26],
            );
        }
    }
}

struct Arm { observations: Receiver<Observation>, commands: Sender<Answer>, worker: JoinHandle<()> }

fn start(candidate: bool) -> Arm {
    let (events, observations) = channel();
    let (commands, answers) = channel();
    let worker = thread::spawn(move || {
        let mut stream = Stream { observations: events, commands: answers, flushes: 0 };
        fixture::run(candidate, &mut stream);
        let _ = stream.observations.send(Observation::Returned);
    });
    Arm { observations, commands, worker }
}

struct Epoch {
    arms: [Arm; 2], input: Vec<u8>, output: Vec<u8>, reads: usize, writes: usize,
    stopped: bool, fail_at: Option<usize>, visits: usize,
}

fn check(seed: usize, fail_at: Option<usize>, stop_after: Option<usize>) -> (usize, usize, usize) {
    let mut epochs: Vec<_> = (0..2).map(|i| {
        let (input, output) = fixture::traffic(i);
        Epoch { arms: [start(false), start(true)], input, output, reads: 0, writes: 0,
                stopped: false, fail_at: if i == 0 {fail_at} else {None}, visits: 0 }
    }).collect();
    let mut pick = seed;
    let (mut polls, mut written, mut switches) = (0usize, 0usize, 0usize);
    let mut last = None;
    while epochs.iter().any(|e| !e.stopped) {
        let index = if epochs[pick % 2].stopped { 1 - pick % 2 } else { pick % 2 };
        if last.is_some() && last != Some(index) { switches += 1; }
        last = Some(index);
        let e = &mut epochs[index];
        let event = e.arms[0].observations.recv().unwrap();
        assert_eq!(event, e.arms[1].observations.recv().unwrap());
        polls += 1;
        e.visits += 1;
        // After both observations each nonterminal worker is inside recv.
        // Withhold its continuation or select the other epoch for any prefix.
        if stop_after == Some(polls) { break; }
        let answer = match event {
            Observation::ReadPending(_) => {
                let b = e.input[e.reads]; e.reads += 1; Answer::Byte(b)
            }
            Observation::WritePending(_) | Observation::Flush => Answer::Continue,
            Observation::Written(b) => {
                assert_eq!(Some(&b), e.output.get(e.writes));
                e.writes += 1; written += 1;
                pick = pick.wrapping_add(b as usize);
                Answer::Continue
            }
            Observation::HandshakeBoundary => {
                assert_eq!((e.reads, e.writes), (e.input.len(), e.output.len()));
                e.stopped = true; continue;
            }
            Observation::Returned => { assert!(e.fail_at.is_some()); e.stopped = true; continue; }
        };
        let command = if e.fail_at == Some(e.visits) {Answer::Fail} else {answer};
        for arm in &e.arms { arm.commands.send(command).unwrap(); }
        pick = pick.wrapping_add(polls | 1);
    }
    for e in epochs {
        for arm in e.arms {
            drop(arm.commands);
            arm.worker.join().unwrap();
        }
    }
    (polls, written, switches)
}

fn main() {
    let mut total = (0, 0, 0);
    for seed in 0..4 {
        for (fail, stop) in [(None,None),(Some(1),None),(Some(37),None),(Some(79),None),
                             (Some(266),None),(Some(530),None),(None,Some(1)),(None,Some(139)),
                             (None,Some(711))] {
            let (p,w,s) = check(seed,fail,stop);
            total = (total.0+p,total.1+w,total.2+s);
        }
    }
    println!("36 runs, {} paired observations, {} written bytes, {} epoch switches", total.0,total.1,total.2);
}
