// Two concurrent Noise clients consume permits from separately addressed public response headers.
use confined_producer::scheduled_ideal_release::{self as schedule,Seat,Board,Permit,with_source};
use std::sync::{Mutex,mpsc};
type Meta<'r>=Mutex<Board<'r>>;

fn main(){
    let path=std::env::args().nth(1).unwrap();
    let file=File::open(path).unwrap();let n=file.metadata().unwrap().len() as usize;
    let checkpoint=ideal::load::<Reader,Selected>(&mut Reader(file),n,n).unwrap();
    with_source(public_source::configured_responses(),|mut board,mut source|{
        let b=source.enroll(&mut board,0,102).unwrap();
        assert!(source.enroll(&mut board,1,102).is_none());assert!(source.enroll(&mut board,0,101).is_none());
        let a=source.enroll(&mut board,1,101).unwrap();
        let (btx,brx)=mpsc::channel();let (atx,arx)=mpsc::channel();let (ready_tx,ready_rx)=mpsc::channel();
        let board=Mutex::new(board);let workspace=Mutex::new(cache());
        thread::scope(|threads|{
            let go=&board;let model=&checkpoint;let cache=&workspace;
            let t=ready_tx.clone();
            let a_handle=threads.spawn(move||{session(Case::Good,13,5,model,cache,go,a,arx,t)});
            let b_handle=threads.spawn(move||{session(Case::Good,32,0,model,cache,go,b,brx,ready_tx)});
            // Both model records are already retained before the public release schedule starts.
            let mut started=[ready_rx.recv().unwrap(),ready_rx.recv().unwrap()];
            started.sort();assert_eq!(started,[0,1]);
            let mut book=board.lock().unwrap();
            use scheduled_source::application_frame::Transfer;
            assert!(source.write(&mut book,b,Transfer::Interrupted).1.is_none());
            assert!(source.write(&mut book,a,Transfer::Progress(1)).1.is_none());
            assert!(source.write(&mut book,b,Transfer::Progress(3)).1.is_none());
            assert!(!book.cancel(a,102));
            let (_,b_release)=source.write(&mut book,b,Transfer::Progress(1));
            let b_release=b_release.unwrap();assert_eq!(b_release.public_body(),0);
            assert!(source.write(&mut book,b,Transfer::Progress(1)).1.is_none());
            assert!(source.write(&mut book,a,Transfer::Progress(2)).1.is_none());
            let (_,a_release)=source.write(&mut book,a,Transfer::Progress(1));
            let a_release=a_release.unwrap();assert_eq!(a_release.public_body(),5);
            assert!(source.write(&mut book,a,Transfer::Progress(2)).1.is_none());
            drop(book);
            btx.send(b_release).unwrap();atx.send(a_release).unwrap();
            let answer_b=b_handle.join().unwrap();let answer_a=a_handle.join().unwrap();
            assert_eq!(&answer_b[..4],&26u32.to_be_bytes());assert_eq!(&answer_a[..4],&31u32.to_be_bytes());
        });
    });
    println!("two concurrent Noise sessions, same private request ID, two addressed private answers, both public frames and receipts checked; no release before each fourth header byte, wrong-worker cancellation and repeat issuance rejected");
}
fn cache()->Vec<u32>{
    vec![0;confined_inference::qwen3::LAYERS*2048*2*confined_inference::qwen3::KV_HEADS*confined_inference::qwen3::HEAD_DIM]
}
