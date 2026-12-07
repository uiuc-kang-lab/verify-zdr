// Run inside the staged dispatcher module, exercising the same timer, lock
// and OS socket code with a local datagram receiver instead of an enclave.
pub(crate) fn controls()->io::Result<()> {
    use std::os::unix::net::UnixDatagram;
    for bit in [0,1] {
        let (tx,rx)=UnixDatagram::pair()?;
        rx.set_nonblocking(true)?;
        let cut=super::monotonic_ns()?;
        let (d,timer)=Dispatcher::new(cut)?;
        d.latch(bit)?;
        assert!(d.latch(1-bit).is_err());
        d.dispatch(timer,&tx)?;
        assert!(super::monotonic_ns()?>=cut+RELEASE_DELAY_NS);
        let mut buf=[0;2];
        assert_eq!(rx.recv(&mut buf)?,1);
        assert_eq!(buf[0],bit);
        assert_eq!(rx.recv(&mut buf).unwrap_err().kind(),io::ErrorKind::WouldBlock);
    }
    let (tx,rx)=UnixDatagram::pair()?;
    rx.set_nonblocking(true)?;
    let mut buf=[0;2];
    let empty=|| assert_eq!(rx.recv(&mut [0;2]).unwrap_err().kind(),io::ErrorKind::WouldBlock);

    let (d,timer)=Dispatcher::new(super::monotonic_ns()?)?;
    assert!(d.latch(2).is_err());
    assert!(d.dispatch(timer,&tx).is_err());
    assert!(d.latch(1).is_err());
    empty();

    let (d,timer)=Dispatcher::new(super::monotonic_ns()?)?;
    d.latch(1)?;
    let held=d.bit.lock().unwrap();
    assert!(d.dispatch(timer,&tx).is_err());
    drop(held);
    empty();

    tx.set_nonblocking(true)?;
    let mut filled=0;
    loop {
        match tx.send(&[2]) {
            Ok(1)=>filled+=1,
            Err(e) if e.kind()==io::ErrorKind::WouldBlock=>break,
            x=>panic!("unexpected filler result: {x:?}"),
        }
    }
    tx.set_nonblocking(false)?;
    let (d,timer)=Dispatcher::new(super::monotonic_ns()?)?;
    d.latch(1)?;
    assert_eq!(d.dispatch(timer,&tx).unwrap_err().kind(),io::ErrorKind::WouldBlock);
    for _ in 0..filled {
        assert_eq!(rx.recv(&mut buf)?,1);
        assert_eq!(buf[0],2);
    }
    empty();
    Ok(())
}
