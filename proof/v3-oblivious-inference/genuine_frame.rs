// Appended to the common-refusal decoder module in the framed client build.
pub(super) fn frame_pipe() -> std::io::Result<std::fs::File> {
    let inherited = std::env::var("V3_PRIVATE_FRAME_FD").ok()
        .and_then(|s| s.parse::<i32>().ok()).filter(|fd| *fd >= 3)
        .ok_or_else(|| std::io::Error::other("missing private frame pipe"))?;
    duplicate_frame_pipe(inherited)
}

fn duplicate_frame_pipe(inherited: i32) -> std::io::Result<std::fs::File> {
    use std::os::fd::FromRawFd;
    use std::os::unix::fs::FileTypeExt;
    // Duplicate first so File owns exactly the descriptor returned by the kernel.
    let fd = unsafe { libc::fcntl(inherited, libc::F_DUPFD_CLOEXEC, 3) };
    if fd < 0 { return Err(std::io::Error::last_os_error()); }
    let file = unsafe { std::fs::File::from_raw_fd(fd) };
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags < 0 { return Err(std::io::Error::last_os_error()); }
    if flags & libc::O_ACCMODE != libc::O_WRONLY || !file.metadata()?.file_type().is_fifo() {
        return Err(std::io::Error::other("expected the write end of a private frame pipe"));
    }
    Ok(file)
}

#[inline(never)]
pub(super) fn write_frame(response: &Response, ready: bool, pipe: &mut impl Write) -> std::io::Result<()> {
    let mut record = Zeroizing::new([0; RESPONSE_BYTES]);
    let exact = response.copy_fixed_body(&mut record);
    let enabled = ready & exact & (response.status() == ResponseStatus::Complete);
    select_record(&mut record, enabled);
    let mut frame = Zeroizing::new([0u8; 17]);
    frame[0] = enabled as u8;
    frame[1..].copy_from_slice(record.as_slice());
    pipe.write_all(frame.as_slice())
}

#[cfg(test)]
mod framed_tests {
    use super::*;
    use confined_boundary::records::RESPONSE_HEADER;
    use confined_tee::memory::SecretBuffer;
    use std::os::fd::AsRawFd;
    use std::process::{Command, Stdio};

    #[test]
    fn only_write_ends_of_pipes_are_accepted() {
        let (reader, writer) = std::io::pipe().unwrap();
        assert!(duplicate_frame_pipe(reader.as_raw_fd()).is_err());
        let null = std::fs::File::create("/dev/null").unwrap();
        assert!(duplicate_frame_pipe(null.as_raw_fd()).is_err());
        assert!(duplicate_frame_pipe(-1).is_err());
        assert!(duplicate_frame_pipe(writer.as_raw_fd()).is_ok());
    }

    #[test]
    fn framed_genuine_matches_enrolled_decoder() {
        let gate = std::env::var_os("V3_TEST_RECEIPT_GATE").expect("enrolled native decoder");
        for (code, words, width) in [
            (0,[v3_wire::ANSWER,2,0,1],16), (0,[v3_wire::ANSWER,1,151643,0],16),
            (0,[v3_wire::ANSWER,0,0,0],16), (0,[0;4],16),
            (0,[v3_wire::ANSWER,2,0,1],15), (0,[v3_wire::ANSWER,2,0,1],17),
            (1,[0;4],0), (2,[0;4],0), (3,[0;4],0),
        ] {
            for ready in [false,true] {
                let mut storage = SecretBuffer::new(RESPONSE_HEADER + width);
                let payload = words.map(u32::to_be_bytes).concat();
                for (to, from) in storage.as_mut_slice()[RESPONSE_HEADER..].iter_mut().zip(&payload) {
                    *to = *from;
                }
                let response = Response::from_adapter_parts(storage, code).unwrap();
                let mut expected = Vec::new();
                let answer = finish(&response, ready, || Ok(&mut expected)).is_ok();
                let mut frame = Vec::new();
                write_frame(&response, ready, &mut frame).unwrap();
                assert_eq!(frame.len(), 17);
                let enabled = ready && code == 0 && width == RESPONSE_BYTES;
                assert_eq!(frame[0], u8::from(enabled));
                if enabled {
                    assert_eq!(&frame[1..], payload.as_slice());
                } else {
                    assert_eq!(&frame[1..], b"V3A1\0\0\0\0\0\0\0\0\0\0\0\0");
                }
                let (reader, writer) = std::io::pipe().unwrap();
                let mut private = duplicate_frame_pipe(writer.as_raw_fd()).unwrap();
                drop(writer);
                let child = Command::new(&gate).stdin(reader).stdout(Stdio::piped()).spawn().unwrap();
                write_frame(&response, ready, &mut private).unwrap();
                drop(private);
                let result = child.wait_with_output().unwrap();
                assert_eq!(result.status.code(), Some(if answer { 0 } else { 65 }));
                assert_eq!(result.stdout, expected);
            }
        }
    }
}
