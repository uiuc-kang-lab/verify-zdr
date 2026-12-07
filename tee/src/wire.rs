//! Untrusted transport helpers. Framing carries only ciphertext/public evidence.
//! Callers select a phase-specific maximum before allocating or reading a body.
use std::io::{self, Read, Write};

pub fn read_frame(reader: &mut impl Read, maximum: usize) -> io::Result<Vec<u8>> {
    let mut header = [0; 4];
    reader.read_exact(&mut header)?;
    let length = u32::from_be_bytes(header) as usize;
    if length == 0 || length > maximum {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid frame length",
        ));
    }
    let mut bytes = vec![0; length];
    reader.read_exact(&mut bytes)?;
    Ok(bytes)
}
pub fn write_frame(writer: &mut impl Write, bytes: &[u8], maximum: usize) -> io::Result<()> {
    if bytes.is_empty() || bytes.len() > maximum || bytes.len() > u32::MAX as usize {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid frame length",
        ));
    }
    writer.write_all(&(bytes.len() as u32).to_be_bytes())?;
    writer.write_all(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fragmented_io_and_adjacent_frames() {
        let mut stream = Vec::new();
        write_frame(&mut stream, b"first", 8).unwrap();
        write_frame(&mut stream, b"second", 8).unwrap();
        struct Short<'a>(&'a [u8]);
        impl Read for Short<'_> {
            fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
                let n = b.len().min(1);
                self.0.read(&mut b[..n])
            }
        }
        let mut reader = Short(&stream);
        assert_eq!(read_frame(&mut reader, 8).unwrap(), b"first");
        assert_eq!(read_frame(&mut reader, 8).unwrap(), b"second");
    }
    #[test]
    fn rejects_length_before_reading_body_and_rejects_truncation() {
        let mut bytes: &[u8] = &[0, 0, 1, 0, 42];
        assert_eq!(
            read_frame(&mut bytes, 8).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(bytes, &[42]);
        assert!(read_frame(&mut &[0, 0, 0, 2, 42][..], 8).is_err());
        assert!(read_frame(&mut &[0, 0, 0, 0][..], 8).is_err());
        let mut output = Vec::new();
        assert!(write_frame(&mut output, b"long", 3).is_err());
        assert!(output.is_empty());
    }
}
