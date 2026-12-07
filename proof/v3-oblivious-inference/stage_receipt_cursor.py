"""Relate valid frame writes, receipt delivery and confirmation to the observed I/O cursors."""


def confirmation(source, once):
    """Specialize the shared receipt reader on its actual consumed suffix."""
    source = once(source, "ok ==> final(io).received()==old(io).received()+effects::frame(D::digest(wire@.skip(4))@),",
                  """ok == (final(io).received()==old(io).received()+effects::frame(D::digest(wire@.skip(4))@)),
        old(io).received().is_prefix_of(final(io).received()),
        final(io).received().len()<=old(io).received().len()+36,""")
    anchor = "    let mut received=[0u8;32];"
    return once(source, anchor, """    proof {
        let start=io.received();
        assert forall|r:Result<usize,effects::Error>,tail:Seq<u8>,buf:Seq<u8>|
            #[trigger] effects::frame_read(r,tail,buf,32)
            implies tail.len()<=36 && start.is_prefix_of(start+tail) by {
            assert((start+tail).take(start.len() as int) =~= start);
        }
        let expected=D::digest(wire@.skip(4))@;
        let complete=effects::frame(expected);
        assert forall|r:Result<usize,effects::Error>,tail:Seq<u8>,buf:Seq<u8>|
            #[trigger] effects::frame_read(r,tail,buf,32)
            && start+tail==start+complete && buf.len()==32
            implies r==Ok(32usize) && buf==expected by {
            assert((start+tail).skip(start.len() as int) =~= tail);
            assert((start+complete).skip(start.len() as int) =~= complete);
            assert(tail.len()==36);
            if let Ok(n)=r {
                assert(n==32);
                assert(tail.skip(4) =~= buf);
                assert(complete.skip(4) =~= expected);
            }
        }
    }
""" + anchor)


def stage(work, once):
    path = work / "effects.rs"
    source = once(path.read_text(), "pub trait Io {", """pub trait Io {
    open spec fn complete_by_count()->bool {false}""")
    source = once(source, "            ok ==> final(self).observed()==old(self).observed()+bytes@,",
                  """            ok ==> final(self).observed()==old(self).observed()+bytes@,
            Self::complete_by_count() && final(self).observed().len()==old(self).observed().len()+bytes.len() ==> ok,""")
    anchor = "    fn flush(&mut self)->(ok:bool)\n        ensures"
    source = once(source, anchor, anchor + " Self::complete_by_count() ==> ok,")
    anchor = "        result is Ok ==> final(io).observed()==old(io).observed()+frame(bytes@),"
    path.write_text(once(source, anchor, anchor + """
        I::complete_by_count() && 0<bytes.len()<=maximum && bytes.len()<=u32::MAX ==> (
            ((result is Ok)==(final(io).observed()==old(io).observed()+frame(bytes@))) &&
            ((result is Ok)==(final(io).observed().len()==old(io).observed().len()+4+bytes.len()))),"""))
    path = work / "stream.rs"
    source = once(path.read_text(), "pub trait Raw {", """pub trait Raw {
    open spec fn infallible_flush()->bool {false}""")
    anchor = "    fn flush_once(&mut self) -> (ok: bool)\n        ensures"
    source = once(source, anchor, anchor + " Self::infallible_flush() ==> ok,")
    anchor = "        ok ==> final(stream).observed() == old(stream).observed() + bytes@,"
    source = once(source, anchor, anchor + """
        !ok ==> final(stream).observed().len()<old(stream).observed().len()+bytes.len(),""")
    anchor = "impl<S: Raw> effects::Io for Checked<S> {"
    path.write_text(once(source, anchor, anchor + """
    open spec fn complete_by_count()->bool {S::infallible_flush()}"""))
    path = work / "contiguous_receipt.rs"
    anchor = "        ok ==> final(io).observed()==old(io).observed()+effects::frame(digest@),"
    path.write_text(once(path.read_text(), anchor, anchor + """
        I::complete_by_count() ==> (ok==(final(io).observed().len()==old(io).observed().len()+36)),"""))
    path = work / "receipt.rs"
    anchor = "        (delivered is Some)==(final(attempt)@==Some(true)),"
    source = once(path.read_text(), anchor, anchor + """
        I::complete_by_count() ==> ((delivered is Some)==(final(io).observed().len()==old(io).observed().len()+36)),""")
    path.write_text(confirmation(source, once))
    path = work / "client.rs"
    source = path.read_text()
    for result in ("release is Some", "result is Delivered"):
        anchor = f"            ({result})==(final(attempt)@==Some(true)),"
        source = once(source, anchor, anchor + f"""
            I::complete_by_count() ==> (({result})==(final(io).observed().len()==old(io).observed().len()+36)),""")
    path.write_text(source)
