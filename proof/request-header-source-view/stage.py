"""Specialize only generic I/O dispatch; preserve executable statements verbatim."""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def once(source, before, after):
    if source.count(before) != 1:
        raise ValueError('expected one source anchor: '+before[:100])
    return source.replace(before, after)


def body(path, signature, end):
    text=path.read_text()
    if text.count(signature)!=1:
        raise ValueError('changed writer entry: '+signature)
    tail=text.split(signature)[1]
    chunk=tail[:tail.index(end)].rstrip()
    begin=chunk.index('\n{\n')+3
    if not chunk.endswith('\n}'):
        raise ValueError('changed block')
    return chunk[begin:-2]


def stage(root,w):
    b=root/'tee/boundary/src'
    retry=body(b/'stream.rs','pub fn write_all<S: Raw>','pub struct Checked')
    frame=body(b/'effects.rs','pub fn write_frame<I:Io>','/// Append one approved')
    retry=once(retry,'        invariant 0 <= offset <= bytes@.len(),','''        invariant stream.valid(),stream.initial()==old(stream).initial(),
            old(stream).log().is_prefix_of(stream.log()),
            piece(bytes@,initial.len(),stream.log(),old(stream).log().len() as int),
            offset>0 ==> stream.log().len()>old(stream).log().len(),
            0 <= offset <= bytes@.len(),''')
    anchor='        let step = stream.write_once(&bytes[offset..]);'
    retry=once(retry,anchor,'''        let ghost old_log=stream.log();
        proof {issue(bytes@,offset,bytes@.subrange(offset as int,bytes.len() as int),initial.len(),stream.observed(),initial);}
'''+anchor+'''
        proof {
            let c=stream.log().last();
            assert(c.at==initial.len()+offset);
            assert(c.accepted =~= bytes@.subrange(offset as int,offset as int+amount(step)));
            assert(writes(bytes@,initial.len(),c));
            assert forall|i:int| old(stream).log().len()<=i<stream.log().len()
                implies writes(bytes@,initial.len(),#[trigger] stream.log()[i]) by {
                if i<old_log.len(){assert(stream.log()[i]==old_log[i]);}
            }
            assert(old_log.is_prefix_of(stream.log()));
            trans(old(stream).log(),old_log,stream.log());
        }''')
    frame=once(frame,'    if !io.write_all(&header) {','''    let header_ok=io.write_all(&header);
    proof {
        let j=old(io).log().len() as int;
        assert(io.log().len()>j);
        if j>0 {assert(io.log()[j-1]==old(io).log().last());}
        assert(io.log()[j].at==before.len());
        assert(writes(header@,before.len(),io.log()[j]));
    }
    if !header_ok {''')
    frame=once(frame,'    let body_ok=io.write_all(bytes);','''    let ghost middle=io.log();
    let body_ok=io.write_all(bytes);
    proof {
        trans(old(io).log(),middle,io.log());
        assert forall|i:int| old(io).log().len()<=i<io.log().len()
            implies framing(bytes@,before.len(),#[trigger] io.log()[i]) by {
            if i<middle.len(){assert(io.log()[i]==middle[i]);}
            else {assert(writes(bytes@,before.len()+4,io.log()[i]));}
        }
    }''')
    source=once((HERE/'writer.rs').read_text(),'// SOURCE_RETRY',retry)
    source=once(source,'// SOURCE_FRAME',frame)
    w.mkdir(parents=True,exist_ok=True)
    (w/'writer.rs').write_text(source)
    order=b/'effects.rs'
    script=order.read_text().split('pub fn request<I:Io,T:Transport,D:Hash>')[1]
    markers=['let (awaiting,n)=match session.request','let emitted=emit::<I,T>(io,&encrypted[..n]','let n=match read_frame(io,incoming']
    assert [script.index(k) for k in markers]==sorted(script.index(k) for k in markers)
    return w/'writer.rs'
