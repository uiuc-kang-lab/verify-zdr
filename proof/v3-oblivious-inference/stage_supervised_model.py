"""Install the independent model slot in the opted-in issued service."""
from pathlib import Path
import shutil


def install(protocol):
    code = protocol.read_text()
    signature = "pub fn serve_model<F:FnMut()->bool>("
    start = "    let outcome=ready.serve::<_,_,ReceiptHash>"
    end = '\n}\n\npub fn connect('
    if any(code.count(anchor) != 1 for anchor in (signature, start, end)):
        raise ValueError("unexpected staged issued-model service")
    code = code.replace(signature, 'mod supervised_model;\n\n#[cfg(feature="service")]\n'
                        'pub fn serve_model<F:FnMut()->bool + Send>(')
    code = code.replace("deadline:&PollDeadline,", "deadline:&PollDeadline, establish_fp:fn()->bool,")
    io_line = "    let mut io=Checked::new(StreamIo(&mut gated));\n"
    if code.count(io_line) != 1:
        raise ValueError("unexpected guarded response stream")
    before, rest = code.replace(io_line, "").split(start)
    body, after = rest.split(end)
    code = before + '    supervised_model::exchange(producer,deadline,establish_fp,|producer| {\n' + io_line + start + body + '\n    })' + end + after
    protocol.write_text(code)
    service = protocol.parent/"bin/service.rs"
    old = "&mut producer,&deadline)?;"
    body = service.read_text()
    if body.count(old) != 1:
        raise ValueError("unexpected model service entry")
    service.write_text(body.replace(old, "&mut producer,&deadline,fp_environment::establish)?;"))
    shutil.copyfile(Path(__file__).with_name("supervised_model.rs"), protocol.parent/"protocol/supervised_model.rs")


def qualify_cover(client):
    code = client.read_text()
    start = '}, |response| {\n        if response.status()'
    end = '\n    });'
    old = '}, |_| true);'
    if code.count(start) != 1 or code.count(old) != 1:
        raise ValueError("unexpected staged recipient qualification")
    qualifier = start + code.split(start, 1)[1].split(end, 1)[0] + end
    client.write_text(code.replace(old, qualifier))


def specialized_worker_source(source):
    old = "establish_fp: fn() -> bool"
    if source.count(old) != 1:
        raise ValueError("unexpected worker initializer signature")
    return source.replace(old, "establish_fp: impl FnOnce() -> bool + Send")


def specialize_initializer(protocol):
    """Preserve the initializer's concrete function-item type into the spawned worker."""
    worker = protocol.parent / "protocol/supervised_model.rs"
    body = specialized_worker_source(worker.read_text())
    source = protocol.read_text()
    old = "establish_fp:fn()->bool"
    if source.count(old) != 1:
        raise ValueError("unexpected protocol initializer signature")
    protocol.write_text(source.replace(old, "establish_fp:impl FnOnce()->bool + Send"))
    worker.write_text(body)
