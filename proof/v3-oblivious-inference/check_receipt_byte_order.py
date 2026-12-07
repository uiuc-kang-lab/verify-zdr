"""Check the enrolled completion build's source-level dependency on the full request and signed reply."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_private_completion_order import check as enrolled_origin


# Exact staged sources used by build_private_completion.sh for the enrolled ELF.
FILES={
    "tee/nitro/src/bin/recipient_origin.rs":"7074d2bf88a4cfc297a8b5285cbaf9d126924747ff8d882b65c762ed94837ac0",
    "tee/nitro/src/bin/recipient_origin/completion.rs":"3827bd15039371320eafe58356fd1380c00d9e9eaacae2f5db5bd2532511d123",
    "tee/nitro/src/recipient.rs":"7539ebec447dd9367a79d5dad9c091fc81b4269ad1d1e7d0354ad372aee89cea",
    "tee/nitro/src/nsm.rs":"d9b5528309a2d16d03ea6c59f3d21b252576d8c716d2a2e257a28eff76873f2d",
    "tee/nitro/src/protocol.rs":"f3c161acce575821b6b4594ec047907794a9868a7a215690dcc86de18ff60ab6",
    "tee/boundary/src/composition.rs":"d1377ecebbe265e9623bfe8606f644cf02936402146533f84d7b3da101e78a4a",
    "tee/boundary/src/effects.rs":"d79078006b87cdc307fef1ea67aae8fbf662758d0c7a8e2f7ebf2a989e50036b",
}


def ordered(text,*fragments):
    for fragment in fragments:
        pos=text.find(fragment)
        if pos<0:
            raise ValueError("missing ordered source operation: "+fragment)
        text=text[pos+len(fragment):]


def check(stage,exe):
    enrolled_origin(exe)
    texts=[]
    for name,digest in FILES.items():
        data=(stage/name).read_bytes()
        if sha256(data).hexdigest()!=digest:
            raise ValueError("different enrolled source: "+name)
        texts.append(data.decode())
    origin,completion,recipient,nsm,protocol,composition,effects=texts
    ordered(recipient,"pub fn completion_binding_v2(","hash.update(challenge)","hash.update(transaction)",
            "hash.update(service)","pub fn completion_guest(",".evidence(completion_binding_v2(challenge, transaction, service))")
    ordered(nsm,"impl EvidenceProvider for Nsm","fn evidence(","match nsm_process_request(",
            "Request::Attestation {","user_data: Some(binding.to_vec().into())",
            "Response::Attestation { document } => Ok(document)")
    ordered(protocol,"impl<S:Read+Write> Raw for StreamIo","io_step(self.0.read(bytes))","io_step(self.0.write(bytes))")
    ordered(origin,"completion::serve(&mut host","deliver, recipient::completion_guest)")
    ordered(completion,"protocol::serve(stream","if let Ok(service) = deliver(",
            "if let Ok(doc) = attest(","out[35..35+doc.len()].copy_from_slice(&doc)","Ok(RESPONSE)")
    ordered(protocol,"handler(request,output)","Completion::Complete(n)","pub fn serve(",
            "serve_producer(stream,identity,provider,resolver,&mut Callback(Some(handler)))",
            "pub fn serve_producer(","effects::serve(&mut Checked::new(StreamIo(stream))")
    ordered(effects,"pub fn read_frame<","let ok=io.read_exact(&mut bytes[..n])","if !ok { return Err(Error::Io); }","Ok(n)")
    ordered(composition,"transport.open(ciphertext, request)","handler.invoke(",
            "encode_response(","transport.seal(","Ok(n)")
    ordered(effects,"let count=match read_frame(io,incoming","let n=match composition::serve(",
            "emit::<I,ServerTransport<P>>(io,&encrypted[..n]")
    ordered(effects,"fn emit<","let result=write_frame(io,bytes,maximum)")
    ordered(effects,"pub fn write_frame<","io.write_all(&header)","io.write_all(bytes)")
    return dict(origin_sha256=sha256(exe.read_bytes()).hexdigest(),staged_sources=FILES)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage",type=Path)
    cli.add_argument("origin",type=Path)
    args=cli.parse_args()
    print(json.dumps(check(args.stage,args.origin),indent=2))
