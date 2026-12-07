"""Stage the separate caller-epoch completion profile on the historical private ingress sources."""
from pathlib import Path
import sys
from stage_private_ingress import HERE,install,replace


def stage(root):
    install(root)
    nitro=root/"tee/nitro"
    src=nitro/"src/bin/recipient_origin.rs"
    body=src.read_text()
    body=replace(body,"mod private_ingress;","mod private_ingress;\n#[path=\"recipient_origin/completion.rs\"] mod completion;")
    body=replace(body,"    use super::private_ingress;","    use super::completion;")
    body=replace(body,"fn deliver(input: &[u8; 65]) -> io::Result<()>","fn deliver(input: &[u8; 65]) -> io::Result<[u8;32]>")
    body=replace(body,"let (slots, _service)","let (slots, service)")
    body=replace(body,"        recipient_child.finish()","        recipient_child.finish()?;\n        Ok(service)")
    body=replace(body,"private_ingress::PORT","completion::PORT")
    body=replace(body,"private_ingress::serve","completion::serve")
    body=replace(body,"NsmResolver), deliver)","NsmResolver), deliver, recipient::completion_guest)")
    src.write_text(body)
    client=nitro/"examples/private-ingress-client"
    (client/"main.rs").write_bytes((HERE/"private_completion_client.rs").read_bytes())
    for dst in [client,src.parent/"recipient_origin"]:
        (dst/"completion.rs").write_bytes((HERE/"private_ingress_completion.rs").read_bytes())
    verifier=nitro/"examples/verify-private-ingress/main.rs"
    v=replace(verifier.read_text(),"mod private_ingress;","mod private_ingress;\n#[allow(dead_code)] #[path = \"../../src/bin/recipient_origin/completion.rs\"] mod completion;")
    verifier.write_text(replace(v,"private_ingress::policy","completion::policy"))
    verifier=nitro/"examples/verify-recipient-completion.rs"
    v=verifier.read_text()
    a=v.index("    let selector =")
    b=v.index("    let now =",a)
    v=v[:a]+"    let epoch = config::hex::<32>(&args[4])?;\n"+v[b:]
    a=v.index("    let mut transaction =");b=v.index("    let mut completion =",a)
    v=v[:a]+v[b:]
    v=replace(v,"if !matches!(args.len(), 6 | 8)","if args.len()!=8")
    v=replace(v,"completion.update(transaction.finalize());","completion.update(epoch);")
    verifier.write_text(replace(v,'"selector":selector','"epoch":args[4]'))
    (nitro/"tests/private_completion.rs").write_bytes((HERE/"test_private_completion.rs").read_bytes())


if __name__=="__main__":
    stage(Path(sys.argv[1]))
