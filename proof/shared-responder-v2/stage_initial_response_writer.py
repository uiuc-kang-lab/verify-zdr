"""Expose the actual initial state of the response writer after game submission."""


def attach(application):
    steps = application.with_name("application_steps.rs.in")
    source = steps.read_text()
    start = source.index("pub open spec fn prepared_return(")
    end = source.index("\npub fn submit_prepared_", start)
    contract = source[start:end]
    anchor = "        &&& (out==Outcome::Published ==> {"
    if contract.count(anchor) != 1:
        raise ValueError("different prepared response contract")
    extra = """        &&& w.response().is_some()==(out==Outcome::Published)
        &&& w.response_write().is_some()==(out==Outcome::Published)
        &&& (w.response_write() matches Some(writer) ==> {
            &&& writer.part()==Part::Header && writer.cursor()==0
            &&& writer.origin() matches Some(origin) && origin.socket()==socket
                && origin.context()==w.order().ep().context && origin.grant()==w.grant().unwrap()
                && origin.published()==self.log()
        })
"""
    steps.write_text(source[:start] + contract.replace(anchor, extra + anchor) + source[end:])
