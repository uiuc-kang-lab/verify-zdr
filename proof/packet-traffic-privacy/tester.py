"""A single encryption query in the two ChaCha20 full-block oracle testers."""
def run(auth,block,choose,finish,zero,plain_cap):
    query=choose()
    if query is None:
        return finish(None,None),None
    nonce,ad,plain=query
    if not all(type(x) is bytes for x in query) or len(nonce)!=12 or len(ad)>=2**64:
        raise ValueError("outside the RFC 8439 typed query domain")
    if len(plain)>plain_cap or len(plain)>auth.MAX_BODY:
        raise ValueError("outside the admitted plaintext domain")
    def fetch(counter):
        value=block(nonce,counter)
        if type(value) is not bytes or len(value)!=64:
            raise ValueError("expected a full block")
        return value
    material=fetch(0)
    body=bytearray()
    for start in range(0,len(plain),64):
        pad=fetch(1+start//64)
        n=min(64,len(plain)-start)
        if zero:
            body.extend(pad[:n])
        else:
            body.extend(x^s for x,s in zip(plain[start:start+n],pad))
    work=auth.Work()
    tag=auth.authenticate(material,ad,body,work)
    wire=bytes(body)+tag
    return finish(query,wire),{"full_block_queries":1+(len(plain)+63)//64,"poly1305_blocks":work.mac,
                              "mac_input_bytes":work.auth_bytes,"payload_bytes":len(body),"wire_bytes":len(wire)}
