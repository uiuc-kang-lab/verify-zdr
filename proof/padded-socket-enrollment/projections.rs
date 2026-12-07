// Stage each projection in the defining endpoint module.
verus! {
impl<H:Crypto> Accepted<H> {
    pub fn public_session(&self)->(s:handshake::Session) ensures s==self.session() {
        handshake::Session{key:self.key,binding:self.binding}
    }
}
}
// SERVICE
verus! {
impl<H:Crypto> Started<H> {
    pub fn public_session(&self)->(s:handshake::Session) ensures s==self.session() {
        handshake::Session{key:self.key,binding:self.binding}
    }
}
}
