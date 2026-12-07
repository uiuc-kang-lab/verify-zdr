// Appended inside the original Pair implementation so its representation is
// available while proving the public relation on returned source Channels.
    pub proof fn keys(&self)
        requires self.valid(),
        ensures self.client().send_key() == self.server().receive_key(),
                self.server().send_key() == self.client().receive_key(),
                self.client().send_key().len()==32, self.server().send_key().len()==32,
    {}
    pub proof fn first_records(&self, request: Seq<u8>, response: Seq<u8>)
        requires self.valid(),
            crate::traffic::sending(self.client()), crate::traffic::receiving(self.server(),request),
            crate::traffic::sending(self.server()), crate::traffic::receiving(self.client(),response),
        ensures crate::duplex_response::compatible(self.client(),self.server(),request),
                crate::duplex_response::compatible(self.server(),self.client(),response),
    {
        crate::traffic::same_key(self.client(),self.server(),request);
        crate::traffic::same_key(self.server(),self.client(),response);
    }
}
}
