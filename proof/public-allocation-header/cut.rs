verus! {
impl Dated {
    pub(crate) fn into_head(self)->(h:Header) ensures h==self.header(),{self.head}
}
}
