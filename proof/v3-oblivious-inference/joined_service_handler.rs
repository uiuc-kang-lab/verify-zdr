// Opt-in service candidate. Keep the scheduled result, then reap the sole
// evaluator before handing any result to the authenticated response codec.
pub(super) struct Joined<'a, 'scope> {
    inner: Option<AtCutoff<'a>>,
    worker: Option<std::thread::ScopedJoinHandle<'scope, ()>>,
    failed: bool,
}

impl Joined<'_, '_> {
    fn finish(&mut self) -> io::Result<()> {
        // A rejected frame or bad width may have left the evaluator in recv.
        drop(self.inner.take());
        if let Some(worker) = self.worker.take() {
            self.failed = worker.join().is_err();
        }
        if self.failed {
            Err(io::Error::other("private evaluator stopped"))
        } else {
            Ok(())
        }
    }
}

impl Handler for Joined<'_, '_> {
    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> Completion {
        let Some(mut inner) = self.inner.take() else {
            output.fill(0);
            return Completion::Failed;
        };
        let sampled = inner.invoke(request, output);
        drop(inner);
        if self.finish().is_err() {
            output.fill(0);
            return Completion::Failed;
        }
        sampled
    }
}
