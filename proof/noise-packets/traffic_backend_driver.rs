verus! {
pub enum AppPhase { Absent, Fresh, Pending, Open, Closed }
impl Driver {
    pub closed spec fn application_phase(&self, ch: Input, id: usize) -> AppPhase {
        if !self.present(ch, id) { AppPhase::Absent } else {
            match self.phase(ch, id) {
                Phase::Fresh => AppPhase::Fresh,
                Phase::Pending => AppPhase::Pending,
                Phase::Open => AppPhase::Open,
                Phase::Closed => AppPhase::Closed,
            }
        }
    }
}
}
