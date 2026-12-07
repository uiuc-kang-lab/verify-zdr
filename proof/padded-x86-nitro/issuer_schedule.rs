// Addresses are indices of enrolled live handles. Each has one pending claim.
// A controller can inspect all prior addressed events before deciding to stop.
pub struct Slot { pub poisoned:bool, pub claim:Option<Claim> }
pub type Published = Seq<(nat,VisibleEvent)>;
pub enum Action {
    Stop, Wait, Enroll, Grant(nat,Claim), Complete(nat,Device),
}

pub open spec fn enabled(rows:Seq<Slot>, action:Action) -> bool {
    match action {
        Action::Grant(i,_) => i<rows.len() && rows[i as int].claim.is_none(),
        Action::Complete(i,d) => i<rows.len() && rows[i as int].claim.is_some()
            && match d {
                Device::Pending => false,
                Device::LinuxError(e) => 1<=e<=4095,
                Device::Canonical(b) => b.len()==4493,
            },
        _ => true,
    }
}

// Only addressed completions update poison. A delay leaves the claim outstanding.
pub open spec fn advance(rows:Seq<Slot>, action:Action) -> Seq<Slot> {
    match action {
        Action::Enroll => rows.push(Slot{poisoned:false,claim:None}),
        Action::Grant(i,c) => rows.update(i as int,Slot{poisoned:rows[i as int].poisoned,claim:Some(c)}),
        Action::Complete(i,d) => rows.update(i as int,Slot{
            poisoned:rows[i as int].poisoned || d is LinuxError,claim:None}),
        _ => rows,
    }
}

pub open spec fn event<A>(setup:A, ideal:bool, rows:Seq<Slot>, action:Action) -> Published {
    match action {
        Action::Grant(i,c) => {
            let e=if ideal { disclose::<A>()((),setup,Some(c),Return::Missing,()).1[0] }
                  else { visible(grant(c)) };
            seq![(i,e)]
        },
        Action::Complete(i,d) => {
            let row=rows[i as int];
            let c=row.claim.unwrap();
            let e=if ideal {
                disclose::<A>()((),setup,Some(c),answer(row.poisoned,d).unwrap(),()).1[1]
            } else {
                view(native_events(row.poisoned,c,d))[1]
            };
            seq![(i,e)]
        },
        _ => Seq::empty(),
    }
}

pub proof fn equal_step<A>(setup:A,rows:Seq<Slot>,action:Action)
    requires enabled(rows,action),
    ensures event(setup,false,rows,action)==event(setup,true,rows,action),
        forall|j:int| 0<=j<rows.len() && !(action matches Action::Grant(i,_) && i==j)
            && !(action matches Action::Complete(i,_) && i==j)
            ==> #[trigger] advance(rows,action)[j]==rows[j],
{
    match action {
        Action::Complete(i,d) => {
            let row=rows[i as int];
            completed_issuer_projection(setup,row.poisoned,row.claim.unwrap(),d);
        },
        _=>{},
    }
}

// The public controller chooses when and where to poll. The shared resource
// supplies the device outcome. A poisoned handle has no further device lookup.
pub enum Command { Stop, Wait, Enroll, Grant(nat,Claim), Poll(nat) }
pub type Controller = spec_fn(nat,Published)->Command;
pub type DeviceTape = spec_fn(nat,nat,Claim)->Device;

pub open spec fn resolve(rows:Seq<Slot>,turn:nat,cmd:Command,device:DeviceTape)->Action {
    match cmd {
        Command::Stop=>Action::Stop,
        Command::Wait=>Action::Wait,
        Command::Enroll=>Action::Enroll,
        Command::Grant(i,c)=>Action::Grant(i,c),
        Command::Poll(i)=>{
            if i>=rows.len() || rows[i as int].claim.is_none() { Action::Wait }
            else if rows[i as int].poisoned {
                // answer(true,_) is Missing for every device choice.
                Action::Complete(i,Device::LinuxError(1))
            } else {
                let d=device(turn,i,rows[i as int].claim.unwrap());
                if d is Pending { Action::Wait } else { Action::Complete(i,d) }
            }
        }
    }
}

pub open spec fn schedule<A>(setup:A,ideal:bool,rows:Seq<Slot>,h:Published,turn:nat,
                              remaining:nat,controller:Controller,device:DeviceTape) -> (Seq<Slot>,Published)
    decreases remaining,
{
    if remaining==0 { (rows,h) }
    else {
        let action=resolve(rows,turn,controller(turn,h),device);
        if action is Stop || !enabled(rows,action) { (rows,h) }
        else { schedule(setup,ideal,advance(rows,action),h+event(setup,ideal,rows,action),
                        turn+1,(remaining-1) as nat,controller,device) }
    }
}

pub proof fn adaptive_stopped_issuer<A>(setup:A,rows:Seq<Slot>,h:Published,turn:nat,
                                         remaining:nat,controller:Controller,device:DeviceTape)
    ensures schedule(setup,false,rows,h,turn,remaining,controller,device)
          ==schedule(setup,true,rows,h,turn,remaining,controller,device),
    decreases remaining,
{
    if remaining>0 {
        let act=resolve(rows,turn,controller(turn,h),device);
        if !(act is Stop) && enabled(rows,act) {
            equal_step(setup,rows,act);
            adaptive_stopped_issuer(setup,advance(rows,act),h+event(setup,false,rows,act),
                                    turn+1,(remaining-1) as nat,controller,device);
        }
    }
}

pub proof fn retained_handle<A>(setup:A, ideal:bool, rows:Seq<Slot>, h:Published, turn:nat,
             remaining:nat, controller:Controller, device:DeviceTape, i:nat)
    requires i<rows.len(),rows[i as int].poisoned,
    ensures ({
        let after=schedule(setup,ideal,rows,h,turn,remaining,controller,device).0;
        i<after.len() && after[i as int].poisoned
    }),
    decreases remaining,
{
    if remaining>0 {
        let action=resolve(rows,turn,controller(turn,h),device);
        if !(action is Stop) && enabled(rows,action) {
            let next=advance(rows,action);
            equal_step(setup,rows,action);
            match action {Action::Grant(_,_)=>{},Action::Complete(_,_)=>{},_=>{}}
            retained_handle(setup,ideal,next,h+event(setup,ideal,rows,action),
                            turn+1,(remaining-1) as nat,controller,device,i);
        }
    }
}

pub proof fn failed_completion<A>(setup:A, rows:Seq<Slot>, i:nat, e:u16)
    requires i<rows.len(),rows[i as int].claim.is_some(),1<=e<=4095,
    ensures ({
        let act=Action::Complete(i,Device::LinuxError(e));
        let next=advance(rows,act);
        let c=rows[i as int].claim.unwrap();
        &&& next[i as int].poisoned && next[i as int].claim.is_none()
        &&& event(setup,false,rows,act)==seq![(i,VisibleEvent{claim:c,op:VisibleOperation::Unavailable})]
    }),
{
    equal_step(setup,rows,Action::Complete(i,Device::LinuxError(e)));
}

pub proof fn retry_on_poison<A>(setup:A, rows:Seq<Slot>, i:nat, turn:nat, d:DeviceTape)
    requires i<rows.len(),rows[i as int].claim.is_some(),rows[i as int].poisoned,
    ensures ({
        let a=resolve(rows,turn,Command::Poll(i),d);
        let c=rows[i as int].claim.unwrap();
        &&& enabled(rows,a)
        &&& event(setup,false,rows,a)==seq![(i,VisibleEvent{claim:c,op:VisibleOperation::Unavailable})]
        &&& forall|other:DeviceTape| #[trigger] resolve(rows,turn,Command::Poll(i),other)==a
    }),
{
    failed_completion(setup,rows,i,1);
}
