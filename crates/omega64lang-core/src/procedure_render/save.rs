//! File names, the two bootstrap outputs and their in-memory snapshots.
//! The host maps the two keys to a string map. Publication is separate.
use super::{H, from_point, site, same, packed, correspondence};
use super::state_linked as input;
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::control::{ReplayWord,Fault,values};
use crate::buffer_rules::ReplayHeap;
use crate::procedure::{self,Kind,DataFault,SaveFault,byte_cells,byte_values,ReplayFiles,ReplayOutputs,NODES_NAME,RUST_NAME,ARTIFACT_LIMIT,save_step};
verus!{
type Answer=Result<(),DataFault<SaveFault>>;
pub(super) open spec fn size_of_msg(v:Option<Seq<u8>>)->nat {
    match v { Some(x)=>x.len(),None=>0 }
}
pub(super) open spec fn valid_files(v:ReplayFiles,b:u64)->bool {
    &&& size_of_msg(v.rust)<=16777216 && size_of_msg(v.nodes)<=16777216
    &&& b as int+size_of_msg(v.rust)+size_of_msg(v.nodes)==50331648
}
pub(super) open spec fn boot(c:Seq<u64>)->bool {
    byte_cells(c) && (byte_values(c)==RUST_NAME@ || byte_values(c)==NODES_NAME@)
}
pub(super) open spec fn next_files(v:ReplayFiles,n:bool,p:Seq<u8>)->ReplayFiles {
    if n {ReplayFiles{nodes:Some(p),..v}}else{ReplayFiles{rust:Some(p),..v}}
}
impl H {
    spec fn name_frame(&self,e:&H)->bool {
        &&& self.mode==e.mode && self.memory==e.memory && self.budget==e.budget && self.table==e.table
        &&& self.stack==e.stack && self.heap==e.heap && self.bytes==e.bytes
        &&& self.pending==e.pending && self.files==e.files && self.fuel==e.fuel
    }
    pub(super) open spec fn fixed(&self,e:&H)->bool {
        &&& self.mode==e.mode && self.memory==e.memory && self.table==e.table
        &&& self.heap==e.heap && self.bytes==e.bytes
    }
    pub(super) open spec fn within(&self,k:u64)->bool {
        self.good(k) ==> boot(self.heap@[k as int]@)
    }
    pub(super) open spec fn ready24(&self)->bool {
        self.ready() && valid_files(self.files.view(),self.budget)
    }
    spec fn active_name(&self)->bool {
        self.name@==RUST_NAME@ || self.name@==NODES_NAME@
    }
    fn count(&self)->(n:u64)
        ensures n==(if self.files.rust.is_some(){1int}else{0int})+(if self.files.nodes.is_some(){1int}else{0int}),
    {
        let a=if self.files.rust.is_some(){1u64}else{0u64};
        let b=if self.files.nodes.is_some(){1u64}else{0u64};
        a+b
    }
    fn has_key(&self)->(n:u64)
        requires self.active_name(),
        ensures n==if self.files.view().at(self.name@==NODES_NAME@).is_some(){1u64}else{0u64},
    {
        let answer=if self.name.len()==13 {self.files.nodes.is_some()} else {self.files.rust.is_some()};
        if answer {1u64}else{0u64}
    }
    fn enqueue(&mut self)
        requires old(self).active_name(),
        ensures final(self).files.view()==next_files(old(self).files.view(),old(self).name@==NODES_NAME@,old(self).pending@),
            final(self).pending@.len()==0,old(self).fixed(final(self)),final(self).name==old(self).name,
            final(self).budget==old(self).budget,final(self).fuel==old(self).fuel,final(self).fault==old(self).fault,
            final(self).stack==old(self).stack,
    {
        let mut input=Vec::new();
        let mut j=0usize;
        while j<self.pending.len()
            invariant *self==*old(self),j<=self.pending@.len(),input@==self.pending@.take(j as int),
            decreases self.pending@.len()-j,
        {
            input.push(self.pending[j]); j+=1;
            assert(ext_equal(input@,self.pending@.take(j as int)));
        }
        assert(ext_equal(input@,self.pending@));
        self.pending.clear();
        if self.name.len()==13 {self.files.nodes=Some(input);} else {self.files.rust=Some(input);}
    }
}
}
verus! {
spec fn name_character(i:int,x:u64)->bool {
    (48<=x<=57) || (65<=x<=90) || (97<=x<=122) || x==95 || x==45 || (x==46 && i>0)
}
spec fn legal_name(c:Seq<u64>)->bool {
    &&& 1<=c.len()<=128
    &&& forall |i:int| 0<=i<c.len() ==> name_character(i,#[trigger] c[i])
}
proof fn legal_ascii(c:Seq<u64>)
    requires legal_name(c),
    ensures byte_cells(c),forall |i:int| 0<=i<c.len() ==> #[trigger] c[i]<128,
{
    assert forall|i:int| 0<=i<c.len() implies #[trigger] c[i]<128 by {
        assert(name_character(i,c[i]));
    }
}
proof fn save_limits()
    ensures crate::procedure::ARTIFACT_LIMIT==16777216,
        crate::procedure::NODES_NAME@==seq![b'p',b'r',b'o',b'g',b'r',b'a',b'm',b'.',b'n',b'o',b'd',b'e',b's'],
        crate::procedure::RUST_NAME@==seq![b'p',b'r',b'o',b'g',b'r',b'a',b'm',b'.',b'r',b's'],
        crate::procedure::RUST_NAME@.len()==10,
        crate::procedure::NODES_NAME@.len()==13,
{
    crate::procedure::rust_output_name();
    crate::procedure::bootstrap_output_bounds();
    reveal_byteslit(b"program.nodes");
}
#[verifier::spinoff_prover]
proof fn boot_name(c:Seq<u64>)
    requires byte_cells(c),
        byte_values(c)==crate::procedure::RUST_NAME@ || byte_values(c)==crate::procedure::NODES_NAME@,
    ensures legal_name(c),
{
    save_limits();
    assert(byte_values(c).len()==c.len());
    assert(c.len()==10 || c.len()==13);
    assert forall |i:int| 0<=i<c.len() implies name_character(i,#[trigger] c[i]) by {
        assert(c[i]<=255);
        assert(c[i]==byte_values(c)[i] as u64);
        if byte_values(c)==crate::procedure::RUST_NAME@ {
            assert(0<=i<10);
            assert(name_character(i,crate::procedure::RUST_NAME@[i] as u64));
        } else {
            assert(0<=i<13);
            assert(name_character(i,crate::procedure::NODES_NAME@[i] as u64));
        }
    }
}
}
impl H {
verus!{
    pub(super) open spec fn unchanged_output(&self,e:&H)->bool {
        e.files==self.files && e.budget==self.budget && e.pending==self.pending
    }
    pub(super) open spec fn filed(&self,e:&H,d:u64,k:u64)->bool {
        let cells=self.heap@[d as int]@;
        let label=byte_values(self.heap@[k as int]@);
        let n=label==NODES_NAME@;
        let v=self.files.view();
        &&& e.name@==label
        &&& if cells.len()>16777216 {e.fault==10 && self.unchanged_output(e)}
            else if v.at(n).is_some() {e.fault==11 && self.unchanged_output(e)}
            else {
                &&& e.budget+cells.len()==self.budget
                &&& if !byte_cells(cells) {
                    &&& e.fault==5 && e.files==self.files
                    &&& packed(cells,e.pending@,5)
                    &&& e.pending@==byte_values(cells.take(e.pending@.len() as int))
                } else {
                    &&& e.fault==0 && e.pending@.len()==0
                    &&& e.files.view()==next_files(v,n,byte_values(cells))
                    &&& valid_files(e.files.view(),e.budget)
                }
            }
    }
    pub(super) open spec fn finished(&self,e:&H,d:u64)->bool {
        let k=self.stack@.last();
        &&& self.fixed(e)
        &&& e.fuel+(if self.fuel==0 {0int}else{1int})==self.fuel
        &&& e.stack@==if self.fuel==0 {self.stack@}else{self.stack@.drop_last()}
        &&& if self.fuel==0 {e.fault==1 && self.unchanged_output(e) && e.name==self.name}
            else if !self.good(k) {e.fault==8 && self.unchanged_output(e) && e.name==self.name}
            else {self.filed(e,d,k)}
    }
    pub(super) open spec fn skip(&self,e:&H,bad:u8)->bool {
        self.unchanged_output(e) && e.name==self.name && e.fault==bad
    }
    pub(super) open spec fn popped(&self)->int {
        if self.fuel<2 {0int}
        else if self.fuel==2 || !self.good(self.stack@.last()) {1int}
        else {2int}
    }
    pub(super) open spec fn stored(&self,e:&H)->bool {
        let s=self.stack@;
        let x=s.last();
        let y=s[s.len()-2];
        &&& self.fixed(e)
        &&& e.fuel+(if self.fuel==0 {0int}else{1+self.popped()})==self.fuel
        &&& e.stack@==s.take(s.len()-self.popped())
        &&& if self.fuel<2 {self.skip(e,1)}
            else if !self.good(x) {self.skip(e,8)}
            else if self.fuel==2 {self.skip(e,1)}
            else if !self.good(y) {self.skip(e,8)}
            else {self.filed(e,x,y)}
    }
    pub(super) open spec fn save_ready(&self)->bool {
        let s=self.stack@;
        &&& self.ready24() && s.len()>=2
        &&& self.fuel>=3 && self.good(s.last()) ==> self.within(s[s.len()-2])
    }

    // ASCII names have the same bytes after the host's char conversion.
    fn prepare_name(&mut self,s0:u64)
        requires 0<s0<old(self).heap@.len()<=usize::MAX,legal_name(old(self).heap@[s0 as int]@),
        ensures old(self).name_frame(final(self)),final(self).fault==old(self).fault,
            final(self).name@==byte_values(old(self).heap@[s0 as int]@),
    {
        proof { legal_ascii(self.heap@[s0 as int]@); }
        let data=&self.heap[s0 as usize];
        let mut n=Vec::new();
        let mut k=0usize;
        while k<data.len()
            invariant k<=data@.len(),data@.len()<=128,legal_name(data@),n@.len()==k,
                forall|i:int| 0<=i<k ==> #[trigger] n@[i]==data@[i] as u8,
            decreases data@.len()-k,
        {
            assert(data@[k as int]<128);
            n.push(data[k] as u8);
            k+=1;
        }
        assert(ext_equal(n@,byte_values(data@)));
        self.name=n;
    }
}
}
verus!{
pub(super) open spec fn condition(m:&ReplayHeap,s:Seq<ReplayWord>,f:usize)->bool {
    let k=s[s.len()-2].value as int;
    let x=s.last().value as int;
    f>=3 && 0<x<m.words().len() && 0<k<m.words().len() ==> boot(m.words()[k]@)
}
spec fn frame(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,v:ReplayFiles)->bool {
    &&& same(h,m,s,f) && h.mode==3 && h.table==0 && h.fault==0
    &&& b+2<=s.len()<=16384
    &&& valid_files(v,h.budget) && h.files.view()==v
    &&& condition(m,s,f)
}
proof fn prepared(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,v:ReplayFiles)
    requires frame(h,m,s,f,b,v),
    ensures h.ready24(),2<=h.stack@.len(),h.stack@.last()==s.last().value,
        h.stack@[h.stack@.len()-2]==s[s.len()-2].value,
        h.fuel>=3 && h.good(h.stack@.last()) ==> h.within(h.stack@[h.stack@.len()-2]),
{
    crate::buffer_rules::replay_limits();
    assert forall|j:int| 0<=j<h.heap@.len() implies #[trigger] h.heap@[j]@.len()<=usize::MAX by {
        assert(h.heap@[j]@==m.words()[j]@);crate::buffer_rules::buffer_bound(m.words(),j,m.words().len());
    }
    let k=s[s.len()-2].value as int;
    if 0<k<m.words().len() {assert(h.heap@[k]@==m.words()[k]@);}
}
spec fn aligned(h:&H,e:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,t:Seq<ReplayWord>,left:usize,
          old_files:ReplayFiles,new_files:ReplayFiles,r:Answer)->bool {
    let x=s.last().value;
    let y=s[s.len()-2].value;
    let n=byte_values(m.words()[y as int]@)==NODES_NAME@;
    &&& h.stored(e) && same(e,m,t,left) && e.files.view()==new_files
    &&& t==s.take(s.len()-h.popped()) && h.files.view()==old_files
    &&& (e.fault==0 <==> r.is_ok())
    &&& match r {
        Err(DataFault::Take(Fault::Fuel))=>e.fault==1,
        Err(DataFault::Handle(k))=>e.fault==8 && k==if h.popped()==1 {x}else{y},
        Err(DataFault::Host(SaveFault::TooLarge(j)))=>e.fault==10 && j==n,
        Err(DataFault::Host(SaveFault::Duplicate(j)))=>e.fault==11 && j==n,
        Err(DataFault::Host(SaveFault::NonByte))=>e.fault==5,
        Err(_)=>false,
        Ok(())=>e.fault==0 && valid_files(new_files,e.budget) &&
           new_files==next_files(old_files,n,byte_values(m.words()[x as int]@)),
    }
}
#[verifier::spinoff_prover]
proof fn compare(h:&H,e:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,t:Seq<ReplayWord>,left:usize,
          v:ReplayFiles,z:ReplayFiles,r:Answer)
    requires frame(h,m,s,f,b,v),h.stored(e),r.is_ok() || usize::BITS==64,
        procedure::save_commit(m,b,s,f,ARTIFACT_LIMIT,v,t,left,z,r),
    ensures aligned(h,e,m,s,f,t,left,v,z,r),
{
    save_limits();
    prepared(h,m,s,f,b,v);
    let x=s.last().value;
    let y=s[s.len()-2].value;
    if 0<x<m.words().len() {assert(h.heap@[x as int]@==m.words()[x as int]@);}
    if 0<y<m.words().len() {assert(h.heap@[y as int]@==m.words()[y as int]@);}
    if r.is_ok() {
        let file=choose |file:procedure::SavedFile| #[trigger] procedure::save_transition(m,b,s,f,
            ARTIFACT_LIMIT,v.present(),t,left,Ok(file)) && v.at(file.nodes).is_none() && z==v.insert(file);
        assert(procedure::save_plan(m,y,x,ARTIFACT_LIMIT,v.present())==Ok((file.nodes,file.bytes@)));
        assert(z==next_files(v,file.nodes,file.bytes@));
    } else {
        let bad=r.unwrap_err();
        assert(procedure::save_transition(m,b,s,f,ARTIFACT_LIMIT,v.present(),t,left,Err(bad)));
        if f>=3 && 0<x<m.words().len() {
            assert(procedure::save_plan(m,y,x,ARTIFACT_LIMIT,v.present())==Err(bad));
        }
    }
    assert(t==s.take(s.len()-h.popped()));
    assert(ext_equal(values(t),values(s).take(s.len()-h.popped())));
}
fn actual(h:&mut H,m:&ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,v:&mut ReplayOutputs)->(r:Answer)
    requires frame(old(h),m,old(s)@,*old(f),b,old(v).view()),usize::BITS==64,
    ensures aligned(old(h),final(h),m,old(s)@,*old(f),final(s)@,*final(f),old(v).view(),final(v).view(),r),
{
    proof {prepared(h,m,s@,*f,b,v.view());}
    let _=h.op(24);
    let r=save_step(m,s,b,f,ARTIFACT_LIMIT,v);
    proof {compare(old(h),h,m,old(s)@,*old(f),b,s@,*f,old(v).view(),v.view(),r);}
    r
}
}
use crate::front_guard::{DrivePath,DriveFault,Stopped,RowPoint,record_run};
use crate::procedure::{Function,PRIMITIVES,Operation,ReplayState};
use crate::control::ReplayProgress;
use crate::procedure_render::{self as render,Output,visit};
verus! {
#[verifier::spinoff_prover]
proof fn prior(fs:Seq<Function>,bytes:Seq<u8>,q:RowPoint,r:RowPoint)
    requires q.vm_step(fs,bytes,r), q.active.kind(fs)==Kind::Op(24),
        q.heaps.len()>0,q.active.vm.frame.base+2<=q.active.vm.stack.len(),
    ensures ({
        let a=q.active.vm;
        let b=r.active.vm;
        &&& condition(&q.heaps.last(),a.stack,a.fuel)
        &&& procedure::save_commit(&q.heaps.last(),a.frame.base,a.stack,a.fuel,
            ARTIFACT_LIMIT,q.files,b.stack,b.fuel,r.files,Ok(()))
    }),
{
    let a=q.active.vm;
    let b=r.active.vm;
    let ready=choose |x:ReplayState| #[trigger] q.data_done(fs,bytes,r,x)
        && procedure::step_result::<()>(fs,q.active.id as int,x,b,Ok(ReplayProgress::Moved));
    assert(ready.frame==a.frame);
    assert(ready.fuel==b.fuel && ready.stack==b.stack);
    let m=&q.heaps.last();
    let f=choose |f:procedure::SavedFile| #[trigger] procedure::save_transition(m,a.frame.base,
                a.stack,a.fuel,ARTIFACT_LIMIT,q.files.present(),b.stack,b.fuel,Ok(f))
                && q.files.at(f.nodes).is_none() && r.files==q.files.insert(f);
    let k=a.stack[a.stack.len()-2].value;
    let d=a.stack.last().value;
    assert(procedure::save_plan(m,k,d,ARTIFACT_LIMIT,q.files.present())==Ok((f.nodes,f.bytes@)));
    assert(boot(m.words()[k as int]@));
}
pub(super) closed spec fn moved(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,at:int,i:usize,h:&H,end:&H)->bool {
    let q=path.v[at];
    let r=path.v[at+1];
    let a=q.active.vm;
    let b=r.active.vm;
    &&& site(fs,bytes,files,q,i)
    &&& q.heaps.len()>0 && r.heaps==q.heaps
    &&& r.active.id==q.active.id && r.callers==q.callers && r.active.slots==q.active.slots
    &&& b.frame.pc==a.frame.pc+1 && b.frame.base==a.frame.base && b.frame.depth==a.frame.depth
    &&& path.seg[at]==path.seg[at+1]
    &&& input(end,r)
    &&& end.fault==0 && end.fuel+3int==h.fuel
    &&& aligned(h,end,&q.heaps.last(),a.stack,a.fuel,b.stack,b.fuel,q.files,r.files,Ok(()))
}
#[verifier::spinoff_prover]
pub(super) fn edge(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires i==24, 0<=at<path.v.len()-1,
        path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),
        path.v[at].active.kind(fs)==Kind::Op(i),input(old(h),path.v[at]),
    ensures moved(fs,bytes,files,path,at,i,old(h),final(h)),
        input(final(h),path.v[at+1]),site(fs,bytes,files,path.v[at],i),
        old(h).stored(final(h)),
        final(h).budget<=old(h).budget,final(h).files.view()!=old(h).files.view(),
{
    let ghost q=path.v[at];
    let ghost r=path.v[at+1];
    let ghost a=q.active.vm;
    let ghost b=r.active.vm;
    proof {
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        assert(a.frame.base+2<=a.stack.len());
        prior(fs,bytes,q,r);
        from_point(fs,bytes,files,path,at,i,h);
        prepared(h,&q.heaps.last(),a.stack,a.fuel,a.frame.base,q.files);
    }
    let _=h.op(i as u64);
    proof {
        compare(old(h),h,&q.heaps.last(),a.stack,a.fuel,a.frame.base,b.stack,b.fuel,q.files,r.files,Ok(()));
    }
}
pub(super) open spec fn nonbyte(op:Operation)->bool {
    matches!(op,Operation::Save(Err(DataFault::Host(SaveFault::NonByte))))
}
// The replay checker accepts only the two bootstrap names. NonByte can
// refer to either operand. Only the data case charges the file budget.
pub(super) open spec fn name_scope(m:&ReplayHeap,s:Seq<ReplayWord>,op:Operation)->bool {
    match op {
        Operation::Save(Err(DataFault::Host(SaveFault::Name)))=>false,
        Operation::Save(Err(DataFault::Host(SaveFault::NonByte)))=>{
            let k=s[s.len()-2].value as int;
            0<k<m.words().len() ==> byte_cells(m.words()[k]@)
        },
        _=>true,
    }
}

// The rejection occurs at the name check, before inspecting the data bytes.
pub(super) closed spec fn replay_name_fault(m: &ReplayHeap, name: u64, fault: SaveFault) -> bool {
    let cells = m.words()[name as int]@;
    &&& 0 < name < m.words().len() && name <= usize::MAX
    &&& match fault {
        SaveFault::Name => byte_cells(cells) && !boot(cells),
        SaveFault::NonByte => !byte_cells(cells),
        _ => false,
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn replay_name_refusal(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    end: Stopped, id: usize, pos: usize, fault: SaveFault)
    requires
        path.v.last().active.kind(fs) == Kind::Op(24),
        path.failed(fs, bytes, end, DriveFault::Data(id, pos,
            Operation::Save(Err(DataFault::Host(fault))))),
        !name_scope(&path.v.last().heaps.last(), path.v.last().active.vm.stack,
            Operation::Save(Err(DataFault::Host(fault)))),
    ensures ({
        let q = path.v.last();
        let a = q.active.vm;
        let m = &q.heaps.last();
        let name = a.stack[a.stack.len() - 2].value;
        let data = a.stack.last().value;
        &&& id == q.active.id && pos == fs[id as int].code@[a.frame.pc as int].pos
        &&& a.frame.base + 2 <= a.stack.len() && 0 < data < m.words().len()
        &&& replay_name_fault(m, name, fault)
        &&& procedure::save_plan(m, name, data, ARTIFACT_LIMIT, q.files.present())
            == Err(DataFault::Host(fault))
        &&& end.fuel + 3 == a.fuel && end.stack == a.stack.take(a.stack.len() - 2)
        &&& end.heap == *m && end.files == q.files && end.segment == path.seg.last()
    }),
{
    let q = path.v.last();
    let a = q.active.vm;
    let m = &q.heaps.last();
    let error = DataFault::Host(fault);
    assert(procedure::save_commit(m, a.frame.base, a.stack, a.fuel, ARTIFACT_LIMIT,
        q.files, end.stack, end.fuel, end.files, Err(error)));
    assert(procedure::save_transition(m, a.frame.base, a.stack, a.fuel, ARTIFACT_LIMIT,
        q.files.present(), end.stack, end.fuel, Err(error)));
    assert(procedure::argument_status::<SaveFault>(24, 2, m.words().len() as usize,
        a.frame.base, a.stack, a.fuel).0.is_ok());
    let name = a.stack[a.stack.len() - 2].value;
    let data = a.stack.last().value;
    assert(procedure::save_plan(m, name, data, ARTIFACT_LIMIT, q.files.present()) == Err(error));
}

// For this actual refusal the error tells us whether the checker has
// passed the name test. No caller has to reconstruct the filename.
#[verifier::spinoff_prover]
proof fn refused_name(m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,v:ReplayFiles,
        t:Seq<ReplayWord>,left:usize,z:ReplayFiles,e:DataFault<SaveFault>)
    requires usize::BITS==64,b+2<=s.len(),m.words().len()<=usize::MAX,
        procedure::save_commit(m,b,s,f,ARTIFACT_LIMIT,v,t,left,z,Err(e)),
    ensures condition(m,s,f)==name_scope(m,s,Operation::Save(Err(e))),
{
    let x=s.last().value;
    let k=s[s.len()-2].value;
    assert(procedure::save_transition(m,b,s,f,ARTIFACT_LIMIT,v.present(),t,left,Err(e)));
    if f>=3 && 0<x<m.words().len() {
        assert(procedure::save_plan(m,k,x,ARTIFACT_LIMIT,v.present())==Err(e));
    }
}

pub(super) closed spec fn refused(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,stop:Stopped,
        id:usize,pos:usize,op:Operation,i:usize,h:&H,end:&H)->bool {
    let q=path.v.last();
    let a=q.active.vm;
    &&& q.heaps.len()>0 && site(fs,bytes,files,q,i)
    &&& q.active.id==id && fs[id as int].code@[a.frame.pc as int].pos==pos
    &&& stop.heap==q.heaps.last() && stop.files==q.files && stop.segment==path.seg.last()
    &&& same(end,&stop.heap,stop.stack,stop.fuel) && !input(end,q)
    &&& end.fault!=0 && stop.fuel==end.fuel
    &&& match op {
        Operation::Save(ans)=>ans.is_err() &&
            aligned(h,end,&stop.heap,a.stack,a.fuel,stop.stack,stop.fuel,q.files,stop.files,ans),
        _=>false,
    }
}
#[verifier::spinoff_prover]
pub(super) fn stop_at(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(stop):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires i==24,usize::BITS==64,path.failed(fs,bytes,stop,DriveFault::Data(id,pos,op)),
        render::indexed(fs,bytes,files),
        ({let q=path.v.last();name_scope(&q.heaps.last(),q.active.vm.stack,op)}),
        path.v.last().active.kind(fs)==Kind::Op(i),input(old(h),path.v.last()),
    ensures refused(fs,bytes,files,path,stop,id,pos,op,i,old(h),final(h)),
        site(fs,bytes,files,path.v.last(),i),
        old(h).stored(final(h)),final(h).fault!=0,
        nonbyte(op) ==> final(h).fault==5,
        same(final(h),&stop.heap,stop.stack,stop.fuel),
        final(h).files==old(h).files,final(h).budget<=old(h).budget,
        final(h).budget+(if final(h).fault==5 {
            old(h).heap@[old(h).stack@.last() as int]@.len() as int
        }else{0int})==old(h).budget,
{
    let ghost q=path.v.last();
    let ghost a=q.active.vm;
    proof {
        let at=path.v.len()-1;
        assert(procedure::valid_function(fs,PRIMITIVES@,q.active.id as int));
        assert(procedure::valid_row(fs,PRIMITIVES@,q.active.id as int,a.frame.pc as int));
        crate::audit_rules::save_row();
        assert(a.frame.base+2<=a.stack.len());
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        from_point(fs,bytes,files,path,at,i,h);
        if let Operation::Save(Err(e))=op {
            refused_name(&q.heaps.last(),a.stack,a.fuel,a.frame.base,q.files,
                stop.stack,stop.fuel,stop.files,e);
        } else {
            assert(false);
        }
        prepared(h,&q.heaps.last(),a.stack,a.fuel,a.frame.base,q.files);
    }
    let _=h.op(i as u64);
    proof {
        if let Operation::Save(ans)=op {
            assert(ans.is_err());
            compare(old(h),h,&q.heaps.last(),a.stack,a.fuel,a.frame.base,
                stop.stack,stop.fuel,q.files,stop.files,ans);
        } else {
            assert(false);
        }
    }
}
}
verus!{
pub(super) open spec fn available(v:ReplayFiles)->int {
    50331648int-size_of_msg(v.rust)-size_of_msg(v.nodes)
}
#[verifier::spinoff_prover]
pub(super) proof fn add_one(fs:Seq<Function>,q:RowPoint,r:RowPoint)
    requires q.active.kind(fs)==Kind::Op(24),render::word_action(fs,q,r),
    ensures ({
        let a=q.active.vm.stack;
        let m=q.heaps.last();
        let x=a.last().value as int;
        let y=a[a.len()-2].value as int;
        let n=byte_values(m.words()[y]@)==NODES_NAME@;
        &&& 0<x<m.words().len() && 0<y<m.words().len() && boot(m.words()[y]@)
        &&& byte_cells(m.words()[x]@) && m.words()[x]@.len()<=16777216
        &&& r.files.at(n)==Some(byte_values(m.words()[x]@)) && q.files.at(n).is_none()
        &&& r.files.at(!n)==q.files.at(!n)
        &&& available(r.files)+m.words()[x]@.len()==available(q.files)
    }),
{
    save_limits();
    let s=values(q.active.vm.stack);
    let d=s.last();
    let k=s[s.len()-2];
    let m=&q.heaps.last();
    let f=choose |f:procedure::SavedFile| #[trigger] q.saved_file(r,f)
        && procedure::save_plan(m,k,d,ARTIFACT_LIMIT,q.files.present())==Ok((f.nodes,f.bytes@))
        && q.files.at(f.nodes).is_none() && r.files==q.files.insert(f);
    assert(procedure::save_plan(m,k,d,ARTIFACT_LIMIT,q.files.present())==Ok((f.nodes,f.bytes@)));
    assert(r.files.at(f.nodes)==Some(f.bytes@));
}
#[verifier::spinoff_prover]
proof fn saved_prefix(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,j:int,k:int,n:bool)
    requires path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),0<=j<=k<path.v.len(),
    ensures ({
        let v=path.v[k].files;
        let u=path.v[j].files;
        &&& valid_files(v,available(v) as u64)
        &&& 16777216<=available(v)<=50331648
        &&& u.at(n).is_some() ==> v.at(n)==u.at(n)
    }),
    decreases k,
{
    let v=path.v[k].files;
    if k==0 {
        assert(v.rust.is_none() && v.nodes.is_none());
    } else {
        let t=if j==k {k-1}else{j};
        saved_prefix(fs,bytes,files,path,t,k-1,n);
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,k-1));
        let q=path.v[k-1];
        let r=path.v[k];
        if q.active.kind(fs)==Kind::Op(24) {
            add_one(fs,q,r);
            let m=q.heaps.last();
            let s=q.active.vm.stack;
            let i=byte_values(m.words()[s[s.len()-2].value as int]@)==NODES_NAME@;
            assert(q.files.at(i).is_none());
            if !i {assert(r.files.nodes==q.files.nodes);}
            else {assert(r.files.rust==q.files.rust);}
        } else {assert(v==q.files);}
    }
}
}
impl H {
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, 0<r0<old(self).heap@.len()<=usize::MAX,old(self).heap@[r0 as int]@.len()<=usize::MAX, ensures out==0, old(self).name_frame(final(self)), if legal_name(old(self).heap@[r0 as int]@) { final(self).fault==0 && final(self).name@==byte_values(old(self).heap@[r0 as int]@) } else {final(self).fault==9 && final(self).name==old(self).name}, ))]
fn filename(&mut self,mut r0:u64,)->u64{
proof! {assert(r0<self.heap@.len());}
let mut r1=0u64;
let mut r2=0u64;
let mut r3=0u64;
let s0=r0;
let a=s0;let s0=self.heap[a as usize].len() as u64;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=128u64;
let s2=r0;
let a=s2;let s2=self.heap[a as usize].len() as u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0 || b!=0) && s0<=1) by(bit_vector) requires s0==a|b,a<=1,b<=1;}
if s0!=0{
{self.fault=9;return 0;}
}
#[cfg_attr(verus_keep_ghost, verus_spec( invariant *self==*old(self),0<r0<self.heap@.len()<=usize::MAX, 1<=self.heap@[r0 as int]@.len()<=128,r1<=self.heap@[r0 as int]@.len(), forall |i:int| 0<=i<r1 ==> name_character(i,self.heap@[r0 as int]@[i]), ensures legal_name(self.heap@[r0 as int]@), decreases self.heap@[r0 as int]@.len()-r1, ))]
loop{
let s0=r1;
let s1=r0;
let a=s1;let s1=self.heap[a as usize].len() as u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=self.heap[a as usize][b as usize];
r2=s0;
let s0=47u64;
let s1=r2;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=r2;
let s2=58u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
proof! {assert((s0!=0)==(a!=0 && b!=0) && s0<=1) by(bit_vector) requires s0==a&b,a<=1,b<=1;}
let s1=64u64;
let s2=r2;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let s2=r2;
let s3=91u64;
let a=s2;let b=s3;let s2=if a<b {1u64}else{0u64};
let a=s1;let b=s2;let s1=a&b;
proof! {assert((s1!=0)==(a!=0 && b!=0) && s1<=1) by(bit_vector) requires s1==a&b,a<=1,b<=1;}
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0 || b!=0) && s0<=1) by(bit_vector) requires s0==a|b,a<=1,b<=1;}
let s1=96u64;
let s2=r2;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let s2=r2;
let s3=123u64;
let a=s2;let b=s3;let s2=if a<b {1u64}else{0u64};
let a=s1;let b=s2;let s1=a&b;
proof! {assert((s1!=0)==(a!=0 && b!=0) && s1<=1) by(bit_vector) requires s1==a&b,a<=1,b<=1;}
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0 || b!=0) && s0<=1) by(bit_vector) requires s0==a|b,a<=1,b<=1;}
r3=s0;
let s0=r3;
let s1=r2;
let s2=95u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0 || b!=0) && s0<=1) by(bit_vector) requires s0==a|b,a<=1,b<=1;}
let s1=r2;
let s2=45u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0 || b!=0) && s0<=1) by(bit_vector) requires s0==a|b,a<=1,b<=1;}
let s1=r2;
let s2=46u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s2=r1;
let s3=0u64;
let a=s2;let b=s3;let s2=if a==b {1u64}else{0u64};
let s3=0u64;
let a=s2;let b=s3;let s2=if a==b {1u64}else{0u64};
let a=s1;let b=s2;let s1=a&b;
proof! {assert((s1!=0)==(a!=0 && b!=0) && s1<=1) by(bit_vector) requires s1==a&b,a<=1,b<=1;}
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0 || b!=0) && s0<=1) by(bit_vector) requires s0==a|b,a<=1,b<=1;}
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
proof! {assert(!name_character(r1 as int,r2));assert(!legal_name(self.heap@[r0 as int]@));}
{self.fault=9;return 0;}
}
proof! {assert(name_character(r1 as int,r2));}
let s0=r1;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r1=s0;
}
let s0=r0;
self.prepare_name(s0);
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).ready24(),old(self).valid(r0),old(self).stack@.len()>=1, old(self).fuel>0 ==> old(self).within(old(self).stack@.last()), ensures out==0,old(self).finished(final(self),r0), ))]
pub(super)
fn save_file(&mut self,mut r0:u64,)->u64{
let mut r1=0u64;
let mut r2=0u64;
let s0=self.handle();
if self.fault!=0 {return 0;}
r1=s0;
let s0=r1;
proof! {boot_name(self.heap@[r1 as int]@);}
let s0=self.filename(s0,);
let a=s0;let _=a;
proof! {assert(self.fault==0);assert(self.active_name());}
let s0=r0;
let s0=self.size(s0,);
r2=s0;
let s0=self.count();
let s1=4096u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=self.mode;
let s2=3u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s2=16777216u64;
let s3=r2;
let a=s2;let b=s3;let s2=if a<b {1u64}else{0u64};
let a=s1;let b=s2;let s1=a&b;
proof! {assert(s1==b) by(bit_vector) requires s1==a&b,a==1,b==0||b==1;}
let a=s0;let b=s1;let s0=a|b;
proof! {assert(s0==b) by(bit_vector) requires s0==a|b,a==0;}
if s0!=0{
{self.fault=10;return 0;}
}
let s0=self.budget;
let s1=r2;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
proof! {assert(false);}
{self.fault=13;return 0;}
}
let s0=self.has_key();
if s0!=0{
{self.fault=11;return 0;}
}
let s0=self.budget;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;self.budget=a;
let s0=r0;
let s0=self.pack(s0,);
let a=s0;let _=a;
proof! {correspondence(self.heap@[r0 as int]@,self.pending@,self.fault);}
if self.fault!=0 {return 0;}
self.enqueue();
let s0=0u64;
s0}
}
