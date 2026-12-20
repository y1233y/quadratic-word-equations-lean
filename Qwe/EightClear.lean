import Qwe.EightPath

/-! Clear the two rows while keeping a chosen pair fixed. Work on
the seven remaining names, then lift both literal paths using the
same table. Since the pair avoids both root neighbours, both rows
are still clear after expansion. -/
namespace Qwe.Rauzy.Seven
open Promote

/-- Clear P inside the seven-name base. All exchanges are on five
names inside the same class. No tail exchanges on eight are needed
for this step. -/
theorem within_Q {s : State} (q : Marked.Q s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Marked.Q t ∧ Clear t ∧
      runs as ≤ SmallSize.bound 7 ∧ runs bs ≤ SmallSize.bound 7 := by
  obtain ⟨t,_,_,go,back,v,c,b,_,_⟩ := clear_both q.1 (base_of_Q q)
  have one : Marked.cycles t = 1 := by
    rw [Marked.cycles,←Marked.frame_eq (Linked.edge q.1 v (Cost.of_path go))]
    exact q.2.2.1
  have n := go.length.symm.trans q.2.1
  have qt : Marked.Q t := ⟨v,n,one,(visible_of_base v b).projects v.1 v.2.1⟩
  obtain ⟨_,p,a⟩ := SmallSize.shorten q.1.1 go
  obtain ⟨_,r,z⟩ := SmallSize.shorten v.1 back
  rw [q.2.1] at a
  rw [n] at z
  exact ⟨_,_,_,p,r,qt,c,Nat.le_trans (runs_le_length _) a,Nat.le_trans (runs_le_length _) z⟩

end Qwe.Rauzy.Seven

namespace Qwe.Rauzy.EightPairs
open Diagram Seven Parity

variable {F : Frame} {s t : State} {m : Place} {i k : Nat}
    {f : Pair} {p : Nat → Point} {l r : Tag}

private theorem replace_pins (d : Displays F m s) (v : Valid s)
    (free : i ∉ names s.1) (pins : Bool → Point) :
    ∃ n, Displays F n s ∧ n i = pins := by
  let n : Place := fun j => if j = i then pins else m j
  have ini (u : Row) (h : i ∉ names u) : initial n F.root u = initial m F.root u := by
    cases u with
    | nil => rfl
    | cons x u =>
      have ne : x.name ≠ i := fun e => h (List.mem_cons.mpr (.inl e.symm))
      simp only [initial,entry,n,ite_eq_right ne]
  have row (u : Row) (h : i ∉ names u) : gaps n F.root u = gaps m F.root u := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      have ne : x.name ≠ i := fun e => h (List.mem_cons.mpr (.inl e.symm))
      have tail : i ∉ names u := fun e => h (List.mem_cons_of_mem _ e)
      rw [gaps,gaps,ini _ tail,ih tail]
      simp only [exit,n,ite_eq_right ne]
  have bot : i ∉ names s.2 := mt v.2.mem_iff.mpr free
  exact ⟨n,⟨(ini _ free).trans (d.meet.trans (ini _ bot).symm),
    (row _ free) ▸ d.top,(row _ bot) ▸ d.bottom⟩,by simp [n]⟩

private theorem clear_seven (v : Proper s) (c : ClearBase s) (len : s.1.length = 7) :
    Marked.Q s := by
  obtain ⟨t,⟨keep,_,_,_,model⟩,q⟩ := c.base
  have same : (names s.1).filter keep = names s.1 := by
    apply List.filter_sublist.eq_of_length
    rw [←model.left]
    simp [names,q.2.1,len]
  have all := List.filter_eq_self.mp same
  have whole : restrictTo keep s = s :=
    Prod.ext (List.filter_eq_self.mpr fun _ h => all _ (List.mem_map_of_mem h))
      (List.filter_eq_self.mpr fun _ h => all _ (v.1.2.mem_iff.mpr (List.mem_map_of_mem h)))
  exact q.of_blank (model.blank_restrict.symm.trans (congrArg blank whole))

/-- The cut name and its two ordered pins remain fixed on the
expanded endpoint. The projection omitting that name belongs to Q. -/
theorem clear_named (reg : Regular F) (v : Proper s) (u : Parity.Unique l r s)
    (d : Displays F m s) (o : Select.Other s i) (q : Marked.Q (eraseOne s i))
    (avoid : ∀ b, m i b ≠ Diagram.T F F.root ∧ m i b ≠ Diagram.B F F.root) :
    ∃ t n w, Proper t ∧ Promote.Clear t ∧ Displays F n t ∧ n i = m i ∧
      Marked.Projects t w ∧ Marked.Q w ∧ Hidden t w i ∧
      Cost (prepCost * 7) s t ∧ Cost (prepCost * 7) t s := by
  obtain ⟨a,G,D,cut,da,_,perm,blankEq,restore⟩ := Fuse.project v d u o
  have qa := q.of_blank blankEq
  obtain ⟨b,_,_,go,back,qb,cb,up,dn⟩ := within_Q qa
  have vb := qb.1
  have refl : Promote.Emb b b id :=
    ⟨fun _ _ e => e,fun h => h,rfl,rfl,fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨r,pr,qr,_⟩ := recover_Q vb cb qb refl
  have ready : ClearBase b := ⟨cb,r,pr,qr⟩
  have cap : SmallSize.bound 7 ≤ prepCost * 7 := by
    unfold prepCost
    omega
  have free : i ∉ names b.1 :=
    mt go.order.1.mem_iff.mpr (List.nodup_cons.mp (perm.nodup v.1.1)).1
  obtain ⟨_,disp,_⟩ := path_formula da qa.1.1 go
  obtain ⟨n,db,pin⟩ := replace_pins disp vb.1 free (m i)
  obtain ⟨vt,ct⟩ := cut.clear db vb free reg ready.clear
    (avoid false).1 (avoid true).1 (avoid false).2 (avoid true).2
  have dt := cut.expand_display db (congrFun pin false) (congrFun pin true)
  obtain ⟨w,pr,vw,cw,pw⟩ := cut.recut db vb ready free reg vt
  have len : w.1.length = 7 := by
    have eq := (pw.symm.trans (cut.support db vt.1)).cons_inv.length_eq
    simpa [names,←go.length,qa.2.1] using eq
  have h : Hidden (expandState D b) w i :=
    ⟨pw.mem_iff.mpr List.mem_cons_self,(List.nodup_cons.mp (pw.nodup vt.1.1)).1⟩
  obtain ⟨_,path1,runs1,_,_⟩ := go.lift D (by rw [restore]; exact v.1)
  obtain ⟨_,path2,runs2,_,_⟩ := back.lift D vt.1
  rw [restore] at path1 path2
  exact ⟨_,n,w,vt,ct,dt,pin,pr,clear_seven vw cw len,h,
    (Cost.of_path path1).mono (runs1 ▸ Nat.le_trans up cap),
    (Cost.of_path path2).mono (runs2 ▸ Nat.le_trans dn cap)⟩

theorem Coordinates.clear (coord : Coordinates F 8 k p) (reg : Regular F)
    (_lo : 2 ≤ k) (hi : k ≤ 8) (cand : Candidate k f) (a : Has F p f s)
    (v : Proper s) (u : Parity.Unique l r s) :
    ∃ t, Proper t ∧ ClearBase t ∧ AtPair F (p f.1) (p f.2) t ∧
      Cost (prepCost * 7) s t ∧ Cost (prepCost * 7) t s := by
  obtain ⟨m,i,b,d,o,q,x,y⟩ := a
  have edge {j} (lt : j < 16) (h : Avoid f j) (z : Bool) : m i z ≠ p j := by
    have order := cand.1.2.1
    have bound := cand.1.2.2.1
    have a : p f.1 ≠ p j := mt (coord.inj reg (Nat.lt_trans order bound) lt).mp h.1
    have b' : p f.2 ≠ p j := mt (coord.inj reg bound lt).mp h.2
    by_cases e : z = b
    · rw [e,x]; exact a
    · have e' : z = !b := by cases z <;> cases b <;> first | rfl | contradiction
      rw [e',y]; exact b'
  have avoid (z : Bool) : m i z ≠ Diagram.T F F.root ∧ m i z ≠ Diagram.B F F.root := by
    rw [←coord.root,coord.top _ (by decide),coord.bottom _ (by decide)]
    exact ⟨edge (by decide) cand.2.1 z,edge (by omega) cand.2.2 z⟩
  obtain ⟨t,n,w,vt,ct,dt,pin,pr,qw,h,go,back⟩ := clear_named reg v u d o q avoid
  exact ⟨t,vt,⟨ct,w,pr,qw⟩,
    ⟨n,i,b,dt,h.cuttable vt ct pr qw,(congrFun pin b).trans x,(congrFun pin (!b)).trans y⟩,
    go,back⟩

end Qwe.Rauzy.EightPairs
