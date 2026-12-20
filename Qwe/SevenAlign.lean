import Qwe.SevenBlank

/-! §9. Place a shared noninitial pair under the same name and
reference direction. All remaining names are aligned by a permutation.
The two paths may then be lifted with one common table. -/
namespace Qwe.Rauzy.Seven
open Diagram Select

def Cuttable (s : State) (i : Nat) :=
  ∃ w, Marked.Projects s w ∧ Proper w ∧ ClearBase w ∧
    (names s.1).Perm (i :: names w.1)

namespace Align

private def swap (a b i : Nat) := if i = a then b else if i = b then a else i

private theorem invol (a b i : Nat) : swap a b (swap a b i) = i := by
  by_cases e : i = a
  · subst i
    by_cases h : b = a <;> simp [swap,h]
  by_cases d : i = b
  · subst i; simp [swap,e]
  simp [swap,e,d]

theorem bijection {u v : List Nat} (du : u.Nodup) (dv : v.Nodup) (len : u.length = v.length) :
    ∃ f : Nat → Nat, (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
      u.map f = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨id,fun _ _ h => h,fun i => ⟨i,rfl⟩,rfl⟩
    | cons => contradiction
  | cons i u ih =>
    cases v with
    | nil => contradiction
    | cons j v =>
      obtain ⟨a,ru⟩ := List.nodup_cons.mp du
      obtain ⟨b,rv⟩ := List.nodup_cons.mp dv
      obtain ⟨f,hf,sf,mapped⟩ := ih ru rv (Nat.succ.inj len)
      let h := swap (f i) j
      have inv (k : Nat) : h (h k) = k := invol _ _ _
      refine ⟨h ∘ f,fun x y eq =>
        hf _ _ ((inv _).symm.trans ((congrArg h eq).trans (inv _))),?_,?_⟩
      · intro y
        obtain ⟨x,hx⟩ := sf (h y)
        exact ⟨x,(congrArg h hx).trans (inv _)⟩
      · rw [List.map_cons,←mapped]
        congr 1
        · simp [h,swap]
        · apply List.map_congr_left
          intro x m
          have ne : f x ≠ f i := fun eq => a ((hf _ _ eq) ▸ m)
          have diff : f x ≠ j := fun eq =>
            b (mapped ▸ List.mem_map.mpr ⟨x,m,eq⟩)
          simp [h,swap,ne,diff]

variable {s t : State} {i j : Nat} {F : Frame} {m n : Place}

theorem match_names (vs : Proper s) (vt : Proper t) (len : s.1.length = t.1.length)
    (hi : Mem s i) (hj : Mem t j) :
    ∃ f : Nat → Nat, (∀ u v, f u = f v → u = v) ∧ (∀ v, ∃ u, f u = v) ∧
      f j = i ∧ (names s.1).Perm ((names t.1).map f) := by
  have p := List.perm_cons_erase hi
  have q := List.perm_cons_erase hj
  have sz : (names t.1).length = (names s.1).length := by simp [names,len]
  obtain ⟨f,hf,sf,eq⟩ := bijection (q.nodup vt.1.1) (p.nodup vs.1.1)
    (q.length_eq.symm.trans (sz.trans p.length_eq))
  refine ⟨f,hf,sf,(List.cons.inj eq).1,p.trans ?_⟩
  rw [←eq]
  exact (q.map f).symm

theorem display (h : Displays F n t) (f : Nat → Nat) (d : Nat → Bool)
    (hf : ∀ i j, f i = f j → i = j) (sf : ∀ j, ∃ i, f i = j) :
    ∃ o, Displays F o (rename f d t) ∧ ∀ i b, o (f i) b = n i (b != d i) := by
  let g i := Classical.choose (sf i)
  have left (i : Nat) : g (f i) = i := hf _ _ (Classical.choose_spec (sf (f i)))
  let o : Place := pull n g (d ∘ g)
  have pin (i : Nat) (b : Bool) : o (f i) b = n i (b != d i) := by simp [o,pull,left]
  have ini (u : Row) : initial o F.root (u.map (paint f d)) = initial n F.root u := by
    cases u with
    | nil => rfl
    | cons x u =>
      change o (f x.name) (x.sign != d x.name) = _
      rw [pin]; simp [entry,initial]
  have row (u : Row) : gaps o F.root (u.map (paint f d)) = gaps n F.root u := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      have ex : exit o (paint f d x) = exit n x := by
        simp only [exit,paint,pin]
        cases x.sign <;> cases d x.name <;> rfl
      rw [List.map_cons,gaps,gaps,ex,ini,ih]
      rfl
  refine ⟨o,?_,pin⟩
  unfold rename
  constructor <;> simp only [ini,row] <;> first | exact h.meet | exact h.top | exact h.bottom

theorem nonhead (h : Proper t) (hj : Other t j) (f : Nat → Nat) (d : Nat → Bool)
    (hf : ∀ i j, f i = f j → i = j) : Other (rename f d t) (f j) := by
  obtain ⟨_,_,top,bot,_⟩ := heads h
  have x : X (rename f d t) = f (X t) := by rw [X,rename]; simp [names_paint,top]
  have y : Y (rename f d t) = f (Y t) := by rw [Y,rename]; simp [names_paint,bot]
  rw [Other,x,y]
  refine ⟨?_,fun eq => hj.2.1 (hf _ _ eq),fun eq => hj.2.2 (hf _ _ eq)⟩
  rw [Mem,rename]; simp only [names_paint]; exact List.mem_map_of_mem hj.1

private theorem ready_omit {u : Row} (ne : i ≠ (names u).headD 0) (nonempty : names u ≠ []) :
    Plus.Ready (fun x => x != i) u := by
  cases u with
  | nil => contradiction
  | cons x u =>
    exact ⟨_,_,rfl,bne_iff_ne.mpr (Ne.symm ne)⟩

theorem restrict_rename (j : Nat) (t : State) (f : Nat → Nat) (d : Nat → Bool)
    (hf : ∀ i j, f i = f j → i = j) :
    rename f d (restrictTo (fun x => x != j) t) =
      restrictTo (fun x => x != f j) (rename f d t) := by
  have row (u : Row) : (u.filter (fun x => x.name != j)).map (paint f d) =
      (u.map (paint f d)).filter (fun x => x.name != f j) := by
    rw [List.filter_map]
    apply congrArg (List.map _)
    refine List.filter_congr (fun x _ => ?_)
    apply Bool.eq_iff_iff.mpr
    simp [paint,show f x.name = f j ↔ x.name = j from ⟨hf _ _,congrArg f⟩]
  exact Prod.ext (row _) (row _)

end Align

variable {s t : State} {i j : Nat} {F : Frame} {m n : Place} {e : Bool}

theorem Cuttable.rename (a : Cuttable t j) (vt : Proper t) (hj : Other t j)
    (f : Nat → Nat) (d : Nat → Bool) (hf : ∀ i j, f i = f j → i = j)
    (sf : ∀ j, ∃ i, f i = j) : Cuttable (Rauzy.rename f d t) (f j) := by
  let u := Rauzy.rename f d t
  have equiv : Equivalent t u := ⟨f,d,hf,sf,rfl⟩
  have vu := equiv.proper vt
  obtain ⟨_,_,top,bot,_⟩ := heads vu
  obtain ⟨_,up,dn⟩ := Align.nonhead vt hj f d hf
  have ht := Align.ready_omit (u := u.1) up (by simp [top])
  have hb := Align.ready_omit (u := u.2) dn (by simp [bot])
  obtain ⟨b,D,model⟩ := Projection.project _ vu.1 vu.2.1 ht hb
  obtain ⟨w,p,vw,base,perm⟩ := a
  have eq : Rauzy.rename f d (blank w) = blank b := by
    rw [←model.blank_restrict,p.blank_erase vt.1 perm,show u = Rauzy.rename f d t from rfl,
      ←Align.restrict_rename _ _ _ _ hf]
    simp [blank,Rauzy.rename,List.map_map,blankCell,paint,Function.comp_def]
  have bare : Bare w b := ⟨f,d,hf,sf,eq⟩
  obtain ⟨vb,cb⟩ := ClearBase.of_bare bare vw base
  have labels : names b.1 = (names w.1).map f := by
    have x := congrArg (fun s : State => names s.1) eq
    have blank_names (u : Row) : names (u.map blankCell) = names u := by
      simp [names,List.map_map,blankCell,Function.comp_def]
    simpa only [blank,Rauzy.rename,names_paint,blank_names] using x.symm
  refine ⟨b,⟨_,_,ht,hb,model⟩,vb,cb,?_⟩
  rw [labels]
  simp only [Rauzy.rename,names_paint]
  exact perm.map f

/-- A reference sign can be chosen independently for the common pair.
Both orientations yield the same pair of pins in the shared frame. -/
theorem align (vs : Proper s) (vt : Proper t) (len : s.1.length = t.1.length)
    (hi : Other s i) (hj : Other t j) (_ds : Displays F m s) (dt : Displays F n t)
    (a : n j e = m i false) (b : n j (!e) = m i true) :
    ∃ v o, Equivalent t v ∧ (names s.1).Perm (names v.1) ∧ Displays F o v ∧ o i = m i ∧
      Other v i ∧ (Cuttable t j → Cuttable v i) := by
  obtain ⟨f,hf,sf,eq,perm⟩ := Align.match_names vs vt len hi.1 hj.1
  let d := fun x => if x = j then e else false
  obtain ⟨o,disp,pin⟩ := Align.display dt f d hf sf
  refine ⟨_,o,⟨f,d,hf,sf,rfl⟩,?_,disp,?_,?_,?_⟩
  · simpa only [rename,names_paint] using perm
  · funext z
    have hit : o i z = n j (z != e) := by simpa [eq,d] using pin j z
    rw [hit]
    cases z
    · simpa using a
    · simpa using b
  · rw [←eq]; exact Align.nonhead vt hj f d hf
  · intro cut
    rw [←eq]
    exact cut.rename vt hj f d hf sf

theorem Cuttable.other (c : Cuttable s i) (v : Proper s) : Other s i := by
  obtain ⟨u,p,w,_,perm⟩ := c
  have ex := p.embedding v w
  have miss := (List.nodup_cons.mp (perm.nodup v.1.1)).1
  refine ⟨perm.mem_iff.mpr List.mem_cons_self,?_,?_⟩
  · rintro rfl
    rw [ex.x] at miss
    exact miss (x_mem w)
  · rintro rfl
    rw [ex.y] at miss
    exact miss (y_mem w)

/-- Alignment when the two smaller projections are already available. -/
theorem align_cuttable (vs : Proper s) (vt : Proper t) (cs : Cuttable s i) (ct : Cuttable t j)
    (ds : Displays F m s) (dt : Displays F n t)
    (a : n j e = m i false) (b : n j (!e) = m i true) :
    ∃ v o, Equivalent t v ∧ (names s.1).Perm (names v.1) ∧ Displays F o v ∧ o i = m i ∧
      Other v i ∧ Cuttable v i := by
  have size := ds.top.length_eq.trans dt.top.length_eq.symm
  rw [gaps_length,gaps_length] at size
  obtain ⟨v,o,eq,perm,d,atPair,other,cut⟩ :=
    align vs vt (by omega) (cs.other vs) (ct.other vt) ds dt a b
  exact ⟨v,o,eq,perm,d,atPair,other,cut ct⟩

end Qwe.Rauzy.Seven
