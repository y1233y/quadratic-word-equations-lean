import Qwe.BackBoard

/-!
# Drawing a common solution as disjoint paths (§4.4)

Allocate a separate interval of vertex numbers to each word and a separate
interval of edge numbers to its letters. A signed letter orients its two
tips. A word of length zero still receives a single vertex, shared by
its two constant ends.
-/
namespace Qwe.Dual
namespace Drawing

def Agrees (g h : Graph) (n : Nat) :=
  ∀ i, n ≤ i → g.lab i = h.lab i ∧ g.name i = h.name i ∧ g.tip i = h.tip i

def Safe (g : Graph) (n e : Nat) :=
  n ≤ e ∧ (∀ d, n ≤ g.tip e d) ∧ g.lab (g.tip e false) = g.lab (g.tip e true)

theorem above {n k i : Nat} (m : i ∈ List.range' n k) : n ≤ i ∧ i < n + k := by
  obtain ⟨j,lt,rfl⟩ := List.mem_range'.mp m
  simp only [Nat.one_mul]
  omega

variable {g h : Graph} {n e : Nat}

theorem protect (same : Agrees g h n) (ok : Safe h n e) : Safe g n e := by
  obtain ⟨le,tips,eq⟩ := ok
  unfold Safe
  rw [(same e le).2.2, (same _ (tips false)).1, (same _ (tips true)).1]
  exact ⟨le,tips,eq⟩

theorem protectTrack (same : Agrees g h n)
    {a b : Nat} {w : List Signed.Letter} {vs es : List Nat}
    (p : Track h a b w vs es) (low : ∀ i ∈ es, n ≤ i) : Track g a b w vs es := by
  induction p with
  | single => exact .single _
  | @step a b c x e d w vs es name l r _ ih =>
    have guard := same e (low e List.mem_cons_self)
    exact .step (guard.2.1.trans name) (by rw [guard.2.2,l]) (by rw [guard.2.2,r])
      (ih fun i m => low i (List.mem_cons_of_mem _ m))

def paint (h : Graph) (n c x : Nat) (d : Bool) : Graph where
  lab i := if i = n then c else h.lab i
  name i := if i = n then x else h.name i
  tip i := if i = n then (fun b => if b = d then n else n+1) else h.tip i

theorem keep (h : Graph) (n c x : Nat) (d : Bool) :
    Agrees (paint h n c x d) h (n+1) := by
  intro i hi
  have ne : i ≠ n := by omega
  simp [paint,ne]

/-- A fresh path occupies the vertices n through n+|w|, inclusive.
    Graph data above this interval are preserved. -/
theorem line (g : Graph) (n c : Nat) (w : List Signed.Letter) :
    ∃ h : Graph, Agrees h g (n + w.length + 1) ∧
      Track h n (n + w.length) w (List.range' n (w.length + 1)) (List.range' n w.length) ∧
      h.lab n = c ∧ h.lab (n + w.length) = c ∧
      ∀ e ∈ List.range' n w.length, Safe h n e := by
  induction w generalizing n with
  | nil =>
    exact ⟨paint g n c 0 false,keep _ _ _ _ _,.single _,by simp [paint],
      by simp [paint],by simp⟩
  | cons l w ih =>
    rcases l with ⟨x,d⟩
    obtain ⟨h,agree,tr,first,last,safe⟩ := ih (n+1)
    let a := paint h n c x d
    have fix : Agrees a h (n+1) := keep _ _ _ _ _
    have hd : a.lab n = c := by simp [a,paint]
    have next : a.lab (n+1) = c := (fix _ (Nat.le_refl _)).1.trans first
    have last' : a.lab (n+1+w.length) = c := (fix _ (by omega)).1.trans last
    have tr' := protectTrack fix tr (fun _ m => (above m).1)
    have endEq : n + ((x,d)::w).length = n+1+w.length := by simp; omega
    refine ⟨a,?_,?_,hd,by rw [endEq]; exact last',?_⟩
    · intro i hi
      rw [endEq] at hi
      have l := fix _ (show n+1 ≤ i by omega)
      have r := agree _ hi
      exact ⟨l.1.trans r.1,l.2.1.trans r.2.1,l.2.2.trans r.2.2⟩
    · rw [endEq,List.length_cons,List.range'_succ,List.range'_succ (n := w.length)]
      exact .step (by simp [a,paint]) (by simp [a,paint]) (by cases d <;> simp [a,paint]) tr'
    · intro e m
      rw [List.length_cons,List.range'_succ] at m
      rcases List.mem_cons.mp m with rfl | m
      · refine ⟨Nat.le_refl _,?_,?_⟩
        · intro b
          simp [a,paint]
          split <;> omega
        · have at0 : a.tip e false = (if false = d then e else e+1) := by simp [a,paint]
          have at1 : a.tip e true = (if true = d then e else e+1) := by simp [a,paint]
          rw [at0,at1]
          cases d <;> simp [hd,next]
      · obtain ⟨le,tip,eq⟩ := protect fix (safe e m)
        exact ⟨by omega,fun b => by have := tip b; omega,eq⟩

def terminals (p : Paired) := (side false p).flatMap Reading.ends

def Matches (letter : CTag → Nat) (p : Paired) :=
  ∀ q ∈ p, q.1.l = q.2.l ∧ q.1.r = q.2.r ∧ letter q.1.l = letter q.1.r

theorem disjoint {m k : Nat} {t : List Nat}
    (lim : k ≤ m) (nd : t.Nodup) (lo : ∀ v ∈ t, n+m ≤ v) :
    (List.range' n k ++ t).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range',nd,?_⟩
  intro i mi j mj
  have high := (above mi).2
  have low := lo _ mj
  omega

theorem board (p : Paired) (z : Signed.Assignment) (n : Nat)
    (nc : (terminals p).Nodup) {label : CTag → Nat} (same : Matches label p)
    (sol : Signed.Solves z (equations p)) :
    ∃ b : Board (terminals p) p z label,
      (∀ v ∈ b.paths.flatMap Sheet.vs, n ≤ v) ∧
      (∀ e ∈ b.paths.flatMap Sheet.es, Safe b.g n e) ∧
      (∀ c ∈ terminals p, n ≤ b.mark c) := by
  induction p generalizing n with
  | nil =>
    let b : Board (terminals []) [] z label :=
      { g := ⟨fun _ => 0,fun _ => 0,fun _ _ => 0⟩
        mark := fun _ => 0
        paths := []
        eq := rfl
        ndV := .nil
        ndE := .nil
        len := rfl
        same := by simp
        lab := by intro c m; contradiction
        track := by simp }
    exact ⟨b,by simp [b],by simp [b],by intro c m; contradiction⟩
  | cons q p ih =>
    change (q.1.l :: q.1.r :: terminals p).Nodup at nc
    rw [List.nodup_cons,List.mem_cons,List.nodup_cons] at nc
    have diff : q.1.r ≠ q.1.l := fun e => nc.1 (.inl e.symm)
    have lfree : q.1.l ∉ terminals p := fun m => nc.1 (.inr m)
    have rfree : q.1.r ∉ terminals p := nc.2.1
    obtain ⟨left,right,letter⟩ := same q List.mem_cons_self
    have pair : Signed.expand z q.1.row = Signed.expand z q.2.row :=
      sol (q.1.row,q.2.row) List.mem_cons_self
    let w := Signed.expand z q.1.row
    let N := n + w.length + 1
    obtain ⟨old,ov,oe,om⟩ := ih N nc.2.2 (fun i hi => same i (List.mem_cons_of_mem _ hi))
      (fun e he => sol e (List.mem_cons_of_mem _ he))
    obtain ⟨g,fix,path,hl,hr,safe⟩ := line old.g n (label q.1.l) w
    let mark : CTag → Nat := fun c =>
      if c = q.1.l then n else if c = q.1.r then n + w.length else old.mark c
    have ml : mark q.1.l = n := by simp [mark]
    have mr : mark q.1.r = n + w.length := by simp [mark,diff]
    have unchanged : ∀ c ∈ terminals p, mark c = old.mark c := by
      intro c m
      have cl : c ≠ q.1.l := fun e => lfree (e ▸ m)
      have cr : c ≠ q.1.r := fun e => rfree (e ▸ m)
      simp [mark,cl,cr]
    let i : Sheet := ⟨q,List.range' n (w.length+1),List.range' n w.length⟩
    let rows := i :: old.paths
    have vnodup : (rows.flatMap Sheet.vs).Nodup := by
      apply disjoint (m := w.length+1) (Nat.le_refl _) old.ndV
      exact ov
    have enodup : (rows.flatMap Sheet.es).Nodup := by
      apply disjoint (m := w.length+1) (Nat.le_succ _) old.ndE
      exact fun e m => (oe e m).1
    have vlo : ∀ v ∈ rows.flatMap Sheet.vs, n ≤ v := by
      intro v mv
      rcases List.mem_append.mp mv with mi | mo
      · exact (above mi).1
      · have h := ov _ mo
        unfold N at h
        omega
    have elo : ∀ e ∈ rows.flatMap Sheet.es, Safe g n e := by
      intro e me
      rcases List.mem_append.mp me with mi | mo
      · exact safe e mi
      · obtain ⟨le,tips,eq⟩ := protect fix (oe e mo)
        exact ⟨by omega,fun b => by have := tips b; omega,eq⟩
    have marking : ∀ c ∈ terminals (q::p), n ≤ mark c ∧ g.lab (mark c) = label c := by
      intro c m
      change c ∈ q.1.l :: q.1.r :: terminals p at m
      simp only [List.mem_cons] at m
      rcases m with rfl | rfl | mt
      · rw [ml]; exact ⟨Nat.le_refl _,hl⟩
      · rw [mr]; exact ⟨by omega,hr.trans letter⟩
      · have le := om c mt
        rw [unchanged c mt]
        exact ⟨by unfold N at le; omega,(fix _ le).1.trans (old.lab c mt)⟩
    have tracks : ∀ a ∈ rows, ∀ b,
        Track g (mark (a.reading b).l) (mark (a.reading b).r)
          (Signed.expand z (a.reading b).row) a.vs a.es := by
      intro a ma b
      rcases List.mem_cons.mp ma with fst | mt
      · subst a
        cases b with
        | false =>
          change Track g (mark q.1.l) (mark q.1.r) w i.vs i.es
          rw [ml,mr]
          exact path
        | true =>
          change Track g (mark q.2.l) (mark q.2.r) (Signed.expand z q.2.row) i.vs i.es
          rw [← left,← right,← pair,ml,mr]
          exact path
      · have qmem : a.q ∈ p := old.eq ▸ List.mem_map_of_mem mt
        have ends : ∀ c ∈ (a.reading b).ends, c ∈ terminals p := by
          intro c mc
          have agree : (a.reading b).ends = a.q.1.ends := by
            obtain ⟨al,ar,_⟩ := same a.q (List.mem_cons_of_mem _ qmem)
            cases b <;> simp [Sheet.reading,Reading.ends,al,ar]
          rw [agree] at mc
          exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,qmem,rfl⟩,mc⟩
        rw [unchanged _ (ends _ List.mem_cons_self),
          unchanged _ (ends _ (List.mem_cons_of_mem _ List.mem_cons_self))]
        apply protectTrack fix (old.track a mt b)
        exact fun e m => (oe e (List.mem_flatMap.mpr ⟨_,mt,m⟩)).1
    have count : (rows.flatMap Sheet.vs).length =
        Signed.H z (equations (q::p)) + (q::p).length := by
      change (List.range' n (w.length+1) ++ old.paths.flatMap Sheet.vs).length =
        (w.length + Signed.H z (equations p)) + (p.length+1)
      rw [List.length_append,List.length_range',old.len]
      omega
    exact ⟨⟨g,mark,rows,by change q :: old.paths.map Sheet.q = _; rw [old.eq],
      vnodup,enodup,count,fun e m => (elo e m).2.2,fun c m => (marking c m).2,tracks⟩,
      vlo,elo,fun c m => (marking c m).1⟩

/-- Decoding only changes the colours of the vertices. -/
theorem decode_track (d : Nat → Nat)
    {a b : Nat} {w : List Signed.Letter} {vs es : List Nat}
    (p : Track g a b w vs es) :
    Track {g with lab := d ∘ g.lab} a b w vs es := by
  induction p with
  | single => exact .single _
  | step name l r _ ih => exact .step name l r ih

end Drawing

theorem draw_board (r : Rows) (cs : List CTag) (xs : List Nat) (bs : Selections)
    (p : Paired) (nc : cs.Nodup) (layout : Layout r cs xs bs p) (z : Signed.Assignment)
    (sol : Signed.Solves z (equations p)) : Nonempty (Board cs p z) := by
  have order : (Drawing.terminals p).Perm cs := layout.ends false
  obtain ⟨label,decode,original,same⟩ := layout.labels
  obtain ⟨b,_,_,_⟩ := Drawing.board p z 0 (order.nodup_iff.mpr nc) (label := label) same sol
  refine ⟨⟨{b.g with lab := decode ∘ b.g.lab},b.mark,b.paths,b.eq,b.ndV,b.ndE,b.len,
    fun e m => congrArg decode (b.same e m),?_,
    fun i m d => Drawing.decode_track decode (b.track i m d)⟩⟩
  exact fun c m => (congrArg decode (b.lab c (order.mem_iff.mpr m))).trans (original c m)

end Qwe.Dual
