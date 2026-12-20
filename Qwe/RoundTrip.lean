import Qwe.GapLabels
import Qwe.Lift

/-! Round trips in §6.2. The word of winning rows can be replayed from
any equivalent pair after the gaps are forgotten. Backward uniqueness
of each directed step makes the return exact, including variable names,
signs, and directed gaps. The counting bound here is intentionally crude. -/
namespace Qwe.Rauzy

def blankCell (x : Cell) : Cell := {x with gap := []}
def blank (s : State) : State := (s.1.map blankCell,s.2.map blankCell)
def Bare (s t : State) : Prop := Equivalent (blank s) (blank t)

namespace Round
variable {s t u v : State} {a b : Act} {as bs : List Act}

private theorem blank_rename (f : Nat → Nat) (d : Nat → Bool) (s : State) :
    blank (rename f d s) = rename f d (blank s) := by
  simp [rename,blank,List.map_map,Function.comp_def,paint,blankCell]

private theorem blank_fill (F : GapMap) (s : State) : blank (fill F s) = blank s := by
  simp [fill,blank,List.map_map,Function.comp_def,fillCell,blankCell]

private theorem tag_blank (s : State) : tagged (blank s) = tagged s := by
  simp [tagged,blank,List.map_map,Function.comp_def,labelCell,blankCell]

/-- Replay after transporting the variable names and reference signs.
No conditions on the actual gap contents are imposed. -/
theorem replay (p : Path s as t) (v : Valid s) (vu : Valid u) (h : Bare s u) :
    ∃ z bs, Path u bs z ∧ bs.map Prod.fst = as.map Prod.fst ∧ Bare t z := by
  obtain ⟨f,d,hf,sf,e⟩ := h
  obtain ⟨bs,q,eq⟩ := p.transport hf d
  have r : Path (fill (contents (rename f d s)) (tagged (rename f d s))) bs (rename f d t) := by
    rw [fill_tagged (v.rename hf d)]
    exact q
  obtain ⟨w,path,out⟩ := unfill_path _ r
  rw [← tag_blank (rename f d s),blank_rename,e,tag_blank] at path
  have go := path.fill (contents u)
  rw [fill_tagged vu] at go
  refine ⟨_,bs,go,eq,f,d,hf,sf,?_⟩
  rw [← blank_rename,← out,blank_fill,blank_fill]

private theorem idx {i : Nat} {x : Cell} {u v : Row}
    (nd : (names (u ++ x::v)).Nodup) (key : x.name = i) :
    (names (u ++ x::v)).idxOf i = u.length := by
  subst i
  unfold names at nd ⊢
  rw [List.map_append,List.nodup_append] at nd
  have fresh : x.name ∉ u.map Cell.name :=
    fun m => nd.2.2 _ m _ (List.mem_cons_self ..) rfl
  rw [List.map_append,List.idxOf_append,ite_eq_right fresh,List.map_cons,List.idxOf_cons_self,
    Nat.zero_add,List.length_map]

private theorem focus {p q l r : Row} {x y : Cell}
    (nd : (names (p ++ x::l)).Nodup) (same : x.name = y.name)
    (e : p ++ x::l = q ++ y::r) : p = q ∧ x = y ∧ l = r := by
  have nd' := e ▸ nd
  have j := idx nd same
  rw [e,idx nd' rfl] at j
  obtain ⟨a,c⟩ := List.append_inj e j.symm
  exact ⟨a,List.cons.inj c⟩


private theorem undo {r l m z : Row} (one : Win r l z) (two : Win r m z)
    (nd : (names z).Nodup) : l = m := by
  cases one with
  | @pos x y g w p c diff =>
    rw [show p ++ y :: ⟨x.name,x.sign,g⟩ :: c =
      (p ++ [y]) ++ ⟨x.name,x.sign,g⟩ :: c by simp] at two nd
    generalize eq : (p ++ [y]) ++ ⟨x.name,x.sign,g⟩ :: c = z at two
    cases two with
    | @pos _ a h _ q d ne =>
      rw [show q ++ a :: ⟨x.name,x.sign,h⟩ :: d =
        (q ++ [a]) ++ ⟨x.name,x.sign,h⟩ :: d by simp] at eq
      obtain ⟨b,e,rfl⟩ := focus nd (by rfl) eq
      obtain ⟨rfl,by'⟩ := List.append_inj b (by have := congrArg List.length b; simpa using this)
      cases by'
      cases e
      rfl
    | @neg _ a h _ q d ne =>
      obtain ⟨_,e,_⟩ := focus nd (by rfl) eq
      have bad : x.sign = !x.sign := congrArg Cell.sign e
      exact False.elim ((show ∀ b : Bool, b ≠ !b by decide) _ bad)
  | @neg x y g w p c diff =>
    generalize eq : p ++ ⟨x.name,!x.sign,Signed.bar y.gap⟩ :: ⟨y.name,!y.sign,g⟩ :: c = z at two
    cases two with
    | @pos _ a h _ q d ne =>
      rw [show q ++ a :: ⟨x.name,x.sign,h⟩ :: d =
        (q ++ [a]) ++ ⟨x.name,x.sign,h⟩ :: d by simp] at eq
      obtain ⟨_,e,_⟩ := focus nd (by rfl) eq
      have bad : x.sign = !x.sign := (congrArg Cell.sign e).symm
      exact False.elim ((show ∀ b : Bool, b ≠ !b by decide) _ bad)
    | @neg _ a h _ q d ne =>
      obtain ⟨rfl,e,j⟩ := focus nd (by rfl) eq
      have gaps : y.gap = a.gap := by simpa using congrArg Signed.bar (congrArg Cell.gap e)
      rcases a with ⟨i,f,k⟩
      rcases y with ⟨b,s,n⟩
      simp only [List.cons.injEq,Cell.mk.injEq,Bool.not_eq_eq_eq_not,Bool.not_not] at j
      dsimp only at gaps
      grind


private theorem undo_move (p : Move s a u) (q : Move t b u) (valid : Valid u)
    (side : a.1 = b.1) : s = t := by
  have x := p.1
  have y := q.1
  rw [← side] at y
  generalize a.1 = i at x y
  cases x with
  | top h _ =>
    cases y with
    | top k _ => exact congrArg (fun z => (_,z)) (undo h k (valid.2.nodup valid.1))
  | bottom h _ =>
    cases y with
    | bottom k _ => exact congrArg (fun z => (z,_)) (undo h k valid.1)

/-- Direction and terminal state uniquely reconstruct a path's source. -/
theorem undo_path (p : Path s as u) (q : Path t bs u) (v : Valid s)
    (eq : as.map Prod.fst = bs.map Prod.fst) : s = t := by
  induction p generalizing t bs with
  | nil => cases q <;> simp_all
  | cons one _ ih =>
    cases q with
    | nil => cases eq
    | cons two rest =>
      obtain ⟨side,tail⟩ := List.cons.inj eq
      have same := ih rest (one.valid v) tail
      subst_vars
      exact undo_move one two (one.valid v) side

/-! Finite ambient space. Every available gap is a signed copy of one
of the original gaps, including empty gaps and coincident gap contents. -/

def available (s : State) :=
  (s.1 ++ s.2).flatMap (fun x => [x.gap,Signed.bar x.gap])

private theorem available_flip (s : State) (g : Signed.Row) :
    Signed.bar g ∈ available s ↔ g ∈ available s := by
  have f (w : Signed.Row) (m : w ∈ available s) : Signed.bar w ∈ available s := by
    obtain ⟨x,h,e⟩ := List.mem_flatMap.mp m
    refine List.mem_flatMap.mpr ⟨x,h,?_⟩
    simp at e
    rcases e with rfl | rfl <;> simp
  exact ⟨fun m => by simpa using f _ m,f _⟩

private theorem available_start (s : State) :
    OnGaps (· ∈ available s) s.1 ∧ OnGaps (· ∈ available s) s.2 := by
  constructor
  · exact fun x m => List.mem_flatMap.mpr ⟨x,List.mem_append.mpr (.inl m),List.mem_cons_self ..⟩
  · exact fun x m => List.mem_flatMap.mpr ⟨x,List.mem_append.mpr (.inr m),List.mem_cons_self ..⟩

def cells (s : State) : Row :=
  (names s.1).flatMap fun i =>
    (available s).flatMap fun g => [⟨i,false,g⟩,⟨i,true,g⟩]

private theorem allowed {r : Row} (p : (names s.1).Perm (names r))
    (q : OnGaps (· ∈ available s) r) : r ⊆ cells s := by
  intro x m
  have h := p.mem_iff.mpr (List.mem_map_of_mem m)
  refine List.mem_flatMap.mpr ⟨x.name,h,List.mem_flatMap.mpr ⟨_,q _ m,?_⟩⟩
  rcases x with ⟨i,b,g⟩
  cases b <;> simp

private theorem length_uniform {X Y : Type} (l : List X) (f : X → List Y) (n : Nat)
    (h : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def rows (pool : Row) : Nat → List Row
  | 0 => [[]]
  | n+1 => pool.flatMap (fun c => (rows pool n).map (List.cons c))

private theorem rows_length (pool : Row) (n : Nat) : (rows pool n).length = pool.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows,length_uniform _ _ (pool.length ^ n) (by simp [ih]),Nat.pow_succ,Nat.mul_comm]

private theorem rows_mem {pool r : Row} (h : r ⊆ pool) : r ∈ rows pool r.length := by
  induction r with
  | nil => exact List.mem_cons_self ..
  | cons c r ih =>
    have sub : r ⊆ pool := fun _ m => h (List.mem_cons_of_mem _ m)
    rw [List.length_cons,rows]
    exact List.mem_flatMap.mpr ⟨c,h (List.mem_cons_self ..),List.mem_map_of_mem (ih sub)⟩


def ambient (s : State) : List State :=
  let pool := rows (cells s) s.1.length
  pool.flatMap fun a => pool.map (Prod.mk a)

/-- There are n names, two reference signs and at most 4n directed
gaps to choose from in each of the 2n positions. -/
def bound (n : Nat) := (n * (4*n*2)) ^ (n+n)

theorem count (v : Valid s) : (ambient s).length = bound s.1.length := by
  have len : s.2.length = s.1.length := by simpa [names] using v.2.length_eq.symm
  have avail : (available s).length = 4 * s.1.length := by
    rw [available,length_uniform _ _ 2 (by intros; rfl),List.length_append,len]
    omega
  have pool : (cells s).length = s.1.length * (4 * s.1.length * 2) := by
    unfold cells
    rw [length_uniform _ _ (4 * s.1.length * 2),names,List.length_map]
    intro i
    rw [length_uniform _ _ 2 (by intros; rfl),avail]
  unfold ambient
  dsimp only
  rw [length_uniform _ _ (rows (cells s) s.1.length).length (by simp),rows_length,pool,
    bound,Nat.pow_add]

theorem covers (v : Valid s) (p : Path s as t) : t ∈ ambient s := by
  obtain ⟨left,right⟩ := (p.gaps _ (available_flip s)).mp (available_start s)
  have first := rows_mem (allowed p.order.1 left)
  have second := rows_mem (allowed (v.2.trans p.order.2) right)
  rw [← p.length] at first
  have len : t.2.length = s.1.length := by
    simpa [names] using (v.2.trans p.order.2).length_eq.symm
  rw [len] at second
  exact List.mem_flatMap.mpr ⟨_,first,List.mem_map_of_mem second⟩

def At (s t : State) := Valid t ∧ Bare s t ∧ ∃ as, Path s as t

def Copy (as : List Act) (s t : State) :=
  ∃ bs, Path s bs t ∧ bs.map Prod.fst = as.map Prod.fst

private theorem next (p : Path s as t) (v : Valid s) (h : Bare s t) (x : {u // At s u}) :
    ∃ y : {u // At s u}, Copy as x.val y.val := by
  obtain ⟨u,vu,hu,k,q⟩ := x
  obtain ⟨z,bs,r,eq,hz⟩ := replay p v vu hu
  have f : At s z := ⟨r.valid vu,Equivalent.trans h hz,_,q.append r⟩
  exact ⟨⟨z,f⟩,bs,r,eq⟩

private theorem copy_injective {u v z : State} (p : Copy as u z) (q : Copy as v z)
    (ok : Valid u) : u = v := by
  obtain ⟨_,p,e⟩ := p
  obtain ⟨_,q,f⟩ := q
  exact undo_path p q ok (e.trans f.symm)


private theorem finite_return (run : Nat → State) (v : Valid s)
    (start : run 0 = s) (ok : ∀ i, At s (run i))
    (go : ∀ i, Copy as (run i) (run (i+1))) :
    ∃ k, 0 < k ∧ k ≤ bound s.1.length ∧ run k = s := by
  let n := bound s.1.length
  by_cases ret : ∃ k, 0 < k ∧ k ≤ n ∧ run k = s
  · exact ret
  have injective (i j) (hi : i ≤ n) (hj : j ≤ n) (same : run i = run j) : i = j := by
    induction i generalizing j with
    | zero =>
      by_cases h : j = 0
      · exact h.symm
      · exact False.elim (ret ⟨j,Nat.pos_of_ne_zero h,hj,same.symm.trans start⟩)
    | succ i ih =>
      cases j with
      | zero => exact False.elim (ret ⟨i+1,Nat.succ_pos _,hi,same.trans start⟩)
      | succ j =>
        have first := go i
        rw [same] at first
        have eq := copy_injective first (go j) (ok i).1
        exact congrArg Nat.succ (ih j (by omega) (by omega) eq)
  let l := (List.range (n+1)).map run
  have nd : l.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj eq
    simp only [l,List.length_map,List.length_range] at hi hj
    simp only [l,List.getElem_map,List.getElem_range] at eq
    exact injective i j (by omega) (by omega) eq
  have sub : l ⊆ ambient s := by
    intro z m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,p⟩ := (ok i).2.2
    exact covers v p
  have cap := nd.length_le_of_subset sub
  rw [count v] at cap
  simp [l,n] at cap
  omega

/-- Record the repeated winning word independently of changes of
names and inherited reference signs. -/
inductive Repeats (as : List Act) : Nat → State → State → Prop where
  | nil (u : State) : Repeats as 0 u u
  | next {k : Nat} {u v z : State} (p : Repeats as k u v) (q : Copy as v z) :
      Repeats as (k+1) u z

theorem Repeats.realise {k : Nat} (p : Repeats as k s t) :
    ∃ bs, Path s bs t ∧ bs.map Prod.fst = (List.replicate k (as.map Prod.fst)).flatten ∧
      runs bs ≤ k * runs as := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl,Nat.zero_le _⟩
  | @next k u v z _ q ih =>
    obtain ⟨bs,p,e,h⟩ := ih
    obtain ⟨cs,r,f⟩ := q
    refine ⟨_,p.append r,?_,?_⟩
    · rw [List.map_append,e,f,List.replicate_succ',List.flatten_append]
      simp
    · rw [Nat.succ_mul]
      exact Nat.le_trans (runs_append_le bs cs) (Nat.add_le_add h (Nat.le_of_eq (runs_eq f)))


/-- Start with the specified path itself, then replay with renamed
variables and new gap contents. The final state is literally the original. -/
theorem return_to_source (p : Path s as t) (v : Valid s) (h : Bare s t) :
    ∃ j, j+1 ≤ bound s.1.length ∧ Repeats as j t s := by
  let advance := fun x => Classical.choose (next p v h x)
  have step (x) : Copy as x.val (advance x).val := Classical.choose_spec (next p v h x)
  let first : {u // At s u} := ⟨t,p.valid v,h,as,p⟩
  let walk : Nat → {u // At s u} := Nat.rec (motive := fun _ => {u // At s u})
    first (fun _ x => advance x)
  let run : Nat → State
    | 0 => s
    | k+1 => (walk k).val
  have ok (i) : At s (run i) := by
    cases i with
    | zero => exact ⟨v,Equivalent.refl _,[],.nil _⟩
    | succ k => exact (walk k).property
  have go (i) : Copy as (run i) (run (i+1)) := by
    cases i with
    | zero => exact ⟨as,p,rfl⟩
    | succ k => exact step (walk k)
  obtain ⟨k,pos,cap,e⟩ := finite_return run v rfl ok go
  cases k with
  | zero => cases pos
  | succ k =>
    have path (j) : Repeats as j t (run (j+1)) := by
      induction j with
      | zero => exact .nil _
      | succ j ih => exact .next ih (go (j+1))
    exact ⟨k,cap,e ▸ path k⟩

end Round

variable {s t : State} {as : List Act}

theorem Path.return_cost (p : Path s as t) (v : Valid s) (h : Bare s t) :
    ∃ j, j+1 ≤ Round.bound s.1.length ∧ ∃ bs,
      Path t bs s ∧ bs.map Prod.fst = (List.replicate j (as.map Prod.fst)).flatten ∧
      runs bs ≤ j * runs as := by
  obtain ⟨j,cap,ret⟩ := Round.return_to_source p v h
  exact ⟨j,cap,ret.realise⟩

theorem Path.round_trip (p : Path s as t) (v : Valid s) (h : Bare s t) :
    ∃ j, 0 < j ∧ j ≤ Round.bound s.1.length ∧ ∃ bs,
      Path t bs s ∧ (as ++ bs).map Prod.fst = (List.replicate j (as.map Prod.fst)).flatten ∧
      runs (as ++ bs) ≤ j * runs as := by
  obtain ⟨j,cap,bs,r,word,cost⟩ := p.return_cost v h
  refine ⟨j+1,Nat.succ_pos _,cap,bs,r,?_,?_⟩
  · rw [List.map_append,word,List.replicate_succ,List.flatten_cons]
  · rw [Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (runs_append_le as bs) (Nat.add_le_add_left cost _)

end Qwe.Rauzy

namespace Qwe.Rauzy
variable {s t : State} {as : List Act}

/-- Even if several gaps have identical contents, one repetition count
works for *all* assignments of signed contents to the individual labels. -/
theorem Path.round_trip_labels (p : Path s as t) (v : Valid s) (h : Bare s t) :
    ∃ j, 0 < j ∧ j ≤ Round.bound s.1.length ∧ ∃ z bs,
      Rauzy.fill (contents s) z = t ∧
      (as ++ bs).map Prod.fst = (List.replicate j (as.map Prod.fst)).flatten ∧
      runs (as ++ bs) ≤ j * runs as ∧
      ∀ F, Path (Rauzy.fill F (tagged s)) as (Rauzy.fill F z) ∧ Path (Rauzy.fill F z) bs (Rauzy.fill F (tagged s)) := by
  have start : Path (Rauzy.fill (contents s) (tagged s)) as t := by rw [fill_tagged v]; exact p
  obtain ⟨z,q,e⟩ := unfill_path _ start
  have bare : Bare (tagged s) z := by
    unfold Bare
    have r : blank (tagged s) = blank s := by
      rw [← Round.blank_fill (contents s) (tagged s),fill_tagged v]
    rw [r,← Round.blank_fill (contents s) z,e]
    exact h
  have good : Valid (tagged s) := by simpa [Valid,tagged] using v
  obtain ⟨j,pos,cap,bs,r,w,le⟩ := q.round_trip good bare
  exact ⟨j,pos,by simpa [tagged] using cap,z,bs,e,w,le,fun F => ⟨q.fill F,r.fill F⟩⟩

/-- A round trip on the projection gives a round trip on the full
pair with the same run bound, regardless of the number of deleted names. -/
theorem Path.round_trip_lift (p : Path s as t) (v : Valid s) (h : Bare s t)
    (d : Expansion) (big : Valid (expandState d s)) :
    ∃ bs cs, Path (expandState d s) bs (expandState d t) ∧
      Path (expandState d t) cs (expandState d s) ∧
      runs bs = runs as ∧ runs (bs ++ cs) ≤ Round.bound s.1.length * runs as := by
  obtain ⟨j,cap,es,q,_,le⟩ := p.return_cost v h
  obtain ⟨bs,r,e,_⟩ := p.lift d big
  obtain ⟨cs,g,f,_⟩ := q.lift d (r.valid big)
  refine ⟨bs,cs,r,g,e,Nat.le_trans (runs_append_le bs cs) ?_⟩
  rw [e,f]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ cap)
  rw [Nat.succ_mul]
  omega

end Qwe.Rauzy
