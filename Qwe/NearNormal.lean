import Qwe.NearRigid

/-! The last two normal forms in §14.4. A direct traversal replaces
the cycle calculation for these forms. The middle word is arbitrary. -/
namespace Qwe.Rauzy.Near
open Diagram Marked

def A : Cell := ⟨0,false,[]⟩
def Z : Cell := ⟨1,false,[]⟩
def B₀ : Cell := ⟨2,false,[]⟩
def B₁ : Cell := ⟨2,true,[]⟩
def C₀ : Cell := ⟨3,false,[]⟩
def C₁ : Cell := ⟨3,true,[]⟩
def D : Cell := ⟨4,false,[]⟩

def normal (z : Bool) (u : Row) : State :=
  (A :: ((if z then [Z] else []) ++ B₀ :: (u ++ [C₀,D])),
   D :: ((if z then [Z] else []) ++ B₁ :: (u.reverse ++ [C₁,A])))

variable {F : Frame} {s t w : State} {m n l : Place} {f g : Point → Point}
    {p q : Point} {u v : Row} {P : Point → Prop} {x : Cell} {z : Bool}

private def Line (m : Place) (P : Point → Prop) (p : Point) (u : Row) :=
  ∀ a ∈ gaps m p u, (P a.1 ↔ P a.2.1)

private theorem Line.head (h : Line m P p (x :: u)) :
    P (exit m x) ↔ P (initial m p u) := h _ List.mem_cons_self

private theorem Line.tail (h : Line m P p (x :: u)) : Line m P p u :=
  fun _ hit => h _ (List.mem_append_right _ hit)

private theorem Line.append (h : Line m P p (u ++ v)) :
    Line m P (initial m p v) u ∧ Line m P p v := by
  unfold Line at h; rw [gaps_append] at h
  exact ⟨fun _ hit => h _ (List.mem_append_left _ hit),
    fun _ hit => h _ (List.mem_append_right _ hit)⟩

private theorem start_append (m : Place) (p : Point) (u v : Row) :
    initial m p (u ++ v) = initial m (initial m p v) u := by
  cases u <;> rfl

private theorem reverse_word (up : Line m P p u) (dn : Line m P q u.reverse)
    (first : P (initial m p u)) (last : P q) :
    ∀ i ∈ names u, ∀ b, P (m i b) := by
  induction u generalizing q with
  | nil => simp [names]
  | cons c u ih =>
    rw [List.reverse_cons] at dn
    have a : P (m c.name c.sign) := first
    have b : P (m c.name (!c.sign)) := dn.append.2.head.mpr last
    intro i hi k
    rcases List.mem_cons.mp hi with rfl|mem
    · rcases (show k = c.sign ∨ k = !c.sign by cases k <;> cases c.sign <;> decide) with h|h
      · rw [h]; exact a
      · rw [h]; exact b
    exact ih up.tail dn.append.1 (up.head.mp b) a _ mem _

private theorem pins (up : Line m P p (normal z u).1) (dn : Line m P p (normal z u).2)
    (rt : P p) (st : P (m 0 false)) (meet : m 0 false = m 4 false)
    (extra : z = true → P (m 1 true)) :
    ∀ i ∈ names (normal z u).1, ∀ b, P (m i b) := by
  have main : Line m P p (B₀ :: (u ++ [C₀,D])) ∧
      Line m P p (B₁ :: (u.reverse ++ [C₁,A])) := by
    cases z
    · exact ⟨up.tail,dn.tail⟩
    exact ⟨up.tail.tail,dn.tail.tail⟩
  have h4 : P (m 4 false) := meet ▸ st
  have a : P (m 0 true) := main.2.tail.append.2.tail.head.mpr rt
  have d : P (m 4 true) := main.1.tail.append.2.tail.head.mpr rt
  have c : P (m 3 true) := main.1.tail.append.2.head.mpr h4
  have c' : P (m 3 false) := main.2.tail.append.2.head.mpr st
  have anchors : P (m 2 false) ∧ P (m 2 true) ∧ (z = true → P (m 1 false)) := by
    cases z
    · exact ⟨up.head.mp a,dn.head.mp d,by simp⟩
    · exact ⟨up.tail.head.mp (extra rfl),dn.tail.head.mp (extra rfl),fun _ => up.head.mp a⟩
  have first := main.1.head.mp anchors.2.1
  rw [start_append] at first
  have middle := reverse_word main.1.tail.append.1 main.2.tail.append.1 first c
  intro i hi b
  have k : i = 0 ∨ (i = 1 ∧ z = true) ∨ i = 2 ∨ i ∈ names u ∨ i = 3 ∨ i = 4 := by
    cases z <;> simpa [normal,A,Z,B₀,C₀,D,names] using hi
  rcases k with rfl|⟨rfl,hz⟩|rfl|mem|rfl|rfl
  · cases b <;> assumption
  · cases b; exact anchors.2.2 hz; exact extra hz
  · cases b; exact anchors.1; exact anchors.2.1
  · exact middle i mem b
  · cases b <;> assumption
  · cases b <;> assumption

private theorem lines (d : Displays F m s) (h : blank s = normal z u)
    (prop : ∀ {x y}, Connected F x y → (P x ↔ P y)) :
    Line m P F.root (normal z u).1 ∧ Line m P F.root (normal z u).2 := by
  have build {r : Row} (e : gaps m F.root r ⊆ F.top ++ F.bottom) :
      Line m P F.root (r.map blankCell) := by
    intro a hit
    have eq : endpoints (gaps m F.root r) = endpoints (gaps m F.root (r.map blankCell)) := by
      have map : r.map blankCell = (r.map blankCell).map blankCell := by
        simp [blankCell,List.map_map,Function.comp_def]
      have rfl' := Rigid.transfer (m := m) (n := m) (f := id) (z := F.root)
        map rfl (fun _ _ _ => rfl)
      simpa using rfl'
    have edge : (a.1,a.2.1) ∈ endpoints (gaps m F.root r) := by
      rw [eq]; exact List.mem_map_of_mem (f := fun q : Arc => (q.1,q.2.1)) hit
    obtain ⟨⟨x,y,w⟩,mem,he⟩ := List.mem_map.mp edge
    obtain ⟨hx,hy⟩ := Prod.mk.inj (show (x,y) = (a.1,a.2.1) from he)
    rw [←hx,←hy]
    exact prop (.edge (e mem))
  rw [←h]
  exact ⟨build (fun _ m => List.mem_append_left _ (d.top.mem_iff.mp m)),
    build (fun _ m => List.mem_append_right _ (d.bottom.mem_iff.mp m))⟩

def Model (F : Frame) (z : Bool) (u : Row) (p : Point) (s : State) :=
  Proper s ∧ blank s = normal z u ∧
    ∃ m, Displays F m s ∧ (z = true → initial m F.root s.1 = p)

theorem normal_start (h : blank s = normal z u) (m : Place) (q : Point) :
    initial m q s.1 = m 0 false ∧ initial m q s.2 = m 4 false := by
  have e (r : Row) : initial m q r = initial m q (r.map blankCell) := by cases r <;> rfl
  rw [e s.1,e s.2,show s.1.map blankCell = _ from congrArg Prod.fst h,
    show s.2.map blankCell = _ from congrArg Prod.snd h]
  exact ⟨rfl,rfl⟩

/-- The common start is free if Z is absent. Otherwise its image is
prescribed and the finish of Z is free. -/
def pin (m : Place) (z : Bool) := if z then m 1 true else m 0 false

theorem pin_mem (v : Proper s) (d : Displays F m s) (r : Regular F)
    (h : blank s = normal z u) : pin m z ∈ F.points := by
  have eq : names s.1 = names (normal z u).1 := by
    rw [←h]; simp [names,blank,blankCell,List.map_map,Function.comp_def]
  cases z <;> apply Inversion.pin_points d r v <;> rw [eq] <;> simp [names,normal,A,Z]

theorem normal_unique (r : Regular F) (v : Proper s) (d : Displays F m s)
    (e : Displays F n t) (a : blank s = normal z u) (b : blank t = normal z u)
    (fixed : z = true → initial m F.root s.1 = initial n F.root t.1)
    (eq : pin m z = pin n z) : s = t := by
  obtain ⟨f,h⟩ := align d r v e (a.trans b.symm)
  have j : Align F s m s m id := ⟨d,rfl,rfl,fun _ _ _ => rfl⟩
  have mt := normal_start a m F.root
  have nt := normal_start b n F.root
  have first : f (m 0 false) = n 0 false := by simpa only [mt.1,nt.1] using h.start
  have agree : id (m 0 false) = f (m 0 false) := by
    rw [first]; cases z
    · exact eq
    · exact mt.1.symm.trans ((fixed rfl).trans nt.1)
  have same : names s.1 = names (normal z u).1 := by
    rw [←a]; simp [names,blank,blankCell,List.map_map,Function.comp_def]
  have last : z = true → id (m 1 true) = f (m 1 true) := by
    rintro rfl
    rw [h.pins _ (by rw [same]; simp [names,normal,Z])]
    exact eq
  have pass := lines d a (fun k => j.propagate h d v r k)
  have all := pins pass.1 pass.2 h.root.symm agree (mt.1.symm.trans (d.meet.trans mt.2)) last
  apply j.equal h v r _ d v
  intro x hx
  rcases Inversion.point_cases d hx with rfl | ⟨i,hi,k,rfl⟩
  · exact h.root.symm
  exact all _ (same ▸ hi) _


/-- The two marked endpoints meet every component outside the root cycle. -/
theorem covers (d : Displays F m s) (h : blank s = normal true u)
    (mem : p ∈ F.points) (out : ¬Connected F F.root p) :
    ∃ b, Connected F (pin m b) p := by
  let P := fun x => Connected F F.root x ∨ Connected F (m 0 false) x ∨ Connected F (m 1 true) x
  have along {x y} (k : Connected F x y) (a : P x) : P y := by
    rcases a with hx|hx|hx
    · exact .inl (hx.trans k)
    · exact .inr (.inl (hx.trans k))
    · exact .inr (.inr (hx.trans k))
  have ls := lines (P := P) d h (fun k => ⟨along k,along k.symm⟩)
  have a := normal_start h m F.root
  have all := pins ls.1 ls.2 (.inl (.self _)) (.inr (.inl (.self _)))
    (a.1.symm.trans (d.meet.trans a.2)) (fun _ => .inr (.inr (.self _)))
  have same : names s.1 = names (normal true u).1 := by
    rw [←h]; simp [names,blank,blankCell,List.map_map,Function.comp_def]
  rcases Inversion.point_cases d mem with rfl | ⟨i,hi,k,rfl⟩
  · exact False.elim (out (.self _))
  rcases all i (same ▸ hi) k with hx|hx|hx
  · exact False.elim (out hx)
  · exact ⟨false,hx⟩
  · exact ⟨true,hx⟩

end Qwe.Rauzy.Near
