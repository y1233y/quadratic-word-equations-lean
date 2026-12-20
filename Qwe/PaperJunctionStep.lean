import Qwe.PaperJunction
import Qwe.PaperInnermost

/-! §8.4. Locate an innermost chord by its two row positions. There
are four possibilities: its parallel edges meet B or C, and the
extra letter can precede or follow this letter on the top row. -/
namespace Qwe.Rauzy.PaperChord.Junction
open Select Promote Near Marked Innermost

variable {P : Board} {e : Nat} {s : State} {l r u w : Row} {a b : Cell}

private theorem pos (nd : (names u).Nodup) (row : u = l ++ a::r) :
    (names u).idxOf a.name = l.length := by
  subst u
  exact last_idx nd

private theorem order (a b c d : Cell) (x y z : Row)
    (nd : (names (a :: (x ++ b :: (y ++ c :: (z ++ [d]))))).Nodup) :
    let ns := names (a :: (x ++ b :: (y ++ c :: (z ++ [d]))))
    ns.idxOf b.name < ns.idxOf c.name ∧ ns.idxOf c.name < ns.idxOf d.name ∧
    ∀ i ∈ ns, ns.idxOf i ≤ ns.idxOf d.name := by
  have p := pos (l := a::x) (a := b) (r := y ++ c::(z ++ [d])) nd rfl
  have q := pos (l := a :: (x ++ b::y)) (a := c) (r := z ++ [d]) nd (by simp)
  have t := pos (l := a :: (x ++ b::(y ++ c::z))) (a := d) (r := []) nd (by simp)
  dsimp only
  rw [p,q,t]
  simp only [List.length_cons,List.length_append]
  refine ⟨by omega,by omega,?_⟩
  intro i m
  have lt := List.idxOf_lt_length_of_mem m
  simp only [names,List.length_map,List.length_cons,List.length_append,List.length_nil] at lt
  unfold names
  omega

private theorem sign (v : Valid s) (ha : a ∈ s.1) (hb : b ∈ s.2) (eq : a.name = b.name) :
    Negative.negative (forget s) a.name = (a.sign != b.sign) := by
  change (signAt s.1 a.name != signAt s.2 a.name) = _
  rw [signAt_mem v.1 ha,eq,signAt_mem (v.2.nodup v.1) hb]

theorem visible (P : Board) (v : Proper P.state) :
    Clear P.state ∧ Shape P.state P.B.name P.C.name := by
  have o := order P.A P.B P.C P.D P.U P.V P.W v.1.1
  have t := order ⟨P.D.name,P.D.sign,P.gD⟩ ⟨P.B.name,!P.B.sign,P.gB⟩
    ⟨P.C.name,!P.C.sign,P.gC⟩ ⟨P.A.name,P.A.sign,P.gA⟩ P.R P.S P.T (v.1.2.nodup v.1.1)
  have h1 : U P.state P.B.name < U P.state P.C.name := o.1
  have h2 : V P.state P.B.name < V P.state P.C.name := t.1
  have h3 : U P.state P.C.name < U P.state (Y P.state) := o.2.1
  have h4 : V P.state P.C.name < V P.state (X P.state) := t.2.1
  have m := (P.partition v.1).1
  simp [Board.base] at m
  have mb : Other P.state P.B.name :=
    ⟨by simp [Mem,Board.state,names],Ne.symm m.1.1,m.2.1.2⟩
  have mc : Other P.state P.C.name :=
    ⟨by simp [Mem,Board.state,names],Ne.symm m.1.2.1,m.2.2⟩
  refine ⟨⟨o.2.2,fun i m => t.2.2 i (v.1.2.mem_iff.mp m)⟩,?_,?_,
    ⟨mb,Nat.lt_trans h1 h3,Nat.lt_trans h2 h4⟩,⟨mc,h3,h4⟩,?_,?_,h1,h2⟩
  · have h := sign (a := P.A) (b := ⟨P.A.name,P.A.sign,P.gA⟩) v.1
      List.mem_cons_self (by simp [Board.state]) rfl
    change ¬Negative.negative (forget P.state) P.A.name = true
    simp [h]
  · have h := sign (a := P.D) (b := ⟨P.D.name,P.D.sign,P.gD⟩) v.1
      (by simp [Board.state]) List.mem_cons_self rfl
    change ¬Negative.negative (forget P.state) P.D.name = true
    simp [h]
  · have h := sign (a := P.B) (b := ⟨P.B.name,!P.B.sign,P.gB⟩) v.1
      (by simp [Board.state]) (by simp [Board.state]) rfl
    simp [Select.Neg,h]
  · have h := sign (a := P.C) (b := ⟨P.C.name,!P.C.sign,P.gC⟩) v.1
      (by simp [Board.state]) (by simp [Board.state]) rfl
    simp [Select.Neg,h]

private theorem at_name (nd : (names u).Nodup) (m : e ∈ names u)
    (row : u = l ++ a::r) (h : (names u).idxOf e = l.length) : a.name = e := by
  have am : a.name ∈ names u := by simp [names,row]
  have eq := (pos nd row).trans h.symm
  exact Classical.byContradiction fun ne => u_ne (s := (u,u)) am m ne eq

private theorem after (nd : (names u).Nodup) (m : e ∈ names u)
    (row : u = l ++ a::(w ++ b::r)) (ne : e ≠ b.name)
    (h : (names u).idxOf e = (names u).idxOf a.name + 1) :
    ∃ x t, w = x::t ∧ x.name = e := by
  rw [pos nd row] at h
  have q : (names u).idxOf e = (l ++ [a]).length := by simp [h]
  rw [show l ++ a::(w ++ b::r) = (l ++ [a]) ++ (w ++ b::r) by simp] at row
  cases w with
  | nil => exact False.elim (ne (at_name nd m row q).symm)
  | cons x t => exact ⟨_,_,rfl,at_name nd m row q⟩

private theorem before (nd : (names u).Nodup) (m : e ∈ names u)
    (row : u = l ++ a::(w ++ b::r)) (ne : e ≠ a.name)
    (h : (names u).idxOf b.name = (names u).idxOf e + 1) :
    ∃ t x, w = t ++ [x] ∧ x.name = e := by
  have k := pos (l := l ++ a::w) (a := b) (r := r) nd (by simp [row])
  simp only [List.length_append,List.length_cons] at k
  by_cases emp : w = []
  · rw [emp,List.length_nil] at k
    exact False.elim (ne (at_name nd m row (by omega)).symm)
  obtain ⟨t,x,eq⟩ : ∃ t x, w = t ++ [x] := ⟨_,_,(List.dropLast_concat_getLast emp).symm⟩
  rw [eq,List.length_append,List.length_singleton] at k
  exact ⟨t,x,eq,at_name (l := l ++ a::t) (r := b::r) nd m
    (by simp [row,eq]) (by simp only [List.length_append,List.length_cons]; omega)⟩


private theorem opp {x y : Cell} (v : Valid s) (hx : x ∈ s.1) (hy : y ∈ s.2)
    (n : Select.Neg s e) (i : x.name = e) (j : y.name = e) :
    y = ⟨x.name,!x.sign,y.gap⟩ := by
  subst e
  rw [Select.Neg,sign v hx hy j.symm] at n
  have p : y.sign = !x.sign := by grind
  rw [←p,←j]

/-- The only extra names that we omit from the count are those
already on paths 4 and 5. Each step places one new name there. -/
private def remaining (w t : Row) := (names w).countP fun i => decide (i ∉ names t)
def mass (P : Board) := P.U.length + P.V.length + remaining P.W P.T

theorem limit (P : Board) : mass P ≤ P.state.1.length := by
  have bound : remaining P.W P.T ≤ (names P.W).length := List.countP_le_length
  rw [P.size]
  simp [Board.extra,names,mass] at bound ⊢
  omega

private theorem count {l : List Nat} {p q : Nat → Bool}
    (h : ∀ i ∈ l, p i = true → q i = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have n := ih (fun i m => h _ (List.mem_cons_of_mem _ m))
    have here := h x List.mem_cons_self
    simp only [List.countP_cons]
    grind

private theorem more {t r : Row} {x y : Cell} (eq : x.name = y.name) (w : Row)
    (sub : ∀ i ∈ names w, i ∈ names t → i ∈ names r) :
    remaining (w ++ [x]) (r ++ [y]) ≤ remaining w t := by
  simp only [remaining,names,List.map_append,List.map_singleton,List.countP_append,
    List.countP_singleton,decide_eq_true_eq]
  simp only [List.mem_append,List.mem_singleton,eq,or_true,not_true_eq_false,ite_false,
    Nat.add_zero]
  apply count
  intro i hi m
  simp only [decide_eq_true_eq,not_or] at m ⊢
  exact decide_eq_true fun h => m.1 (sub i hi h)

def Less (P : Board) := ∃ Q : Board, Round P.state Q.state ∧ mass Q < mass P

private theorem use_left {L : Board} {x : Cell} {g : Signed.Row} (v : Valid P.state)
    (eq : P.state = (first L x g).state) (lt : mass (leftDone L x g) < mass P) : Less P := by
  rw [eq] at v
  exact ⟨_,eq ▸ move_left L x g v,lt⟩

private theorem use_right {L : Board} {x : Cell} {g : Signed.Row} (v : Valid P.state)
    (eq : P.state = (last L x g).state) (lt : mass (rightDone L x g) < mass P) : Less P := by
  rw [eq] at v
  exact ⟨_,eq ▸ move_right L x g v,lt⟩

set_option maxHeartbeats 1500000 in
theorem step (v : Valid P.state) (m : Minus P.state e) (ni : e ≠ P.B.name)
    (nj : e ≠ P.C.name)
    (h : Adjacent P.state P.B.name e ∨ Adjacent P.state P.C.name e) : Less P := by
  let d : Cell := ⟨P.D.name,P.D.sign,P.gD⟩
  let i : Cell := ⟨P.B.name,!P.B.sign,P.gB⟩
  let j : Cell := ⟨P.C.name,!P.C.sign,P.gC⟩
  let a : Cell := ⟨P.A.name,P.A.sign,P.gA⟩
  have up : P.state.1 = P.A :: (P.U ++ P.B :: (P.V ++ P.C :: (P.W ++ [P.D]))) := rfl
  have dn : P.state.2 = d :: (P.R ++ i :: (P.S ++ j :: (P.T ++ [a]))) := rfl
  have mt := m.1.1
  have mb := v.2.mem_iff.mp mt
  have nd := v.2.nodup v.1
  rcases h with (⟨h,k⟩|⟨h,k⟩)|(⟨h,k⟩|⟨h,k⟩)
  · obtain ⟨x,u,ux,xe⟩ := after (l := P.A::P.U) (a := P.B) (w := P.V) (b := P.C)
      (r := P.W ++ [P.D]) v.1 mt up nj h
    obtain ⟨r,y,ry,ye⟩ := before (l := []) (a := d) (w := P.R) (b := i)
      (r := P.S ++ j::(P.T ++ [a])) nd mb dn m.1.2.2 k
    have sign' := opp v (by simp [up,ux]) (by simp [dn,ry]) m.2 xe ye
    refine use_left (L := { P with V := u, R := r }) (x := x) (g := y.gap) v ?_ ?_
    · simp [Board.state,first,ux,ry,←sign']
    · have le := more (t := P.T) (r := P.T) (x := P.B)
        (y := ⟨P.B.name,P.B.sign,Signed.bar y.gap⟩) rfl P.W (fun _ _ m => m)
      simp only [mass,leftDone,ux,List.length_cons]
      omega
  · obtain ⟨u,x,ux,xe⟩ := before (l := []) (a := P.A) (w := P.U) (b := P.B)
      (r := P.V ++ P.C::(P.W ++ [P.D])) v.1 mt up m.1.2.1 h
    obtain ⟨y,r,ry,ye⟩ := after (l := d::P.R) (a := i) (w := P.S) (b := j)
      (r := P.T ++ [a]) nd mb dn nj k
    have sign' := opp v (by simp [up,ux]) (by simp [dn,ry]) m.2 xe ye
    refine use_left (L := { P with B := x, gB := y.gap, U := u, S := r })
      (x := P.B) (g := P.gB) v ?_ ?_
    · simp [Board.state,first,ux,ry,←sign']
    · have le := more (t := P.T) (r := P.T) (x := x)
        (y := ⟨x.name,x.sign,Signed.bar P.gB⟩) rfl P.W (fun _ _ m => m)
      simp only [mass,leftDone,ux,List.length_cons,List.length_append]
      omega
  · obtain ⟨x,u,ux,xe⟩ := after (l := P.A :: (P.U ++ P.B::P.V)) (a := P.C) (w := P.W)
      (b := P.D) (r := []) v.1 mt (by simp [up]) m.1.2.2 h
    obtain ⟨r,y,ry,ye⟩ := before (l := d::P.R) (a := i) (w := P.S) (b := j)
      (r := P.T ++ [a]) nd mb dn ni k
    have sign' := opp v (by simp [up,ux]) (by simp [dn,ry]) m.2 xe ye
    refine use_right (L := { P with W := u, S := r }) (x := x) (g := y.gap) v ?_ ?_
    · simp [Board.state,last,ux,ry,←sign']
    · have le := more (t := P.T) (r := P.T) (x := ⟨P.B.name,P.B.sign,Signed.bar P.C.gap⟩)
        (y := ⟨P.B.name,P.B.sign,y.gap⟩) rfl u (fun _ _ m => m)
      have miss : x.name ∉ names P.T := by
        have q := (P.partition v).2.2.2.nodup (P.partition v).2.1
        rw [Board.lower,ry,show names (r ++ [y]) = names r ++ [y.name] from List.map_append] at q
        exact fun hit => (List.nodup_append.mp q).2.2
          _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) _ hit (ye.trans xe.symm)
      have one : remaining P.W P.T = remaining u P.T + 1 := by
        rw [remaining,ux,show names (x::u) = x.name::names u from rfl,
          List.countP_cons,ite_eq_left (decide_eq_true miss)]
        rfl
      simp only [mass,rightDone,one]
      omega
  · obtain ⟨u,x,ux,xe⟩ := before (l := P.A::P.U) (a := P.B) (w := P.V) (b := P.C)
      (r := P.W ++ [P.D]) v.1 mt up ni h
    obtain ⟨y,r,ry,ye⟩ := after (l := d :: (P.R ++ i :: P.S)) (a := j) (w := P.T)
      (b := a) (r := []) nd mb (by simp [dn]) m.1.2.1 k
    have sign' := opp v (by simp [up,ux]) (by simp [dn,ry]) m.2 xe ye
    refine use_right (L := { P with C := x, gC := y.gap, V := u, T := r })
      (x := P.C) (g := P.gC) v ?_ ?_
    · simp [Board.state,last,ux,ry,←sign']
    · have le := more (t := P.T) (r := r) (x := ⟨P.B.name,P.B.sign,Signed.bar x.gap⟩)
        (y := ⟨P.B.name,P.B.sign,P.gC⟩) rfl P.W (by
          intro k mem hit
          rw [ry] at hit
          have q := (P.partition v).2.1
          rw [Board.extra,ux,show names (u ++ [x]) = names u ++ [x.name] from List.map_append] at q
          have apart := (List.nodup_append.mp q).2.2
          exact (List.mem_cons.mp hit).resolve_left (fun eq =>
            apart _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
              _ mem ((xe.trans ye.symm).trans eq.symm)))
      simp only [mass,rightDone,ux,List.length_append,List.length_singleton]
      omega

end Qwe.Rauzy.PaperChord.Junction
