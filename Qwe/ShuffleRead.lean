import Qwe.ShuffleWin

/-! The invariant of §13.2 on the two full rows. The accumulated
list d occurs in both rows after the initial chains. -/
namespace Qwe.Rauzy.Shuffle

variable {b : Bool} {x y : Handle} {u v w z : Row} {d p q : Links}
  {l : Layout} {a : Link}

theorem names_own (b : Bool) (x : Handle) (p : Links) :
    names (own b x p) = p.map Link.name ++ [x.tail.name] := by
  unfold own
  rw [show ∀ p q : Row, names (p++q) = names p ++ names q by simp [names],names_atoms]
  rfl

theorem names_mate (b : Bool) (y : Handle) (d q : Links) :
    (names (mate b y (d ++ q))).Perm (d.map Link.name ++ names (own (!b) y q)) := by
  rw [mate,chain_names,names_atoms,names_own,List.map_append,List.append_assoc]
  split
  · exact List.reverse_perm _
  · exact List.Perm.refl _

private theorem separated (nd : (names (row b x y u v d p q)).Nodup)
    (i : Nat) (hi : i ∈ names (own b x p)) (j : Nat) (hj : j ∈ names (own (!b) y q)) :
    i ≠ j := by
  have hn : (names (own b x p) ++ (names u ++ names (mate b y (d ++ q)) ++ names v)).Nodup :=
    by simpa [names,row] using nd
  exact (List.nodup_append.mp hn).2.2 i hi j
    (List.mem_append_left _ (List.mem_append_right _
      ((names_mate b y d q).mem_iff.mpr (List.mem_append_right _ hj))))

private theorem left_head (b : Bool) (x : Handle) (p : Links) :
    (first (atoms b p) x.tail).name ∈ names (own b x p) := by
  cases p <;> exact List.mem_cons_self ..

private theorem head (b : Bool) (x y : Handle) (u v : Row) (d p q : Links) :
    ∃ r, names (row b x y u v d p q) = (first (atoms b p) x.tail).name :: r := by
  cases p <;> exact ⟨_,rfl⟩

theorem read_distinct (v : Valid (l.read d p q)) : Distinct (l.read d p q) := by
  have h := head false l.x l.y l.u l.v d p q
  have g := head true l.y l.x l.w l.z d q p
  obtain ⟨r,er⟩ := h
  obtain ⟨s,es⟩ := g
  exact ⟨_,_,_,_,er,es,separated (b := false) (x := l.x) (y := l.y)
    (u := l.u) (v := l.v) (d := d) (p := p) (q := q) v.1 _ (left_head ..) _ (left_head ..)⟩

private theorem exchange {p v t : Row} (b : Bool) (x : Handle) (q : Links)
    (h : Win (own (!b) x q ++ p) v t) :
    Win (own b x q ++ p) v t := by
  cases q with
  | nil => exact h
  | cons y q =>
    have hp : ∀ c : Bool, own c x (y::q) ++ p = project c y :: (own c x q ++ p) := by
      intro c; rfl
    rw [hp] at h ⊢
    generalize hw : project (!b) y :: (own (!b) x q ++ p) = r at h
    cases h with
    | pos ne =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hw
      exact Win.pos ne
    | neg ne =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hw
      exact Win.neg ne

private theorem win (b : Bool) (x y : Handle) (u v w z : Row) (d p q : Links) (a : Link)
    (nd : (names (row b x y u v d p (a::q))).Nodup) :
    Win (row b x y u v d p (a::q)) (row (!b) y x w z d (a::q) p)
      (row (!b) y x w z (d++[a]) q p) := by
  have ne : (first (atoms (!b) p) x.tail).name ≠ (project (!b) a).name := by
    have t := separated nd _ (left_head ..) _ (left_head ..)
    cases p <;> exact t
  have e := insert (p := atoms (!b) p) (x := x.tail) (y := project (!b) a)
    (d := atoms (!b) d) (w := u ++ mate b y (d++(a::q)) ++ v)
    (u := own (!b) y q ++ w) (v := z) (g := x.opposite) x.neg ne
  simpa [row,own,atoms,mate,List.append_assoc] using exchange b x p e

def step (s : State) (b : Bool) : Act := (b,event s b)

theorem from_bottom (v : Valid (l.read d p (a::q))) :
    Move (l.read d p (a::q)) (step (l.read d p (a::q)) false)
      (l.read (d++[a]) p q) := by
  have h := win false l.x l.y l.u l.v l.w l.z d p q a v.1
  have same : (l.read d p (a::q)).1 = (l.read (d++[a]) p q).1 := by
    simp [Layout.read,List.append_assoc,row]
  have vt : Valid (l.read (d++[a]) p q) := by
    unfold Valid
    rw [←same]
    exact ⟨v.1,v.2.trans h.order⟩
  refine ⟨?_,rfl⟩
  have m := Turn.top h (by
    change Distinct ((l.read d p (a::q)).1,(l.read (d++[a]) p q).2)
    rw [same]
    exact read_distinct vt)
  simpa [Layout.read,row,List.append_assoc,step] using m

theorem from_top (v : Valid (l.read d (a::p) q)) :
    Move (l.read d (a::p) q) (step (l.read d (a::p) q) true)
      (l.read (d++[a]) p q) := by
  have h := win true l.y l.x l.w l.z l.u l.v d q p a (v.2.nodup v.1)
  have same : (l.read d (a::p) q).2 = (l.read (d++[a]) p q).2 := by
    simp [Layout.read,List.append_assoc,row]
  have vt : Valid (l.read (d++[a]) p q) := by
    unfold Valid
    rw [←same]
    exact ⟨h.order.nodup v.1,h.order.symm.trans v.2⟩
  refine ⟨?_,rfl⟩
  have m := Turn.bottom h (by
    change Distinct ((l.read (d++[a]) p q).1,(l.read d (a::p) q).2)
    rw [same]
    exact read_distinct vt)
  simpa [Layout.read,row,List.append_assoc,step] using m

def final (b : Bool) (x y : Handle) (w z : Row) (d p : Links) :=
  w ++ result x.neg (atoms (!b) p) (atoms (!b) d) x.tail y.tail x.opposite ++ z

def Layout.finish (l : Layout) (b : Bool) (d p : Links) : State :=
  if b then
    (final true l.y l.x l.u l.v d p,row true l.y l.x l.w l.z d p [])
  else
    (row false l.x l.y l.u l.v d p [],final false l.x l.y l.w l.z d p)

theorem final_win (b : Bool) (x y : Handle) (u v w z : Row) (d p : Links)
    (nd : (names (row b x y u v d p [])).Nodup) :
    Win (row b x y u v d p []) (row (!b) y x w z d [] p)
      (final b x y w z d p) := by
  have ne : (first (atoms (!b) p) x.tail).name ≠ y.tail.name := by
    have t := separated nd _ (left_head ..) _ (left_head ..)
    cases p <;> exact t
  have e := close (p := atoms (!b) p) (x := x.tail) (y := y.tail)
    (d := atoms (!b) d) (w := u ++ mate b y (d++[]) ++ v)
    (u := w) (v := z) (g := x.opposite) x.neg ne
  simpa [row,own,atoms,mate,List.append_assoc,final] using exchange b x p e

theorem finish_top (v : Valid (l.read d p [])) (ok : Distinct (l.finish false d p)) :
    Move (l.read d p []) (step (l.read d p []) false) (l.finish false d p) :=
  ⟨Turn.top (final_win false l.x l.y l.u l.v l.w l.z d p v.1) ok,rfl⟩

theorem finish_bottom (v : Valid (l.read d [] q)) (ok : Distinct (l.finish true d q)) :
    Move (l.read d [] q) (step (l.read d [] q) true) (l.finish true d q) :=
  ⟨Turn.bottom (final_win true l.y l.x l.w l.z l.u l.v d q (v.2.nodup v.1)) ok,rfl⟩
end Qwe.Rauzy.Shuffle
