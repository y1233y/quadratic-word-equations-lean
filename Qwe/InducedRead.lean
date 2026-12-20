import Qwe.InducedFrame

/-! Reading an induced path on a projection with its actual directed
gap labels. No a priori bound on the length of the path is imposed. -/
namespace Qwe.Rauzy.Return.Induced
open Select

variable {x a t y : Nat} {o : Option Nat} {ps : Links} {s w : State}

theorem lower_perm (x a : Nat) (o : Option Nat) (ps : Links) :
    (lower x a o ps).Perm (x::a::(upper ps ++ o.toList)) := by
  induction ps generalizing a with
  | nil =>
    cases o
    · exact .rfl
    · simp [lower,upper]; grind
  | cons h ps ih =>
    rcases h with ⟨b,c⟩
    rw [lower]
    apply List.Perm.trans (((ih c).cons a).cons b)
    simp [upper]; grind

theorem perm (x a t y : Nat) (o : Option Nat) (ps : Links) :
    (top x a t y o ps).Perm (bot x a t y o ps) := by
  apply List.Perm.symm
  apply List.Perm.trans (((lower_perm x a o ps).append_right [t]).cons y)
  have ins (l r : List Nat) (i : Nat) : (l ++ i :: r).Perm (i :: (l ++ r)) :=
    List.perm_middle
  rw [top]
  have p := (ins (upper ps) o.toList y).cons t |>.cons a |>.cons x
  apply List.Perm.trans _ p.symm
  rw [List.cons_append,List.cons_append,List.append_assoc]
  have l := (ins (o.toList) [] t)
  simp only [List.append_nil] at l
  apply List.Perm.trans ((((l.append_left (upper ps)).cons a).cons x).cons y)
  apply List.Perm.trans ((((ins (upper ps) o.toList t).cons a).cons x).cons y)
  grind

private def read (w : State) (i : Nat) : Key :=
  ⟨i,signAt w.1 i,gapAt i w.1,gapAt i w.2⟩

private def atName (u : Row) (i : Nat) : Cell := ⟨i,signAt u i,gapAt i u⟩

private theorem decode (u : Row) (h : (names u).Nodup) :
    u = (names u).map (atName u) := by
  simp only [names,List.map_map]
  apply Eq.trans (List.map_id u).symm
  apply List.map_congr_left
  intro c m
  simp [atName,signAt_mem h m,gapAt_mem h m]

private theorem pos {i : Nat} (h : Positive w i) : atName w.2 i = (read w i).V := by
  change (signAt w.1 i != signAt w.2 i) = false at h
  simp [atName,read,Key.V,show signAt w.1 i = signAt w.2 i by simpa using h]

private theorem neg {i : Nat} (h : Neg w i) : atName w.2 i = (read w i).N := by
  change (signAt w.1 i != signAt w.2 i) = true at h
  have n : signAt w.2 i = !signAt w.1 i := by
    cases e : signAt w.1 i <;> cases f : signAt w.2 i <;> simp_all
  simp [atName,read,Key.N,n]

def pairs (w : State) (ps : Links) : Pairs :=
  ps.map fun p => (read w p.1, read w p.2)

private theorem up (w : State) (ps : Links) :
    (upper ps).map (atName w.1) = D (pairs w ps) := by
  induction ps with
  | nil => rfl
  | cons h ps ih =>
    rcases h with ⟨b,c⟩
    change (read w c).U :: (read w b).U :: (upper ps).map (atName w.1) =
      (read w c).U :: (read w b).U :: D (pairs w ps)
    rw [ih]

private theorem down (negx : Neg w x)
    (ok : ∀ i ∈ a :: (upper ps ++ o.toList), Positive w i) :
    (lower x a o ps).map (atName w.2) = body (read w x) (read w a) (o.map (read w)) (pairs w ps) := by
  have ha := pos (ok _ List.mem_cons_self)
  induction ps generalizing a with
  | nil =>
    cases o with
    | none => simp [lower,body,endV,pairs,neg negx,ha]
    | some b =>
      have hb := pos (ok b (by simp [upper]))
      simp [lower,body,endV,pairs,neg negx,ha,hb]
  | cons h ps ih =>
    rcases h with ⟨b,c⟩
    have hb := pos (ok b (by simp [upper]))
    have rest : ∀ i ∈ c::(upper ps ++ o.toList), Positive w i := by
      intro i hit; apply ok
      simp only [upper,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at hit ⊢
      grind
    have mid := ih rest (pos (rest _ List.mem_cons_self))
    simp only [lower,List.map_cons,ha,hb,mid,pairs,body]

theorem read_start (v : Valid w) (tu : names w.1 = top x a t y o ps)
    (td : names w.2 = bot x a t y o ps) (nx : Neg w x) (ny : Neg w y) (nt : Neg w t)
    (ok : ∀ i ∈ a :: (upper ps ++ o.toList), Positive w i) :
    w = start (read w x) (read w a) (read w t) (read w y) (o.map (read w)) (pairs w ps) := by
  apply Prod.ext
  · have last : o.toList.map (atName w.1) = rest (o.map (read w)) := by cases o <;> rfl
    apply (decode w.1 v.1).trans
    rw [tu,top]
    simp only [List.map_cons,List.map_append,up,last]
    rfl
  · apply (decode w.2 (v.2.nodup v.1)).trans
    rw [td,bot]
    simp only [List.map_cons,List.map_append,List.map_nil,down nx ok,neg ny,neg nt]
    rfl

end Qwe.Rauzy.Return.Induced
