import Qwe.PaperAppendixWalk
import Qwe.PositiveTurns

/-!
Lemma 41 stated for signed states and its equivalent formulation
using whole rotations. The reverse implication specializes the signed
rows to empty gaps. To keep the exact run count, combine consecutive
wins of one row before reading the rest of the path.
-/
namespace Qwe.Rauzy.Appendix
open Plain (Walk Rot)
variable {u v w z a b c d t : List Nat} {x k C : Nat}

private def Head (n : Nat) (u v w z : List Nat) : Prop :=
  ∃ k x t a b c, n = k+1 ∧ u = x::t ∧ v = a ++ x::c ∧ Rot a b ∧
    Walk k (x::t) (b ++ x::c) w z

private theorem Head.walk (h : Head k u v w z) : Walk k u v w z := by
  obtain ⟨n,x,t,a,b,c,rfl,rfl,rfl,⟨l,r,rfl,rfl⟩,p⟩ := h
  exact ((Walk.top ..).join p).mono (by omega)

private theorem unique_split (nd : (a ++ x::c).Nodup)
    (eq : a ++ x::c = b ++ x::d) : a = b ∧ c = d := by
  have nf : x ∉ a := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  rw [eq] at nd
  have ns : x ∉ b := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  rcases List.append_eq_append_iff.mp eq with ⟨e,rfl,ec⟩ | ⟨e,rfl,ec⟩
  · cases e with
    | nil => simp_all
    | cons y t =>
      have := (List.cons.inj ec).1
      exact False.elim (ns (by simp [this]))
  · cases e with
    | nil => simp_all
    | cons y t =>
      have := (List.cons.inj ec).1
      exact False.elim (nf (by simp [this]))

private theorem extend {as : List Act} {dir : Bool} {e : Negative.Event}
    (rot : Rot a b) (nd : (b ++ x::c).Nodup)
    (walk : Walk (runs as) (x::t) (b ++ x::c) w z)
    (next : ∀ y ys, as = y :: ys → y.1 = dir → Head (runs as) (x::t) (b ++ x::c) w z) :
    Head (runs ((dir,e)::as)) (x::t) (a ++ x::c) w z := by
  cases as with
  | nil => exact ⟨_,_,_,a,b,c,rfl,rfl,rfl,rot,walk⟩
  | cons y ys =>
    by_cases same : y.1 = dir
    · obtain ⟨k,i,r,p,q,d,eq,up,dn,rot',tail⟩ := next y ys rfl same
      obtain ⟨rfl,rfl⟩ := List.cons.inj up
      obtain ⟨rfl,rfl⟩ := unique_split nd dn
      exact ⟨k,_,_,a,q,_,by rw [runs,ite_eq_left same.symm,Nat.zero_add,eq],rfl,rfl,rot.trans rot',tail⟩
    exact ⟨_,_,_,a,b,c,by rw [runs,ite_eq_right (Ne.symm same),Nat.add_comm],rfl,rfl,rot,walk⟩

private theorem spin {u v t : Row} {as : List Act} {dir : Bool} {e : Negative.Event}
    (one : Plus.Spin u v t) (nd : (names t).Nodup)
    (walk : Walk (runs as) (names u) (names t) w z)
    (next : ∀ y ys, as = y :: ys → y.1 = dir → Head (runs as) (names u) (names t) w z) :
    Head (runs ((dir,e)::as)) (names u) (names v) w z := by
  cases one with
  | @take x y p u a c _ same _ =>
    have h : names (a ++ y::p::c) = (names a ++ [y.name]) ++ x.name::names c := by
      simp [names,same]
    rw [h] at nd walk next
    rw [show names (y::(a ++ p::c)) = ([y.name] ++ names a) ++ x.name::names c by simp [names,same]]
    exact extend (t := names u) ⟨[y.name],names a,rfl,rfl⟩ nd walk next

private theorem read {s t : State} {as : List Act}
    (p : Path s as t) (v : Valid s) (o : OnlyS as) :
    Walk (runs as) (names s.1) (names s.2) (names t.1) (names t.2) ∧
    ∀ y ys, as = y :: ys →
      if y.1 then Head (runs as) (names s.2) (names s.1) (names t.2) (names t.1)
      else Head (runs as) (names s.1) (names s.2) (names t.1) (names t.2) := by
  induction p with
  | nil => exact ⟨.stay,by simp⟩
  | @cons s r t a as m p ih =>
    obtain ⟨walk,next⟩ := ih (m.valid v) (fun i h => o i (List.mem_cons_of_mem _ h))
    have flag := o a (List.mem_cons_self ..)
    rw [m.2] at flag
    rcases a with ⟨dir,e⟩
    have turn : Turn s dir r := m.1
    cases turn with
    | top w _ =>
      have h := spin (dir := false) (e := e) (Plus.of_win w (v.2.nodup v.1) flag)
        ((m.valid v).2.nodup (m.valid v).1) walk
        (fun y ys eq d => by simpa [d] using next y ys eq)
      exact ⟨h.walk,by intro y ys eq; cases eq; exact h⟩
    | bottom w _ =>
      have h := spin (dir := true) (e := e) (Plus.of_win w v.1 flag)
        (m.valid v).1 walk.flip
        (fun y ys eq d => by simpa [d] using next y ys eq)
      exact ⟨h.walk.flip,by intro y ys eq; cases eq; exact h⟩

private def bare (i : Nat) : Row := [⟨i,false,[]⟩]

private theorem bare_names (u : List Nat) : names (u.flatMap bare) = u := by
  induction u <;> simp_all [names,bare]

private theorem bare_length (u : List Nat) : (u.flatMap bare).length = u.length := by
  simpa [names] using congrArg List.length (bare_names u)

private theorem bare_sign (u : List Nat) (i : Nat) : signAt (u.flatMap bare) i = false := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons, bare, List.singleton_append, signAt_cons]
    split <;> first | rfl | exact ih

private theorem bare_table (u : List Nat) : Plus.Table (fun _ => true) bare u :=
  fun i _ => ⟨rfl,⟨i,false,[]⟩,[],rfl,rfl,by simp⟩

private theorem bare_palette (u v : List Nat) :
    Plus.Palette (fun _ => true) (u.flatMap bare) (v.flatMap bare) := by
  intro x hx y hy _
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,q⟩ := List.mem_flatMap.mp hy
  simp only [bare,List.mem_singleton] at p q
  subst x y
  exact iff_of_true rfl rfl

theorem walk_of_lemma41 (h : LinearRuns C) : LinearWalk C := by
  intro k u v w z b ns n path
  have ok : Valid (u.flatMap bare,v.flatMap bare) := by
    simp only [Valid,bare_names]
    exact ⟨b.nodup,b.perm⟩
  have ir : Irred (u.flatMap bare,v.flatMap bare) := by
    simp only [Irred,bare_names,bare_length]
    intro i pos le eq
    have drop := ns _ _ _ _ (List.take_append_drop i u).symm (List.take_append_drop i v).symm eq
      (by intro e; have l := congrArg List.length e; simp only [List.length_take,List.length_nil] at l; omega)
    have := congrArg List.length drop
    simp at this
    omega
  have dist : Distinct (u.flatMap bare,v.flatMap bare) := by
    simp only [Distinct,Negative.Distinct,forget,strip,bare_names]
    have bad := ir 1 (by decide) (by rw [bare_length]; exact n)
    simp only [bare_names] at bad
    cases u with
    | nil => simp at n
    | cons x u =>
      cases v with
      | nil => cases b.perm.eq_nil
      | cons y v =>
        refine ⟨x,y,u,v,rfl,rfl,?_⟩
        intro e
        subst y
        exact bad .rfl
  obtain ⟨_,route,_,_⟩ := Plus.lift_walk path (bare_table _) (bare_table _) (bare_palette _ _) ok
  obtain ⟨as,p,o,bound⟩ := h ⟨ok,dist,ir⟩ (fun _ _ => (bare_sign _ _).trans (bare_sign _ _).symm) route
  simpa only [bare_names,bare_length] using (read p ok o).1.mono bound

theorem lemma41_iff : LinearRuns C ↔ LinearWalk C := ⟨walk_of_lemma41,lemma41⟩

end Qwe.Rauzy.Appendix
