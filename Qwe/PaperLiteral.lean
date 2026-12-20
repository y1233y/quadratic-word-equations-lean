import Qwe.PaperAction

/-! §6.2. The permutation of points suffices for a return modulo
renaming. Some interfaces keep the original names, too. For these
interfaces we use the same permutation-order argument on signed
names. No enumeration of row states is needed to obtain the return. -/
namespace Qwe.Rauzy.Paper
open Diagram
variable {s t : State} {as : List Act}

private def signs (i : Nat) : List Point := [some (i,false),some (i,true)]
private def act (f : Nat → Nat) (d : Nat → Bool) : Point → Point
  | none => none
  | some (i,b) => some (f i,b != d i)

private theorem on_signs (f : Nat → Nat) (d : Nat → Bool) (l : List Nat) :
    ((l.flatMap signs).map (act f d)).Perm ((l.map f).flatMap signs) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.map_cons,List.flatMap_cons]
    refine List.Perm.append ?_ ih
    simp only [signs,List.map_cons,List.map_nil,act]
    cases d i
    · exact .refl _
    · exact .swap _ _ _

private def power (f : Nat → Nat) (d : Nat → Bool) : Nat → Cell → Cell
  | 0 => id
  | n+1 => power f d n ∘ paint f d

private theorem power_info (f : Nat → Nat) (d : Nat → Bool) (n : Nat) (x : Cell) :
    some ((power f d n x).name,(power f d n x).sign) =
      iterate (act f d) n (some (x.name,x.sign)) ∧
    (power f d n x).gap = x.gap := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ih (paint f d x)

private def statePow (f : Nat → Nat) (d : Nat → Bool) (s : State) (n : Nat) : State :=
  (s.1.map (power f d n),s.2.map (power f d n))

private theorem next_pow (f : Nat → Nat) (d : Nat → Bool) (s : State) (n : Nat) :
    rename f d (statePow f d s n) = statePow f d s (n+1) := by
  have eq : paint f d ∘ power f d n = power f d (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun g => g ∘ paint f d) ih
  simp only [rename,statePow,List.map_map,eq]

theorem literal_of_equiv (p : Path s as t) (v : Valid s) (e : Equivalent s t) :
    ∃ bs, Path t bs s := by
  obtain ⟨f,d,inj,_,rfl⟩ := e
  have perm : ((names s.1).map f).Perm (names s.1) := by
    rw [←names_paint s.1 f d]
    exact p.order.1.symm
  obtain ⟨j,_,order⟩ := automorphism_order ((on_signs f d _).trans
    (List.Perm.flatMap_right signs perm))
  have fixed (r : Row) (sub : names r ⊆ names s.1) : r.map (power f d (j+1)) = r := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    have mem : some (x.name,x.sign) ∈ (names s.1).flatMap signs := by
      refine List.mem_flatMap.mpr ⟨x.name,sub (List.mem_map_of_mem hx),?_⟩
      cases x.sign <;> simp [signs]
    obtain ⟨eq,hg⟩ := power_info f d (j+1) x
    rw [order _ mem] at eq
    obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj eq)
    exact (show power f d (j+1) x = x from by
      generalize power f d (j+1) x = y at *
      cases y; cases x; simp_all only)
  have lap (n : Nat) : ∃ bs, Path (rename f d s) bs (statePow f d s (n+1)) := by
    induction n with
    | zero =>
      have eq : statePow f d s 1 = rename f d s := by
        rw [←next_pow]; simp [statePow,power]
      rw [eq]; exact ⟨_,.nil _⟩
    | succ n ih =>
      obtain ⟨_,q⟩ := ih
      obtain ⟨_,w,_⟩ := (p.append q).transport inj d
      rw [next_pow] at w
      exact ⟨_,w⟩
  simpa only [statePow,fixed _ (List.Subset.refl (names s.1)),
    fixed s.2 v.2.symm.subset] using lap j

theorem literal_return (p : Path s as t) (v : Valid s) (d : Distinct s) (e : Bare s t) :
    ∃ bs, Path t bs s := by
  obtain ⟨_,_,_,copies,eq⟩ := laps_valid p v d e
  obtain ⟨_,r,_,_⟩ := copies.realise
  obtain ⟨_,z⟩ := literal_of_equiv (p.append r) v eq.symm
  exact ⟨_,r.append z⟩

open Marked

/-- Passing through the target on the small pair lifts to a literal
round trip. A visit to an equivalent endpoint permits repetition of
the winning word, with all gap directions restored at the end. -/
theorem lift_visit {s : State} {k : Nat} {target : State → Prop} (h : visit k target s)
    (v : Valid s) (i : Irred s) :
    ∃ w d as bs, target w ∧ Path s as (expandState d w) ∧
      Path (expandState d w) bs s ∧ Irred (expandState d w) ∧
      runs as ≤ SmallSize.bound k ∧ runs bs ≤ SmallSize.bound k := by
  obtain ⟨z,w,r,as,bs,⟨keep,d,_,_,model⟩,len,p,q,t,hb⟩ := h
  obtain ⟨_,ret⟩ := literal_return (p.append t) model.valid model.distinct hb
  obtain ⟨ps,toW,b1⟩ := SmallSize.shorten model.valid p
  obtain ⟨qs,toZ,b2⟩ := SmallSize.shorten (p.valid model.valid) (t.append ret)
  rw [len] at b1
  rw [←p.length,len] at b2
  obtain ⟨us,out,eu,_,_⟩ := model.lift v toW
  obtain ⟨vs,back,ev,_,_⟩ := toZ.lift d (out.valid v)
  rw [model.exactRows] at back
  refine ⟨w,d,us,vs,q,out,back,back.irred (out.valid v) i,?_,?_⟩
  · rw [eu]; exact Nat.le_trans (runs_le_length _) b1
  · rw [ev]; exact Nat.le_trans (runs_le_length _) b2

end Qwe.Rauzy.Paper
