import Qwe.PaperLinearContract

/-! Appendix B.8. The black endpoint names of all markers agree
at both ends. Transport the prescribed terminal lists backwards to
the contracted standard form, match them there, then go forwards
with those lists unchanged. -/
namespace Qwe.Rauzy.Plain.Linear
open Markers
variable {u v w z a b c d : Row} {p q i C k : Nat} {X Y : Words}

/-- A positive marker is always read from its black endpoint.
The direction bit in that convention is false. -/
def encode (u : Row) (X : Words) : Lists :=
  fun i => if i ∈ u then (X i).map (·,false) else []

theorem code_eq (h : v ⊆ u) : spread (encode u X) v = decorate X v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    have m := h List.mem_cons_self
    have tail := ih (fun _ mv => h (List.mem_cons_of_mem _ mv))
    unfold spread decorate at tail ⊢
    simp [tail,chain,encode,m,List.map_map,Function.comp_def]

theorem code_all (X : Words) (u : Row) :
    u.flatMap (encode u X) = (u.flatMap X).map (·,false) := by
  rw [List.map_flatMap,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  exact List.map_congr_left (fun i m => by simp [encode,m])

theorem names_perm (u : Row) (X : Words) :
    (decorate X u).Perm (u.flatMap X ++ u) := by
  induction u with
  | nil => exact .rfl
  | cons i u ih =>
    change ((X i ++ [i]) ++ decorate X u).Perm _
    rw [List.append_assoc,List.singleton_append,List.flatMap_cons,List.append_assoc]
    exact ((ih.cons i).trans List.perm_middle.symm).append_left _

theorem left_step (h : Assignment q (p::(a ++ [q])) (q::(b ++ [p])) u v X)
    (reg : Basic u v) :
    Walk 1 (p::(a ++ [q])) (q::(b ++ [p]))
      (spread (encode u X) u) (spread (encode u X) v) := by
  rw [code_eq (List.Subset.refl u),code_eq reg.perm.symm.subset,←h.bot]
  exact h.top.walk _

/-- Match both signed assignments on the same contracted pair,
including the identity of each marker. -/
theorem match_lists (h : Basic (p::(a ++ [q])) (q::(b ++ [p])))
    (reg : Basic u v) (std : StdForm u v)
    (src : Assignment q (p::(a ++ [q])) (q::(b ++ [p])) u v X)
    (endpt : Assignment q (p::(c ++ [q])) (q::(d ++ [p])) w z Y)
    (same : (p::(a ++ [q])).Perm (p::(c ++ [q]))) (ord : u.Perm w) :
    Walk (mass u (encode u X) * 4 * 5) (spread (encode u X) u) (spread (encode u X) v)
      (spread (encode w Y) u) (spread (encode w Y) v) ∧
      mass u (encode u X) + u.length = (p::(a ++ [q])).length := by
  have r := left_step src reg
  have start := r.perm.1
  rw [code_eq (List.Subset.refl u)] at start
  have full := start.trans (names_perm u X)
  have last := (endpt.top.walk (d ++ [p])).perm.1.trans (names_perm w Y)
  have eq := (full.symm.trans (same.trans last)).trans (ord.symm.append_left _)
  have tok := (List.perm_append_right_iff _).mp eq
  have all : (u.flatMap (encode u X)).Perm (u.flatMap (encode w Y)) := by
    apply List.Perm.trans _ (ord.symm.flatMap_right _)
    rw [code_all,code_all]
    exact tok.map _
  have nd : (ids u (encode u X)).Nodup := by
    simp [ids,code_all,List.map_map,Function.comp_def,(List.nodup_append.mp (full.nodup h.nodup)).1]
  have clean : Markers.Clean u (encode w Y) :=
    ⟨fun i mi => by simp [encode,←ord.mem_iff,mi],(all.map Prod.fst).nodup nd⟩
  refine ⟨lemma36 reg std (fun i mi => by simp [encode,mi]) clean all,?_⟩
  simpa only [mass,code_all,List.length_map,List.length_append] using full.length_eq.symm

/-- One incomplete run at each end. The O(n) allowance for marker
adjustment is at most 20 per marker, independent of the length of
the contracted path. -/
theorem standard_path (two : TwoRepresentatives C) (h : Basic u v)
    (first : StdForm u v) (last : StdForm w z) (path : Walk k u v w z) :
    Walk ((4*C+999999990)*u.length) u v w z := by
  obtain ⟨p,q,a,b,rfl,rfl⟩ := first
  obtain ⟨c,d,rfl,rfl⟩ := StdForm.align path last
  obtain ⟨U,V,W,Z,A,B,j,reg,st,ed,clean,proj,src,dst⟩ := contract_all h path
  have start := left_step src reg
  have stop := left_step dst (proj.basic reg)
  obtain ⟨adjust,sz⟩ := match_lists h reg st src dst path.perm.1 proj.perm.1
  have core := contracted two reg st ed clean proj
  have finish := transport (encode W B) core
  apply (((start.join adjust).join finish).join stop.rev).mono
  have size : 2 ≤ (p::(a ++ [q])).length := by simp
  have le := Nat.mul_le_mul_left (4*C) (show U.length ≤ (p::(a ++ [q])).length by omega)
  rw [Nat.add_mul,Nat.add_mul]
  omega
end Qwe.Rauzy.Plain.Linear
