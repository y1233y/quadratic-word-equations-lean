import Qwe.Incidence

/-!
§4.1, paths of letters before any singleton image is substituted.

An entry of positions is a position in one common word. It initially
represents an isolated vertex with its two places. At a repeated
variable position (X,j) we join the two paths incident at the two
copies of (X,j). Same allows us to reverse a path and to reorder a
list of paths, with multiplicities. Constant occurrences need not
have distinct letters and are never identified by a join.
-/
namespace Qwe.Dual.Pre
open Anchors

abbrev Ends := Node × Node

def positions (s : System) (h : Val) : List Ends :=
  s.flatMap fun e => (row h e.1).zip (row h e.2)

def isConst (z : Node) : Bool := z.2.isNone

def isSingle (s : System) : Node → Bool
  | (_,none) => false
  | (_,some (x,_)) => decide (sysOcc x s = 1)

def free (s : System) (z : Node) : Bool := isConst z || isSingle s z

/-- A record of all joins, from isolated vertices to the final pairs of
ends. Each join consumes exactly the two places of a repeated position.
The endpoints of one and the same path cannot be used in a join. -/
inductive Paths (s : System) : List Ends → List Ends → Prop where
  | done (ps) : Paths s ps ps
  | join {ps qs t : List Ends} {u v : Node} {a x j : Nat}
      (twice : sysOcc x s = 2)
      (both : Same ps ((u,(a,some (x,j))) :: ((a,some (x,j)),v) :: t))
      (used : (a,some (x,j)) ∉ ports ((u,v) :: t))
      (rest : Paths s ((u,v) :: t) qs) : Paths s ps qs

/-- Every component contains a constant. We express this by closure
under the two directions of every pair and equality of (X,j) labels. -/
def Grounded (ps : List Ends) : Prop :=
  ∀ F : Node → Prop, (∀ a, F (a,none)) →
    (∀ p ∈ ps, F p.1 ↔ F p.2) → ∀ z ∈ ports ps, F z

private theorem same_grounded {ps qs : List Ends} (g : Grounded ps)
    (h : Same ps qs) : Grounded qs := by
  intro F c e z m
  apply g F c _ z (h.ports.mem_iff.mpr m)
  rintro ⟨x,y⟩ hp
  rcases h.mem hp with h | h
  · exact e _ h
  · exact (e _ h).symm

/-- Merging at b never disconnects the surviving ends from constants. -/
private theorem join_grounded {u b v : Node} {t : List Ends}
    (g : Grounded ((u,b) :: (b,v) :: t))
    (non : b.2 ≠ none) (used : b ∉ ports ((u,v) :: t)) :
    Grounded ((u,v) :: t) := by
  intro F c e z m
  let G (x : Node) := if x = b then F u else F x
  have eq (x : Node) (h : x ∈ ports ((u,v) :: t)) : G x ↔ F x :=
    by simp [G,show x ≠ b from fun a => used (a ▸ h)]
  have preserve (a : Nat) : G (a,none) := by
    have ne : (a,none) ≠ b := fun k => non (congrArg Prod.snd k.symm)
    simp [G,ne,c]
  have lifted : ∀ p ∈ ((u,b) :: (b,v) :: t), G p.1 ↔ G p.2 := by
    rintro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (eq u (List.mem_cons_self ..)).trans (by simp [G])
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (show G b ↔ F u by simp [G]).trans ((e _ (List.mem_cons_self ..)).trans
        (eq v (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm)
    have ht : p ∈ ((u,v) :: t) := List.mem_cons_of_mem _ hp
    exact (eq _ (List.mem_flatMap.mpr ⟨p,ht,by simp⟩)).trans
      ((e p ht).trans (eq _ (List.mem_flatMap.mpr ⟨p,ht,by simp⟩)).symm)
  apply (eq z m).mp
  apply g G preserve lifted z
  simp only [ports,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at m ⊢
  exact m.imp_right (fun h => .inr (.inr h))

/-- Bring one occurrence of the required label to the front. -/
private theorem pick {ps : List Ends} {b : Node} (m : b ∈ ports ps) :
    ∃ u t, Same ps ((b,u) :: t) := by
  obtain ⟨⟨x,y⟩,p,h⟩ := List.mem_flatMap.mp m
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp p
  have perm : Same (l ++ (x,y) :: r) ((x,y) :: (l ++ r)) := .of_perm List.perm_middle
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,perm⟩
  · exact ⟨_,_,perm.trans (.flip _ _ _)⟩

/-- A closed path would have no constant. Hence if both places carrying
b are still present then they belong to distinct paths. -/
private theorem two_paths {ps : List Ends} {b : Node} (g : Grounded ps)
    (non : b.2 ≠ none) (twice : (ports ps).count b = 2) :
    ∃ u v t, Same ps ((u,b) :: (b,v) :: t) ∧ b ∉ ports ((u,v) :: t) := by
  obtain ⟨u,r,first⟩ := pick (List.count_pos_iff.mp (by omega : 0 < (ports ps).count b))
  rw [first.ports.count_eq] at twice
  change (b :: u :: ports r).count b = 2 at twice
  have ne : u ≠ b := by
    intro eq
    subst u
    have absent : b ∉ ports r := List.count_eq_zero.mp (by simp at twice; omega)
    have other (p : Ends) (m : p ∈ r) : p.1 ≠ b ∧ p.2 ≠ b := by
      constructor <;> intro eq <;> apply absent <;>
        apply List.mem_flatMap.mpr <;> exact ⟨p,m,by simp [eq]⟩
    apply same_grounded g first (fun x => x ≠ b) (fun _ a => non (congrArg Prod.snd a.symm))
      _ b (List.mem_cons_self ..) rfl
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact Iff.rfl
    · exact iff_of_true (other p m).1 (other p m).2
  rw [List.count_cons_self,List.count_cons_of_ne ne] at twice
  obtain ⟨v,t,second⟩ := pick (List.count_pos_iff.mp (by omega : 0 < (ports r).count b))
  refine ⟨u,v,t,first.trans ((Same.flip ..).trans (second.cons _)),?_⟩
  rw [second.ports.count_eq] at twice
  change (b :: v :: ports t).count b + 1 = 2 at twice
  rw [List.count_cons_self] at twice
  apply List.count_eq_zero.mp
  change (u :: v :: ports t).count b = 0
  rw [List.count_cons_of_ne ne]
  omega

/-- Each surviving (X,j) still has all its original occurrences. -/
private def Intact (s : System) (ps : List Ends) : Prop :=
  ∀ a x j, (a,some (x,j)) ∈ ports ps →
    (ports ps).count (a,some (x,j)) = sysOcc x s

private theorem intact_join {s : System} {ps t : List Ends} {u b v : Node}
    (intact : Intact s ps) (both : Same ps ((u,b) :: (b,v) :: t))
    (used : b ∉ ports ((u,v) :: t)) : Intact s ((u,v) :: t) := by
  intro a x j m
  let z : Node := (a,some (x,j))
  have ne : b ≠ z := fun e => used (e.symm ▸ m)
  have mem : z ∈ ports ps := by
    apply both.ports.mem_iff.mpr
    simp only [ports,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at m ⊢
    exact m.imp_right (fun h => .inr (.inr h))
  rw [← intact a x j mem,both.ports.count_eq]
  change (u :: v :: ports t).count z = (u :: b :: b :: v :: ports t).count z
  rw [List.count_cons,List.count_cons (a := z) (l := b :: b :: v :: ports t),
    List.count_cons_of_ne ne,List.count_cons_of_ne ne]

/-- When all remaining places are free, a pair with no constant at
either end would be an entire component disjoint from the constants. -/
private theorem end_constant {s : System} {ps : List Ends} (g : Grounded ps)
    (intact : Intact s ps) (stop : ∀ z ∈ ports ps, free s z = true) :
    ∀ p ∈ ps, p.1.2 = none ∨ p.2.2 = none := by
  rintro ⟨u,v⟩ m
  by_cases h : u.2 = none ∨ v.2 = none
  · exact h
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  have perm : Same (l ++ (u,v) :: r) ((u,v) :: (l ++ r)) := .of_perm List.perm_middle
  have uniq (z : Node) (m : z ∈ ports ((u,v) :: (l ++ r))) (var : z.2 ≠ none) :
      (u :: v :: ports (l ++ r)).count z = 1 := by
    have mem := perm.ports.mem_iff.mpr m
    have one := stop z mem
    rcases z with ⟨a,_ | ⟨x,j⟩⟩
    · exact False.elim (var rfl)
    have num := intact a x j mem
    rw [perm.ports.count_eq] at num
    exact num.trans (by simpa [free,isConst,isSingle] using one)
  have absent (z : Node) (m : z ∈ ports (l ++ r)) : z ≠ u ∧ z ≠ v := by
    have pos := List.count_pos_iff.mpr m
    constructor
    · rintro rfl
      have one := uniq z (List.mem_cons_self ..) (fun e => h (.inl e))
      rw [List.count_cons_self,List.count_cons] at one
      omega
    · rintro rfl
      have one := uniq z (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun e => h (.inr e))
      rw [List.count_cons,List.count_cons_self] at one
      omega
  have bad := same_grounded g perm (fun z => z ≠ u ∧ z ≠ v)
  exfalso
  apply (bad (fun _ => ⟨fun e => h (.inl (congrArg Prod.snd e.symm)),
    fun e => h (.inr (congrArg Prod.snd e.symm))⟩) _ u (List.mem_cons_self ..)).1 rfl
  intro p m
  rcases List.mem_cons.mp m with rfl | m
  · simp
  · exact iff_of_true (absent _ (List.mem_flatMap.mpr ⟨p,m,by simp⟩))
      (absent _ (List.mem_flatMap.mpr ⟨p,m,by simp⟩))

private theorem join_all {s : System} (q : sysQuad s) (ps : List Ends)
    (g : Grounded ps) (intact : Intact s ps) :
    ∃ fs, Paths s ps fs ∧ (ports fs).Perm ((ports ps).filter (free s)) ∧
      ∀ p ∈ fs, p.1.2 = none ∨ p.2.2 = none := by
  by_cases stop : ∀ z ∈ ports ps, free s z = true
  · exact ⟨ps,.done _,.of_eq (List.filter_eq_self.mpr stop).symm,end_constant g intact stop⟩
  simp only [Classical.not_forall] at stop
  obtain ⟨⟨a,_ | ⟨x,j⟩⟩,mem,non⟩ := stop
  · simp [free,isConst] at non
  have num := intact a x j mem
  have twice : sysOcc x s = 2 := by
    have lower := List.count_pos_iff.mpr mem
    have upper := q x
    simp [free,isConst,isSingle] at non
    omega
  obtain ⟨u,v,t,both,used⟩ := two_paths g (by simp) (num.trans twice)
  have short : ((u,v) :: t).length < ps.length := by
    have len := List.Perm.length_eq both
    simp [symmList] at len
    simp; omega
  obtain ⟨fs,paths,keep,c⟩ := join_all q ((u,v) :: t)
    (join_grounded (same_grounded g both) (by simp) used) (intact_join intact both used)
  refine ⟨fs,.join twice both used paths,keep.trans ?_,c⟩
  apply List.Perm.trans _ (both.ports.filter (free s)).symm
  apply List.Perm.of_eq
  change (u :: v :: ports t).filter (free s) =
    (u :: (a,some (x,j)) :: (a,some (x,j)) :: v :: ports t).filter (free s)
  simp only [List.filter_cons, Bool.not_eq_true _ |>.mp non, Bool.false_eq_true, ↓reduceIte]
termination_by ps.length

theorem occ_symbols (s : System) (x : Nat) : occ x (symbols s) = sysOcc x s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    change occ x ((e.1 ++ e.2) ++ symbols s) = (_ + _) + sysOcc x s
    rw [occ_append,occ_append,ih]

theorem one_copy (x : Nat) (w : List Nat) (i : Nat) (z : Node) :
    ((w.zipIdx i).map fun p => (p.1, some (x,p.2))).count z ≤ 1 := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    rw [List.zipIdx_cons,List.map_cons,List.count_cons]
    split
    · next eq =>
        have ze : z = (a,some (x,i)) := (beq_iff_eq.mp eq).symm
        subst z
        have absent : (a,some (x,i)) ∉
            (w.zipIdx (i+1)).map (fun p => (p.1,some (x,p.2))) := by
          intro mem
          obtain ⟨⟨b,j⟩,hj,he⟩ := List.mem_map.mp mem
          have lb := (List.mem_zipIdx hj).1
          simp at he
          omega
        rw [List.count_eq_zero.mpr absent]
        decide
    · simpa using ih (i+1)

private theorem copies (h : Val) (u : Word) (a x j : Nat) :
    (row h u).count (a,some (x,j)) =
      occ x u * (nodes h (.var x)).count (a,some (x,j)) := by
  induction u with
  | nil => simp [row,occ]
  | cons c u ih =>
    change (nodes h c ++ row h u).count _ = _
    rw [List.count_append,ih,occ,Nat.add_mul]
    cases c with
    | con => simp [nodes]
    | var y =>
      by_cases eq : y = x
      · simp [eq]
      · have zero : (nodes h (.var y)).count (a,some (x,j)) = 0 := by
          apply List.count_eq_zero.mpr
          simp [nodes,eq]
        simp [eq,zero]

private theorem all_places {s : System} {h : Val} (sol : sysSolves h s) :
    (ports (positions s h)).Perm (row h (symbols s)) := by
  induction s with
  | nil => exact .rfl
  | cons e s ih =>
    have eq : (row h e.1).length = (row h e.2).length := by
      have he := sol e (by simp)
      unfold Solves at he
      rw [← Anchors.letters,← Anchors.letters] at he
      simpa using congrArg List.length he
    have tail := ih (fun e m => sol e (List.mem_cons_of_mem _ m))
    change (ports (((row h e.1).zip (row h e.2)) ++ positions s h)).Perm
      (((e.1 ++ e.2) ++ symbols s).flatMap (nodes h))
    rw [List.flatMap_append,List.flatMap_append,ports,List.flatMap_append]
    exact (unzip_ports _ _ eq).append tail

private theorem all_copies {s : System} {h : Val} (sol : sysSolves h s) :
    Intact s (positions s h) := by
  intro a x j m
  have pos := List.count_pos_iff.mpr m
  rw [(all_places sol).count_eq,copies,occ_symbols] at pos ⊢
  have le : (nodes h (.var x)).count (a,some (x,j)) ≤ 1 := one_copy x _ 0 _
  have one : (nodes h (.var x)).count (a,some (x,j)) = 1 := by
    apply Classical.byContradiction
    intro zero
    have eq : (nodes h (.var x)).count (a,some (x,j)) = 0 := by omega
    simp [eq] at pos
  rw [one,Nat.mul_one]

private theorem ground {s : System} {h : Val} (mn : Minimum s h) :
    Grounded (positions s h) := by
  intro F c pairs z m
  have reach (w : Node) (a : Anchored s h w) : F w := by
    induction a with
    | constant a => exact c a
    | forward e _ ih => exact (pairs _ (List.mem_flatMap.mpr e)).mp ih
    | backward e _ ih => exact (pairs _ (List.mem_flatMap.mpr e)).mpr ih
  apply reach
  obtain ⟨⟨u,v⟩,p,m⟩ := List.mem_flatMap.mp m
  obtain ⟨e,me,mz⟩ := List.mem_flatMap.mp p
  obtain ⟨l,r⟩ := every_position mn me
  obtain ⟨mu,mv⟩ := List.of_mem_zip mz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact l _ mu
  · exact r _ mv

/-- §4.1. The letter paths partition the positions. Their ends are
precisely the original constant and singleton places, counted with
multiplicity. Every path has at least one original constant end. -/
theorem letter_paths {s : System} {h : Val} (q : sysQuad s) (mn : Minimum s h) :
    ∃ fs, Paths s (positions s h) fs ∧
      (ports fs).Perm ((row h (symbols s)).filter (free s)) ∧
      ∀ p ∈ fs, p.1.2 = none ∨ p.2.2 = none := by
  obtain ⟨fs,paths,inc,c⟩ := join_all q _ (ground mn) (all_copies mn.1)
  exact ⟨fs,paths,inc.trans ((all_places mn.1).filter _),c⟩

/-- A singleton place uses the opposite, constant end of its own path.
Paths between two constants make no demand on either constant. -/
private theorem opposite (s : System) (fs : List Ends)
    (c : ∀ p ∈ fs, p.1.2 = none ∨ p.2.2 = none) :
    (ports fs).countP (isSingle s) ≤ (ports fs).countP isConst := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons p fs ih =>
    have tail := ih (fun z hz => c z (List.mem_cons_of_mem _ hz))
    change (p.1 :: p.2 :: ports fs).countP (isSingle s) ≤
      (p.1 :: p.2 :: ports fs).countP isConst
    rcases p with ⟨⟨a,o⟩,⟨b,d⟩⟩
    rcases c _ (List.mem_cons_self ..) with ho | hd
    · change o = none at ho
      subst o
      cases d <;> simp [List.countP_cons,isSingle,isConst] <;> (try split) <;> omega
    · change d = none at hd
      subst d
      cases o <;> simp [List.countP_cons,isSingle,isConst] <;> (try split) <;> omega

/-- Each symbol in the input contributes its image length exactly
when it is a variable occurring once in the entire system. -/
def singleLength (s : System) (h : Val) : Sym → Nat
  | .con _ => 0
  | .var x => if sysOcc x s = 1 then (h x).length else 0

private theorem single_count (s : System) (h : Val) (u : Word) :
    (row h u).countP (isSingle s) = (u.map (singleLength s h)).sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (nodes h a ++ row h u).countP _ = singleLength s h a + (u.map (singleLength s h)).sum
    rw [List.countP_append,ih]
    cases a with
    | con => simp [nodes,isSingle,singleLength]
    | var x =>
      by_cases one : sysOcc x s = 1
      · have all : (nodes h (.var x)).countP (isSingle s) = (nodes h (.var x)).length :=
          List.countP_eq_length.mpr (by
            intro z m
            obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
            simp [isSingle,one])
        rw [all]
        simp [singleLength,one,nodes]
      · have zero : (nodes h (.var x)).countP (isSingle s) = 0 :=
          List.countP_eq_zero.mpr (by
            intro z m
            obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
            simp [isSingle,one])
        simp [zero,singleLength,one]

private theorem constant_count (s : System) (h : Val) :
    (row h (symbols s)).countP isConst = constants s := by
  unfold constants
  induction symbols s with
  | nil => rfl
  | cons a u ih =>
    change (nodes h a ++ row h u).countP _ = _
    rw [List.countP_append,ih]
    cases a with
    | con => simp [nodes,isConst,Nat.add_comm]
    | var x =>
      have zero : (nodes h (.var x)).countP isConst = 0 :=
        List.countP_eq_zero.mpr (by
          intro z m
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
          simp [isConst])
      simp [zero]

/-- The sum of all singleton image lengths is at most C. -/
theorem singleton_bound {s : System} {h : Val} (q : sysQuad s) (mn : Minimum s h) :
    ((symbols s).map (singleLength s h)).sum ≤ constants s := by
  obtain ⟨fs,_,inc,c⟩ := letter_paths q mn
  have hs : (fun a => isSingle s a && free s a) = isSingle s := by
    funext a
    unfold free
    cases isSingle s a <;> simp
  have hc : (fun a => isConst a && free s a) = isConst := by
    funext a
    unfold free
    cases isConst a <;> simp
  have k := opposite s fs c
  rw [inc.countP_eq,inc.countP_eq,List.countP_filter,List.countP_filter,
    hs,hc,single_count,constant_count] at k
  exact k

end Qwe.Dual.Pre
