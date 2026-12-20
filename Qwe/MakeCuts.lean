import Qwe.Incidence
import Qwe.Splice
import Qwe.Cuts

/-! §4.3. Index the cut paths. A path contributes one ID to both
readings and one signed list of labels, even when that list is empty. -/
namespace Qwe.Dual

abbrev CP := Strand (Occ × Occ) Link
abbrev PairingList := List (CP × Nat)

def diagram (q : CP × Nat) := (q.2,q.1.left,q.1.right)
def dict (ps : List CP) : Spell := fun i =>
  ((ps[i]?).map Strand.word).getD []

theorem lookup {ps : List CP} {q : CP × Nat} (h : q ∈ ps.zipIdx) :
    dict ps q.2 = q.1.word := by
  rcases q with ⟨s,i⟩
  obtain ⟨_,b,e⟩ := List.mem_zipIdx h
  simp only [Nat.zero_add,Nat.sub_zero] at b e
  simp [dict,List.getElem?_eq_getElem b,e]

theorem list_subst {A B : Type} (l : List A) {f g : A → List B}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a (by simp),ih fun i m => h i (by simp [m])]

theorem read_interior (ps : List CP) (r : Rows) (b : Bool) :
    ((surround b r (ps.zipIdx.map diagram)).flatMap (fun v => phrase (dict ps) v.1)).map
      Prod.fst = (ps.flatMap Strand.word).map Prod.fst := by
  have empty : (fixed b r).flatMap (fun v => phrase (dict ps) v.1) = [] := by
    simp [fixed,List.flatMap_map,phrase]
  rw [surround,List.flatMap_append,empty,List.nil_append,List.flatMap_map,List.flatMap_map]
  have eq : ps.zipIdx.flatMap (fun q => phrase (dict ps)
      (some (diagram q).1)) = (ps.zipIdx.map Prod.fst).flatMap Strand.word := by
    rw [List.flatMap_map]
    exact list_subst _ (fun _ h => lookup h)
  rw [List.zipIdx_map_fst] at eq
  exact congrArg (List.map Prod.fst) eq

private theorem transport_adj (g : Val) (b : Bool) (x y : KP) (w : List (Link × Bool)) :
    adj (transport g b x) (moveLetters b w) (transport g b y) =
      (adj x w y).map (Prod.map (transport g b) (transport g b)) := by
  induction w generalizing x with
  | nil => rfl
  | cons q w ih =>
    rcases q with ⟨i,d⟩
    exact congrArg (List.cons (transport g b x,transport g b (.inr (i,d))))
      (ih (.inr (i,!d)))

private theorem fixed_eq (g : Val) (r : Rows) (b : Bool) (w : Spell) :
    (fixed b r).flatMap (inflate g b w) =
      (heads r b).map (Prod.map (outer g b) (outer g b)) := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    exact congrArg (List.cons (outer g b (endAt b e.1),outer g b (endAt b e.2))) ih

private theorem move_eq (ps : List CP) (g : Val) (b : Bool) :
    ((ps.zipIdx.map diagram).map (fun p => (some p.1, pick b p.2.1, pick b p.2.2))).flatMap
        (inflate g b (dict ps)) =
      (ps.flatMap edges).map (Prod.map (transport g b) (transport g b)) := by
  have h (q : CP × Nat) (m : q ∈ ps.zipIdx) :
      inflate g b (dict ps) (some q.2,pick b q.1.left,pick b q.1.right) =
      (edges q.1).map (Prod.map (transport g b) (transport g b)) := by
    simp only [inflate,phrase,lookup m]
    exact transport_adj g b (.inl _) (.inl _) _
  have eq := list_subst ps.zipIdx (f := fun q => inflate g b (dict ps)
       (some q.2,pick b q.1.left,pick b q.1.right))
       (g := fun q => (edges q.1).map (Prod.map (transport g b) (transport g b))) h
  rw [List.flatMap_map,List.flatMap_map]
  apply eq.trans
  rw [List.map_flatMap]
  exact (List.flatMap_map Prod.fst (fun q : CP => (edges q).map (Prod.map (transport g b) (transport g b))) ps.zipIdx).symm.trans
    (by rw [List.zipIdx_map_fst])


/-- The same indexed slots partition the matching on letters in two ways. -/
structure Decomposition (g : Val) (r : Rows) (xs : List Nat) (bs : Selections) (w : Spell) : Prop where
  exactJ : (bs.flatMap (fun a => [a.2.1,a.2.2])).Perm (joints r)
  uniq : (bs.map Prod.fst).Nodup
  labels : ∀ b, (((surround b r bs).flatMap (fun v => phrase w v.1)).map Prod.fst).Perm
    (internals g xs)
  parts : ∀ b, Same ((surround b r bs).flatMap (inflate g b w)) (matchRows (lr g) r)

theorem cut_paths {g : Val} {r : Rows} {cs : List CTag} {xs : List Nat}
    (ok : soundRows g r) (mk : (marks r).Perm (collection cs xs)) (nx : xs.Nodup)
    (root : Rooted (matchRows (lr g) r)) :
    ∃ (bs : Selections) (w : Spell), Decomposition g r xs bs w := by
  have both := cuts_spec ok false
  obtain ⟨ps,edge,pair,marks⟩ := splice (matchRows (cuts g) r) (joints r) (internals g xs)
    (cut_inc mk both.2) (cut_root g r root both.1) (dots_nd xs _ nx)
  refine ⟨ps.zipIdx.map diagram,dict ps,?_,?_,?_,?_⟩
  · have eq : ((ps.zipIdx.map Prod.fst).flatMap ends).Perm (joints r) := by
      rw [List.zipIdx_map_fst]; exact pair
    rw [List.flatMap_map] at eq ⊢
    exact eq
  · rw [List.map_map]
    change (ps.zipIdx.map Prod.snd).Nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  · intro b; rw [read_interior]; exact marks
  · intro b
    rw [surround,List.flatMap_append,fixed_eq,move_eq]
    exact ((Same.refl _).append (edge.map (transport g b))).trans
      (Same.of_perm (cuts_spec ok b).1.symm)

end Qwe.Dual
