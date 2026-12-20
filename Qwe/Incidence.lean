import Qwe.Front

/-! Counting places of the two kinds of matchings in §4. -/
namespace Qwe.Dual

variable {A B : Type}

theorem mix (a b c d : List A) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  exact .append_left _ (List.perm_append_comm_assoc _ _ _)

theorem concat_perm (l : List A) (f g : A → List B) (h : ∀ x ∈ l, (f x).Perm (g x)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x (by simp)).append (ih fun a m => h a (by simp [m]))

theorem distribute (l : List A) (f g : A → List B) :
    (l.flatMap (fun x => f x ++ g x)).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (mix ..)

theorem unzip_ports (l u : List A) (h : l.length = u.length) :
    (ports (l.zip u)).Perm (l ++ u) := by
  induction l generalizing u with
  | nil => cases u <;> simp_all [ports]
  | cons a l ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      change (a :: b :: ports (l.zip u)).Perm (a :: (l ++ b::u))
      exact .cons _ ((List.Perm.cons b (ih u (by simpa using h))).trans List.perm_middle.symm)

theorem paired_ports (r : Rows) (f : List Occ → List A)
    (ok : ∀ e ∈ r, (f e.1).length = (f e.2).length) :
    (ports (matchRows f r)).Perm (r.flatMap (fun e => f e.1 ++ f e.2)) := by
  simp only [matchRows,ports,List.flatMap_assoc]
  exact concat_perm _ _ _ fun e h => unzip_ports _ _ (ok e h)


theorem collection_nd {cs : List A} {xs : List B} (nc : cs.Nodup) (nx : xs.Nodup) :
    (collection cs xs).Nodup := by
  rw [collection,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Sum.inl.inj e)) nc
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun x _ => by simp, List.Pairwise.imp ?_ nx⟩
    intro i j h p mp q mq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
    rcases mp with rfl | rfl <;> rcases mq with rfl | rfl <;> simp [h]
  · intro p hp q hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hq
    simp at hx
    rcases hx with rfl | rfl <;> simp

theorem dots_nd (xs : List Nat) (f : Nat → Nat) (nx : xs.Nodup) :
    (xs.flatMap (fun x => dots x (f x))).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro x _
    rw [dots,List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Prod.mk.inj e).2) List.nodup_range
  · apply List.Pairwise.imp _ nx
    intro x y h i m j n
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp n
    simp [h]

private theorem two_ins (v : List Link) :
    (ins (A := A) false v ++ ins true v).Perm (collection [] v) := by
  induction v with
  | nil => exact .rfl
  | cons x v ih =>
    change (Sum.inr (x,false) :: (ins false v ++ Sum.inr (x,true) :: ins true v)).Perm
      (Sum.inr (x,false) :: Sum.inr (x,true) :: collection (A := A) [] v)
    exact .cons _ (List.perm_middle.trans (.cons _ ih))


variable {g : Val} {r : Rows} {cs : List CTag} {xs : List Nat}

private theorem expand_col (f : Occ → List (Port A Link)) (sizeOfX : Nat → Nat)
    (onVar : ∀ x b, f (.inr (x,b)) = ins b (dots x (sizeOfX x)))
    (mk : (marks r).Perm (collection cs xs)) :
    ((marks r).flatMap f).Perm
      ((cs.map Sum.inl).flatMap f ++ collection [] (xs.flatMap fun x => dots x (sizeOfX x))) := by
  apply (mk.flatMap_right f).trans
  rw [collection,List.flatMap_append]
  apply List.Perm.append_left
  simp only [collection, List.flatMap_assoc,List.map_nil,List.nil_append]
  apply concat_perm
  intro x _
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,onVar]
  exact two_ins _

private theorem csplit (g : Val) (u : List Occ) :
    (cuts g u).Perm ((seams u).map Sum.inl ++ u.flatMap (inner g)) := by
  induction u with
  | nil => exact .rfl
  | cons a u ih =>
    cases u with
    | nil => simp [cuts,seams]
    | cons c u =>
      change (inner g a ++ Sum.inl (a,c) :: cuts g (c::u)).Perm
        (Sum.inl (a,c) :: ((seams (c::u)).map Sum.inl ++ (inner g a ++ (c::u).flatMap (inner g))))
      exact List.perm_middle.trans (.cons _ ((ih.append_left _).trans
        (List.perm_append_comm_assoc ..)))

theorem cut_inc (mk : (marks r).Perm (collection cs xs))
    (ok : ∀ e ∈ r, (cuts g e.1).length = (cuts g e.2).length) :
    (ports (matchRows (cuts g) r)).Perm (collection (joints r) (internals g xs)) := by
  have hi := expand_col (inner g) (fun x => len g x - 1) (fun _ _ => rfl) mk
  have nils : (cs.map Sum.inl).flatMap (inner g) = [] := by
    simp [List.flatMap_map,inner]
  rw [nils,List.nil_append] at hi
  apply (paired_ports r _ ok).trans
  let u := fun e : List Occ × List Occ => (seams e.1 ++ seams e.2).map (Sum.inl (β := Link × Bool))
  let v := fun e : List Occ × List Occ => (e.1 ++ e.2).flatMap (inner g)
  have rearrange := concat_perm r (fun e => cuts g e.1 ++ cuts g e.2)
      (fun e => u e ++ v e) (by
        intro e _
        simp only [u,v,List.map_append,List.flatMap_append]
        exact ((csplit g _).append (csplit g _)).trans (mix ..))
  apply (rearrange.trans (distribute r u v)).trans
  rw [collection,joints,List.map_flatMap]
  apply List.Perm.append_left
  rw [marks,List.flatMap_assoc] at hi
  exact hi

theorem letter_inc (mk : (marks r).Perm (collection cs xs))
    (ok : soundRows g r) :
    (ports (matchRows (lr g) r)).Perm (collection cs (allLinks g xs)) := by
  have elen (u : List Occ) : (lr g u).length = (eval g (u.map untag)).length := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      change (letters g a ++ lr g u).length = (image g (untag a) ++ eval g (u.map untag)).length
      rw [List.length_append,List.length_append,ih]
      rcases a with c | ⟨x,b⟩
      · rfl
      · simp [letters,ins,dots,len,image,untag]
  have ok' (e) (he : e ∈ r) : (lr g e.1).length = (lr g e.2).length := by
    rw [elen,elen,(ok e he).2.2.2]
  apply (paired_ports r _ ok').trans
  have hi := expand_col (letters g) (len g) (fun _ _ => rfl) mk
  have eq : (cs.map Sum.inl).flatMap (letters g) = cs.map Sum.inl := by
    clear hi mk; induction cs with
    | nil => rfl
    | cons a cs ih => exact congrArg (Sum.inl a :: ·) ih
  rw [eq,marks,List.flatMap_assoc] at hi
  simpa only [List.flatMap_append,lr,collection,allLinks,List.map_nil,List.nil_append] using hi


private theorem row_place (b : Bool) (u : List Occ) (ne : u ≠ []) :
    (endAt b u :: (seams u).map (pick b)).Perm u := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    cases u with
    | nil => cases b <;> exact .rfl
    | cons c u =>
      have tail := ih (by simp)
      cases b with
      | false => exact .cons _ tail
      | true =>
        have h : endAt true (a::c::u) = endAt true (c::u) := by simp [endAt]
        rw [h]
        exact (List.Perm.swap ..).trans (.cons _ tail)

theorem occupied (b : Bool) {bs : Selections}
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (js : (bs.flatMap (fun a => [a.2.1,a.2.2])).Perm (joints r)) :
    (ports ((surround b r bs).map Prod.snd)).Perm (marks r) := by
  let f := fun e : List Occ × List Occ => [endAt b e.1, endAt b e.2]
  let h := fun e : List Occ × List Occ => (seams e.1 ++ seams e.2).map (pick b)
  have eq : (ports ((surround b r bs).map Prod.snd)).Perm (r.flatMap f ++ r.flatMap h) := by
    have p := js.map (pick b)
    simp only [joints,List.map_flatMap,List.map_cons,List.map_nil] at p
    simp only [surround,fixed,ports,List.map_append,List.flatMap_append,List.flatMap_map]
    exact .append .rfl p
  apply (eq.trans (distribute r f h).symm).trans
  apply concat_perm
  intro e m
  have q := (row_place b _ (ne e m).1).append (row_place b _ (ne e m).2)
  simp only [f,h,List.map_append]
  exact (mix [endAt b e.1] [endAt b e.2] _ _).trans q

theorem transfer_root {l u : List (Port A B × Port A B)}
    (orig : Rooted l) (p : Same u l) : Rooted u := by
  intro F base flip across x m
  apply orig F base flip _ x (p.ports.mem_iff.mp m)
  intro ⟨a,b⟩ mb
  rcases p.symm.mem mb with e | e
  · exact across _ e
  · exact (across _ e).symm

theorem cut_root (g : Val) (r : Rows) (root : Rooted (matchRows (lr g) r))
    (pr : (matchRows (lr g) r).Perm ((heads r false).map (Prod.map (outer g false) (outer g false)) ++
      (matchRows (cuts g) r).map (Prod.map (transport g false) (transport g false)))) :
    Rooted (matchRows (cuts g) r) := by
  intro F init flip edge x m
  let U : LP → Prop
    | .inl _ => True
    | .inr ((_,0),_) => True
    | .inr ((i,j+1),b) => F (.inr ((i,j),b))
  have out (a : Occ) : U (outer g false a) := by
    rcases a with _ | ⟨_,_⟩ <;> trivial
  have tr (a : KP) : U (transport g false a) ↔ F a := by
    rcases a with c | ⟨⟨i,j⟩,d⟩
    · exact iff_of_true (out _) (init _)
    · exact Iff.rfl
  have ru := transfer_root root (Same.of_perm pr.symm)
  apply (tr x).mp
  apply ru U (by intro; trivial)
  · rintro ⟨i,j⟩
    cases j with
    | zero => exact Iff.rfl
    | succ j => exact flip (i,j)
  · intro p mp
    rcases List.mem_append.mp mp with mf | mt
    · obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp mf
      exact iff_of_true (out a) (out b)
    · obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp mt
      exact (tr a).trans ((edge _ m).trans (tr b).symm)
  · obtain ⟨⟨a,b⟩,ab,mem⟩ := List.mem_flatMap.mp m
    refine List.mem_flatMap.mpr ⟨_, List.mem_append_right _
      (List.mem_map_of_mem (f := Prod.map (transport g false) (transport g false)) ab),?_⟩
    exact List.mem_map_of_mem (f := transport g false) (l := [a,b]) mem

end Qwe.Dual
