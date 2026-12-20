import Qwe.Strand

/-!
# Decomposition of a rooted pairing (§4.1–4.3)

For each internal label b its two ports are paired across an implicit link.
Contract that link and its two incident edges into one edge. A component
with no exterior port would violate rootedness. In particular the incident
edges are distinct. Undo the contraction by inserting b, with the correct
sign, at one traversal of the contracted edge. Incidence is counted with
multiplicity throughout, including coincidences of exterior labels.
-/

namespace Qwe.Dual
variable {A B : Type}

private abbrev Pairing (A B : Type) := List (Port A B × Port A B)

private def boundary (as : List A) (bs : List B) : List (Port A B) :=
  as.map Sum.inl ++ bs.flatMap (fun b => [Sum.inr (b,false), Sum.inr (b,true)])

private theorem external {as : List A} {bs : List B} {b : B} (fresh : b ∉ bs) (d : Bool) :
    (Sum.inr (b,d) : Port A B) ∉ boundary as bs := by
  simp [boundary]
  exact fun x h => ⟨fun e => False.elim (fresh (e ▸ h)),fun e => False.elim (fresh (e ▸ h))⟩

private theorem first (as : List A) (bs : List B) (b : B) :
    (boundary as (b::bs)).Perm (.inr (b,false) :: .inr (b,true) :: boundary as bs) :=
  List.perm_middle.trans (.cons _ List.perm_middle)

private theorem pick {P : Type} {l : List (P × P)} {x : P} (m : x ∈ ports l) :
    ∃ y t, Same l ((x,y) :: t) := by
  obtain ⟨⟨y,z⟩,pair,e⟩ := List.mem_flatMap.mp m
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp pair
  have perm : Same (s ++ (y,z) :: t) ((y,z) :: (s ++ t)) := .of_perm List.perm_middle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with rfl | rfl
  · exact ⟨_,_,perm⟩
  · exact ⟨_,_,perm.trans (.flip _ _ _)⟩

private theorem root_perm {l r : Pairing A B} (h : Rooted l) (p : Same l r) : Rooted r := by
  intro F ha hb he x mx
  apply h F ha hb _ x (p.ports.mem_iff.mpr mx)
  rintro ⟨a,b⟩ m
  rcases p.mem m with m | m
  · exact he _ m
  · exact (he _ m).symm

/-! A component consisting of one internal pair cannot be rooted. -/

private def clearOf (b : B) (x : Port A B) : Prop :=
  x ≠ Sum.inr (b,false) ∧ x ≠ Sum.inr (b,true)

private theorem clear_mem {as : List A} {bs : List B} {b : B} (fresh : b ∉ bs)
    {x : Port A B} (m : x ∈ boundary as bs) : clearOf b x :=
  ⟨fun e => external fresh false (e ▸ m), fun e => external fresh true (e ▸ m)⟩

private theorem not_isolated {b : B} {t : Pairing A B}
    (root : Rooted ((.inr (b,false),.inr (b,true)) :: t))
    (free : ∀ x ∈ ports t, clearOf b x) : False := by
  have edge : ∀ p ∈ ((.inr (b,false),.inr (b,true)) :: t), clearOf b p.1 ↔ clearOf b p.2 := by
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · simp [clearOf]
    · have h1 := free p.1 (List.mem_flatMap.mpr ⟨p,m,by simp⟩)
      have h2 := free p.2 (List.mem_flatMap.mpr ⟨p,m,by simp⟩)
      exact iff_of_true h1 h2
  have h := root (clearOf b) (by simp [clearOf]) (by simp [clearOf]) edge
    (.inr (b,false)) (List.mem_cons_self ..)
  exact h.1 rfl

private theorem root_contract {b : B} {x y : Port A B} {t : Pairing A B}
    (root : Rooted ((x,.inr (b,false)) :: (.inr (b,true),y) :: t))
    (free : ∀ z ∈ ports ((x,y)::t), clearOf b z) : Rooted ((x,y)::t) := by
  classical
  intro F ha hb he z mz
  let G : Port A B → Prop := fun p => if clearOf b p then F p else F x
  have same (p) (m : p ∈ ports ((x,y)::t)) : G p ↔ F p := by simp [G, free p m]
  have agree : F x ↔ F y := he _ (List.mem_cons_self ..)
  have hv : ∀ w, G (.inr (w,false)) ↔ G (.inr (w,true)) := by
    intro w
    by_cases hw : w = b
    · simp [G,clearOf,hw]
    · simpa [G,clearOf,hw] using hb w
  have lifted : ∀ p ∈ ((x,.inr (b,false)) :: (.inr (b,true),y) :: t), G p.1 ↔ G p.2 := by
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact (same x (List.mem_cons_self ..)).trans (by simp [G,clearOf])
    rcases List.mem_cons.mp m with rfl | m
    · have gy := same y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact (show G (.inr (b,true)) ↔ F x by simp [G,clearOf]).trans (agree.trans gy.symm)
    have mp : p ∈ ((x,y) :: t) := List.mem_cons_of_mem _ m
    exact (same _ (List.mem_flatMap.mpr ⟨p,mp,by simp⟩)).trans
      ((he p mp).trans (same _ (List.mem_flatMap.mpr ⟨p,mp,by simp⟩)).symm)
  have old : z ∈ ports ((x,.inr (b,false)) :: (.inr (b,true),y) :: t) := by
    simp only [ports, List.flatMap_cons, List.cons_append, List.nil_append,
      List.mem_cons] at mz ⊢
    exact mz.imp_right (fun h => .inr (.inr h))
  exact (same _ mz).mp (root G (by simp [G,clearOf,ha]) hv lifted z old)


private theorem contract {b : B} {l : Pairing A B} {as : List A} {bs : List B}
    (inc : (ports l).Perm (boundary as (b :: bs))) (root : Rooted l) (fresh : b ∉ bs) :
    ∃ x y t, Same l ((x,.inr (b,false)) :: (.inr (b,true),y) :: t) ∧
      (ports ((x,y)::t)).Perm (boundary as bs) ∧ Rooted ((x,y)::t) := by
  have h := inc.trans (first as bs b)
  obtain ⟨x,m,p⟩ := pick (h.mem_iff.mpr (List.mem_cons_self ..))
  have h1 : (x :: ports m).Perm (.inr (b,true) :: boundary as bs) :=
    (p.ports.symm.trans h).cons_inv
  have ne : x ≠ .inr (b,true) := by
    intro eq
    subst x
    exact not_isolated (root_perm root p) (fun _ mz => clear_mem fresh (h1.cons_inv.mem_iff.mp mz))
  have mem : (.inr (b,true) : Port A B) ∈ ports m := by
    have all := h1.mem_iff.mpr (List.mem_cons_self ..)
    exact (List.mem_cons.mp all).resolve_left (Ne.symm ne)
  obtain ⟨y,t,q⟩ := pick mem
  have both := p.trans ((Same.flip _ _ _).trans (.cons _ q))
  have h2 : (x :: .inr (b,true) :: y :: ports t).Perm (.inr (b,true) :: boundary as bs) :=
    (q.ports.symm.cons x).trans h1
  have h3 : (ports ((x,y)::t)).Perm (boundary as bs) :=
    ((List.Perm.swap _ _ _).trans h2).cons_inv
  exact ⟨x,y,t,both,h3,root_contract (root_perm root both)
    (fun _ mz => clear_mem fresh (h3.mem_iff.mp mz))⟩


/-! Undoing a contraction. An edge occurrence may have been traversed in
either direction, and there need not be a unique occurrence of its labels. -/

private theorem insert_word (b : B) (d : Bool) (w : List (B × Bool))
    {x y i j : Port A B} (m : (x,y) ∈ adj i w j) :
    ∃ w' r, (adj i w j).Perm ((x,y)::r) ∧
      (adj i w' j).Perm ((x,.inr (b,d)) :: (.inr (b,!d),y) :: r) ∧
      w'.Perm ((b,d)::w) := by
  induction w generalizing i with
  | nil =>
    simp [adj] at m
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨[(b,d)],[],.rfl,.rfl,.rfl⟩
  | cons a w ih =>
    rcases a with ⟨c,e⟩
    rw [adj] at m
    rcases List.mem_cons.mp m with eq | m
    · cases eq
      exact ⟨(b,d)::(c,e)::w, adj (.inr (c,!e)) w j,.rfl,.rfl,.rfl⟩
    obtain ⟨w',r,old,new,words⟩ := ih m
    let p := (i, (Sum.inr (c,e) : Port A B))
    refine ⟨(c,e)::w',p::r,(old.cons p).trans (.swap _ _ _),?_,?_⟩
    · exact (new.cons p).trans (List.Perm.swap _ _ _ |>.trans (.cons _ (.swap _ _ _)))
    · exact (words.cons (c,e)).trans (.swap _ _ _)

private theorem insert_path (b : B) (d : Bool) (ps : List (Strand A B))
    {x y : Port A B} (m : (x,y) ∈ ps.flatMap edges) :
    ∃ qs : List (Strand A B), ∃ r, (ps.flatMap edges).Perm ((x,y)::r) ∧
      (qs.flatMap edges).Perm ((x,.inr (b,d)) :: (.inr (b,!d),y) :: r) ∧
      (qs.flatMap ends) = ps.flatMap ends ∧
      (qs.flatMap Strand.word).Perm ((b,d) :: ps.flatMap Strand.word) := by
  induction ps with
  | nil => cases m
  | cons p ps ih =>
    rw [List.flatMap_cons] at m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨w,r,old,new,words⟩ := insert_word b d p.word (i := .inl p.left) (j := .inl p.right) m
      exact ⟨{p with word := w} :: ps,r ++ ps.flatMap edges, old.append_right _,
        new.append_right _,rfl,words.append_right _⟩
    · obtain ⟨qs,r,old,new,endsEq,words⟩ := ih m
      refine ⟨p::qs,edges p ++ r,?_,?_,?_,?_⟩
      · exact (old.append_left (edges p)).trans List.perm_middle
      · exact (new.append_left (edges p)).trans (List.perm_middle.trans (.cons _ List.perm_middle))
      · simp only [List.flatMap_cons,endsEq]
      · exact (words.append_left p.word).trans List.perm_middle


private theorem uncontract (b : B) {x y : Port A B} {t : Pairing A B} {ps : List (Strand A B)}
    (s : Same (ps.flatMap edges) ((x,y) :: t)) :
    ∃ qs : List (Strand A B),
      Same (qs.flatMap edges) ((x,.inr (b,false)) :: (.inr (b,true),y) :: t) ∧
      (qs.flatMap ends) = ps.flatMap ends ∧
      ((qs.flatMap Strand.word).map Prod.fst).Perm (b::(ps.flatMap Strand.word).map Prod.fst) := by
  rcases s.symm.mem (List.mem_cons_self ..) with m | m
  · obtain ⟨qs,r,old,new,e,w⟩ := insert_path b false ps m
    have rem : Same r t := ((Same.of_perm old).symm.trans s).cons_inv
    exact ⟨qs,(Same.of_perm new).trans (rem.cons _ |>.cons _),e,w.map Prod.fst⟩
  · obtain ⟨qs,r,old,new,e,w⟩ := insert_path b true ps m
    have rem : Same r t := ((Same.of_perm old).symm.trans (s.trans (.flip _ _ _))).cons_inv
    refine ⟨qs, (Same.of_perm new).trans ?_, e, w.map Prod.fst⟩
    exact (Same.flip _ _ _).trans ((Same.cons _ (.flip _ _ _)).trans
      ((Same.of_perm (.swap _ _ _)).trans (rem.cons _ |>.cons _)))

/-! With no internal links each remaining edge is a strand with empty word. -/

private theorem trivial_paths (l : Pairing A B)
    (all : ∀ p ∈ ports l, ∃ a, p = .inl a) :
    ∃ ps : List (Strand A B), ps.flatMap edges = l ∧
      (ps.flatMap ends).map Sum.inl = ports l ∧ ps.flatMap Strand.word = [] := by
  induction l with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    change ∀ p ∈ x::y::ports l, ∃ a, p = Sum.inl a at all
    obtain ⟨a,rfl⟩ := all x (List.mem_cons_self ..)
    obtain ⟨c,rfl⟩ := all y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨ps,he,hp,hw⟩ := ih (fun p m => all p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
    refine ⟨⟨a,[],c⟩::ps,?_,?_,?_⟩
    · rw [List.flatMap_cons, he]
      rfl
    · rw [List.flatMap_cons,List.map_append,hp]
      rfl
    · rw [List.flatMap_cons,hw]
      rfl


/-- Decompose the entire pairing into paths including all internal labels
exactly once. External names may repeat. The pairing is recovered as an
undirected multiset, while the two lists of ends and labels retain their
given multiplicities. -/
theorem splice (l : List (Port A B × Port A B)) (as : List A) (bs : List B)
    (inc : (ports l).Perm (as.map Sum.inl ++
      bs.flatMap (fun b => [Sum.inr (b,false), Sum.inr (b,true)])))
    (root : Rooted l) (uniq : bs.Nodup) :
    ∃ ps : List (Strand A B), Same (ps.flatMap edges) l ∧ (ps.flatMap ends).Perm as ∧
      ((ps.flatMap Strand.word).map Prod.fst).Perm bs := by
  induction bs generalizing l with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil] at inc
    have h : ∀ p ∈ ports l, ∃ a, p = .inl a := by
      intro p m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp (inc.mem_iff.mp m)
      exact ⟨a,rfl⟩
    obtain ⟨ps,e,z,w⟩ := trivial_paths l h
    refine ⟨ps,.of_perm (.of_eq e),?_,by simp [w]⟩
    rw [← z] at inc
    simpa [List.filterMap_map, Function.comp_def, Sum.getLeft?] using inc.filterMap Sum.getLeft?
  | cons b bs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp uniq
    obtain ⟨x,y,t,orig,smaller,grounded⟩ := contract inc root fresh
    obtain ⟨ps,p,e,w⟩ := ih _ smaller grounded rest
    obtain ⟨qs,q,a,v⟩ := uncontract b p
    exact ⟨qs,q.trans orig.symm,a ▸ e,v.trans (w.cons b)⟩

end Qwe.Dual

namespace Qwe.Dual
variable {A B : Type}

/-! ## Reversing a strand -/

def revWord (w : List (B × Bool)) := w.reverse.map fun p => (p.1,!p.2)

def Strand.rev (p : Strand A B) : Strand A B := ⟨p.right, revWord p.word, p.left⟩

@[simp] theorem revWord_revWord (w : List (B × Bool)) : revWord (revWord w) = w := by
  simp [revWord,List.map_reverse,Function.comp_def]

@[simp] theorem Strand.rev_rev (p : Strand A B) : p.rev.rev = p := by
  simp [Strand.rev]

theorem adj_join (x y : Port A B) (w u : List (B × Bool)) (b : B) (d : Bool) :
    adj x (w ++ (b,d)::u) y =
      adj x w (.inr (b,d)) ++ adj (.inr (b,!d)) u y := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i,s⟩
    rw [List.cons_append,adj,adj,List.cons_append,ih]

theorem adj_rev (x : Port A B) (w : List (B × Bool)) (y : Port A B) :
    adj y (revWord w) x = (adj x w y).reverse.map Prod.swap := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i,s⟩
    have hr : revWord ((i,s)::w) = revWord w ++ [(i,!s)] := by simp [revWord]
    rw [hr,adj_join,ih,adj,adj]
    simp

theorem edges_rev (p : Strand A B) : edges p.rev = (edges p).reverse.map Prod.swap :=
  adj_rev _ _ _

theorem Same.swap_all {P : Type} (l : List (P × P)) : Same (l.map Prod.swap) l := by
  unfold Same symmList
  simp [List.map_map, Function.comp_def, Prod.swap_swap]
  exact List.perm_append_comm

theorem same_rev (p : Strand A B) : Same (edges p.rev) (edges p) := by
  rw [edges_rev]
  exact (Same.of_perm ((List.reverse_perm _).map Prod.swap)).trans (.swap_all _)

end Qwe.Dual

namespace Qwe.Dual
variable {A B P : Type}

private theorem projection (l : List (P × P)) :
    ((symmList l).map Prod.fst).Perm (ports l) := by
  induction l with
  | nil => exact .rfl
  | cons p l ih =>
    have h : (symmList (p::l)).Perm (p :: p.swap :: symmList l) :=
      .cons _ List.perm_middle
    exact (h.map Prod.fst).trans (.cons _ (.cons _ ih))

private theorem deterministic {l : List (P × P)} {x y z : P}
    (uniq : (l.map Prod.fst).Nodup)
    (one : (x,y) ∈ l) (two : (x,z) ∈ l) : y = z := by
  induction l with
  | nil => cases one
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at uniq
    rcases List.mem_cons.mp one with e | m
    · subst p
      rcases List.mem_cons.mp two with e | t
      · exact (Prod.mk.inj e).2.symm
      · exact False.elim (uniq.1 (List.mem_map.mpr ⟨_,t,rfl⟩))
    rcases List.mem_cons.mp two with e | t
    · subst p
      exact False.elim (uniq.1 (List.mem_map.mpr ⟨_,m,rfl⟩))
    · exact ih uniq.2 m t

private theorem path_forced {l : List (Port A B × Port A B)}
    (uniq : (l.map Prod.fst).Nodup)
    {x : Port A B} {y z : A} {w v : List (B × Bool)}
    (one : adj x w (.inl y) ⊆ l) (two : adj x v (.inl z) ⊆ l) : w = v ∧ y = z := by
  induction w generalizing x v with
  | nil =>
    cases v with
    | nil =>
      have eq := deterministic uniq (one (List.mem_cons_self ..)) (two (List.mem_cons_self ..))
      exact ⟨rfl,Sum.inl.inj eq⟩
    | cons j v =>
      rcases j with ⟨j,d⟩
      have eq := deterministic uniq (one (List.mem_cons_self ..)) (two (List.mem_cons_self ..))
      cases eq
  | cons i w ih =>
    rcases i with ⟨i,s⟩
    cases v with
    | nil =>
      have eq := deterministic uniq (one (List.mem_cons_self ..)) (two (List.mem_cons_self ..))
      cases eq
    | cons j v =>
      rcases j with ⟨j,d⟩
      have eq := deterministic uniq (one (List.mem_cons_self ..)) (two (List.mem_cons_self ..))
      cases eq
      have o : adj (.inr (i,!s)) w (.inl y) ⊆ l := fun _ m => one (List.mem_cons_of_mem _ m)
      have t : adj (.inr (i,!s)) v (.inl z) ⊆ l := fun _ m => two (List.mem_cons_of_mem _ m)
      obtain ⟨rfl,rfl⟩ := ih o t
      exact ⟨rfl,rfl⟩

private theorem adj_ends {x : Port A B} {a : A} (w : List (B × Bool)) (y : Port A B) :
    .inl a ∈ ports (adj x w y) ↔ .inl a = x ∨ .inl a = y := by
  induction w generalizing x with
  | nil => simp [ports,adj]
  | cons p w ih =>
    rcases p with ⟨i,s⟩
    rw [adj]
    change .inl a ∈ x :: .inr (i,s) :: ports (adj (.inr (i,!s)) w y) ↔ _
    simp [ih]

private theorem flat_ends {a : A} {ps : List (Strand A B)} :
    .inl a ∈ ports (ps.flatMap edges) ↔ ∃ p ∈ ps, a = p.left ∨ a = p.right := by
  induction ps with
  | nil => simp [ports]
  | cons p ps ih =>
    rw [List.flatMap_cons]
    change Sum.inl a ∈ (edges p ++ ps.flatMap edges).flatMap (fun q => [q.1,q.2]) ↔ _
    rw [List.flatMap_append, List.mem_append]
    change .inl a ∈ ports (edges p) ∨ .inl a ∈ ports (ps.flatMap edges) ↔ _
    simp [edges, adj_ends, ih]


private theorem sub_list {l r t : List (P × P)} (s : Same l r) (m : r ⊆ t) :
    l ⊆ symmList t := by
  rintro ⟨x,y⟩ f
  rcases s.mem f with o | o
  · exact List.mem_append.mpr (.inl (m o))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(y,x),m o,rfl⟩))

private theorem strand_sub {ps : List (Strand A B)} {p : Strand A B} (h : p ∈ ps) :
    edges p ⊆ ps.flatMap edges := fun _ e => List.mem_flatMap.mpr ⟨p,h,e⟩

private theorem forced {l : List (Port A B × Port A B)} (uniq : (l.map Prod.fst).Nodup)
    {p q : Strand A B} (x : p.left = q.left) (u : edges p ⊆ l) (v : edges q ⊆ l) : p = q := by
  rcases p with ⟨i,w,y⟩
  rcases q with ⟨j,z,r⟩
  change i = j at x
  subst j
  obtain ⟨rfl,rfl⟩ := path_forced (x := .inl i) (w := w) (v := z) (y := y) (z := r) uniq u v
  rfl

/-- A path can be read in two directions, both determined by its starting end. -/
theorem find_strand {ps qs : List (Strand A B)}
    (pair : Same (ps.flatMap edges) (qs.flatMap edges))
    (uniq : (ports (ps.flatMap edges)).Nodup)
    {p : Strand A B} (hp : p ∈ ps) : p ∈ qs ∨ Strand.rev p ∈ qs := by
  have start : .inl p.left ∈ ports (ps.flatMap edges) := flat_ends.mpr ⟨p,hp,.inl rfl⟩
  obtain ⟨q,hq,e⟩ := flat_ends.mp (pair.ports.mem_iff.mp start)
  have nodup := (projection _).symm.nodup (pair.ports.nodup uniq)
  have sub : edges p ⊆ symmList (qs.flatMap edges) :=
    fun _ f => sub_list pair (fun _ m => m) (strand_sub hp f)
  rcases e with e | e
  · have eq := forced nodup e sub (sub_list (Same.refl _) (strand_sub hq))
    exact .inl (eq ▸ hq)
  · have eq := forced (q := q.rev) nodup e sub (sub_list (same_rev q) (strand_sub hq))
    exact .inr (by rw [eq,Strand.rev_rev]; exact hq)

theorem Same.append_cancel_left {l r t : List (P × P)}
    (h : Same (l ++ r) (l ++ t)) : Same r t := by
  induction l with
  | nil => exact h
  | cons p l ih => exact ih (Same.cons_inv (p := p) h)


/-- Pair two complete decompositions of a matching, allowing each path to
be reversed independently. Unique exterior ports are needed here. -/
theorem unique_strands {ps qs : List (Strand A B)}
    (pair : Same (ps.flatMap edges) (qs.flatMap edges))
    (uniq : (ports (ps.flatMap edges)).Nodup) :
    ∃ rs : List (Strand A B × Strand A B), (rs.map Prod.fst).Perm ps ∧
      (rs.map Prod.snd).Perm qs ∧ (∀ a ∈ rs, a.1 = a.2 ∨ a.1 = Strand.rev a.2) := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => exact ⟨[],.rfl,.rfl,by simp⟩
    | cons q qs =>
      have h := pair.ports.mem_iff.mpr (flat_ends.mpr ⟨q,List.mem_cons_self ..,.inl rfl⟩)
      cases h
  | cons p ps ih =>
    have head : ∃ q ∈ qs, (p = q ∨ p = q.rev) ∧ Same (edges q) (edges p) := by
      rcases find_strand pair uniq (List.mem_cons_self ..) with m | m
      · exact ⟨p,m,.inl rfl,.refl _⟩
      · exact ⟨p.rev,m,.inr p.rev_rev.symm,same_rev p⟩
    obtain ⟨q,m,e,perm⟩ := head
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
    have order : (s ++ q :: t).Perm (q :: (s ++ t)) := List.perm_middle
    have h := pair.trans (Same.of_perm (order.flatMap_right edges))
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have same := (h.trans (perm.append (Same.refl _))).append_cancel_left
    rw [List.flatMap_cons] at uniq
    unfold ports at uniq
    rw [List.flatMap_append] at uniq
    obtain ⟨rs,l,r,each⟩ := ih same (List.nodup_append.mp uniq).2.1
    refine ⟨(p,q)::rs,l.cons p,(r.cons q).trans order.symm,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact e
    · exact each a hm

end Qwe.Dual
