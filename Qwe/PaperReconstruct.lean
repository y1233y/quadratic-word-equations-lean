import Qwe.Matching

/-!
§6.1, the converse construction. A cycle is specified by a permutation
of all the points alternating between the two matchings. The list M
contains one copy of each undirected noninitial pair. Its order and
choice of orientations only give variable names and reference signs.
No row, placement, or correspondence between the two readings is input.
-/
namespace Qwe.Rauzy.Diagram.Reconstruct

def symmetric (E : List Arc) : Prop :=
  ∀ {u v g}, (u,v,g) ∈ E → (v,u,Signed.bar g) ∈ E

def single (points : List Point) (E : List Arc) (D : List Pair) (a : Point) : Prop :=
  ∃ l, l.Perm points ∧ Alternates (endpoints E) D a l a

def close (z a h b : Point) (M : List Pair) : List Pair :=
  mates z a ++ (mates h b ++ M.flatMap fun p => mates p.1 p.2)

private theorem permute {α : Type} {u v : List α} (d : u.Nodup)
    (sub : u ⊆ v) (len : u.length = v.length) : u.Perm v := by
  induction u generalizing v with
  | nil =>
    have nv : v = [] := List.length_eq_zero_iff.mp len.symm
    rw [nv]
  | cons x u ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    have p : (l ++ x::r).Perm (x::(l ++ r)) := List.perm_middle
    obtain ⟨out,du⟩ := List.nodup_cons.mp d
    refine (List.Perm.cons x (ih du ?_ ?_)).trans p.symm
    · intro y hy
      have hit := p.mem_iff.mp (sub (List.mem_cons_of_mem _ hy))
      exact (List.mem_cons.mp hit).resolve_left (fun h => out (h ▸ hy))
    · simpa only [List.length_cons,Nat.succ.injEq] using len.trans p.length_eq

private def vars (m : Place) (ids : List Nat) :=
  ids.flatMap fun i => mates (m i false) (m i true)

variable {m : Place} {z h a b : Point} {E : List Arc} {D : List Pair}
  {ids : List Nat} {P : List Point} {u : Row}

private theorem choose_name {p q : Point} (hit : (p,q) ∈ vars m ids) :
    ∃ i ∈ ids, ∃ d, m i d = p ∧ m i (!d) = q := by
  obtain ⟨i,mi,e⟩ := List.mem_flatMap.mp hit
  simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,mi,false,rfl,rfl⟩
  · exact ⟨_,mi,true,rfl,rfl⟩

private theorem named_once (nd : ((vars m ids).map Prod.fst).Nodup) : ids.Nodup := by
  induction ids with
  | nil => exact .nil
  | cons i ids ih =>
    change (m i false :: m i true :: (vars m ids).map Prod.fst).Nodup at nd
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨fun hi => out (List.mem_cons_of_mem _ ?_),
      ih (List.nodup_cons.mp d).2⟩
    exact List.mem_map.mpr ⟨(m i false,m i true),
      List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩,rfl⟩

private theorem vars_length (m : Place) (ids : List Nat) :
    (vars m ids).length = 2 * ids.length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change (mates (m i false) (m i true) ++ vars m ids).length = _
    rw [List.length_append,ih,List.length_cons]
    simp [mates]; omega

private theorem first {x y : Point} {l : List Point} (p : Alternates (endpoints E) D x l y)
    (ne : l ≠ []) : x ∈ l := by
  cases p with
  | done => contradiction
  | step => exact List.mem_cons_self

/-- Read one gap, followed by the next variable and its gap, until
the closing pair is reached. The two directions of each gap are carried
together, even if several gaps have identical or empty words. -/
private theorem read {x : Point} {l : List Point}
    (p : Alternates (endpoints E) D x l a) (ne : l ≠ []) (out : a ∉ l.tail)
    (rev : symmetric E) (perf : Perfect P D) (aux : D = mates z a ++ vars m ids) :
    ∃ g u, (names u ⊆ ids) ∧
      (both x (initial m z u) g ++ gaps m z u) ⊆ E ∧
      (both x (initial m z u) g ++ gaps m z u).map Prod.fst = l := by
  induction p with
  | done => contradiction
  | @step x y c a l gap var rest ih =>
    obtain ⟨⟨x',y',g⟩,hg,eq⟩ := List.mem_map.mp gap
    change (x',y') = (x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have boths : both x' y' g ⊆ E := by
      intro v hv
      simp only [both,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact hg
      · exact rev hg
    by_cases empty : l = []
    · subst l
      cases rest
      have right : (c,z) ∈ D := by rw [aux]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have eq := (perf.get (perf.paired var).2).symm.trans (perf.get right)
      subst y'
      exact ⟨g,[],by simp [names],by simpa only [initial,gaps,List.append_nil] using boths,rfl⟩
    have nc : c ≠ a := fun e => out (List.mem_cons_of_mem _ (e ▸ first rest empty))
    have ny : y' ≠ a := fun e => out (List.mem_cons.mpr (.inl e.symm))
    have hit : (y',c) ∈ vars m ids := by
      rw [aux] at var
      rcases List.mem_append.mp var with f | f
      · simp [mates,nc,ny] at f
      · exact f
    obtain ⟨i,mi,d,di,ei⟩ := choose_name hit
    obtain ⟨g',u,sub,good,ord⟩ := ih empty
      (fun e => out (List.mem_cons_of_mem _ (List.mem_of_mem_tail e))) aux
    let v : Cell := ⟨i,d,g'⟩
    have en : entry m v = y' := di
    have ex : exit m v = c := ei
    refine ⟨g,v::u,?_,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp (show j ∈ i::names u from hj) with rfl | r
      · exact mi
      · exact sub r
    · rw [initial,en,gaps,ex]
      exact List.append_subset.mpr ⟨boths,good⟩
    · rw [initial,en,gaps,ex,List.map_append,ord]
      rfl


private theorem once {α β : Type} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun m => n (List.mem_map_of_mem m),ih d⟩

private theorem tail_free {x : Point} {l : List Point}
    (w : Alternates (endpoints E) D x l a) (nd : l.Nodup) : x ∉ l.tail := by
  cases w with
  | done => simp
  | step => exact (List.nodup_cons.mp nd).1

private theorem names_perm (p : Perfect P D) (aux : D = mates z a ++ vars m ids)
    (i : Nat) (g : Signed.Row) (sub : names u ⊆ ids)
    (depth : (gaps m z (⟨i,false,g⟩::u)).map Prod.fst |>.Perm P) :
    (names u).Perm ids := by
  have src := (auxiliary_support m z (u := ⟨i,false,g⟩::u) (by simp)).trans
      (depth.trans p.support.symm)
  have nd := src.symm.nodup p.nd
  change (z :: m i true :: (vars m (names u)).map Prod.fst).Nodup at nd
  apply permute (named_once (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2) sub
  rw [aux] at src
  have le := src.length_eq
  change (List.map Prod.fst (mates z (m i true) ++ vars m (names u))).length =
      (List.map Prod.fst (mates z a ++ vars m ids)).length at le
  rw [List.length_map,List.length_append,vars_length,List.length_map,
    List.length_append,vars_length] at le
  simp only [mates,List.length_cons,List.length_nil] at le
  omega

theorem row (cyc : single P E D a) (src : (E.map Prod.fst).Perm P)
    (rev : symmetric E) (p : Perfect P D) (aux : D = mates z a ++ vars m ids)
    (i : Nat) (finish : m i true = a) :
    ∃ g u, (names u).Perm ids ∧
      (gaps m z (⟨i,false,g⟩::u)).Perm E ∧
      (auxiliary m z (⟨i,false,g⟩::u)).Perm D := by
  obtain ⟨l,perm,w⟩ := cyc
  have nd := perm.symm.nodup (p.support.nodup p.nd)
  have ne : l ≠ [] := by
    have hit : z ∈ l := perm.mem_iff.mpr (p.support.mem_iff.mp
      (show z ∈ D.map Prod.fst by rw [aux]; exact List.mem_cons_self))
    intro h
    rw [h] at hit
    contradiction
  obtain ⟨g,u,sub,good,ord⟩ := read w ne (tail_free w nd) rev p aux
  let c : Cell := ⟨i,false,g⟩
  have ex : exit m c = a := finish
  have gapP : ((gaps m z (c::u)).map Prod.fst).Perm P := by
    rw [gaps,ex,ord]; exact perm
  have nm := names_perm p aux i g sub gapP
  refine ⟨g,u,nm,?_,?_⟩
  · apply permute (once (gapP.symm.nodup (p.support.nodup p.nd)))
    · rw [gaps,show exit m ⟨i,false,g⟩ = a from ex]; exact good
    · simpa only [List.length_map] using (gapP.trans src.symm).length_eq
  · change (mates z (m i true) ++ vars m (names u)).Perm D
    rw [aux,finish]
    exact List.Perm.append_left _ (nm.flatMap_right _)

private def loc : List Pair → Place
  | [],_,_ => none
  | p::_,0,d => if d then p.2 else p.1
  | _::l,i+1,d => loc l i d

private theorem index (l : List Pair) :
    vars (loc l) (List.range l.length) = l.flatMap fun p => mates p.1 p.2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.length_cons,List.range_succ_eq_map,vars,List.flatMap_cons,List.flatMap_map]
    change mates p.1 p.2 ++ vars (loc l) (List.range l.length) = _
    rw [ih,List.flatMap_cons]

private def rest (M : List Pair) := ((List.range M.length).map Nat.succ).map Nat.succ

private theorem inventory (M : List Pair) :
    vars (loc ((h,a)::(h,b)::M)) (rest M) = M.flatMap fun p => mates p.1 p.2 := by
  rw [rest,vars,List.flatMap_map,List.flatMap_map]
  exact index M

private theorem transfer {L R : List Pair}
    (p : L.Perm R) (perf : Perfect P R) :
    Perfect P L := by
  have maps := p.map Prod.fst
  refine ⟨maps.trans perf.support,maps.symm.nodup perf.nd,?_⟩
  intro i j e
  have q := perf.paired (p.mem_iff.mp e)
  exact ⟨q.1,p.mem_iff.mpr q.2⟩

private theorem paired_list (w : List Pair)
    (nd : ((w.flatMap fun p => mates p.1 p.2).map Prod.fst).Nodup) :
    Paired (w.flatMap fun p => mates p.1 p.2) := by
  induction w with
  | nil => intro x y e; contradiction
  | cons p w ih =>
    let t := w.flatMap fun q => mates q.1 q.2
    change (p.1::p.2::t.map Prod.fst).Nodup at nd
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have ne : p.1 ≠ p.2 := fun h => n (List.mem_cons.mpr (.inl h))
    intro x y e
    change (x,y) ∈ mates p.1 p.2 ++ t at e
    change x ≠ y ∧ (y,x) ∈ mates p.1 p.2 ++ t
    rcases List.mem_append.mp e with m | m
    · simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mates,ne,ne.symm]
    · have q := ih (List.nodup_cons.mp d).2 m
      exact ⟨q.1,List.mem_append_right _ q.2⟩

theorem top_perfect {M : List Pair} (nd : P.Nodup)
    (p : ((close z a h b M).map Prod.fst).Perm P) : Perfect P (close z a h b M) :=
  ⟨p,p.symm.nodup nd,paired_list ((z,a)::(h,b)::M) (p.symm.nodup nd)⟩

theorem bottom_perfect {M : List Pair} (nd : P.Nodup)
    (p : ((close z a h b M).map Prod.fst).Perm P) : Perfect P (close z b h a M) := by
  apply top_perfect nd
  refine List.Perm.trans ?_ p
  let t := (M.flatMap fun q => mates q.1 q.2).map Prod.fst
  change (z::b::h::a::t).Perm (z::a::h::b::t)
  exact .cons z ((List.Perm.cons b (.swap a h t)).trans
    ((List.Perm.swap a b (h::t)).trans (.cons a (.swap h b t))))

private theorem outside {W : List Pair} {x : Point} (p : Perfect P W) (h : x ∉ P) :
    partner W x = x := by
  have no : W.lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    intro q e
    have ne : x ≠ q.1 := fun h' => h (p.support.mem_iff.mp (List.mem_map.mpr ⟨q,e,h'.symm⟩))
    simpa using ne
  rw [partner,no]; rfl

theorem same_partner {U V : List Pair} (p : U.Perm V) (v : Perfect P V) :
    partner U = partner V := by
  have u := transfer p v
  funext x
  by_cases h : x ∈ P
  · obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp (v.support.mem_iff.mpr h)
    exact (u.get (p.mem_iff.mpr m)).trans (v.get m).symm
  · rw [outside v h,outside u h]

/-- The common support condition here says precisely that the
four points z,a,h,b and the ends of the remaining pairs partition
the points of the frame. Its regularity implies their distinctness. -/
theorem recover {F : Frame} {M : List Pair} (r : Regular F)
    (top : symmetric F.top) (bottom : symmetric F.bottom)
    (cover : ((close F.root a h b M).map Prod.fst).Perm F.points)
    (up : single F.points F.top (close F.root a h b M) a)
    (down : single F.points F.bottom (close F.root b h a M) b) :
    ∃ s m, Valid s ∧ Distinct s ∧ Displays F m s ∧
      initial m F.root s.1 = h ∧ front m F.root s.1 = a ∧ front m F.root s.2 = b ∧
      (auxiliary m F.root s.1).Perm (close F.root a h b M) ∧
      (auxiliary m F.root s.2).Perm (close F.root b h a M) ∧
      R₀ F m s = partner (close F.root a h b M) ∧
      L F m s = partner (close F.root b h a M) ∧ s.1.length = M.length+2 := by
  let place := loc ((h,a)::(h,b)::M)
  have u := top_perfect r.top cover
  have v := bottom_perfect r.top cover
  have e : close F.root a h b M = mates F.root a ++ vars place (1::rest M) := by
    change _ = mates F.root a ++ (mates h b ++ vars place (rest M))
    rw [show vars place (rest M) = _ from inventory M]
    rfl
  have f : close F.root b h a M = mates F.root b ++ vars place (0::rest M) := by
    change _ = mates F.root b ++ (mates h a ++ vars place (rest M))
    rw [show vars place (rest M) = _ from inventory M]
    rfl
  obtain ⟨g,x,nx,gx,ax⟩ := row up (r.row_support false) top u e 0 rfl
  obtain ⟨k,y,ny,gy,ay⟩ := row down (r.row_support true) bottom v f 1 rfl
  let s : State := (⟨0,false,g⟩::x,⟨1,false,k⟩::y)
  have p : (names s.1).Perm (0::1::rest M) := .cons 0 nx
  have q : (names s.2).Perm (0::1::rest M) := (List.Perm.cons 1 ny).trans (.swap 0 1 _)
  have nd : (0::1::rest M).Nodup := by
    have eq : List.range (M.length+2) = 0::1::rest M := by
      rw [List.range_succ_eq_map,List.range_succ_eq_map]; rfl
    exact eq ▸ List.nodup_range
  refine ⟨s,place,⟨p.symm.nodup nd,p.trans q.symm⟩,
    ⟨0,1,names x,names y,rfl,rfl,by decide⟩,⟨rfl,gx,gy⟩,rfl,rfl,rfl,ax,ay,
    same_partner ax u,same_partner ay v,?_⟩
  simpa [names,rest] using p.length_eq

end Qwe.Rauzy.Diagram.Reconstruct
