import Qwe.LiftGap

/-! Expand a single move by advancing each removed occurrence in the
loser's gap. A negative winner transfers these cells to the beginning
of the moved block with both order and signs reversed. -/
namespace Qwe.Rauzy.Lift

inductive Burst (u : Row) : Row → Row → Nat → Prop where
  | nil (v : Row) : Burst u v v 0
  | cons {v t z : Row} {k : Nat} (h : Win u v t) (ok : Distinct (u,t))
      (tail : Burst u t z k) : Burst u v z (k+1)

variable {x y : Cell} {p a w u v t z : Row} {g : Signed.Row} {k : Nat}

private theorem flip (d : Distinct (u,v)) : Distinct (v,u) := by
  obtain ⟨i,j,s,t,l,r,ne⟩ := d
  exact ⟨j,i,t,s,r,l,ne.symm⟩

theorem Burst.top (b : Burst u v t k) :
    ∃ as, Path (u,v) as (u,t) ∧ as.map Prod.fst = List.replicate k false := by
  induction b with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons h d _ ih =>
    obtain ⟨as,r,e⟩ := ih
    refine ⟨(false,event _ false)::as,.cons ⟨.top h d,rfl⟩ r,?_⟩
    rw [List.map_cons,e,List.replicate_succ]

theorem Burst.bottom (b : Burst u v t k) :
    ∃ as, Path (v,u) as (t,u) ∧ as.map Prod.fst = List.replicate k true := by
  induction b with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons h d _ ih =>
    obtain ⟨as,r,e⟩ := ih
    refine ⟨(true,event _ true)::as,.cons ⟨.bottom h (flip d),rfl⟩ r,?_⟩
    rw [List.map_cons,e,List.replicate_succ]

private theorem fresh_head (ne : p ≠ []) (free : x.name ∉ names p) :
    Distinct (x::w,p ++ t) := by
  obtain ⟨y,z,rfl⟩ := List.exists_cons_of_ne_nil ne
  exact ⟨_,_,_,_,rfl,rfl,fun e => free (List.mem_cons.mpr (.inl e))⟩

private theorem pos (free : x.name ∉ names (p ++ a)) :
    Burst (x::w) ((p ++ a) ++ ⟨x.name,x.sign,g⟩ :: t)
      ((a ++ p) ++ ⟨x.name,x.sign,g⟩ :: t) p.length := by
  induction p generalizing a with
  | nil => simp; exact .nil _
  | cons y p ih =>
    have diff : x.name ≠ y.name := fun eq => free (List.mem_cons.mpr (.inl eq))
    let middle := (p ++ a) ++ [y]
    have h : Win (x::w) (((y::p) ++ a) ++ ⟨x.name,x.sign,g⟩ :: t)
        (middle ++ ⟨x.name,x.sign,g⟩ :: t) := by
      simpa [middle] using
        (Win.pos (u := p ++ a) (w := w) (v := t) (g := g) diff)
    have good : x.name ∉ names middle := by simp [middle,names] at free ⊢; grind
    refine .cons h (fresh_head (by simp [middle]) good) ?_
    have clean : x.name ∉ names (p ++ (a ++ [y])) := by simpa [middle] using good
    simpa [middle] using ih (a := a ++ [y]) clean

private def follow (x : Cell) (c : Contents) : Row :=
  ⟨x.name,!x.sign,c.first⟩ :: c.hidden

private theorem neg (free : x.name ∉ names ((y::p) ++ a)) (ua : a ≠ []) :
    Burst (x::w) (((y::p) ++ a) ++ ⟨x.name,!x.sign,g⟩ :: t)
      ((a ++ follow x (Contents.invert y.gap p)) ++ ⟨y.name,!y.sign,g⟩ :: t) (p.length+1) := by
  induction p generalizing y g t with
  | nil =>
    have diff : x.name ≠ y.name := fun eq => free (List.mem_cons.mpr (.inl eq))
    have clean : x.name ∉ names a := fun m => free (List.mem_cons_of_mem _ m)
    simp only [List.nil_append,List.cons_append,Contents.invert,follow,List.append_assoc]
    exact .cons (.neg diff) (fresh_head ua clean) (.nil _)
  | cons c p ih =>
    have diff : x.name ≠ y.name := fun eq => free (List.mem_cons.mpr (.inl eq))
    have clean : x.name ∉ names ((c::p) ++ a) := fun m => free (List.mem_cons_of_mem _ m)
    refine .cons (.neg (u := (c::p) ++ a) diff) (fresh_head (p := (c :: p) ++ a) (by simp) clean) ?_
    simpa [Contents.invert,follow] using ih (g := Signed.bar y.gap)
      (t := ⟨y.name,!y.sign,g⟩ :: t) (y := c) clean


private theorem before {h : Cell} {x : Nat} (nd : (names (u ++ h::t)).Nodup)
    (eq : h.name = x) : x ∉ names u := by
  rw [names,List.map_append,List.nodup_append] at nd
  exact fun m => nd.2.2 _ m _ (List.mem_cons_self ..) eq.symm

private theorem nonempty (d : Expansion) (u : Row) (h : u ≠ []) : expandRow d u ≠ [] := by
  obtain ⟨x,w,rfl⟩ := List.exists_cons_of_ne_nil h
  simp [enlarge]

private theorem expand_win (d : Expansion) (h : Win u v t) (ok : Distinct (u,t))
    (nd : (names (expandRow d v)).Nodup) :
    ∃ j, 0 < j ∧ j ≤ (expandRow d v).length ∧ Burst (expandRow d u)
      (expandRow d v) (expandRow d t) j := by
  cases h with
  | @pos x y g w a c diff =>
    let e : Cell := ⟨x.name,x.sign,(d.fill x.gap).first⟩
    let mid := expandRow d a
    let tail := (d.fill g).hidden ++ expandRow d c
    let h : Cell := ⟨x.name,x.sign,(d.fill g).first⟩
    let rest := (d.fill x.gap).hidden ++ expandRow d w
    have src : expandRow d (y :: (a ++ ⟨x.name,x.sign,g⟩ :: c)) =
        (enlarge d y ++ mid) ++ h :: tail := by simp [mid,h,tail,enlarge]
    rw [src] at nd ⊢
    have one := pos (x := e) (g := (d.fill g).first) (t := tail) (w := rest)
      (before nd (show h.name = e.name by rfl))
    refine ⟨(enlarge d y).length,by simp [enlarge],by simp,?_⟩
    simpa [mid,e,h,tail,rest,enlarge] using one
  | @neg x y g w a c diff =>
    have ne : a ≠ [] := by
      intro eq
      subst a
      obtain ⟨i,j,r,s,f,q,k⟩ := ok
      exact k ((List.cons.inj f).1.symm.trans (List.cons.inj q).1)
    let e : Cell := ⟨x.name,x.sign,(d.fill x.gap).first⟩
    let z : Cell := ⟨y.name,y.sign,(d.fill y.gap).first⟩
    let mid := expandRow d a
    let tail := (d.fill g).hidden ++ expandRow d c
    let h : Cell := ⟨x.name,!x.sign,(d.fill g).first⟩
    let rest := (d.fill x.gap).hidden ++ expandRow d w
    have src : expandRow d (y :: (a ++ ⟨x.name,!x.sign,g⟩ :: c)) =
        (enlarge d y ++ mid) ++ h :: tail := by simp [mid,h,tail,enlarge]
    rw [src] at nd ⊢
    have one := neg (x := e) (y := z) (p := (d.fill y.gap).hidden)
      (g := (d.fill g).first) (t := tail) (w := rest)
      (before nd (show h.name = e.name by rfl)) (nonempty d a ne)
    refine ⟨(enlarge d y).length,by simp [enlarge],by simp,?_⟩
    simpa [mid,e,z,h,tail,rest,enlarge,d.reverse,Contents.rev,follow] using one


theorem move {s t : State} {a : Act} (d : Expansion) (h : Move s a t)
    (v : Valid (expandState d s)) :
    ∃ j, 0 < j ∧ j ≤ (expandState d s).1.length ∧ ∃ bs,
      Path (expandState d s) bs (expandState d t) ∧ bs.map Prod.fst = List.replicate j a.1 := by
  rcases a with ⟨b,e⟩
  have turn : Turn s b t := h.1
  cases turn with
  | top win ok =>
    obtain ⟨j,lo,hi,q⟩ := expand_win d win ok (v.2.nodup v.1)
    have len := v.2.length_eq
    simp only [names,List.length_map] at len
    exact ⟨j,lo,Nat.le_trans hi (Nat.le_of_eq len.symm),q.top⟩
  | bottom win ok =>
    obtain ⟨j,lo,hi,q⟩ := expand_win d win (flip ok) v.1
    exact ⟨j,lo,hi,q.bottom⟩

end Qwe.Rauzy.Lift
