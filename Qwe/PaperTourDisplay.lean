import Qwe.PaperTourReach
import Qwe.SevenProjectFrame
import Qwe.FilterProject

/-! If deletion is obtained by retaining both heads of signed rows,
both path conditions for a quotient follow from the row orders alone. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram

variable {F G : Frame} {m : Place} {s t : State} {d : Expansion}
  {k : Nat → Bool} {z : Point} {P : Point → Prop} {u v : Row}

def deleted (k : Nat → Bool) (u : Row) := (names u).filter fun i => !(k i)

private theorem deleted_cons (k : Nat → Bool) (x : Cell) (u : Row) :
    deleted k (x::u) = if k x.name then deleted k u else x.name :: deleted k u := by
  cases e : k x.name <;> simp [deleted,names,e]

private theorem gap_cons (m : Place) (z : Point) (x : Cell) (u : Row) :
    endpoints (gaps m z (x::u)) =
      mates (exit m x) (initial m z u) ++ endpoints (gaps m z u) := by
  rw [gaps,endpoints,List.map_append]
  rfl

private theorem blank_gaps (m : Place) (z : Point) (u : Row) :
    endpoints (gaps m z (u.map blankCell)) = endpoints (gaps m z u) := by
  have ini (w : Row) : initial m z (w.map blankCell) = initial m z w := by cases w <;> rfl
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.map_cons,gap_cons,ini,ih,gap_cons]; rfl

private theorem gap_cons_const {x : Cell} :
    ConstantOn (endpoints (gaps m z (x::u))) P ↔
      (P (exit m x) ↔ P (initial m z u)) ∧ ConstantOn (endpoints (gaps m z u)) P := by
  rw [gap_cons]
  constructor
  · intro h
    exact ⟨h List.mem_cons_self,fun _ _ e => h (List.mem_append_right _ e)⟩
  · rintro ⟨a,b⟩ y w e
    rcases List.mem_append.mp e with e|e
    · simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a
      · exact a.symm
    · exact b e

private theorem skip_deleted (e : ConstantOn (endpoints (gaps m z u)) P)
    (a : Across m (deleted k u) P) :
    (P (initial m z u) ↔ P (initial m z (u.filter (survive k)))) ∧
    ConstantOn (endpoints (gaps m z (u.filter (survive k)))) P := by
  induction u with
  | nil => exact ⟨Iff.rfl,e⟩
  | cons x u ih =>
    obtain ⟨q,b⟩ := gap_cons_const.mp e
    rw [deleted_cons] at a
    cases p : k x.name with
    | true =>
      rw [ite_eq_left p] at a
      rw [List.filter_cons_of_pos (by exact p)]
      obtain ⟨g,c⟩ := ih b a
      exact ⟨Iff.rfl,gap_cons_const.mpr ⟨q.trans g,c⟩⟩
    | false =>
      rw [ite_eq_right (by simp [p])] at a
      rw [List.filter_cons_of_neg (by simp [survive,p])]
      obtain ⟨g,c⟩ := ih b (fun i h => a i (List.mem_cons_of_mem _ h))
      have v := a x.name List.mem_cons_self
      have d : P (initial m z (x::u)) ↔ P (exit m x) := by
        cases w : x.sign <;> simp only [initial,entry,exit,w,Bool.not_true,Bool.not_false]
        · exact v
        · exact v.symm
      exact ⟨d.trans (q.trans g),c⟩

private theorem points (m : Place) (k : Nat → Bool) (u : Row) :
    (ends m u).Perm (pins m (deleted k u) ++ ends m (u.filter (survive k))) := by
  induction u with
  | nil => exact .rfl
  | cons x u ih =>
    rw [ends_cons,deleted_cons]
    cases p : k x.name with
    | false =>
      rw [ite_eq_right (by simp),List.filter_cons_of_neg (by simp [survive,p])]
      change (entry m x :: exit m x :: ends m u).Perm
        (m x.name false :: m x.name true :: (pins m (deleted k u) ++ ends m (u.filter (survive k))))
      cases e : x.sign
      · simp only [entry,exit,e,Bool.not_false]; exact .cons _ (.cons _ ih)
      · simp only [entry,exit,e,Bool.not_true]
        exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ ih))
    | true =>
      rw [ite_eq_left rfl,List.filter_cons_of_pos (by exact p),ends_cons]
      exact (ih.cons _ |>.cons _).trans
        ((List.Perm.cons _ List.perm_middle.symm).trans List.perm_middle.symm)

private theorem sources_perm (m : Place) (z : Point) (keep : Plus.Ready k u) :
    ((gaps m z u).map Prod.fst).Perm
      (pins m (deleted k u) ++ (gaps m z (u.filter (survive k))).map Prod.fst) := by
  obtain ⟨x,u,rfl,e⟩ := keep
  have eq (w : Row) : (gaps m z (x::w)).map Prod.fst = exit m x :: (ends m w ++ [z]) := by
    have f := sources m z (x::w)
    rw [ends_cons,List.cons_append,List.cons_append] at f
    exact (List.cons.inj f).2.symm
  rw [eq,List.filter_cons_of_pos (by exact e),eq,deleted_cons,ite_eq_left e]
  have p := (points m k u).append_right [z]
  rw [List.append_assoc] at p
  exact (p.cons _).trans List.perm_middle.symm


private theorem reach_all (e : ConstantOn (endpoints (gaps m z u)) P)
    (a : Across m (deleted k u) P)
    (all : ∀ y ∈ initial m z (u.filter (survive k)) ::
      (gaps m z (u.filter (survive k))).map Prod.fst, P y) :
    ∀ y ∈ initial m z u :: (gaps m z u).map Prod.fst, P y := by
  induction u with
  | nil => exact all
  | cons x u ih =>
    obtain ⟨gap,q⟩ := gap_cons_const.mp e
    rw [deleted_cons] at a
    change ∀ y ∈ entry m x :: exit m x :: initial m z u :: (gaps m z u).map Prod.fst, P y
    have step (b : Across m (deleted k u) P) (w : ∀ y ∈ initial m z (u.filter (survive k)) ::
        (gaps m z (u.filter (survive k))).map Prod.fst, P y)
        (left : P (exit m x) → P (entry m x)) :
        ∀ y ∈ entry m x :: exit m x :: initial m z u :: (gaps m z u).map Prod.fst, P y := by
      have tail := ih q b w
      have tx := gap.mpr (tail _ List.mem_cons_self)
      intro y h
      rcases List.mem_cons.mp h with rfl|h
      · exact left tx
      rcases List.mem_cons.mp h with rfl|h
      · exact tx
      exact tail _ h
    cases u' : k x.name with
    | true =>
      rw [ite_eq_left u'] at a
      rw [List.filter_cons_of_pos (by exact u')] at all
      exact step a (fun _ t => all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)))
        (fun _ => all _ List.mem_cons_self)
    | false =>
      rw [ite_eq_right (by simp [u'])] at a
      rw [List.filter_cons_of_neg (by simp [survive,u'])] at all
      have h := a _ List.mem_cons_self
      refine step (fun i z => a i (List.mem_cons_of_mem _ z)) all ?_
      cases w : x.sign <;> simp only [exit,entry,w,Bool.not_true,Bool.not_false]
      · exact h.mpr
      · exact h.mp

private theorem follow_row (e : ConstantOn (endpoints (gaps m z u)) P)
    (a : Across m (deleted k u) P) (keep : Plus.Ready k u)
    (all : ∀ y ∈ (gaps m z (u.filter (survive k))).map Prod.fst, P y) :
    ∀ y ∈ (gaps m z u).map Prod.fst, P y := by
  obtain ⟨x,u,rfl,h⟩ := keep
  rw [deleted_cons,ite_eq_left h] at a
  rw [List.filter_cons_of_pos (by exact h)] at all
  change ∀ y ∈ exit m x :: initial m z (u.filter (survive k)) ::
    (gaps m z (u.filter (survive k))).map Prod.fst, P y at all
  change ∀ y ∈ exit m x :: initial m z u :: (gaps m z u).map Prod.fst, P y
  intro y hy
  rcases List.mem_cons.mp hy with rfl|t
  · exact all _ List.mem_cons_self
  exact reach_all (gap_cons_const.mp e).2 a
    (fun _ h => all _ (List.mem_cons_of_mem _ h)) _ t

private theorem side_perm {l : List Nat} {A B : List Pair}
    (keep : Plus.Ready k u) (eq : A.Perm (endpoints (gaps m z u)))
    (target : B.Perm (endpoints (gaps m z (u.filter (survive k)))))
    (same : l.Perm (deleted k u)) (ps : List Point) (p : (B.map Prod.fst).Perm ps) :
    Anchored m l ps A ∧ Traces m l A B := by
  have comp {P} (e : ConstantOn A P) : ConstantOn (endpoints (gaps m z u)) P :=
    fun _ _ h => e (eq.mem_iff.mpr h)
  have del {P} (a : Across m l P) : Across m (deleted k u) P :=
    fun _ h => a _ (same.mem_iff.mpr h)
  constructor
  · have r := (target.symm.map Prod.fst).trans p
    have s := eq.map Prod.fst
    simp only [endpoints,List.map_map,Function.comp_def] at r s
    exact fun _ e a w _ y => follow_row (comp e) (del a) keep
      (fun _ h => w _ (r.mem_iff.mp h)) _ (s.mem_iff.mp y)
  · exact fun _ e a _ _ f => (skip_deleted (comp e) (del a)).2 (target.mem_iff.mp f)

/-- A displayed projection to any set of names containing the heads is
exactly contraction of the complementary pairs on the original points. -/
theorem projection_quotient (p : Projection.Model k s t d)
    (ht : Plus.Ready k s.1) (hb : Plus.Ready k s.2)
    (h : Displays F m s) (g : Displays G m t) (rg : Regular G)
    (v : Valid s) (rt : G.root = F.root) :
    Quotient m F (deleted k s.1) G := by
  have bot (a : Bool) : (endpoints (G.row a)).Perm
      (endpoints (gaps m F.root ((side s a).filter (survive k)))) := by
    have b := g.row a
    rw [rt] at b
    have q := congrArg (fun w => side w a) p.blank_restrict
    have e : ((side s a).filter (survive k)).map blankCell =
        (side t a).map blankCell := by cases a <;> exact q
    rw [←blank_gaps,e,blank_gaps]
    exact b.symm.map _
  have pts := sources_perm m F.root ht
  have dest := (bot false).symm.map Prod.fst
  change ((endpoints (gaps m F.root (s.1.filter (survive k)))).map Prod.fst).Perm
    ((endpoints G.top).map Prod.fst) at dest
  simp only [endpoints,List.map_map,Function.comp_def] at dest
  obtain ⟨a,b⟩ := side_perm ht (h.top.symm.map _) (bot false) (.refl _)
    G.points (g.gap_perfect rg false).support
  obtain ⟨c,e⟩ := side_perm hb (h.bottom.symm.map _) (bot true)
    (v.2.filter (fun i => !(k i))) G.points (g.gap_perfect rg true).support
  exact ⟨rt,(h.top.symm.map Prod.fst).trans (pts.trans (dest.append_left _)),a,c,b,e⟩


theorem matchings_of_display (r : Regular F) (h : Displays F m s) (a : Distinct s) :
    Matchings F := by
  have ne : s.1 ≠ [] := by
    obtain ⟨_,_,_,_,e,_,_⟩ := a
    change names s.1 = _ at e
    intro t
    rw [t] at e
    contradiction
  exact ⟨((auxiliary_support m F.root ne).trans (h.top.map Prod.fst)).mem_iff.mp
    List.mem_cons_self,h.gap_perfect r false,h.gap_perfect r true⟩

/-- Removing noninitial variables gives actual disjoint contractions.
Neither rootedness nor the existence of a compressed display is assumed. -/
theorem noninitial (h : Displays F m s) (r : Regular F) (v : Valid s) (e : Distinct s)
    (ht : Plus.Ready k s.1) (hb : Plus.Ready k s.2) :
    ∃ t d G, Projection.Model k s t d ∧ Displays G m t ∧ Matchings G ∧
      Quotient m F (deleted k s.1) G ∧ Contracts m F (deleted k s.1) G := by
  obtain ⟨t,d,p⟩ := Projection.project k v e ht hb
  obtain ⟨G,w,g,rt,_⟩ := p.display h r
  have q := projection_quotient p ht hb h g w v rt
  have a := matchings_of_display w g p.distinct
  exact ⟨t,d,G,p,g,a,q,q.contracts (matchings_of_display r h e) a⟩

/-- The formula for the actual state and an arbitrary proper projection
of type (k), with every principal restoration. -/
theorem projection_rank (h : Displays F m s) (r : Regular F) (v : Proper s)
    (ht : Plus.Ready k s.1) (hb : Plus.Ready k s.2) (p : Projection.Model k s t d)
    (ir : Irred t) (one : Marked.cycles t = 1) :
    ∃ (l : Tour) (D : Chords.Diagram (up l).length), l.length = t.1.length ∧
      (up l).Perm (deleted k s.1) ∧ Closed m F.root l ∧ Presents F m l ∧
      Chart D (up l).get (word l) ∧ Formula F l.length D ∧
      Restorations m F l D (up l).get ∧
      ∃ j, Chords.Exactly D.Kernel (2^j) ∧ j ≤ (up l).length ∧ Marked.cycles s = j+1 ∧
        ((up l).length-j) + (t.1.length-1) = Marked.mu s := by
  obtain ⟨G,w,g,rt,_⟩ := p.display h r
  have q := projection_quotient p ht hb h g w v.1 rt
  rw [Seven.count_classes ⟨p.valid,p.distinct,ir⟩ g w] at one
  obtain ⟨l,D,len,perm,c,a,_,chart,rank,parts⟩ := quotient_rank
    (matchings_of_display r h v.2.1) (matchings_of_display w g p.distinct) q one
  have lt : G.points.length = 2*t.1.length := by
    simpa [Frame.points] using g.top.length_eq.symm.trans (gaps_length ..)
  have ls : F.points.length = 2*s.1.length := by
    simpa [Frame.points] using h.top.length_eq.symm.trans (gaps_length ..)
  have eq : l.length = t.1.length := by omega
  refine ⟨l,D,eq,perm,c,a,chart,rank,parts,?_⟩
  obtain ⟨j,ker,le,cy,mu⟩ := rank.2.2
  rw [Marked.mu_eq v.1 v.2.1,Seven.count_classes v h r]
  rw [ls,eq] at mu
  exact ⟨j,ker,le,cy,by omega⟩

end Qwe.Rauzy.PaperChord.Tour
