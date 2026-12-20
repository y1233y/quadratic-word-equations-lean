import Qwe.MatchingSupport

/-!
# Perfect matchings as involutions

Both directions of each edge are present. Uniqueness of the first
coordinates makes lookup single-valued. The value outside the finite
support is immaterial.
-/
namespace Qwe.Rauzy.Diagram

def Frame.points (F : Frame) := F.top.map Prod.fst

def endpoints (l : List Arc) : List Pair := l.map (fun a => (a.1,a.2.1))

def partner (l : List Pair) (x : Point) : Point := (l.lookup x).getD x

def label (l : List Arc) (x : Point) : Signed.Row :=
  ((l.lookup x).map Prod.snd).getD []

def Paired (l : List Pair) : Prop :=
  ∀ {x y}, (x,y) ∈ l → x ≠ y ∧ (y,x) ∈ l

structure Perfect (points : List Point) (l : List Pair) : Prop where
  support : (l.map Prod.fst).Perm points
  nd : (l.map Prod.fst).Nodup
  paired : Paired l

variable {F : Frame} {m : Place} {s : State} {z x y : Point} {l : List Pair}
    {points : List Point} {b : Bool} {u : Row}

private theorem get_of_mem {A : Type} {l : List (Point × A)} {a : A}
    (nd : (l.map Prod.fst).Nodup) (h : (x,a) ∈ l) : l.lookup x = some a := by
  obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp h
  rw [List.map_append] at nd
  refine List.lookup_eq_some_iff.mpr ⟨v,w,rfl,?_⟩
  intro p hp
  have ne : p.1 ≠ x := (List.nodup_append.mp nd).2.2 _
    (List.mem_map_of_mem hp) _ List.mem_cons_self
  simpa using ne.symm

theorem get_label {l : List Arc} {g : Signed.Row}
    (nd : (l.map Prod.fst).Nodup) (h : (x,y,g) ∈ l) : label l x = g := by
  rw [label,get_of_mem nd h]
  rfl

theorem Perfect.get (h : Perfect points l) (e : (x,y) ∈ l) : partner l x = y := by
  rw [partner,get_of_mem h.nd e]
  rfl

theorem Perfect.closed (h : Perfect points l) (m : x ∈ points) :
    partner l x ∈ points ∧ partner l x ≠ x ∧ partner l (partner l x) = x := by
  obtain ⟨⟨a,b⟩,e,rfl⟩ := List.mem_map.mp (h.support.mem_iff.mpr m)
  change partner l a ∈ points ∧ partner l a ≠ a ∧ partner l (partner l a) = a
  obtain ⟨ne,back⟩ := h.paired e
  rw [h.get e,h.get back]
  exact ⟨h.support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) back),ne.symm,rfl⟩

private theorem add_pair (nd : ((mates x y ++ l).map Prod.fst).Nodup)
    (p : (l.map Prod.fst).Nodup → Paired l) : Paired (mates x y ++ l) := by
  obtain ⟨hx,hy,hl⟩ := (show x ∉ y :: l.map Prod.fst ∧ y ∉ l.map Prod.fst ∧
    (l.map Prod.fst).Nodup by
      change (x :: y :: l.map Prod.fst).Nodup at nd
      rwa [List.nodup_cons,List.nodup_cons] at nd)
  have ne : x ≠ y := fun e => hx (List.mem_cons.mpr (.inl e))
  intro a b e
  rcases List.mem_append.mp e with h | h
  · simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mates,ne,ne.symm]
  · exact ⟨(p hl h).1,List.mem_append_right _ (p hl h).2⟩

private theorem pairs_paired (nd : ((pairs m u).map Prod.fst).Nodup) : Paired (pairs m u) := by
  induction u with
  | nil => exact fun h => False.elim (List.not_mem_nil h)
  | cons c u ih => exact add_pair (x := m c.name false) (y := m c.name true) nd ih

private theorem gaps_paired (nd : ((endpoints (gaps m z u)).map Prod.fst).Nodup) :
    Paired (endpoints (gaps m z u)) := by
  induction u with
  | nil => exact fun h => False.elim (List.not_mem_nil h)
  | cons c u ih => exact add_pair (x := exit m c) (y := initial m z u) nd ih

theorem Regular.row_support (h : Regular F) (b : Bool) :
    ((F.row b).map Prod.fst).Perm F.points := by
  cases b
  · exact .rfl
  · exact h.shared.symm

theorem Regular.row_nodup (h : Regular F) (b : Bool) : ((F.row b).map Prod.fst).Nodup :=
  (h.row_support b).symm.nodup h.top

theorem Displays.row (h : Displays F m s) (b : Bool) :
    (gaps m F.root (side s b)).Perm (F.row b) := by
  cases b
  · exact h.top
  · exact h.bottom

theorem Displays.gap_perfect (h : Displays F m s) (r : Regular F) (b : Bool) :
    Perfect F.points (endpoints (F.row b)) := by
  have eq (l : List Arc) : (endpoints l).map Prod.fst = l.map Prod.fst := by
    simp [endpoints,Function.comp_def]
  have p : (endpoints (gaps m F.root (side s b))).Perm (endpoints (F.row b)) :=
    (h.row b).map _
  have nd : ((endpoints (F.row b)).map Prod.fst).Nodup := by rw [eq]; exact r.row_nodup b
  refine ⟨by rw [eq]; exact r.row_support b,nd,?_⟩
  intro a c e
  have q := gaps_paired ((p.map Prod.fst).symm.nodup nd) (p.mem_iff.mpr e)
  exact ⟨q.1,p.mem_iff.mp q.2⟩

theorem Displays.aux_perfect (h : Displays F m s) (r : Regular F)
    (b : Bool) (ne : side s b ≠ []) :
    Perfect F.points (auxiliary m F.root (side s b)) := by
  have p := (auxiliary_support m F.root ne).trans
    (((h.row b).map Prod.fst).trans (r.row_support b))
  have nd := p.symm.nodup r.top
  exact ⟨p,nd,add_pair nd (fun d => pairs_paired d)⟩

end Qwe.Rauzy.Diagram
