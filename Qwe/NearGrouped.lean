import Qwe.NearGroupNames
import Qwe.NearCanonical

/-! Reconstruct the signed rows of the three-group configuration
by a single bijection of names and one sign change per name. All
gap words of the input survive literally in the renamed state. -/
namespace Qwe.Rauzy.Near
open Select Promote
namespace Sections
variable {s : State} {i j k x : Nat} {u : Row}

def upper (f : Nat → Nat) (x : Nat) : Cell := ⟨f x,false,[]⟩
def bottomCell (s : State) (f : Nat → Nat) (x : Nat) : Cell :=
  ⟨f x,Negative.negative (forget s) x,[]⟩

theorem read_blank (v : Valid s) (f : Nat → Nat) :
    blank (rename f (signAt s.1) s) =
      ((names s.1).map (upper f),(names s.2).map (bottomCell s f)) := by
  apply Prod.ext
  · simp only [blank,rename,names,List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [blankCell,paint,upper,signAt_mem v.1 hx]
  · simp only [blank,rename,names,List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [blankCell,paint,bottomCell,Negative.negative,forget,strip,
      signAt_mem (v.2.nodup v.1) hx,bne_comm]

theorem Layout.positive (a : Layout s i j) (h : k = 0 ∨ Middle k)
    (m : x ∈ up s i j k) : ¬Neg s x := by
  have n := (mem_up (by unfold Middle at h; omega)).mp m
  intro e
  have := (a.rel n n).1.mp e
  unfold Middle at h; omega

theorem Layout.both (a : Layout s i j) (f : Nat → Nat) (h : k = 0 ∨ Middle k) :
    (up s i j k).map (bottomCell s f) = (up s i j k).map (upper f) := by
  apply List.map_congr_left
  intro x m
  have b : Negative.negative (forget s) x = false := Bool.eq_false_iff.mpr (a.positive h m)
  simp [bottomCell,upper,b]

theorem Layout.labels (a : Layout s i j) :
    ∃ (f : Nat → Nat) (z : Bool), (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
      f (X s) = 0 ∧ f (Y s) = 4 ∧ f i = 2 ∧ f j = 3 ∧
      (up s i j 0).map (upper f) = (if z then [Z] else []) := by
  have nd := a.sh.nd a.ok
  rcases a.marker.2 with nil|⟨x,e,m⟩
  · obtain ⟨f,inj,sur,eq⟩ := renumber nd (show [0,4,2,3].Nodup by decide) rfl
    simp at eq
    exact ⟨f,false,inj,sur,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2,by simp [nil]⟩
  have xi : x ≠ i := by
    intro h; subst x
    have := m.2
    simp [band] at this
  have xj : x ≠ j := by
    intro h; subst x
    have := m.2
    simp [band,Ne.symm a.sh.ne] at this
  have more : (x::[X s,Y s,i,j]).Nodup :=
    List.nodup_cons.mpr ⟨by simp [m.1.2.1,m.1.2.2,xi,xj],nd⟩
  obtain ⟨f,inj,sur,eq⟩ := renumber more (show [1,0,4,2,3].Nodup by decide) rfl
  simp at eq
  obtain ⟨px,pu,pv,pi,pj⟩ := eq
  exact ⟨f,true,inj,sur,pu,pv,pi,pj,by simp [e,upper,px,Z]⟩

end Sections
open Sections

theorem groups_of_clique {s : State} {i j : Nat} (v : Proper s) (cl : Clear s)
    (p : Shape s i j) (o : Clique s i j) :
    ∃ t z u v w, Equivalent s t ∧ blank t = groups z u v w ∧
      (∀ x ∈ u, x.sign = false) ∧ (∀ x ∈ v, x.sign = false) ∧ (∀ x ∈ w, x.sign = false) ∧
      (∀ x ∈ u ++ v ++ w, x.gap = []) := by
  have a : Layout s i j := ⟨v,cl,p,o⟩
  obtain ⟨f,z,inj,sur,px,py,pi,pj,marker⟩ := a.labels
  let word (k : Nat) := (up s i j k).map (upper f)
  have sign (k : Nat) (x : Cell) (m : x ∈ word k) : x.sign = false := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  have gaps (k : Nat) (x : Cell) (m : x ∈ word k) : x.gap = [] := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  refine ⟨_,z,word 1,word 3,word 5,⟨f,signAt s.1,inj,sur,rfl⟩,?_,sign _,sign _,sign _,?_⟩
  · have hx : Negative.negative (forget s) (X s) = false := Bool.eq_false_iff.mpr p.first
    have hy : Negative.negative (forget s) (Y s) = false := Bool.eq_false_iff.mpr p.second
    have hi : Negative.negative (forget s) i = true := p.minus
    have hj : Negative.negative (forget s) j = true := p.minus'
    rw [read_blank v.1,a.names_top,a.names_bottom]
    simp only [groups,word,List.map_append,List.map_cons,List.map_reverse,List.map_nil,
      a.both f (k := 0) (.inl rfl),a.both f (k := 1) (.inr (.inl rfl)),
      a.both f (k := 3) (.inr (.inr (.inl rfl))),a.both f (k := 5) (.inr (.inr (.inr rfl))),marker]
    simp [A,B₀,B₁,C₀,C₁,D,bottomCell,upper,hx,hy,hi,hj,px,py,pi,pj]
  · intro x m
    simp only [List.mem_append] at m
    exact m.elim (fun h => h.elim (gaps _ x) (gaps _ x)) (gaps _ x)

end Qwe.Rauzy.Near
