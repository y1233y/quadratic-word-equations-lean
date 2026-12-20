import Qwe.PaperCycleBound
import Qwe.PaperOrderCode
import Qwe.PaperReturnAdjacent

/-! Contract one adjacency inside a repeated cell. Neither head is
removed, and all nonempty cells remain nonempty. -/
namespace Qwe.Rauzy.Return.Paper
open Select Marked
variable {s t w : State} {f : Nat → Nat} {d : Bool} {i j : Nat}

def Pinned (s : State) (f : Nat → Nat) := ∀ ⦃i j⦄, Mem s i → Mem s j →
    i ≠ j → f i = f j → Other s i

theorem pinned {u : List Nat} (h : Template.Base s d u) : Pinned s (number s d u) := by
  have distinct : Template.anchors.all (fun i => Template.anchors.all fun j =>
      (slotOf i != slotOf j) || i == j) = true := by decide +kernel
  have separate : Template.anchors.all (fun i => Local.cells.all fun c =>
      slotOf i != cellOf c) = true := by decide +kernel
  intro i j a b ne eq
  have no : i ∉ u := by
    intro m
    rw [number,number,ite_eq_left m] at eq
    by_cases n : j ∈ u
    · rw [ite_eq_left n] at eq
      have check := List.all_eq_true.mp (List.all_eq_true.mp distinct _ (h.idx m)) _ (h.idx n)
      simp [eq,idx_ne m n ne] at check
    · rw [ite_eq_right n] at eq
      have check := List.all_eq_true.mp (List.all_eq_true.mp separate _ (h.idx m))
        _ (single h b n).listed
      exact bne_iff_ne.mp check eq
  have away (r : Bool) : i ≠ head s r := by
    intro e
    apply no
    rw [e]
    rcases nondist d r with rfl|rfl
    · obtain ⟨l,yes⟩ := List.head?_eq_some_iff.mp h.top.2.2
      rw [yes]; exact List.mem_cons_self
    · obtain ⟨l,yes⟩ := List.head?_eq_some_iff.mp h.bot.2.2
      apply List.mem_reverse.mp; rw [yes]; exact List.mem_cons_self
  exact ⟨a,away false,away true⟩

private theorem after_drop (e : Promote.Emb w s id) (h : Groups s t d f)
    (p : Pinned s f) : Groups w t d f ∧ Pinned w f := by
  have heads (r) : head s r = head w r := by cases r; exact e.x; exact e.y
  have ord {i j} (a : Mem w i) (b : Mem w j) (r : Bool) :
      pos s r i < pos s r j ↔ pos w r i < pos w r j := by
    cases r
    · exact e.u a b
    · exact e.v a b
  have neg {i} (a : Mem w i) :
      Negative.negative (forget s) i = Negative.negative (forget w) i :=
    Bool.eq_iff_iff.mpr (e.neg a)
  refine ⟨⟨fun m => h.mem (e.mem m),by rw [←heads,h.top],by rw [←heads,h.bottom],
    fun a => (neg a).symm.trans (h.signs (e.mem a)),?_,?_⟩,?_⟩
  · intro i j a b ne
    rw [←ord a b d,←ord a b (!d)]
    exact h.order (e.mem a) (e.mem b) ne
  · intro i j a b ne eq
    have same : Edge s i j ↔ Edge w i j := by
      rw [Edge,Edge]
      exact not_congr (iff_congr (e.u a b) (e.v a b))
    exact same.symm.trans ((h.parallel (e.mem a) (e.mem b) ne eq).trans (e.neg a))
  · intro i j a b ne eq
    have old := p (e.mem a) (e.mem b) ne eq
    exact ⟨a,fun g => old.2.1 (g.trans e.x.symm),fun g => old.2.2 (g.trans e.y.symm)⟩

private theorem same_cover (r : Near.Drop s w i) (b : Mem s j) (ne : i ≠ j)
    (eq : f i = f j) (t : State) : restricted s t f = restricted w t f := by
  have sets (k) : k ∈ (names s.1).map f ↔ k ∈ (names w.1).map f := by
    constructor
    · intro m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      by_cases e : x = i
      · exact List.mem_map.mpr ⟨j,r.mem.mpr ⟨b,ne.symm⟩,eq.symm.trans (congrArg f e.symm)⟩
      exact List.mem_map.mpr ⟨x,r.mem.mpr ⟨mx,e⟩,rfl⟩
    · intro m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨x,(r.mem.mp mx).1,rfl⟩
  have mask : keep t ((names s.1).map f) = keep t ((names w.1).map f) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [keep,decide_eq_true_eq,kept,List.mem_cons,sets]
  rw [restricted,restricted,cut,cut,mask]

/-- After deleting an internal name, resetting reference signs leaves
the alternating cycles unchanged. Thus a contraction loses at most one. -/
private theorem drop_bound (v : Proper s) (vw : Proper w) (drop : Near.Drop s w i)
    (other : Other s i) : cycles s + w.1.length ≤ cycles w + s.1.length := by
  let l := names w.1
  let t := cut s l
  have mask (j) (hj : j ∈ names s.1) : keep s l j = Near.dropName i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [keep,kept,List.mem_cons,decide_eq_true_eq,Near.dropName,bne_iff_ne]
    constructor
    · rintro (rfl|rfl|h)
      · exact other.2.1.symm
      · exact other.2.2.symm
      exact (drop.mem.mp h).2
    exact fun h => .inr (.inr (drop.mem.mpr ⟨hj,h⟩))
  have top : names t.1 = names w.1 :=
    (names_cut_top s l).trans ((List.filter_congr mask).trans drop.top.symm)
  have bot : names t.2 = names w.2 :=
    (names_cut_bot s l).trans ((List.filter_congr (fun j m =>
      mask j (v.1.2.mem_iff.mpr m))).trans drop.bot.symm)
  have small := Near.represented (s := w) (cut_valid v l) top bot
    (fun j m => (cut_neg v (show Mem t j by rwa [Mem,top])).trans (drop.neg m))
  have plain : Bare w t := Equivalent.trans (Equivalent.symm
    (Near.represented (s := w) vw.1 rfl rfl (fun _ _ => Iff.rfl))) small
  have good := plain.proper vw
  obtain ⟨a,b⟩ := ready v l
  have le := Seven.Deletion.cycle_bound v good a b rfl
  have len : t.1.length = w.1.length := by simpa [names] using congrArg List.length top
  rwa [←Seven.bare_cycles vw good plain,len] at le

theorem Groups.contract_one (h : Groups s t d f) (p : Pinned s f)
    (v : Proper s) (rep : ¬Groups.Injective s f) :
    ∃ w, Proper w ∧ Groups w t d f ∧ Pinned w f ∧ restricted s t f = restricted w t f ∧
      s.1.length = w.1.length + 1 ∧ cycles s = cycles w + 1 := by
  obtain ⟨x,y,u,r,l,q,z,g,k,rfl,eq⟩ := h.duplicate v rep
  let S := Near.split x y u r l q z g k
  let W := Chains.Merge.fold y u r l q z k
  have mx : Mem S x.name := by simp [Mem,S,Near.split,names]
  have my : Mem S y.name := by simp [Mem,S,Near.split,names]
  have ne : x.name ≠ y.name := by
    have hh := (Near.split_positions v.1).2.2.1
    intro e; rw [e] at hh; omega
  change Proper S at v
  have other : Other S x.name := p mx my ne eq
  have size : 2 < S.1.length := by
    have nd : [x.name,X S,Y S].Nodup := by simp [other.2.1,other.2.2,xy v]
    have inc : [x.name,X S,Y S] ⊆ names S.1 := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      · exact mx
      · exact x_mem v
      · exact y_mem v
    have len : 3 ≤ S.1.length := by simpa [names] using nd.length_le_of_subset inc
    omega
  obtain ⟨ok,distinct,ir,_⟩ := Chains.Merge.contract v.1 v.2.2 size
  have vw : Proper W := ⟨ok,distinct,ir⟩
  have drop := Near.split_drop v.1
  have emb := drop.emb v other
  obtain ⟨gr,pin⟩ := after_drop emb h p
  have len : S.1.length = W.1.length + 1 := by simp [S,W,Near.split,Chains.Merge.fold]; omega
  refine ⟨W,vw,gr,pin,same_cover drop my ne eq t,len,?_⟩
  have le : cycles W + 1 ≤ cycles S := add_parallel v vw
  have lb := drop_bound v vw drop other
  change cycles S = cycles W + 1
  omega

end Qwe.Rauzy.Return.Paper
