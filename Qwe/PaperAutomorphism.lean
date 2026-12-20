import Qwe.NearRigid
import Qwe.FinitePrefix

/-! §6.2. Count permutations of the points of the two-coloured graph.
Names and signs do not enter this count. -/
namespace Qwe.Rauzy.Paper
open Diagram Near Marked

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private def orders : Nat → List Point → List (List Point)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun x => (orders n (xs.erase x)).map (x :: ·)

private theorem each {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h _ List.mem_cons_self,
      ih (fun y m => h y (List.mem_cons_of_mem _ m)),List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem number {n : Nat} (xs : List Point) (len : xs.length = n) :
    (orders n xs).length = factorial n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [orders,factorial]
    refine (each xs _ (factorial n) ?_).trans (by rw [len])
    intro x m
    rw [List.length_map,ih _ (by rw [List.length_erase_of_mem m,len]; rfl)]

private theorem listed {xs ys : List Point} (p : ys.Perm xs) :
    ys ∈ orders xs.length xs := by
  induction ys generalizing xs with
  | nil => rw [←p.length_eq]; exact List.mem_cons_self
  | cons y ys ih =>
    rw [←p.length_eq,List.length_cons,orders]
    obtain ⟨m,q⟩ := List.cons_perm_iff_perm_erase.mp p
    apply List.mem_flatMap.mpr
    refine ⟨y,m,List.mem_map_of_mem ?_⟩
    rw [q.length_eq]
    exact ih q

variable {F : Frame} {m n : Place} {s t : State} {f g : Point → Point}

private theorem undo (h : Align F s m t n f) (j : Align F t n s m g)
    (d : Displays F m s) (x : Point) (hx : x ∈ F.points) : g (f x) = x := by
  rcases Inversion.point_cases d hx with rfl|⟨i,hi,b,rfl⟩
  · rw [h.root,j.root]
  have e := congrArg (fun p : State => names p.1) h.same
  have eq : names s.1 = names t.1 := by
    simpa [names,blank,List.map_map,Function.comp_def,blankCell] using e
  rw [h.pins i hi b,j.pins i (eq ▸ hi) b]

/-- The map already preserves each colour by Align.edge and fixes
the root. Its image list is a permutation, even with repeated labels. -/
theorem permutes_valid (h : Align F s m t n f) (r : Regular F)
    (v : Valid s) (distinct : Distinct s) (d : Displays F m s) : (F.points.map f).Perm F.points := by
  have e : Bare s t := by rw [Bare,h.same]; exact Equivalent.refl _
  have vt := e.valid v
  obtain ⟨g,j⟩ := align_valid h.target r vt (e.distinct distinct) d h.same.symm
  have nd : F.points.Nodup := r.top
  have im : (F.points.map f).Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i l a b eq
    rw [List.getElem_map,List.getElem_map] at eq
    have p := congrArg g eq
    rw [undo h j d _ (List.getElem_mem ..),undo h j d _ (List.getElem_mem ..)] at p
    exact List.nodup_iff_eq_of_getElem_eq.mp nd i l _ _ p
  refine (List.perm_ext_iff_of_nodup im nd).mpr ?_
  intro x
  constructor
  · intro hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
    exact h.image_valid d v r m
  intro hx
  exact List.mem_map.mpr ⟨g x,j.image_valid h.target vt r hx,undo j h h.target _ hx⟩

theorem permutes (h : Align F s m t n f) (r : Regular F)
    (v : Proper s) (d : Displays F m s) : (F.points.map f).Perm F.points :=
  permutes_valid h r v.1 v.2.1 d

/-- A repeated winning word has at most (2k)! distinct effects up to
a change of reference signs and variable names. -/
theorem codes (r : Regular F) (v : Proper s) (d : Displays F m s)
    (run : Nat → State) (ok : ∀ i, Round.At s (run i)) :
    ∃ pool : List (List Point), pool.length = factorial F.points.length ∧
    ∃ code : Nat → List Point, (∀ i, code i ∈ pool) ∧
      ∀ i j, code i = code j → Equivalent (run i) (run j) := by
  have place (i : Nat) : ∃ f t n, Equivalent (run i) t ∧ Align F s m t n f := by
    obtain ⟨_,bare,as,p⟩ := ok i
    obtain ⟨w,e,_⟩ := path_formula d v.1 p
    obtain ⟨g,b,inj,sur,eq⟩ := Equivalent.symm bare
    have ren : Equivalent (run i) (rename g b (run i)) := ⟨g,b,inj,sur,rfl⟩
    obtain ⟨n,l⟩ := e.equivalent ren
    have same : blank s = blank (rename g b (run i)) := by
      rw [←eq]
      simp [blank,rename,List.map_map,blankCell,paint,Function.comp_def]
    obtain ⟨f,a⟩ := align d r v l same
    exact ⟨f,_,n,ren,a⟩
  let act (i : Nat) := Classical.choose (place i)
  have spec (i : Nat) : ∃ t n, Equivalent (run i) t ∧ Align F s m t n (act i) :=
    Classical.choose_spec (place i)
  refine ⟨orders F.points.length F.points,number _ rfl,fun i => F.points.map (act i),?_,?_⟩
  · intro i
    obtain ⟨t,n,_,a⟩ := spec i
    exact listed (permutes a r v d)
  intro i j same
  obtain ⟨t,n,ren,a⟩ := spec i
  obtain ⟨w,l,rev,b⟩ := spec j
  have good : Bare s t := by rw [Bare,a.same]; exact Equivalent.refl _
  have e := a.equal b ⟨good.valid v.1,good.distinct v.2.1,good.irred v.2.2⟩ r (List.map_inj_left.mp same) d v
  exact ren.trans (e.symm ▸ rev.symm : Equivalent t (run j))


/-- Composition in the order in which copies of the path are made. -/
def iterate (f : Point → Point) : Nat → Point → Point
  | 0 => id
  | i+1 => iterate f i ∘ f

theorem automorphism_order {xs : List Point} (p : (xs.map f).Perm xs) :
    ∃ j, j+1 ≤ factorial xs.length ∧ ∀ x ∈ xs, iterate f (j+1) x = x := by
  let code (i : Nat) := xs.map (iterate f i)
  let N := factorial xs.length
  have perm (i) : (code i).Perm xs := by
    induction i with
    | zero => simp [code,iterate]
    | succ i ih =>
      have q := p.map (iterate f i)
      rw [List.map_map] at q
      exact q.trans ih
  apply Classical.byContradiction
  intro no
  have injective (i j) (hi : i ≤ N) (hj : j ≤ N) (eq : code i = code j) : i = j := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim (no ⟨j,hj,List.map_inj_left.mp eq.symm⟩)
    | succ i ih =>
      cases j with
      | zero => exact False.elim (no ⟨i,hi,List.map_inj_left.mp eq⟩)
      | succ j =>
        refine congrArg Nat.succ (ih j (by omega) (by omega) ?_)
        apply List.map_inj_left.mpr
        intro x hx
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hx)
        exact List.map_inj_left.mp eq y m
  let l := (List.range (N+1)).map code
  have nd : l.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj eq
    simp only [l,List.length_map,List.length_range] at hi hj
    simp only [l,List.getElem_map,List.getElem_range] at eq
    exact injective i j (by omega) (by omega) eq
  have sub : l ⊆ orders xs.length xs := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact listed (perm i)
  have cap := nd.length_le_of_subset sub
  rw [number _ rfl] at cap
  simp [l,N] at cap
  omega

end Qwe.Rauzy.Paper
