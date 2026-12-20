import Qwe.PaperLetterPaths

/-!
# Preprocessing an unsigned quadratic system (§4.1)

The size estimate uses the actual letter paths from PaperLetterPaths.
We substitute the singleton images and erase empty variables. The older
edge-count argument is kept separately as constants_bound_by_charge.
-/
namespace Qwe.Dual
open Anchors

namespace Pre

def edges (s : System) (h : Val) :=
  s.flatMap fun e => (row h e.1).zip (row h e.2)

def Adj (es : List (Node × Node)) (x y : Node) :=
  (x,y) ∈ es ∨ (y,x) ∈ es

def Exit (es : List (Node × Node)) (w : List Node) :=
  ∃ x ∈ w, ∃ y, y ∉ w ∧ Adj es x y

theorem exit_of_anchored {s : System} {h : Val} {x : Node} {w : List Node}
    (ha : Anchored s h x) (xm : x ∈ w) (nc : ∀ a, (a,none) ∉ w) :
    Exit (edges s h) w := by
  induction ha with
  | constant a => exact absurd xm (nc a)
  | @forward a b e _ ih =>
    by_cases am : a ∈ w
    · exact ih am
    · exact ⟨b,xm,a,am,.inr (List.mem_flatMap.mpr e)⟩
  | @backward a b e _ ih =>
    by_cases bm : b ∈ w
    · exact ih bm
    · exact ⟨a,xm,b,bm,.inl (List.mem_flatMap.mpr e)⟩

private theorem remove {es : List (Node × Node)} {x y : Node} (e : Adj es x y) :
    ∃ fs : List (Node × Node), es.length = fs.length + 1 ∧
      ∀ i j, i ≠ x → i ≠ y → Adj es i j → Adj fs i j := by
  rcases e with xy | yx
  · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp xy
    refine ⟨l ++ r, by simp [Nat.add_assoc], fun i j hi hj he => ?_⟩
    simpa [Adj,hi,hj] using he
  · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp yx
    refine ⟨l ++ r, by simp [Nat.add_assoc], fun i j hi hj he => ?_⟩
    simpa [Adj,hi,hj] using he

/-- Charge an exiting edge to one node and delete all copies of that node.
    The edge cannot be used again by any subset of the remaining nodes. -/
theorem charge (es : List (Node × Node)) (v : List Node)
    (low : ∀ x ∈ v, v.count x ≤ 2)
    (leave : ∀ w : List Node, w ⊆ v → w ≠ [] → Exit es w) :
    v.length ≤ 2 * es.length := by
  by_cases empty : v = []
  · simp [empty]
  obtain ⟨x,hx,y,hy,e⟩ := leave v (fun _ h => h) empty
  obtain ⟨fs,len,keep⟩ := remove e
  let u := v.filter (fun z => decide ¬((z == x) = true))
  have sub : u ⊆ v := fun _ m => (List.mem_filter.mp m).1
  have miss : ∀ z ∈ u, z ≠ x := by
    intro z hz
    simpa using (List.mem_filter.mp hz).2
  have low' : ∀ z ∈ u, u.count z ≤ 2 := by
    intro z hz
    rw [show u.count z = v.count z from List.count_filter (List.mem_filter.mp hz).2]
    exact low z (sub hz)
  have leave' : ∀ w : List Node, w ⊆ u → w ≠ [] → Exit fs w := by
    intro w sw nw
    obtain ⟨i,hi,j,hj,edge⟩ := leave w (fun _ m => sub (sw m)) nw
    have iy : i ≠ y := fun eq => hy (eq ▸ sub (sw hi))
    exact ⟨i,hi,j,hj,keep i j (miss i (sw hi)) iy edge⟩
  have ind := charge fs u low' leave'
  have num : v.length = v.count x + u.length := by
    simpa [u,List.count_eq_countP,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (l := v) (fun z => z == x))
  have bound := low x hx
  omega
termination_by es.length
decreasing_by omega

/-- Give a singleton position one extra copy for the counting argument. -/
def load (s : System) (h : Val) : Sym → List Node
  | .con _ => []
  | .var x =>
    let u := nodes h (.var x)
    if sysOcc x s = 1 then u ++ u else u

theorem load_mem {s : System} {h : Val} {a : Sym} {z : Node} (m : z ∈ load s h a) :
    z ∈ nodes h a ∧ z.2 ≠ none := by
  cases a with
  | con => simp [load] at m
  | var x =>
    have n : z ∈ nodes h (.var x) := by
      by_cases one : sysOcc x s = 1 <;> simpa [load,one] using m
    refine ⟨n,?_⟩
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp n
    simp

private theorem load_sym (s : System) (h : Val) (a : Sym) (b x j : Nat) :
    (load s h a).count (b,some (x,j)) ≤
      (if a = .var x then 1 else 0) * (if sysOcc x s = 1 then 2 else 1) := by
  cases a with
  | con => simp [load]
  | var y =>
    by_cases eq : y = x
    · subst y
      have one : (nodes h (.var x)).count (b,some (x,j)) ≤ 1 := one_copy x _ 0 _
      by_cases single : sysOcc x s = 1 <;>
        simp [load,single,List.count_append] <;> omega
    · have zero : (nodes h (.var y)).count (b,some (x,j)) = 0 := by
        apply List.count_eq_zero.mpr
        simp [nodes,eq]
      by_cases single : sysOcc y s = 1 <;> simp [load,single,zero]

private theorem load_word (s : System) (h : Val) (u : Word) (b x j : Nat) :
    (u.flatMap (load s h)).count (b,some (x,j)) ≤
      occ x u * (if sysOcc x s = 1 then 2 else 1) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons, List.count_append, occ, Nat.add_mul]
    exact Nat.add_le_add (load_sym _ _ _ _ _ _) ih

theorem load_le {s : System} {h : Val} (q : sysQuad s) (z : Node)
    (hz : z ∈ (symbols s).flatMap (load s h)) :
    ((symbols s).flatMap (load s h)).count z ≤ 2 := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
  rcases z with ⟨b,_ | ⟨x,j⟩⟩
  · exact absurd rfl (load_mem ha).2
  have le := load_word s h (symbols s) b x j
  rw [occ_symbols] at le
  apply Nat.le_trans le
  have bound := q x
  split <;> omega

theorem load_anchored {s : System} {h : Val} (mn : Minimum s h)
    {z : Node} (m : z ∈ (symbols s).flatMap (load s h)) :
    Anchored s h z ∧ z.2 ≠ none := by
  obtain ⟨a,ma,mz⟩ := List.mem_flatMap.mp m
  obtain ⟨nz,ne⟩ := load_mem mz
  obtain ⟨e,me,ae⟩ := List.mem_flatMap.mp ma
  refine ⟨?_,ne⟩
  obtain ⟨l,r⟩ := every_position mn me
  rcases List.mem_append.mp ae with al | ar
  · exact l _ (List.mem_flatMap.mpr ⟨_,al,nz⟩)
  · exact r _ (List.mem_flatMap.mpr ⟨_,ar,nz⟩)

theorem total_load {s : System} {h : Val} (q : sysQuad s) (mn : Minimum s h) :
    ((symbols s).flatMap (load s h)).length ≤ 2 * (edges s h).length := by
  apply charge _ _ (load_le q)
  intro w sw nw
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nw
  apply exit_of_anchored (load_anchored mn (sw hz)).1 hz
  intro a ha
  exact (load_anchored mn (sw ha)).2 rfl

def ncon (u : Word) :=
  (u.filter (fun a => match a with | Sym.con _ => true | _ => false)).length

theorem ncon_append (u v : Word) : ncon (u ++ v) = ncon u + ncon v := by
  simp only [ncon,List.filter_append,List.length_append]

theorem ncon_image (w : List Nat) : ncon (w.map Sym.con) = w.length := by
  induction w <;> simp_all [ncon]

theorem occ_image (w : List Nat) (x : Nat) : occ x (w.map Sym.con) = 0 := by
  induction w <;> simp_all [occ]

def replace (s : System) (h : Val) : Sym → Word
  | .con c => [.con c]
  | .var x =>
    if sysOcc x s = 1 ∨ h x = [] then (h x).map Sym.con else [.var x]

def restore (s : System) (h k : Val) : Val :=
  fun x => if sysOcc x s = 1 ∨ h x = [] then h x else k x

def tr (s : System) (h : Val) (e : Eqn) : Eqn :=
  (e.1.flatMap (replace s h),e.2.flatMap (replace s h))

def system (s : System) (h : Val) (t : System) :=
  (t.map (tr s h)).filter (fun e => decide (e ≠ ([],[])))

theorem symbols_system (s : System) (h : Val) (t : System) :
    symbols (system s h t) = (symbols t).flatMap (replace s h) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change symbols (List.filter _ (tr s h e :: t.map (tr s h))) =
      ((e.1 ++ e.2) ++ symbols t).flatMap (replace s h)
    rw [List.filter_cons,List.flatMap_append,List.flatMap_append,← ih]
    split
    · change ((tr s h e).1 ++ (tr s h e).2) ++ _ = _
      rfl
    · next hno =>
        have zero : tr s h e = ([],[]) := by simpa using hno
        change _ = ((tr s h e).1 ++ (tr s h e).2) ++ _
        rw [zero]
        rfl

theorem load_eq (s : System) (h : Val) (u : Word) :
    (u.flatMap (load s h)).length + 2 * ncon u =
    (row h u).length + ncon (u.flatMap (replace s h)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (load s h a ++ u.flatMap (load s h)).length + 2 * ncon ([a] ++ u) =
      (nodes h a ++ row h u).length + ncon (replace s h a ++ u.flatMap (replace s h))
    rw [List.length_append,List.length_append,ncon_append,ncon_append]
    cases a with
    | con c =>
      have hc : ncon [.con c] = 1 := rfl
      simp only [load,replace,nodes,hc,List.length_nil,List.length_singleton]
      omega
    | var x =>
      have hc : ncon [.var x] = 0 := rfl
      rw [load, replace, hc]
      have ld : (nodes h (.var x)).length = (h x).length := by simp [nodes]
      dsimp only
      by_cases one : sysOcc x s = 1
      · rw [ite_eq_left one,ite_eq_left (.inl one),List.length_append,ncon_image]
        omega
      · rw [ite_eq_right one]
        split
        · next he => rw [ncon_image]; have zero := he.resolve_left one; rw [zero,List.length_nil] at ld ⊢; omega
        · rw [hc]; omega

theorem edge_length {s : System} {h : Val} (sol : sysSolves h s) :
    (row h (symbols s)).length = 2 * (edges s h).length := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have eq : (row h e.1).length = (row h e.2).length := by
      have he := sol e (by simp)
      unfold Solves at he
      rw [← Anchors.letters,← Anchors.letters] at he
      simpa using congrArg List.length he
    have tail := ih (fun e m => sol e (List.mem_cons_of_mem _ m))
    change (((e.1 ++ e.2) ++ symbols s).flatMap (nodes h)).length =
      2 * (((row h e.1).zip (row h e.2)) ++ edges s h).length
    rw [List.flatMap_append,List.flatMap_append,List.length_append,List.length_append,
        List.length_append,List.length_zip]
    unfold row at *
    omega

theorem constants_bound_by_charge {s : System} {h : Val} (q : sysQuad s) (mn : Minimum s h) :
    constants (system s h s) ≤ 2 * constants s := by
  have count := total_load q mn
  have eq := load_eq s h (symbols s)
  rw [← symbols_system,edge_length mn.1] at eq
  change ncon (symbols (system s h s)) ≤ 2 * ncon (symbols s)
  omega

/-- Substitution adds one constant per singleton place and no others. -/
theorem added_constants (s : System) (h : Val) (u : Word) :
    ncon (u.flatMap (replace s h)) = ncon u + (u.map (singleLength s h)).sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change ncon (replace s h a ++ u.flatMap (replace s h)) =
      ncon ([a] ++ u) + (singleLength s h a + (u.map (singleLength s h)).sum)
    rw [ncon_append,ncon_append,ih]
    cases a with
    | con c =>
      rw [replace,singleLength]
      omega
    | var x =>
      have zero : ncon [.var x] = 0 := rfl
      rw [replace,singleLength,zero]
      by_cases one : sysOcc x s = 1
      · rw [ite_eq_left (.inl one),ite_eq_left one,ncon_image]
        omega
      · rw [ite_eq_right one]
        split
        · next he =>
          rw [ncon_image,he.resolve_left one,List.length_nil]
          omega
        · rw [zero]
          omega

/-- At least one of the two free places on each path is an original
constant. The opposite place contributes at most one new constant. -/
theorem constants_bound {s : System} {h : Val} (q : sysQuad s) (mn : Minimum s h) :
    constants (system s h s) ≤ 2 * constants s := by
  have count := singleton_bound q mn
  change ncon (symbols (system s h s)) ≤ 2 * constants s
  rw [symbols_system,added_constants]
  change constants s + _ ≤ 2 * constants s
  omega

theorem length_bound (s : System) (h : Val) (u : Word) :
    (u.flatMap (replace s h)).length + ncon u ≤ u.length + ncon (u.flatMap (replace s h)) := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    change (replace s h a ++ u.flatMap (replace s h)).length + ncon ([a] ++ u) ≤
      u.length + 1 + ncon (replace s h a ++ u.flatMap (replace s h))
    rw [List.length_append,ncon_append,ncon_append]
    cases a with
    | con c =>
      have hc : ncon [.con c] = 1 := rfl
      simp only [replace,hc,List.length_singleton]
      omega
    | var x =>
      have hc : ncon [.var x] = 0 := rfl
      rw [replace]
      split <;> simp only [hc,ncon_image,List.length_singleton,List.length_map] <;> omega

theorem sizes {s : System} {h : Val} (q : sysQuad s) (mn : Minimum s h) :
    2 * (symbols (system s h s)).length ≤ 3 * sysSize s + constants (system s h s) / 2 ∧
      constants (system s h s) ≤ 2 * sysSize s := by
  have len := length_bound s h (symbols s)
  rw [← symbols_system] at len
  have lim := constants_bound q mn
  have le : constants s ≤ (symbols s).length := List.length_filter_le _ _
  have upper : (symbols s).length ≤ sysSize s := by
    simp only [symbols,sysSize,List.length_flatMap,List.length_append]
    exact Nat.le_add_left _ _
  change (symbols (system s h s)).length + constants s ≤
    (symbols s).length + constants (system s h s) at len
  omega

theorem occ_replace (s : System) (h : Val) (x : Nat) (u : Word) :
    occ x (u.flatMap (replace s h)) =
      if sysOcc x s = 1 ∨ h x = [] then 0 else occ x u := by
  induction u with
  | nil => simp [occ]
  | cons a u ih =>
    rw [List.flatMap_cons,occ_append,ih,occ]
    cases a with
    | con => rw [replace]; simp [occ]
    | var y =>
      rw [replace]
      by_cases eq : y = x
      · subst y
        split <;> simp [occ_image,occ]
      · split <;> simp [occ_image,occ,eq]

theorem occurs {s : System} (h : Val) (q : sysQuad s) (x : Nat) :
    sysOcc x (system s h s) = 0 ∨ (sysOcc x (system s h s) = 2 ∧ h x ≠ []) := by
  rw [← occ_symbols, symbols_system, occ_replace, occ_symbols]
  have le := q x
  split
  · exact .inl rfl
  · next he =>
    by_cases hx : sysOcc x s = 0
    · exact .inl hx
    · exact .inr ⟨by omega,fun z => he (.inr z)⟩

theorem eval_image (k : Val) (w : List Nat) : eval k (w.map Sym.con) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a :: eval k (w.map Sym.con) = _
    rw [ih]

theorem eval_replace (s : System) (h k : Val) (u : Word) :
    eval k (u.flatMap (replace s h)) = eval (restore s h k) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons]
    have app (w v : Word) : eval k (w ++ v) = eval k w ++ eval k v := List.flatMap_append
    rw [app,ih]
    change _ = image (restore s h k) a ++ eval (restore s h k) u
    cases a with
    | con => rfl
    | var x =>
      rw [replace, image, restore]
      split
      · rw [eval_image]
      · change (k x ++ []) ++ _ = _
        rw [List.append_nil]

theorem transfer (s : System) (h k : Val) (e : Eqn) :
    Solves k (tr s h e) ↔ Solves (restore s h k) e := by
  simp only [Solves,tr,eval_replace]

theorem preserves (s : System) (h k : Val) (t : System) :
    common k (system s h t) = common (restore s h k) t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change common k (List.filter _ (tr s h e :: t.map (tr s h))) =
      (eval (restore s h k) e.1).length + common (restore s h k) t
    rw [List.filter_cons,← eval_replace,← ih]
    split
    · rfl
    · next no =>
      have zero : tr s h e = ([],[]) := by simpa using no
      change _ = (eval k (tr s h e).1).length + _
      rw [zero]
      exact (Nat.zero_add _).symm

theorem lift_solution {s : System} {h k : Val} (sol : sysSolves k (system s h s)) :
    sysSolves (restore s h k) s := by
  intro e he
  apply (transfer s h k e).mp
  by_cases z : tr s h e = ([],[])
  · rw [z]; rfl
  · exact sol _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,he,rfl⟩,decide_eq_true z⟩)

theorem minimum {s : System} {h : Val} (mn : Minimum s h) :
    Minimum (system s h s) h := by
  have eq : restore s h h = h := by funext; simp [restore]
  constructor
  · intro f mf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mf).1
    rw [transfer,eq]
    exact mn.1 _ he
  · intro k sol
    rw [preserves,eq,preserves]
    exact mn.2 _ (lift_solution sol)

theorem empty_of_eval (s : System) (h : Val) (u : Word)
    (ev : eval h (u.flatMap (replace s h)) = []) : u.flatMap (replace s h) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro a ha
  have ev' : eval h (replace s h a) = [] := by
    unfold eval at ev
    rw [List.flatMap_assoc] at ev
    exact List.flatMap_eq_nil_iff.mp ev _ ha
  cases a with
  | con => contradiction
  | var x =>
    rw [replace] at ev' ⊢
    split at ev'
    · rw [eval_image] at ev'
      simp [ev']
    · next ne =>
      have nil : h x = [] := by simpa [eval,image] using ev'
      exact absurd (.inr nil) ne

theorem nonempty {s : System} {h : Val} (mn : Minimum s h) (f : Eqn)
    (mf : f ∈ system s h s) : f.1 ≠ [] ∧ f.2 ≠ [] := by
  have hsol := (minimum mn).1 f mf
  have nz : f ≠ ([],[]) := of_decide_eq_true (List.mem_filter.mp mf).2
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mf).1
  unfold Solves at hsol
  constructor
  · intro l
    rw [l] at hsol
    exact nz (Prod.ext l (empty_of_eval s h e.2 hsol.symm))
  · intro r
    rw [r] at hsol
    exact nz (Prod.ext (empty_of_eval s h e.1 hsol) r)

end Pre

/-- Substitute singleton images, erase variables with empty image, and
    discard empty equations. All solutions lift with unchanged common length. -/
theorem preprocess {s : System} (q : sysQuad s) {h : Val} (min : Anchors.Minimum s h) :
    ∃ (t : System) (g : Val), sysSolves g t ∧ (∀ e ∈ t, e.1 ≠ [] ∧ e.2 ≠ []) ∧
      (∀ x, sysOcc x t = 0 ∨ (sysOcc x t = 2 ∧ g x ≠ [])) ∧
      2 * (symbols t).length ≤ 3 * sysSize s + constants t / 2 ∧
      constants t ≤ 2 * sysSize s ∧
      (∀ k, sysSolves k t → ∃ u, sysSolves u s ∧ common u s ≤ common k t) ∧
      (∀ e ∈ t, (∀ a ∈ Anchors.row g e.1, Anchors.Anchored t g a) ∧
        (∀ a ∈ Anchors.row g e.2, Anchors.Anchored t g a)) := by
  have small := Pre.sizes q min
  have best := Pre.minimum min
  refine ⟨Pre.system s h s,h,best.1,Pre.nonempty min,Pre.occurs h q,
    small.1,small.2,?_,fun _ he => every_position best he⟩
  intro k sol
  exact ⟨Pre.restore s h k,Pre.lift_solution sol,Nat.le_of_eq (Pre.preserves s h k s).symm⟩

end Qwe.Dual
