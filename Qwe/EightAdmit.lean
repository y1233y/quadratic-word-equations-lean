import Qwe.EightFrame
import Qwe.EightPort

/-! A hidden variable over seven names gives a candidate in the
eight-name numbering. In a single cycle an opposite-parity deletion
separates the intervening interval. In two cycles a deletion confined
to one cycle leaves the other cycle separate. -/
namespace Qwe.Rauzy.EightPairs
open Diagram Seven

variable {k x y i : Nat}

private def Mono (k x y : Nat) : Prop :=
  ∀ f : Nat → Bool, (∀ i ∈ remaining 8 (x,y),
    f (bypass T (x,y) i) = f i ∧ f (bypass (B k) (x,y) i) = f i) →
      ∀ i ∈ remaining 8 (x,y), f i = f 0

private theorem Mono.swap (h : Mono k x y) (ne : x ≠ y) : Mono k y x := by
  have same (i : Nat) : i ∈ remaining 8 (x,y) ↔ i ∈ remaining 8 (y,x) := by
    simp only [mem_remaining,Avoid]; exact and_congr_right fun _ => and_comm
  have flip (M : Nat → Nat) (i : Nat) : bypass M (x,y) i = bypass M (y,x) i := by
    by_cases e : M i = x
    · simp [bypass,e,ne]
    simp [bypass,e]
  intro f h' i hi
  apply h f _ i ((same i).mpr hi)
  intro j hj
  rw [flip,flip]
  exact h' j ((same j).mp hj)

private theorem top_lt (h : i < 16) : T i < 16 := by unfold T; split <;> omega

private theorem bot_lt (lo : 2 ≤ k) (hi : k ≤ 8) (h : i < 16) : B k i < 16 := by
  unfold B
  split <;> split <;> first | omega | split <;> omega

private theorem region (lo : 2 ≤ k) (hi : k < 8) (h : i < 16) :
    (2*k ≤ T i ↔ 2*k ≤ i) ∧ (2*k ≤ B k i ↔ 2*k ≤ i) := by
  constructor
  · unfold T; split <;> omega
  · unfold B; split <;> split <;> first | omega | split <;> omega

private theorem Mono.straddle (h : Mono k x y) (lo : 2 ≤ k) (hi : k < 8)
    (xy : x < y) (hy : y < 16) (nt : T x ≠ y) : x < 2*k ∧ 2*k ≤ y := by
  apply Classical.byContradiction
  intro bad
  let f := fun i => decide (2*k ≤ i)
  have mx := region lo hi (Nat.lt_trans xy hy)
  have my := region lo hi hy
  have mono : ∀ i ∈ remaining 8 (x,y), f i = f 0 := by
    apply h f
    intro i m
    have mi := region lo hi (mem_remaining.mp m).1
    simp only [f,bypass,decide_eq_decide]
    constructor <;> split <;> first | omega | split <;> omega
  have ex : ∃ i ∈ remaining 8 (x,y), 2*k ≤ i := by
    by_cases a : y = 15
    · have nx : x ≠ 14 := by rintro rfl; exact nt a.symm
      exact ⟨14,mem_remaining.mpr ⟨by decide,nx,by omega⟩,by omega⟩
    · exact ⟨15,mem_remaining.mpr ⟨by decide,by omega,a⟩,by omega⟩
  obtain ⟨i,m,lt⟩ := ex
  have eq := mono i m
  simp [f,lt,show ¬2*k ≤ 0 by omega] at eq

private theorem between (hx : 0 < x) (xy : x < y) (hy : y < 16)
    (odd : x%2 ≠ y%2) (hi : i < 16) (xi : x ≠ i) (yi : y ≠ i) :
    let f := fun n => decide (x < n ∧ n < y)
    f (bypass T (x,y) i) = f i ∧ f (bypass (B 8) (x,y) i) = f i := by
  dsimp only
  constructor
  · simp only [bypass,T,decide_eq_decide]
    repeat' first | omega | split
  · simp only [bypass,B,decide_eq_decide]
    repeat' first | omega | split

private theorem Mono.admits (h : Mono k x y) (lo : 2 ≤ k) (hi : k ≤ 8)
    (hx : 0 < x) (xy : x < y) (hy : y < 16) (safe : (x,y) ≠ (1,2*k-1)) (nt : T x ≠ y) (nb : B k x ≠ y) :
    Admissible k (x,y) := by
  refine ⟨hx,xy,hy,safe,?_⟩
  split
  · rename_i eight
    subst k
    change x % 2 = y % 2
    have gap : x + 1 < y := by
      by_cases e : x % 2 = 0
      · simp [T,e] at nt; omega
      · simp [B,e,show x ≠ 15 by omega,show x+1 ≠ 16 by omega] at nb
        omega
    apply Classical.byContradiction
    intro odd
    let f := fun n => decide (x < n ∧ n < y)
    have mono : ∀ i ∈ remaining 8 (x,y), f i = f 0 := by
      apply h f
      intro i m
      obtain ⟨lt,xi,yi⟩ := mem_remaining.mp m
      exact between hx xy hy odd lt xi yi
    have eq := mono (x+1) (mem_remaining.mpr ⟨by change x+1 < 16; omega,
      show x ≠ x+1 by omega,show y ≠ x+1 by omega⟩)
    simp [f,gap] at eq
  · exact h.straddle lo (by omega) xy hy nt

private theorem Mono.candidate (h : Mono k x y) (lo : 2 ≤ k) (hi : k ≤ 8)
    (hx : 0 < x) (xy : x < y) (hy : y < 16) (up : Avoid (x,y) 1)
    (dn : Avoid (x,y) (2*k-1)) (nt : T x ≠ y) (nb : B k x ≠ y) :
    Candidate k (x,y) :=
  ⟨h.admits lo hi hx xy hy (fun eq => up.1 (Prod.mk.inj eq).1) nt nb,up,dn⟩

variable {F G : Frame} {p : Nat → Point} {m : Place} {s t : State} {D : Expansion}
  {l r : Parity.Tag}

private theorem bypass_lt {M : Nat → Nat} (small : ∀ i, i < 16 → M i < 16)
    (hx : x < 16) (hy : y < 16) (hi : i < 16) : bypass M (x,y) i < 16 := by
  unfold bypass
  split
  · exact small y hy
  · split
    · exact small x hx
    · exact small i hi

private theorem constant {f : Point → Bool}
    (top : ∀ a ∈ G.points, f (Diagram.T G a) = f a)
    (bot : ∀ a ∈ G.points, f (Diagram.B G a) = f a)
    (reg : Regular G) {a b : Point} (h : Marked.Connected G a b) : f a = f b := by
  induction h with
  | self => rfl
  | @edge x y g m =>
    rcases List.mem_append.mp m with m|m
    · rw [←Splice.partner_of_mem reg.top m]
      exact (top x (List.mem_map_of_mem m)).symm
    · rw [←Splice.partner_of_mem reg.bottom m]
      exact (bot x (reg.shared.mem_iff.mpr (List.mem_map_of_mem m))).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem mono_cut (c : Coordinates F 8 k p) (reg : Regular F) (rev : Reversible F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (hx : x < 16) (hy : y < 16)
    (xp : 0 < x) (yp : 0 < y) (ne : x ≠ y) (cut : Fuse.Cut F (p x) (p y) i G D)
    (d : Displays G m t) (q : Marked.Q t) : Mono k x y := by
  have idx : Indexed G (remaining 8 (x,y)) (bypass T (x,y)) (bypass (B k) (x,y)) p :=
    c.indexed.cut (e := (x,y)) reg rev List.nodup_range
      (fun _ h => List.mem_range.mpr (top_lt (List.mem_range.mp h)))
      (fun _ h => List.mem_range.mpr (bot_lt lo hi (List.mem_range.mp h)))
      (List.mem_range.mpr hx) (List.mem_range.mpr hy) ne cut
  classical
  let inv := fun a : Point => if h : ∃ i, i < 16 ∧ p i = a then Classical.choose h else 0
  have left (i : Nat) (h : i < 16) : inv (p i) = i := by
    have hit : ∃ j, j < 16 ∧ p j = p i := ⟨i,h,rfl⟩
    rw [show inv (p i) = _ from dite_eq_left hit]
    exact (c.inj reg (Classical.choose_spec hit).1 h).mp (Classical.choose_spec hit).2
  intro f same j hj
  have gr := cut.regular reg
  have zero : 0 ∈ remaining 8 (x,y) :=
    mem_remaining.mpr ⟨by decide,Nat.ne_of_gt xp,Nat.ne_of_gt yp⟩
  have conn := Marked.connected_of_one_cycle q.1 q.2.2.1 d gr _ _ (idx.mem hj) (idx.mem zero)
  have goal : f (inv (p j)) = f (inv (p 0)) := by
    apply constant (f := f ∘ inv) _ _ gr conn
    · intro a ha
      obtain ⟨i,hii,rfl⟩ := List.mem_map.mp (idx.points.mem_iff.mpr ha)
      have lt := (mem_remaining.mp hii).1
      simp only [Function.comp_apply,idx.top i hii,left i lt,
        left _ (bypass_lt (fun _ => top_lt) hx hy lt)]
      exact (same i hii).1
    · intro a ha
      obtain ⟨i,hii,rfl⟩ := List.mem_map.mp (idx.points.mem_iff.mpr ha)
      have lt := (mem_remaining.mp hii).1
      simp only [Function.comp_apply,idx.bottom i hii,left i lt,
        left _ (bypass_lt (fun _ => bot_lt lo hi) hx hy lt)]
      exact (same i hii).2
  rwa [left j (mem_remaining.mp hj).1,left 0 (by decide)] at goal

private theorem no_edge {E tail : List Arc} {x y a b : Point} {g h : Signed.Row}
    (sp : Splice E x y a b g h tail) (nd : (E.map Prod.fst).Nodup) :
    partner (endpoints E) x ≠ y ∧ partner (endpoints E) y ≠ x := by
  rw [Splice.partner_of_mem nd sp.left,Splice.partner_of_mem nd sp.right]
  have d := sp.distinct nd
  simp at d
  exact ⟨Ne.symm d.2.1.1,Ne.symm d.1.2.2⟩

/-- A cut whose base is Q is admissible as soon as one root edge
survives. When both survive we also have the avoidance condition. -/
theorem Coordinates.restored {a b : Point} {l : Place} {w : State}
    (c : Coordinates F 8 k p) (reg : Regular F) (rev : Reversible F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (cut : Fuse.Cut F a b i G D)
    (d : Displays G l w) (q : Marked.Q w)
    (safe : (a ≠ Diagram.T F F.root ∧ b ≠ Diagram.T F F.root) ∨
            (a ≠ Diagram.B F F.root ∧ b ≠ Diagram.B F F.root)) :
    ∃ e, Admissible k e ∧ ((p e.1 = a ∧ p e.2 = b) ∨ (p e.1 = b ∧ p e.2 = a)) := by
  have ma : a ∈ F.points := cut.points.mem_iff.mpr List.mem_cons_self
  have mb : b ∈ F.points := cut.points.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨x,hx,rfl⟩ := c.preimage ma
  obtain ⟨y,hy,rfl⟩ := c.preimage mb
  obtain ⟨na,rest⟩ := List.nodup_cons.mp (cut.points.nodup reg.top)
  have rt : F.root ∈ G.points := by
    have non : w.1 ≠ [] := List.ne_nil_of_mem (List.getElem_mem (show 0 < w.1.length from by rw [q.2.1]; decide))
    rw [←cut.root]
    exact ((auxiliary_support l G.root non).trans (d.top.map Prod.fst)).mem_iff.mp
      List.mem_cons_self
  have xp : 0 < x := Nat.pos_of_ne_zero (fun eq => na (List.mem_cons_of_mem _ (by
    rw [eq,c.root]; exact rt)))
  have yp : 0 < y := Nat.pos_of_ne_zero (fun eq => (List.nodup_cons.mp rest).1 (by
    rw [eq,c.root]; exact rt))
  have ne : x ≠ y := fun eq => na (List.mem_cons.mpr (.inl (congrArg p eq)))
  have mono := mono_cut c reg rev lo hi hx hy xp yp ne cut d q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,up,dn,_,_⟩ := cut.spec
  obtain ⟨tx,ty⟩ := no_edge up reg.top
  obtain ⟨bx,by'⟩ := no_edge dn reg.bottom
  change Diagram.T F (p x) ≠ p y at tx
  change Diagram.T F (p y) ≠ p x at ty
  change Diagram.B F (p x) ≠ p y at bx
  change Diagram.B F (p y) ≠ p x at by'
  rw [c.top x hx] at tx
  rw [c.top y hy] at ty
  rw [c.bottom x hx] at bx
  rw [c.bottom y hy] at by'
  have top : p 1 = Diagram.T F F.root := by rw [←c.root,c.top _ (by decide)]; rfl
  have bot : p (2*k-1) = Diagram.B F F.root := by rw [←c.root,c.bottom _ (by decide)]; rfl
  rw [←top,←bot] at safe
  have no : (x ≠ 1 ∧ y ≠ 1) ∨ (x ≠ 2*k-1 ∧ y ≠ 2*k-1) :=
    safe.imp (fun h => ⟨mt (congrArg p) h.1,mt (congrArg p) h.2⟩)
      (fun h => ⟨mt (congrArg p) h.1,mt (congrArg p) h.2⟩)
  rcases Nat.lt_or_gt_of_ne ne with xy|yx
  · refine ⟨(x,y),mono.admits lo hi xp xy hy ?_ (mt (congrArg p) tx) (mt (congrArg p) bx),
      .inl ⟨rfl,rfl⟩⟩
    intro eq
    have := Prod.mk.inj eq
    omega
  · refine ⟨(y,x),(mono.swap ne).admits lo hi yp yx hx ?_ (mt (congrArg p) ty)
      (mt (congrArg p) by'),.inr ⟨rfl,rfl⟩⟩
    intro eq
    have := Prod.mk.inj eq
    omega

theorem Coordinates.admissible (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (v : Proper s) (d : Displays F m s)
    (u : Parity.Unique l r s) (pr : Marked.Projects s t) (q : Marked.Q t)
    (cs : Promote.Clear s) : ∃ e, Candidate k e ∧ Port F (p e.1) (p e.2) s := by
  have size : s.1.length = 8 := by
    have n := c.points.length_eq
    rw [Frame.points,List.length_map,List.length_map,List.length_range,
      ←d.top.length_eq,gaps_length] at n
    omega
  obtain ⟨i,h⟩ := hidden_exists v q (by omega)
  have perm : (names s.1).Perm (i :: names t.1) := by
    apply List.Perm.symm
    refine Finite.perm_subset (List.nodup_cons.mpr ⟨h.2,q.1.1.1⟩) ?_ ?_
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · exact h.1
      · exact (pr.embedding v q.1).mem m
    · simp [names,q.2.1,size]
  have port := port_of_projection d v pr q perm false
  obtain ⟨w,G,D,cut,dw,_,_,blankEq,_⟩ := Fuse.project v d u (h.other v pr q.1)
  have qw := q.of_erase v.1 pr perm blankEq
  obtain ⟨x,hx,ex⟩ := c.preimage (h.points v d reg false)
  obtain ⟨y,hy,ey⟩ := c.preimage (h.points v d reg true)
  have ne : x ≠ y := fun eq => h.distinct v pr q.1 d reg
    ((ey.symm.trans (congrArg p eq.symm)).trans ex)
  have avoid {j : Nat} {b : Bool} (e : p j = m i b) :
      0 < j ∧ j ≠ 1 ∧ j ≠ 2*k-1 := by
    obtain ⟨a,b,c'⟩ := h.avoid v pr q.1 d reg cs b
    have top : p 1 = Diagram.T F F.root := by rw [←c.root,c.top _ (by decide)]; rfl
    have bot : p (2*k-1) = Diagram.B F F.root := by rw [←c.root,c.bottom _ (by decide)]; rfl
    rw [←e,←c.root] at a
    rw [←e,←top] at b
    rw [←e,←bot] at c'
    exact ⟨Nat.pos_of_ne_zero (mt (congrArg p) a),mt (congrArg p) b,mt (congrArg p) c'⟩
  obtain ⟨xp,xt,xb⟩ := avoid ex
  obtain ⟨yp,yt,yb⟩ := avoid ey
  rw [←ex,←ey] at cut
  rw [Bool.not_false,←ex,←ey] at port
  have mono := mono_cut c reg d.reversible lo hi hx hy xp yp ne cut dw qw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,up,dn,_,_⟩ := cut.spec
  obtain ⟨tx,ty⟩ := no_edge up reg.top
  obtain ⟨bx,by'⟩ := no_edge dn reg.bottom
  change Diagram.T F (p x) ≠ p y at tx
  change Diagram.T F (p y) ≠ p x at ty
  change Diagram.B F (p x) ≠ p y at bx
  change Diagram.B F (p y) ≠ p x at by'
  rw [c.top x hx] at tx
  rw [c.top y hy] at ty
  rw [c.bottom x hx] at bx
  rw [c.bottom y hy] at by'
  rcases Nat.lt_or_gt_of_ne ne with xy|yx
  · exact ⟨(x,y),mono.candidate lo hi xp xy hy ⟨xt,yt⟩ ⟨xb,yb⟩
      (mt (congrArg p) tx) (mt (congrArg p) bx),port⟩
  · exact ⟨(y,x),(mono.swap ne).candidate lo hi yp yx hx ⟨yt,xt⟩ ⟨yb,xb⟩
      (mt (congrArg p) ty) (mt (congrArg p) by'),port.flip⟩

end Qwe.Rauzy.EightPairs
