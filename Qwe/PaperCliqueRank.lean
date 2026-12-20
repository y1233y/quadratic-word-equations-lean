import Qwe.PaperChordBuild
import Qwe.NearGroups

/-! §14.2. On the board for the three reversed groups the two copies
of Wᵣ V Uᵣ alternate pairwise. The optional chord of Z surrounds both
copies. We compute the kernel bound for this actual traversal. -/
namespace Qwe.Rauzy.PaperChord
open Chords
namespace CliqueRank

variable {n k : Nat} {G : Chords.Diagram n} {name : Fin n → Nat}
  {w : Row} {z : Bool}

def sweep (z : Bool) (w : Row) :=
  (if z then [Near.Z] else []) ++ w ++ w.map turn ++ (if z then [turn Near.Z] else [])

private theorem hits (c : Chart G name w) {i : Nat} {x : Cell} {e : Fin n}
    (h : w[i]? = some x) (a : x.name = name e) : G.hits e i := by
  obtain ⟨f,hf⟩ := c.all _ _ h
  obtain ⟨y,t,hy,ht,ey,et,_⟩ := c.ends f
  have fe : f = e := by
    apply c.uniq
    rcases hf with rfl|rfl
    · rw [←ey,Option.some.inj (hy.symm.trans h),a]
    · rw [←et,Option.some.inj (ht.symm.trans h),a]
  rwa [←fe]

private theorem pair (c : Chart G name w) {i j : Nat} {x : Cell} {e : Fin n}
    (lt : i < j) (h : w[i]? = some x) (g : w[j]? = some (turn x))
    (a : x.name = name e) : G.lo e = i ∧ G.hi e = j ∧ G.same e = false := by
  have l := hits c h a
  have r := hits c g (show (turn x).name = name e from a)
  have o := G.ordered e
  unfold Chords.Diagram.hits at l r
  have p : G.lo e = i := by omega
  have q : G.hi e = j := by omega
  obtain ⟨u,v,hu,hv,_,_,eq⟩ := c.ends e
  rw [p,h] at hu
  rw [q,g] at hv
  refine ⟨p,q,?_⟩
  rw [eq,←Option.some.inj hu,←Option.some.inj hv]
  simp [turn]

def InBlock (G : Chords.Diagram n) (z : Bool) (i : Fin n) := decide (z.toNat ≤ G.lo i)

structure Shape (G : Chords.Diagram n) (z : Bool) (k : Nat) : Prop where
  diag : ∀ e, G.same e = false
  span : ∀ e, (z.toNat ≤ G.lo e ∧ G.lo e < k + z.toNat ∧ G.hi e = k + G.lo e) ∨
    (z = true ∧ G.lo e = 0 ∧ G.hi e = 2*k+1)

private theorem positions (c : Chart G name (sweep z w)) :
    Shape G z w.length := by
  suffices ∀ e, G.same e = false ∧
      ((z.toNat ≤ G.lo e ∧ G.lo e < w.length + z.toNat ∧ G.hi e = w.length + G.lo e) ∨
      (z = true ∧ G.lo e = 0 ∧ G.hi e = 2*w.length+1)) from
    ⟨fun e => (this e).1, fun e => (this e).2⟩
  intro e
  obtain ⟨x,_,h,_,a,_,_⟩ := c.ends e
  have mem : name e ∈ names (sweep z w) := by
    rw [←a]; exact List.mem_map_of_mem (List.mem_of_getElem? h)
  have alt : name e ∈ names w ∨ (z = true ∧ Near.Z.name = name e) := by
    cases z <;> simp [names,sweep,turn,List.map_map,Function.comp_def] at mem ⊢ <;> grind
  rcases alt with m|⟨rfl,az⟩
  · obtain ⟨y,my,ay⟩ := List.mem_map.mp m
    obtain ⟨i,hy⟩ := List.mem_iff_getElem?.mp my
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    have g : (w ++ w.map turn)[i]? = some y := by
      rw [List.getElem?_append_left hi,hy]
    have r : (w ++ w.map turn)[w.length+i]? = some (turn y) := by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,hy]; rfl
    have gw : (sweep z w)[i+z.toNat]? = some y ∧
        (sweep z w)[w.length+i+z.toNat]? = some (turn y) := by
      cases z
      · simpa [sweep] using And.intro g r
      · have sw : sweep true w = Near.Z :: ((w ++ w.map turn) ++ [turn Near.Z]) := by
          simp [sweep]
        rw [sw]
        simp only [Bool.toNat_true,List.getElem?_cons_succ]
        rw [List.getElem?_append_left (show i < (w ++ w.map turn).length by simp; omega),
          List.getElem?_append_left (show w.length+i < (w ++ w.map turn).length by simp; omega)]
        exact ⟨g,r⟩
    obtain ⟨l,o,s⟩ := pair c (by omega) gw.1 gw.2 ay
    exact ⟨s,.inl (by omega)⟩
  · have g : (sweep true w)[2*w.length+1]? = some (turn Near.Z) := by
      have e : 2*w.length+1 = ([Near.Z] ++ w ++ w.map turn).length := by simp; omega
      rw [e]; simp [sweep]
    obtain ⟨l,r,s⟩ := pair c (show 0 < 2*w.length+1 by omega) rfl g az
    exact ⟨s,.inr ⟨rfl,l,r⟩⟩

/-- Off the diagonal two positions interlace exactly when both are in J₃. -/
theorem Shape.matrix (h : Shape G z k) (i j : Fin n) :
    G.H i j = (InBlock G z i && InBlock G z j && decide (i ≠ j)) := by
  by_cases eq : i=j
  · subst j; simp [Chords.Diagram.H,h.diag]
  have ne : G.lo i ≠ G.lo j := fun e => G.disjoint i j eq (G.lo i) (.inl rfl) (.inl e)
  apply Bool.eq_iff_iff.mpr
  rw [G.alternating eq]
  simp only [Bool.and_eq_true,InBlock,decide_eq_true_eq]
  have hi := h.span i
  have hj := h.span j
  cases z <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,
    false_and,or_false,true_and] at hi hj ⊢ <;> omega

def total (G : Chords.Diagram n) (z : Bool) (x : Bits n) :=
  Chords.parity (List.finRange n) fun j => InBlock G z j && x j

/-- The equation of each row in J₃ reads xᵢ = Σ xⱼ (j in J₃). -/
theorem Shape.coordinate (h : Shape G z k) {x : Bits n} (ker : G.Kernel x)
    {i : Fin n} (m : InBlock G z i = true) : x i = total G z x := by
  let d (j : Fin n) := if j = i then x i else false
  have a : Chords.parity (List.finRange n) d = x i := by
    rw [parity_single (List.nodup_finRange _) (List.mem_finRange i) (by
      intro j _ ne; simp [d,ne])]
    simp [d]
  have eq : total G z x = (G.dot x i ^^ Chords.parity (List.finRange n) d) := by
    rw [Chords.Diagram.dot,←parity_xor]
    apply parity_congr
    intro j _
    by_cases e : i=j
    · subst j; simp [d,h.matrix,m]
    · simp [d,h.matrix,m,e,Ne.symm e]
  rw [eq,ker i,a]; simp

private theorem two : Exactly (fun _ : Bool => True) 2 :=
  ⟨[true,false],by simp,by intro b; cases b <;> simp,rfl⟩

theorem Shape.nullity (h : Shape G z k) {d : Nat} (ker : Exactly G.Kernel (2^d)) :
    d ≤ 1 + z.toNat := by
  suffices 2^d ≤ 2^(1+z.toNat) from
    Nat.le_of_not_gt fun e => Nat.not_lt_of_ge this (Nat.pow_lt_pow_right (by decide) e)
  cases z
  · apply ker.injects two (total G false) (by simp)
    intro x hx y hy eq
    funext i
    have m : InBlock G false i = true := by simp [InBlock]
    exact (h.coordinate hx m).trans (eq.trans (h.coordinate hy m).symm)
  · let bit (x : Bits n) := Chords.parity (List.finRange n) fun j => (!InBlock G true j) && x j
    apply ker.injects two.bit (fun x => (bit x,total G true x)) (by simp)
    intro x hx y hy eq
    funext i
    by_cases m : InBlock G true i = true
    · exact (h.coordinate hx m).trans ((Prod.mk.inj eq).2.trans (h.coordinate hy m).symm)
    have lo : G.lo i = 0 := by simp [InBlock] at m; omega
    have read (v : Bits n) : bit v = v i := by
      unfold bit
      rw [parity_single (List.nodup_finRange _) (List.mem_finRange i) (by
        intro j _ ne
        have l : G.lo j ≠ 0 := fun e => G.disjoint j i ne 0 (.inl e.symm) (.inl lo.symm)
        simp [InBlock,show 1 ≤ G.lo j by omega])]
      simp [m]
    exact (read x).symm.trans ((Prod.mk.inj eq).1.trans (read y))

end CliqueRank

def grouped (z : Bool) (u v w : Row) : Board :=
  ⟨Near.A, Near.B₀, Near.C₀, Near.D,
    (if z then [Near.Z] else []) ++ u,v,w,
    (if z then [Near.Z] else []) ++ w.reverse,v.reverse,u.reverse,[],[],[],[]⟩

theorem grouped_rows (z : Bool) (u v w : Row) :
    (grouped z u v w).state = Near.groups z u v w := rfl

theorem grouped_word (z : Bool) (u v w : Row) :
    (grouped z u v w).word = CliqueRank.sweep z (w.reverse ++ v ++ u.reverse) := by
  cases z <;> simp [Board.word,grouped,backward,CliqueRank.sweep]

theorem grouped_cycles {s : State} {z : Bool} {u v w : Row}
    (pr : Proper s) (h : blank s = Near.groups z u v w) :
    Marked.cycles s ≤ 2 + z.toNat := by
  let X := grouped z u v w
  have eq : blank s = X.state := h.trans (grouped_rows _ _ _ _).symm
  have valid : Valid X.state := eq ▸ (blank_valid _).mpr pr.1
  obtain ⟨G,c⟩ := X.index valid
  have g := X.colors_of_blank pr (show blank s = blank X.state by
    rw [←eq]; simp [blank,blankCell,List.map_map,Function.comp_def]) c
  obtain ⟨d,ker,_,cycles,_⟩ := G.rank_formula g (base := 4) (by decide)
  change Chart G X.extra.get (grouped z u v w).word at c
  rw [grouped_word] at c
  have := (CliqueRank.positions c).nullity ker
  omega

end Qwe.Rauzy.PaperChord
