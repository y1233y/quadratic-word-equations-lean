import Qwe.BackHalf
import Qwe.Back

/-!
# Pairing the slots to recover a solution of the input system

Both lists of tiles have the common order of the selected boundary
pairs. The paired tracks spell identical words in reference direction.
Their endpoints give the two seam links, even for a single-vertex tile.
-/

namespace Qwe.Dual

namespace Board
variable {g : Graph} {z : Signed.Assignment}

private theorem pairTiles (R L : Occ → Nat) (bs : Selections) (u v : List Tile)
    (tu : u.map Tile.tag = bs.map (innerFace true))
    (tv : v.map Tile.tag = bs.map (innerFace false))
    (hu : ∀ t ∈ u, Tile.Valid g z R t) (hv : ∀ t ∈ v, Tile.Valid g z L t) :
    ∃ F G, Binding g (u.flatMap Tile.vs) (v.flatMap Tile.vs)
      (u.flatMap Tile.es) (v.flatMap Tile.es) F G ∧
      ∀ j ∈ bs.flatMap (fun a => [a.2.1,a.2.2]), (R j.1,L j.2) ∈ F := by
  induction bs generalizing u v with
  | nil =>
    have h : u = [] := List.map_eq_nil_iff.mp tu
    have k : v = [] := List.map_eq_nil_iff.mp tv
    subst u v
    exact ⟨[],[],.empty,by simp⟩
  | cons a bs ih =>
    obtain ⟨s,u,rfl,es,tu⟩ := List.map_eq_cons_iff.mp tu
    obtain ⟨t,v,rfl,et,tv⟩ := List.map_eq_cons_iff.mp tv
    have us := hu s List.mem_cons_self
    have vt := hv t List.mem_cons_self
    unfold Tile.Valid at us vt
    rw [es] at us
    rw [et] at vt
    change Track g (R a.2.1.1) (R a.2.2.1) (z a.1) s.vs s.es at us
    change Track g (L a.2.1.2) (L a.2.2.2) (z a.1) t.vs t.es at vt
    obtain ⟨F,G,b,hl,hr⟩ := us.bind vt
    obtain ⟨F',G',b',h'⟩ := ih u v tu tv (fun x m => hu x (List.mem_cons_of_mem _ m))
      (fun x m => hv x (List.mem_cons_of_mem _ m))
    refine ⟨F ++ F',G ++ G',b.append b',?_⟩
    intro j hj
    rw [List.flatMap_cons] at hj
    rcases List.mem_append.mp hj with q | q
    · rcases List.mem_cons.mp q with rfl | q
      · exact List.mem_append_left _ hl
      · rw [List.mem_singleton.mp q]
        exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (h' j q)

private theorem headMap (f : Occ → Nat) (b : Bool) (u : List Occ) (ne : u ≠ []) :
    f (endAt b u) = ((if b then u.reverse else u).map f).headD 0 := by
  unfold endAt
  have h : (if b then u.reverse else u) ≠ [] := by cases b <;> simp [ne]
  cases e : (if b then u.reverse else u) with
  | nil => exact False.elim (h e)
  | cons => rfl

private theorem inside {r : Rows} {cs : List CTag} {xs : List Nat}
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (c : CTag) (m : Sum.inl c ∈ marks r) : c ∈ cs := by
  have h := mk.mem_iff.mp m
  simpa using h

end Board

theorem board_back (r : Rows) (cs : List CTag) (xs : List Nat)
    (bs : Selections) (p : Paired)
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (_nc : cs.Nodup) (nx : xs.Nodup)
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (layout : Layout r cs xs bs p) (z : Signed.Assignment)
    (board : Board cs p z) :
    ∃ n : Net r xs, n.V.length = Signed.H z (equations p) + p.length := by
  obtain ⟨l⟩ := board.partition layout nx false
  obtain ⟨u⟩ := board.partition layout nx true
  let R := board.position u.edge
  let L := board.position l.edge
  obtain ⟨F,G,bind,seam⟩ := Board.pairTiles R L bs u.tiles l.tiles u.tag l.tag u.valid l.valid
  refine ⟨{
    V := board.paths.flatMap Sheet.vs
    E := board.paths.flatMap Sheet.es
    ndV := board.ndV
    ndE := board.ndE
    lab := board.g.lab
    name := board.g.name
    tip := board.g.tip
    F := F
    G := G
    beginV := L
    endV := R
    beginE := l.edge
    endE := u.edge
    fib := ?_
    fie := ?_
    gib := l.edges.trans (List.Perm.append_left _ bind.tgtE)
    gie := u.edges.trans (List.Perm.append_left _ bind.srcE)
    start := ?_
    stop := ?_
    join := ?_
    con := ?_
    var := ?_
    hit := bind.hit
    same := board.same
  },board.len⟩
  · refine l.verts.trans (List.Perm.append (List.Perm.of_eq ?_) bind.tgtV)
    exact List.map_congr_left (fun e h => Board.headMap L false e.1 (ne e h).1)
  · refine u.verts.trans (List.Perm.append (List.Perm.of_eq ?_) bind.srcV)
    exact List.map_congr_left (fun e h => Board.headMap R true e.1 (ne e h).1)
  · intro e h
    exact (Board.headMap L false e.1 (ne e h).1).symm.trans
      ((l.fixed e h).trans (Board.headMap L false e.2 (ne e h).2))
  · intro e h
    exact (Board.headMap R true e.1 (ne e h).1).symm.trans
      ((u.fixed e h).trans (Board.headMap R true e.2 (ne e h).2))
  · exact fun j h => seam j (layout.exactJ.mem_iff.mpr h)
  · exact fun c m => ⟨rfl,board.lab c (Board.inside mk c m)⟩
  · exact fun x m => ⟨l.name x m,u.name x m,fun b => ⟨rfl,rfl⟩⟩

/-- The linear recovery bound before restoring erased and substituted
    variables. No minimality condition is imposed on the dual solution. -/
theorem board_solution {r : Rows} {cs : List CTag} {xs : List Nat}
    {bs : Selections} {p : Paired}
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (nc : cs.Nodup) (nx : xs.Nodup)
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (layout : Layout r cs xs bs p) {z : Signed.Assignment}
    (board : Board cs p z) :
    ∃ h, sysSolves h (forget r) ∧
      common h (forget r) ≤ Signed.H z (equations p) + p.length := by
  obtain ⟨n,len⟩ := board_back r cs xs bs p ne nc nx mk layout z board
  have vars : ∀ x b, Sum.inr (x,b) ∈ marks r → x ∈ xs := by
    intro x b m
    have h := mk.mem_iff.mp m
    cases b <;> simpa using h
  rw [← len]
  exact net_solution n ne vars

end Qwe.Dual
