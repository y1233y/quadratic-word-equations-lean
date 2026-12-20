import Qwe.BackTile
import Qwe.MatchList

/-! Arrange both partitions in the boundary-pair order of the layout. -/
namespace Qwe.Dual
namespace Board

variable {cs : List CTag} {p : Paired} {z : Signed.Assignment}
  (B : Board cs p z) {r : Rows} {xs : List Nat} {bs : Selections}

/-- Recover the vertex of each mark from the explicit edge of its name
    or from the endpoint of its constant path. -/
def position (edge : Nat → Nat) : Occ → Nat
  | .inl c => B.mark c
  | .inr (x,b) => B.g.tip (edge x) b

private theorem divide (b : Bool) (ps : List Sheet) (sub : ps ⊆ B.paths) :
    ∃ (ts : List Tile) (ds : List Nat),
      ts.map Tile.tag = ps.flatMap (fun i => (i.reading b).faces) ∧
      ds.map B.g.name = ps.flatMap (fun i => (i.reading b).names) ∧
      (ps.flatMap Sheet.vs).Perm (ts.flatMap Tile.vs) ∧
      (ps.flatMap Sheet.es).Perm (ds ++ ts.flatMap Tile.es) ∧
      ∀ u : Nat → Nat, Tile.Assigned B.g (B.position u) ds →
        ∀ q ∈ ts, Tile.Valid B.g z (B.position u) q := by
  induction ps with
  | nil => exact ⟨[],[],rfl,rfl,.rfl,.rfl,by simp⟩
  | cons i ps ih =>
    obtain ⟨ts,ds,ft,nt,vt,et,yt⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨ss,es,fs,ns,vs',es',ys⟩ := Tile.partition (i.reading b).line
      (.inl (i.reading b).l) (.inl (i.reading b).r) (B.track i (sub List.mem_cons_self) b)
    refine ⟨ss ++ ts,es ++ ds,?_,?_,?_,?_,?_⟩
    · rw [List.map_append,fs,ft]; rfl
    · rw [List.map_append,ns,nt]; rfl
    · rw [List.flatMap_append]; exact vs'.append vt
    · rw [List.flatMap_append,List.append_assoc]
      apply (es'.append et).trans
      rw [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
    · intro u h q hq
      rcases List.mem_append.mp hq with m | m
      · exact ys (B.position u) (fun e he => h e (List.mem_append_left _ he)) rfl rfl q m
      · exact yt u (fun e he => h e (List.mem_append_right _ he)) q m

private theorem fixed_tiles (b : Bool) (f : Occ → Nat) (r : Rows) (ts : List Tile)
    (eq : ts.map Tile.tag = fixed b r)
    (good : ∀ t ∈ ts, Tile.Valid B.g z f t) :
    ts.flatMap Tile.vs = r.map (fun e => f (endAt b e.1)) ∧
    ts.flatMap Tile.es = [] ∧
    ∀ e ∈ r, f (endAt b e.1) = f (endAt b e.2) := by
  induction r generalizing ts with
  | nil =>
    have h : ts = [] := List.map_eq_nil_iff.mp eq
    simp [h]
  | cons e r ih =>
    obtain ⟨q,ss,rfl,hq,tail⟩ := List.map_eq_cons_iff.mp eq
    obtain ⟨ev,ee,t⟩ := ih ss tail (fun x hx => good x (List.mem_cons_of_mem _ hx))
    have v := good q List.mem_cons_self
    unfold Tile.Valid at v
    rw [hq] at v
    change Track B.g (f (endAt b e.1)) (f (endAt b e.2)) [] q.vs q.es at v
    have aux {a c : Nat} {u v : List Nat} (p : Track B.g a c [] u v) :
        a = c ∧ u = [a] ∧ v = [] := by cases p; exact ⟨rfl,rfl,rfl⟩
    obtain ⟨k,vv,ve⟩ := aux v
    refine ⟨by simp [vv,ev],by simp [ve,ee],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact k
    · exact t a ha

def innerFace (b : Bool) (i : Nat × (Occ × Occ) × (Occ × Occ)) : Face :=
  (some i.1, pick b i.2.1, pick b i.2.2)

structure Half (r : Rows) (xs : List Nat) (bs : Selections) (b : Bool) where
  edge : Nat → Nat
  tiles : List Tile
  tag : tiles.map Tile.tag = bs.map (innerFace b)
  valid : ∀ t ∈ tiles, Tile.Valid B.g z (B.position edge) t
  fixed : ∀ e ∈ r, B.position edge (endAt b e.1) = B.position edge (endAt b e.2)
  name : ∀ x ∈ xs, B.g.name (edge x) = x
  verts : (B.paths.flatMap Sheet.vs).Perm
    (r.map (fun e => B.position edge (endAt b e.1)) ++ tiles.flatMap Tile.vs)
  edges : (B.paths.flatMap Sheet.es).Perm (xs.map edge ++ tiles.flatMap Tile.es)

theorem partition (layout : Layout r cs xs bs p) (nx : xs.Nodup) (b : Bool) :
    Nonempty (B.Half r xs bs b) := by
  obtain ⟨ts,ds,ft,nd,v,e,y⟩ := B.divide b B.paths (List.Subset.refl _)
  have hp : (ds.map B.g.name).Perm xs := by
    rw [nd]
    have h := layout.names b
    rw [side,← B.eq,List.map_map,List.flatMap_map] at h
    exact h
  obtain ⟨u,hu,pu⟩ := align B.g.name hp nx
  have good : Tile.Assigned B.g (B.position u) ds := by
    intro j hj d
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (pu.mem_iff.mp hj)
    rw [hu x hx]
    rfl
  have hq : (ts.map Tile.tag).Perm (surround b r bs) := by
    rw [ft]
    have h := layout.faces b
    rw [side,← B.eq,List.map_map,List.flatMap_map] at h
    exact h
  obtain ⟨ss,ps,hs⟩ := alignList Tile.tag hq
  obtain ⟨us,ws,rfl,fu,fw⟩ := List.map_eq_append_iff.mp hs
  have hy := y u good
  have huv := fun t (ht : t ∈ us) => hy t (ps.mem_iff.mpr (List.mem_append_left _ ht))
  have hwv := fun t (ht : t ∈ ws) => hy t (ps.mem_iff.mpr (List.mem_append_right _ ht))
  obtain ⟨uv,ue,uf⟩ := B.fixed_tiles b _ r us fu huv
  refine ⟨⟨u,ws,fw,hwv,uf,hu,?_,?_⟩⟩
  · have h := v.trans (ps.flatMap_right Tile.vs)
    rw [List.flatMap_append,uv] at h
    exact h
  · have h := e.trans (pu.append (ps.flatMap_right Tile.es))
    rw [List.flatMap_append,ue,List.nil_append] at h
    exact h

end Board
end Qwe.Dual
