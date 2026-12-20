import Qwe.NearMove
import Qwe.NearComponents
import Qwe.AssemblyLoops

/-! Traversal of a component with one marked endpoint.
Only the selected endpoint is prescribed during the traversal. -/
namespace Qwe.Rauzy.Near
open Assembly Diagram Marked
variable {F : Frame} {s : State} {m : Place} {u : Row} {x y z : Point} {b : Bool}
    {i j : Nat}

private def Travel (F : Frame) (b : Bool) (k : Nat) (x y : Point) :=
  ∀ {s : State} {m : Place} {u : Row}, Proper s → blank s = normal true u →
    (∀ a ∈ u, a.sign = false) → Displays F m s → pin m b = x →
    ∃ t n l, Proper t ∧ blank t = normal true l ∧ (∀ a ∈ l, a.sign = false) ∧
      Displays F n t ∧ pin n b = y ∧ Cost k s t ∧ Cost k t s

private theorem Travel.add (f : Travel F b i x y) (g : Travel F b j y z) :
    Travel F b (i+j) x z := by
  intro s m u v h pos d e
  obtain ⟨_,_,_,v',h',pos',d',e',a,c⟩ := f v h pos d e
  obtain ⟨_,_,_,vt,ht,pt,dt,et,p,q⟩ := g v' h' pos' d' e'
  exact ⟨_,_,_,vt,ht,pt,dt,et,a.trans p,(q.trans c).mono (by omega)⟩

private theorem Travel.grow (le : i ≤ j) (f : Travel F b i x y) : Travel F b j x y := by
  intro s m u v h pos d e
  obtain ⟨_,_,_,v',h',pos',d',e',a,c⟩ := f v h pos d e
  exact ⟨_,_,_,v',h',pos',d',e',a.mono le,c.mono le⟩

private def Journey (F : Frame) (b : Bool) (x y : Point) :=
  x = y ∨ x ∈ F.points ∧ y ∈ F.points ∧
    ∃ l, l ⊆ F.points ∧ Hops (Travel F b 24) x l y

private theorem Journey.chain (f : Journey F b x y) (g : Journey F b y z) :
    Journey F b x z := by
  rcases f with rfl|⟨a,c,l,sl,h⟩
  · exact g
  rcases g with rfl|⟨c',k,u,su,q⟩
  · exact .inr ⟨a,c,l,sl,h⟩
  refine .inr ⟨a,k,l ++ y :: u,List.append_subset.mpr ⟨sl,List.cons_subset.mpr ⟨c,su⟩⟩,?_⟩
  clear a sl c c'
  induction h with
  | done step => exact .via step q
  | via step _ ih => exact .via step (ih q)

private theorem edge (move : Mobile F) {j : Bool}
    (p : Perfect F.points (endpoints (F.row j))) (e : (x,y) ∈ endpoints (F.row j)) :
    Journey F b x y := by
  have a : x ∈ F.points := p.support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) e)
  have c : y ∈ F.points := p.support.mem_iff.mp
    (List.mem_map_of_mem (f := Prod.fst) (p.paired e).2)
  refine .inr ⟨a,c,[],List.nil_subset _,.done ?_⟩
  intro s m u v h pos d eq
  rw [←p.get e,←eq]
  exact move v h pos d b j

private theorem traverse (move : Mobile F) (r : Regular F) (d : Displays F m s)
    (link : Connected F x y) : Journey F b x y ∧ Journey F b y x := by
  induction link with
  | self => exact ⟨.inl rfl,.inl rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ u v => exact ⟨u.1.chain v.1,v.2.chain u.2⟩
  | @edge x y w e =>
    have hit : ∃ j, (x,y) ∈ endpoints (F.row j) := by
      rcases List.mem_append.mp e with a | a
      · exact ⟨false,List.mem_map_of_mem (f := fun t : Arc => (t.1,t.2.1)) a⟩
      · exact ⟨true,List.mem_map_of_mem (f := fun t : Arc => (t.1,t.2.1)) a⟩
    obtain ⟨j,h⟩ := hit
    have p := d.gap_perfect r j
    exact ⟨edge move p h,edge move p (p.paired h).2⟩

/-- Trim the start too if it occurs among the intermediate vertices.
This retains the terminal point in the distinctness assertion. -/
private theorem start_at {R : Point → Point → Prop} {l : List Point}
    (walk : Hops R x l z) (hit : y ∈ l) (nd : (l ++ [z]).Nodup) :
    ∃ u, u ⊆ l ∧ (y :: (u ++ [z])).Nodup ∧ Hops R y u z := by
  induction walk with
  | done => cases hit
  | @via a c w u step rest ih =>
    rcases List.mem_cons.mp hit with rfl|m
    · exact ⟨u,fun _ e => List.mem_cons_of_mem _ e,nd,rest⟩
    obtain ⟨v,sub,no,keep⟩ := ih m (List.nodup_cons.mp nd).2
    exact ⟨_,fun _ e => List.mem_cons_of_mem _ (sub e),no,keep⟩

private theorem simple {R : Point → Point → Prop} {l : List Point}
    (walk : Hops R x l z) (ne : x ≠ z) :
    ∃ u, u ⊆ l ∧ (x :: (u ++ [z])).Nodup ∧ Hops R x u z := by
  induction walk with
  | done step => exact ⟨[],List.nil_subset _,by simp [ne],.done step⟩
  | @via a c w u step rest ih =>
    by_cases endp : c = w
    · subst c; exact ⟨[],List.nil_subset _,by simp [ne],.done step⟩
    obtain ⟨v,sub,nd,keep⟩ := ih endp
    have small := List.cons_subset_cons c sub
    have path := Hops.via step keep
    by_cases hit : a ∈ c :: v
    · obtain ⟨l,s,n,t⟩ := start_at path hit nd
      exact ⟨l,s.trans small,n,t⟩
    refine ⟨_,small,List.nodup_cons.mpr ⟨?_,nd⟩,path⟩
    rw [List.mem_append]
    exact fun h => h.elim hit (fun m => ne (List.mem_singleton.mp m))

/-- At most 2k-1 edges on a frame of 2k points. -/
def fare (F : Frame) := (F.points.length - 1)*24


/-- Move one specified point along its own alternating cycle. In
the revised manuscript this is always the common start (b = false). -/
theorem navigate_along (move : Mobile F) (r : Regular F) (v : Proper s)
    (h : blank s = normal true u) (pos : ∀ a ∈ u, a.sign = false) (d : Displays F m s)
    (path : Connected F (pin m b) x) :
    ∃ t n l, Proper t ∧ blank t = normal true l ∧ (∀ a ∈ l, a.sign = false) ∧
      Displays F n t ∧ pin n b = x ∧ Cost (fare F) s t ∧ Cost (fare F) t s := by
  by_cases e : pin m b = x
  · have self := (Equivalent.refl s).cost.mono (Nat.zero_le (fare F))
    exact ⟨s,m,u,v,h,pos,d,e,self,self⟩
  obtain ⟨first,last,l,sub,p⟩ := (traverse (b := b) move r d path).1.resolve_left e
  obtain ⟨u,small,nd,walk⟩ := simple p e
  have len := nd.length_le_of_subset (List.cons_subset.mpr ⟨first,
    List.append_subset.mpr ⟨small.trans sub,List.cons_subset.mpr ⟨last,List.nil_subset _⟩⟩⟩)
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  have trip : Travel F b (fare F) (pin m b) x :=
    Travel.grow (Nat.mul_le_mul_right 24 (by omega : u.length + 1 ≤ F.points.length - 1))
      (walk.join (R := Travel F b) Travel.add)
  obtain ⟨_,_,_,vt,ht,pt,dt,et,f,g⟩ := trip v h pos d rfl
  exact ⟨_,_,_,vt,ht,pt,dt,et,f,g⟩

theorem navigate (move : Mobile F) (r : Regular F) (v : Proper s)
    (h : blank s = normal true u) (pos : ∀ a ∈ u, a.sign = false) (d : Displays F m s)
    (mem : x ∈ F.points) (out : ¬Connected F F.root x) :
    ∃ t n l, Proper t ∧ blank t = normal true l ∧ (∀ a ∈ l, a.sign = false) ∧
      Displays F n t ∧ (∃ b, pin n b = x) ∧ Cost (fare F) s t ∧ Cost (fare F) t s := by
  obtain ⟨b,path⟩ := covers d h mem out
  obtain ⟨t,n,l,vt,ht,pt,dt,et,f,g⟩ := navigate_along move r v h pos d path
  exact ⟨t,n,l,vt,ht,pt,dt,⟨b,et⟩,f,g⟩

end Qwe.Rauzy.Near
