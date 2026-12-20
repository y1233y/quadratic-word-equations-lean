import Qwe.CheckpointRows

/-!
# From one checkpoint to the next (§5.2)

There is exactly one ordinary Rauzy move between successive checkpoints.
The proof uses the full signed words in the gaps, with no restrictions on
the signs of external variables or on empty gaps.
-/
namespace Qwe.Signed
namespace Cross

open Rauzy (pack names)

variable {e f : Eqn} {s t : Rauzy.State} {sys : Sys}

private theorem repAfter (run : Chunk e f) (src : Rep e s) (dst : Ready f)
    (valid : Rauzy.Valid t) (l : names s.1 = names t.1)
    (r : (names s.2).Perm (names t.2)) (eq : f = (pack t.1,pack t.2)) :
    Rep f t := by
  subst f
  obtain ⟨a,b⟩ := chunkOrder run
  have len₁ := a.length_eq.symm
  have len₂ := b.length_eq.symm
  rw [src.left,l] at len₁
  rw [src.right,r.length_eq] at len₂
  have nt (u : Rauzy.Row) : (names u).length = u.length := List.length_map _
  rw [nt] at len₁ len₂
  have inside := active t valid
  exact ⟨valid,distinct t dst,by simp only [Rauzy.unpack,List.append_nil],
    ((complete _ _ inside).2 len₁).1,
    ((complete _ _ (fun i h => inside i (valid.2.mem_iff.mpr h))).2 len₂).1⟩

private theorem no_mate (src : Rep e s) {y : Rauzy.Cell} (my : y ∈ s.2) :
    Gap e.1 y.gap := by
  have eq := src.unpack
  simp only [Rauzy.unpack,List.append_nil] at eq
  subst e
  have length : (order (pack s.1,pack s.2) (pack s.2)).length = s.2.length := by
    have h := src.right
    change order _ (pack s.2) = _ at h
    rw [h]; exact List.length_map _
  have empty := ((complete (pack s.1,pack s.2) s.2
    (fun i h => active s src.valid i (src.valid.2.mem_iff.mpr h))).2 length).2 y my
  intro a ma i ai
  have positive (u : Row) (m : a ∈ u) : 0 < count i u := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact (zero_iff_free _ _).mp zero a m ai
  have m : a ∈ pack s.2 :=
    List.mem_flatMap.mpr ⟨y,my,List.mem_cons_of_mem _ ma⟩
  by_cases yes : 0 < count i (pack s.1)
  · have hit : i ∈ order (pack s.1,pack s.2) y.gap :=
      mem_order.mpr ⟨decide_eq_true ⟨yes,positive _ m⟩,positive _ ma⟩
    rw [empty] at hit
    contradiction
  · exact Nat.eq_zero_of_not_pos yes

private theorem insertCell (x y : Rauzy.Cell) (u p v : Rauzy.Row) (d : Bool) (g : Row)
    (ne : x.name ≠ y.name) :
    ∃ w : Rauzy.Row,
      Rauzy.Win (x::u) (y :: (p ++ ⟨x.name,d,g⟩::v)) w ∧
      pack w = insert x.name x.sign d ((.var y.name,y.sign)::y.gap) (pack p) (g ++ pack v) := by
  by_cases eq : x.sign = d
  · subst d
    refine ⟨_,.pos ne,?_⟩
    simp [insert]
  · have neg : d = !x.sign := by
      cases h : x.sign <;> cases d <;> simp_all
    subst d
    refine ⟨_,.neg ne,?_⟩
    simp [insert,bar]

private theorem frontWin {u v w : Rauzy.Row}
    (valid : Rauzy.Valid (u,v)) (win : Rauzy.Win u v w) : Front (pack u,pack w) := by
  have per := valid.2.trans win.order
  cases w with
  | nil =>
    have empty : v = [] := by
      have h := win.order.length_eq
      simpa [names] using h
    subst v
    cases win
  | cons y ys =>
    exact ⟨y.name,y.sign,y.gap ++ pack ys,rfl,pack_pos (per.mem_iff.mpr List.mem_cons_self)⟩

private theorem advance {x y : Rauzy.Cell} {u p v : Rauzy.Row} {d : Bool} {g : Row}
    (ne : x.name ≠ y.name)
    (valid : Rauzy.Valid (x::u, y::(p ++ ⟨x.name,d,g⟩::v)))
    (run : Run (pack (x::u),pack (y::(p ++ ⟨x.name,d,g⟩::v))) f)
    (bal : Balanced ((pack (x::u),pack (y::(p ++ ⟨x.name,d,g⟩::v)))::sys))
    (gap : Gap (pack (x::u)) y.gap) (dst : Ready f) :
    ∃ w : Rauzy.Row, Rauzy.Win (x::u) (y::(p ++ ⟨x.name,d,g⟩::v)) w ∧
      f = (pack (x::u),pack w) := by
  obtain ⟨w,win,ins⟩ := insertCell x y u p v d g ne
  have last := frontWin valid win
  rw [ins] at last
  have n := bal.bounds x.name
  simp only [R_cons] at n
  have lim : count x.name (pack (y::(p ++ ⟨x.name,d,g⟩::v))) ≤ 1 := by omega
  have form : pack (y::(p ++ ⟨x.name,d,g⟩::v)) =
      (.var y.name,y.sign) :: (y.gap ++ pack p ++ (.var x.name,d)::(g ++ pack v)) := by
    simp
  rw [form] at run lim
  refine ⟨w,win,?_⟩
  rw [ins]
  exact consume (d := y.gap) (v := pack p) (w := g ++ pack v) run gap lim last dst

theorem top (chunk : Chunk e f) (run : Run e f) (src : Rep e s) (dst : Ready f)
    (bal : Balanced (e::sys)) :
    ∃ t, Rauzy.Win s.1 s.2 t.2 ∧ t.1 = s.1 ∧ Rep f t := by
  have eq := src.unpack
  simp only [Rauzy.unpack,List.append_nil] at eq
  subst e
  obtain ⟨i,j,a,b,hi,hj,ij⟩ := src.distinct
  rcases s with ⟨_ | ⟨x,u⟩,_ | ⟨y,r⟩⟩ <;>
    simp [Rauzy.forget,Rauzy.strip,names] at hi hj
  have ne : x.name ≠ y.name := by rw [hi.1,hj.1]; exact ij
  have inTail : x.name ∈ names r :=
    (List.mem_cons.mp (src.valid.2.mem_iff.mp List.mem_cons_self)).resolve_left ne
  obtain ⟨⟨l,d,g⟩,m,hx⟩ := List.mem_map.mp inTail
  change l = x.name at hx
  subst l
  obtain ⟨p,v,rfl⟩ := List.mem_iff_append.mp m
  obtain ⟨w,win,endEq⟩ := advance ne src.valid run bal
    (no_mate src (y := y) List.mem_cons_self) dst
  have valid : Rauzy.Valid (x::u,w) := ⟨src.valid.1,src.valid.2.trans win.order⟩
  exact ⟨(x::u,w),win,rfl,repAfter chunk src dst valid rfl win.order endEq⟩

end Cross

theorem Chunk.turn {e f : Eqn} {s : Rauzy.State} {sys : Sys}
    (run : Chunk e f) (src : Rep e s) (dst : Ready f) (bal : Balanced (e::sys)) :
    ∃ t a, Rauzy.Move s a t ∧ Rep f t := by
  rcases Cross.start run with top | bottom
  · obtain ⟨⟨u,v⟩,win,eq,rep⟩ := Cross.top run top src dst bal
    change u = s.1 at eq
    subst u
    exact ⟨(s.1,v),(false,Rauzy.event s false),⟨.top win rep.distinct,rfl⟩,rep⟩
  · obtain ⟨⟨u,v⟩,win,eq,rep⟩ := Cross.top (Cross.mirrorChunk run) bottom
      (Cross.mirrorRep src) (Cross.mirrorReady dst) (sys := flipAll sys) bal.flip
    change u = s.2 at eq
    subst u
    have out : Rep f (v,s.2) := Cross.mirrorRep rep
    exact ⟨(v,s.2),(true,Rauzy.event s true),⟨.bottom win out.distinct,rfl⟩,out⟩

end Qwe.Signed
