import Qwe.InducedPivot

/-! The five-name case of §12. Each word specifies every winning row.
All gaps are arbitrary signed words. The endpoint after fifteen moves
exchanges the two pairs (x,y) and (a,t), so the second lap closes
literally, including the reference signs. -/
namespace Qwe.Rauzy.Return.Induced.Two
open Signed Plus

def Script (ds : List Bool) (s t : State) : Prop :=
  Valid s → Valid t ∧ (Distinct t → Distinct s ∧
    ∃ as, Path s as t ∧ as.map Prod.fst = ds)

private def One (u v w : Row) := (names v).Nodup → Win u v w

variable {u v w : Row} {s t z : State} {ds es : List Bool}

private theorem One.top (m : One u v w) : Script [false] (u,v) (u,w) := by
  intro h
  have a := m (h.2.nodup h.1)
  exact ⟨⟨h.1,h.2.trans a.order⟩,fun d =>
    ⟨start_diff a,[(false,event _ false)],.cons ⟨.top a d,rfl⟩ (.nil _),rfl⟩⟩

private theorem One.bottom (m : One u v w) : Script [true] (v,u) (w,u) := by
  intro h
  have a := m h.1
  exact ⟨⟨a.order.nodup h.1,a.order.symm.trans h.2⟩,fun d =>
    ⟨SwapDistinct (start_diff a),[(true,event _ true)],.cons ⟨.bottom a d,rfl⟩ (.nil _),rfl⟩⟩

private theorem oneP (x y : Cell) (xs m r : Row) (g : G) :
    One (x::xs) (y::(m ++ ⟨x.name,x.sign,g⟩::r))
      (m ++ y::⟨x.name,x.sign,g⟩::r) := by
  intro nd
  apply Win.pos
  intro eq
  apply (List.nodup_cons.mp nd).1
  exact List.mem_map.mpr ⟨⟨x.name,x.sign,g⟩,by simp,eq⟩

private theorem oneN (x y : Cell) (xs m r : Row) (g : G) :
    One (x::xs) (y::(m ++ reverseCell x g::r))
      (m ++ reverseCell x (bar y.gap)::reverseCell y g::r) := by
  intro nd
  apply Win.neg
  intro eq
  apply (List.nodup_cons.mp nd).1
  exact List.mem_map.mpr ⟨reverseCell x g,by simp,eq⟩

theorem Script.trans (p : Script ds s t) (q : Script es t z) : Script (ds ++ es) s z := by
  intro v
  obtain ⟨u,a⟩ := p v
  obtain ⟨w,b⟩ := q u
  refine ⟨w,fun d => ?_⟩
  obtain ⟨dt,f,h,rfl⟩ := b d
  obtain ⟨ds,g,k,rfl⟩ := a dt
  exact ⟨ds,_,k.append h,List.map_append⟩

theorem Script.cost (p : Script ds s t) (v : Valid s) (d : Distinct t) :
    Cost ds.length s t := by
  obtain ⟨as,h,rfl⟩ := ((p v).2 d).2
  exact (Cost.of_path h).mono (by rw [List.length_map]; exact runs_le_length _)

def outward := [true,true,false,true]
def restOut := [false,false,true,false,true,true,false,true]
def back := [false,true,false]
def lap := outward ++ restOut ++ back

def pivot (x a t y b : Key) : State :=
  ([P y (bar a.up), M a (bar x.up), M x y.up, t.U, b.U],
   [b.V, a.V, x.N, M t (bar y.down), P y t.down])

def marked (x a t y b : Key) : State :=
  ([P t a.up, M y x.up, P a t.up, M x y.up, b.U],
   [b.V, P a (bar x.down), P x y.down, P t a.down, P y t.down])

def flipped (x a t y b : Key) : State :=
  start (turnKey y x) (swapKey t a) (swapKey a t) (turnKey x y) (some b) []

set_option maxHeartbeats 1500000

theorem trace (x a t y b : Key) :
    Script outward (start x a t y (some b) []) (pivot x a t y b) ∧
    Script restOut (pivot x a t y b) (marked x a t y b) ∧
    Script back (marked x a t y b) (flipped x a t y b) := by
  have h1 := (oneN y.N x.U [b.V, a.V, x.N, t.N] [a.U, t.U] [b.U] y.up).bottom
  have h2 := (oneN y.N a.U [b.V, a.V, x.N, t.N] [t.U] [M x y.up, b.U] (bar x.up)).bottom
  have h3 := (oneN t.U y.N [P y (bar a.up), M a (bar x.up), M x y.up, b.U] [b.V, a.V, x.N] [] t.down).top
  have h4 := (oneP b.V t.U [a.V, x.N, M t (bar y.down), P y t.down] [P y (bar a.up), M a (bar x.up), M x y.up] [] b.up).bottom
  have h5 := (oneP (P y (bar a.up)) b.V [M a (bar x.up), M x y.up, t.U, b.U] [a.V, x.N, M t (bar y.down)] [] t.down).top
  have h6 := (oneP (P y (bar a.up)) a.V [M a (bar x.up), M x y.up, t.U, b.U] [x.N, M t (bar y.down), b.V] [] t.down).top
  have h7 := (oneP x.N (P y (bar a.up)) [M t (bar y.down), b.V, a.V, P y t.down] [M a (bar x.up)] [t.U, b.U] y.up).bottom
  have h8 := (oneN (M a (bar x.up)) x.N [P y (bar a.up), M x y.up, t.U, b.U] [M t (bar y.down), b.V] [P y t.down] a.down).top
  have h9 := (oneN (M t (bar y.down)) (M a (bar x.up)) [b.V, P a (bar x.down), P x a.down, P y t.down] [P y (bar a.up), M x y.up] [b.U] t.up).bottom
  have h10 := (oneN (M t (bar y.down)) (P y (bar a.up)) [b.V, P a (bar x.down), P x a.down, P y t.down] [M x y.up] [P a t.up, b.U] x.up).bottom
  have h11 := (oneN (M x y.up) (M t (bar y.down)) [P t a.up, M y x.up, P a t.up, b.U] [b.V, P a (bar x.down)] [P y t.down] a.down).top
  have h12 := (oneP b.V (M x y.up) [P a (bar x.down), P x y.down, P t a.down, P y t.down] [P t a.up, M y x.up, P a t.up] [] b.up).bottom
  have h13 := (oneP (P t a.up) b.V [M y x.up, P a t.up, M x y.up, b.U] [P a (bar x.down), P x y.down] [P y t.down] a.down).top
  have h14 := (oneP (P a (bar x.down)) (P t a.up) [P x y.down, b.V, P t a.down, P y t.down] [M y x.up] [M x y.up, b.U] t.up).bottom
  have h15 := (oneN (M y x.up) (P a (bar x.down)) [P t a.up, P a t.up, M x y.up, b.U] [P x y.down, b.V, P t a.down] [] t.down).top
  simp only [reverseCell,P,M,Key.U,Key.V,Key.N,List.cons_append,List.nil_append,
    Bool.not_not,bar_bar] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  refine ⟨((h1.trans h2).trans h3).trans h4,
    ((((((h5.trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12,?_⟩
  simpa [flipped,start,marked,back,body,endV,D,rest,turnKey,swapKey,Key.U,Key.V,Key.N,P,M]
    using (h13.trans h14).trans h15

theorem twice (x a t y b : Key) :
    Script outward (start x a t y (some b) []) (pivot x a t y b) ∧
    Script (restOut ++ back ++ lap) (pivot x a t y b) (start x a t y (some b) []) := by
  obtain ⟨p,q,u⟩ := trace x a t y b
  obtain ⟨f,g,h⟩ := trace (turnKey y x) (swapKey t a) (swapKey a t) (turnKey x y) b
  have eq : flipped (turnKey y x) (swapKey t a) (swapKey a t) (turnKey x y) b =
      start x a t y (some b) [] := by simp [flipped,turnKey,swapKey]
  rw [eq] at h
  exact ⟨p,(q.trans u).trans ((f.trans g).trans h)⟩

theorem visible (x a t y b : Key) (v : Valid (pivot x a t y b)) :
    VisibleP (pivot x a t y b) := by
  apply visible_aux y a t b (bar a.up) (bar x.up) (bar y.down) t.down _ _ v
  · exact .cons_cons _ (.cons _ (.refl _))
  · exact .cons_cons _ (.cons _ (.refl _))

theorem solution (x a t y b : Key) (v : Valid (start x a t y (some b) [])) :
    let s := start x a t y (some b) []
    ∃ z, VisibleP z ∧ Cost (6*s.1.length) s z ∧ Cost (6*s.1.length) z s := by
  have d : Distinct (start x a t y (some b) []) := by
    refine ⟨_,_,_,_,rfl,rfl,?_⟩
    intro eq
    apply (List.nodup_cons.mp v.1).1
    change x.n = y.n at eq
    simp [Key.U,eq]
  obtain ⟨p,q⟩ := twice x a t y b
  have w := (p v).1
  have dz := ((q w).2 d).1
  exact ⟨_,visible _ _ _ _ _ w,(p.cost v dz).mono (by change _ ≤ 6*5; decide),
    (q.cost w d).mono (by change _ ≤ 6*5; decide)⟩

end Qwe.Rauzy.Return.Induced.Two
