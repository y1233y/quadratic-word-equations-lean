import Qwe.InducedFinish

namespace Qwe.Rauzy.Return.Induced
open Signed

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

theorem pairsSnoc {motive : Pairs → Prop} (ps : Pairs)
    (nil : motive []) (snoc : ∀ (b c : Key) (l : Pairs), motive l → motive (l++[(b,c)])) :
    motive ps := by
  suffices ∀ xs : Pairs, motive xs.reverse by simpa using this ps.reverse
  intro xs
  induction xs with
  | nil => exact nil
  | cons a xs ih =>
    rw [List.reverse_cons]
    exact snoc _ _ _ ih

def mid (h : Key) (ps : Pairs) (a : Key) : Row := match ps with
  | [] => [a.V,h.V]
  | (b,c)::rs => b.V :: h.V :: mid c rs a

theorem mid_snoc (h a b c : Key) (ps : Pairs) :
    mid h (ps ++ [(b,c)]) a = mid h ps b ++ [a.V,c.V] := by
  induction ps generalizing h with
  | nil => rfl
  | cons bc ps ih => simp [mid,ih]

theorem D_snoc (b c : Key) (ps : Pairs) : D (ps ++ [(b,c)]) = D ps ++ [c.U,b.U] := by
  induction ps <;> simp [D, *]

theorem body_snoc (x h a c : Key) (o : Option Key) (ps : Pairs) :
    body x h o (ps ++ [(a,c)]) = mid h ps a ++ endV x c o := by
  induction ps generalizing h with
  | nil => rfl
  | cons bc ps ih => simp [body,mid,ih]

def leave (a h t : Key) (u : Cell) (g : G) (ps : Pairs) (v r s : Row) : State :=
  (U (C ps).reverse ++ h.U :: u :: t.U :: (U (B ps) ++ r),
   a.V :: (V (B ps).reverse ++ P t g :: (v ++ h.V :: (V (C ps) ++ s))))

def arrive (a h t : Key) (u : Cell) (g : G) (ps : Pairs) (v r s : Row) : State :=
  (u :: h.U :: t.U :: (D ps ++ r), P t g :: (v ++ mid h ps a ++ s))

theorem back (a h t : Key) (u : Cell) (g : G) (ps : Pairs) (v r s : Row) :
    Run (2*ps.length+2) (leave a h t u g ps v r s) (arrive a h t u g ps v r s) := by
  induction ps using pairsSnoc generalizing a r s with
  | nil =>
    have h1 := (spin h.U (u::t.U::r) [a.V] (P t g :: v) s h.down).top
    have h2 := (spin (P t g) (v ++ a.V::h.V::s) [h.U] [u] r t.up).bottom
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2
    simpa [leave,arrive,U,V,B,C,P,Key.U,Key.V,D,mid] using h1.trans h2
  | snoc b c ps ih =>
    let A := U (C ps).reverse ++ h.U :: u :: t.U :: U (B ps)
    let W := V (B ps).reverse ++ P t g :: (v ++ h.V :: V (C ps))
    have h1 := (spin c.U (A ++ b.U::r) [a.V] (b.V::W) s c.down).top
    have h2 := (spin b.V (W ++ a.V::c.V::s) [c.U] A r b.up).bottom
    have q := ih b (c.U::b.U::r) (a.V::c.V::s)
    simp only [leave,arrive,A,W,List.append_assoc,List.cons_append,List.nil_append] at h1 h2 q
    simpa [leave,arrive,U,V,B,C,Key.U,Key.V,D_snoc,mid_snoc,Nat.mul_add,List.append_assoc,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using (h1.trans h2).trans q


def swapKey (x y : Key) : Key := ⟨x.n,x.sign,y.up,y.down⟩
def turnKey (x y : Key) : Key := ⟨x.n,!x.sign,y.up,y.down⟩

def revStart (x a t y b c : Key) (o : Option Key) (ps : Pairs) :=
  start (turnKey y x) (swapKey b a) t (turnKey x y) o (ps ++ [(swapKey a b,c)])

theorem odd_finish (x a t y b c : Key) (ps : Pairs) :
    Run (2*ps.length+7)
      (unrolled x a t y b c (xf x y) (C ps) (B ps))
      (revStart x a t y b c none ps) := by
  let A := swapKey a b
  let H := swapKey b a
  let Q := M y x.up
  let Z := (xf x y).U
  let U1 := U (C ps).reverse ++ H.U :: Q :: t.U :: U (B ps)
  let V1 := A.V :: (V (B ps).reverse ++ [P t (bar c.down)])
  let V2 := V (C ps) ++ [P y t.down]
  let Y := [M c (bar x.down),P x y.down]
  let W := V (B ps).reverse ++ P t (bar c.down) :: (Y ++ H.V::V2)
  let R := H.U::t.U::(D ps ++ [c.U,A.U,Z])
  let S := P x y.down :: mid H ps A
  have h1 := (minus c.U (M b (bar y.down)) (U1 ++ [A.U,Z]) (x.N::V1) V2 a.down).top
  have h2 := (minus c.U x.N (U1 ++ [A.U,Z]) V1 (H.V::V2) y.down).top
  have h3 := (spin A.V W [c.U] U1 [Z] b.up).bottom
  have h4 := back A H t Q (bar c.down) ps Y [c.U,A.U,Z] [P y t.down]
  have h5 := (minus Q (P t (bar c.down)) R (M c (bar x.down)::S) [] t.down).top
  have h6 := (minus Q (M c (bar x.down)) R S [t.N] c.down).top
  simp only [leave,arrive,U1,V1,V2,W,R,S,Y,A,H,Q,Z,swapKey,xf,reverseCell,P,M,
    Key.U,Key.V,Key.N,Bool.not_not,bar_bar,List.append_assoc,List.cons_append,List.nil_append]
    at h1 h2 h3 h4 h5 h6
  refine Run.mono (k := 1+1+1+(2*ps.length+2)+1+1) ?_ (by omega)
  simpa [revStart,start,turnKey,swapKey,unrolled,D_snoc,body_snoc,rest,endV,xf,
    P,M,Key.U,Key.V,Key.N,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)


theorem even_finish (x a t y b c w : Key) (ps : Pairs) :
    Run (2*ps.length+7)
      (unrolled x a t y b (xf x y) w (C ps ++ [c]) (B ps))
      (revStart x a t y b c (some w) ps) := by
  let A := swapKey a b
  let H := swapKey b a
  let Q := M y x.up
  let Z := (xf x y).U
  let U1 := U (C ps).reverse ++ H.U :: Q :: t.U :: U (B ps)
  let V1 := A.V :: (V (B ps).reverse ++ [P t (bar x.down)])
  let V2 := V (C ps) ++ [c.V,P y t.down]
  let Y := [P x y.down]
  let W := V (B ps).reverse ++ P t (bar x.down) :: (Y ++ H.V::V (C ps))
  let R := H.U::t.U::(D ps ++ [c.U,A.U,Z,w.U])
  let S := P x y.down :: (mid H ps A ++ [w.V,c.V])
  have h1 := (minus Z (M b (bar y.down)) (c.U::(U1 ++ [A.U,w.U])) (w.V::V1) V2 a.down).top
  have h2 := (spin w.V (A.V::(W ++ [c.V,P y t.down])) [Z] (c.U::(U1 ++ [A.U])) [] w.up).bottom
  have h3 := (spin c.U (U1 ++ [A.U,Z,w.U]) [w.V] (A.V::W) [P y t.down] c.down).top
  have h4 := (spin A.V (W ++ [w.V,c.V,P y t.down]) [c.U] U1 [Z,w.U] b.up).bottom
  have h5 := back A H t Q (bar x.down) ps Y [c.U,A.U,Z,w.U] [w.V,c.V,P y t.down]
  have h6 := (minus Q (P t (bar x.down)) R S [] t.down).top
  simp only [leave,arrive,U1,V1,V2,W,R,S,Y,A,H,Q,Z,swapKey,xf,reverseCell,P,M,
    Key.U,Key.V,Bool.not_not,bar_bar,List.append_assoc,List.cons_append,List.nil_append]
    at h1 h2 h3 h4 h5 h6
  refine Run.mono (k := 1+1+1+1+(2*ps.length+2)+1) ?_ (by omega)
  simpa [revStart,start,turnKey,swapKey,unrolled,D_snoc,body_snoc,rest,endV,xf,
    P,M,Key.U,Key.V,Key.N,U,V,List.append_assoc] using
    (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)

theorem after_pivot (x a t y b c : Key) (o : Option Key) (ps : Pairs) :
    Run (2*ps.length+14) (pivot x a t y b c o ps) (revStart x a t y b c o ps) := by
  have h := center_unrolled x a t y b (dg x y c o) (zg x y o) (lg c ps o) (B ps)
  refine Run.mono (k := 7+(2*ps.length+7)) (h.trans ?_) (by omega)
  cases o
  · exact odd_finish x a t y b c ps
  · exact even_finish x a t y b c _ ps

end Qwe.Rauzy.Return.Induced
