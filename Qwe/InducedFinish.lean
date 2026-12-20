import Qwe.PaperGapRule
import Qwe.InducedMachine

namespace Qwe.Rauzy.Return.Induced
open Signed

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

private theorem shift_along (f : Key → G) (t b : Key) (h : G) (l : List Key) :
    lastGap h (along f t l b) = f b ∧
    shifted h (along f t l b) = P t h :: l.map (fun z => P z (f z)) := by
  induction l generalizing t h with
  | nil => simp [along,shifted,lastGap,M,P,reverseCell,bar_bar]
  | cons u l ih =>
    obtain ⟨last,losers⟩ := ih u (f u)
    simp only [along,lastGap,shifted,M,bar_bar,List.map_cons]
    exact ⟨last,by simpa [P,reverseCell,M] using congrArg (List.cons (P t h)) losers⟩

theorem reverse_along (f : Key → G) (a t b : Key) (g h : G) (xs m r : Row) (l : List Key) :
    Burst (M a g :: xs) (along f t l b ++ m ++ P a h :: r)
      (m ++ P a (f b) :: (l.reverse.map (fun z => P z (f z)) ++ P t h :: r)) (along f t l b).length := by
  have ne : along f t l b ≠ [] := by cases l <;> simp [along]
  have burst := (gap_rule (M a g) xs m r h (along f t l b) ne).1
  obtain ⟨last,losers⟩ := shift_along f t b h l
  rw [last,losers,List.reverse_cons,← List.map_reverse] at burst
  simpa only [P,M,reverseCell,Bool.not_not,List.append_assoc,List.singleton_append] using burst

def xf (x y : Key) : Key := ⟨x.n,!x.sign,y.up,x.down⟩
def dg (x y c : Key) : Option Key → Key
  | none => c
  | some _ => xf x y
def zg (x y : Key) : Option Key → Key
  | none => xf x y
  | some w => w
def lg (c : Key) (ps : Pairs) : Option Key → List Key
  | none => C ps
  | some _ => C ps ++ [c]

def center (x a t y b d z : Key) (l j : List Key) : State :=
  (P y (bar a.up) :: (along Key.up a j.reverse t ++
    M t (bar x.up) :: d.U :: (U l.reverse ++ [b.U,z.U])),
   z.V :: a.V :: (V l ++ d.V :: (along Key.down t j b ++ M b (bar y.down) :: [P y t.down])))

def pivot (x a t y b c : Key) (o : Option Key) (ps : Pairs) :=
  center x a t y b (dg x y c o) (zg x y o) (lg c ps o) (B ps)

theorem to_pivot (x a t y b c : Key) (o : Option Key) (ps : Pairs) :
    Run 2 (phase x a t y b c o ps []) (pivot x a t y b c o ps) := by
  let A := U (C ps).reverse
  let W := V (C ps)
  let R := P y (bar a.up) :: (along Key.up a (B ps).reverse t ++ [M t (bar x.up)])
  let S := vs t b y ps
  let U1 := A ++ b.U::us x a t y o ps
  let Z := zg x y o
  let V1 := a.V::(W ++ c.V::(match o with | none => S | some _ => x.N::S))
  let G := match o with | none => R | some _ => R ++ [M x y.up]
  have h1 := (spin c.U U1 (a.V::W) [Z.V] (match o with | none => S | some _ => x.N::S) c.down).top
  have h2 := (spin Z.V V1 (c.U::(A ++ [b.U])) G [] Z.up).bottom
  simp only [U1,V1,List.cons_append,List.append_assoc,List.nil_append] at h1 h2
  cases o <;>
    simp only [us,rest,Z,G,R,zg,xf,Key.U,Key.V,Key.N,M,P,List.append_assoc,List.cons_append,List.nil_append] at h1 h2 <;>
    simpa [phase,pivot,center,us,vs,U,V,D,C,body,endV,rest,lg,zg,dg,xf,
    A,W,R,G,S,Z,Key.U,Key.V,Key.N,M,P,List.append_assoc] using h1.trans h2


def unrolled (x a t y b d z : Key) (l j : List Key) : State :=
  (d.U :: (U l.reverse ++ P b a.up :: M y x.up :: t.U :: (U j ++ [P a b.up,z.U])),
   M b (bar y.down) :: z.V :: P a b.down :: (V j.reverse ++
     P t (bar d.down) :: M d a.down :: (V l ++ [P y t.down])))

theorem head_along (f : Key → G) (x : Key) (l : List Key) (t : Key) (r : Row) :
    ∃ g r', along f x l t ++ r = M x g :: r' := by
  cases l <;> exact ⟨_,_,rfl⟩

theorem center_unrolled (x a t y b d z : Key) (l j : List Key) :
    Run 7 (center x a t y b d z l j) (unrolled x a t y b d z l j) := by
  let A := U l.reverse ++ [b.U,z.U]
  let W := V l ++ [P y t.down]
  let Y := P y (bar a.up)
  let T := M t (bar x.up)
  let B' := M b (bar y.down)
  let G := along Key.up a j.reverse t
  let H := along Key.down t j b
  have h1 := (spin Y (G ++ T::d.U::A) (z.V::a.V::V l) (d.V::(H ++ [B'])) [] t.down).top
  have h2 := (spin d.V (H ++ B'::z.V::a.V::W) [Y] (G ++ [T]) A d.up).bottom
  obtain ⟨g,r,hr⟩ := head_along Key.up a j.reverse t (T::Y::d.U::A)
  have h3 := (minus (M a g) d.V r (H ++ [B',z.V]) W a.down).top
  have h4 := (reverse_along Key.down a t b g (bar d.down) r [B',z.V] (M d a.down::W) j).top
  let V1 := z.V :: P a b.down :: (V j.reverse ++ P t (bar d.down) :: M d a.down :: W)
  have h5 := (reverse_along Key.up b a t (bar y.down) b.up V1
     (T::Y::d.U::U l.reverse) [z.U] j.reverse).bottom
  let Q := d.U::U l.reverse
  let R := U j ++ [P a b.up,z.U]
  have h6 := (minus B' T V1 (Y::Q) R t.up).bottom
  have h7 := (minus B' Y V1 Q (t.U::R) x.up).bottom
  simp only [G,H,V1,Q,A,R,T,Y,B',U,V,List.reverse_reverse,List.cons_append,
    List.append_assoc,List.nil_append] at h1 h2 h3 h4 h5 h6 h7 hr
  simp only [M,P,Key.U] at hr
  simp only [hr,reverseCell,M,P,Key.U,Key.V,Bool.not_not,bar_bar] at h1 h2 h3 h4 h5 h6 h7
  simpa [center,unrolled,W,U,V,P,M,Key.U,Key.V] using
    ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)

end Qwe.Rauzy.Return.Induced
