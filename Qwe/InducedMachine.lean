import Qwe.InducedRun

namespace Qwe.Rauzy.Return.Induced
open Signed

def P (x : Key) (g : G) : Cell := ⟨x.n,x.sign,g⟩
def M (x : Key) (g : G) : Cell := ⟨x.n,!x.sign,g⟩
def U (l : List Key) := l.map Key.U
def V (l : List Key) := l.map Key.V
def B (ps : Pairs) := ps.map Prod.fst
def C (ps : Pairs) := ps.map Prod.snd

def along (f : Key → G) (x : Key) : List Key → Key → Row
  | [],t => [M x (bar (f t))]
  | b::l,t => M x (bar (f b))::along f b l t

theorem snoc (f : Key → G) (x b t : Key) (l : List Key) :
    along f x (l++[b]) t = along f x l b ++ [M b (bar (f t))] := by
  induction l generalizing x <;> simp [along, *]

def us (x a t y : Key) (o : Option Key) (ps : Pairs) :=
  P y (bar a.up) :: (along Key.up a (B ps).reverse t ++
    M t (bar x.up)::M x y.up::rest o)

def vs (t b y : Key) (ps : Pairs) :=
  along Key.down t (B ps) b ++ M b (bar y.down)::[P y t.down]

def phase (x a t y b c : Key) (o : Option Key) (ps rs : Pairs) : State :=
  (c.U::(U (C ps).reverse ++ b.U::(D rs ++ us x a t y o ps)),
   a.V::(V (C ps) ++ body x c o rs ++ vs t b y ps))

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

theorem begin_phase (x a t y b c : Key) (o : Option Key) (rs : Pairs) :
    Run 5 (start x a t y o ((b,c)::rs)) (phase x a t y b c o [] rs) := by
  let A := D rs
  let W := body x c o rs
  let R := rest o
  let Bot := b.V::a.V::(W ++ [t.N])
  let U1 := a.U::t.U::(c.U::b.U::A)
  let U2 := t.U::(c.U::b.U::A)
  let U3 := c.U::b.U::(A ++ P y (bar a.up)::M a (bar x.up)::M x y.up::R)
  let V1 := b.V::a.V::W
  let V2 := a.V::W
  let V3 := W ++ M t (bar b.down)::M b (bar y.down)::P y t.down::[]
  have h1 := (minus y.N x.U Bot U1 R y.up).bottom
  have h2 := (minus y.N a.U Bot U2 (M x y.up::R) (bar x.up)).bottom
  have h3 := (minus t.U y.N U3 V1 [] t.down).top
  have h4 := (minus t.U b.V U3 V2 [P y t.down] (bar y.down)).top
  have h5 := (minus a.V t.U V3 (c.U::b.U::(A ++ [P y (bar a.up)]))
    (M x y.up::R) (bar x.up)).bottom
  simp only [reverseCell,M,P,Key.U,Key.N,Key.V,Bool.not_not,U1,U2,U3,V1,V2,V3,Bot,
    List.cons_append,List.append_assoc,List.nil_append] at h1 h2 h3 h4 h5
  simpa [start,phase,us,vs,U,V,C,B,along,D,body,A,W,R,Key.U,Key.V,Key.N,P,M] using
    ((((h1.trans h2).trans h3).trans h4).trans h5)

theorem advance (x a t y b c d e : Key) (o : Option Key) (ps rs : Pairs) :
    Run 4 (phase x a t y b c o ps ((d,e)::rs))
          (phase x a t y d e o (ps++[(b,c)]) rs) := by
  let A := U (C ps).reverse
  let W := V (C ps)
  let G := D rs ++ us x a t y o ps
  let H := body x e o rs ++ vs t b y ps
  let U1 := A ++ b.U::e.U::d.U::G
  let V1 := a.V::(W ++ c.V::H)
  let U2 := e.U::c.U::(A ++ d.U::G)
  let V2 := body x e o rs ++ along Key.down t (B ps) b
  let R := along Key.up a (B ps).reverse t ++ M t (bar x.up)::M x y.up::rest o
  let V3 := W ++ c.V::(body x e o rs ++ vs t d y (ps++[(b,c)]))
  have h1 := (spin c.U U1 (a.V::W) [d.V] H c.down).top
  have h2 := (spin d.V V1 (c.U::A) [b.U,e.U] G d.up).bottom
  have h3 := (minus b.U d.V U2 (a.V::(W ++ c.V::V2)) [P y t.down] (bar y.down)).top
  have aux : ∃ g R', R = M a g :: R' ∧
      along Key.up b (B ps).reverse t ++ M t (bar x.up)::M x y.up::rest o = M b g :: R' := by
    unfold R
    cases (B ps).reverse <;> exact ⟨_,_,rfl,rfl⟩
  obtain ⟨g,R',hr,hb⟩ := aux
  have h4 := (minus a.V b.U V3
    (e.U::c.U::(A ++ d.U::(D rs ++ [P y (bar a.up)]))) R' g).bottom
  unfold R at hr
  simp only [U1,V1,U2,V2,V3,H,G,us,vs,B,List.map_append,List.map_cons,List.map_nil,
    snoc,List.cons_append,List.append_assoc,List.nil_append] at h1 h2 h3 h4
  simp only [B,M] at hr hb
  simp only [hr,reverseCell,M,P,Key.U,Key.V] at h1 h2 h3 h4
  simpa only [phase,A,W,U,V,C,B,D,body,us,vs,List.map_append,List.map_cons,List.map_nil,
    List.reverse_append,List.reverse_cons,List.reverse_nil,along,snoc,
    List.cons_append,List.append_assoc,List.nil_append,hr,hb,M,P,Key.U,Key.N,Key.V] using
    (((h1.trans h2).trans h3).trans h4)

end Qwe.Rauzy.Return.Induced
