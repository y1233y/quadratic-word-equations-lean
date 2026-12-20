import Qwe.NearPivotTags

namespace Qwe.Rauzy.Near.Pivot
open Collect

/-- The two central blocks have arbitrary lengths. Each side keeps
its own actual gap words, also when the order of the blocks changes. -/
structure Words where
  a : Signed.Row
  b : Signed.Row
  c : Signed.Row
  d : Signed.Row
  e : Signed.Row
  f : Signed.Row
  g : Signed.Row
  h : Signed.Row
  j : Signed.Row
  k : Signed.Row
  u : Row
  v : Row

variable {s : State} {w : Words} {u : Row}

def Words.slots (w : Words) : Slots :=
  ⟨⟨w.a,[]⟩,⟨w.b,[]⟩,⟨w.c,w.u⟩,⟨w.d,[]⟩,⟨w.e,[]⟩,⟨w.f,[]⟩,⟨w.g,[]⟩,⟨w.h,w.v⟩,
    ⟨w.j,[]⟩,⟨w.k,[]⟩⟩

def Words.input (w : Words) : State :=
  (⟨0,false,w.a⟩ :: ⟨1,false,w.b⟩ :: ⟨2,false,w.c⟩ :: (w.u ++ [⟨3,false,w.d⟩,⟨4,false,w.e⟩]),
   ⟨4,false,w.f⟩ :: ⟨1,false,w.g⟩ :: ⟨2,true,w.h⟩ :: (w.v ++ [⟨3,true,w.j⟩,⟨0,false,w.k⟩]))

def Words.outR (w : Words) : State :=
  (⟨0,false,w.a⟩ :: ⟨1,false,Signed.bar w.b⟩ :: ⟨2,false,w.d⟩ :: ⟨3,false,w.c⟩ ::
     (w.u ++ [⟨4,false,w.e⟩]),
   ⟨4,false,w.f⟩ :: ⟨1,false,w.h⟩ :: (w.v ++
     [⟨2,true,w.g⟩,⟨3,true,Signed.bar w.j⟩,⟨0,false,w.k⟩]))

def Words.outL (w : Words) : State :=
  (⟨0,false,w.a⟩ :: ⟨1,false,w.c⟩ :: (w.u ++
      [⟨2,false,w.b⟩,⟨3,false,Signed.bar w.d⟩,⟨4,false,w.e⟩]),
   ⟨4,false,w.f⟩ :: ⟨1,false,Signed.bar w.g⟩ :: ⟨2,true,w.j⟩ :: ⟨3,true,w.h⟩ ::
      (w.v ++ [⟨0,false,w.k⟩]))

theorem expand_i (w : Words) : expandState w.slots.labels middle = w.input := by
  simp only [expandState,middle,expandRow_cons,show expandRow w.slots.labels [] = [] from rfl,List.append_nil]
  rfl

theorem expand_r (w : Words) : expandState w.slots.labels right = w.outR := by
  simp only [expandState,right,expandRow_cons,show expandRow w.slots.labels [] = [] from rfl,List.append_nil]
  rfl

theorem expand_l (w : Words) : expandState w.slots.labels left = w.outL := by
  simp only [expandState,left,expandRow_cons,show expandRow w.slots.labels [] = [] from rfl,List.append_nil]
  rfl

theorem validR (v : Valid w.input) : Valid w.outR := by
  have up : (names w.input.1).Perm (names w.outR.1) := by
    simp only [Words.input,Words.outR,names,List.map_cons,List.map_append,List.map_nil]
    exact .cons _ (.cons _ (.cons _ List.perm_middle))
  have dn : (names w.input.2).Perm (names w.outR.2) := by
    simp only [Words.input,Words.outR,names,List.map_cons,List.map_append,List.map_nil]
    exact .cons _ (.cons _ List.perm_middle.symm)
  exact ⟨up.nodup v.1,up.symm.trans (v.2.trans dn)⟩

theorem validL (v : Valid w.input) : Valid w.outL := by
  have up : (names w.input.1).Perm (names w.outL.1) := by
    simp only [Words.input,Words.outL,names,List.map_cons,List.map_append,List.map_nil]
    exact .cons _ (.cons _ List.perm_middle.symm)
  have dn : (names w.input.2).Perm (names w.outL.2) := by
    simp only [Words.input,Words.outL,names,List.map_cons,List.map_append,List.map_nil]
    exact .cons _ (.cons _ (.cons _ List.perm_middle))
  exact ⟨up.nodup v.1,up.symm.trans (v.2.trans dn)⟩

theorem stepsR (v : Valid w.input) : Cost 8 w.input w.outR ∧ Cost 8 w.outR w.input := by
  have a : Valid middle := by unfold Valid; decide
  have b : Valid right := by unfold Valid; decide
  have p := validR v
  rw [←expand_i] at v ⊢
  rw [←expand_r] at p ⊢
  exact ⟨go_right.1.expand a v p,go_right.2.expand b p v⟩

theorem stepsL (v : Valid w.input) : Cost 8 w.input w.outL ∧ Cost 8 w.outL w.input := by
  have a : Valid middle := by unfold Valid; decide
  have b : Valid left := by unfold Valid; decide
  have p := validL v
  rw [←expand_i] at v ⊢
  rw [←expand_l] at p ⊢
  exact ⟨go_left.1.expand a v p,go_left.2.expand b p v⟩


private theorem pull {x : Nat} {b : Bool} {l r : Row}
    (h : l.map blankCell = ⟨x,b,[]⟩ :: r) :
    ∃ t g, l = ⟨x,b,g⟩ :: t ∧ t.map blankCell = r := by
  obtain ⟨⟨y,c,g⟩,t,rfl,e,j⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨rfl,rfl,_⟩ := Cell.mk.inj e
  exact ⟨t,g,rfl,j⟩

private theorem read_row {x i j k : Nat} {p q : Bool} {l r : Row}
    (h : l.map blankCell = ⟨x,false,[]⟩ :: ⟨1,false,[]⟩ :: ⟨i,p,[]⟩ ::
        (r ++ [⟨j,q,[]⟩,⟨k,false,[]⟩])) :
    ∃ a b c d e u, l = ⟨x,false,a⟩ :: ⟨1,false,b⟩ :: ⟨i,p,c⟩ ::
      (u ++ [⟨j,q,d⟩,⟨k,false,e⟩]) ∧ u.map blankCell = r := by
  obtain ⟨t,a,rfl,h₁⟩ := pull h
  obtain ⟨v,b,rfl,h₂⟩ := pull h₁
  obtain ⟨w,c,rfl,h₃⟩ := pull h₂
  obtain ⟨u,z,rfl,l,h₄⟩ := List.map_eq_append_iff.mp h₃
  obtain ⟨z₁,d,rfl,h₅⟩ := pull h₄
  obtain ⟨z₂,e,rfl,h₆⟩ := pull h₅
  obtain rfl := List.map_eq_nil_iff.mp h₆
  exact ⟨_,_,_,_,_,_,rfl,l⟩

theorem read (e : blank s = normal true u) :
    ∃ w : Words, s = w.input ∧ w.u.map blankCell = u ∧ w.v.map blankCell = u.reverse := by
  obtain ⟨a,b,c,d,f,l,top,up⟩ := read_row (x := 0) (i := 2) (j := 3) (k := 4) (p := false)
    (q := false) (r := u) (l := s.1) (congrArg Prod.fst e)
  obtain ⟨g,h,j,k,z,m,bot,dn⟩ := read_row (x := 4) (i := 2) (j := 3) (k := 0) (p := true)
    (q := true) (r := u.reverse) (l := s.2) (congrArg Prod.snd e)
  exact ⟨⟨a,b,c,d,f,g,h,j,k,z,l,m⟩,Prod.ext top bot,up,dn⟩

end Qwe.Rauzy.Near.Pivot
