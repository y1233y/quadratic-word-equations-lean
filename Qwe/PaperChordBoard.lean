import Qwe.PaperChordGraph

/-! The expanded cycle of P. The eight successive edges in Figure 4
carry, in traversal order, the empty word, R, V, T, the reversals of
W, S and U with changed signs, and the empty word. -/
namespace Qwe.Rauzy.PaperChord

structure Board where
  A : Cell
  B : Cell
  C : Cell
  D : Cell
  U : Row
  V : Row
  W : Row
  R : Row
  S : Row
  T : Row
  gD : Signed.Row
  gB : Signed.Row
  gC : Signed.Row
  gA : Signed.Row

variable {p q : Ink} {a b : Bool} {x : Cell} {w t : Row}

theorem split_path :
    PathInk p a (w ++ x::t) b ↔ PathInk p a w (first p x) ∧ PathInk p (last p x) t b := by
  rw [join]
  exact ⟨fun ⟨c,l,e,r⟩ => ⟨e ▸ l,r⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩

theorem walk_eq (h : PathInk p a w b) (k : PathInk q a w b')
    (eq : ∀ i ∈ names w, ∀ j, p i j = q i j) : b = b' :=
  end_unique (change h fun _ m j => (eq _ m j).symm) k

namespace Board
def state (X : Board) : State :=
  (X.A :: (X.U ++ X.B :: (X.V ++ X.C :: (X.W ++ [X.D]))),
   ⟨X.D.name,X.D.sign,X.gD⟩ :: (X.R ++ ⟨X.B.name,!X.B.sign,X.gB⟩ ::
    (X.S ++ ⟨X.C.name,!X.C.sign,X.gC⟩ :: (X.T ++ [⟨X.A.name,X.A.sign,X.gA⟩]))))

def word (X : Board) :=
  X.R ++ (X.V ++ (X.T ++ (backward X.W ++ (backward X.S ++ backward X.U))))

def base (X : Board) := [X.A.name,X.B.name,X.C.name,X.D.name]
def extra (X : Board) := names X.U ++ names X.V ++ names X.W
def lower (X : Board) := names X.R ++ names X.S ++ names X.T

variable (X : Board)

theorem top_perm : (names X.state.1).Perm (X.base ++ X.extra) := by
  rw [List.perm_iff_count]
  intro i
  simp [state,base,extra,names,List.count_cons]
  omega

theorem bottom_perm : (names X.state.2).Perm (X.base ++ X.lower) := by
  rw [List.perm_iff_count]
  intro i
  simp [state,base,lower,names,List.count_cons]
  omega

theorem word_perm : (names X.word).Perm (X.extra ++ X.lower) := by
  have e (w) : names (backward w) = (names w).reverse := by
    simp [names,backward,List.map_map,Function.comp_def,turn]
  have add (a b) : names (a ++ b) = names a ++ names b := List.map_append
  simp only [word,add,e,extra,lower]
  rw [List.perm_iff_count]
  intro i
  simp; omega

theorem partition (v : Valid X.state) :
    X.base.Nodup ∧ X.extra.Nodup ∧ (∀ i ∈ X.base, i ∉ X.extra) ∧ X.extra.Perm X.lower := by
  have d := List.nodup_append.mp (X.top_perm.nodup v.1)
  have perm := (X.top_perm.symm.trans (v.2.trans X.bottom_perm))
  exact ⟨d.1,d.2.1,fun i m h => d.2.2 i m i h rfl,(List.perm_append_left_iff _).mp perm⟩

theorem twice (v : Valid X.state) : (names X.word).Perm (X.extra ++ X.extra) :=
  X.word_perm.trans (List.Perm.append_left _ (X.partition v).2.2.2.symm)

theorem word_mem (v : Valid X.state) (i : Nat) : i ∈ names X.word ↔ i ∈ X.extra := by
  rw [(X.twice v).mem_iff,List.mem_append,or_self]

theorem size : X.state.1.length = 4 + X.extra.length := by
  have e := X.top_perm.length_eq
  simp [names,base] at e; omega

structure Visits (p : Ink) (a b c h e f : Bool) : Prop where
  r : PathInk p a X.R b
  v : PathInk p b X.V c
  t : PathInk p c X.T h
  w : PathInk p e X.W h
  s : PathInk p f X.S e
  u : PathInk p a X.U f

theorem traversal :
    PathInk p a X.word a ↔ ∃ b c h e f, X.Visits p a b c h e f := by
  simp only [word,join,back]
  exact ⟨fun ⟨b,r,c,v,h,t,e,w,f,s,u⟩ => ⟨b,c,h,e,f,r,v,t,w,s,u⟩,
    fun ⟨b,c,h,e,f,g⟩ => ⟨b,g.r,c,g.v,h,g.t,e,g.w,f,g.s,g.u⟩⟩

theorem row_colors : Aligned X.state p a ↔
    first p X.A = first p X.D ∧ last p X.D = a ∧ last p X.A = a ∧
    X.Visits p a (last p X.B) (first p X.C) (first p X.A) (last p X.C) (first p X.B) := by
  simp only [Aligned,state,PathInk,split_path,first,last,Bool.not_not]
  constructor
  · rintro ⟨_,⟨u,uu,vv,ww,d⟩,v,rr,ss,tt,aa⟩
    rw [←v,u] at ww
    rw [aa] at uu
    rw [d] at rr
    exact ⟨u.symm.trans v,d,aa,rr,vv,tt,ww,ss,uu⟩
  · rintro ⟨m,d,aa,c⟩
    refine ⟨_,⟨rfl,?_,c.v,?_,d⟩,m,?_,c.s,c.t,aa⟩
    · rw [aa]; exact c.u
    · rw [←m]; exact c.w
    · rw [d]; exact c.r

theorem loop (h : Aligned X.state p a) : PathInk p a X.word a :=
  X.traversal.mpr ⟨_,_,_,_,_,(X.row_colors.mp h).2.2.2⟩
end Board
end Qwe.Rauzy.PaperChord
