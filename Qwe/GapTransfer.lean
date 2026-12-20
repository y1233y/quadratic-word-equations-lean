import Qwe.CheckpointDefs
import Qwe.PotentialOrder

/-! Consume the complete gap after an opposing head, symbol by symbol.
    During this process a variable in the gap has no occurrence in the
    winning row. -/
namespace Qwe.Signed.Cross

variable {e f q : Eqn}

def Front (e : Eqn) :=
  ∃ (x : Nat) (b : Bool) (u : Row), e.2 = (.var x,b)::u ∧ 0 < count x e.1

def Top (e q : Eqn) :=
  ∃ (x : Nat) (b : Bool) (u : Row) (y : Token) (v : Row),
    e = ((.var x,b)::u,y::v) ∧
    q = ((.var x,b)::u,replaceRow (prepend x b [y]) v) ∧
    y.1 ≠ .var x ∧ 0 < count x v

def Run (e f : Eqn) := ∃ q, Top e q ∧ (q = f ∨ ¬ Ready q ∧ Chunk q f)

theorem mirrorReady (h : Ready e) : Ready e.swap := by
  obtain ⟨x,y,b,d,u,v,rfl,ne,hx,hy⟩ := h
  exact ⟨y,x,d,b,v,u,rfl,Ne.symm ne,hy,hx⟩

theorem mirrorChunk (h : Chunk e f) : Chunk e.swap f.swap := by
  induction h with
  | one m => exact .one m.flip
  | cons m no _ ih => exact .cons m.flip (fun h => no (mirrorReady h)) ih

theorem classify (m : Transfer e q) : Top e q ∨ Top e.swap q.swap := by
  induction m with
  | @positive x b y u v w hy hu hv hw =>
    refine .inl ⟨x,b,u,y,_,rfl,?_,hy,?_⟩
    · rw [replace_append,replace_free hv,replace_cons,replace_winner,replace_free hw]; rfl
    · simp [bit]; omega
  | @negative x b y u v w hy hu hv hw =>
    refine .inl ⟨x,b,u,y,_,rfl,?_,hy,?_⟩
    · rw [replace_append,replace_free hv,replace_cons,replace_mate,replace_free hw]; rfl
    · simp [bit]; omega
  | flip _ ih => exact ih.symm

theorem start (chunk : Chunk e f) : Run e f ∨ Run e.swap f.swap := by
  cases chunk with
  | one m =>
    rcases classify m with l | r
    · exact .inl ⟨_,l,.inl rfl⟩
    · exact .inr ⟨_,r,.inl rfl⟩
  | cons m no rest =>
    rcases classify m with l | r
    · exact .inl ⟨_,l,.inr ⟨no,rest⟩⟩
    · exact .inr ⟨_,r,.inr ⟨fun h => no (mirrorReady h),mirrorChunk rest⟩⟩

theorem topFront (run : Run e f) : Front e.swap := by
  obtain ⟨_,⟨x,b,u,y,v,rfl,_,_,le⟩,_⟩ := run
  exact ⟨x,b,u,rfl,by change 0 < count x (y::v); rw [count_cons]; omega⟩

theorem two (run : Run e f) (other : Front e) : Ready e := by
  obtain ⟨_,⟨x,b,u,y,v,rfl,_,hy,hx⟩,_⟩ := run
  obtain ⟨j,d,w,eq,hj⟩ := other
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  refine ⟨x,j,b,d,u,_,rfl,fun h => hy (congrArg Sym.var h.symm),?_,hj⟩
  simp only [count_cons]
  omega

theorem both (chunk : Chunk e f) (ha : Front e) (hb : Front e.swap) : Ready e := by
  rcases start chunk with r | r
  · exact two r ha
  · exact mirrorReady (two r hb)

def insert (x : Nat) (b c : Bool) (d v w : Row) :=
  if b = c then (v ++ d) ++ (.var x,c)::w
  else v ++ (.var x,c)::(bar d ++ w)

private theorem frontInsert (x : Nat) (b c : Bool) (d v w u : Row) :
    Front (((.var x,b)::u,insert x b c d v w) : Eqn).swap := by
  refine ⟨x,b,u,rfl,?_⟩
  change 0 < count x (insert x b c d v w)
  unfold insert
  split <;> simp only [count_append,count_cons,bit,↓reduceIte] <;> omega

def Gap (top d : Row) :=
  ∀ a ∈ d, ∀ i, a.1 = .var i → count i top = 0

private theorem gap_blocks {a : Token} {d v top : Row} (gap : Gap top (a::d)) :
    ¬Front (top,a::(d ++ v)) := by
  rintro ⟨i,b,w,h,pos⟩
  obtain ⟨ha,_⟩ := List.cons.inj h
  exact Nat.ne_of_gt pos (gap a List.mem_cons_self i (congrArg Prod.fst ha))

theorem consume {x : Nat} {b c : Bool} {u : Row} {y : Token} {d v w : Row} {f : Eqn}
    (run : Run ((.var x,b)::u, y::(d ++ v ++ (.var x,c)::w)) f)
    (off : Gap ((.var x,b)::u) d)
    (limit : count x (y::(d ++ v ++ (.var x,c)::w)) ≤ 1)
    (last : Front ((.var x,b)::u,insert x b c (y::d) v w)) (ready : Ready f) :
    f = ((.var x,b)::u,insert x b c (y::d) v w) := by
  obtain ⟨q,⟨j,a,p,z,r,source,rfl,hy,_⟩,rest⟩ := run
  simp only [Prod.mk.injEq,List.cons.injEq,Sym.var.injEq] at source
  obtain ⟨⟨⟨eqx,eqb⟩,equ⟩,eqy,eqr⟩ := source
  subst j a p z r
  have l := limit
  simp only [count_cons,count_append,bit,↓reduceIte] at l
  have hd : Free x d := (zero_iff_free _ _).mp (by omega)
  have hv : Free x v := (zero_iff_free _ _).mp (by omega)
  have hw : Free x w := (zero_iff_free _ _).mp (by omega)
  let v' := if b = c then v ++ [y] else v
  let w' := if b = c then w else (y.1,!y.2)::w
  have step : replaceRow (prepend x b [y]) (d ++ v ++ (.var x,c)::w) =
      d ++ v' ++ (.var x,c)::w' := by
    rw [replace_append,replace_append,replace_free hd,replace_free hv,replace_cons,replace_free hw]
    by_cases eq : b = c
    · subst c; rw [replace_winner]; simp [v',w']
    · have neg : c = !b := by cases b <;> cases c <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
      subst c; rw [replace_mate]; simp [v',w',eq,bar]
  rw [step] at rest
  cases d with
  | nil =>
    have eq : [] ++ v' ++ (.var x,c)::w' = insert x b c [y] v w := by
      by_cases e : b = c <;> simp [insert,v',w',e,bar]
    rw [eq] at rest
    rcases rest with rfl | ⟨no,tail⟩
    · rfl
    · exact False.elim (no (both tail last (frontInsert ..)))
  | cons a d =>
    have blocked : ¬Front ((.var x,b)::u,(a::d) ++ v' ++ (.var x,c)::w') := by
      rw [List.append_assoc]; exact gap_blocks off
    have cont : Chunk ((.var x,b)::u,(a::d) ++ v' ++ (.var x,c)::w') f := by
      rcases rest with rfl | ⟨_,tail⟩
      · obtain ⟨_,j,_,k,_,p,e,_,_,hj⟩ := ready
        exact False.elim (blocked ⟨j,k,p,congrArg Prod.snd e,hj⟩)
      · exact tail
    have top := (start cont).resolve_right (fun r => blocked (topFront r))
    have target : insert x b c (y::a::d) v w = insert x b c (a::d) v' w' := by
      by_cases e : b = c <;> simp [insert,v',w',e,bar]
    rw [target] at last ⊢
    refine consume (x := x) (b := b) (c := c) (d := d) (v := v') (w := w') (y := a)
      top (fun i m => off i (List.mem_cons_of_mem _ m)) ?_ last ready
    by_cases e : b = c <;> simp only [v',w',e,↓reduceIte,count_cons,count_append,bit,count_nil] at limit ⊢ <;> omega
termination_by d.length
decreasing_by subst_vars; simp

end Qwe.Signed.Cross
