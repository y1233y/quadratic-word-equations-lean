import Qwe.Checkpoints

/-! §5.4. Pay for the incomplete ends and every move that decreases the
shortest common prefix by counting individual elementary extensions.
A positive rotation only needs its remaining prefix. A negative win
removes the next symbol from before the other occurrence. -/
namespace Qwe.Signed
variable {x : Nat} {b : Bool} {d u v w : Row} {e f : Eqn} {sys : Sys} {k : Nat}

inductive Extensions : Eqn → Nat → Eqn → Prop
  | stop (e : Eqn) : Extensions e 0 e
  | next {e f g : Eqn} {n : Nat} : Transfer e f → Extensions f n g → Extensions e (n+1) g

theorem Extensions.flip (h : Extensions e k f) : Extensions e.swap k f.swap := by
  induction h with
  | stop => exact .stop _
  | next t _ ih => exact .next t.flip ih

theorem Extensions.span_eq (h : Extensions e k f) : span f = span e := by
  induction h with
  | stop => rfl
  | next t _ ih => exact ih.trans t.span_eq

theorem Extensions.count (h : Extensions e k f) (bal : Balanced (e::sys)) :
    Derivation (e::sys) (f::sys) k := by
  induction h with
  | stop => exact .refl _
  | next t _ ih => exact .step ((t.move bal).piece bal) (ih (t.balanced bal))

private theorem rotate (hu : Free x u) (hd : Free x d) (hv : Free x v) (hw : Free x w) :
    Extensions ((.var x,b)::u,(d ++ v) ++ (.var x,b)::w) d.length
      ((.var x,b)::u,(v ++ d) ++ (.var x,b)::w) := by
  induction d generalizing v with
  | nil => simp; exact .stop _
  | cons a d ih =>
    have ne := hd a List.mem_cons_self
    have tail : Free x d := fun t m => hd _ (List.mem_cons_of_mem _ m)
    have away : Free x (d ++ v) := by
      intro t m
      exact (List.mem_append.mp m).elim (tail t) (hv t)
    have rest : Free x (v ++ [a]) := by
      intro t m
      rcases List.mem_append.mp m with l|r
      · exact hv _ l
      · exact List.mem_singleton.mp r ▸ ne
    refine .next (.positive ne hu away hw) ?_
    change Extensions ((.var x,b)::u,(d ++ v) ++ a :: (.var x,b)::w) d.length
      ((.var x,b)::u,(v ++ a :: d) ++ (.var x,b)::w)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih tail rest

private theorem consume (hu : Free x u) (hd : Free x d) (hv : Free x v) (hw : Free x w) :
    Extensions ((.var x,b)::u,(d ++ v) ++ (.var x,!b)::w) d.length
      ((.var x,b)::u,v ++ (.var x,!b)::(bar d ++ w)) := by
  induction d generalizing w with
  | nil => simp [bar]; exact .stop _
  | cons a d ih =>
    have ne := hd a List.mem_cons_self
    have tail : Free x d := fun t m => hd _ (List.mem_cons_of_mem _ m)
    have away : Free x (d ++ v) := by
      intro t m
      exact (List.mem_append.mp m).elim (tail t) (hv t)
    have rest : Free x ((a.1,!a.2)::w) := by
      intro t m
      rcases List.mem_cons.mp m with rfl|r
      · exact ne
      · exact hw _ r
    refine .next (.negative ne hu away hw) ?_
    simpa [bar] using ih tail rest

private theorem TopBlock.elementary (h : TopBlock e f) (bal : Balanced (e::sys)) :
    ∃ k ≤ span e, Extensions e k f := by
  rcases e with ⟨e,a⟩
  rcases f with ⟨f,q⟩
  obtain ⟨x,b,u,rfl,rfl,d,v,w,c,rfl,rfl⟩ := h
  obtain ⟨hu,_,h⟩ := winner_bounds bal
  simp only [count_append,count_cons,bit,↓reduceIte] at h
  have hd : Free x d := (zero_iff_free ..).mp (by omega)
  have hv : Free x v := (zero_iff_free ..).mp (by omega)
  have hw : Free x w := (zero_iff_free ..).mp (by omega)
  refine ⟨d.length,by simp [span]; omega,?_⟩
  split
  next eq => subst c; exact rotate ((zero_iff_free ..).mp hu) hd hv hw
  next ne =>
    have : c = !b := by cases b <;> cases c <;> simp_all only [not_true_eq_false,Bool.not_false,Bool.not_true]
    subst c
    exact consume ((zero_iff_free ..).mp hu) hd hv hw

theorem SideBlock.elementary (h : SideBlock b e f) (bal : Balanced (e::sys)) :
    ∃ k ≤ span e, Extensions e k f := by
  cases b with
  | false => exact TopBlock.elementary h bal
  | true =>
    obtain ⟨n,cap,p⟩ := TopBlock.elementary (e := e.swap) (f := f.swap) (sys := flipAll sys) h bal.flip
    exact ⟨n,by simpa using cap,by simpa using p.flip⟩

theorem SideBlock.cost (h : SideBlock b e f) (bal : Balanced (e::sys)) :
    ∃ k ≤ span e, Derivation (e::sys) (f::sys) k := by
  obtain ⟨k,le,p⟩ := h.elementary bal
  exact ⟨k,le,p.count bal⟩

theorem Chunk.cost (h : Chunk e f) (bal : Balanced (e::sys)) :
    ∃ k ≤ span e, Derivation (e::sys) (f::sys) k := by
  obtain ⟨_,t⟩ := h.block bal
  exact t.cost bal

end Qwe.Signed
