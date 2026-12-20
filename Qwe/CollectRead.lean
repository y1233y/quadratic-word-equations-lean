import Qwe.CollectSlots
namespace Qwe.Rauzy.Near.Collect

def q (z : Bool) : Row := if z then [Z] else []
def r (c : Contents) := c.hidden.map blankCell
def plain (i : Nat) : Cell := ⟨i,false,[]⟩

structure Shape (S : Slots) (z : Bool) (u v w : Row) : Prop where
  a : r S.a = q z
  b : r S.b = u
  c : r S.c = v
  d : r S.d = w
  e : r S.e = []
  f : r S.f = q z ++ w.reverse
  g : r S.g = v.reverse
  h : r S.h = u.reverse
  j : r S.j = []
  k : r S.k = []

variable {S : Slots} {z : Bool} {i : Nat} {s t : State} {u v w : Row} {x : Cell}

private theorem split_one {l a b : Row} {x : Cell}
    (eq : l.map blankCell = x :: (a ++ b)) :
    ∃ d t, l = seg x.name d x.sign ++ t ∧ r d = a ∧ t.map blankCell = b ∧ x.gap = [] := by
  obtain ⟨y,u,rfl,rfl,p⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨g,w,rfl,pg,pw⟩ := List.map_eq_append_iff.mp p
  exact ⟨⟨y.gap,g⟩,w,rfl,pg,pw,rfl⟩

private theorem split_last {l : Row} {x : Cell} (eq : l.map blankCell = [x]) :
    ∃ d, l = seg x.name d x.sign ∧ r d = [] := by
  obtain ⟨y,u,rfl,rfl,p⟩ := List.map_eq_cons_iff.mp eq
  obtain rfl := List.map_eq_nil_iff.mp p
  exact ⟨⟨y.gap,[]⟩,rfl,rfl⟩

theorem decompose (p : Valid s) (h : blank s = groups z (x::u) v w) (pos : x.sign = false) :
    ∃ S, s = start x.name S ∧ Shape S z u v w ∧ free x.name ∧ x = plain x.name := by
  have top : s.1.map blankCell =
      A :: (q z ++ x :: (u ++ B₀ :: (v ++ C₀ :: (w ++ [D])))) := by
    simpa only [blank,groups,q,List.append_assoc,List.cons_append] using congrArg Prod.fst h
  have bot : s.2.map blankCell =
      D :: ((q z ++ w.reverse) ++ B₁ :: (v.reverse ++ C₁ :: (u.reverse ++ x :: ([] ++ [A])))) := by
    simpa only [blank,groups,q,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      using congrArg Prod.snd h
  have nd := ((blank_valid s).mpr p).1
  change (names (s.1.map blankCell)).Nodup at nd
  rw [top] at nd
  have hx : free x.name := by
    simp only [names,A,B₀,C₀,D,List.map_cons,List.map_append,List.nodup_cons,List.nodup_append,
      List.mem_cons,List.mem_append,not_or] at nd
    unfold free; grind
  obtain ⟨a,t,ea,qa,ta,_⟩ := split_one top
  obtain ⟨b,t',eb,qb,tb,gap⟩ := split_one ta
  obtain ⟨c,t'',ec,qc,tc,_⟩ := split_one tb
  obtain ⟨d,t''',ed,qd,td,_⟩ := split_one tc
  obtain ⟨e,ee,qe⟩ := split_last td
  obtain ⟨f,l,ef,qf,tf,_⟩ := split_one bot
  obtain ⟨g,l',eg,qg,tg,_⟩ := split_one tf
  obtain ⟨h,l'',eh,qh,th,_⟩ := split_one tg
  obtain ⟨j,l''',ej,qj,tj,_⟩ := split_one th
  obtain ⟨k,ek,qk⟩ := split_last tj
  refine ⟨⟨a,b,c,d,e,f,g,h,j,k⟩,?_,⟨qa,qb,qc,qd,qe,qf,qg,qh,qj,qk⟩,hx,?_⟩
  · apply Prod.ext
    · rw [ea,eb,ec,ed,ee,pos]; rfl
    · rw [ef,eg,eh,ej,ek,pos]; rfl
  · cases x; simp_all only [plain]

def barCell (x : Cell) : Cell := ⟨x.name,!x.sign,[]⟩

theorem bar (c : Contents) : r c.rev = (r c).reverse.map barCell := by
  rcases c with ⟨g,t⟩
  induction t generalizing g with
  | nil => rfl
  | cons x t ih =>
    have aux := ih x.gap
    simp only [r,Contents.rev,Contents.invert,List.map_append,List.map_cons,List.map_nil,
      List.reverse_cons] at aux ⊢
    rw [aux]; rfl

def turned (u : Row) := u.reverse.map barCell

theorem Shape.out (h : Shape S z u v w) (i : Nat) :
    blank (finish i S) = groups z [] (v ++ plain i :: turned u) w := by
  have rev (c : Contents) : c.rev.hidden.map blankCell = (c.hidden.map blankCell).reverse.map barCell :=
    bar c
  obtain ⟨a,b,c,d,e,f,g,k,j,l⟩ := h
  simp only [r,q] at a b c d e f g k j l
  simp only [blank,finish,seg,groups,turned,List.map_append,List.map_cons,rev,a,b,c,d,e,f,g,k,j,l,
    List.append_assoc,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.cons_append,
    List.append_nil,List.nil_append,List.map_reverse]
  rfl

end Qwe.Rauzy.Near.Collect
