import Qwe.NearSpin

/-! Identifying a marked adjacency removes one internal name.
If a witness for P used the removed negative name, its partner has
the same sign and can take its place in both strict orders. -/
namespace Qwe.Rauzy.Near
open Select Promote Chains Merge

variable {s t w : State} {i j : Nat} {u v p q : Row} {x y : Cell}
    {g h k : Signed.Row} {d : Bool}

def dropName (i j : Nat) := j != i

structure Drop (s t : State) (i : Nat) : Prop where
  top : names t.1 = (names s.1).filter (dropName i)
  bot : names t.2 = (names s.2).filter (dropName i)
  neg : ∀ {j}, Mem t j → (Select.Neg s j ↔ Select.Neg t j)

theorem Drop.mem (r : Drop s t i) : Mem t j ↔ Mem s j ∧ j ≠ i := by
  simp [Mem,r.top,dropName]

theorem Drop.emb (r : Drop s t i) (v : Proper s) (o : Other s i) : Emb t s id := by
  obtain ⟨_,_,hx,hy,_⟩ := heads v
  have keep {j} (m : Mem t j) : dropName i j = true := bne_iff_ne.mpr (r.mem.mp m).2
  exact ⟨fun _ _ h => h,fun m => (r.mem.mp m).1,
    by change X s = (names t.1).headD _; rw [r.top,hx,List.filter_cons,ite_eq_left
        (show dropName i (X s) = true from bne_iff_ne.mpr o.2.1.symm)]; rfl,
    by change Y s = (names t.2).headD _; rw [r.bot,hy,List.filter_cons,ite_eq_left
        (show dropName i (Y s) = true from bne_iff_ne.mpr o.2.2.symm)]; rfl,
    fun m => r.neg m,
    fun a b => by rw [U,U,U,U,r.top]; exact (filter_lt (keep a) (keep b) _).symm,
    fun a b => by rw [V,V,V,V,r.bot]; exact (filter_lt (keep a) (keep b) _).symm⟩

theorem Cleared.both (c : Cleared s) (o : Other s i) : Both s i := by
  have := u_ne o.1 (y_mem c.ok) o.2.2
  have := v_ne c.ok o.1 (x_mem c.ok) o.2.1
  have := c.cl.1 _ o.1
  have := c.cl.2 _ o.1
  exact ⟨o,by unfold Left; omega,by unfold Right; omega⟩

theorem Cleared.negative (c : Cleared s) (m : Mem s i) (n : Select.Neg s i) : Other s i := by
  obtain ⟨_,_,p⟩ := c.base
  exact ⟨m,fun e => p.first (e ▸ n),fun e => p.second (e ▸ n)⟩

theorem Cleared.keep (c : Cleared s)
    (sub : Select.Neg s i → ∃ y, Mem s y ∧ Select.Neg s y ∧
      U s y = U s i + 1 ∧ V s i = V s y + 1) :
    ∃ a b, Shape s a b ∧ a ≠ i ∧ b ≠ i := by
  obtain ⟨a,b,p⟩ := c.base
  by_cases eq : a = i
  · subst a
    obtain ⟨y,m,n,h,k⟩ := sub p.minus
    have yb : y ≠ b := by rintro rfl; have := p.down; omega
    have := u_ne m p.two.1.1 yb
    have := p.up
    have := p.down
    exact ⟨y,b,⟨p.first,p.second,c.both (c.negative m n),p.two,n,p.minus',by omega,by omega⟩,
      by intro e; subst y; omega,by intro e; subst b; omega⟩
  by_cases eb : b = i
  · subst b
    obtain ⟨y,m,n,h,k⟩ := sub p.minus'
    have ya : y ≠ a := by rintro rfl; have := p.up; omega
    have := v_ne c.ok m p.one.1.1 ya
    have := p.up
    have := p.down
    exact ⟨a,y,⟨p.first,p.second,p.one,c.both (c.negative m n),p.minus,n,by omega,by omega⟩,
      eq,by intro e; subst y; omega⟩
  exact ⟨a,b,p,eq,eb⟩

theorem Cleared.drop (c : Cleared s) (r : Drop s t i) (v : Proper t) (x : Other s i)
    (sub : Select.Neg s i → ∃ y, Mem s y ∧ Select.Neg s y ∧
      U s y = U s i + 1 ∧ V s i = V s y + 1) :
    Cleared t ∧ Emb t s id := by
  obtain ⟨a,b,p,ha,hb⟩ := c.keep sub
  have e := r.emb c.ok x
  exact ⟨⟨v,e.pull_clear v c.cl,a,b,e.pull v p (r.mem.mpr ⟨p.one.1.1,ha⟩)
    (r.mem.mpr ⟨p.two.1.1,hb⟩)⟩,e⟩


theorem drop_row {l w : List Nat} (nd : (l ++ i::w).Nodup) :
    (l ++ i::w).filter (dropName i) = l ++ w := by
  have no : i ∉ l := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  exact (nd.erase_eq_filter i).symm.trans (by rw [List.erase_append_right _ no,List.erase_cons_head])

theorem same_sign {r t : Row} (nd : (names r).Nodup) (ne : (names t).Nodup)
    (hit : i ∈ names r) (sub : ∀ c ∈ r, c.name = i → c ∈ t) :
    signAt r i = signAt t i := by
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp hit
  exact (signAt_mem nd m).trans (signAt_mem ne (sub c m rfl)).symm

def split (x y : Cell) (u v p q : Row) (d : Bool) (h k : Signed.Row) : State :=
  (u ++ x::y::v,p ++ edge x y d h k ++ q)

theorem split_drop (a : Valid (split x y u v p q d h k)) :
    Drop (split x y u v p q d h k) (fold y u v p q d k) x.name := by
  have nd := a.1
  have nb := a.2.nodup a.1
  have t := valid_fold a
  constructor
  · simp only [split,fold,names,List.map_append,List.map_cons] at nd ⊢
    exact (drop_row nd).symm
  · cases d <;> simp only [split,fold,edge,Shuffle.chain,names,List.map_append,List.map_cons,
      List.append_assoc,List.cons_append,List.nil_append] at nb ⊢
    · exact (drop_row nb).symm
    · have e := drop_row (l := p.map Cell.name ++ [y.name]) (i := x.name) (w := q.map Cell.name)
        (by simpa using nb)
      simpa using e.symm
  intro j m
  change (signAt _ _ != signAt _ _) = true ↔ (signAt _ _ != signAt _ _) = true
  by_cases n : j = y.name
  · subst j
    have l : signAt (fold y u v p q d k).1 y.name = false :=
      signAt_mem (x := ⟨y.name,false,y.gap⟩) t.1 (by simp [fold])
    have r : signAt (fold y u v p q d k).2 y.name = d :=
      signAt_mem (x := ⟨y.name,d,k⟩) (t.2.nodup t.1) (by simp [fold])
    have l' : signAt (split x y u v p q d h k).1 y.name = y.sign :=
      signAt_mem nd (by simp [split])
    rw [l,r,l']
    cases d
    · have f := signAt_mem (x := ⟨y.name,y.sign,k⟩) nb (by simp [split,edge,Shuffle.chain])
      rw [f]; simp
    · have f := signAt_mem (x := ⟨y.name,!y.sign,Signed.bar h⟩) nb (by simp [split,edge,Shuffle.chain])
      rw [f]; simp
  · have l := same_sign t.1 nd m (by
      intro c hc e
      simp only [fold,List.mem_append,List.mem_cons] at hc
      simp only [split,List.mem_append,List.mem_cons]
      grind)
    have r := same_sign (t.2.nodup t.1) nb (t.2.mem_iff.mp m) (by
      intro c hc e
      simp only [fold,List.mem_append,List.mem_cons] at hc
      simp only [split,List.mem_append]
      grind)
    rw [l,r]


theorem adjacent_idx (nd : (names (u ++ x::y::v)).Nodup) :
    (names (u ++ x::y::v)).idxOf y.name =
    (names (u ++ x::y::v)).idxOf x.name + 1 := by
  rw [last_idx nd]
  have h := last_idx (u := u ++ [x]) (x := y) (v := v) (by simpa using nd)
  simpa using h

theorem split_positions (a : Valid (split x y u v p q d h k)) :
    let s := split x y u v p q d h k
    Mem s x.name ∧ Mem s y.name ∧ U s y.name = U s x.name + 1 ∧
    ((¬Select.Neg s x.name ∧ V s y.name = V s x.name + 1) ∨
     (Select.Neg s x.name ∧ Select.Neg s y.name ∧ V s x.name = V s y.name + 1)) := by
  have nd := a.1
  have nb := a.2.nodup a.1
  have hx := signAt_mem (x := x) nd (by simp [split])
  have hy := signAt_mem (x := y) nd (by simp [split])
  refine ⟨by simp [Mem,split,names],by simp [Mem,split,names],adjacent_idx nd,?_⟩
  cases d
  · left
    have ex := signAt_mem (x := ⟨x.name,x.sign,h⟩) nb (by simp [split,edge,Shuffle.chain])
    constructor
    · change ¬(signAt _ _ != signAt _ _) = true
      rw [hx,ex]; simp
    · simp only [V,split,edge,Shuffle.chain,List.append_assoc,List.cons_append,List.nil_append] at nb ⊢
      exact adjacent_idx nb
  · right
    have ex := signAt_mem (x := ⟨x.name,!x.sign,k⟩) nb (by simp [split,edge,Shuffle.chain])
    have ey := signAt_mem (x := ⟨y.name,!y.sign,Signed.bar h⟩) nb (by simp [split,edge,Shuffle.chain])
    refine ⟨?_,?_,?_⟩
    · change (signAt _ _ != signAt _ _) = true
      rw [hx,ex]; simp
    · change (signAt _ _ != signAt _ _) = true
      rw [hy,ey]; simp
    · simp only [V,split,edge,Shuffle.chain,List.append_assoc,List.cons_append,List.nil_append] at nb ⊢
      exact adjacent_idx nb

theorem split_keep (c : Cleared (split x y u v p q d h k)) (f : Proper (fold y u v p q d k)) :
    let t := fold y u v p q d k
    Cleared t ∧ Emb t (split x y u v p q d h k) id ∧ y.name ≠ Y t := by
  let s := split x y u v p q d h k
  let t := fold y u v p q d k
  obtain ⟨mx,my,up,sg⟩ := split_positions c.ok.1
  have ox : Other s x.name ∧ y.name ≠ Y s := by
    rcases sg with pos|neg
    · have u := c.cl.1 _ my
      have w := c.cl.2 _ my
      have z := v_zero c.ok
      refine ⟨⟨mx,?_,?_⟩,?_⟩ <;> intro e <;> unfold s at e <;> grind
    · exact ⟨c.negative mx neg.1,(c.negative my neg.2.1).2.2⟩
  obtain ⟨r,e⟩ := c.drop (split_drop c.ok.1) f ox.1 (fun neg =>
    ⟨y.name,my,(sg.resolve_left (fun n => n.1 neg)).2.1,up,(sg.resolve_left (fun n => n.1 neg)).2.2⟩)
  exact ⟨r,e,fun h => ox.2 (h.trans e.y.symm)⟩

end Qwe.Rauzy.Near
