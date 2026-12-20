import Qwe.SevenBlank
import Qwe.SevenComplete

/-! Ordinary paths prescribed at the *target*. A signed renaming at
the target determines one on the entire path. Gap words are then
recovered in reverse order, without any irreducibility assumption
on the small pair. -/
namespace Qwe.Rauzy.Incoming

variable {s t u w : State} {a : Act} {as : List Act} {b : Bool}
  {p q r l h : Row}

private theorem win (m : Win p q r)
    (x : l.map blankCell = p.map blankCell) (y : h.map blankCell = r.map blankCell) :
    ∃ v, Win l v h ∧ v.map blankCell = q.map blankCell := by
  cases m with
  | @pos c j g t pre post ne =>
    obtain ⟨⟨i,d,f⟩,l,rfl,z,_⟩ := List.map_eq_cons_iff.mp x
    rw [List.map_append] at y
    obtain ⟨u,v,rfl,e,k⟩ := List.map_eq_append_iff.mp y
    obtain ⟨⟨i',d',f'⟩,v,rfl,z',k⟩ := List.map_eq_cons_iff.mp k
    obtain ⟨⟨n,o,g'⟩,v,rfl,z'',rest⟩ := List.map_eq_cons_iff.mp k
    simp only [blankCell,Cell.mk.injEq] at z z' z''
    obtain ⟨rfl,rfl,_⟩ := z
    obtain ⟨rfl,rfl,_⟩ := z'
    obtain ⟨rfl,rfl,_⟩ := z''
    exact ⟨_,Win.pos ne,by simp only [List.map_append,List.map_cons,e,rest]; rfl⟩
  | @neg c j g t pre post ne =>
    obtain ⟨⟨i,d,f⟩,l,rfl,z,_⟩ := List.map_eq_cons_iff.mp x
    rw [List.map_append] at y
    obtain ⟨u,v,rfl,e,k⟩ := List.map_eq_append_iff.mp y
    obtain ⟨⟨n,o,g'⟩,v,rfl,z',k⟩ := List.map_eq_cons_iff.mp k
    obtain ⟨⟨i',d',f'⟩,v,rfl,z'',rest⟩ := List.map_eq_cons_iff.mp k
    simp only [blankCell,Cell.mk.injEq] at z z' z''
    obtain ⟨rfl,rfl,_⟩ := z
    obtain ⟨rfl,rfl,_⟩ := z'
    obtain ⟨rfl,rfl,_⟩ := z''
    have step := Win.neg (x := ⟨c.name,c.sign,f⟩) (y := ⟨j.name,j.sign,Signed.bar g'⟩)
      (g := f') (w := l) (u := u) (v := v) ne
    simp only [Signed.bar_bar] at step
    exact ⟨_,step,by simp only [List.map_append,List.map_cons,e,rest]; rfl⟩

private theorem turn (m : Turn s b t) (h : blank u = blank t) :
    ∃ v, Turn v b u ∧ blank v = blank s := by
  have d : Distinct u := (Bare.of_blank h.symm).distinct (by cases m <;> assumption)
  cases m with
  | top k _ =>
    obtain ⟨v,p,eq⟩ := win k (l := u.1) (h := u.2) (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact ⟨_,.top p d,Prod.ext (by exact (congrArg (fun z : State => z.1) h : u.1.map blankCell = _)) eq⟩
  | bottom k _ =>
    obtain ⟨v,p,eq⟩ := win k (l := u.2) (h := u.1) (congrArg Prod.snd h) (congrArg Prod.fst h)
    exact ⟨_,.bottom p d,Prod.ext eq (by exact (congrArg (fun z : State => z.2) h : u.2.map blankCell = _))⟩

theorem path (p : Path s as t) (h : blank u = blank t) :
    ∃ v bs, Path v bs u ∧ blank v = blank s ∧ bs.map Prod.fst = as.map Prod.fst := by
  induction p with
  | nil => exact ⟨_,_,.nil _,h,rfl⟩
  | @cons s t z a as m p ih =>
    obtain ⟨w,bs,r,e,q⟩ := ih h
    obtain ⟨v,n,k⟩ := turn m.1 e
    exact ⟨v,(a.1,event v a.1)::bs,.cons ⟨n,rfl⟩ r,k,congrArg (List.cons _) q⟩

theorem replay (p : Path s as t) (h : Bare t u) :
    ∃ v bs, Path v bs u ∧ Bare s v ∧ bs.length = as.length := by
  obtain ⟨f,d,hf,sf,eq⟩ := h
  obtain ⟨bs,r,e⟩ := p.transport hf d
  have comm (z : State) : blank (rename f d z) = rename f d (blank z) := by
    simp [blank,rename,List.map_map,Function.comp_def,blankCell,paint]
  obtain ⟨v,cs,w,k,q⟩ := path r (eq.symm.trans (comm t).symm)
  exact ⟨_,_,w,⟨f,d,hf,sf,(comm s).symm.trans k.symm⟩,
    by simpa using congrArg List.length (q.trans e)⟩

private theorem reverse_block (x y : Nat) (p q r : List Nat) :
    (y :: (p ++ (q ++ x :: r))).Perm (q ++ x :: (p.reverse ++ y :: r)) := by
  have a : (p ++ (q ++ x :: r)).Perm (q ++ x :: (p.reverse ++ r)) := by
    have e := List.perm_append_comm_assoc p (q ++ [x]) r
    have k := List.Perm.append_left (q ++ [x]) ((List.reverse_perm p).symm.append_right r)
    simpa using e.trans k
  apply (a.cons y).trans
  apply List.perm_middle.symm.trans
  exact List.Perm.append_left q ((List.Perm.swap x y _).trans (.cons x List.perm_middle.symm))

private theorem order (d : Expansion) (m : Win p q r) :
    (names (expandRow d q)).Perm (names (expandRow d r)) := by
  cases m with
  | @pos x y g t u v ne =>
    simp only [expandRow_cons,expandRow_append,names,List.map_append]
    exact List.perm_append_comm_assoc ..
  | @neg x y g t u v ne =>
    simp only [expandRow_cons,expandRow_append,enlarge,names,List.map_append,List.map_cons,
      d.reverse, List.cons_append]
    rw [show (d.fill y.gap).rev.hidden.map Cell.name =
      ((d.fill y.gap).hidden.map Cell.name).reverse from Contents.names_rev _]
    exact reverse_block _ _ _ _ _

theorem valid_before (d : Expansion) (p : Path s as t) (v : Valid (expandState d t)) :
    Valid (expandState d s) := by
  induction p with
  | nil => exact v
  | cons m _ ih =>
    have b := ih v
    have pair {x y : State} {i : Bool} (n : Turn x i y) :
        (names (expandState d x).1).Perm (names (expandState d y).1) ∧
        (names (expandState d x).2).Perm (names (expandState d y).2) := by
      cases n with
      | top a _ => exact ⟨.rfl,order d a⟩
      | bottom a _ => exact ⟨order d a,.rfl⟩
    obtain ⟨a,c⟩ := pair m.1
    exact ⟨a.symm.nodup b.1,a.trans (b.2.trans c.symm)⟩

theorem distinct (d : Expansion) (v : Distinct s) : Distinct (expandState d s) := by
  obtain ⟨x,y,u,w,hx,hy,ne⟩ := v
  have head {r : Row} {j : Nat} {l : List Nat} (e : names r = j::l) :
      ∃ q, names (expandRow d r) = j::q := by
    cases r with
    | nil => contradiction
    | cons c r =>
      rw [←(List.cons.inj e).1]
      exact ⟨_,rfl⟩
  obtain ⟨a,e⟩ := head (r := s.1) hx
  obtain ⟨b,f⟩ := head (r := s.2) hy
  exact ⟨x,y,a,b,e,f,ne⟩

theorem lift (big : Proper s) (proj : Marked.Projects s t) (p : Path u as w)
    (v : Proper u) (h : Bare w t) :
    ∃ z bs f, Path z bs s ∧ Proper z ∧ Promote.Emb u z f ∧ runs bs ≤ as.length := by
  obtain ⟨_,d,_,_,m⟩ := proj
  obtain ⟨r,cs,pr,eq,le⟩ := replay p h
  have vr := eq.proper v
  have ok := valid_before d pr (by rw [m.exactRows]; exact big.1)
  obtain ⟨bs,path,ns,_⟩ := pr.lift d ok
  rw [m.exactRows] at path
  obtain ⟨f,num⟩ := Select.Numbering.of_bare v.1 eq
  refine ⟨_,_,_,path,⟨ok,distinct d vr.2.1,path.irred ok big.2.2⟩,
    (Promote.Emb.numbered num v).trans (Promote.Emb.expand vr ok),?_⟩
  rw [ns,←le]
  exact runs_le_length _

end Qwe.Rauzy.Incoming
