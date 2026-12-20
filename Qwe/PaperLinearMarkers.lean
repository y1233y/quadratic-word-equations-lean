import Qwe.PaperMarkerLists
import Qwe.PositiveContraction

/-! Appendix B.8. The positive specialization of Lemma 36 on fixed
black endpoint names. A chain reads its markers followed by its
terminal black endpoint. We spell out both rotations at a transfer
so that the two endpoint orders agree literally. -/
namespace Qwe.Rauzy.Plain.Linear
open Markers
variable {u v w z a b c d : Row} {i j x y p q k : Nat}
  {X Y : Lists} {t : Token} {l : Markers.Word}

def chain (X : Lists) (i : Nat) : Row := (X i).map Prod.fst ++ [i]
def spread (X : Lists) (u : Row) := u.flatMap (chain X)

theorem transport (X : Lists) (h : Walk k u v w z) :
    Walk k (spread X u) (spread X v) (spread X w) (spread X z) := by
  have non (i : Nat) : ∃ j l, chain X i = j::l :=
    List.exists_cons_of_ne_nil (by simp [chain])
  induction h with
  | stay => exact .stay
  | top i t a b c =>
    obtain ⟨j,l,e⟩ := non i
    simpa [spread,e] using Walk.top j (l ++ spread X t) (spread X a) (spread X b)
      (l ++ spread X c)
  | bottom i t a b c =>
    obtain ⟨j,l,e⟩ := non i
    simpa [spread,e] using Walk.bottom j (l ++ spread X t) (spread X a) (spread X b)
      (l ++ spread X c)
  | join _ _ l r => exact l.join r

/-- Insertion anywhere in the block of i singles out the same
following variable y on the two rows. -/
private theorem locate (sl : Markers.Slot (X i) t l) :
    ∃ y, ∀ r : Row, r.Nodup → i ∈ r → ∃ a b,
      spread X r = a ++ y::b ∧ spread (setL X i l) r = a ++ t.1::y::b := by
  obtain ⟨u,v,e,rfl⟩ := sl
  obtain ⟨y,q,h⟩ := List.exists_cons_of_ne_nil (show v.map Prod.fst ++ [i] ≠ [] by simp)
  refine ⟨y,?_⟩
  intro r nd m
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  have la : i ∉ a := fun f => (List.nodup_append.mp nd).2.2 _ f _ List.mem_cons_self rfl
  have rb := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have eq (r : Row) (m : i ∉ r) :
      spread (setL X i (u ++ t::v)) r = spread X r := by
    unfold spread
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j mj
    simp [chain,show j ≠ i by rintro rfl; contradiction]
  refine ⟨spread X a ++ u.map Prod.fst,q ++ spread X b,?_⟩
  have cat (L : Lists) := show spread L (a ++ i::b) = spread L a ++ (chain L i ++ spread L b) by
    simp [spread]
  rw [cat,cat,eq a la,eq b rb]
  simp only [chain,setL_same,e,List.map_append,List.map_cons,←List.append_assoc]
  simp [List.append_assoc,show (u.map Prod.fst ++ v.map Prod.fst) ++ [i] =
    u.map Prod.fst ++ y::q by simp [←h]]
  simpa using congrArg (· ++ spread X b) h

private theorem send (x p y : Nat) (a b c d t : Row) :
    Walk 3 (x::p::(a ++ y::b)) (c ++ y::(d ++ x::p::t))
      (p::(a ++ x::y::b)) (c ++ x::y::(d ++ p::t)) := by
  have first := Walk.top x (p::(a ++ y::b)) c (y::d) (p::t)
  have next := Walk.bottom y (d ++ c ++ x::p::t) [x] (p::a) b
  have last := Walk.top p (a ++ x::y::b) (y::d) (c ++ [x]) t
  simp only [List.append_assoc,List.cons_append,List.nil_append] at first next last
  exact (first.join next).join last

private theorem collect (x p y j : Nat) (a b c d t l : Row) :
    Walk 5 (p::(l ++ j::(a ++ x::y::b))) (c ++ x::y::(d ++ p::(l ++ j::t)))
      (p::(l ++ x::j::(a ++ y::b))) (c ++ y::(d ++ p::(l ++ x::j::t))) := by
  have one := Walk.top p (l ++ j::(a ++ x::y::b)) c (x::y::d) (l ++ j::t)
  have two := Walk.bottom x (y::(d ++ c ++ p::(l ++ j::t))) (p::l) (j::a) (y::b)
  have three := Walk.top j (a ++ p::(l ++ x::y::b)) [x] (y::(d ++ c ++ p::l)) t
  have four := Walk.bottom y (d ++ c ++ p::(l ++ x::j::t)) (j::a) (p::(l ++ [x])) b
  have five := Walk.top p (l ++ x::j::(a ++ y::b)) (y::d) c (l ++ x::j::t)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at one two three four five
  exact (((one.join two).join three).join four).join five

private theorem outside (miss : i ∉ u) :
    spread (setL X i l) u = spread X u := by
  unfold spread
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j m
  simp [chain,show j ≠ i by rintro rfl; contradiction]

private theorem center (ha : p ∉ a) (hb : p ∉ b) (z : Markers.Word) (X : Lists) :
    spread (setL X p z) (p::a) = (z.map Prod.fst ++ [p]) ++ spread X a ∧
    spread (setL X p z) (b ++ [p]) = spread X b ++ (z.map Prod.fst ++ [p]) := by
  have A := outside (X := X) (l := z) ha
  have B := outside (X := X) (l := z) hb
  unfold spread at *
  simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,A,B,chain,setL_same,
    List.append_nil,and_self]

private theorem interior (h : Basic (p::a) (b ++ [p])) (mem : i ∈ p::a)
    (ne : p ≠ i) (sl : Markers.Slot (X i) t l) :
    ∃ y c d u v,
      spread X a = c ++ y::d ∧ spread X b = u ++ y::v ∧
      spread (setL X i l) a = c ++ t.1::y::d ∧
      spread (setL X i l) b = u ++ t.1::y::v := by
  have ma := (List.mem_cons.mp mem).resolve_left (Ne.symm ne)
  have mb := (List.mem_append.mp (h.perm.mem_iff.mp mem)).resolve_right
    (by simp [Ne.symm ne])
  obtain ⟨y,g⟩ := locate sl
  obtain ⟨c,d,f,s⟩ := g _ (List.nodup_cons.mp h.nodup).2 ma
  obtain ⟨u,v,o,z⟩ := g _ (List.nodup_append.mp h.flip.nodup).1 mb
  exact ⟨y,c,d,u,v,f,o,s,z⟩

private theorem ends (h : Basic (p::a) (b ++ [p])) : p ∉ a ∧ p ∉ b :=
  ⟨(List.nodup_cons.mp h.nodup).1,fun m =>
    (List.nodup_append.mp h.flip.nodup).2.2 _ m _ List.mem_cons_self rfl⟩

private theorem unchanged (ne : p ≠ i) (X : Lists) (l : Markers.Word) :
    spread (setL X i l) (p::a) = chain X p ++ spread (setL X i l) a ∧
    spread (setL X i l) (b ++ [p]) = spread (setL X i l) b ++ chain X p := by
  simp [spread,chain,ne]

theorem outgoing (h : Basic (p::a) (b ++ [p])) (mem : i ∈ p::a)
    (ne : p ≠ i) (sl : Markers.Slot (X i) t l) :
    let S := setL X p (t::X p)
    let T := setL X i l
    Walk 5 (spread S (p::a)) (spread S (b ++ [p]))
      (spread T (p::a)) (spread T (b ++ [p])) := by
  obtain ⟨y,c,d,u,v,g,o,k,e⟩ := interior h mem ne sl
  obtain ⟨ha,hb⟩ := ends h
  obtain ⟨s1,s2⟩ := center ha hb (t::X p) X
  obtain ⟨t1,t2⟩ := unchanged (a := a) (b := b) ne X l
  obtain ⟨j,r,m⟩ := List.exists_cons_of_ne_nil (show chain X p ≠ [] by simp [chain])
  change (X p).map Prod.fst ++ [p] = j::r at m
  dsimp only
  rw [s1,s2,t1,t2,g,o,k,e]
  simp only [chain,List.map_cons,List.cons_append,m,List.append_assoc]
  simpa only [List.append_assoc] using (send t.1 j y (r ++ c) d u v r).mono (show 3 ≤ 5 by decide)

theorem incoming (h : Basic (p::a) (b ++ [p])) (mem : i ∈ p::a)
    (ne : p ≠ i) (sl : Markers.Slot (X p) t l) :
    let S := setL X i (t::X i)
    let T := setL X p l
    Walk 5 (spread S (p::a)) (spread S (b ++ [p]))
      (spread T (p::a)) (spread T (b ++ [p])) := by
  have here : Markers.Slot (X i) t (t::X i) := at_end false _ _
  obtain ⟨y,c,d,u,v,g,o,k,e⟩ := interior h mem ne here
  obtain ⟨ha,hb⟩ := ends h
  obtain ⟨s1,s2⟩ := unchanged (a := a) (b := b) ne X (t::X i)
  obtain ⟨t1,t2⟩ := center ha hb l X
  obtain ⟨l,r,m,rfl⟩ := sl
  obtain ⟨j,w,q⟩ := List.exists_cons_of_ne_nil
    (show r.map Prod.fst ++ [p] ≠ [] by simp)
  dsimp only
  rw [s1,s2,t1,t2,g,o,k,e]
  simp only [chain,m,List.map_append,List.map_cons,List.append_assoc,List.cons_append,q]
  cases f : l.map Prod.fst with
  | nil =>
    simp only [List.nil_append]
    simpa only [List.append_assoc] using (send t.1 j y (w ++ c) d u v w).rev.mono (show 3 ≤ 5 by decide)
  | cons x L =>
    simp only [List.cons_append]
    simpa only [List.append_assoc] using collect t.1 x y j (w ++ c) d u v w L

def star (p : Nat) (l : Row) : Graph := fun i e j f =>
  e = false ∧ f = false ∧
    ((p = i ∧ j ∈ l ∧ p ≠ j) ∨ (p = j ∧ i ∈ l ∧ p ≠ i))

theorem transfer (h : Basic (p::a) (b ++ [p])) (m : Markers.Shift (star p (p::a)) X Y) :
    Walk 5 (spread X (p::a)) (spread X (b ++ [p]))
      (spread Y (p::a)) (spread Y (b ++ [p])) := by
  cases m with
  | one edge sign sl =>
    obtain ⟨rfl,rfl,h'⟩ := edge
    simp only [Bool.xor_false] at sign
    cases sign
    rcases h' with ⟨rfl,m,n⟩|⟨rfl,m,n⟩
    · exact outgoing h m n sl
    · exact incoming h m n sl

theorem lemma36 (h : Basic u v) (std : StdForm u v)
    (x : domain u X) (y : Markers.Clean u Y) (same : (u.flatMap X).Perm (u.flatMap Y)) :
    Walk (mass u X * 4 * 5) (spread X u) (spread X v) (spread Y u) (spread Y v) := by
  obtain ⟨p,q,a,b,rfl,rfl⟩ := std
  have mq : q ∈ p::(a ++ [q]) := by simp
  have ne : p ≠ q := fun e => (List.nodup_cons.mp h.nodup).1 (by simp [e])
  have st : PaperLists.Star (star p (p::(a ++ [q]))) (p::(a ++ [q])) p q :=
    ⟨List.mem_cons_self,mq,ne,fun _ m n => ⟨rfl,rfl,.inl ⟨rfl,m,n⟩⟩,
      fun _ m n => ⟨rfl,rfl,.inr ⟨rfl,m,n⟩⟩⟩
  have plan := PaperLists.linear st (PaperLists.unchanged (st.out _ mq ne)) h.nodup x y
    (by simpa using same)
  rw [show q::(b ++ [p]) = (q::b) ++ [p] from rfl] at h ⊢
  suffices ∀ {U V : Lists} {n}, Plan (star p (p::(a ++ [q]))) n U V →
        Walk (n*5) (spread U (p::(a ++ [q]))) (spread U ((q::b) ++ [p]))
          (spread V (p::(a ++ [q]))) (spread V ((q::b) ++ [p])) from this plan
  intro U V n moves
  induction moves with
  | idle => exact .stay
  | step m _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact (transfer h m).join ih
end Qwe.Rauzy.Plain.Linear
