import Qwe.NearFast
import Qwe.NearCount

/-! §13.2. Repetitions of a winning side preserve the run count.
Each designated transfer inserts one opposite win, introducing at most
two extra runs. Apply the bound to the closed walks in §§13.5 and 14.1. -/
namespace Qwe.Rauzy.Near
open Chains Chains.Distribution Markers Marked
variable {A B : Lists} {M : Kit} {s t u w : State} {a : Act} {as : List Act}
    {k n i j : Nat} {e f : Bool}

theorem swap_path (p : Path s as t) :
    ∃ bs, Path s.swap bs t.swap ∧ bs.map Prod.fst = (as.map Prod.fst).map Bool.not := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons s t u a as m _ ih =>
    obtain ⟨bs,r,e⟩ := ih
    exact ⟨(Shuffle.step s.swap (!a.1))::bs,.cons ⟨Shuffle.mirror_move m,rfl⟩ r,congrArg (List.cons _) e⟩

private theorem upper (T B : Nat → Signed.Row) (v : Valid s) (h : Turn s false t)
    (clean : (ids (names s.1) A).Nodup) :
    ∃ as u k, Path ((Shuffle.cards T B A).expand s) as u ∧
      Equivalent u ((Shuffle.cards T B A).expand t) ∧
      as.map Prod.fst = List.replicate (k+1) false := by
  obtain ⟨c,rfl,rfl⟩ := Shuffle.Board.of_turn h v
  have nd := Distribution.Unique.disjoint (lists := A) (u := c.input.1) T B clean v.1
  obtain ⟨as,u,p,h,w,_⟩ := c.transport v h nd
  exact ⟨_,_,_,p,h,w⟩

private theorem turn (M : Kit) (v : Valid s) (m : Move s a t) (clean : Clean (names s.1) A) :
    ∃ as u k, Path (Cuts.expand M s A) as u ∧ Equivalent u (Cuts.expand M t A) ∧
      as.map Prod.fst = List.replicate (k+1) a.1 := by
  cases e : a.1
  · exact upper M.top M.bottom v (e ▸ m.1) clean.2
  have g := Shuffle.mirror_move m
  rw [e] at g
  have nd : (ids (names s.swap.1) A).Nodup :=
    ((v.2.flatMap_right A).map Prod.fst).nodup clean.2
  obtain ⟨_,u,k,p,⟨f,l,inj,sur,hend⟩,eq⟩ :=
    upper M.bottom M.top (s := s.swap) (t := t.swap) ⟨v.2.nodup v.1,v.2.symm⟩ g nd
  obtain ⟨_,q,a⟩ := swap_path p
  rw [Shuffle.swap_expand,Prod.swap_swap] at q
  have target : Equivalent u.swap (((Shuffle.cards M.bottom M.top A).expand t.swap).swap) :=
    ⟨f,l,inj,sur,congrArg Prod.swap hend⟩
  rw [Shuffle.swap_expand,Prod.swap_swap] at target
  exact ⟨_,_,k,q,target,by simp [a,eq]⟩

/-- A contracted move either transports every list unchanged or
transfers the first marker of its winner to its loser. -/
inductive AssignmentStep (s : State) (a : Act) (A : Lists) : Lists → Nat → Prop where
  | keep : AssignmentStep s a A A 0
  | give {B : Lists} : Shift (Dart s a) A B → AssignmentStep s a A B 1

/-- The actions are those of the contracted path and the final index
counts exactly the moves carrying out a single-marker transfer. -/
inductive Transfers : State → Lists → List Act → State → Lists → Nat → Prop where
  | nil {s : State} {A : Lists} : Transfers s A [] s A 0
  | cons {s t u : State} {a : Act} {as : List Act} {A B C : Lists} {d n : Nat} :
      Move s a t → AssignmentStep s a A B n → Transfers t B as u C d →
      Transfers s A (a :: as) u C (d+n)

namespace Transfers

variable {bs : List Act} {d : Nat}

theorem prepend (p : Path s as t) (q : Transfers t A bs u B d) :
    Transfers s A (as ++ bs) u B d := by
  induction p with
  | nil => exact q
  | cons m _ ih => exact .cons m .keep (ih q)

theorem bare (p : Path s as t) : Transfers s A as t A 0 := by
  simpa using prepend p (.nil (A := A))

/-- Count the new runs in the remaining word, retaining the previous
winner so that a run meeting a boundary is counted only once. -/
private def count : Option Bool → List Bool → Nat
  | _, [] => 0
  | prev, b :: rest => (if prev = some b then 0 else 1) + count (some b) rest

private theorem count_runs (as : List Act) : count none (as.map Prod.fst) = runs as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [List.map_cons,List.map_cons,count,count,runs]
      rw [List.map_cons,count] at ih
      simp only [Option.some.injEq,reduceCtorEq,ite_false] at ih ⊢
      omega

private theorem repeat_count (prev : Option Bool) (b : Bool) (n : Nat) (tail : List Bool) :
    count prev (List.replicate (n+1) b ++ tail) = count prev (b::tail) := by
  rw [List.replicate_succ,List.cons_append,count,count]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,count,ite_eq_left rfl,Nat.zero_add,ih]

/-- One opposite win can introduce at most two changes of side.
The initial part may be empty. The final part includes the last win. -/
private theorem insert_count (prev : Option Bool) (b : Bool) (i j : Nat) (tail : List Bool) :
    count prev ((List.replicate i b ++ (!b)::List.replicate (j+1) b) ++ tail) ≤
      count prev (b::tail) + 2 := by
  rw [List.append_assoc,List.cons_append]
  cases i with
  | zero =>
    rw [List.replicate_zero,List.nil_append,count,repeat_count,count,count]
    repeat' split
    all_goals omega
  | succ i =>
    rw [repeat_count,count,count,repeat_count,count,count]
    repeat' split
    all_goals omega

private theorem distinct_start (m : Move s a t) : Distinct s := by
  rcases a with ⟨bit,ev⟩
  have h : Turn s bit t := m.1
  cases h with
  | top z => cases z <;> exact ⟨_,_,_,_,rfl,rfl,by assumption⟩
  | bottom z => cases z <;> exact ⟨_,_,_,_,rfl,rfl,Ne.symm (by assumption)⟩

private theorem single (M : Kit) (v : Valid s) (m : Move s a t)
    (clean : Clean (names s.1) A) (h : Shift (Dart s a) A B) :
    ∃ as u i j, Path (Cuts.expand M s A) as u ∧ Equivalent u (Cuts.expand M t B) ∧
      as.map Prod.fst = List.replicate i a.1 ++ (!a.1)::List.replicate (j+1) a.1 := by
  cases bit : a.1
  · exact Shuffle.top_shift M.top M.bottom v m bit clean.2 h
  have g := Shuffle.mirror_move m
  rw [bit] at g
  have opp : Move s.swap (Shuffle.step s.swap false) t.swap := ⟨g,rfl⟩
  have same : Dart s a = Dart s.swap (Shuffle.step s.swap false) := by
    unfold Dart
    rw [bit]
    rfl
  rw [same] at h
  have nd : (ids (names s.swap.1) A).Nodup :=
    ((v.2.flatMap_right A).map Prod.fst).nodup clean.2
  obtain ⟨_,u,i,j,p,⟨f,l,inj,sur,hend⟩,eq⟩ :=
    Shuffle.top_shift M.bottom M.top ⟨v.2.nodup v.1,v.2.symm⟩ opp rfl nd h
  obtain ⟨_,q,read⟩ := swap_path p
  rw [Shuffle.swap_expand,Prod.swap_swap] at q
  have target : Equivalent u.swap (((Shuffle.cards M.bottom M.top B).expand t.swap).swap) :=
    ⟨f,l,inj,sur,congrArg Prod.swap hend⟩
  rw [Shuffle.swap_expand,Prod.swap_swap] at target
  exact ⟨_,_,i,j,q,target,by simp [read,eq]⟩

private theorem expand_step (M : Kit) (v : Valid s) (m : Move s a t)
    (clean : Clean (names s.1) A) (choice : AssignmentStep s a A B n) :
    Clean (names t.1) B ∧ ∃ bs u, Path (Cuts.expand M s A) bs u ∧
      Equivalent u (Cuts.expand M t B) ∧ ∀ prev tail,
      count prev (bs.map Prod.fst ++ tail) ≤ count prev (a.1::tail) + 2*n := by
  cases choice with
  | keep =>
    obtain ⟨bs,u,k,p,e,eq⟩ := turn M v m clean
    refine ⟨clean.perm m.1.order.1,_,_,p,e,fun prev tail => ?_⟩
    rw [eq,repeat_count]
    exact Nat.le_refl _
  | give h =>
    have ok := (h.control (fun z => z.inside v (distinct_start m)) v.1 clean).1
    obtain ⟨bs,u,i,j,p,e,eq⟩ := single M v m clean h
    refine ⟨ok.perm m.1.order.1,_,_,p,e,fun prev tail => ?_⟩
    rw [eq]
    exact insert_count prev a.1 i j tail

private theorem expand_go (M : Kit) (h : Transfers s A as t B d) (v : Valid s)
    (clean : Clean (names s.1) A) :
    ∃ bs u, Path (Cuts.expand M s A) bs u ∧ Equivalent u (Cuts.expand M t B) ∧
      ∀ prev, count prev (bs.map Prod.fst) ≤ count prev (as.map Prod.fst) + 2*d := by
  induction h with
  | nil => exact ⟨_,_,.nil _,Equivalent.refl _,fun _ => Nat.le_refl _⟩
  | @cons s t w a as A B C d n m choice _ ih =>
    obtain ⟨ok,bs,u,q,h,bound⟩ := expand_step M v m clean choice
    obtain ⟨cs,l,r,g,rem⟩ := ih (m.valid v) ok
    obtain ⟨f,e,hf,sf,rfl⟩ := h.symm
    obtain ⟨ds,out,read⟩ := r.transport hf e
    have z : Equivalent l (rename f e l) := ⟨f,e,hf,sf,rfl⟩
    refine ⟨_,_,q.append out,z.symm.trans g,fun prev => ?_⟩
    rw [List.map_cons,List.map_append,read]
    apply Nat.le_trans (bound prev _)
    rw [count,count]
    have := rem (some a.1)
    omega

/-- §13.2. A path with d single-marker transfers and transport
elsewhere expands with at most ρ + 2d runs. -/
theorem expand_cost (M : Kit) (h : Transfers s A as t B d) (v : Valid s)
    (clean : Clean (names s.1) A) :
    Cost (runs as + 2*d) (Cuts.expand M s A) (Cuts.expand M t B) := by
  obtain ⟨_,_,q,e,le⟩ := expand_go M h v clean
  exact ⟨_,_,q,e,by simpa only [count_runs] using le none⟩

end Transfers

theorem transport (M : Kit) (p : Path s as t) (v : Valid s) (clean : Clean (names s.1) A) :
    Cost (runs as) (Cuts.expand M s A) (Cuts.expand M t A) :=
  Transfers.expand_cost M (Transfers.bare p) v clean

def Quick (s : State) (bound : Nat) : Graph := fun i e j f =>
  ∃ t u a as bs, Path s as t ∧ Move t a u ∧ Path u bs s ∧
    Dart t a i e j f ∧ runs as ≤ bound ∧ runs bs ≤ bound

abbrev Rapid (s : State) := Quick s 32

theorem supported (v : Proper s) : Supported (Rapid s) (names s.1) := by
  rintro i e j f ⟨_,_,_,_,_,p,m,q,d,_⟩
  exact Edges.inside (r := s) ⟨_,_,_,⟨_,p⟩,m,⟨_,q⟩,d⟩ v.1 v.2.1

theorem quick_transfer (M : Kit) (v : Proper s) (clean : Clean (names s.1) A)
    (h : Shift (Quick s k) A B) : Cost (k+3+k) (Cuts.expand M s A) (Cuts.expand M s B) := by
  cases h with
  | one edge sg slot =>
    obtain ⟨t,u,a,as,bs,p,m,q,d,h,g⟩ := edge
    have shift := Shift.one d sg slot
    have path := Transfers.prepend p (.cons m (.give shift) (Transfers.bare q))
    apply (Transfers.expand_cost M path v.1 clean).mono
    have up := runs_append_le as (a::bs)
    have back := runs_append_le [a] bs
    rw [List.singleton_append,show runs [a] = 1 from rfl] at back
    omega

theorem transfer (M : Kit) (v : Proper s) (clean : Clean (names s.1) A)
    (h : Shift (Rapid s) A B) : Cost 67 (Cuts.expand M s A) (Cuts.expand M s B) :=
  quick_transfer M v clean h

theorem fast_plan (M : Kit) (v : Proper s) (clean : Clean (names s.1) A)
    (plan : Plan (Rapid s) n A B) : Cost (n*67) (Cuts.expand M s A) (Cuts.expand M s B) := by
  induction plan with
  | idle => exact (Assembly.zero _).mono (Nat.zero_le _)
  | step one _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact (transfer M v clean one).trans (ih (one.control (supported v) v.1.1 clean).1)

end Qwe.Rauzy.Near
