import Qwe.BackBoard

/-!
# Paths, slot boundaries and orientation in §4.4

The list of vertices contains both endpoints. A slot spelling the
empty word therefore has one vertex. Matching two copies of a word
pairs the vertices and edges in order, preserving both intrinsic tips.
-/

namespace Qwe.Dual

variable {g : Graph} {a b c e x : Nat} {d : Bool}
    {w u : List Signed.Letter} {vs es : List Nat}

namespace Track

theorem snoc (p : Track g a b w vs es)
    (nm : g.name e = x) (l : g.tip e d = b) (r : g.tip e (!d) = c) :
    Track g a c (w ++ [(x,d)]) (vs ++ [c]) (es ++ [e]) := by
  induction p with
  | single => exact .step nm l r (.single _)
  | step h h₁ h₂ _ ih => exact .step h h₁ h₂ (ih l)

theorem reverse (p : Track g a b w vs es) :
    Track g b a (Signed.bar w) vs.reverse es.reverse := by
  induction p with
  | single => exact .single _
  | @step a b c x e d w v t h l r _ ih =>
    have h' : g.tip e (!(!d)) = a := by simpa
    have q := ih.snoc h r h'
    simpa only [Signed.bar, List.reverse_cons, List.map_append, List.map_singleton] using q

/-- Split at the next explicit edge. Neither endpoint belongs to
    both slots. Each endpoint is retained by the adjacent slot. -/
theorem split (p : Track g a c (w ++ (x,d)::u) vs es) :
    ∃ b t e v₁ v₂ e₁ e₂,
      vs = v₁ ++ v₂ ∧ es = e₁ ++ e::e₂ ∧
      Track g a b w v₁ e₁ ∧ g.name e = x ∧ g.tip e d = b ∧ g.tip e (!d) = t ∧
      Track g t c u v₂ e₂ := by
  induction w generalizing a vs es with
  | nil =>
    cases p with
    | step h l r tail => exact ⟨_,_,_,[_],_,[],_,rfl,rfl,.single _,h,l,r,tail⟩
  | cons q w ih =>
    obtain ⟨y,s⟩ := q
    cases p with
    | step h l r tail =>
      obtain ⟨b,t,e,v₁,v₂,e₁,e₂,rfl,rfl,q,nm,vl,vr,z⟩ := ih tail
      exact ⟨b,t,e,_::v₁,v₂,_::e₁,e₂,rfl,rfl,.step h l r q,nm,vl,vr,z⟩

end Track

structure Binding (g : Graph) (v₁ v₂ e₁ e₂ : List Nat) (F G : List Link) : Prop where
  srcV : v₁.Perm (F.map Prod.fst)
  tgtV : v₂.Perm (F.map Prod.snd)
  srcE : e₁.Perm (G.map Prod.fst)
  tgtE : e₂.Perm (G.map Prod.snd)
  hit : ∀ p ∈ G, g.name p.1 = g.name p.2 ∧ ∀ b, (g.tip p.1 b,g.tip p.2 b) ∈ F

namespace Binding

variable {v₁ v₂ v₃ v₄ e₁ e₂ e₃ e₄ : List Nat} {F G R S : List Link}

theorem empty : Binding g [] [] [] [] [] [] := ⟨.rfl,.rfl,.rfl,.rfl,by simp⟩

theorem append (a : Binding g v₁ v₂ e₁ e₂ F G) (b : Binding g v₃ v₄ e₃ e₄ R S) :
    Binding g (v₁ ++ v₃) (v₂ ++ v₄) (e₁ ++ e₃) (e₂ ++ e₄) (F ++ R) (G ++ S) := by
  constructor
  · rw [List.map_append]; exact a.srcV.append b.srcV
  · rw [List.map_append]; exact a.tgtV.append b.tgtV
  · rw [List.map_append]; exact a.srcE.append b.srcE
  · rw [List.map_append]; exact a.tgtE.append b.tgtE
  · intro p hp
    rcases List.mem_append.mp hp with ha | hb
    · exact ⟨(a.hit p ha).1,fun i => List.mem_append_left _ ((a.hit p ha).2 i)⟩
    · exact ⟨(b.hit p hb).1,fun i => List.mem_append_right _ ((b.hit p hb).2 i)⟩

end Binding

theorem Track.bind {a' b' : Nat} {vs' es' : List Nat}
    (p : Track g a b w vs es) (q : Track g a' b' w vs' es') :
    ∃ F G, Binding g vs vs' es es' F G ∧ (a,a') ∈ F ∧ (b,b') ∈ F := by
  induction p generalizing a' vs' es' with
  | single a =>
    cases q
    exact ⟨[(_,_)],[],⟨.rfl,.rfl,.rfl,.rfl,by simp⟩,by simp,by simp⟩
  | @step a u b x e d w vs es nm l r _ ih =>
    cases q with
    | @step _ u' _ _ e' _ _ vs' es' nm' l' r' tail =>
      obtain ⟨F,G,h,hf,hl⟩ := ih tail
      refine ⟨(a,a')::F,(e,e')::G,⟨.cons _ h.srcV,.cons _ h.tgtV,.cons _ h.srcE,
        .cons _ h.tgtE,?_⟩,List.mem_cons_self,List.mem_cons_of_mem _ hl⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨nm.trans nm'.symm,?_⟩
        intro s
        change (g.tip e s,g.tip e' s) ∈ _
        by_cases eq : s = d
        · rw [eq,l,l']; exact List.mem_cons_self
        · have eq : s = !d := by cases s <;> cases d <;> simp_all
          rw [eq,r,r']; exact List.mem_cons_of_mem _ hf
      · exact ⟨(h.hit p hp).1,fun i => List.mem_cons_of_mem _ ((h.hit p hp).2 i)⟩

end Qwe.Dual
