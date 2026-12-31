import JrRecSemisimple



/-! # Borel subgroups over an algebraically closed field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000

/-- Conjugacy and reduction modulo the radical, in the point formulation
of Borel and Springer, §2.2 and the proof of §2.3. Only the existence of
a quotient morphism with connected solvable kernel is used. -/
structure BorelSpringer.{a} : Prop where
  conjugacy : ∀ {k ι : Type a} [Field k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ L S, geometricBorel H L →
    geometricBorel H S → ∃ x ∈ H, L.map (MulAut.conj x).toMonoidHom = S
  radical : ∀ {k ι : Type a} [Field k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime →
    ∃ (κ : Type a) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ) (f : H →* GL κ k),
      Morphism f ∧ geometricSoluble (pull f ⊥) ∧ Semi f.range

/-- Steinberg, *Regular elements of semisimple algebraic groups*,
introduction and §2.7(a) with the semisimple element equal to one. -/
structure Steinberg.{a} : Prop where
  cover : ∀ {k ι : Type a} [Field k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → Semi H →
    ∀ x : H, ∃ B, geometricBorel H B ∧ x.val ∈ B
  product : ∀ {k ι : Type a} [Field k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → Semi H →
    ∃ C : Subgroup (GL ι k), hull C = C ∧ (equations C).IsPrime ∧ C ≤ H ∧
      C ≤ Subgroup.centralizer (H : Set (GL ι k)) ∧
      ∀ x : H, ∃ y ∈ commutator H, ∃ t ∈ C, x.val = y.val*t

theorem structural (b : BorelSpringer.{u}) (s : Steinberg.{u}) : StructuralTheorems.{u} where
  conjugate := by
    intro k ι _ _ _ _ _ H hc hp L S hL hS
    obtain ⟨x,hx,rfl⟩ := b.conjugacy H hc hp L S hL hS
    exact ⟨x,hx,Subgroup.comap_map_eq_self_of_injective (MulAut.conj x).injective L⟩
  cover := by
    intro k ι _ _ _ _ _ H hc hp a ha
    obtain ⟨κ,_,_,_,f,hf,hk,hs⟩ := b.radical H hc hp
    obtain ⟨hz,ho⟩ := hf.image hc hp
    obtain ⟨B,hB,hx⟩ := s.cover f.range hz ho hs (f.rangeRestrict ⟨a,ha⟩)
    exact ⟨pull f B,(hf.regular.quotient hc).borel hk hB,(at_pull f B ⟨a,ha⟩).mpr hx⟩
  perfect := by
    intro k ι _ _ _ _ _ H hc hp L hL
    obtain ⟨κ,_,_,_,f,hf,hk,hs⟩ := b.radical H hc hp
    obtain ⟨hz,ho⟩ := hf.image hc hp
    exact perfect_quotient hk (hs.perfect (s.product f.range hz ho hs)) hL

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.structural
