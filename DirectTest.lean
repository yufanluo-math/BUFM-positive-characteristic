import CoreBatch10721
import CoreBatch19243






set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
attribute [local instance] ZMod.algebra

/-- A test on the traces of Frobenius elements of everywhere unramified
representations. The subgroup and the first coset may depend on the representation.
No finite image or irreducibility is included in the conclusion. -/
def PrimeTest (k m : ℕ) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
  ∀ (K : Type u) [Field K] [NumberField K], (∃ z : K, IsPrimitiveRoot z m) →
  ∀ (D : Curves.Valuation.{v} p) [CharP D.D p]
    (r : GK K →* GLn n D.D), AdicContinuous r → UnramifiedOutside ∅ r →
    (∀ g, g ∈ congruence r (maximalIdeal D.D ^ k)) →
    (∀ g, GeneralLinearGroup.det (r g) = 1) →
    (∀ (J : Subgroup (GK K)) [J.FiniteIndex] {L : Type v} [Field L]
      (f : D.D →+* L), Function.Injective f →
      matrixSpan (matrices (change f (r.comp ((epsilon K p).ker ⊓ J).subtype))) = ⊤) →
    ∃ (a : GK K) (J : Subgroup (GK K)), IsOpen (J : Set (GK K)) ∧
      ∀ b : GK K, a⁻¹ * b ∈ J → ∀ N : Subgroup (GK K), IsOpen (N : Set (GK K)) →
        ∃ z : Primes.Frobenius K, b⁻¹ * z.φ ∈ N ∧ IsAlgebraic (ZMod p) (r z.φ).val.trace

theorem necessary (k m : ℕ) (H : Statement.{u,v}) : PrimeTest.{u,v} k m := by
  intro p n _ hn K _ _ _ D _ r hr hu _ _ _
  have hf : (Set.range r).Finite := by
    by_contra he
    exact no_blank H p n ⟨⟨K,D,by omega,∅,Set.finite_empty,r,hr,hu,
      torsion_of_away (by intro v hv; cases hv) hu,he⟩,rfl⟩
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine ⟨1,⊤,isOpen_univ,?_⟩
  intro b _ N ho
  obtain ⟨z,_,_,hz⟩ := prime_in_coset K b N ho ∅ ∅ Set.finite_empty Set.finite_empty
  refine ⟨z,hz,periodic_tr ?_⟩
  haveI : Finite r.range := hf.to_subtype
  obtain ⟨d,hd,h⟩ := (isOfFinOrder_of_finite (r.rangeRestrict z.φ)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,congrArg Subtype.val h⟩

theorem sufficient (k m : ℕ) [NeZero m] (H : PrimeTest.{u,v} k m) : Statement.{u,v} := by
  apply forbid laws
  rintro p n _ hn M ⟨U,e⟩
  obtain ⟨V,e',_,hk,hd,hm⟩ := shrink U (hilbert U.K) e k m
  obtain ⟨a,J,ho,h⟩ := H p n hn V.K hm V.D V.r V.cont
    (by rw [← e'];exact V.ram) hk hd (full_cyclo V e' laws M)
  have hf := constants_finite V.D
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (fun he ↦ oscillate V e' laws M a J ho (hf.subset he))
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨N,hN,hb⟩ := avoid_zeros V (a*g.val) hf hx'
  obtain ⟨z,hz,ha⟩ := h (a*g.val) (by rw [inv_mul_cancel_left]; exact g.property) N hN
  exact hb z.φ hz ha

theorem prime_test_iff (k m : ℕ) [NeZero m] :
    Statement.{u,v} ↔ PrimeTest.{u,v} k m := ⟨necessary k m,sufficient k m⟩

end Direct

end BUFM.Theorem13
end




