import UniformKernel
import Thm13Statement

/-!
# Boston's conjecture over all pro-p rings from the two coefficient tests

This theorem is independent of the proof of the positive-characteristic case.
The rational test is the restriction of UFM to Q_p-valued representations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace BUFM.Full
open IsLocalRing Matrix Reduction BUFM.Theorem13
open scoped PositiveBG.Boston
universe u v

/-- The restriction of UFM to Q_p-valued representations in all finite dimensions. -/
def ArithmeticTest : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (S : Set (Prime K)), S.Finite → away S p → RationalTest (GKS S) p

/-- Conjecture 1.2, with no characteristic restriction on the coefficient ring. -/
def Boston : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (S : Set (Prime K)), S.Finite → away S p →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p],
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ), 1 ≤ n → ∀ ρ : GKS S →* GLn n A, Continuous ρ → (Set.range ρ).Finite

theorem finite_map {G H L : Type*} [Group G] [Group H] [Group L]
    (f : H →* L) (r : G →* H)
    (hk : (f.comp r).ker = r.ker) (hf : (Set.range (f.comp r)).Finite) :
    (Set.range r).Finite := by
  change (Set.range (f ∘ r)).Finite at hf
  rw [Set.range_comp] at hf
  apply hf.of_finite_image
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ he
  have hi : g⁻¹*h ∈ (f.comp r).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    exact he
  rw [hk,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hi
  exact hi

theorem of_tests (hP : BUFM.Theorem13.Statement.{u,v}) (hQ : ArithmeticTest.{u}) :
    Boston.{u,v} := by
  intro K _ _ p _ S hS ha A _ _ _ _ _ _ n hn r hr
  have h := (PositiveBG.Boston.adic_iff r).mp hr
  obtain ⟨e,he,hk⟩ := uniform_kernel (hQ K p S hS ha) A
  let I := Ideal.span {(p:A)^e}
  have hp : (p:A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hi : I ≠ ⊤ := by
    apply ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.pow_mem_of_mem _ hp _ (by omega)
  let B := A ⧸ I
  let q := Ideal.Quotient.mk I
  haveI : Nontrivial B := Ideal.Quotient.nontrivial hi
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' q hq
  haveI := IsLocalHom.of_surjective q hq
  haveI := Curves.quot_complete q hq
  haveI := Finite.of_surjective _ (Curves.surj_residue q hq)
  haveI := charP_of_injective_ringHom (ResidueField.map q).injective p
  have hc : ringChar B ≠ 0 := by
    have hd : ringChar B ∣ p^e := by
      apply ringChar.dvd
      rw [← map_natCast q,Nat.cast_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hd
  have ht := change_continuous h (Curves.map_local q)
  have hf := hP K p S hS ha B hc n hn (change q r) ((PositiveBG.Boston.adic_iff _).mpr ht)
  exact finite_map (GeneralLinearGroup.map q) r (hk n r h) hf

end BUFM.Full
end

