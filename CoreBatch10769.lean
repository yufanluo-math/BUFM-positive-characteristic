import CoreBatch10750
import Packed743.B0042
import CoreBatch10412
import Packed743.B0033


-- Extended755.E301
section



/-! # The global reciprocity statement from norms and unramified tests -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

open LocalSymbols LocalSymbols.Comparison
open AlgebraicUnits AlgebraicUnits.Chart
attribute [local instance] local_top

/-- The global reciprocity map is tested at one place at a time.
After a finite auxiliary extension in which the action is unramified,
the value at a norm of a prime element is inverse Frobenius. -/
structure GlobalPrimeTests [IsGalois K L] (Z : FieldView K L)
    (r : classes K →* (L ≃ₐ[K] L)) : Prop where
  smooth : IsLocallyConstant r
  onto : Function.Surjective r
  primes : ∀ (v : Place K) (d : Over (O v)),
    (∀ γ : LocalGroup d.S, ResiduePower d.S γ 1 →
      Step.restriction Z ((chart v).2.ρ (d.resHom γ)) = 1) →
    ∀ β : LocalGroup d.S, ResiduePower d.S β (Nat.card (ResidueField d.S)) →
    ∀ (y : d.S) (hy : Irreducible y),
      r (project K (finitePart K (slot v (d.norm (parameterUnit y hy))))) =
        (Step.restriction Z ((chart v).2.ρ (d.resHom β)))⁻¹

/-- The existence part asks only for the subgroup of principal norms. -/
structure NormSubgroups (K : Type u) [Field K] [NumberField K] : Prop where
  reciprocity : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (Z : FieldView K L), commutative K L → ∃ r, GlobalPrimeTests Z r ∧
      ∀ a, r (project K a) = 1 ↔ PrincipalNorm L a
  existence : ∀ D : Subgroup (classes K), D.FiniteIndex → IsClosed (D : Set (classes K)) →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (_ : commutative K L), ∀ a, project K a ∈ D ↔ PrincipalNorm L a
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

open LocalSymbols LocalSymbols.Comparison
open AlgebraicUnits AlgebraicUnits.Chart
attribute [local instance] local_top

theorem GlobalPrimeTests.compatibility [IsGalois K L] (ha : commutative K L)
    {r : classes K →* (L ≃ₐ[K] L)} (h : GlobalPrimeTests Z r)
    (N : P.FiniteNorm) : Artin P Z r := by
  refine ⟨h.smooth,h.onto,?_⟩
  intro v x σ hσ
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := ha }
  obtain ⟨g,hg,he⟩ := Global.abelian (χ:=Step.restriction Z) (restrict_locally Z)
  let χ := g.comp (mapAb (chart v).2.ρ (chart v).2.cont)
  have hc : IsLocallyConstant χ := hg.comp_continuous (continuous_mapAb _ _)
  let μ := r.comp ((project K).comp ((finitePart K).comp (slot v)))
  have t : tests_over (R:=O v) χ μ := by
    intro d hu β hb y hy
    have hI (γ : LocalGroup d.S) (hi : ResiduePower d.S γ 1) :
        Step.restriction Z ((chart v).2.ρ (d.resHom γ)) = 1 := by
      rw [← he]
      exact hu γ hi
    have q := h.primes v d hI β hb y hy
    rw [← he] at q
    exact q
  have m := CompleteSymbol.PrimeTest.identify (A:=P.localMap (O v)) N.prime_test hc t
  rw [← he,hσ]
  exact DFunLike.congr_fun m x
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

open LocalSymbols LocalSymbols.Comparison
open AlgebraicUnits AlgebraicUnits.Chart
attribute [local instance] local_top

theorem NormSubgroups.fixed (h : NormSubgroups K) (N : P.FiniteNorm) :
    NormTheorem P K := by
  have rec (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
      (Z : FieldView K L) (ha : commutative K L) :
      ∃ r, Artin P Z r ∧ ∀ a, r (project K a) = 1 ↔ PrincipalNorm L a := by
    obtain ⟨r,hg,hk⟩ := h.reciprocity L Z ha
    exact ⟨r,hg.compatibility ha N,hk⟩
  refine ⟨rec,?_⟩
  intro D hi hc
  obtain ⟨L,l,t,a,b,ha,he⟩ := h.existence D hi hc
  let Z := FieldView.choose K L
  obtain ⟨r,hg,hk⟩ := rec L Z ha
  refine ⟨L,l,t,a,b,Z,ha,r,hg,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (principal K).range x
  exact (hk y).trans (he y).symm
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E302
section




/-! # The prime tests and uniqueness from the finite idele factors -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

open LocalSymbols LocalSymbols.Comparison
open AlgebraicUnits AlgebraicUnits.Chart
attribute [local instance] local_top

theorem Artin.prime_tests [IsGalois K L] (ha : commutative K L)
    {r : classes K →* (L ≃ₐ[K] L)} (h : Artin P Z r)
    (N : P.FiniteNorm) : GlobalPrimeTests Z r := by
  refine ⟨h.smooth,h.onto,?_⟩
  intro v
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := ha }
  obtain ⟨g,hg,he⟩ := Global.abelian (χ:=Step.restriction Z) (restrict_locally Z)
  let χ := g.comp (mapAb (chart v).2.ρ (chart v).2.cont)
  have hc : IsLocallyConstant χ := hg.comp_continuous (continuous_mapAb _ _)
  have hp : (P.localMap (O v)).PrimeTest := N.prime_test
  have hu (x : (panel v).Fˣ) : r (project K (finitePart K (slot v x))) =
      χ ((P.localMap (O v)).art x) := by
    obtain ⟨σ,hσ⟩ := Global.projection_onto K (P.contribution v x)
    rw [h.compatible v x σ hσ,← he,hσ]
    rfl
  intro d hi β hb y hy
  have hI (γ : LocalGroup d.S) (hg' : ResiduePower d.S γ 1) :
      χ (projection _ (d.resHom γ)) = 1 := by
    have e := hi γ hg'
    rw [← he] at e
    exact e
  have e := hp.tests hc d hI β hb y hy
  rw [hu,← he]
  exact e
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

open LocalSymbols LocalSymbols.Comparison
open AlgebraicUnits AlgebraicUnits.Chart
attribute [local instance] local_top

theorem classes_ext {H : Type u} [CommGroup H] {r s : classes K →* H}
    (hr : IsLocallyConstant r) (hs : IsLocallyConstant s)
    (h : ∀ (v : Place K) (x : (panel v).Fˣ),
      r (project K (finitePart K (slot v x))) = s (project K (finitePart K (slot v x)))) :
    r = s := by
  let f := r.comp (project K)
  let g := s.comp (project K)
  have hf : IsLocallyConstant f := hr.comp_continuous (project_cont K)
  have hg : IsLocallyConstant g := hs.comp_continuous (project_cont K)
  have fe (x) : f (principal K x) = 1 := by
    unfold f
    rw [MonoidHom.comp_apply,
    project_principal,map_one]
  have ge (x) : g (principal K x) = 1 := by
    unfold g
    rw [MonoidHom.comp_apply,
    project_principal,map_one]
  let d := (f.comp (finitePart K)) / (g.comp (finitePart K))
  have hc : IsLocallyConstant d := (hf.comp_continuous (continuous_finitePart K)).div
    (hg.comp_continuous (continuous_finitePart K))
  have hu (v : Place K) (x : (panel v).Fˣ) : slot v x ∈ d.ker :=
    div_eq_one.mpr (h v x)
  have ht := full_unique hf hg fe ge (MonoidHom.ext fun t ↦ div_eq_one.mp
    (show d t = 1 from GlobalArtin.RationalModulus.generated d.ker (hc.isClosed_fiber 1) hu t))
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (principal K).range x
  exact DFunLike.congr_fun ht y
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E303
section


/-! # The equivalent global class field statement with no chosen local maps -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

open LocalSymbols LocalSymbols.Comparison
open AlgebraicUnits AlgebraicUnits.Chart
attribute [local instance] local_top

omit [NumberField L] in
theorem Artin.unique [IsGalois K L] (ha : commutative K L)
    {r s : classes K →* (L ≃ₐ[K] L)} (h : Artin P Z r) (k : Artin P Z s) :
    r = s := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := ha }
  apply classes_ext h.smooth k.smooth
  intro v x
  obtain ⟨σ,hσ⟩ := Global.projection_onto K (P.contribution v x)
  exact (h.compatible v x σ hσ).trans (k.compatible v x σ hσ).symm

theorem NormTheorem.subgroups (h : NormTheorem P K) (N : P.FiniteNorm) :
    NormSubgroups K := by
  constructor
  · intro L _ _ _ _ Z ha
    obtain ⟨r,hg,hk⟩ := h.reciprocity L Z ha
    exact ⟨r,hg.prime_tests ha N,hk⟩
  · intro D hi hc
    obtain ⟨L,l,t,a,b,Z,ha,r,hg,rfl⟩ := h.existence D hi hc
    obtain ⟨s,hs,hk⟩ := h.reciprocity L Z ha
    rw [← hg.unique ha hs] at hk
    exact ⟨L,l,t,a,b,ha,hk⟩

theorem NormSubgroups.iff (N : P.FiniteNorm) : NormSubgroups K ↔ NormTheorem P K :=
  ⟨fun h ↦ h.fixed N,fun h ↦ h.subgroups N⟩
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end
