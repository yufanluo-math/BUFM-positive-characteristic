import Separating
import CoreBatch10086
import CoreBatch10571
import BUFM.FiniteFibre
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Matrix.Composition

/-! # The quotients detecting a nonzero entry are orders over the p-adic integers -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace BUFM.Full
open Module IsLocalRing
open BUFM.Geometry.FiniteResidueNormalization
universe u
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

theorem finite_padic_map [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    (h : maximalIdeal R ≤ (Ideal.span {(p:R)}).radical) :
    ∃ f : ℤ_[p] →+* R, f.Finite := by
  let A := ULift.{u} ℤ_[p]
  let e : A ≃+* ℤ_[p] := ULift.ringEquiv
  haveI := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  haveI := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  haveI := complete e
  haveI : Finite (ResidueField ℤ_[p]) := Finite.of_injective
    (PadicInt.residueField (p:=p)) PadicInt.residueField.injective
  haveI := residue_finite e
  have hm : maximalIdeal A = Ideal.span {(p : A)} := by
    rw [← maximal e.symm, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span,
      Set.image_singleton, map_natCast]
  have hp : (p:R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  obtain ⟨f⟩ := padic_map hp
  have he : Ideal.map f (maximalIdeal A) = Ideal.span {(p:R)} := by
    rw [hm, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : IsLocalHom f := ((local_hom_TFAE f).out 0 2).mpr (by
    rw [he, Ideal.span_le, Set.singleton_subset_iff]
    exact hp)
  have hf := BUFM.Series.finite_radical (f:=f) (by rw [he]; exact h)
  exact ⟨f.comp e.symm.toRingHom, hf.comp (RingHom.Finite.of_surjective _ e.symm.surjective)⟩

theorem free_over_integers [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (reg : ∀ x : R, (p:R)*x = 0 → x = 0) : Module.Free ℤ_[p] R := by
  have aux (n : ℕ) (x : R) (h : (p:R)^n * x = 0) : x = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',mul_assoc] at h
      exact ih (reg _ h)
  haveI : NoZeroSMulDivisors ℤ_[p] R := by
    constructor
    intro z x hx
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    rw [Algebra.smul_def, PadicInt.unitCoeff_spec hz, map_mul, map_pow, map_natCast,
      mul_assoc] at hx
    exact aux _ _ (((PadicInt.unitCoeff hz).isUnit.map (algebraMap ℤ_[p] R)).mul_right_eq_zero.mp hx)
  obtain ⟨m,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R:=ℤ_[p]) (M:=R))
  exact Module.free_of_finite_type_torsion_free hy

theorem padic_matrices [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    {d : R} (h : Detects (p:R) d) :
    ∃ (m : ℕ) (f : R →+* Matrix (Fin m) (Fin m) ℤ_[p]), Function.Injective f := by
  obtain ⟨f,hf⟩ := finite_padic_map (h.radical BUFM.TameGeometry.TensorCompletion.Direct.principal)
  letI := f.toAlgebra
  haveI : Module.Finite ℤ_[p] R := hf
  haveI := free_over_integers h.regular
  let b := Module.finBasis ℤ_[p] R
  exact ⟨_,(Algebra.leftMulMatrix b).toRingHom, Algebra.leftMulMatrix_injective b⟩

end BUFM.Full
end

