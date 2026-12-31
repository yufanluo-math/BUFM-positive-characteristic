import CoreBatch19350
import CoreBatch19239


-- JacReciprocity
section


/-! # The unramified factor of a split Jacobi eigenspace

The desired value at a general Frobenius is stated as the power identity
`at_power`. All global and local reciprocity laws below are proved in the
imports. The correction uses geometric Frobenius for the character on
ideals and arithmetic Frobenius for Witt vectors. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open PlaceRing.DirectArtin FiniteComparison FiniteExtensions Independent Single
open Infinity.Global Infinity.Global.NormClasses Infinity.Global.NormClasses.Fundamental CyclicBound

theorem density (K : Type u) [Field K] [NumberField K] : Chebotarev K :=
  (BUFM.Theorem13.chebotarev K).quotients

def reciprocity (hn : Nonreal K) :
    ArtinCompatibility normalizedSymbols.complete.every.theorems.fields.allFields.family.weilSystem K := by
  let d : EveryField.{u} := normalizedSymbols.complete.every
  have T := d.theorems.fields.test
  have b := allQuotients (FiniteArtin.toGlobal d (global_transfer d))
  have H : ∀ (F : Type u) [Field F] [NumberField F],
      NormTheorem d.theorems.fields.allFields F :=
    fun F _ _ ↦ ((b F).normGroups T).fixed T.norm
  exact (LocalSymbols.assembled
    (Infinity.Global.finite (forget H)) density K).system.imaginary hn
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} (B : LocalEmbeddings K P)
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R} (X : ArtinCompatibility W K)
variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)
open ArtinCoordinates General
variable {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {τ ξ : K →ₐ[ℚ] E}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
variable (hs : m ∣ p-1) (hc : Fintype.card J = m) (t : Characters J m)

variable (hm : 2 < m) (hcnd : General.Indices.conductor m)
    (D : Chebotarev K) (μ : GK K →* ℤ_[p]ˣ)
include hs in
theorem outside_modulus (hv : Primes.below v = p) : v ∉ atPrime K (m^2) := by
  have hmp : m < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := (Fact.out : p.Prime).one_lt; omega) hs)
    (Nat.sub_lt (Fact.out : p.Prime).pos (by decide))
  intro h
  have e := Ideal.Quotient.eq_zero_iff_mem.mpr (show ((m^2:ℕ) : 𝓞 K) ∈ v.val from h)
  rw [map_natCast,ringChar.spec] at e
  change Primes.below v ∣ m ^ 2 at e
  rw [hv] at e
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hmp ((Fact.out : p.Prime).dvd_of_dvd_pow e)

include hz hs hc X A hA hB D hm hcnd in
theorem corrected_values
    {S : Set (Place K)} (hμ : matching (ideal_jac τ t.prop.2) μ S)
    (hμc : Continuous μ) (hS : S.Finite)
    (z : Primes.Frobenius K) (hv : P.atField τ.toRingHom = z.v) :
    (∀ g, InertiaAt z.w g → twisted μ (Ground.index t).toNat g = 1) ∧
    scalar p E (twisted μ (Ground.index t).toNat z.φ⁻¹) =
      (ideal_jac τ t.prop.2 * inverseNorm K E ^ (Ground.index t).toNat) (primeIdeal z.v) := by
  let n := (Ground.index t).toNat
  have hw := corrected_flat (τ:=τ) hz hs hc t P
  rw [hv] at hw
  obtain ⟨hi,hf⟩ := values_at_flat B X A hA hB D (ρ:=(scalar p E).comp (twisted μ n)) (pow_ne_zero 2 (NeZero.ne m))
    (shift hz hm (infinity_jac hz τ t.prop.2 hcnd hm) n)
    ((scalar_continuous A hA).comp (twisted_continuous μ n hμc))
    (hS.union (finite_modulus (Fact.out : p.Prime).ne_zero K)) (twists_on_primes μ n hμ) z
    (outside_modulus hs (by rw [← hv]; exact P.over_l τ.toRingHom)) hw
  refine ⟨fun g hg => scalar_injective (E:=E) ?_,hf⟩
  rw [map_one]
  exact hi g hg


end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open RealCohomology.IntegralPencil.PrimeAction

theorem coefficient_field (p : ℕ) [Fact p.Prime] :
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (_ : IsAlgClosed E)
      (_ : Algebra ℤ_[p] E) (_ : TopologicalSpace E) (_ : T2Space E)
      (_ : IsTopologicalRing E) (_ : Algebra.IsAlgebraic ℤ_[p] E)
      (A : AdicField (algebraMap ℤ_[p] E)), RayAvatar.SmallBalls A := by
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify.toRingHom
  obtain ⟨γ⟩ := comparison_exists V.D
  letI := Valued.mk' γ.A.valuation
  letI := ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[p] (Closure V.D) := closed_point κ
  obtain ⟨_,A,hA⟩ := RayAvatar.practical
    (AlgebraicComparison.localField V κ γ (RingEquiv.refl _))
  exact ⟨Closure V.D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,A,hA⟩

variable [Algebra ℤ_[p] E] (P : AdicPlace p E)
theorem choose_above (z : Primes.Frobenius K) (hv : Primes.below z.v = p) :
    ∃ τ : K →ₐ[ℚ] E, P.atField τ.toRingHom = z.v := by
  let v : PointAt K p := ⟨z.v,z.w,hv,z.frob.1⟩
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] E)).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := OrdinaryGrading.finite v
  let s : LocalEmb v E := IsAlgClosed.lift
  exact ⟨OrdinaryGrading.restrict v s,prime_restrict v P s⟩

theorem coeff_integer (x : ℤ_[p]) :
    coeff (algebraMap ℤ_[p] E) (algebraMap ℤ_[p] ℚ_[p] x) = algebraMap ℤ_[p] E x :=
  IsFractionRing.lift_algebraMap _ _

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified

theorem positive_log (hv : Primes.below v = p) : Nat.log p (Primes.norm v) ≠ 0 := by
  have h : 1 < Primes.norm v := by
    haveI := res_max v
    letI := Ideal.Quotient.field v.val
    haveI := res_finite v
    letI := Fintype.ofFinite (residueAt v)
    change 1 < Nat.card (residueAt v)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  intro h₀
  have := norm_from_log v hv
  rw [h₀,pow_zero] at this
  omega

theorem unit_of_power (x : ℚ_[p]) (b : ℤ_[p]ˣ) {f : ℕ} (hf : f ≠ 0)
    (h : x ^ f = algebraMap ℤ_[p] ℚ_[p] b.val) :
    ∃ a : ℤ_[p]ˣ, b = a ^ f ∧ algebraMap ℤ_[p] ℚ_[p] a.val = x := by
  have hc : ‖x‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hf).mp
    rw [← norm_pow,h,PadicInt.algebraMap_apply,← PadicInt.norm_def,PadicInt.norm_units]
  let y : ℤ_[p] := ⟨x,hc.le⟩
  have i : IsUnit y := PadicInt.isUnit_iff.mpr hc
  refine ⟨i.unit,Units.ext ?_,rfl⟩
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [Units.val_pow_eq_pow_val,map_pow]
  exact h.symm

variable [Algebra ℤ_[p] E]

theorem split_unit (x : ℚ_[p]) (b : ℤ_[p]ˣ) (hv : Primes.below v = p)
    (n : ℕ) (h : (scalar p E b).val =
      coeff (algebraMap ℤ_[p] E) x ^ Nat.log p (Primes.norm v) * (Primes.norm v : E)⁻¹ ^ n) :
    ∃ a : ℤ_[p]ˣ, b = a ^ Nat.log p (Primes.norm v) ∧ x = eigenvalue a n := by
  have hh : (x * ((p:ℚ_[p])⁻¹)^n)^Nat.log p (Primes.norm v) =
      algebraMap ℤ_[p] ℚ_[p] b.val := by
    apply (coeff (algebraMap ℤ_[p] E)).injective
    rw [coeff_integer,map_pow,map_mul,map_pow,map_inv₀,map_natCast,mul_pow,pow_right_comm,
      inv_pow,← Nat.cast_pow,norm_from_log v hv]
    exact h.symm
  obtain ⟨a,ha,hx⟩ := unit_of_power _ b (positive_log hv) hh
  refine ⟨a,ha,?_⟩
  have h₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [eigenvalue,hx,mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero n h₀),mul_one]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified

variable (z : Primes.Frobenius K) (μ : GK K →* ℤ_[p]ˣ) (n : ℕ)
def unram : decomp z.w →* ℤ_[p]ˣ := ((twisted μ n).comp (decomp z.w).subtype)⁻¹

theorem weight_cancels {h : Primes.below z.v = p}
    (d : Position (localPoint z h)) (g : decomp z.w) :
    algebraMap ℤ_[p] ℚ_[p] (μ g.val).val * multiplier d (unram z μ n) n g = 1 := by
  have he : (localEpsilon d.lift g).val =
      algebraMap ℤ_[p] ℚ_[p] (epsilon K p g.val).val := by
    change algebraMap ℤ_[p] ℚ_[p] (Hodge.TateFixed.χ (d.lift g)).val = _
    rw [d.cyclotomic]
  have hu : μ g.val * (unram z μ n g * (epsilon K p g.val) ^ n) = 1 := by
    change μ g.val * ((μ g.val * (epsilon K p g.val)^n)⁻¹ * _) = 1
    rw [mul_comm (_⁻¹ : ℤ_[p]ˣ),← mul_assoc,mul_inv_cancel]
  rw [multiplier,he,← map_pow,← map_mul,← map_mul,← Units.val_pow_eq_pow_val,← Units.val_mul,
    ← Units.val_mul,hu,Units.val_one,map_one]

theorem character_at (a : ℤ_[p]ˣ)
    (hc : Continuous μ) (hi : ∀ g, InertiaAt z.w g → twisted μ n g = 1)
    (hv : twisted μ n z.φ⁻¹ = a ^ Nat.log p (Primes.norm z.v)) :
    characterAt (z:=z) (unram z μ n) a := by
  haveI := top_units ℤ_[p]
  refine ⟨Units.continuous_val.comp (((twisted_continuous μ n hc).comp
    (continuous_subtype_val (p:=fun x : GK K => x ∈ decomp z.w))).inv),?_,?_⟩
  · intro g hg
    change (twisted μ n g.val)⁻¹ = 1
    rw [hi _ hg,inv_one]
  · change (twisted μ n z.φ)⁻¹ = _
    rw [← map_inv,hv]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open ArtinCoordinates General
variable [Algebra ℤ_[p] E] {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {τ ξ : K →ₐ[ℚ] E}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
variable (hs : m ∣ p-1) (hc : Fintype.card J = m) (t : Characters J m)

variable (hm : 2 < m) (hcnd : General.Indices.conductor m)
    (μ : GK K →* ℤ_[p]ˣ) 
    (z : Primes.Frobenius K) (hv : Primes.below z.v = p)

include hz hm in
theorem imaginary : Nonreal K := by
  intro φ
  refine ⟨ζ,?_⟩
  intro he
  have hx : IsPrimitiveRoot (φ ζ) m :=
    (hz.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)).map_of_injective φ.injective
  have hy := RealLift.circle (NeZero.ne m) _ hx.pow_eq_one
  rw [he,← sq] at hy
  exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) (hx.dvd_of_pow_eq_one 2 hy))

def at_power (τ : K →ₐ[ℚ] E) (x : ℚ_[p]) : Prop :=
  (ideal_jac τ t.prop.2 (primeIdeal z.v)).val =
    coeff (algebraMap ℤ_[p] E) x ^ Nat.log p (Primes.norm z.v)

variable [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (P : AdicPlace p E)

include hz hs hc hm hcnd hv A hA in
theorem local_result {S : Set (Place K)} (hμ : matching (ideal_jac τ t.prop.2) μ S)
    (hμc : Continuous μ) (hS : S.Finite) (hp : P.atField τ.toRingHom = z.v)
    (x : ℚ_[p]) (hx : at_power t z τ x) :
    ∃ a : ℤ_[p]ˣ, characterAt (z:=z) (unram z μ (Ground.index t).toNat) a ∧
      x = eigenvalue a (Ground.index t).toNat := by
  obtain ⟨B,hB⟩ := choose_maps (K:=K) P
  obtain ⟨hi,hf⟩ := corrected_values B (reciprocity (imaginary hz hm)) A hA hB hz hs hc t hm hcnd
    (density K) μ hμ hμc hS z hp
  have h₁ := congrArg Units.val hf
  unfold at_power at hx
  rw [shifted_value,hx] at h₁
  obtain ⟨a,ha,h₀⟩ := split_unit x _ hv (Ground.index t).toNat h₁
  exact ⟨a,character_at z μ _ a hμc hi ha,h₀⟩

end Local
end Jacobi
end BUFM.PoleProof
end





end


-- JacNormPower
section



/-! # The split prime-field scalar at a general prime over p

Reduction in the coefficient field identifies the lifted power-residue
character with the norm pullback. Hasse–Davenport then gives the exact
power, including the unit and the sign. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}
open General BUFM.Dwork.Fermat
variable {L : Type u} [Field L] [Fintype L] [Algebra F L]
    {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

def traceChar (L : Type u) [Field L] [Fintype L] [Algebra F L] (ψ : AddChar F Ω) :=
  ψ.compAddMonoidHom (Algebra.trace F L).toAddMonoidHom

theorem trace_primitive (L : Type u) [Field L] [Fintype L] [Algebra F L] {ψ : AddChar F Ω}
    (h : ψ.IsPrimitive) : (traceChar L ψ).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro e
  obtain ⟨x,hx⟩ := nontrivial ψ h
  obtain ⟨y,hy⟩ := Algebra.trace_surjective F L (-x)
  have he : ψ (Algebra.trace F L y) = 1 := DFunLike.congr_fun e y
  exact hx (hy ▸ he)

variable (X : AddChar (ZMod m) (MulChar F Ω)) (Y : AddChar (ZMod m) (MulChar L Ω))
    (h : ∀ b x, Y b x = X b (Algebra.norm F x))

include h in
theorem gauss_lift {ψ : AddChar F Ω} (hψ : ψ.IsPrimitive) (b : ZMod m) :
    gauss Y (traceChar L ψ) b = gauss X ψ b ^ finrank F L := by
  rw [General.normalized Y (trace_primitive L hψ),General.normalized X hψ,← neg_neg
      ((-gaussSum (X b) ψ)^finrank F L),← lifting (X b) ψ L hψ]
  simp only [gaussSum,h]
  rfl

include h in
theorem jacobi_lift (hs : ∑ i, s i = 0) :
    General.jac Y s = General.jac X s ^ finrank F L := by
  obtain ⟨ψ,hψ⟩ := exists_primitive F Ω
  apply mul_right_cancel₀ (show (Fintype.card L:Ω) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [General.quotient Y hs (trace_primitive L hψ),Module.card_eq_pow_finrank (K:=F),
    Nat.cast_pow,← mul_pow,General.quotient X hs hψ,← Finset.prod_pow]
  exact prod_congr rfl fun i _ => gauss_lift X Y h hψ (s i)

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}
open General BUFM.Dwork.Fermat
variable {L : Type u} [Field L] [Fintype L] [Algebra F L]
    {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

theorem norm_exponent (d : m ∣ Fintype.card F - 1) (x : L) :
    algebraMap F L ((Algebra.norm F x)^((Fintype.card F-1)/m)) =
      x^((Fintype.card L-1)/m) := by
  have he : Fintype.card F - 1 ∣ Fintype.card L - 1 := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=L)]
    simpa using nat_sub_dvd_pow_sub_pow (Fintype.card F) 1 (finrank F L)
  rw [map_pow,FiniteField.algebraMap_norm_eq_pow,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    ← pow_mul]
  congr 1
  apply Nat.eq_div_of_mul_eq_left (NeZero.ne m)
  rw [mul_assoc,Nat.div_mul_cancel d,Nat.div_mul_cancel he]

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {w : PrimeOf K} (hv : P.atField τ.toRingHom = primeOf w)

theorem root_congruent {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) [h : I.IsPrime]
    (hm : (m:R) ∉ I) {u : R} (hu : u^m = 1) (h₀ : u-1 ∈ I) : u = 1 := by
  apply General.roots_inj
    ((algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)) _ hu (one_pow _)
  · rw [RingHom.comp_apply,RingHom.comp_apply,(Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr h₀]
  · rw [← map_natCast ((algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)),
      RingHom.comp_apply,map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hm

theorem integer_congruent (P : AdicPlace p E) (z : ℤ_[p]) :
    (Ideal.Quotient.mk P.P) (algebraMap ℤ_[p] (integralClosure ℤ_[p] E) z) =
      ((PadicInt.toZMod z).val : ↥(integralClosure ℤ_[p] E) ⧸ P.P) := by
  have h : z-((PadicInt.toZMod z).val : ℤ_[p]) ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  rw [← map_natCast (Ideal.Quotient.mk P.P),Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    ← map_natCast (algebraMap ℤ_[p] (integralClosure ℤ_[p] E)),← map_sub]
  exact P.P.mem_of_dvd (by
    have he := map_dvd (algebraMap ℤ_[p] (integralClosure ℤ_[p] E)) h
    rw [map_natCast] at he; exact he) P.above

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {w : PrimeOf K} (hv : P.atField τ.toRingHom = primeOf w)

include hv in
theorem modulus (h : Regular m (General.red w)) : (m : ↥(integralClosure ℤ_[p] E)) ∉ P.P := by
  intro hh
  have h₀ : (m:𝓞 K) ∈ (P.atField τ.toRingHom).val := by
    change AdicPlace.integers (ℓ:=p) τ.toRingHom (m:𝓞 K) ∈ P.P
    rw [map_natCast]
    exact hh
  rw [hv] at h₀
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr (show (m:𝓞 K) ∈ w.asIdeal from h₀)
  rw [map_natCast] at he
  exact h.nonzero he

include hv in
theorem lift_unique (h : Regular m (General.red w)) (z : ℤ_[p]) (x : 𝓞 K)
    (hx : x^m = 1) (hz : (algebraMap ℤ_[p] E z)^m = 1)
    (he : General.red w x * ((PadicInt.toZMod z).val : General.kappa w) = 1) :
    τ x * algebraMap ℤ_[p] E z = 1 := by
  let R := ↥(integralClosure ℤ_[p] E)
  let i := AdicPlace.integers (ℓ:=p) τ.toRingHom
  let q := Ideal.Quotient.mk P.P
  let a := (PadicInt.toZMod z).val
  have h₁ : x * a - 1 ∈ (P.atField τ.toRingHom).val := by
    rw [hv]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,map_natCast,map_one,sub_eq_zero]
    exact he
  have h₂ : i x * (a:R) - 1 ∈ P.P := by
    change i (x*(a : 𝓞 K) - (1:𝓞 K)) ∈ P.P at h₁
    rwa [map_sub,map_mul,map_natCast,map_one] at h₁
  have h₃ : i x * algebraMap ℤ_[p] R z - 1 ∈ P.P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,integer_congruent,← map_natCast q,
      ← map_mul,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h₂
  have h₄ : (i x * algebraMap ℤ_[p] R z)^m = 1 := by
    rw [mul_pow,← map_pow,hx,map_one,one_mul]
    apply Subtype.ext
    change (algebraMap R E ((algebraMap ℤ_[p] R z)^m)) = _
    rw [map_pow]
    exact hz
  haveI := P.prime
  have eq := root_congruent P.P (modulus hv h) h₄ h₃
  exact congrArg Subtype.val eq

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {w : PrimeOf K} (hv : P.atField τ.toRingHom = primeOf w)
open BUFM.Dwork.Fermat
variable {F M B : Type u} [Field F] [Fintype F] [Field M] [Field B]
    (e : F ≃+* ZMod p) (j : M →+* E) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (r : F →+* B) (d : m ∣ Fintype.card F-1)
    (ha : Jacobi.goodReduction e j ρ r d (algebraMap ℤ_[p] E))
    [Algebra F (General.kappa w)] (h : General.Regular m (General.red w))

include d in
theorem norm_product (x : (General.kappa w)ˣ) :
    let y := Units.map (Algebra.norm F) x
    General.red w (h.lift x) * ((e ((y^((Fintype.card F-1)/m))⁻¹).val).val : General.kappa w) = 1 := by
  intro y
  let t := y^((Fintype.card F-1)/m)
  have he : ((e (t⁻¹).val).val : General.kappa w) = algebraMap F (General.kappa w) (t⁻¹).val := by
    rw [← map_natCast (algebraMap F (General.kappa w))]
    congr 1
    apply e.injective
    rw [map_natCast,ZMod.natCast_zmod_val]
  rw [he,Units.val_inv_eq_inv_val,map_inv₀]
  have hm : algebraMap F (General.kappa w) t.val = General.red w (h.lift x) := by
    change algebraMap F (General.kappa w) ((Algebra.norm F x.val)^((Fintype.card F-1)/m)) = _
    rw [Lifting.norm_exponent d,h.image]
  rw [← hm,mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap F (General.kappa w)).injective).mpr t.ne_zero)]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {w : PrimeOf K} (hv : P.atField τ.toRingHom = primeOf w)
open BUFM.Dwork.Fermat
variable {F M B : Type u} [Field F] [Fintype F] [Field M] [Field B]
    (e : F ≃+* ZMod p) (j : M →+* E) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (r : F →+* B) (d : m ∣ Fintype.card F-1)
    (ha : Jacobi.goodReduction e j ρ r d (algebraMap ℤ_[p] E))
    [Algebra F (General.kappa w)] (h : General.Regular m (General.red w))

include hv ha in
theorem tag_value (x : (General.kappa w)ˣ) :
    Fermat.kappa j ρ (tag r d (Algebra.norm F x.val)) = τ (h.lift x) := by
  let y := Units.map (Algebra.norm F) x
  obtain ⟨z,hz,hz'⟩ := ha y
  let u := ρ.symm (tag r d y.val)
  have hp : u.val.val ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val,(mem_rootsOfUnity m _).mp u.prop,Units.val_one]
  have he : (algebraMap ℤ_[p] E z) ^ m = 1 := by
    rw [← hz,← map_pow,show ((ρ.symm (tag r d y.val)).val.val)^m = 1 from hp,map_one]
  have hl := lift_unique hv h z (h.lift x) (h.root_lift x) he (by
    rw [hz']; exact norm_product e d h x)
  change j (u.val⁻¹).val = _
  rw [Units.val_inv_eq_inv_val,map_inv₀,show j u.val.val = _ from hz]
  exact inv_eq_of_mul_eq_one_left hl

include hv ha in
theorem orbital_value (b : ZMod m) (x : General.kappa w) :
    h.char (τ.toRingHom.comp (General.inc K)) b x =
      orbit r d (Fermat.kappa j ρ) b (Algebra.norm F x) := by
  by_cases hx : x = 0
  · simp [hx,MulChar.map_zero]
  let y : (General.kappa w)ˣ := Units.mk0 x hx
  change h.char _ _ y.val = single r d (Fermat.kappa j ρ) b (Units.map (Algebra.norm F) y).val
  rw [h.eval,single_unit]
  change _ = Fermat.kappa j ρ (tag r d (Algebra.norm F y.val) ^ b.val)
  rw [map_pow,tag_value hv e j ρ r d ha h]
  rfl

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {w : PrimeOf K} (hv : P.atField τ.toRingHom = primeOf w)
open BUFM.Dwork.Fermat
variable {F M B : Type u} [Field F] [Fintype F] [Field M] [Field B]
    (e : F ≃+* ZMod p) (j : M →+* E) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (r : F →+* B) (d : m ∣ Fintype.card F-1)
    (ha : Jacobi.goodReduction e j ρ r d (algebraMap ℤ_[p] E))
    [Algebra F (General.kappa w)] (h : General.Regular m (General.red w))
open BUFM.Dwork.DualPair.Integral.Diagonal BUFM.Control.Adeles.Pieces
open BUFM.PositiveBG.RealCohomology.Descent
variable {J : Type u} [Fintype J] (t : Characters J m)

theorem jacobi_at (τ : K →ₐ[ℚ] E) :
    (ideal_jac τ t.prop.2 (primeIdeal (primeOf w))).val =
      General.jac (h.char (τ.toRingHom.comp (General.inc K))) t.val := by
  rw [jac_spec τ t.prop.2 h,General.jac,← h.eval_N]
  rfl

include hv ha h in
theorem extension :
    (ideal_jac τ t.prop.2 (primeIdeal (primeOf w))).val =
      General.jac (orbit r d (Fermat.kappa j ρ)) t.val ^ finrank F (General.kappa w) := by
  rw [jacobi_at h t τ]
  exact Lifting.jacobi_lift _ _ (orbital_value hv e j ρ r d ha h) t.prop.2

variable [IsAlgClosed B]
open Fermat
include e in
theorem split_jac (ho : Odd m) (hc : Fintype.card J = m) :
    General.jac (orbit r d (Fermat.kappa j ρ)) t.val = Jacobi.scalar j ρ p t := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos m)
  obtain ⟨ψ,hψ⟩ := exists_primitive F E
  have hp : Fintype.card F = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  have H := gauss_coeff r d _ (faithful j ρ) t.prop.1 t.prop.2 hψ (kappa_value j ρ t.val)
    (ambient m p)
  rw [← General.quotient _ t.prop.2 hψ,hp,hc,ho.neg_one_pow, neg_one_mul,neg_mul_neg] at H
  change (p:E) * Fourier.coeff (fun g => (middle p (change J ρ g) : E))
    (Diamond.value (label j t.val)) = _ at H
  have hG : (Fintype.card (J → rootsOfUnity m M) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hp' : (p:E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Jacobi.scalar,eq_div_iff hG]
  apply mul_left_cancel₀ hp'
  rw [H]
  ring

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {w : PrimeOf K} (hv : P.atField τ.toRingHom = primeOf w)
open BUFM.Dwork.Fermat
variable {F M B : Type u} [Field F] [Fintype F] [Field M] [Field B]
    (e : F ≃+* ZMod p) (j : M →+* E) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (r : F →+* B) (d : m ∣ Fintype.card F-1)
    (ha : Jacobi.goodReduction e j ρ r d (algebraMap ℤ_[p] E))
    (h : General.Regular m (General.red w))
open BUFM.Dwork.DualPair.Integral.Diagonal BUFM.Control.Adeles.Pieces
open BUFM.PositiveBG.RealCohomology.Descent
variable {J : Type u} [Fintype J] (t : Characters J m)

variable [IsAlgClosed B]
include hv ha h in
theorem power_general (ho : Odd m) (hc : Fintype.card J = m) :
    (ideal_jac τ t.prop.2 (primeIdeal (primeOf w))).val =
      Jacobi.scalar j ρ p t ^ Nat.log p (Primes.norm (primeOf w)) := by
  have hp : Primes.below (primeOf w) = p := by rw [← hv,P.over_l]
  haveI : CharP (General.kappa w) p := hp ▸ (ringChar.charP _)
  letI := ((ZMod.castHom (dvd_refl p) (General.kappa w)).comp e.toRingHom).toAlgebra
  have hn : Primes.norm (primeOf w) = p ^ finrank F (General.kappa w) := by
    change Nat.card (General.kappa w) = _
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=F),
      Fintype.card_congr e.toEquiv,ZMod.card]
  rw [extension hv e j ρ r d ha h t,split_jac e j ρ r d t ho hc,hn,
    Nat.log_pow (Fact.out : p.Prime).one_lt]

include hv in
theorem regular_at (hs : m ∣ p-1) {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) :
    General.Regular m (General.red w) := by
  refine ⟨?_,ζ,hz⟩
  have hp : Primes.below (primeOf w) = p := by rw [← hv,P.over_l]
  haveI : CharP (General.kappa w) p := hp ▸ (ringChar.charP _)
  rw [Ne,CharP.cast_eq_zero_iff _ p]
  have hm := (Fact.out : p.Prime).one_lt
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hs) (by omega))

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open General BUFM.Dwork.Fermat AtCoefficient.PrimitiveDescent
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} {τ : K →ₐ[ℚ] E} {m : ℕ} [NeZero m]
    {N L : Type u} [Field N] [Field L] (b : PrimeField.{u} p →+* L) (j : N →+* L)
    (hs : m ∣ p-1) (β : L →+* E)
    (hβ : ∀ a, β (b a) = coeff (algebraMap ℤ_[p] E) (down p a))
    (ρ : rootsOfUnity m N ≃* rootsOfUnity m (Section.residue.{u} p))
    (hd : Section.splitData j b ρ)
open BUFM.Dwork.DualPair.Integral.Diagonal BUFM.Control.Adeles.Pieces
open BUFM.PositiveBG.RealCohomology.Descent
variable {J : Type u} [Fintype J] (t : Characters J m)

include hβ hd in
theorem split_reduction :
    ∃ d : m ∣ Fintype.card (ULift.{u} (ZMod p))-1,
      Jacobi.goodReduction ULift.ringEquiv (β.comp j) ρ
        (algebraMap (ULift.{u} (ZMod p)) (Section.residue.{u} p)) d
        (algebraMap ℤ_[p] E) := by
  obtain ⟨d,hd'⟩ := hd
  refine ⟨d,fun y => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hd' y
  refine ⟨z,?_,hz'⟩
  rw [RingHom.comp_apply,hz,Section.viaIntegral,RingHom.comp_apply,hβ,
    RingHom.comp_apply]
  exact coeff_integer z

include hβ hd in
theorem power_split (z : Primes.Frobenius K) (hv : P.atField τ.toRingHom = z.v)
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) (ho : Odd m) (hc : Fintype.card J = m) :
    at_power t z τ (down p (Section.splitScalar b j hs ρ t)) := by
  let w : PrimeOf K := ⟨z.v.val,z.v.prop.1,z.v.prop.2⟩
  have hw : P.atField τ.toRingHom = primeOf w := hv
  obtain ⟨d,h⟩ := split_reduction b j β hβ ρ hd
  unfold at_power
  rw [← hβ,← RingHom.comp_apply,Section.scalar_map]
  exact power_general hw ULift.ringEquiv (β.comp j) ρ _ d h (regular_at hw hs hz) t ho hc

end Local
end Jacobi
end BUFM.PoleProof
end




end


-- JacSamples
section


/-! # Fermat eigenspaces over the rational p-adic field

We descend through the field of definition of the roots, then use the
literal finite-place Fourier formula. Density and compactness give a
continuous integral character on each full eigenspace. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)

include hz in
theorem ground_basis :
    ∃ (U : Matrix Y.W (Characters J m) N) (V : Matrix (Characters J m) Y.W N),
      U * V = 1 ∧ V * U = 1 ∧
      ∀ g, Fourier.act N (pull Y.action) g * U = U * diagonal (tuple N g) := by
  obtain ⟨T⟩ := Fermat.table Y hz
  letI := (std.symm.toRingHom.comp Y.j).toAlgebra
  refine RealCohomology.Descent.descend (K:=N) (E:=Cplx.{u})
    (r:=Fourier.act N (pull Y.action)) (eig:=tuple N)
    T.ul T.lu (distinct (anchor_primitive hz)) ?_
  intro g
  have he : (Fourier.act N (pull Y.action) g).map (algebraMap N Cplx.{u}) =
      Fourier.act Cplx.{u} (pull Y.action) g := by
    apply Matrix.ext
    intro i k
    change algebraMap N Cplx.{u} (((pull Y.action) g i k : ℤ):N) = _
    rw [map_intCast]
    rfl
  rw [he]
  exact T.eigen g

def label_p (t : Characters J m) : (J → rootsOfUnity m N) →* ℚ_[p] :=
  (down p).toRingHom.toMonoidHom.comp ((Units.coeHom _).comp
    (Section.character (β.comp (down p).toRingHom) j hs t))

theorem send_label (t : Characters J m) (g : J → rootsOfUnity m N) :
    β (label_p β j hs t g) = j (tuple N g t) :=
  Section.character_eq (β.comp (down p).toRingHom) j hs t g

include hz in
theorem faithful_labels : Injective (label_p (J:=J) β j hs) := by
  intro t s he
  apply distinct (α:=J) (anchor_primitive hz)
  funext g
  apply j.injective
  rw [← send_label β j hs t,← send_label β j hs s,he]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)

include hz in
theorem rational_table :
    Nonempty (Fourier.Table (Fourier.act ℚ_[p] (pull Y.action)) (label_p (J:=J) β j hs)) := by
  obtain ⟨U,V,hu,hv,he⟩ := ground_basis hz Y
  letI := β.toAlgebra
  let c := label_p (J:=J) β j hs
  have hsep : Injective c := faithful_labels hz β j hs
  have hi : Injective (fun t => fun g => c t g) :=
    fun _ _ h => hsep (MonoidHom.ext (congrFun h))
  have h₁ : (U.map j) * (V.map j) = 1 := by
    rw [← Matrix.map_mul,hu,Matrix.map_one j (map_zero j) (map_one j)]
  have h₂ : (V.map j) * (U.map j) = 1 := by
    rw [← Matrix.map_mul,hv,Matrix.map_one j (map_zero j) (map_one j)]
  suffices he' : ∀ g, (Fourier.act ℚ_[p] (pull Y.action) g).map β * (U.map j) =
      U.map j * diagonal (fun i => β (c i g)) by
    obtain ⟨A,B,hA,hB,h⟩ := RealCohomology.Descent.descend (K:=ℚ_[p]) (E:=L)
      (r:=Fourier.act ℚ_[p] (pull Y.action)) (eig:=fun g i => c i g) h₁ h₂ hi he'
    exact ⟨⟨A,B,hA,hB,h,hsep⟩⟩
  intro g
  have eq : (Fourier.act ℚ_[p] (pull Y.action) g).map β =
      (Fourier.act N (pull Y.action) g).map j := by
    apply Matrix.ext
    intro i k
    change β (((pull Y.action) g i k : ℤ):ℚ_[p]) = j (((pull Y.action) g i k : ℤ):N)
    rw [map_intCast,map_intCast]
  rw [eq,← Matrix.map_mul,he,Matrix.map_mul,Matrix.diagonal_map (map_zero j)]
  simp only [c,send_label β j hs]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

theorem integral_character {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (f : G →* ℚ_[p]) (hf : Continuous f) :
    ∃ μ : G →* ℤ_[p]ˣ, Continuous μ ∧
      ∀ g, algebraMap ℤ_[p] ℚ_[p] (μ g).val = f g := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.norm.continuousOn
  have h₁ : 1 ≤ ‖f x‖ := by simpa using hx (mem_univ (1:G))
  have h₀ : 0 < ‖f x‖ := zero_lt_one.trans_le h₁
  have h (g : G) : ‖f g‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ h₀
    rw [one_mul,← norm_mul,← map_mul]
    exact hx (mem_univ _)
  let g : G →* ℤ_[p] := {
    toFun := fun x => ⟨f x,h x⟩
    map_one' := PadicInt.ext f.map_one
    map_mul' := fun x y => PadicInt.ext (f.map_mul x y) }
  have hc : Continuous g := hf.subtype_mk h
  exact ⟨g.toHomUnits,Units.continuous_iff.mpr ⟨hc,hc.comp continuous_inv⟩,fun _ => rfl⟩

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Matrix
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {G : Type u} [CommGroup G] {A : G → Matrix W W ℚ_[p]} {c : I → G →* ℚ_[p]}
    (T : Fourier.Table A c)
    (r : GK K →* Matrix W W ℚ_[p]) (hr : Continuous r)

def conjugate (g : GK K) := T.L * (r g * T.U)

theorem conjugate_diag {g : GK K} {u : I → ℚ_[p]}
    (h : r g * T.U = T.U * diagonal u) : conjugate T r g = diagonal u := by
  rw [conjugate,h,← Matrix.mul_assoc,T.lu,Matrix.one_mul]

theorem conjugate_mul (g h : GK K) :
    conjugate T r (g*h) = conjugate T r g * conjugate T r h := by
  simp only [conjugate,map_mul,Matrix.mul_assoc,← Matrix.mul_assoc T.U T.L,T.ul,Matrix.one_mul]

include hr in
theorem conjugate_continuous : Continuous (conjugate T r) :=
  continuous_const.matrix_mul (hr.matrix_mul continuous_const)

include hr in
theorem diagonal_at_all {S : Set (Place K)} (hS : S.Finite)
    (h : ∀ z : Primes.Frobenius K, z.v ∉ S →
      ∃ u : I → ℚ_[p], r z.φ⁻¹ * T.U = T.U * diagonal u) (g : GK K) :
    conjugate T r g = diagonal (conjugate T r g).diag := by
  have hc := conjugate_continuous T r hr
  suffices conjugate T r = (fun g => diagonal (conjugate T r g).diag) from congrFun this g
  apply Continuous.ext_on (Chebotarev.dense_outside (density K) hS) hc hc.matrix_diag.matrix_diagonal
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu⟩ := h z hz
  dsimp only
  rw [conjugate_diag T r hu,diag_diagonal]

def diagonalHom (h : ∀ g, conjugate T r g = diagonal (conjugate T r g).diag)
    (i : I) : GK K →* ℚ_[p] where
  toFun g := conjugate T r g i i
  map_one' := by rw [conjugate,map_one,Matrix.one_mul,T.lu,Matrix.one_apply_eq]
  map_mul' g x := by rw [conjugate_mul,h g,diagonal_mul,diagonal_apply_eq]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Matrix
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {G : Type u} [CommGroup G] {A : G → Matrix W W ℚ_[p]} {c : I → G →* ℚ_[p]}
    (T : Fourier.Table A c)
    (r : GK K →* Matrix W W ℚ_[p]) (hr : Continuous r)

variable [Algebra ℤ_[p] E] (ψ₀ : I → Ideals K →* Eˣ) (S : Set (Place K))

def samples : Prop :=
  ∀ z : Primes.Frobenius K, z.v ∉ S →
    ∃ u : I → ℚ_[p], r z.φ⁻¹ * T.U = T.U * diagonal u ∧
      ∀ i, (ψ₀ i (primeIdeal z.v)).val = coeff (algebraMap ℤ_[p] E) (u i)

include hr in
theorem characters_of_samples (hS : S.Finite) (h : samples T r ψ₀ S) (i : I) :
    ∃ μ : GK K →* ℤ_[p]ˣ, Continuous μ ∧ matching (ψ₀ i) μ S ∧
      ∀ (g : GK K) l, (r g * T.U) l i = T.U l i * algebraMap ℤ_[p] ℚ_[p] (μ g).val := by
  have hd := diagonal_at_all T r hr hS (fun z hz => (h z hz).imp fun _ hu => hu.1)
  let f := diagonalHom T r hd i
  have hc : Continuous f := (conjugate_continuous T r hr).matrix_elem i i
  letI : CompactSpace (GK K) := compact_galois
  obtain ⟨μ,hμ,hf⟩ := integral_character f hc
  refine ⟨μ,hμ,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,hv⟩ := h z hz
    apply Units.ext
    rw [hv]
    change _ = algebraMap ℤ_[p] E (μ z.φ⁻¹).val
    rw [← coeff_integer,hf]
    change _ = coeff _ (conjugate T r z.φ⁻¹ i i)
    rw [conjugate_diag T r hu,diagonal_apply_eq]
  · intro g l
    have he : r g * T.U = T.U * diagonal (conjugate T r g).diag := by
      rw [← hd,conjugate,← Matrix.mul_assoc,T.ul,Matrix.one_mul]
    rw [he,Matrix.mul_diagonal,hf]
    rfl

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Matrix
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {G : Type u} [CommGroup G] {A : G → Matrix W W ℚ_[p]} {c : I → G →* ℚ_[p]}
    (T : Fourier.Table A c)
    (r : GK K →* Matrix W W ℚ_[p]) (hr : Continuous r)

variable [Fintype G] {U : G → Matrix W W ℤ} (B : Fourier.Table (Fourier.act ℚ_[p] U) c)

def coefficient (t : G → ℤ) (χ : G →* ℚ_[p]) :=
  Fourier.coeff (fun g => (t g : ℚ_[p])) χ / Fintype.card G

theorem recovered (hG : IsUnit (Fintype.card G : ℚ_[p])) (t : G → ℤ) :
    Fourier.reconstruct hG U t * B.U =
      B.U * diagonal (fun i => coefficient t (c i)) := by
  rw [Fourier.reconstruct,Fourier.map_recover,Matrix.smul_mul]
  change _ • (Fourier.recover (Fourier.act ℚ_[p] U) (fun g => (t g:ℚ_[p])) * B.U) = _
  rw [B.recovered,← Matrix.mul_smul,← Matrix.diagonal_smul]
  congr 2
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.smul_apply,smul_eq_mul,Units.val_inv_eq_inv_val,IsUnit.unit_spec,coefficient,
    div_eq_mul_inv,mul_comm]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)
open General
variable [NumberField N] [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j a) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)

include hσ hτ in
theorem mapped_coefficient (t : Characters J m) (f : (J → rootsOfUnity m N) → ℤ) :
    coeff (algebraMap ℤ_[p] E) (coefficient f (label_p β j hs t)) =
      Fourier.coeff (fun g => (f g : E)) (Diamond.value (label τ.toRingHom t.val)) /
        (Fintype.card (J → rootsOfUnity m N) : E) := by
  rw [coefficient,map_div₀,map_natCast,Fourier.coeff,Fourier.coeff,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [map_mul,map_intCast,← hσ,send_label,hτ]
  rfl

include ho hc in
theorem jacobi_coefficient {B : Type u} [Field B] [IsAlgClosed B] (w : PrimeOf N)
    (f : General.kappa w →+* B) (ρ : rootsOfUnity m N ≃* rootsOfUnity m B)
    (hw : General.Regular m (General.red w))
    (ha : General.Compatible w f τ.toRingHom ρ τ) (t : Characters J m) :
    (ideal_jac τ t.prop.2 (primeIdeal (primeOf w))).val =
      Fourier.coeff (fun g => (Fermat.middle (Primes.norm (primeOf w)) (Fermat.change J ρ g) : E))
        (Diamond.value (label τ.toRingHom t.val)) / Fintype.card (J → rootsOfUnity m N) := by
  have hg : (Fintype.card (J → rootsOfUnity m N) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : (Fintype.card (General.kappa w) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [General.jac_spec τ t.prop.2 hw,General.prime_norm,div_eq_div_iff hq hg]
  rw [mul_comm,← General.gauss_number w f τ.toRingHom ρ τ hw ha ho hc t,mul_comm]

theorem integral_primitive : IsPrimitiveRoot (PositiveBG.Orientation.unitRoot hz : 𝓞 N) m :=
  IsPrimitiveRoot.of_map_of_injective (ζ:=PositiveBG.Orientation.unitRoot hz) hz
    (FaithfulSMul.algebraMap_injective (𝓞 N) N)

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)
open General
variable [NumberField N] [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j a) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)

theorem unit_card (p : ℕ) [Fact p.Prime] (G : Type u) [Fintype G] [Nonempty G] :
    IsUnit (Fintype.card G : ℚ_[p]) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

attribute [local instance] PositiveBG.CharacterPair.atResidue

def at_good (r : GK N →* Matrix Y.W Y.W ℚ_[p]) (hz : IsPrimitiveRoot ζ m) : Prop :=
  ∀ f : Primes.Frobenius N, f.v ∉ atPrime N p → ∀ hv : f.v ∉ atPrime N m,
    haveI := res_max f.v
    r f.φ⁻¹ = Fermat.fermatEnd Y (unit_card p _)
      (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz)).symm
      (Primes.norm f.v)

def bad (N : Type u) [Field N] (p m : ℕ) := atPrime N p ∪ atPrime N m

theorem bad_finite (N : Type u) [Field N] [NumberField N] (p m : ℕ) [Fact p.Prime] [NeZero m] :
    (bad N p m).Finite := (finite_modulus (Fact.out : p.Prime).ne_zero N).union (finite_modulus (NeZero.ne m) N)

include hσ hτ ho hc in
theorem produces_samples
    (T : Fourier.Table (Fourier.act ℚ_[p] (pull Y.action)) (label_p (J:=J) β j hs))
    {r : GK N →* Matrix Y.W Y.W ℚ_[p]} (hr : at_good Y r hz) :
    samples T r (fun t => ideal_jac τ t.prop.2) (bad N p m) := by
  intro z hv
  have hu : z.v ∉ atPrime N p := fun h => hv (.inl h)
  have hw : z.v ∉ atPrime N m := fun h => hv (.inr h)
  haveI := res_max z.v
  let ρ := (matchRoots (PositiveBG.Orientation.tag_primitive hz hw) (anchor_primitive hz)).symm
  let t₀ := fun g => Fermat.middle (Primes.norm z.v) (Fermat.change J ρ g)
  refine ⟨fun t => coefficient t₀ (label_p β j hs t),?_,?_⟩
  · rw [hr z hu hw]
    exact recovered T _ t₀
  · intro t
    rw [mapped_coefficient β j hs τ σ hσ hτ]
    let f := algebraMap (residueAt z.v) (AlgebraicClosure (residueAt z.v))
    have hw₀ := regular_point z.v hw (integral_primitive hz)
    have ha := General.compatible_matching (point z.v) f τ.toRingHom τ (integral_primitive hz) hz
      (PositiveBG.Orientation.tag_primitive hz hw) rfl hw₀.nonzero rfl
    exact jacobi_coefficient τ ho hc (point z.v) f ρ hw₀ ha t

end Local
end Jacobi
end BUFM.PoleProof
end






end
