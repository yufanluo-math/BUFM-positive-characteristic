import PencilCurveArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open NumberField BUFM.Primes
open scoped NumberField
variable {L : Type u} [Field L] [NumberField L] (z : Frobenius L)
    {D : Type u} [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]
variable [IsGalois L D]
abbrev smallRes (D : Type u) [Field D] [Algebra D (AlgebraicClosure L)] := (𝓞 D) ⧸ above z D
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = norm z.v)

variable (D)

theorem exists_sigma :
    ∃ σ : smallRes z D →+* smallRes z D,
      (∀ a, Ideal.Quotient.mk (above z D) (frobLift z D a) = σ (Ideal.Quotient.mk (above z D) a)) ∧
      ∀ t, σ t ^ (norm z.v) = t := by
  let ρ := Ideal.Quotient.mk (above z D)
  let b := ρ.comp (frobLift z D)
  have h (a) (ha : a ∈ above z D) : b a = 0 := by
    have e : b a ^ (norm z.v) = 0 := (lift_q z a).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    by_contra hh
    exact pow_ne_zero _ hh e
  refine ⟨Ideal.Quotient.lift _ b h,fun a => (Ideal.Quotient.lift_mk _ b h).symm,?_⟩
  intro t
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [Ideal.Quotient.lift_mk]
  exact lift_q z a

include hr hs in
theorem exists_res_inclusion :
    ∃ j : F →+* smallRes z D, ∀ a : 𝓞 L,
      j (r₀ a) = Ideal.Quotient.mk (above z D) (algebraMap (𝓞 L) (𝓞 D) a) := by
  let φ := (Ideal.Quotient.mk (above z D)).comp (algebraMap (𝓞 L) (𝓞 D))
  have h : RingHom.ker r₀ ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker,show φ = _ from rfl,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,
      above_iff,top_comm,over,←hr]
    exact RingHom.mem_ker.mp ha
  let ξ := RingHom.liftOfSurjective (C:=smallRes z D) r₀ hs
  refine ⟨ξ ⟨φ,h⟩,fun a => ?_⟩
  have e : (ξ ⟨φ,h⟩).comp r₀ = φ := congrArg Subtype.val (ξ.symm_apply_apply ⟨φ,h⟩)
  exact DFunLike.congr_fun e a


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open NumberField BUFM.Primes
open scoped NumberField
variable {L : Type u} [Field L] [NumberField L] (z : Frobenius L)
    {D : Type u} [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]
variable [IsGalois L D]
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = norm z.v)
variable {r : ℕ} [NeZero m] (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)

include hχ in
theorem lift_chi (hd : ∀ u, ∃ x : D, algebraMap D (AlgebraicClosure L) x = χ u) :
    ∃ χ₀ : Fˣ → 𝓞 D, (∀ u, χ₀ u ^ m = 1) ∧
      ∀ u, algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L)) (χ₀ u) = χ u := by
  choose c hc using hd
  have hc' (u) : c u ^ m = 1 := by
    apply (algebraMap D (AlgebraicClosure L)).injective
    rw [map_pow,hc,map_one]
    exact congrArg (fun t : 𝓞 (AlgebraicClosure L) => (t:AlgebraicClosure L)) (hχ u)
  have hu (u) : IsIntegral ℤ (c u) :=
    IsIntegral.of_pow (NeZero.pos m) (by rw [hc']; exact isIntegral_one)
  exact ⟨fun u => ⟨c u,hu u⟩,fun u => Subtype.ext (hc' u),fun u => Subtype.ext (hc u)⟩

include hs hw in
theorem reduce_chi (j : F →+* smallRes z D)
    (hj : ∀ a : 𝓞 L, j (r₀ a) = Ideal.Quotient.mk (above z D) (algebraMap (𝓞 L) (𝓞 D) a))
    (χ₀ : Fˣ → 𝓞 D) (hu : ∀ u, algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L)) (χ₀ u) = χ u)
    (u : Fˣ) : Ideal.Quotient.mk (above z D) (χ₀ u) = j u ^ r := by
  obtain ⟨a,ha⟩ := hs (u:F)
  have e := hw u a ha
  rw [←ha,hj,←map_pow,Ideal.Quotient.eq,above_iff,map_sub,map_pow,hu,top_comm,
    map_sub,map_pow,e,sub_self]


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.reduce_chi
