import CoreBatch19149



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {ι : Type u} [Fintype ι] {D : Numbers} {i : ι ≃ Index D.r}
   {ξ₁ : K} (h : IsPrimitiveRoot ξ₁ D.m)
   (O₁ : Central.Orientation D.m (Slots (Matching.labels D i)))
   (Y₁ : Central.Marking K D.m (Equiv.refl (Slots (Matching.labels D i))))
   (o : Odd (D.m-3+1)) (hp : ¬ p ∣ D.m)
   (P : PointedLine L D.m)
set_option maxHeartbeats 4600000

variable (B₁ : ZMod D.m → GL Y₁.W ℤ) (hB : Y₁.U.integral.Acts (fun i => (B₁ i).val))

def oddSplit : Prop :=
  ∀ a : ℕ, 0 < a → ∀ z : Frobenius K, z.v ∉ atPrime K p → ∀ hv : z.v ∉ atPrime K D.m,
    haveI := res_max z.v
    CompatibleAt β P (oddDegree D) B₁ (Q.emb z.φ⁻¹)
      (fermatEnd Y₁.projective (reduced_unit h _ hp a)
        (matchRoots (Orientation.tag_primitive h hv) (anchor_primitive h)).symm (Primes.norm z.v))

include hB
theorem odd_compatibility :
    pCompatible β P (oddDegree D) B₁ (oddLevels Q β hr hn hD h O₁ Y₁ hp) ↔
      oddSplit Q β h Y₁ hp P B₁ := by
  rw [pCompatible_iff]
  change (∀ a : ℕ, 0 < a → finiteCompat β P (oddDegree D)
    (oddRep Q β hr hn hD h O₁ Y₁ hp a) B₁) ↔ _
  have H (a : ℕ) := (origin_odd Q β hr hn hD a O₁ h Y₁ hp).choose_spec
  constructor
  · intro h' a ha z hu hv
    rw [←(H a).frob z hu hv]
    exact h' a ha _
  · intro he a ha
    refine (finite_compat_iff O₁ Y₁ β hr P (oddDegree D) _ B₁ hB
      (slot_count (Matching.admissible D i).injective) (cm_roots Q hr hn hD h)
      (H a).locally (H a).infinity).mpr ?_
    intro z hu hv hg
    obtain ⟨w,hw,_,he'⟩ := fixedAbove Q hr hn hD h z hg
    rw [←he',(H a).frob w (awayAbove hw hu) (awayAbove hw hv)]
    exact he a ha w (awayAbove hw hu) (awayAbove hw hv)

theorem odd_test :
    (∃ Z : PencilCheck.Levels β Y₁.U p, oddExplicit Q h O₁ Y₁ (Z.cover.betti O₁ o) o) ↔
      oddSplit Q β h Y₁ hp P B₁ ∧
        VerticalMatrix P p (pAt β P (oddDegree D) B₁ (oddLevels Q β hr hn hD h O₁ Y₁ hp)) := by
  rw [odd_geometry_iff Q β hr hn hD h O₁ Y₁ o hp P,
    ←odd_compatibility Q β hr hn hD h O₁ Y₁ hp P B₁ hB]
  exact (pGeometry_iff O₁ Y₁ β P (oddDegree D) o B₁ hB
    (oddLevels Q β hr hn hD h O₁ Y₁ hp)).symm.trans
    ⟨fun h => ⟨h.arithmetic,h.vertical⟩, fun h => ⟨h.1,h.2⟩⟩

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [Fact m.Prime] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

open RealCohomology.IntegralPencil
variable (O₁ : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
   (Y₁ : Central.EvenMarking m L)
   (o : Odd (m-3+1)) (hp : ¬ p ∣ m)
   (ht : RootTrace m L) (hm : 2 < m) (P : PointedLine L m)
set_option maxHeartbeats 4600000

variable (B₁ : ZMod m → GL Y₁.W ℤ) (hB : Y₁.U.integral.Acts (fun i => (B₁ i).val))

def evenSplit : Prop :=
  ∀ a : ℕ, 0 < a → ∀ z : Frobenius L, z.v ∉ atPrime L p → ∀ hv : z.v ∉ atPrime L m, fixesRoots m z.φ⁻¹ →
    let φ := RingHom.id (AlgebraicClosure L)
    let ρ := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ ht.choose_spec.1 hv)
    CompatibleAt Y₁.reversal.L.j P hm B₁ z.φ⁻¹
      (fermatEnd Y₁.projective (reduced_unit ht.choose_spec.1 _ hp a) ρ (Primes.norm z.v))

include hB
theorem even_compatibility :
    pCompatible Y₁.reversal.L.j P hm B₁ (evenLevels hr O₁ Y₁ hp ht hm) ↔
      evenSplit Y₁ hp ht hm P B₁ := by
  rw [pCompatible_iff]
  change (∀ a : ℕ, 0 < a → finiteCompat Y₁.reversal.L.j P hm (evenRep hr O₁ Y₁ hp ht hm a) B₁) ↔ _
  have H (a : ℕ) := (origin_even O₁ Y₁.reversal.L.j hr Y₁ hp a ht Fact.out hm).choose_spec
  constructor
  · intro h' a ha z hu hv hg
    dsimp only
    have he := (H a).frob z hu hv hg
    dsimp only at he
    rw [←he]
    exact h' a ha _
  · intro he a ha
    refine (finite_compat_iff O₁ Y₁ Y₁.reversal.L.j hr P hm _ B₁ hB
      ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans (Fintype.card_fin _))
      (atMostTwo.of_trace ht) (H a).locally (H a).infinity).mpr ?_
    intro z hu hv hg
    rw [(H a).frob z hu hv hg]
    exact he a ha z hu hv hg

theorem even_test :
    (∃ Z : PencilCheck.Levels Y₁.reversal.L.j Y₁.U p, evenExplicit O₁ Y₁ (Z.cover.betti O₁ o) o ht) ↔
      evenSplit Y₁ hp ht hm P B₁ ∧
        VerticalMatrix P p (pAt Y₁.reversal.L.j P hm B₁ (evenLevels hr O₁ Y₁ hp ht hm)) := by
  rw [even_geometry_iff hr O₁ Y₁ o hp ht hm P,
    ←even_compatibility hr O₁ Y₁ hp ht hm P B₁ hB]
  exact (pGeometry_iff O₁ Y₁ Y₁.reversal.L.j P hm o B₁ hB
    (evenLevels hr O₁ Y₁ hp ht hm)).symm.trans
    ⟨fun h => ⟨h.arithmetic,h.vertical⟩, fun h => ⟨h.1,h.2⟩⟩

end General
end Jacobi
end BUFM.PoleProof
end


