import PencilJGeneric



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

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

section
variable {G : Type u} [Group G] [TopologicalSpace G]
    (R : ∀ a : ℕ, G →* Matrix W W (ZMod (p^a)))
    (hR : ∀ a : ℕ, IsLocallyConstant (R a))
    (hT : ∀ a b : ℕ, ∀ e : a ≤ b, ∀ g,
      (ZMod.castHom (pow_dvd_pow p e) (ZMod (p^a))).mapMatrix (R b g) = R a g)

def assemblePadic : PositiveLevels G W p where
  r a _ := R a
  lc a _ i j := (hR a).comp (fun M => M i j)
  complete g := by
    have he (i j : W) := TameCoordinate.padic_value (fun a => R a g i j)
      (fun a b e => congrArg (fun M => M i j) (hT a b e g))
    choose A hA using he
    exact ⟨Matrix.of A,fun a _ => Matrix.ext fun i j => hA i j a⟩
end

def geometricLevels (p : ℕ) [Fact p.Prime] : PositiveLevels P.pr.ker W p :=
  assemblePadic (fun a => (Units.coeHom _).comp (finiteTurns β P hm B₀ (p^a)))
    (fun _ => (finiteTurns_loc β P hm B₀).comp (Units.coeHom _))
    (fun _ _ _ g => finiteTurns_nat β P hm B₀ _ g)

theorem geometricLevels_on (i : RootIndex.{u} m) :
    (geometricLevels β P hm B₀ p).representation (gen P β hm i) =
      (Int.castRingHom _).mapMatrix (B₀ i.down).val := by
  apply positive_ext
  intro a ha
  rw [PositiveLevels.reduction _ _ _ ha]
  change (finiteTurns _ _ _ _ _ _).val = _
  rw [finiteTurns_on,←RingHom.comp_apply,RingHom.mapMatrix_comp]
  rw [Subsingleton.elim ((toZModPow (p:=p) a).comp (Int.castRingHom ℤ_[p])) (Int.castRingHom _)]
  rfl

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

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

include hr in
theorem downward {a b : ℕ}
    {Z : GK L →* Matrix W W (ZMod (p^a))}
    {Z' : GK L →* Matrix W W (ZMod (p^b))}
    (hh : atMostTwo L m) (hZ : IsLocallyConstant Z) (hZ' : IsLocallyConstant Z')
    (f : ZMod (p^b) →+* ZMod (p^a))
    (hc : ∀ t : GK L, realOn β t → f.mapMatrix (Z' t) = Z t)
    (hs : ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
      fixesRoots m z.φ⁻¹ → f.mapMatrix (Z' z.φ⁻¹) = Z z.φ⁻¹) (g : GK L) :
    f.mapMatrix (Z' g) = Z g := by
  obtain ⟨t,ht⟩ := real_origin β _ (hr _) rfl
  refine propagate (all_chebotarev L) hh (finite_modulus (NeZero.ne m) L) ht
    (P:=fun g => f.mapMatrix (Z' g) = Z g) ?_ ?_ (hc t ht) hs g
  · have h := (hZ'.comp₂ hZ (fun x y => f.mapMatrix x = y)).isClosed_fiber True
    simpa only [eq_iff_iff,iff_true] using h
  intro x y hx hy
  rw [map_mul,map_mul,hx,hy,map_mul]

theorem conjBettiMod_map {a b : ℕ} (f : ZMod b →+* ZMod a) :
    f.mapMatrix (conjBettiMod O A b) = conjBettiMod O A a := by
  rw [conjBettiMod,conjBettiMod,←RingHom.comp_apply,RingHom.mapMatrix_comp]
  congr 2
  exact Subsingleton.elim _ _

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

open Based.ResidueColumns
def oddLevels : PositiveLevels (GK L) Y₁.W p := by
  have H (a : ℕ) := (origin_odd Q β hr hn hD a O₁ h Y₁ hp).choose_spec
  refine assemblePadic (oddRep Q β hr hn hD h O₁ Y₁ hp) (fun a => (H a).locally) ?_
  intro a b he
  let f := ZMod.castHom (pow_dvd_pow p he) (ZMod (p^a))
  refine downward β hr (cm_roots Q hr hn hD h) (H a).locally (H b).locally f ?_ ?_
  · intro t ht
    rw [(H b).infinity t ht,(H a).infinity t ht,conjBettiMod_map]
  · intro z hu hv hg
    obtain ⟨w,hw,_,he'⟩ := fixedAbove Q hr hn hD h z hg
    rw [←he',(H b).frob w (awayAbove hw hu) (awayAbove hw hv),
      (H a).frob w (awayAbove hw hu) (awayAbove hw hv)]
    exact fermatEnd_map _ _ _ _ f _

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

open Based.ResidueColumns
def evenLevels : PositiveLevels (GK L) Y₁.W p := by
  have H (a : ℕ) := (origin_even O₁ Y₁.reversal.L.j hr Y₁ hp a ht Fact.out hm).choose_spec
  refine assemblePadic (evenRep hr O₁ Y₁ hp ht hm) (fun a => (H a).locally) ?_
  intro a b he
  let f := ZMod.castHom (pow_dvd_pow p he) (ZMod (p^a))
  refine downward Y₁.reversal.L.j hr (atMostTwo.of_trace ht)
    (H a).locally (H b).locally f ?_ ?_
  · intro t ht
    rw [(H b).infinity t ht,(H a).infinity t ht,conjBettiMod_map]
  · intro z hu hv hg
    have h₁ := (H b).frob z hu hv hg
    have h₂ := (H a).frob z hu hv hg
    dsimp only at h₁ h₂
    rw [h₁,h₂]
    exact fermatEnd_map _ _ _ _ f _

end General
end Jacobi
end BUFM.PoleProof
end


