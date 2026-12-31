import RedSSurface
import CoreBatch10692
import Packed743.B0077
import CoreBatch10448
import Packed743.B0041
import CoreBatch00754
import Packed743.B0079


-- PencilPoleDisc
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open BUFM.PositiveBG.Specialization
open BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc
open BUFM.ConnectedCovers BUFM.Geometry BUFM.Geometry.Parameters
open IsLocalRing
namespace Pole

theorem disc : DiscExtension.{u} := by
  intro A _ _ _ _ _ _ _ V _ _ _ _ _
  obtain ⟨h₁,_,_,_⟩ := disc_properties (R:=A)
  letI := h₁
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let x := (PowerSeries.X : PowerSeries A)
  letI : (Ideal.span ({x} : Set (PowerSeries A))).IsPrime := PowerSeries.span_X_isPrime
  letI := divisorChar A
  haveI : CharZero (Surface.Generic x) := by
    change CharZero (FractionRing (PowerSeries A ⧸ Ideal.span ({x} : Set (PowerSeries A))))
    infer_instance
  have ht : TameExtension x V := by
    haveI := IsLocalization.isNoetherianRing (Submonoid.powers x)
      (Localization.Away x) (inferInstance : IsNoetherianRing (PowerSeries A))
    apply connected_induction (R:=Localization.Away x) (P:=fun B _ _ ↦ TameExtension x B)
    · intro B _ _ _ _ _ _ _
      exact Surface.root_model (x:=x) ⟨parameters π,rfl,(generated hπ).symm⟩ B
    · intro B _ _ I _ W _ _ e hp
      exact TameExtension.product e hp
  obtain ⟨d,hd,B,b,i,hf,hflat,he,hb⟩ := ht
  refine ⟨d,mt (residueTest d).mpr hd,B,b,i,hf,hflat,he,?_⟩
  intro T _ _ _ _ ht
  letI := (fromBase x d).toAlgebra
  obtain ⟨a⟩ := hb
  exact arbitraryModel (x:=x) (U:=Open x d) ht (fromBase_scalar x d) a

theorem raynaud : Raynaud.{u} := disc.raynaud

#print axioms raynaud
end Pole
end BUFM.PoleProof
end


end


-- PencilPolePoint
section






set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open RootAction RootAction.Radical Specialization Specialization.RadicalCover
open Specialization.RadicalCover.Generic
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
  {w : RootIdeal K} {v : Place K} {t : K}

open RealCohomology.LocalParameter PlaceRing
open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch
open PadicInt CharacterPair CharacterPair.Monodromy
theorem small_of_infinite (h : atField v t ∉ (into (O v)).range) : Small v 1 t := by
  have hn : t ≠ 0 := by
    intro he
    exact h ⟨0,by rw [he,map_zero,map_zero]⟩
  have ht : ¬ LocalRatio v t 1 := by
    rintro ⟨a,b,hb,he⟩
    obtain ⟨_,r,_,_,hc⟩ := denominators hb he
    rw [map_one,one_mul] at hc
    exact h ⟨r,hc.symm⟩
  obtain ⟨a,b,hb,he⟩ := (ratio_total v 1 t).resolve_right ht
  exact ⟨hn,a,b,by_contra (fun ha ↦ ht ⟨b,a,ha,he.symm⟩),hb,he⟩

variable {G W : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [Fintype W] [DecidableEq W] {p m : ℕ} [Fact p.Prime]
    {N : Type u} [Field N] [NumberField N] [Algebra N K]
    (r : G →* Matrix W W ℤ_[p])

def at_levels (m : ℕ) (N : Type u) [Field N] [NumberField N] [Algebra N K] (x : K) (s : GK K →* G) (a : G) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ U : OpenLine.Torsor (OK N) m p (finiteImage r n),
    U.marked (PlaceRing.Split.basic N K) x ((project r n).comp s) ∧
    Nonempty (LaurentPoint U (atBase N) (project r n a))

theorem at_pole (Y : FieldView N K) (ht : atField v t ∉ (into (O v)).range)
    (hv : ¬ Primes.below v ∣ m) (hp : Primes.below v ≠ p)
    (hc : ∀ i j, Continuous (fun g ↦ r g i j))
    (s : GK K →* G) (hs : Continuous s) (a : G)
    (h : at_levels r m N t s a) :
    ∃ w : RootIdeal K, Above w v ∧ ∃ d : ℕ, 0 < d ∧
      ∃ (g : inertia w) (u : G), r (s g.val) * r u = r u * (r a)^d := by
  have hsmall := small_of_infinite ht
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨M⟩ := UnramifiedTower.strict_extensions K v w hw
  have hm : ¬ Primes.below v ∣ m * p := by
    intro he
    rcases (RationalSet.prime v).dvd_mul.mp he with he|he
    · exact hv he
    · exact hp ((Nat.prime_dvd_prime_iff_eq (RationalSet.prime v) (Fact.out : p.Prime)).mp he)
  refine ⟨w,hw,winding_inertia r hw hsmall hc s hs a ?_⟩
  intro n hn
  obtain ⟨U,hU,⟨B⟩⟩ := h n hn
  obtain ⟨D⟩ := Torsor.from_geometric Y M hm hsmall hU B
  exact DiscModel.decks raynaud hw D

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleGround
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m}
    {P : PointedLine K m}
open Polynomial
local notation "R₀" => OpenLine.Base (OK K) m p
local notation "E₀" => FieldView.identity K
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V] [Module.Finite (OpenLine.Base (OK K) m p) V]
    [Module.Flat (OpenLine.Base (OK K) m p) V] [Algebra.Etale (OpenLine.Base (OK K) m p) V]


def ground (U : Base K m) : CoverOn U := by
  letI : IsLocalization.Away (1 : U.R) U.R :=
    IsLocalization.away_of_isUnit_of_bijective U.R isUnit_one ⟨fun _ _ h ↦ h,fun x ↦ ⟨x,rfl⟩⟩
  letI : Algebra.Etale U.R U.R := Algebra.Etale.of_isLocalization_Away (1:U.R)
  exact ⟨U.R⟩

theorem poly_const (U : Base K m) (a : OK K) :
    GroundLine.polynomial U (C a) = algebraMap K U.R a.val := by
  change algebraMap K[X] U.R ((C a).map (algebraMap (OK K) K)) = _
  rw [map_C,IsScalarTower.algebraMap_apply K K[X] U.R,Polynomial.algebraMap_eq]
  rfl

theorem scalar_eq (U : Base K m) (p : ℕ) [NeZero p] :
    scalarMap U K p = (algebraMap U.R (constant U K).A).comp (GroundLine.scalar U p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (OpenLine.denominator (OK K) m p))
  apply Polynomial.ringHom_ext
  · intro a
    change scalarMap U K p (OpenLine.ofPoly m p (C a)) =
      algebraMap U.R (constant U K).A (GroundLine.scalar U p (OpenLine.ofPoly m p (C a)))
    rw [scalar_poly,GroundLine.on_poly,polynomial_constant,poly_const]
    change (1 : U.R) ⊗ₜ[K] a.val = (algebraMap K U.R a.val) ⊗ₜ[K] (1:K)
    rw [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,smul_eq_mul,mul_one]
  · change scalarMap U K p (OpenLine.ofPoly m p X) =
      algebraMap U.R (constant U K).A (GroundLine.scalar U p (OpenLine.ofPoly m p X))
    rw [scalar_poly,GroundLine.on_poly,polynomial_variable]
    simp [GroundLine.polynomial]

theorem at_eq (U : Base K m) (p : ℕ) [NeZero p] (a : OpenLine.Base (OK K) m p) :
    atBase U E₀ p a = algebraMap U.R U.Ω (GroundLine.scalar U p a) := by
  rw [atBase,scalar_eq,RingHom.comp_apply,RingHom.comp_apply]
  exact (common U (FieldView.identity K).subfield).commutes _
end Pole
end BUFM.PoleProof
end


end


-- PencilPoleVectors
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m}
    {P : PointedLine K m}
open Polynomial
local notation "R₀" => OpenLine.Base (OK K) m p
local notation "E₀" => FieldView.identity K
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V] [Module.Finite (OpenLine.Base (OK K) m p) V]
    [Module.Flat (OpenLine.Base (OK K) m p) V] [Algebra.Etale (OpenLine.Base (OK K) m p) V]
local notation "B₀" => OpenLine.Base (OK K) m p
local notation "D₀" => ground U

def points :
    letI := (atBase U E₀ p).toAlgebra
    (V →ₐ[B₀] U.Ω) ≃ (fibre U).obj (GroundLine.changeBase p U V) := by
  letI : Algebra B₀ (ground U).A := (GroundLine.scalar U p).toAlgebra
  letI : Algebra B₀ U.R := (GroundLine.scalar U p).toAlgebra
  letI := (atBase U E₀ p).toAlgebra
  let φ : (ground U).A →ₐ[U.R] U.Ω := Algebra.ofId _ _
  have hφ : ∀ a : B₀, φ (algebraMap B₀ (ground U).A a) = algebraMap B₀ U.Ω a :=
    fun a ↦ (at_eq U p a).symm
  let toF : (V →ₐ[B₀] U.Ω) → (fibre U).obj (onLine B₀ V (ground U)) := pairPoint (D:=ground U) φ hφ
  let toG : (fibre U).obj (onLine B₀ V (ground U)) → (V →ₐ[B₀] U.Ω) :=
    fun x ↦ {
      toRingHom := x.down.toRingHom.comp (along B₀ V (ground U))
      commutes' := by
        intro a
        change x.down (along B₀ V (ground U) (algebraMap B₀ V a)) = _
        rw [along_base]
        exact (x.down.commutes (GroundLine.scalar U p a)).trans (hφ a) }
  refine ⟨toF,toG,fun y ↦ AlgHom.ext (pair_along (D:=ground U) φ hφ y),fun x ↦ ?_⟩
  apply ULift.ext
  apply AlgHom.ext
  intro z
  change (ground U).A ⊗[B₀] V at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    change (ULift.down (pairPoint (D:=ground U) φ hφ (toG x))) (a ⊗ₜ[B₀] b) =
      x.down (a ⊗ₜ[B₀] b)
    rw [pair_tmul]
    change algebraMap U.R U.Ω a * x.down (along B₀ V (ground U) b) = _
    rw [← x.down.commutes,← map_mul]
    change x.down (((show (ground U).A from a) ⊗ₜ[B₀] (1:V)) * ((1:(ground U).A) ⊗ₜ[B₀] b)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]


theorem points_fibre :
    letI := (atBase U E₀ p).toAlgebra
    ∀ (σ : U.Ω ≃ₐ[B₀] U.Ω) (y : V →ₐ[B₀] U.Ω),
    let hs : fixes U E₀ p σ.toRingEquiv := σ.commutes
    fibreAuto hs.over • ((points (V:=V) (U:=U) (p:=p)) y) =
      (points (V:=V) (U:=U) (p:=p)) (σ.toAlgHom.comp y) := by
  letI := (atBase U E₀ p).toAlgebra
  intro σ y hs
  apply (points (V:=V) (U:=U) (p:=p)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply AlgHom.ext
  intro b
  change σ ((points (V:=V) (U:=U) (p:=p) y).down (GroundLine.rightMap p U V b)) = σ (y b)
  exact congrArg σ (congrArg (fun e : V →ₐ[B₀] U.Ω ↦ e b)
    ((points (V:=V) (U:=U) (p:=p)).symm_apply_apply y))

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleRealization
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m}
    {P : PointedLine K m}
open Polynomial
local notation "R₀" => OpenLine.Base (OK K) m p
local notation "E₀" => FieldView.identity K
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V] [Module.Finite (OpenLine.Base (OK K) m p) V]
    [Module.Flat (OpenLine.Base (OK K) m p) V] [Algebra.Etale (OpenLine.Base (OK K) m p) V]
local notation "B₀" => OpenLine.Base (OK K) m p
local notation "D₀" => ground U
variable {G : Type u} [Group G]
set_option maxHeartbeats 2400000
def regular_realization (U : Base K m) (T : OpenLine.Torsor (OK K) m p G) : Realization U T := by
  letI : Algebra (OpenLine.Base (OK K) m p) (ground U).A := (GroundLine.scalar U p).toAlgebra
  let B := OpenLine.Base (OK K) m p
  let X := ground U
  let φ : (constant U K).A →ₐ[U.R] X.A := (Algebra.TensorProduct.rid K U.R U.R).toAlgHom
  refine {
    B := onLine B T.V X
    f := along B T.V X
    c := (show X.A →ₐ[U.R] (onLine B T.V X).A from toConstant B T.V X).comp φ
    r := fun a ↦ deck B T.V X (T.r a)
    scalar := ?_
    coordinate := ?_
    equivariant := fun a z ↦ along_equivariant X (T.r a) z
  }
  · intro a
    refine (along_base (V:=T.V) X _).trans ?_
    change (show X.A →ₐ[U.R] _ from toConstant B T.V X)
      (GroundLine.scalar U p (OpenLine.ofPoly m p (C a))) =
      (show X.A →ₐ[U.R] _ from toConstant B T.V X) (φ ((1:U.R) ⊗ₜ[K] a.val))
    congr 1
    rw [GroundLine.on_poly,poly_const]
    change algebraMap K U.R a.val = Algebra.TensorProduct.rid K U.R U.R ((1:U.R) ⊗ₜ[K] a.val)
    rw [Algebra.TensorProduct.rid_tmul,Algebra.smul_def,mul_one]
  · refine (along_base (V:=T.V) X _).trans ?_
    change (show X.A →ₐ[U.R] _ from toConstant B T.V X)
      (GroundLine.scalar U p (OpenLine.ofPoly m p Polynomial.X)) = _
    rw [GroundLine.on_poly]
    have hv : GroundLine.polynomial U Polynomial.X = algebraMap K[X] U.R Polynomial.X := by
      simp [GroundLine.polynomial]
    rw [hv]
    exact along_coordinate (R:=B) (V:=T.V) X _

theorem terminal_unique (x y : (fibre U).obj (constant U K)) : x = y := by
  apply ULift.ext
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := (Algebra.TensorProduct.rid K U.R U.R).symm.surjective z
  exact (x.down.commutes a).trans (y.down.commutes a).symm

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleRegular
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m}
    {P : PointedLine K m}
open Polynomial
local notation "R₀" => OpenLine.Base (OK K) m p
local notation "E₀" => FieldView.identity K
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V] [Module.Finite (OpenLine.Base (OK K) m p) V]
    [Module.Flat (OpenLine.Base (OK K) m p) V] [Algebra.Etale (OpenLine.Base (OK K) m p) V]
local notation "B₀" => OpenLine.Base (OK K) m p
local notation "D₀" => ground U
open Matrix Frames
local notation "U₀" => chosen K m
variable {W : Type u} [Fintype W] [DecidableEq W] {Z : Type} [CommRing Z]
  {r : P.Γ →* Matrix W W Z}
set_option maxHeartbeats 2800000

theorem regular_model [Finite (P.Γ ⧸ r.ker)]
    (e : (W → Z) ≃ (fibre U₀).obj (GroundLine.changeBase p U₀ V))
    (he : ∀ γ x, P.identify γ • e x = e (r γ *ᵥ x)) :
    letI := (atBase U₀ E₀ p).toAlgebra
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra B₀ A)
      (_ : Module.Finite B₀ A) (_ : Module.Flat B₀ A) (_ : Algebra.Etale B₀ A)
      (j : (P.Γ ⧸ r.ker) ≃ (A →ₐ[B₀] (U₀).Ω)),
      ∀ γ x, P.identify γ • (points (U:=U₀) (V:=A) (p:=p)) (j x) =
        (points (U:=U₀) (V:=A) (p:=p)) (j (QuotientGroup.mk' r.ker γ * x)) := by
  letI : Algebra B₀ (ground U₀).A := (GroundLine.scalar U₀ p).toAlgebra
  letI := (atBase U₀ E₀ p).toAlgebra
  let φ : (ground U₀).A →ₐ[(U₀).R] (U₀).Ω := Algebra.ofId _ _
  have hφ : ∀ a : B₀, φ (algebraMap B₀ (ground U₀).A a) = algebraMap B₀ (U₀).Ω a :=
    fun a ↦ (at_eq U₀ p a).symm
  let Q := (points (U:=U₀) (V:=V) (p:=p))
  let t := tuple r (e.trans Q.symm)
  have h (γ : P.Γ) (x : P.Γ ⧸ r.ker) (i : Option W) :
      P.identify γ • Q (t x i) = Q (t (QuotientGroup.mk' r.ker γ * x) i) := by
    simp only [t,tuple,Equiv.trans_apply,Equiv.apply_symm_apply,he,Frames.translate]
  have hl (σ : (U₀).Ω ≃ₐ[B₀] (U₀).Ω) (x : P.Γ ⧸ r.ker) :
      ∃ y, ∀ i, t y i = σ.toAlgHom.comp (t x i) := by
    have hs : fixes U₀ E₀ p σ.toRingEquiv := σ.commutes
    let γ := P.identify.symm (fibreAuto hs.over)
    refine ⟨QuotientGroup.mk' r.ker γ * x,fun i ↦ Q.injective ?_⟩
    rw [← h,show P.identify γ = fibreAuto hs.over from P.identify.apply_symm_apply _]
    exact points_fibre (V:=V) (p:=p) (U:=U₀) σ _
  obtain ⟨A,a,b,c,d,k,f,j,hf,hj⟩ := assemble_generic U₀ E₀ p
    (tuple_injective r (e.trans Q.symm)) hl
  refine ⟨A,a,b,c,d,k,j,?_⟩
  intro γ x
  apply transported (D:=ground U₀) φ hφ f hf
  intro i
  rw [hj,hj]
  exact h γ x i

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleMark
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m}
    {P : PointedLine K m}
open Polynomial
local notation "R₀" => OpenLine.Base (OK K) m p
local notation "E₀" => FieldView.identity K
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V] [Module.Finite (OpenLine.Base (OK K) m p) V]
    [Module.Flat (OpenLine.Base (OK K) m p) V] [Algebra.Etale (OpenLine.Base (OK K) m p) V]
local notation "B₀" => OpenLine.Base (OK K) m p
local notation "D₀" => ground U
open Matrix Frames
local notation "U₀" => chosen K m
variable {W : Type u} [Fintype W] [DecidableEq W] {Z : Type} [CommRing Z]
  {r : P.Γ →* Matrix W W Z}
set_option maxHeartbeats 2800000

open Pullback.Geometric
theorem marked_torsor [Finite (P.Γ ⧸ r.ker)]
    (e : (W → Z) ≃ (fibre U₀).obj (GroundLine.changeBase p U₀ V))
    (he : ∀ γ x, P.identify γ • e x = e (r γ *ᵥ x)) :
    ∃ (T : OpenLine.Torsor (OK K) m p (P.Γ ⧸ r.ker))
      (x : Mark E₀ (regular_realization U₀ T)), ∀ g : P.Γ,
        P.identify g • x.x = (fibre U₀).map
          ((regular_realization U₀ T).r (QuotientGroup.mk' r.ker g)) x.x := by
  letI : Algebra B₀ (ground U₀).A := (GroundLine.scalar U₀ p).toAlgebra
  letI := (atBase U₀ E₀ p).toAlgebra
  let φ : (ground U₀).A →ₐ[(U₀).R] (U₀).Ω := Algebra.ofId _ _
  have hφ : ∀ a : B₀, φ (algebraMap B₀ (ground U₀).A a) = algebraMap B₀ (U₀).Ω a :=
    fun a ↦ (at_eq U₀ p a).symm
  obtain ⟨A,a,b,c,d,k,j,hj⟩ := regular_model (V:=V) (P:=P) (r:=r) (p:=p) e he
  let Q := (points (U:=U₀) (V:=A) (p:=p))
  have hl : leftAction j := by
    intro σ
    have hs : fixes U₀ E₀ p σ.toRingEquiv := σ.commutes
    let γ := P.identify.symm (fibreAuto hs.over)
    refine ⟨QuotientGroup.mk' r.ker γ,fun i z ↦ ?_⟩
    have hk := hj γ i
    rw [show P.identify γ = fibreAuto hs.over from P.identify.apply_symm_apply _,
      points_fibre (U:=U₀) (p:=p) (V:=A) σ] at hk
    exact congrArg (fun e : A →ₐ[B₀] (U₀).Ω ↦ e z) (Q.injective hk)
  obtain ⟨R,hR,hr⟩ := descend U₀ E₀ p j hl
  let T : OpenLine.Torsor (OK K) m p (P.Γ ⧸ r.ker) := { V := A, r := R, regular := hR }
  let x : Mark E₀ (regular_realization U₀ T) := ⟨Q (j 1),terminal_unique _ _⟩
  refine ⟨T,x,fun g ↦ ?_⟩
  have ht := hj g 1
  rw [mul_one] at ht
  refine ht.trans ?_
  change pairPoint (D:=ground U₀) φ hφ (j _) =
    (fibre U₀).map (deck B₀ A (ground U₀) (R _)) (pairPoint φ hφ (j 1))
  rw [pair_deck,hr,one_mul]


variable {L : Type u} [Field L] [NumberField L] [Algebra K L]

theorem finite_level [Finite (P.Γ ⧸ r.ker)] {a : P.Γ}
    (h : AtInfinity E₀ (P.identify a)) (Y : FieldView K L) (t : L) (ht : t^m ≠ 1)
    (e : (W → Z) ≃ (fibre U₀).obj (GroundLine.changeBase p U₀ V))
    (he : ∀ γ x, P.identify γ • e x = e (r γ *ᵥ x)) :
    ∃ T : OpenLine.Torsor (OK K) m p (P.Γ ⧸ r.ker),
      T.marked (PlaceRing.Split.basic K L) t
        ((QuotientGroup.mk' r.ker).comp (P.sections.path Y t ht)) ∧
      Nonempty (Branch.LaurentPoint T (OpenLine.atBase K) (QuotientGroup.mk' r.ker a)) := by
  obtain ⟨T,x,hx⟩ := marked_torsor (V:=V) (P:=P) (r:=r) (p:=p) e he
  refine ⟨T,?_,⟨x.atInfinity h _ (hx a)⟩⟩
  have hconst : FieldView.Rigidity.Constants E₀ Y (FieldView.identity L) := by
    intro z
    change Y.e (algebraMap K _ z) = _
    rw [Y.e.commutes,IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
  refine x.marked _ (P.paths.compatible Y t ht) hconst _ ?_
  intro g
  rw [FieldView.id_point,← Paths.along_path P.identify]
  exact hx _

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleResult
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open CharacterPair CharacterPair.Monodromy PadicInt PlaceRing
variable {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
  {ρ : P.Γ →* Matrix W W ℤ_[p]}
  {a : P.Γ} {v : Place L} {t : L}

theorem pole_of_geometric
    (hρ : GroundLine.integralModels P ρ)
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))
    (h : AtInfinity (FieldView.identity K) (P.identify a))
    (Y : FieldView K L) (ht : t^m ≠ 1)
    (hv : ¬ Primes.below v ∣ m) (hp : Primes.below v ≠ p)
    (hx : atField v t ∉ (into (O v)).range) :
    ∃ w : RootIdeal L, Above w v ∧ ∃ d : ℕ, 0 < d ∧
      ∃ (g : inertia w) (u : P.Γ),
        ρ (P.sections.path Y t ht g.val) * ρ u = ρ u * (ρ a)^d := by
  refine at_pole ρ Y hx hv hp hc (P.sections.path Y t ht)
    (P.sections.continuous Y t ht) a ?_
  intro n hn
  obtain ⟨V,b,c,f,r,l,e,he⟩ := hρ n hn
  exact finite_level (P:=P) (r:=reduced ρ n) (V:=V) (p:=p) h Y t ht e he

#print axioms pole_of_geometric
end Pole
end BUFM.PoleProof
end


end
