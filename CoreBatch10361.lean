import CoreBatch10322
import CoreBatch10359
import Mathlib.GroupTheory.FreeGroup.Basic


-- Positive.BettiSurjectivityAcrossQuotients
section



/-! # Betti monodromy under a change of coefficient quotient -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
theorem betti_cast (e : R ≃+* F) (g : Δ) :
    e.mapMatrix (bettiAt R r g) = bettiAt F r g :=
  Matrix.ext fun i j ↦ map_intCast e (r g i j)

theorem form_cast (e : R ≃+* F) :
    e.mapMatrix (formAt R Q).val = (formAt F Q).val :=
  Matrix.ext fun i j ↦ map_intCast e (Q.val i j)

theorem isometry_cast (e : R ≃+* F) {H : Matrix W W R}
    (h : OnImage (formAt R Q).val P H) :
    OnImage (formAt F Q).val (e.mapMatrix P) (e.mapMatrix H) := by
  have ht (M : Matrix W W R) : e.mapMatrix Mᵀ = (e.mapMatrix M)ᵀ := rfl
  have he := congrArg e.mapMatrix h.2.2
  simp only [map_mul,ht,form_cast] at he
  exact ⟨by rw [← map_mul,h.1],by rw [← map_mul,h.2.1],he⟩

theorem change_quotient (e : R ≃+* F) (h : BettiSurjective Q P r) :
    BettiSurjective Q (e.mapMatrix P) r := by
  intro H hH
  obtain ⟨Z,rfl⟩ := e.mapMatrix.surjective H
  have hr := isometry_cast e.symm hH
  change OnImage _ (e.mapMatrix.symm (e.mapMatrix P)) (e.mapMatrix.symm (e.mapMatrix Z)) at hr
  rw [RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply] at hr
  obtain ⟨g,hg⟩ := h Z hr
  refine ⟨g,?_⟩
  rw [← betti_cast e,← map_mul,hg]
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.AutomorphismsOfTheBettiImage
section


/-! # Injectivity on a self-adjoint direct summand over a ring -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
abbrev Image (P : Matrix W W R) := LinearMap.range P.toLin'

theorem fixes (hp : P * P = P) (x : Image P) : P *ᵥ x.val = x.val := by
  obtain ⟨y,hy⟩ := x.property
  rw [← hy,Matrix.toLin'_apply,mulVec_mulVec,hp]

variable {H : Matrix W W R}

def restrict (he : P * H = H) : Image P →ₗ[R] Image P :=
  (H.toLin'.domRestrict (Image P)).codRestrict (Image P) (fun x ↦ by
    refine ⟨H *ᵥ x.val,?_⟩
    rw [Matrix.toLin'_apply,mulVec_mulVec,he]
    rfl)

theorem injective {B : GL W R} (hp : P * P = P) (ha : Pᵀ * B.val = B.val * P)
    (h : OnImage B.val P H) : Function.Injective (restrict h.1) := by
  intro x y e
  have ee : H *ᵥ x.val = H *ᵥ y.val := congrArg Subtype.val e
  have hh := congrArg ((Hᵀ * B.val).mulVec) ee
  rw [mulVec_mulVec,mulVec_mulVec,h.2.2,ha,Matrix.mul_assoc,hp,
    ← mulVec_mulVec,← mulVec_mulVec,fixes hp x,fixes hp y] at hh
  exact Subtype.ext (Matrix.mulVec_injective_of_isUnit B.isUnit hh)
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.SymplecticOnTheBettiImage
section


/-! # From symplectic automorphisms to matrices supported on the Betti image -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
/-- A single topological loop realizing each symplectic automorphism
of the image of the idempotent. -/
def symplectic (Q : GL W ℤ) (P : Matrix W W R) (r : Δ →* Matrix W W ℤ) : Prop :=
  ∀ f : Image P ≃ₗ[R] Image P,
    (∀ x y : Image P, (f x).val ⬝ᵥ (formAt R Q).val *ᵥ (f y).val =
      x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val) →
    ∃ g : Δ, ∀ x : Image P, bettiAt R r g *ᵥ x.val = (f x).val

omit [DecidableEq W] in
theorem gram (x y : W → R) (A B : Matrix W W R) :
    x ⬝ᵥ (Aᵀ * B * A) *ᵥ y = (A *ᵥ x) ⬝ᵥ B *ᵥ (A *ᵥ y) := by
  rw [Matrix.mul_assoc,← mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose,
    ← mulVec_mulVec]

theorem symplectic.on_image [Finite R] (hp : P * P = P)
    (ha : Pᵀ * (formAt R Q).val = (formAt R Q).val * P)
    (h : symplectic Q P r) : BettiSurjective Q P r := by
  intro H hH
  let f := LinearEquiv.ofBijective (restrict hH.1)
    (Finite.injective_iff_bijective.mp (injective hp ha hH))
  have hf (x y : Image P) : (f x).val ⬝ᵥ (formAt R Q).val *ᵥ (f y).val =
      x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val := by
    change (H *ᵥ x.val) ⬝ᵥ _ *ᵥ (H *ᵥ y.val) = _
    rw [← gram,hH.2.2,gram,fixes hp,fixes hp]
  obtain ⟨g,hg⟩ := h f hf
  refine ⟨g,Matrix.ext_of_mulVec_single (fun i ↦ ?_)⟩
  let y : W → R := Pi.single i (1:R)
  have he : bettiAt R r g *ᵥ P *ᵥ y = H *ᵥ P *ᵥ y :=
    hg ⟨P *ᵥ y,⟨y,rfl⟩⟩
  rw [mulVec_mulVec,mulVec_mulVec,hH.2.1] at he
  exact he
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ReductionOfTheBettiSummand
section


/-! # Reduction of the image of an integral endomorphism -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
namespace ReductionMap
variable (P : Matrix W W R) (J : Ideal R)
abbrev bar := (Ideal.Quotient.mk J).mapMatrix P

def reduce : Image P →ₗ[R] Image (bar P J) where
  toFun x := ⟨(Ideal.Quotient.mk J) ∘ x.val,by
    obtain ⟨y,e⟩ := x.property
    refine ⟨(Ideal.Quotient.mk J) ∘ y,?_⟩
    rw [Matrix.toLin'_apply,← e,Matrix.toLin'_apply]
    exact funext (fun i ↦ ((Ideal.Quotient.mk J).map_mulVec P y i).symm)⟩
  map_add' x y := Subtype.ext (funext (fun i ↦ map_add _ (x.val i) (y.val i)))
  map_smul' a x := Subtype.ext (funext fun i ↦ by
    change Ideal.Quotient.mk J (a*x.val i) = a • (Ideal.Quotient.mk J (x.val i))
    rw [map_mul,Algebra.smul_def,Ideal.Quotient.algebraMap_eq])

theorem onto : Function.Surjective (reduce P J) := by
  rintro ⟨x,y,rfl⟩
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (y i)
  refine ⟨⟨P *ᵥ z,⟨z,rfl⟩⟩,Subtype.ext ?_⟩
  have h : Ideal.Quotient.mk J ∘ z = y := funext hz
  rw [← h]
  exact funext fun i ↦ (Ideal.Quotient.mk J).map_mulVec P z i
end ReductionMap
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.KernelOnTheBettiSummand
section


/-! # The kernel of reduction on the image of the Betti projector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
namespace ReductionMap
variable (P : Matrix W W R) (J : Ideal R)
abbrev multiples := J • (⊤ : Submodule R (Image P))

theorem kernel (hp : P * P = P) : multiples P J = LinearMap.ker (reduce P J) := by
  apply le_antisymm
  · apply Submodule.smul_le.mpr
    intro a ha x _
    rw [LinearMap.mem_ker,map_smul]
    apply Subtype.ext
    funext i
    change a • (Ideal.Quotient.mk J (x.val i)) = (0 : R ⧸ J)
    rw [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      zero_mul]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let g := P.toLin'.rangeRestrict
  have hg : g x.val = x := Subtype.ext (fixes hp x)
  have h : g x.val ∈ multiples P J := by
    rw [← Finset.univ_sum_single x.val,map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hz : x.val i ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (congrArg (fun y : Image (bar P J) ↦ y.val i) hx)
    have e : (Pi.single i (x.val i) : W → R) = x.val i • Pi.single i 1 := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [e,map_smul]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  exact hg ▸ h
end ReductionMap
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.BaseChangeOfTheBettiImage
section


/-! # A quotient of the integral Betti summand and its pairing -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
namespace ReductionMap
variable (P : Matrix W W R) (J : Ideal R)
abbrev Fibre := (Image P) ⧸ multiples P J

def comparison (hp : P * P = P) : Fibre P J ≃ₗ[R] Image (bar P J) :=
  (Submodule.quotEquivOfEq _ _ (kernel P J hp)).trans
    ((reduce P J).quotKerEquivOfSurjective (onto P J))

theorem compare_mk (hp : P * P = P) (x : Image P) :
    comparison P J hp (Submodule.Quotient.mk x) = reduce P J x := by
  rw [comparison,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  rfl

theorem vector (M : Matrix W W R) (v : W → R) :
    (Ideal.Quotient.mk J ∘ (M *ᵥ v)) =
      (bar M J) *ᵥ (Ideal.Quotient.mk J ∘ v) :=
  funext fun i ↦ (Ideal.Quotient.mk J).map_mulVec M v i

theorem pairing (Q : GL W ℤ) (x y : Image P) :
    Ideal.Quotient.mk J (x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val) =
      (reduce P J x).val ⬝ᵥ (formAt (R ⧸ J) Q).val *ᵥ (reduce P J y).val := by
  have h : bar (formAt R Q).val J = (formAt (R ⧸ J) Q).val :=
    Matrix.ext fun i k ↦ map_intCast (Ideal.Quotient.mk J) (Q.val i k)
  rw [RingHom.map_dotProduct,vector,h]
  rfl
end ReductionMap
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.IsometryOnTheIntegralQuotient
section


/-! # The symplectic condition on the integral quotient -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
namespace ReductionMap
variable (P : Matrix W W R) (J : Ideal R)
/-- Preservation of the integral pairing modulo the coefficient ideal,
expressed on arbitrary representatives. -/
def symplecticMod (Q : GL W ℤ) (f : Fibre P J ≃ₗ[R] Fibre P J) : Prop :=
  ∀ x y z t : Image P, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk z →
    f (Submodule.Quotient.mk y) = Submodule.Quotient.mk t →
      Ideal.Quotient.mk J (z.val ⬝ᵥ (formAt R Q).val *ᵥ t.val) =
        Ideal.Quotient.mk J (x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val)

variable (hp : P * P = P) (f : Image (bar P J) ≃ₗ[R ⧸ J] Image (bar P J))

def onQuotient (hp : P * P = P) :=
  ((comparison P J hp).trans (f.restrictScalars R)).trans (comparison P J hp).symm

theorem on_representatives (x : Image P) :
    comparison P J hp (onQuotient P J f hp (Submodule.Quotient.mk x)) = f (reduce P J x) := by
  rw [onQuotient,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply,compare_mk]
  rfl

theorem preserves (hp : P * P = P)
    (h : ∀ x y : Image (bar P J), (f x).val ⬝ᵥ (formAt (R ⧸ J) Q).val *ᵥ (f y).val =
        x.val ⬝ᵥ (formAt (R ⧸ J) Q).val *ᵥ y.val) :
    symplecticMod P J Q (onQuotient P J f hp) := by
  intro x y z t hx hy
  have ex := congrArg (comparison P J hp) hx
  have ey := congrArg (comparison P J hp) hy
  rw [on_representatives,compare_mk] at ex ey
  rw [pairing,pairing,← ex,← ey,h]
end ReductionMap
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.IntegralQuotientBettiAction
section


/-! # Loop actions before and after reduction of the Betti projector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {W Δ : Type u} [Fintype W] [DecidableEq W] [Group Δ]
    {Q : GL W ℤ} {r : Δ →* Matrix W W ℤ} {P : Matrix W W R}
namespace ReductionMap
variable (P : Matrix W W R) (J : Ideal R)
/-- Every symplectic automorphism of the quotient of the integral
lattice is induced by the action of a topological loop. -/
def ontoSp (Q : GL W ℤ) (r : Δ →* Matrix W W ℤ) : Prop :=
  ∀ f : Fibre P J ≃ₗ[R] Fibre P J, symplecticMod P J Q f →
    ∃ g : Δ, ∀ x : Image P, ∃ y : Image P,
      y.val = bettiAt R r g *ᵥ x.val ∧
        f (Submodule.Quotient.mk x) = Submodule.Quotient.mk y

theorem action (r : Δ →* Matrix W W ℤ) (g : Δ) (x y : Image P)
    (he : y.val = bettiAt R r g *ᵥ x.val) :
    (reduce P J y).val = bettiAt (R ⧸ J) r g *ᵥ (reduce P J x).val := by
  have h : bar (bettiAt R r g) J = bettiAt (R ⧸ J) r g :=
    Matrix.ext fun i k ↦ map_intCast (Ideal.Quotient.mk J) (r g i k)
  change Ideal.Quotient.mk J ∘ y.val = _
  rw [he,vector,h]
  rfl

theorem ontoSp.on_image (hp : P * P = P) (h : ontoSp P J Q r) :
    symplectic Q (bar P J) r := by
  intro f hf
  obtain ⟨g,hg⟩ := h (onQuotient P J f hp) (preserves P J f hp hf)
  refine ⟨g,fun z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := onto P J z
  obtain ⟨y,hy,e⟩ := hg x
  have h' := congrArg (comparison P J hp) e
  rw [on_representatives,compare_mk] at h'
  rw [h',action P J r g x y hy]
end ReductionMap
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.TheLinearActionOnTheIntegralSummand
section


/-! # Restricting a commuting matrix action to an integral summand -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}
namespace LatticeAction
variable (J : Ideal R) (h : ∀ g, Commute (A g) P)

def restrict (g : Δ) : End R (Image P) :=
  (Matrix.toLin' (A g)).restrict (p:=Image P) (q:=Image P) (by
    rintro _ ⟨v,rfl⟩
    refine ⟨A g *ᵥ v,?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec,(h g).eq])

theorem vector (g : Δ) (x : Image P) : (restrict h g x).val = A g *ᵥ x.val := rfl

def onImage : Δ →* End R (Image P) where
  toFun := restrict h
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [vector,map_one,Matrix.one_mulVec]
    rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    rw [End.mul_apply,vector,vector,vector,map_mul,Matrix.mulVec_mulVec]

theorem preserves_ideal (g : Δ) :
    multiples P J ≤ (multiples P J).comap (onImage h g) := by
  rw [← Submodule.map_le_iff_le_comap,multiples,Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

def onFibre : Δ →* End R (Fibre P J) where
  toFun g := (multiples P J).mapQ (multiples P J) (onImage h g) (preserves_ideal J h g)
  map_one' := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      rw [Submodule.mapQ_apply,map_one]
      rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ w =>
      rw [End.mul_apply,Submodule.mapQ_apply,Submodule.mapQ_apply,Submodule.mapQ_apply,map_mul]
      rfl

def action : Δ →* (Fibre P J ≃ₗ[R] Fibre P J) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fibre P J)).toMonoidHom.comp
    (onFibre J h).toHomUnits

theorem act_mk (g : Δ) (x : Image P) :
    action J h g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (restrict h g x) := rfl
end LatticeAction
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.TheSymplecticActionOnTheLatticeQuotient
section


/-! # The symplectic action on the lattice quotient -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}
namespace LatticeAction
variable (J : Ideal R) (h : ∀ g, Commute (A g) P)

theorem form_preserved (g : Δ) (hg : (A g)ᵀ * (formAt R Q).val * A g = (formAt R Q).val)
    (x y : Image P) :
    (restrict h g x).val ⬝ᵥ (formAt R Q).val *ᵥ (restrict h g y).val =
      x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val := by
  rw [vector,vector,← Matrix.vecMul_transpose (A g) x.val,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hg]

theorem symplectic (hp : P * P = P) (g : Δ)
    (hg : (A g)ᵀ * (formAt R Q).val * A g = (formAt R Q).val) :
    symplecticMod P J Q (action J h g) := by
  intro x y z t hz ht
  rw [act_mk] at hz ht
  have h₁ := congrArg (comparison P J hp) hz
  have h₂ := congrArg (comparison P J hp) ht
  rw [compare_mk,compare_mk] at h₁ h₂
  rw [pairing,← h₁,← h₂,← pairing,form_preserved h g hg]

def onto (Q : GL W ℤ) (h : ∀ g, Commute (A g) P) : Prop :=
  ∀ f : Fibre P J ≃ₗ[R] Fibre P J, symplecticMod P J Q f → f ∈ (action J h).range

theorem on_lattice {r : Δ →* Matrix W W ℤ} (h : ∀ g, Commute (bettiAt R r g) P)
    (hs : onto J Q h) : ontoSp P J Q r := by
  intro f hf
  obtain ⟨g,hg⟩ := hs f hf
  refine ⟨g,fun x ↦ ⟨restrict h g x,rfl,?_⟩⟩
  rw [← hg]
  exact act_mk J h g x
end LatticeAction
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.ThePrimeDivisorsOfTheCoefficientIdeal
section



/-! # The residue characteristics of the prime divisors of a coefficient ideal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual

abbrev Divisors (J : Ideal R) := { I : Ideal R // J ≤ I ∧ I.IsPrime }

def prime (i : Divisors J) := ringChar (R ⧸ i.val)

theorem finite (h : Good J) : Finite (Divisors J) := by
  haveI := h.finite
  let f : Divisors J → Set (R ⧸ J) := fun i ↦ (i.val.map (Ideal.Quotient.mk J) : Set _)
  have he (i : Divisors J) :
      Ideal.comap (Ideal.Quotient.mk J) (i.val.map (Ideal.Quotient.mk J)) = i.val := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change i.val ⊔ RingHom.ker (Ideal.Quotient.mk J) = i.val
    rw [Ideal.mk_ker,sup_eq_left.mpr i.property.1]
  apply Finite.of_injective f
  intro i j hij
  have h' : i.val.map (Ideal.Quotient.mk J) = j.val.map (Ideal.Quotient.mk J) :=
    SetLike.coe_injective hij
  exact Subtype.ext (by rw [← he i,h',he j])

theorem finite_residue (h : Good J) (i : Divisors J) : Finite (R ⧸ i.val) := by
  haveI := h.finite
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective i.property.1)

theorem is_prime (h : Good J) (i : Divisors J) : (prime i).Prime := by
  haveI := finite_residue h i
  haveI := i.property.2
  exact CharP.char_is_prime (R ⧸ i.val) (ringChar _)

theorem cast_mem (i : Divisors J) (n : ℕ) : (n:R) ∈ i.val ↔ prime i ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,prime,CharP.cast_eq_zero_iff _ (ringChar (R ⧸ i.val))]

theorem injective (h : Good J) : Function.Injective (prime (J:=J)) := by
  intro i j e
  apply Subtype.ext
  apply h.distinct _ _ i.property.2 j.property.2 i.property.1 j.property.1
  intro n
  rw [cast_mem,cast_mem,e]

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.PassingBetweenQuotientsOfTheBettiLattice
section


/-! # Reduction at a prime divisor of the coefficient ideal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual
variable (i : Divisors J)

theorem annihilates (r : R) (hr : r ∈ I) (x : Fibre P I) : r • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change Submodule.Quotient.mk (p:=multiples P I) (r • y) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)

def pass : Fibre P J →ₗ[R] Fibre P i.val :=
  Submodule.factor (Submodule.smul_mono i.property.1 le_rfl)

theorem pass_mk (x : Image P) :
    pass i (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

def descend (f : End R (Fibre P J)) : End R (Fibre P i.val) :=
  (multiples P i.val).liftQ (((pass i).comp f).comp (multiples P J).mkQ) (by
    apply Submodule.smul_le.mpr
    intro r hr x _
    rw [LinearMap.mem_ker,map_smul]
    exact annihilates r hr _)

theorem descend_pass (f : End R (Fibre P J)) (x : Fibre P J) :
    descend i f (pass i x) = pass i (f x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ y => rfl

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.SeparatingThePrimeDivisorsByIntegralPowers
section


/-! # An exponent isolating any one of the residue characteristics -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual

theorem isolate (h : Good J) (i : Divisors J) :
    ∃ a : ℕ, a ≡ 1 [MOD prime i] ∧ ∀ j : Divisors J, j ≠ i → a ≡ 0 [MOD prime j] := by
  letI := finite h
  letI := Fintype.ofFinite (Divisors J)
  let S := Finset.univ.erase i
  have hc : (prime i).Coprime (∏ j ∈ S, prime j) := by
    rw [Nat.coprime_prod_right_iff]
    intro j hj
    apply (Nat.coprime_primes (is_prime h i) (is_prime h j)).mpr
    exact fun e ↦ (Finset.mem_erase.mp hj).1 (injective h e.symm)
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hc 1 0
  refine ⟨a,ha,fun j hj ↦ ?_⟩
  exact Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem prime
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)) hb

theorem congruent_pow {G : Type u} [Monoid G] {g : G} {a b p : ℕ}
    (hp : g ^ p = 1) (h : a ≡ b [MOD p]) : g ^ a = g ^ b := by
  have e : a % orderOf g = b % orderOf g :=
    Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hp) h
  exact (pow_mod_orderOf g a).symm.trans
    ((congrArg (fun i ↦ g ^ i) e).trans (pow_mod_orderOf g b))

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.PowersOfAUnipotentEndomorphismOfIndexTwo
section


/-! # Powers of a unipotent operator of index at most two -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual

theorem powers {B : Type u} [Ring B] {T : B} (h : (T - 1)^2 = 0) (n : ℕ) :
    T^n = 1 + n • (T - 1) := by
  have hT : (T - 1) * T = T - 1 := by
    rwa [sq,mul_sub,mul_one,sub_eq_zero] at h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,hT,add_smul,one_smul]
    abel

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.PrescribingOneProjectionOfAWord
section



/-! # Prescribing one projection of a word and killing the other projections -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual
variable {α : Type u} {G : Divisors J → Type u} [∀ i, Group (G i)]
    (π : ∀ i, FreeGroup α →* G i)
    (orders : ∀ i x, π i (FreeGroup.of x) ^ prime i = 1)

include orders in
theorem single (h : Good J) (i : Divisors J) (w : FreeGroup α) :
    ∃ t : FreeGroup α, π i t = π i w ∧ ∀ j, j ≠ i → π j t = 1 := by
  obtain ⟨a,ha,hb⟩ := isolate h i
  let f : FreeGroup α →* FreeGroup α := FreeGroup.lift fun x ↦ FreeGroup.of x ^ a
  have hi : (π i).comp f = π i := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,show f (FreeGroup.of x) = _ from FreeGroup.lift.of,
      map_pow,congruent_pow (orders i x) ha,pow_one]
  refine ⟨f w,DFunLike.congr_fun hi w,fun j hj ↦ ?_⟩
  have h₀ : (π j).comp f = 1 := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,show f (FreeGroup.of x) = _ from FreeGroup.lift.of,
      map_pow,congruent_pow (orders j x) (hb j hj),pow_zero,MonoidHom.one_apply]
  exact DFunLike.congr_fun h₀ w

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.ReductionOfAnAutomorphismOfTheLatticeQuotient
section


/-! # Descending equivalences to a prime divisor -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual
variable (i : Divisors J)

def push (f : Fibre P J ≃ₗ[R] Fibre P J) : Fibre P i.val ≃ₗ[R] Fibre P i.val :=
  { descend i f.toLinearMap with
    invFun := descend i f.symm.toLinearMap
    left_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        let z : Fibre P J := Submodule.Quotient.mk y
        change descend i f.symm.toLinearMap (descend i f.toLinearMap (pass i z)) = pass i z
        rw [descend_pass,descend_pass]
        exact congrArg (pass i) (f.symm_apply_apply z)
    right_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        let z : Fibre P J := Submodule.Quotient.mk y
        change descend i f.toLinearMap (descend i f.symm.toLinearMap (pass i z)) = pass i z
        rw [descend_pass,descend_pass]
        exact congrArg (pass i) (f.apply_symm_apply z) }

theorem push_pass (f : Fibre P J ≃ₗ[R] Fibre P J) (x : Fibre P J) :
    push i f (pass i x) = pass i (f x) :=
  descend_pass i f.toLinearMap x

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end
