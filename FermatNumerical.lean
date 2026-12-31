import CoreBatch10465
import CoreBatch10433
import Packed743.B0063
import Mathlib.RingTheory.Norm.Transitivity






/-! # Comparing arbitrary prime-field subobjects with the numerical criterion -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization.FermatGround
open Module TensorProduct Finset
open scoped Classical TensorProduct
open BUFM.Periods.Weil.Splitting
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 420000

open BUFM.PositiveBG.AtCoefficient.PrimitiveDescent
open BUFM.Dwork.DualPair.Integral.Bundle.Filtered
variable {p h : ℕ} [Fact p.Prime] {J W : Type u}

def raiseVec : (W → ℚ_[p]) →ₗ[ℚ_[p]] (W → PrimeField.{u} p) where
  toFun x i := ULift.up (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem raise_inj : Function.Injective (raiseVec (W:=W) (p:=p)) :=
  fun _ _ he ↦ funext fun i ↦ congrArg ULift.down (congrFun he i)

variable {u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p])}
    {A : Submodule (PrimeField.{u} p) (W → PrimeField.{u} p)}

def carried (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p]))
    (A : Submodule (PrimeField.{u} p) (W → PrimeField.{u} p)) : Prop :=
  ∀ y, y ∈ A ↔ ∃ x, raiseVec (u x) = y

theorem carried_top : carried (W:=W) (p:=p) LinearMap.id ⊤ :=
  fun y ↦ ⟨fun _ ↦ ⟨fun i ↦ (y i).down,rfl⟩, fun _ ↦ Submodule.mem_top⟩

theorem has_image (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p])) : ∃ A, carried u A := by
  let L := raiseVec.comp u
  let A : Submodule (PrimeField.{u} p) (W → PrimeField.{u} p) := {
    carrier := Set.range L
    zero_mem' := ⟨0,map_zero L⟩
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x+y,map_add L _ _⟩
    smul_mem' := by
      rintro c _ ⟨x,rfl⟩
      exact ⟨c.down • x,map_smul L c.down x⟩ }
  exact ⟨A,fun _ ↦ Iff.rfl⟩

def identify (hu : Function.Injective u) (hA : carried u A) :
    (J → ℚ_[p]) ≃ₗ[ℚ_[p]] A := by
  let f := (raiseVec.comp u).codRestrict (A.restrictScalars ℚ_[p]) fun x ↦ (hA _).mpr ⟨x,rfl⟩
  refine LinearEquiv.ofBijective f ⟨fun _ _ e ↦ hu (raise_inj (congrArg Subtype.val e)),?_⟩
  intro y
  obtain ⟨x,hx⟩ := (hA _).mp y.property
  exact ⟨x,Subtype.ext hx⟩

theorem ground_rank : finrank ℚ_[p] (PrimeField.{u} p) = 1 :=
  (ULift.moduleEquiv : PrimeField.{u} p ≃ₗ[ℚ_[p]] ℚ_[p]).finrank_eq.trans (finrank_self _)

theorem step_rank (hu : Function.Injective u) (hA : carried u A)
    (X : Submodule (PrimeField.{u} p) (W → PrimeField.{u} p)) :
    finrank (PrimeField.{u} p) ↥(A ⊓ X) =
      finrank ℚ_[p] ((Origin.rational (down p) X).comap u) := by
  let Y := (Origin.rational (down p) X).comap u
  let Z := A ⊓ X
  let f := ((raiseVec.comp u).comp Y.subtype).codRestrict (Z.restrictScalars ℚ_[p])
    fun x ↦ ⟨(hA _).mpr ⟨x.val,rfl⟩,x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ e ↦ Subtype.ext (hu (raise_inj (congrArg Subtype.val e)))
    intro y
    obtain ⟨x,hx⟩ := (hA _).mp y.property.1
    have hr : raiseVec (u x) ∈ X := hx.symm ▸ y.property.2
    exact ⟨⟨x,hr⟩,Subtype.ext hx⟩
  have hr := Module.finrank_mul_finrank ℚ_[p] (PrimeField.{u} p) ↥Z
  rw [ground_rank, one_mul] at hr
  exact hr.trans (LinearEquiv.ofBijective f hf).finrank_eq.symm

variable [Fintype W] {φ : Matrix W W (PrimeField.{u} p)}
    {ψ : (J → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])}

theorem natural (φ : Matrix W W (PrimeField.{u} p)) (x : W → ℚ_[p]) :
    φ.mulVecLin (raiseVec x) = raiseVec (((down p).toRingHom.mapMatrix φ).mulVecLin x) := by
  funext i
  apply (down p).injective
  change (down p).toRingHom ((φ.mulVec (raiseVec x)) i) = _
  rw [(down p).toRingHom.map_mulVec]
  rfl

theorem stable (hA : carried u A)
    (he : ((down p).toRingHom.mapMatrix φ).mulVecLin.comp u = u.comp ψ) :
    preserved φ.mulVecLin A := by
  intro y hy
  obtain ⟨x,rfl⟩ := (hA _).mp hy
  exact (hA _).mpr ⟨ψ x, by rw [natural,show ((down p).toRingHom.mapMatrix φ).mulVecLin (u x)
                                  = u (ψ x) from DFunLike.congr_fun he x]⟩

theorem newton_image (hu : Function.Injective u) (hA : carried u A)
    (he : ((down p).toRingHom.mapMatrix φ).mulVecLin.comp u = u.comp ψ)
    (ha : preserved φ.mulVecLin A) :
    newton (degree p) φ.mulVecLin A ha = ((LinearMap.det ψ).valuation : ℚ) := by
  let f : A →ₗ[PrimeField.{u} p] A := φ.mulVecLin.restrict ha
  let e := identify hu hA
  have hf : f.restrictScalars ℚ_[p] = e.toLinearMap.comp (ψ.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply]
    apply Subtype.ext
    change φ.mulVecLin (raiseVec (u x)) = raiseVec (u (ψ x))
    rw [natural]
    exact congrArg raiseVec (DFunLike.congr_fun he x)
  have hd : newton (degree p) φ.mulVecLin A ha = degree p (LinearMap.det f) := by
    rw [← LinearMap.det_toMatrix (Module.finBasis (PrimeField.{u} p) A) f]
    unfold newton
    dsimp only
    rw [Basis.det_apply]
    apply congrArg (degree p)
    apply congrArg Matrix.det
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [hd,degree,ground_rank,Nat.cast_one,div_one,← LinearMap.det_restrictScalars,hf,
    LinearMap.det_conj]

variable {T : ℤ → Submodule (PrimeField.{u} p) (W → PrimeField.{u} p)}
theorem hodge_image (hu : Function.Injective u) (hA : carried u A)
    (ht : Antitone T) (h₀ : T 0 = ⊤) (hh : T ((h:ℤ)+1) = ⊥) :
    Trivialization.hodge (extendSteps T) A =
      (Origin.degree h (fun j ↦ Origin.rational (down p) (T j)) u : ℚ) := by
  rw [sum_steps ht h₀ hh,Origin.degree,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [step_rank hu hA,Int.cast_natCast]

theorem admissible (ht : Antitone T) (h₀ : T 0 = ⊤) (hh : T ((h:ℤ)+1) = ⊥)
    (hn : numerical (degree p) φ.mulVecLin (extendSteps T) ⊤) :
    Origin.Admissible h (fun j ↦ Origin.rational (down p) (T j))
      ((down p).toRingHom.mapMatrix φ).mulVecLin := by
  obtain ⟨ha,htot,hsub⟩ := hn
  constructor
  · have he : ((down p).toRingHom.mapMatrix φ).mulVecLin.comp LinearMap.id =
        LinearMap.id.comp ((down p).toRingHom.mapMatrix φ).mulVecLin := rfl
    rw [hodge_image Function.injective_id carried_top ht h₀ hh,
      newton_image Function.injective_id carried_top he] at htot
    exact_mod_cast htot
  intro J _ u ψ hu he
  obtain ⟨A,hA⟩ := has_image u
  have hle := hsub A le_top (stable hA he)
  rw [hodge_image hu hA ht h₀ hh,newton_image hu hA he] at hle
  exact_mod_cast hle

end BUFM.Periods.Weil.RationalDescent.Trivialization.FermatGround
