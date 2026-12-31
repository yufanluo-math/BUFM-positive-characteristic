import CoreBatch10340
import CoreBatch00741
import BUFM.PositiveNormalization
import CoreBatch10332
import CoreBatch00293
import CoreBatch10319
import CoreBatch10345
import CoreBatch00391
import CoreBatch00369
import CoreBatch00388
import CoreBatch00425
import CoreBatch10324


-- Positive.CentralWeightFormula
section





/-! # The determinant shift for the weight-zero local parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Jacquet
variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {a : (N →ₐ[ℚ] Ω) → ι → ℤ} {R : Data N (Fintype.card ι)}


omit [IsAlgClosed Ω] [LinearOrder ι] in
theorem total_zero (ha : weightZero a) (φ : N →ₐ[ℚ] Ω) :
    totalWeight a φ = (triangles (Fintype.card ι) : ℤ) := by
  obtain ⟨σ,h⟩ := ha φ
  rw [totalWeight,triangles]
  simp only [h,Nat.cast_sum]
  exact (σ.sum_comp (fun j ↦ (j.val:ℤ))).trans
    (Fin.sum_univ_eq_sum_range (fun j ↦ (j:ℤ)) _)

omit [IsAlgClosed Ω] [CharZero Ω] [NumberField N] in
theorem matrix_det (e : Ω ≃+* ℂ) (v : Place N) :
    (matrix e R v).det = e.symm (R.good v).val.det := by
  have h : (R.indexed v).val.det = (R.good v).val.det :=
    Matrix.det_reindex_self (Fintype.equivFin ι).symm _
  rw [matrix,← RingEquiv.map_det,h]

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.NormTwistOfCentralCharacter
section


/-! # The Hecke character supplying the normalized determinant -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Jacquet
variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {a : (N →ₐ[ℚ] Ω) → ι → ℤ} {R : Data N (Fintype.card ι)}


def centerTwist (e : Ω ≃+* ℂ) (d : Ideals N →* ℂˣ) (m : ℕ) :=
  (Units.map e.symm.toRingHom.toMonoidHom).comp d * (inverseNorm N Ω)⁻¹ ^ m

omit [LinearOrder ι] in
theorem center_type (e : Ω ≃+* ℂ) (d : Ideals N →* ℂˣ) (q : ℕ)
    (hd : ∀ z, InRay q z → d (principal N z) = 1) (h : CM Q)
    (ha : weightZero a) :
    InfinityType q (totalWeight a) (centerTwist e d (triangles (Fintype.card ι))) := by
  obtain ⟨c,hc⟩ := cm_involution h.real h.imaginary h.degree
  intro z hz
  rw [centerTwist,MonoidHom.mul_apply,MonoidHom.comp_apply,hd z hz,map_one,one_mul,
    MonoidHom.pow_apply,MonoidHom.inv_apply,inverseNorm_type c hc h.imaginary q z hz]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_inv_eq_inv_val,monomial_eval,monomial_eval]
  simp only [zpow_neg,zpow_one,Finset.prod_inv_distrib,inv_inv,← Finset.prod_pow,
    total_zero ha,zpow_natCast]

omit [IsAlgClosed Ω] in
theorem center_value (e : Ω ≃+* ℂ) (d : Ideals N →* ℂˣ) (m : ℕ) (v : Place N) :
    IdealValues (centerTwist e d m) v = e.symm ((d (primeIdeal v)).val * (Primes.norm v:ℂ)^m) := by
  rw [IdealValues,centerTwist,MonoidHom.mul_apply,MonoidHom.comp_apply,
    MonoidHom.pow_apply,MonoidHom.inv_apply,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val,inverseNorm_prime,inv_inv,map_mul,map_pow,map_natCast]
  rfl

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeightZeroClassTests
section



/-! # Classical weights and the finite central character in weight zero -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Jacquet
variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {a : (N →ₐ[ℚ] Ω) → ι → ℤ} {R : Data N (Fintype.card ι)}


/-- The unshifted central character on the finite ideles in weight
zero, and the unramified Satake determinant formula. -/
def UnitaryCenter (R : Data N n) : Prop :=
  ∃ q : ℕ, q ≠ 0 ∧ ∃ d : Ideals N →* ℂˣ, (∀ z, InRay q z → d (principal N z) = 1) ∧
    AtGood fun z : Frobenius N ↦ (R.good z.v).val.det =
      (d (primeIdeal z.v)).val * (Primes.norm z.v:ℂ)^(triangles n)

theorem center (e : Ω ≃+* ℂ) (h : CM Q) (hu : UnitaryCenter R) (ha : weightZero a) :
    Central (matrix e R) a := by
  obtain ⟨q,hq,d,hd,D,hD,hv⟩ := hu
  refine ⟨q,hq,_,center_type e d q hd h ha,D,hD,fun z hz ↦ ?_⟩
  dsimp only at hv ⊢
  rw [center_value,matrix_det,hv z hz]

structure Weights (Y : Classes.{u}) : Prop where
  zero : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.classes N (Fintype.card ι)).Rep) (a : (N →ₐ[ℚ] Y.C) → ι → ℤ),
    Y.labels π a → weightZero a → (Y.classes N _).weightZero π
  central : ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] {n : ℕ} (Q : FieldView L N) (π : (Y.classes N n).Rep),
    CM Q → Y.polar Q π → (Y.classes N n).weightZero π →
      UnitaryCenter ((Y.classes N n).parameter π)

theorem forms_identification (h : Weights Y) : Y.forms.Identification Y.packets where
  cm := by
    rintro H K ι _ _ _ _ _ _ _ Q P a ⟨hc,π,hπ,hw,hp⟩ ha
    have he := h.zero π a hw ha
    exact ⟨_,⟨hc,π,hπ,he,rfl⟩,hp,center Y.complex hc (h.central Q π hc hπ he) ha⟩
  real := by
    rintro K ι _ _ _ _ P _ ⟨h,π,hπ,hd,hp⟩
    exact ⟨_,⟨h,π,hπ,hd,rfl⟩,hp⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CuspidalTransport
section



/-! # Passing a cuspidal comparison through an intertwiner -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L}

open Primes
variable {F : Type u} [Field F] {Z : MarkedSet p J}
    [Fact p.Prime] {A : ResidueMaps Z P L}
set_option synthInstance.maxHeartbeats 242000

open PositiveBG.PlaceRing Monodromy Monodromy.Expansion Isobaric
variable {k : J} {G H W : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace F]
    [AddCommGroup W] [Module F W] {a : localGL L ι k →* Module.End F W}
    {π : H →* G} {recip : H →* (L k).Fˣ}
    {σ : G →* G} {ε : G →* Fˣ} {C : Ranks ι} {B : C.Choices σ ε}
namespace AtResidue
variable (D : AtResidue A k F)
set_option maxHeartbeats 4000000

variable {W₁ : Type u} [AddCommGroup W₁] [Module F W₁] {D}
    {a₁ : localGL L ι k →* Module.End F W₁}
omit [Fintype J] [DecidableEq J] [Fact p.Prime] in
theorem FromFactors.transport (h : D.FromFactors a B π recip) (f : W →ₗ[F] W₁)
    (hf : Function.Injective f) (he : ∀ g v, f (a g v) = a₁ g (f v)) :
    D.FromFactors a₁ B π recip := by
  letI := D.t.top
  letI := D.t.ring
  intro ψ hψ
  exact h ψ (Isobaric.Chamber.restrictPrincipal hψ f hf he)

end AtResidue

end BUFM.Control.Panel

end
end


-- Positive.PeriodCharacterFromExactness
section


/-! # Identifying the inertia action and the weight on a quotient line -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

namespace ExactWithDescent
variable {Y} (E₀ : Y.ExactWithDescent r u ε)

theorem recover_line (hi : E₀.inBasis θ)
    (a : Y.rational.Intrinsic C) (b : Y.period.forget.WeaklyAdmissible C)
    (a' : Y.rational.Intrinsic C') (b' : Y.period.forget.WeaklyAdmissible C')
    (h : Y.component.compatible.X.corresponds C U)
    (h' : Y.component.compatible.X.corresponds C' W)
    (e : LineLayer (Y.X.flags Y.regular) Φ M θ U W z χ w)
    (δ : G →* F) (hs : ByScalar r (E₀.object C a b) (E₀.object C' a' b') δ) :
    E₀.characters.lines δ χ w := by
  have hl := Y.component.compatible.X.included h h' e.inc
  have hr : finrank F (E₀.object C' a' b') = finrank F (E₀.object C a b) + 1 := by
    rw [E₀.rank_of_object a b h,E₀.rank_of_object a' b' h',e.one]
  obtain ⟨hδ,hd,hw⟩ := E₀.quotient C (Y.admissible_actions a) b C'
    (Y.admissible_actions a') b' δ hl hr hs
  refine ⟨Y.recognized E₀.characters h h' e δ hδ hd,?_⟩
  obtain ⟨x,hx,hn⟩ := Y.detected a' h' e
  have hv : Y.X.read x ∈ W := by
    rw [← Y.projected_eq a' h']
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  funext t
  have ht := hw t x hx
  rw [Y.projected_eq a h,hi] at ht
  have hm := U.sub_mem (e.units t _ hv) ht
  rw [sub_sub_sub_cancel_left,← sub_smul] at hm
  by_contra he
  exact hn ((U.smul_mem_iff (sub_ne_zero.mpr he)).mp hm)

def inverse (hi : E₀.inBasis θ) (weak : Y.period.forget.WeaklyAdmissible ⊤) :
    (Y.component.ambient weak).Inverse M θ r E₀.characters.lines where
  image := E₀.object
  rank C a b := (E₀.rank _ (Y.admissible_actions a) b).trans
    (congrArg (· * finrank F (E₀.object C a b)) Y.labelled_count.symm)
  stable C a b := E₀.stable C (Y.admissible_actions a) b
  mono C a b D f g := E₀.mono C (Y.admissible_actions a) b D (Y.admissible_actions f) g
  line _ a b _ f g _ _ _ _ _ δ h h' e hs := E₀.recover_line hi a b f g h h' e δ hs

end ExactWithDescent
end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ComparisonBeforeQuotients
section


/-! # Exact periods with descent prior to quotient calculations -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}
variable [Group I] {u : I →* G} {ε : I → F} {a : ℕ → F}

open scoped Classical

structure ExactComparison (κ : ℤ_[p] →+* F) (r : G →* Matrix ι ι F)
    (u : I →* G) (ε : I → F) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  A : Description κ ν Φ M
  weak : A.period.forget.WeaklyAdmissible ⊤
  comparison : A.ExactWithDescent r u ε
  inertia : comparison.inBasis θ

def ExactComparison.labelled (C : ExactComparison κ r u ε ν Φ θ) :
    LabelledComparison κ r u ε ν Φ θ := by
  letI := C.scalar
  letI := C.normal
  exact {
    M := C.M
    A := C.A
    weak := C.weak
    L := C.comparison.characters.lines
    realize := C.comparison.inverse C.inertia C.weak
    laws := C.comparison.characters.laws }

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OrdinaryWithExactPeriods
section



/-! # Ordinary comparison with the exact inverse period functor -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000


open Weil.Splitting.Spectral
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {T : Theory H I S F}
    {u : I →* H} {ε : I → F} {ν : Slope F q}

def Theory.exactPeriods (T : Theory H I S F) (κ : ℤ_[p] →+* F) (u : I →* H)
    (ε : I → F) (ν : Slope F q) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι ≃ Fin (Fintype.card ι)) (r : H →* Matrix ι ι F)
    (x : Fin (Fintype.card ι) → Entry I S F), T.occurs (reorder e r) x →
    regular x → ∀ τ : Equiv.Perm (Fin (Fintype.card ι)), ∀ a : ℕ → F,
    (∀ i, a i.val = (x (τ i)).frob) →
    ∃ Φ, Commute Φ (diag (Fintype.card ι) a) ∧
      IsNilpotent (Φ - diag (Fintype.card ι) a) ∧
      Nonempty (ExactComparison κ r u ε ν Φ (fun i ↦ (x (τ i)).inertia))

theorem Theory.exactPeriods.labelled (h : T.exactPeriods κ u ε ν) : T.labelled κ u ε ν := by
  intro ι _ _ _ e r x hx hr τ a ha
  obtain ⟨Φ,hc,hn,⟨C⟩⟩ := h e r x hx hr τ a ha
  exact ⟨Φ,hc,hn,⟨C.labelled⟩⟩

end BUFM.Periods.LocalComparison

end
end


-- Positive.UnorderedWeilMatrices
section




/-! # Reading Frobenius and each inertia operator in one permuted basis -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical

namespace DeRhamData

def conjugateBy (U : GL (Fin n) F) : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) F where
  toFun X := U.val * X * U.inv
  map_one' := by rw [mul_one,U.val_inv]
  map_mul' X Y := by
    change U.val * (X * Y) * U⁻¹.val = U.val * X * U⁻¹.val * (U.val * Y * U⁻¹.val)
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
  map_zero' := by rw [mul_zero,zero_mul]
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]

theorem read.permuted {B : GL (Fin n) F} {m : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (h : read B m d) (τ : Equiv.Perm (Fin n)) :
    conjugateBy (permuteFrame B τ)⁻¹ m = Matrix.diagonal (d ∘ τ) := by
  let U := permuteFrame B τ
  have e : m = U.val * Matrix.diagonal (d ∘ τ) * U.inv := h.trans (permute_diagonal B τ d).symm
  rw [e]
  change U.inv * (U.val * _ * U.inv) * U.val = _
  rw [← mul_assoc,← mul_assoc,U.inv_val,one_mul,mul_assoc,U.inv_val,mul_one]

omit [Group I] [Field F] in
theorem weights_consecutive {x : Fin n → Entry I S F} (h : regular x) :
    weights x = fun _ ↦ counts (fun i : Fin n ↦ (i.val:ℤ)) := by
  funext s
  obtain ⟨e,he⟩ := h s
  rw [weights,show (fun i ↦ (x i).weight s) = (fun i : Fin n ↦ (i.val:ℤ)) ∘ e
    from funext he,counts_reindex]

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.BasisForPeriodDescription
section



/-! # Transport of the weakly admissible comparison under a change of basis -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

variable (U₀ : GL (Fin n) F)

def changeBasis : Description κ ν (U₀.val * Φ * U₀.inv) (U₀.val * M * U₀.inv) where
  field := Y.field
  agrees := Y.agrees
  unit := Y.unit
  X := Y.X.reframe U₀
  regular := Y.X.reframe_regular U₀ Y.regular
  degree := Y.degree
  relation := Y.relation
  geometric z := by
    change U₀.val *ᵥ Y.X.read (Y.X.op Y.X.lift (Y.X.φ^[Y.X.f] z)) =
      _ *ᵥ U₀.val *ᵥ Y.X.read z
    rw [Y.geometric,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,mul_assoc _ U₀.inv,U₀.inv_val,mul_one]
  nil z := by
    change U₀.val *ᵥ Y.X.read (Y.X.monodromy z) = _ *ᵥ U₀.val *ᵥ Y.X.read z
    rw [Y.nil,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,mul_assoc _ U₀.inv,U₀.inv_val,mul_one]

omit [Normal ℚ_[p] F] in
theorem projected_basis (C : Submodule Y.X.K Y.X.V) :
    (Y.changeBasis U₀).projected C = (Y.projected C).map (Matrix.toLin' U₀.val) := by
  rw [projected,projected,Submodule.map_span,Set.image_image]
  rfl

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PeriodNumbersInAnyBasis
section


/-! # The two degree functions before and after a change of period coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

/-- This formula involves the original filtration and restrictions of
the same linear power. It does not mention the choice of projection. -/
def numbers : Underlying.{u} where
  K := Y.X.K
  D := Y.X.V
  frob := Y.X.φ
  monodromy := Y.X.monodromy
  tH := fun C ↦ (∑ i ∈ Finset.range n,
    (finrank Y.X.L (C.baseChange Y.X.L ⊓ Y.X.fil (i+1) : Submodule Y.X.L _) : ℚ)) /
      (Fintype.card Y.X.H : ℚ)
  tN := fun C ↦ if h : (∀ x ∈ C, Y.X.φ x ∈ C) then
    number ν Y.X.H Y.X.k (Y.X.linearPower.restrict
      (fun x hx ↦ show Y.X.linearPower x ∈ C from Y.period.repeated h _ x hx)) else 0

set_option maxHeartbeats 150000 in
theorem numbers_eq : Y.period.forget = Y.numbers := rfl

set_option maxHeartbeats 150000 in
theorem same_underlying (U₀ : GL (Fin n) F) :
    (Y.changeBasis U₀).period.forget = Y.period.forget := by
  rw [numbers_eq,numbers_eq]
  rfl

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.BasisChangeWithDescent
section


/-! # Exact descent after a simultaneous basis change -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

variable (U₀ : GL (Fin n) F)

theorem numeric (D : Submodule Y.X.K Y.X.V) :
    Y.period.forget.WeaklyAdmissible D ↔ Y.numbers.WeaklyAdmissible D := Iff.rfl

theorem weak_basis (D : Submodule Y.X.K Y.X.V) :
    (Y.changeBasis U₀).period.forget.WeaklyAdmissible D ↔
      Y.period.forget.WeaklyAdmissible D :=
  ((Y.changeBasis U₀).numeric D).trans (Y.numeric D).symm

variable {Y} (J : Y.ExactWithDescent r u ε)

set_option maxHeartbeats 400000 in
def ExactWithDescent.changeBasis : (Y.changeBasis U₀).ExactWithDescent r u ε where
  characters := J.characters
  restrict := J.restrict
  image C a b := J.image C a ((Y.weak_basis U₀ C).mp b)
  rank C a b := J.rank C a ((Y.weak_basis U₀ C).mp b)
  stable C a b := J.stable C a ((Y.weak_basis U₀ C).mp b)
  mono C a b D e f := J.mono C a ((Y.weak_basis U₀ C).mp b) D e ((Y.weak_basis U₀ D).mp f)
  quotient C a b D e f δ h h₁ h₂ := by
    obtain ⟨h₀,hd,ht⟩ := J.quotient C a ((Y.weak_basis U₀ C).mp b)
      D e ((Y.weak_basis U₀ D).mp f) δ h h₁ h₂
    refine ⟨h₀,hd,fun t x hx ↦ ?_⟩
    rw [Y.projected_basis]
    refine ⟨_,ht t x hx,?_⟩
    rw [map_sub,map_smul]
    rfl

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.UnorderedDescentComparison
section



/-! # The local comparison in any one basis for the Weil representation -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical

/-- The period functor and its exactness on subobjects, before diagonalizing
any descent operator or choosing any order on the constituents. -/
structure UnorderedComparison (κ : ℤ_[p] →+* F) (r : H →* Matrix ι ι F)
    (u₁ : I →* H) (ε : I → F) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.forget.WeaklyAdmissible ⊤
  J : Y.ExactWithDescent r u₁ ε
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z

open DeRhamData

def UnorderedComparison.diagonalize (h : UnorderedComparison κ r u₁ ε ν Φ A)
    (U : GL (Fin n) F) (hi : ∀ t, conjugateBy U (A t) = Weil.inertiaMatrix θ t) :
    ExactComparison κ r u₁ ε ν (conjugateBy U Φ) θ := by
  letI := h.scalar
  letI := h.normal
  refine {
    M := U.val * h.M * U.inv
    A := h.Y.changeBasis U
    weak := (h.Y.weak_basis U ⊤).mpr h.weak
    comparison := h.J.changeBasis U
    inertia := ?_
  }
  intro t z
  change U.val *ᵥ h.Y.X.read (h.Y.X.op (h.J.restrict t) z) =
    Weil.inertiaMatrix θ t *ᵥ U.val *ᵥ h.Y.X.read z
  rw [h.inertia,← hi]
  change _ = (U.val * A t * U.inv) *ᵥ U.val *ᵥ h.Y.X.read z
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,mul_assoc _ U.inv,U.inv_val,mul_one]

end BUFM.Periods.LocalComparison

end
end


-- Positive.ExactPeriodsWithoutAnOrdering
section


/-! # An unordered filtered comparison furnishes every simultaneous ordering of Weil labels -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {i : I → G}

/-- The Weil action in the data is Frobenius semisimplified. The
underlying Frobenius differs from it by a commuting nilpotent.
Only the multiplicity function of the filtration enters. -/
def unordered (D : DeRhamData H G S F) (g : G) (i : I → G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H) (ε : I → F) (ν : Slope F q) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι ≃ Fin (Fintype.card ι)) (r : H →* Matrix ι ι F)
    (w : G →* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F),
    D.realizes (reorder e r) (fun _ ↦ counts (fun j : Fin (Fintype.card ι) ↦ (j.val:ℤ))) w →
    ∃ Φ, Commute Φ (w g) ∧ IsNilpotent (Φ - w g) ∧
      Nonempty (UnorderedComparison κ r u₁ ε ν Φ (fun t ↦ w (i t)))

theorem unordered.exact (h : D.unordered g i κ u₁ ε ν) :
    (D.theory g i).exactPeriods κ u₁ ε ν := by
  intro ι _ _ _ e r x hx hr τ a ha
  obtain ⟨w,hw,B,hB,hi⟩ := hx
  rw [weights_consecutive hr] at hw
  obtain ⟨Φ,hc,hn,⟨Y⟩⟩ := h e r w hw
  let U := (permuteFrame B τ)⁻¹
  have hf : conjugateBy U (w g) = diag (Fintype.card ι) a := by
    rw [show conjugateBy U (w g) = Matrix.diagonal ((fun j ↦ (x j).frob) ∘ τ) from hB.permuted τ]
    exact congrArg Matrix.diagonal (funext fun j ↦ (ha j).symm)
  refine ⟨conjugateBy U Φ,?_,?_,⟨Y.diagonalize U (fun t ↦ (hi t).permuted τ)⟩⟩
  · rw [← hf]
    exact hc.map (conjugateBy U)
  rw [← hf,← map_sub]
  exact hn.map (conjugateBy U)

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.NormalizingTheUnderlyingPeriodAction
section



/-! # Normalizing the Weil action while keeping the Hodge multiplicities -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {i : I → G}

open Isobaric.FrobeniusPart
variable {j : I →* G}

/-- In the input data the matrices are those on the actual period object.
In the output they are Frobenius semisimple. -/
def normalize (D : DeRhamData H G S F) (j : I →* G) (t : G) : DeRhamData H G S F where
  line := D.line
  realizes r m w := ∃ ρ, D.realizes r m ρ ∧ Related j ρ w ∧
    Module.End.IsSemisimple (toLin' (w t))
  unit := D.unit
  mul := D.mul
  twist := by
    rintro n r ξ x α c w hh ⟨ρ,hr,hs,ht⟩
    exact ⟨_,D.twist hh hr,hs.twist α,operator_twist ht α⟩
  sum := by
    intro A _ _ d n e r c w h
    choose ρ hρ hr hs using h
    exact ⟨_,D.sum e hρ,Related.sum e hr,operator_sum e hs⟩

def finiteInertia (D : DeRhamData H G S F) (j : I →* G) : Prop :=
  ∀ {n : ℕ} {r : H →* Matrix (Fin n) (Fin n) F} {m ρ},
    D.realizes r m ρ → (Set.range (ρ.comp j)).Finite

theorem finiteInertia.normalize (h : D.finiteInertia j) (t : G) :
    (D.normalize j t).finiteInertia j := by
  rintro n r m w ⟨ρ,hr,hs,_⟩
  rw [show w.comp j = ρ.comp j from MonoidHom.ext (fun x ↦ (hs.inertia x).symm)]
  exact h hr

def actual (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H) (ε : I → F) (ν : Slope F q) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι ≃ Fin (Fintype.card ι)) (r : H →* Matrix ι ι F)
    (ρ : G →* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F),
    D.realizes (reorder e r) (fun _ ↦ counts (fun a : Fin (Fintype.card ι) ↦ (a.val:ℤ))) ρ →
      Nonempty (UnorderedComparison κ r u₁ ε ν (ρ g) (fun x ↦ ρ (j x)))

theorem actual.unordered (h : D.actual g j κ u₁ ε ν) (t : G) :
    (D.normalize j t).unordered g j κ u₁ ε ν := by
  rintro ι _ _ _ e r w ⟨ρ,hr,hs,_⟩
  refine ⟨ρ g,hs.commutes g,hs.nil g,?_⟩
  rw [show (fun x ↦ w (j x)) = (fun x ↦ ρ (j x)) from funext (fun x ↦ (hs.inertia x).symm)]
  exact h e r ρ hr

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.OneSemistableComparisonInNumberedCoordinates
section



/-! # A single semistable comparison in the numbered coordinates of the period functor -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical

structure NumberedComparison (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H) (ε : I → F) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.forget.WeaklyAdmissible ⊤
  J : Y.Correspondence s u₁ ε
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z

def NumberedComparison.recover (e : ι ≃ Fin n)
    (Z : NumberedComparison κ (reorder e r) u₁ ε ν Φ A) :
    UnorderedComparison κ r u₁ ε ν Φ A := by
  letI := Z.scalar
  letI := Z.normal
  exact {
    M := Z.M
    Y := Z.Y
    weak := Z.weak
    J := Z.J.withDescent e
    inertia := Z.inertia
  }

end BUFM.Periods.LocalComparison

end
end


-- Positive.FiniteComparisonForEachDeRhamRealization
section



/-! # Comparison over finite coefficients for the original de Rham realization -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical


namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {j : I →* G}

def overFinite (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H) (ε : I → F) (ν : Slope F q) : Prop :=
  ∀ {n : ℕ} [NeZero n] (s : H →* Matrix (Fin n) (Fin n) F)
    (ρ : G →* Matrix (Fin n) (Fin n) F),
    D.realizes s (fun _ ↦ counts (fun a : Fin n ↦ (a.val:ℤ))) ρ →
      Nonempty (NumberedComparison κ s u₁ ε ν (ρ g) (fun x ↦ ρ (j x)))

theorem overFinite.actual (h : D.overFinite g j κ u₁ ε ν) : D.actual g j κ u₁ ε ν := by
  intro ι _ _ _ e r ρ hr
  letI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨Z⟩ := h _ ρ hr
  exact ⟨Z.recover e⟩

end DeRhamData

end BUFM.Periods.LocalComparison

end
end
