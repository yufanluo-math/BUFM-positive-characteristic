import CoreBatch10380
import CoreBatch10404
import CoreBatch00204
import CoreBatch00748
import CoreBatch10410
import CoreBatch10413
import Mathlib.FieldTheory.LinearDisjoint
import CoreBatch10382
import CoreBatch00494
import CoreBatch10387
import CoreBatch10274
import CoreBatch00117
import CoreBatch10383
import CoreBatch00498
import CoreBatch10349
import CoreBatch10405
import CoreBatch10399


-- Positive.SplittingByCancellationOfFrobenius
section




/-! # A quotient character trivial on the prescribed decomposition groups -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
open NumberField Reduction.Avoidance Dwork.Binary InductionDomain SinglePlace.Induction
namespace AuxiliaryCyclotomy
variable {K : Type u} [Field K] [NumberField K] {m p q : ℕ}

open PlaceRing PlaceRing.LocalWeil SinglePlace.BaseChange.Satake.Cuspidal

def atPlace (v : Place K) : Frobenius K :=
  ⟨v,(point v).w,(IntegralLevels.frobenius v _ (point v).over).choose,
    (IntegralLevels.frobenius v _ (point v).over).choose_spec⟩

theorem decomp_le (E : ArtinInputs.{u}) (z : Frobenius K)
    {H : Subgroup (GK K)} (h : IsOpen (H : Set (GK K)))
    (hi : inertia z.w ≤ H) (hf : z.φ ∈ H) : decomp z.w ≤ H := by
  haveI := top_group (K := K)
  intro x hx
  by_contra hn
  have hv : IsOpen ((decomp z.w).subtype ⁻¹' (H : Set (GK K))ᶜ) :=
    (H.isClosed_of_isOpen h).isOpen_compl.preimage continuous_subtype_val
  obtain ⟨y,hy,hu⟩ := LocalWD.approximate E z hv ⟨x,hx⟩ hn
  exact hu (lifted_iff hi hf hy)

variable [Fact p.Prime] [Fact q.Prime]
    (f : (ZMod (p ^ 1))ˣ →* Multiplicative (ZMod m))
    (g : (ZMod (q ^ 1))ˣ →* Multiplicative (ZMod m))

def ratio (K : Type u) [Field K] : GK K →* Multiplicative (ZMod m) :=
  (f.comp (epsBar K p)) / (g.comp (epsBar K q))

omit [NumberField K] in
theorem open_ratio : IsOpen ((ratio f g K).ker : Set (GK K)) := by
  haveI := top_group (K := K)
  refine Subgroup.isOpen_mono (H₁ := (epsBar K p).ker ⊓ (epsBar K q).ker) ?_
    ((FieldView.open_residual K p).inter (FieldView.open_residual K q))
  intro x hx
  rw [MonoidHom.mem_ker,ratio,MonoidHom.div_apply,MonoidHom.comp_apply,
    MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx.1,MonoidHom.mem_ker.mp hx.2,
    map_one,map_one,div_one]

theorem ratio_splits (E : ArtinInputs.{u}) (v : Place K)
    (hp : Primes.below v ≠ p) (hq : Primes.below v ≠ q)
    (he : f (epsBar K p (atPlace v).φ) = g (epsBar K q (atPlace v).φ)) :
    decomp (point v).w ≤ (ratio f g K).ker := by
  refine decomp_le E (atPlace v) (open_ratio f g) ?_ (MonoidHom.mem_ker.mpr (div_eq_one.mpr he))
  intro x hx
  have a := inertia_law (point v).over (below_ne.mp hp) (g := x) hx
  have b := inertia_law (point v).over (below_ne.mp hq) (g := x) hx
  rw [MonoidHom.mem_ker,ratio,MonoidHom.div_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,
    epsBar,epsBar,MonoidHom.comp_apply,MonoidHom.comp_apply,a,b,map_one,map_one,
    map_one,map_one,div_one]

end AuxiliaryCyclotomy
end BUFM.PositiveBG.Completions

end
end


-- Positive.FullOrderAfterRestrictionToTheAvoidanceField
section


/-! # An auxiliary character still surjective over the avoidance field -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
open NumberField Reduction.Avoidance Dwork.Binary InductionDomain SinglePlace.Induction
namespace AuxiliaryCyclotomy
variable {K : Type u} [Field K] [NumberField K] {m p q : ℕ}

/-- Prescribed order, triviality at real and specified finite places, and
surjectivity after restriction are simultaneous properties of one character. -/
theorem auxiliary_character (E : ArtinInputs.{u})
    (B : AlgebraicField K) (hB : FiniteDimensional K B)
    (S : Set (Place K)) (hS : S.Finite) (hm : 0 < m) :
    ∃ χ : GK K →* Multiplicative (ZMod m),
      IsOpen (χ.ker : Set (GK K)) ∧ (∀ x, ∃ y ∈ B.fixingSubgroup, χ y = x) ∧
      (∀ c, c ^ 2 = 1 → χ c = 1) ∧ (∀ v ∈ S, decomp (point v).w ≤ χ.ker) := by
  let F : IntermediateField ℚ K := ⊥
  haveI := NumberField.of_module_finite ℚ F
  have hF : finrank ℚ F = 1 := IntermediateField.finrank_bot
  let W := FieldView.choose F K
  have a := Primes.Rational.rational_inertia.{u}
  obtain ⟨N,hN⟩ := W.quiet_bound (C := B) hB
  obtain ⟨D,hD⟩ := SinglePlace.Induction.onto a K
  obtain ⟨b,hb⟩ := (hS.image Primes.below).bddAbove
  haveI : Finite S := hS
  obtain ⟨p,q,ip,iq,f,g,hp,hq,hne,hf,tf,tg,ht⟩ :=
    matching (fun v : S ↦ (atPlace v.val).φ) (max b (max N D)) hm
  refine ⟨ratio f g K,open_ratio f g,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := hf x
    obtain ⟨t,rfl⟩ := onto_bar (hD p (by omega)) z
    have hn : N < p := by omega
    obtain ⟨y,hy,e,d⟩ := W.away_inertia hF a (C := B) (fun _ hv ↦ hN _ (hv.symm ▸ hn)) hne t
    refine ⟨y,hy,?_⟩
    rw [ratio,MonoidHom.div_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,e,d,map_one,div_one]
  · intro c hc
    rw [ratio,MonoidHom.div_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,
      tf _ (by rw [← map_pow,hc,map_one]),tg _ (by rw [← map_pow,hc,map_one]),div_one]
  intro v hv
  have h : Primes.below v ≤ b := hb ⟨v,hv,rfl⟩
  exact ratio_splits f g E v (by omega) (by omega) (ht ⟨v,hv⟩)

end AuxiliaryCyclotomy
end BUFM.PositiveBG.Completions

end
end


-- Positive.SplittingAtRealAndFinitePlacesOfTheKernelField
section



/-! # Splitting at real and finite places of a kernel field -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
open NumberField Reduction.Avoidance Dwork.Binary InductionDomain SinglePlace.Induction
namespace AuxiliaryCyclotomy
variable {K : Type u} [Field K] [NumberField K] {m p q : ℕ}

open NumberField.ComplexEmbedding PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
variable {A : Type u} [Field A] [Algebra K A] (W : FieldView K A)

theorem real_kernel (hK : RealBase K)
    (hW : ∀ c : GK K, c ^ 2 = 1 → c ∈ W.emb.range) : RealBase A := by
  intro ψ x
  let τ := (NumberField.ComplexEmbedding.lift (AlgebraicClosure A) ψ).comp W.e.toRingEquiv.toRingHom
  let φ := τ.comp (algebraMap K _)
  obtain ⟨c,hc⟩ := real_origin τ φ (hK φ) rfl
  have hl : RealLift φ c := ⟨τ,fun _ ↦ rfl,hc⟩
  have hx := (W.mem_range _).mp (hW c (by rw [sq,hl.square])) x
  have hφ : τ (W.subfield x) = ψ x := by
    change (NumberField.ComplexEmbedding.lift (AlgebraicClosure A) ψ) (W.e (W.subfield x)) = _
    rw [W.over,lift_algebraMap_apply]
  rw [← hφ,← hc,hx]

theorem split_kernel (v : Place K) (h : decomp (point v).w ≤ W.emb.range) :
    finrank (FractionRing (O v)) (compositeAt (point v).chart W) = 1 := by
  let C := (point v).chart
  have he : (compositeAt C W).fixingSubgroup =
      (⊥ : IntermediateField (FractionRing (O v)) (Ω v)).fixingSubgroup := by
    rw [fixing_composite (point v).over,IntermediateField.fixingSubgroup_bot]
    exact top_unique (fun α _ ↦ h ((C.onto (point v).over) α).prop)
  have hf := congrArg IntermediateField.fixedField he
  rw [InfiniteGalois.fixedField_fixingSubgroup,InfiniteGalois.fixedField_fixingSubgroup] at hf
  exact IntermediateField.finrank_eq_one_iff.mpr hf

end AuxiliaryCyclotomy
end BUFM.PositiveBG.Completions

end
end


-- Positive.AffineApproximationWithIsomorphismsOfCompletions
section




/-! # Local extensions in the approximation theorem -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

/-- BLGGT, Proposition 3.1.1, with the same ground field on both
levels. Prescribe the real field at the real places. Record the
topological field isomorphism at each designated finite place. -/
def Theorem.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∃ D : ∀ v : Place K, LocalClosure v,
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) → (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (S : Set (Place K)), S.Finite →
  ∀ (U : ∀ v : S, (D v.val).Condition A),
  ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∃ (L : Type a) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (W : FieldView K L) (P : A →ₐ[K] L),
      (∀ σ : K →+* ℝ, ∃ τ : L →+* ℝ, τ.comp (algebraMap K L) = σ) ∧
      W.subfield.fieldRange.LinearDisjoint B ∧
      ∀ w : Place L, ∀ hw : Reduction.below K w ∈ S,
        let V := U ⟨Reduction.below K w, hw⟩
        ∃ e : completion (spectrum w) ≃+* V.E, Continuous e ∧ Continuous e.symm ∧
          (∀ x : K, e (algebraMap L _ (algebraMap K L x)) = algebraMap K V.E x) ∧
          (fun a ↦ e (algebraMap L _ (P a))) ∈ V.Ω

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.RecoveringAllTheRequiredLocalEmbeddings
section


/-! # From the prescribed completions to the individual embeddings -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

theorem Theorem.embeddings (h : Theorem.{u}) : MoretBailly.{u} := by
  intro K _ _ hr
  obtain ⟨D,hD⟩ := h K hr
  refine ⟨D,?_⟩
  intro A _ _ hsm hd ha S hs U B hf hg
  obtain ⟨L,l₁,l₂,l₃,l₄,W,P,hR,hL,hV⟩ :=
    hD A hsm hd (real_points ha) S hs U B hf hg
  refine ⟨L,l₁,l₂,l₃,l₄,W,P,totally_real hr hR,hL.inf_eq_bot,?_⟩
  intro w hw
  let V := U ⟨Reduction.below K w,hw⟩
  obtain ⟨e,hc,hc',he,hΩ⟩ := hV w hw
  let i : L →ₐ[K] V.E :=
    { e.toRingHom.comp (algebraMap L (completion (spectrum w))) with commutes' := he }
  exact ⟨i,prime w e hc hc',hΩ⟩

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheAlgebraicClosureOfTheActualCompletion
section




/-! # A local closure over the actual completion at every finite place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

theorem dense_at : DenseRange (algebraMap K (fieldAt v)) := by
  let a := (spectrum v).valuation K
  exact UniformSpace.Completion.denseRange_coe.comp
    (WithVal.equiv a).symm.surjective.denseRange (UniformSpace.Completion.continuous_coe _)

def actual : LocalClosure v :=
  let D : NormExtension.Compatible (fieldAt v) (AlgebraicClosure (fieldAt v)) :=
    Classical.choice NormExtension.Compatible.exists_ring
  letI := D.absolute.toNormedField
  letI := D.algebra
  letI := Algebra.compHom (AlgebraicClosure (fieldAt v)) (algebraMap K (fieldAt v))
  { F := fieldAt v
    field := Valued.toNontriviallyNormedField
    zero := ⟨fun m n h ↦ Nat.cast_injective (R:=K)
      ((algebraMap K (fieldAt v)).injective (by rw [map_natCast,map_natCast]; exact h))⟩
    dense := dense_at v
    place := at_w v
    C := AlgebraicClosure (fieldAt v)
    tower := IsScalarTower.of_algebraMap_eq' rfl }

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.AffineApproximationOverTheActualBaseCompletions
section



/-! # Affine approximation with the prescribed local extension over each completion -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction

/-- The specialization of Proposition 3.1.1 of BLGGT to equal ground fields.
At the infinite places prescribe real completions, with the full real loci. -/
def Prescribed.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) → (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (S : Set (Place K)), S.Finite →
  ∀ (U : ∀ v : S, (actual v.val).Condition A),
  ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∃ (L : AlgebraicField K) (_ : FiniteDimensional K L) (_ : IsGalois K L) (P : A →ₐ[K] L),
      (∀ σ : K →+* ℝ, ∃ τ : L →+* ℝ, τ.comp (algebraMap K L) = σ) ∧
      L.LinearDisjoint B ∧
      letI := NumberField.of_module_finite K L
      ∀ w : Place L, ∀ hw : Reduction.below K w ∈ S,
        let V := U ⟨Reduction.below K w, hw⟩
        ∃ e : fieldAt w ≃+* V.E, Continuous e ∧ Continuous e.symm ∧
          (∀ x : fieldAt (Reduction.below K w), e (IdeleBase.fields rfl x) =
            algebraMap (actual (Reduction.below K w)).F V.E x) ∧
          (fun a ↦ e (algebraMap L _ (P a))) ∈ V.Ω

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.ThePointAndAllTheGlobalMapsFromTheLocalPrescription
section


/-! # Passage from the prescribed local extension to the maps on global points -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction

theorem Prescribed.derived (M : Prescribed.{u}) : Theorem.{u} := by
  intro K _ _ hr
  refine ⟨actual,?_⟩
  intro A _ _ hs hi hp S hf U B hB hg
  obtain ⟨L,hL,hgL,P,hr',hd,hl⟩ := M K hr A hs hi hp S hf U B hB hg
  letI := NumberField.of_module_finite K L
  refine ⟨L,inferInstance,inferInstance,inferInstance,hgL,FieldView.fromSubfield L,P,hr',?_,?_⟩
  · rw [FieldView.natural_range]
    exact hd
  intro w hw
  let V := U ⟨Reduction.below K w,hw⟩
  obtain ⟨e,he,he',h,ho⟩ := hl w hw
  refine ⟨e,he,he',?_,ho⟩
  intro x
  have eq := h (intoField (Reduction.below K w) x)
  rw [IdeleBase.global] at eq
  exact eq.trans (IsScalarTower.algebraMap_apply K
    (actual (Reduction.below K w)).F V.E x).symm

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheTwoActionsOnTheDualPairing
section



/-! # The two actions on a perfect pairing and its inverse matrix -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module Reduction Primes
namespace Potential
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {R E ι : Type u} [CommRing R] [Field E] [Fintype ι] [DecidableEq ι]
    {A B C : GL ι R} {μ₀ : R}

theorem dual_pairing (h : C.val * B.val * A.valᵀ = μ₀ • B.val) :
    A.valᵀ * B.inv * C.val = μ₀ • B.inv := by
  apply B.isUnit.mul_right_inj.mp
  apply C.isUnit.mul_right_inj.mp
  simp only [← mul_assoc,h,Matrix.smul_mul,Matrix.mul_smul]
  rw [B.val_inv,one_mul,mul_assoc,B.val_inv,mul_one]

theorem dual_symmetric (h : B.valᵀ = B.val) : B.invᵀ = B.inv := by
  apply B.isUnit.mul_right_inj.mp
  rw [B.val_inv]
  calc
    B.val * B.invᵀ = B.valᵀ * B.invᵀ := by rw [h]
    _ = 1 := by rw [← transpose_mul,B.inv_val,transpose_one]

theorem scalar_conjugate_pairing (j : R →+* E) (h : A.valᵀ * B.val * C.val = μ₀ • B.val) :
    (j.mapMatrix A.val)ᵀ * (j.mapMatrix B.val) * j.mapMatrix C.val =
      j μ₀ • j.mapMatrix B.val := by
  have ht : (j.mapMatrix A.val)ᵀ = j.mapMatrix (A.valᵀ) := rfl
  rw [ht,← map_mul,← map_mul,h]
  ext i k
  exact map_mul j μ₀ (B.val i k)

theorem perfect_pairing {B : GL ι E} :
    (toBilin' B.val).Nondegenerate :=
  nondegenerate_toBilin'_iff.mpr (nondegenerate_iff_det_ne_zero.mpr
    (GeneralLinearGroup.det B).ne_zero)

theorem pairing_action {A B C : Matrix ι ι E} {μ : E} (h : Aᵀ * B * C = μ • B)
    (x y : ι → E) : toBilin' B (A *ᵥ x) (C *ᵥ y) = μ * toBilin' B x y := by
  change toBilin' B (toLin' A x) (toLin' C y) = _
  rw [← LinearMap.BilinForm.comp_apply,toBilin'_comp,h,map_smul]
  rfl
end Potential
end BUFM.PositiveBG.SinglePlace

end
end


-- Positive.EquivarianceOfTheSeparatedPolynomialCoordinates
section


/-! # Change of coefficients for polynomial operations on a period ring -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Constants
open Module Polynomial BUFM.PositiveBG.Crystalline.ScalarExtension
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 310000
variable {k : Type v} [Field k] (E : Type u) [Field E] [Algebra k E]
    {R : Type u} [CommRing R] [Algebra k R]


def Compatible (a : (E ⊗[k] R)[X] →+* (E ⊗[k] R)[X]) (b : R[X] →ₐ[k] R[X]) :=
  ∀ P, separate E (a P) = extend E b (separate E P)

variable {E} {a a' : (E ⊗[k] R)[X] →+* (E ⊗[k] R)[X]} {b b' : R[X] →ₐ[k] R[X]}

theorem of_generators
    (hc : ∀ (e : E) (r : R), separate E (a (C (e ⊗ₜ[k] r))) = e ⊗ₜ[k] b (C r))
    (hx : separate E (a X) = (1:E) ⊗ₜ[k] b X) :
    Compatible E a b := by
  intro P
  have he : separate E (a X) = extend E b (separate E X) := by
    rw [separate_X,hx,extend,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  induction P using Polynomial.induction_on with
  | C p =>
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,map_add,hp,hq]
    | tmul e r => rw [hc,separate_constant,extend,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial n p ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,ih,he]
    conv_rhs => rw [map_mul,map_mul]

theorem Compatible.comp (ha : Compatible E a b) (ha' : Compatible E a' b') :
    Compatible E (a.comp a') (b.comp b') := by
  intro P
  rw [RingHom.comp_apply,ha,ha']
  generalize separate E P = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e r => rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]

theorem Compatible.coord {ι : Type u} [DecidableEq ι] (d : Basis ι k E)
    (h : Compatible E a b) (P : (E ⊗[k] R)[X]) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft d (separate E (a P)) i =
      b (TensorProduct.equivFinsuppOfBasisLeft d (separate E P) i) := by
  rw [h,BUFM.PositiveBG.Crystalline.ScalarExtension.coordinate]

end BUFM.Periods.Weil.RationalDescent.Constants

end
end


-- Positive.ConstantsAfterExtensionByAnArbitraryCoefficientField
section


/-! # A fixed element test after an arbitrary extension of coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Constants
open Module Polynomial BUFM.PositiveBG.Crystalline.ScalarExtension
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 310000
variable {k : Type v} [Field k] (E : Type u) [Field E] [Algebra k E]
    {R : Type u} [CommRing R] [Algebra k R]


open Filter

variable {E} {a : (E ⊗[k] R)[X] →+* (E ⊗[k] R)[X]} {b : R[X] →ₐ[k] R[X]}

theorem Compatible.inherited {T : Type w} {l : Filter T}
    {A : T → (E ⊗[k] R)[X] →+* (E ⊗[k] R)[X]} {B : T → R[X] →ₐ[k] R[X]}
    (h : Compatible E a b) (h₀ : ∀ t, Compatible E (A t) (B t))
    (hr : ∀ x : R[X], (∀ᶠ t in l, B t x = x) → b x = x)
    (P : (E ⊗[k] R)[X]) (hp : ∀ᶠ t in l, A t P = P) : a P = P := by
  let d := Module.Free.chooseBasis k E
  apply separate_injective E
  apply (TensorProduct.equivFinsuppOfBasisLeft d).injective
  apply Finsupp.ext
  intro i
  rw [h.coord d]
  apply hr
  filter_upwards [hp] with t ht
  rw [← (h₀ t).coord d,ht]

theorem Compatible.id : Compatible (k:=k) (R:=R) E (RingHom.id _) (AlgHom.id _ _) := by
  intro P
  rw [RingHom.id_apply]
  generalize separate E P = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e r => rfl
  | add p q hp hq => rw [map_add,← hp,← hq]

end BUFM.Periods.Weil.RationalDescent.Constants

end
end


-- Positive.EqualityOfTwoOperatorsOnSpanningColumnsAfterBaseChange
section



/-! # An identity on spanning columns persists over the coefficient algebra -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000

open Filter Topology LocalComparison.PeriodEquation
variable {F C D V H : Type u} [Field F] [CommRing C] [CommRing D]
    [Algebra F D] [Group H] [TopologicalSpace H]
    {n : ℕ} {ι : F →+* C} {p : C →+* D}
    {T : H → C →+* C} {s : H →* Matrix (Fin n) (Fin n) F}
    {X : GL (Fin n) C} {U : GL (Fin n) D}
    {Y : V → Fin n → F} {w : V → Fin n → C}
    {B : C →+* C} {M N A : Matrix (Fin n) (Fin n) F} {l : V → V}
namespace CoordinateComparison


theorem test_spanning (hy : Submodule.span F (Set.range Y) = ⊤)
    {P Q : Matrix (Fin n) (Fin n) D}
    (h : ∀ x, P *ᵥ (algebraMap F D ∘ Y x) = Q *ᵥ (algebraMap F D ∘ Y x)) : P = Q := by
  have he (v : Fin n → F) :
      P *ᵥ (algebraMap F D ∘ v) = Q *ᵥ (algebraMap F D ∘ v) := by
    have hv : v ∈ Submodule.span F (Set.range Y) := by rw [hy];trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      exact h y
    | zero =>
      have ht : algebraMap F D ∘ (0 : Fin n → F) = 0 :=
        funext fun _ ↦ map_zero _
      rw [ht,Matrix.mulVec_zero,Matrix.mulVec_zero]
    | add x y _ _ hx hy' =>
      have ht : algebraMap F D ∘ (x+y) = algebraMap F D ∘ x + algebraMap F D ∘ y :=
        funext fun _ ↦ map_add _ _ _
      rw [ht,Matrix.mulVec_add,Matrix.mulVec_add,hx,hy']
    | smul b x _ hx =>
      have ht : algebraMap F D ∘ (b • x) = algebraMap F D b • (algebraMap F D ∘ x) :=
        funext fun _ ↦ map_mul _ _ _
      rw [ht,Matrix.mulVec_smul,Matrix.mulVec_smul,hx]
  ext i j
  have ht : algebraMap F D ∘ (Pi.single j 1 : Fin n → F) = Pi.single j 1 := by
    ext a
    by_cases ha : a = j
    · subst a;simp
    rw [Function.comp_apply,Pi.single_eq_of_ne ha,Pi.single_eq_of_ne ha,map_zero]
  specialize he (Pi.single j 1)
  rw [ht,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  exact congrFun he i

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.OneIntertwinerForTheOperatorsOnTheTwoRealizations
section



/-! # Simultaneous intertwining over a common scalar extension -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000

open Filter Topology LocalComparison.PeriodEquation
variable {F C D V H : Type u} [Field F] [CommRing C] [CommRing D]
    [Algebra F D] [Group H] [TopologicalSpace H]
    {n : ℕ} {ι : F →+* C} {p : C →+* D}
    {T : H → C →+* C} {s : H →* Matrix (Fin n) (Fin n) F}
    {X : GL (Fin n) C} {U : GL (Fin n) D}
    {Y : V → Fin n → F} {w : V → Fin n → C}
    {B : C →+* C} {M N A : Matrix (Fin n) (Fin n) F} {l : V → V}
namespace CoordinateComparison


theorem simultaneous_operator
    (hp : p.comp ι = algebraMap F D)
    (hy : Submodule.span F (Set.range Y) = ⊤)
    (hU : ∀ x, algebraMap F D ∘ Y x = U.val *ᵥ (p ∘ w x))
    (hx : ∀ᶠ g in 𝓝 (1 : H), comparison ι (T g) (s g) 1 X)
    (hw : ∀ᶠ g in 𝓝 (1 : H), ∀ x, ι.mapMatrix (s g) *ᵥ (T g ∘ w x) = w x)
    (hb : ∀ z, (∀ᶠ g in 𝓝 (1 : H), T g z = z) → B z = z)
    (hs : comparison ι B M (ι.mapMatrix N) X)
    (he : ∀ x, ι.mapMatrix M *ᵥ (B ∘ w x) = w (l x))
    (ha : ∀ x, A *ᵥ Y x = Y (l x)) :
    (algebraMap F D).mapMatrix A * (change p U X).val =
      (change p U X).val * (algebraMap F D).mapMatrix N := by
  let W := change p U X
  apply (Units.mul_left_inj (W⁻¹)).mp
  apply test_spanning hy
  intro x
  have ht : (W⁻¹).val *ᵥ (algebraMap F D ∘ Y x) = p ∘ vector X w x := by
    rw [← change_spec hU X,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  have hv := congrArg (fun f ↦ p ∘ f) (vector_operator hx hw hb hs he x)
  change p ∘ (_ *ᵥ _) = p ∘ _ at hv
  rw [apply_matrix,← RingHom.comp_apply,RingHom.mapMatrix_comp,hp] at hv
  rw [Matrix.mul_assoc,Units.mul_inv,mul_one,← apply_matrix,ha,
    ← Matrix.mulVec_mulVec,ht,← Matrix.mulVec_mulVec,hv,change_spec hU X]

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.LocalPeriodDataDefinedByMatrixEquations
section




/-! # The period comparison defined by matrix equations -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}
variable (k : Type w) [Field k] [Algebra k F] [TopologicalSpace F]

variable {S : Type u} (D : Semistable.{u,v} H G F)
    (P : S → Completed.{u,0} H F → Prop)
    (l : I →* H) (j : I →* G) (g : G)

/-- The local data retain an actual semistable basis, with all
labelled weights read in the completed closure. -/
def data [ContinuousMul F] : DeRhamData H G S F where
  line χ x ω := finiteLine k χ ∧ D.onLine l j g χ ω ∧
    ∀ s C, P s C → C.onLine χ (x s)
  realizes r c w := finiteSpace k r ∧ D.onSpace l j g r w ∧
    ∀ s C, P s C → C.onSpace r (c s)
  unit := ⟨finiteLine.one k,D.one l j g,fun _ C _ ↦ C.one⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨ha,he,hp⟩ ⟨ka,ke,kp⟩
    exact ⟨ha.mul ka,he.mul ke,fun s C h ↦ (hp s C h).mul (kp s C h)⟩
  twist := by
    rintro _ _ _ _ _ _ _ ⟨ha,he,hp⟩ ⟨ka,ke,kp⟩
    exact ⟨ka.twist ha,ke.twist he,fun s C h ↦ (kp s C h).twist (hp s C h)⟩
  sum := by
    intro _ _ _ _ _ e _ _ _ h
    exact ⟨finiteSpace.direct e (fun i ↦ (h i).1),
      Semistable.onSpace.direct e (fun i ↦ (h i).2.1),
      fun s C hp ↦ Completed.onSpace.direct e (fun i ↦ (h i).2.2 s C hp)⟩

variable [ContinuousMul F]

theorem inertia_finite [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]
    (hl : Continuous l) : (data k D P l j g).finiteInertia j :=
  fun h ↦ h.2.1.finite hl

theorem dual [HasContinuousInv₀ F] {χ : H →* Fˣ} {x : S → ℤ} {ω : G →* Fˣ}
    (h : (data k D P l j g).line χ x (values ω)) :
    (data k D P l j g).line χ⁻¹ (-x) (values ω⁻¹) :=
  ⟨h.1.inverse,h.2.1.inverse (fun t ↦ (ω t).val_inv),fun s C hp ↦
    (h.2.2 s C hp).inverse⟩

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.RationalInvariantsFromFontainesWittFieldFormula
section


/-! # The two fixed field formulas and the cyclotomic period -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified


structure Fontaine (B : Model p) : Prop where
  fixed : ∀ L : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] L → ∀ x : B.R,
    (∀ s : G p, (∀ a : L, s a.val = a.val) → B.σ s x = x) ↔
      ∃ a : unramified L, B.j (intoUnramified L a) = x
  witt : wittFormula B
  period : ∃ t : B.Rˣ, ∀ s : G p,
    B.σ s t.val = algebraMap ℚ_[p] B.R (algebraMap ℤ_[p] ℚ_[p] (χ s).val) * t.val

def Formulas (B : Models) : Prop := ∀ (p : ℕ) [Fact p.Prime], Fontaine (B p)

theorem Formulas.valid {B : Models} (h : Formulas B) : Valid B :=
  fun p _ ↦ ⟨(h p).fixed,descend (h p).witt,(h p).period⟩

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TransportingTheScalarAndGaloisEquationsToMatchedImages
section


/-! # Naturality on matching coefficient and Galois subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Restriction

theorem natural (s : R →ₐ[k] R) (g : W →ₗ[k] W) (g' : U →ₗ[k] U)
    (hh : ∀ x, (g' x).val = g x.val) (x : R ⊗[k] U) :
    U.subtype.baseChange R (operate s g' x) = operate s g (U.subtype.baseChange R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a u =>
    rw [operate_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,operate_tmul,
      Submodule.subtype_apply,Submodule.subtype_apply,hh]

theorem inside_action (H : Matched e C U) (s : R →ₐ[k] R) (g : W →ₗ[k] W) (g' : U →ₗ[k] U)
    (hh : ∀ x, (g' x).val = g x.val) {x y : C}
    (ha : operate s g (value e x.val) = value e y.val) :
    operate s g' (value (inside H) x) = value (inside H) y := by
  apply Integral.inject R U
  rw [natural s g g' hh,inside_value,inside_value,ha]

end Restriction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
