import CoreBatch10358


-- Positive.MatchingTwoBasesByNonzeroCoefficients
section


/-! # Pairing two bases by a nonzero term of the determinant -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

theorem pair_bases {k W J : Type*} [Field k] [AddCommGroup W] [Module k W]
    [Fintype J] (b f : Basis J k W) :
    ∃ π : Equiv.Perm J, ∀ t, b.repr (f (π t)) t ≠ 0 := by
  have hd : (b.toMatrix f).det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det (b.toMatrix_mul_toMatrix f b)
    rw [Matrix.det_mul,h,zero_mul,b.toMatrix_self,Matrix.det_one] at he
    exact zero_ne_one he
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hu := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)
  refine ⟨σ.symm,fun t ↦ ?_⟩
  have he := hu (σ.symm t) (Finset.mem_univ _)
  rwa [Equiv.apply_symm_apply,Basis.toMatrix_apply] at he

theorem card_ge {J : Type*} [Fintype J] (w : J → ℤ) (π : Equiv.Perm J) (j : ℤ) :
    (Finset.univ.filter (fun t ↦ j ≤ w (π t))).card =
      (Finset.univ.filter (fun t ↦ j ≤ w t)).card := by
  refine Finset.card_bij' (fun t _ ↦ π t) (fun t _ ↦ π.symm t) ?_ ?_
    (fun t _ ↦ π.symm_apply_apply t) (fun t _ ↦ π.apply_symm_apply t)
  · simp
  · simp

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.RationalFormsExpandedInCoefficientEmbeddings
section


/-! # A basis for rational linear forms indexed by the embeddings of the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    {L : Type v} [Field L] [Algebra ℚ_[p] L]
    (i : A p →ₐ[ℚ_[p]] L)

def embeddingBasis (E : Type u) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] :
    Basis (E →ₐ[ℚ_[p]] A p) L (E →ₗ[ℚ_[p]] L) := by
  let j := fun σ : E →ₐ[ℚ_[p]] A p ↦ i.comp σ
  have hinj : Function.Injective j := by
    intro σ τ h
    exact AlgHom.ext (fun z ↦ i.injective (DFunLike.congr_fun h z))
  have hlin := (linearIndependent_algHom_toLinearMap ℚ_[p] E L).comp j hinj
  haveI : Nonempty (E →ₐ[ℚ_[p]] A p) := ⟨IsAlgClosed.lift⟩
  have hdim : Fintype.card (E →ₐ[ℚ_[p]] A p) = finrank L (E →ₗ[ℚ_[p]] L) := by
    rw [AlgHom.card,Module.finrank_linearMap,Module.finrank_self,mul_one]
  exact basisOfLinearIndependentOfCardEqFinrank hlin hdim

theorem embedding_apply (σ : E →ₐ[ℚ_[p]] A p) (x : E) :
    embeddingBasis i E σ x = i (σ x) := by
  haveI : Nonempty (E →ₐ[ℚ_[p]] A p) := ⟨σ⟩
  unfold embeddingBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

theorem expansion (f : E →ₗ[ℚ_[p]] L) (x : E) :
    ∑ σ, (embeddingBasis i E).repr f σ * i (σ x) = f x := by
  have he := congrArg (fun g : E →ₗ[ℚ_[p]] L ↦ g x) ((embeddingBasis i E).sum_repr f)
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,embedding_apply] using he

theorem separate (a b : (E →ₐ[ℚ_[p]] A p) → L)
    (h : ∀ x, ∑ σ, a σ * i (σ x) = ∑ σ, b σ * i (σ x)) :
    ∀ σ, a σ = b σ := by
  apply (Fintype.linearIndependent_iffₛ.mp (embeddingBasis i E).linearIndependent a b)
  ext x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,embedding_apply]
  exact h x

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.SeparatingTheActionsOnCoefficientEmbeddings
section


/-! # Separating the action on each embedding in a rational Hodge–Tate form -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    {L : Type v} [Field L] [Algebra ℚ_[p] L]
    (i : A p →ₐ[ℚ_[p]] L)

theorem coordinates (f : E →ₗ[ℚ_[p]] L) (b : E) (c : L) (γ : L ≃+* L)
    (hfix : ∀ (σ : E →ₐ[ℚ_[p]] A p) x, γ (i (σ x)) = i (σ x))
    (h : ∀ v, f (b*v) = c * γ (f v)) (σ : E →ₐ[ℚ_[p]] A p) :
    (embeddingBasis i E).repr f σ * i (σ b) =
      c * γ ((embeddingBasis i E).repr f σ) := by
  let a := (embeddingBasis i E).repr f
  apply separate i (fun τ ↦ a τ * i (τ b)) (fun τ ↦ c * γ (a τ)) _ σ
  intro v
  calc
    ∑ τ, a τ * i (τ b) * i (τ v) = f (b*v) := by
      rw [← expansion i f (b*v)]
      simp only [a,map_mul,mul_assoc]
    _ = c * γ (f v) := h v
    _ = _ := by
      rw [← expansion i f v,map_sum,Finset.mul_sum]
      simp only [a,map_mul,hfix,mul_assoc]

theorem inverse_eigen {x : L} (hx : x ≠ 0) (b c : L) (γ : L ≃+* L)
    (h : x * b = c * γ x) : b * γ x⁻¹ = c * x⁻¹ := by
  have ha : γ x ≠ 0 := (map_ne_zero_iff γ γ.injective).mpr hx
  rw [map_inv₀]
  apply mul_left_cancel₀ hx
  rw [← mul_assoc, h, mul_assoc, mul_inv_cancel₀ ha, mul_one,
    mul_left_comm, mul_inv_cancel₀ hx, mul_one]

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.FixingTheFiniteCoefficientsAtAProlongation
section


/-! # Open stabilizers for the coefficients at a specified prolongation -/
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
open scoped TensorProduct


namespace Position
open Filter Topology
variable {v : PointAt K p} (d : Position v)

theorem fixes_near_one (x : A p) :
    ∀ᶠ t in 𝓝 (1 : decomp v.w), d.lift t x = x := by
  obtain ⟨a,rfl⟩ := d.i.e.surjective x
  let f := (d.C.onto v.above).symm
  let L := IntermediateField.adjoin (localField v) ({a} : Set (Ω v.v))
  haveI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=localField v) a)
  have he : IsOpen (f ⁻¹' (L.fixingSubgroup : Set (Chart.Loc v.v))) :=
    L.fixingSubgroup_isOpen.preimage f.continuous_toFun
  have h : (1 : decomp v.w) ∈ f ⁻¹' (L.fixingSubgroup : Set (Chart.Loc v.v)) := by
    rw [Set.mem_preimage,map_one]
    exact L.fixingSubgroup.one_mem
  filter_upwards [he.mem_nhds h] with g hg
  change d.i.push (f g) (d.i.e a) = _
  rw [d.i.push_apply,(L.mem_fixingSubgroup_iff _).mp hg a
    (IntermediateField.mem_adjoin_simple_self _ _)]

theorem fixes (S : Finset (A p)) :
    ∀ᶠ t in 𝓝 (1 : decomp v.w), ∀ x ∈ S, d.lift t x = x :=
  (eventually_all_finset S).mpr fun x _ ↦ d.fixes_near_one x

end Position
end BUFM.PositiveBG.Crystalline.Rational

end
end
