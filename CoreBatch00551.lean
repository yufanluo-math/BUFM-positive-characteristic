import CoreBatch00531
import CoreBatch00515
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Hom.Rat
import BUFM.JacobianPoints
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import BUFM.SeriesInverse
import CoreBatch00503
import BUFM.SeriesRetract
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination


-- Positive.ConnectedLiftsOnTheOriginalCoverGiveTheResidueComparison
section


/-! # The two specializations of each integral element -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable {V} [TopologicalSpace k] {z : ι → k} (a : Approach V z)

theorem Approach.endpoint {x : ClosedAt k} (w : ι → k) (h : a.ψ x = term V k w)
    {p : (FunctionFieldAt k)[X]} {d : k[X]} {Q : k[X][X]} (hd : d ≠ 0)
    (hq : Q.map (algebraMap k[X] (FunctionFieldAt k)) =
      C (algebraMap k[X] (FunctionFieldAt k) d) * p)
    (v : integralClosure k[X] (ClosedAt k)) (hv : aeval x p = v.val) :
    Tendsto (fun i ↦ rationalValue Q d (z i) (w i)) (V : Filter ι) (𝓝 (a.ν v)) := by
  have he := (a.evaluate_quotient w hd hq).trans (a.read_expression h p)
  rw [hv] at he
  apply Germ.coe_tendsto.mp
  change (term V k _).Tendsto _
  rw [he]
  exact a.tends v

theorem Approach.special [T2Space k] [IsTopologicalRing k]
    (h : Tendsto z (V : Filter ι) (𝓝 0)) (p : k[X]) :
    a.ν (algebraMap k[X] (integralClosure k[X] (ClosedAt k)) p) = p.eval 0 := by
  have hc : Continuous (fun x ↦ p.eval x) := p.continuous_eval₂ (RingHom.id k)
  refine germ_unique (a.tends _) ?_
  change (a.ψ (algebraMap k[X] (ClosedAt k) p)).Tendsto _
  rw [a.extends_z,zValue_apply]
  exact Germ.coe_tendsto.mpr ((hc.tendsto _).comp h)

theorem Approach.connection_of_equal [T2Space k] [IsTopologicalRing k]
    (h : Tendsto z (V : Filter ι) (𝓝 0)) {α β : ClosedAt k}
    (he : ∀ x : pairModel α β, a.ν x.val.1 = a.ν x.val.2) :
    smallConnection α β a.ν := by
  let l := firstPoint α β a.ν
  have e : secondPoint α β a.ν = l := RingHom.ext fun x ↦ (he x).symm
  intro U hU
  rw [e]
  refine ⟨{(0,⇑l)},isPreconnected_singleton,rfl,rfl,?_⟩
  rintro t ht
  obtain rfl : t = (0,⇑l) := ht
  exact ⟨mem_of_mem_nhds hU,l,rfl,RingHom.ext (a.special h)⟩

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable [Algebra L[X] R] [Algebra R S] [Algebra R K]
  [MetricSpace k] [ProperSpace k] [IsTopologicalRing k] [HasContinuousInv₀ k]
  {V} {l r : S →ₐ[R] K} (D : Shrinking (L:=L) (k:=k) V l r)

include D in
/-- From small connected sets on a cover of the punctured line to
the two residue values for every integral expression in a function.
One embedding and one place work over the entire pointed cover. -/
theorem Shrinking.common [Module.Finite R S] [IsAlgClosed k]
    (hi : Tendsto (Inv.inv : k → k) (cocompact k) (𝓝 0))
    (s : L[X]) [IsLocalization.Away s R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra F K] [IsScalarTower R F K] [Algebra.IsAlgebraic F K] :
    ∃ (i : K →+* ClosedAt k) (ν : integralClosure k[X] (ClosedAt k) →+* k),
      algebraMap k[X] (ClosedAt k) X * i (algebraMap R K (algebraMap L[X] R X)) = 1 ∧
        ∀ y : S, smallConnection (i (l y)) (i (r y)) ν := by
  obtain ⟨a⟩ := Approach.exists_of_tendsto hi D.basepoint
  obtain ⟨κ,i,hκ,hi',hp⟩ := a.generic s F D.b (sequenceMap V D.j) D.constant D.inverse
  refine ⟨i,a.ν,hp,?_⟩
  intro y
  apply a.connection_of_equal (tendsto_nhdsWithin_iff.mp D.basepoint).1
  intro x
  obtain ⟨p,hx,hy⟩ := x.prop
  obtain ⟨d,Q,hd,hq⟩ := common_denominator p
  exact D.same_limit hi s hκ y hd hq
    (a.endpoint (fun n ↦ D.j n (l y)) (hi' _) hd hq x.val.1 hx)
    (a.endpoint (fun n ↦ D.j n (r y)) (hi' _) hd hq x.val.2 hy)

end BUFM.PoleInertia

end
end


-- Positive.ChoosingAShrinkingFamilyFromTheLiftsOverSmallCircles
section


/-! # Choosing connected lifts over a sequence of punctured discs -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable [Algebra L[X] R] [Algebra R S] [Algebra R K] [MetricSpace k]

/-- The comparison on the original finite cover. The two labels
of one sheet are joined over arbitrarily small punctured discs. -/
def alongDiscs (b : L →+* k) (l r : S →ₐ[R] K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (j : K →+* k) (z : k) (A : Set (k × (S → k))),
    (z,fun x ↦ j (l x)) ∈ A ∧ (z,fun x ↦ j (r x)) ∈ A ∧ IsPreconnected A ∧
    ∀ t ∈ A, dist t.1 0 < ε ∧ ∃ f : S →+* k, ⇑f = t.2 ∧
      (∀ x : L, f (algebraMap R S (algebraMap L[X] R (C x))) = b x) ∧
      t.1 * f (algebraMap R S (algebraMap L[X] R X)) = 1

theorem alongDiscs.shrinking {b : L →+* k} {l r : S →ₐ[R] K} (h : alongDiscs b l r) :
    Nonempty (Shrinking (L:=L) (k:=k) (Ultrafilter.of (atTop : Filter ℕ)) l r) := by
  obtain ⟨δ,_,hp,hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose j z A hl hr hc hf using fun i ↦ h (δ i) (hp i)
  refine ⟨⟨b,j,z,A,hl,hr,hc,fun i w hw ↦ (hf i w hw).2,?_⟩⟩
  intro D hD
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hD
  have hd := (hδ.mono_left (Ultrafilter.of_le _)).eventually_lt_const hε
  refine hd.mono fun i hi t ht ↦ he ⟨Metric.mem_ball.mpr (lt_trans (hf i t ht).1 hi),?_⟩
  obtain ⟨f,_,_,h₁⟩ := (hf i t ht).2
  intro hz
  exact zero_ne_one (show (0 : k) = 1 by rw [show t.1 = 0 from hz,zero_mul] at h₁; exact h₁)

end BUFM.PoleInertia

end
end


-- Positive.RecognizingAlgebraicNumbersInTheConstantField
section




/-! # Algebraic numbers in the constant field of a function field -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology
/-- Any embedding takes algebraic numbers into the constant field.
A specified embedding on the constants is unnecessary. -/
theorem algebraic_constants [IsAlgClosed k] [CharZero k] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (c : k →+* E) (f : L →+* E) :
    ∃ b : L →+* k, ∀ x, f x = c (b x) := by
  letI : Algebra k E := c.toAlgebra
  letI : CharZero E := (RingHom.charZero_iff (ϕ:=c) c.injective).mp inferInstance
  have hm (x : L) : f x ∈ integralClosure k E := by
    have h : IsAlgebraic ℚ (f x) :=
      IsAlgebraic.algHom f.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x)
    exact (h.tower_top k).isIntegral
  let B := integralClosure k E
  let e := RingEquiv.ofBijective (algebraMap k B)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k) (K:=B))
  let j := f.codRestrict B hm
  refine ⟨e.symm.toRingHom.comp j,fun x ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (j x)).symm

end BUFM.PoleInertia

end
end


-- Positive.AFullRowBasisThroughIndependentRelations
section





/-! # Extending independent rows and counting the complementary coordinates -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module
universe u
variable {σ τ K : Type u} [Fintype σ] [Fintype τ] [Field K]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
/-- Extend a maximal independent selection of the rows. The number of
remaining rows of the basis is the nullity, including in rank zero. -/
theorem basis_through_rows (M : Matrix τ σ K) :
    ∃ (I J : Type u) (_ : Fintype I) (_ : Fintype J)
      (a : I → τ) (_ : I ⊕ J ≃ σ) (b : Basis (I ⊕ J) K (σ → K)),
      Function.Injective a ∧ (∀ i, b (.inl i) = M.row (a i)) ∧
      Fintype.card I = M.rank ∧
      Fintype.card J = finrank K (LinearMap.ker M.mulVecLin) := by
  classical
  obtain ⟨I,a,ha,hspan,hlin⟩ := exists_linearIndependent' K M.row
  let J := ↥(Basis.sumExtendIndex hlin)
  let b : Basis (I ⊕ J) K (σ → K) := Basis.sumExtend hlin
  letI : Fintype I := Fintype.ofInjective a ha
  haveI : Finite (I ⊕ J) := Module.Finite.finite_basis b
  haveI : Finite J := Finite.of_injective Sum.inr (Sum.inr_injective (α := I))
  letI : Fintype J := Fintype.ofFinite _
  have hsum : Fintype.card (I ⊕ J) = Fintype.card σ := by
    rw [← finrank_eq_card_basis b,finrank_pi]
  have hI : Fintype.card I = M.rank := by
    rw [M.rank_eq_finrank_span_row,← hspan,finrank_span_eq_card hlin]
  refine ⟨I,J,inferInstance,inferInstance,a,Fintype.equivOfCardEq hsum,b,ha,?_,hI,?_⟩
  · intro i
    unfold b Basis.sumExtend
    rw [Basis.reindex_apply,Basis.extend_apply_self]
    rfl
  rw [Fintype.card_sum,hI] at hsum
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  exact Nat.add_left_cancel (hsum.trans h.symm)

end BUFM.Series

end
end


-- Positive.TheRelativeInverseFunctionTheoremWithSmallConstantTerms
section


/-! # Inverting a formal substitution with small constant terms over a local base -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
local notation "P" => MvPowerSeries σ Λ
local notation "k" => ResidueField (MvPowerSeries σ Λ)
local notation "t" => residue (MvPowerSeries σ Λ)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
/-- Relative differentials detect the coefficients of the nonconstant
part over an arbitrary local base. -/
theorem factor_with_derivatives (z : P) :
    ∃ v : σ → P, z = C σ Λ (constantCoeff σ Λ z) + ∑ i, X i * v i ∧
      ∀ i, t (v i) = t (part i z) := by
  classical
  obtain ⟨v,hv⟩ := expand z
  refine ⟨v,hv,fun i ↦ ?_⟩
  let e : σ → k := Pi.single i (1 : k)
  have hx (j : σ) : t (X j) = 0 := (residue_eq_zero_iff _).mpr (variable_mem j)
  have hd := congrArg (gradient t e).d hv
  rw [map_add, map_sum] at hd
  have hl : (gradient t e).d z = t (part i z) := by
    change ∑ j, t (part j z) * e j = _
    simp [e,Pi.single_apply]
  rw [hl] at hd
  symm
  refine hd.trans ?_
  simp only [Differential.leibniz,at_variable,hx,zero_mul,zero_add,Differential.base]
  simp [e,Pi.single_apply]

def relativeLinear (y : τ → P) : Matrix τ σ k :=
  Matrix.of fun i j ↦ t (part j (y i))

omit [Fintype τ] in
theorem relative_mulVec (y : τ → P) (x : σ → k) (i : τ) :
    (relativeLinear y *ᵥ x) i = (gradient t x).d (y i) := rfl

variable [DecidableEq σ] {y : σ → MvPowerSeries σ Λ}

/-- The determinant need only be tested in the residue field. -/
theorem relative_variables (hy : ∀ i, y i ∈ maximalIdeal P)
    (hu : IsUnit (relativeLinear y))
    (q : P →+* P) (hq : ∀ a, q (C σ Λ a) = C σ Λ a)
    (hx : ∀ i, q (X i) = y i) :
    ∀ j : σ, X j ∈ Ideal.map q (maximalIdeal P) := by
  choose g hg hc using fun i ↦ factor_with_derivatives (y i)
  let G := Matrix.of g
  have he : (residue P).mapMatrix G = relativeLinear y := Matrix.ext hc
  have hm : IsUnit G := by
    rw [isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,he]
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  let I := Ideal.map q (maximalIdeal P)
  have hG (i : σ) : (G *ᵥ X) i ∈ I := by
    let a := constantCoeff σ Λ (y i)
    have ha : C σ Λ a ∈ maximalIdeal P := by
      change ¬ IsUnit (C σ Λ a)
      rw [isUnit_iff_constantCoeff,constantCoeff_C]
      exact fun h ↦ hy i (isUnit_iff_constantCoeff.mpr h)
    have h₁ : y i ∈ I := by
      rw [← hx]; exact Ideal.mem_map_of_mem _ (variable_mem _)
    have h₂ : C σ Λ a ∈ I := by
      rw [← hq]; exact Ideal.mem_map_of_mem _ ha
    have heq : (G *ᵥ X) i = y i - C σ Λ a := by
      refine Eq.trans ?_ ((sub_eq_iff_eq_add'.mpr (hg i)).symm)
      exact Finset.sum_congr rfl (fun j _ ↦ mul_comm (g i j) (X j))
    rw [heq]
    exact I.sub_mem h₁ h₂
  obtain ⟨U,hU⟩ := hm.exists_left_inv
  have hv : U *ᵥ (G *ᵥ X) = X := by rw [mulVec_mulVec,hU,one_mulVec]
  intro j
  rw [← congrFun hv j]
  exact I.sum_mem fun i _ ↦ I.mul_mem_left _ (hG i)

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]

/-- A relative inverse function theorem allowing small constant terms. -/
theorem relative_inverse (CA : CommutativeAlgebra.{u}) (hy : ∀ i, y i ∈ maximalIdeal P)
    (hu : IsUnit (relativeLinear y)) :
    ∃ q : P ≃+* P, (∀ a, q (C σ Λ a) = C σ Λ a) ∧ ∀ i, q (X i) = y i := by
  obtain ⟨hn,hc⟩ := CA.complete Λ σ
  haveI := Polar.residue_series (Λ := Λ) (τ := σ)
  obtain ⟨q,hq,hx⟩ := at_complete (maximalIdeal P) (C σ Λ) y hy
  haveI := toward_finite q
  have ht : Function.Surjective q := by
    apply onto_of_closed_fibre
    intro z
    obtain ⟨v,hv⟩ := expand z
    refine ⟨C σ Λ (constantCoeff σ Λ z),?_⟩
    rw [hq,sub_eq_iff_eq_add'.mpr hv]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (relative_variables hy hu q hq hx i)
  exact ⟨RingEquiv.ofBijective q ⟨adic_hopfian q ht,ht⟩,hq,hx⟩

end BUFM.Series

end
end


-- Positive.IndependentLinearTermsGiveActualRelativeCoordinates
section



/-! # Using equations as coordinates over the original base -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
local notation "Ps" => MvPowerSeries σ Λ
local notation "ks" => ResidueField (MvPowerSeries σ Λ)
local notation "ts" => residue (MvPowerSeries σ Λ)
/-- Lift an arbitrary row over the residue field to a series without
constant term. No coefficient field in the base is required. -/
theorem lift_row (v : σ → ks) :
    ∃ z : Ps, z ∈ maximalIdeal Ps ∧ ∀ i, ts (part i z) = v i := by
  classical
  choose g hg using fun i ↦ residue_surjective (v i)
  let z : Ps := ∑ j, X j * g j
  refine ⟨z,Ideal.sum_mem _ (fun j _ ↦ Ideal.mul_mem_right _ _ (variable_mem _)),fun i ↦ ?_⟩
  let e : σ → ks := Pi.single i (1 : ks)
  have hx (j : σ) : ts (X j) = 0 := (residue_eq_zero_iff _).mpr (variable_mem j)
  have hl : (gradient ts e).d z = ts (part i z) := by
    change ∑ j, ts (part j z) * e j = _
    simp [e,Pi.single_apply]
  rw [← hl]
  simp only [z,map_sum,Differential.leibniz,at_variable,hx,zero_mul,zero_add,hg]
  simp [e,Pi.single_apply]

end BUFM.Series

end

noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
local notation "P₁" => MvPowerSeries σ Λ
local notation "k₁" => ResidueField (MvPowerSeries σ Λ)
local notation "t₁" => residue (MvPowerSeries σ Λ)
variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [Finite (ResidueField Λ)]

/-- The independent equations themselves can be used as a subset of
formal coordinates. -/
theorem equations_as_coordinates (CA : CommutativeAlgebra.{u})
    (y : τ → P₁) (hy : ∀ j, y j ∈ maximalIdeal P₁) :
    ∃ (I J : Type u) (_ : Fintype I) (_ : Fintype J)
      (a : I → τ) (e : I ⊕ J ≃ σ) (q : P₁ ≃+* P₁),
      Function.Injective a ∧ (∀ i, q (X (e (.inl i))) = y (a i)) ∧
      (∀ c, q (C σ Λ c) = C σ Λ c) ∧
      Fintype.card I = (relativeLinear y).rank ∧
      Fintype.card J = finrank k₁ (LinearMap.ker (relativeLinear y).mulVecLin) := by
  classical
  obtain ⟨I,J,_,_,a,e,b,ha,hb,hI,hJ⟩ := basis_through_rows (relativeLinear y)
  choose w hw hu using fun j : J ↦ lift_row (b (.inr j))
  let f : I ⊕ J → P₁ := Sum.elim (y ∘ a) w
  let z := f ∘ e.symm
  have hz (i : σ) : z i ∈ maximalIdeal P₁ := by
    unfold z Function.comp
    cases e.symm i with
    | inl x => exact hy (a x)
    | inr x => exact hw x
  have hr : (relativeLinear z).row = b ∘ e.symm := by
    funext i j
    change t₁ (part j (f (e.symm i))) = b (e.symm i) j
    cases e.symm i with
    | inl x => rw [hb]; rfl
    | inr x => exact hu x j
  have he : IsUnit (relativeLinear z) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit,hr]
    exact b.linearIndependent.comp _ e.symm.injective
  obtain ⟨q,hq,hx⟩ := relative_inverse CA hz he
  refine ⟨I,J,inferInstance,inferInstance,a,e,q,ha,fun i ↦ ?_,hq,hI,hJ⟩
  rw [hx,show z (e (.inl i)) = f (.inl i) by simp [z]]
  rfl

end BUFM.Series

end
end


-- Extended755.E054
section


/-! # Twisting an induction and recovering the kernel from smoothness -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {P : Subgroup G}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W}

def twistIsomorphismMap (χ : G →* Fˣ) (hχ : IsOpen (χ.ker : Set G))
    (e : V ≃ₗ[F] W)
    (h : ∀ p : P, ∀ y, τ p (e y) = (χ p.val).val • e (ρ p y)) :
    smoothVectors ρ →ₗ[F] smoothVectors τ where
  toFun f := ⟨fun g ↦ (χ g).val • e (f.val g),by
    intro p g
    dsimp only
    rw [map_mul,Units.val_mul,f.prop.1,map_smul,h,smul_smul,mul_comm],by
    filter_upwards [f.prop.2,hχ.mem_nhds χ.ker.one_mem] with t ht h₁
    intro g
    rw [map_mul,show χ t = 1 from h₁,mul_one,ht]⟩
  map_add' f g := Subtype.ext (funext fun t ↦ by
    change (χ t).val • e (f.val t + g.val t) = _ + _
    rw [map_add,smul_add])
  map_smul' a f := Subtype.ext (funext fun t ↦ by
    change (χ t).val • e (a • f.val t) = a • _
    rw [map_smul,smul_comm])
end BUFM.Jacquet.Parabolic
end

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {P : Subgroup G}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W}

theorem twistIsomorphism (χ : G →* Fˣ) (hχ : IsOpen (χ.ker : Set G))
    (e : V ≃ₗ[F] W)
    (h : ∀ p : P, ∀ y, τ p (e y) = (χ p.val).val • e (ρ p y)) :
    ∃ f : smoothVectors ρ ≃ₗ[F] smoothVectors τ, ∀ g x,
      translate τ g (f x) = (χ g).val • f (translate ρ g x) := by
  have hk : IsOpen ((χ⁻¹).ker : Set G) := by
    have hker : ((χ⁻¹).ker : Set G) = (χ.ker : Set G) := by
      ext g
      change (χ g)⁻¹ = 1 ↔ χ g = 1
      exact inv_eq_one
    rwa [hker]
  have hi : ∀ p : P, ∀ y, ρ p (e.symm y) = ((χ⁻¹) p.val).val • e.symm (τ p y) := by
    intro p y
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [h,map_smul,e.symm_apply_apply,e.symm_apply_apply,smul_smul]
    change _ = (↑((χ p.val)⁻¹) * (χ p.val).val) • _
    rw [Units.inv_mul,one_smul]
  let r := twistIsomorphismMap χ hχ e h
  let s := twistIsomorphismMap χ⁻¹ hk e.symm hi
  have hl : Function.LeftInverse s r := by
    intro f
    apply Subtype.ext
    funext g
    change ((χ g)⁻¹).val • e.symm ((χ g).val • e (f.val g)) = f.val g
    rw [map_smul,e.symm_apply_apply,smul_smul,Units.inv_mul,one_smul]
  have hr : Function.RightInverse s r := by
    intro f
    apply Subtype.ext
    funext g
    change (χ g).val • e (((χ g)⁻¹).val • e.symm (f.val g)) = f.val g
    rw [map_smul,e.apply_symm_apply,smul_smul,Units.mul_inv,one_smul]
  refine ⟨LinearEquiv.ofBijective r ⟨hl.injective,hr.surjective⟩,?_⟩
  intro g f
  apply Subtype.ext
  funext t
  change (χ (t*g)).val • e (f.val (t*g)) = (χ g).val • (χ t).val • e (f.val (t*g))
  rw [map_mul,Units.val_mul,smul_smul,mul_comm]
end BUFM.Jacquet.Parabolic
end

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {P : Subgroup G}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W}

theorem open_kernel_of_smooth_twist (χ : G →* Fˣ)
    (r : G →* Module.End F V) (s : G →* Module.End F W)
    (hr : ∀ v, ∃ U : OpenSubgroup G, ∀ g ∈ U, r g v = v)
    (hs : ∀ w, ∃ U : OpenSubgroup G, ∀ g ∈ U, s g w = w)
    [Nontrivial V] (e : V ≃ₗ[F] W)
    (h : ∀ g x, s g (e x) = (χ g).val • e (r g x)) :
    IsOpen (χ.ker : Set G) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨U,hU⟩ := hr v
  obtain ⟨T,hT⟩ := hs (e v)
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [U.isOpen.mem_nhds U.one_mem,T.isOpen.mem_nhds T.one_mem] with g hg ht
  have he := h g v
  rw [hU g hg,hT g ht] at he
  apply Units.ext
  exact smul_left_injective F (show e v ≠ 0 from (map_ne_zero_iff e e.injective).mpr hv)
    (by simpa only [Units.val_one,one_smul] using he.symm)
end BUFM.Jacquet.Parabolic
end
end


-- Positive.ProjectingOffAFreeSummandInAFormalPresentation
section


/-! # Projection onto the remaining formal variables -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {I J R : Type u} [Fintype J] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
/-- Set the coordinates indexed by the first summand equal to zero. -/
theorem forget_coordinates (CA : CommutativeAlgebra.{u}) (e : I ⊕ J ≃ σ) :
    ∃ p : MvPowerSeries σ Λ →+* MvPowerSeries J Λ, Function.Surjective p ∧
      (∀ c, p (C σ Λ c) = C J Λ c) ∧ (∀ i, p (X (e (.inl i))) = 0) ∧
      (∀ j, p (X (e (.inr j))) = X j) := by
  obtain ⟨_,hσ⟩ := CA.complete Λ σ
  obtain ⟨_,hJ⟩ := CA.complete Λ J
  let x : σ → MvPowerSeries J Λ := (Sum.elim (fun _ ↦ 0) X) ∘ e.symm
  have small (r : σ) : x r ∈ maximalIdeal _ := by
    obtain ⟨i,rfl⟩ := e.surjective r
    cases i with
    | inl i => simp [x]
    | inr j => simp only [x,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
               exact variable_mem _
  obtain ⟨p,hp,hv⟩ := at_complete (maximalIdeal _) (C J Λ) x small
  have hpi (i : I) : p (X (e (.inl i))) = 0 := by simp [hv,x]
  have hpj (j : J) : p (X (e (.inr j))) = X j := by simp [hv,x]
  refine ⟨p,?_,hp,hpi,hpj⟩
  obtain ⟨g,hg,hw⟩ := at_complete (maximalIdeal _) (C σ Λ)
    (fun j : J ↦ X (e (.inr j))) (fun j ↦ variable_mem _)
  have he : p.comp g = RingHom.id _ := by
    apply power_unique
    · ext1 a
      simp only [RingHom.comp_apply,hg,hp,RingHom.id_apply]
    · intro j
      simp only [RingHom.comp_apply,hw,hpj,RingHom.id_apply]
    exact fun j ↦ variable_mem _
  exact fun y ↦ ⟨g y,DFunLike.congr_fun he y⟩

end BUFM.Series

end

noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {I J R : Type u} [Fintype J] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
/-- A surjection that kills the first coordinates factors as a
surjection on the remaining coordinates. All maps preserve the base. -/
theorem factor_coordinates (CA : CommutativeAlgebra.{u}) (e : I ⊕ J ≃ σ)
    (f : MvPowerSeries σ Λ →+* R) (hf : Function.Surjective f)
    (hz : ∀ i, f (X (e (.inl i))) = 0) :
    ∃ (g : MvPowerSeries J Λ →+* R) (p : MvPowerSeries σ Λ →+* MvPowerSeries J Λ),
      Function.Surjective g ∧ Function.Surjective p ∧ g.comp p = f ∧
      g.comp (C J Λ) = f.comp (C σ Λ) ∧ ∀ i, p (X (e (.inl i))) = 0 := by
  obtain ⟨p,hp,ha,hi,hj⟩ := forget_coordinates (Λ:=Λ) CA e
  haveI := IsLocalHom.of_surjective f hf
  have h (s : σ) : f (X s) ∈ maximalIdeal R :=
    fun hu ↦ variable_mem s (isUnit_of_map_unit f _ hu)
  obtain ⟨g,hg,hv⟩ := at_complete (maximalIdeal R) (f.comp (C σ Λ))
    (fun j ↦ f (X (e (.inr j)))) (fun j ↦ h _)
  have he : g.comp p = f := by
    apply power_unique _ _ h
    · ext1 c
      simp only [RingHom.comp_apply,ha,hg]
    intro s
    obtain ⟨a,rfl⟩ := e.surjective s
    cases a with
    | inl i => rw [RingHom.comp_apply,hi,map_zero,hz]
    | inr j => rw [RingHom.comp_apply,hj,hv]
  have ho : Function.Surjective g := by
    intro r
    obtain ⟨x,hx⟩ := hf r
    exact ⟨p x,(DFunLike.congr_fun he x).trans hx⟩
  exact ⟨g,p,ho,hp,he,RingHom.ext hg,hi⟩

end BUFM.Series

end
end


-- Positive.TheKernelAfterEliminatingASetOfRelations
section


/-! # Projected generators of a kernel -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module
universe u
variable {D R B τ I : Type u} [CommRing D] [CommRing R] [CommRing B]
set_option maxHeartbeats 1500000
/-- A projected presentation keeps just the equations outside the chosen
subfamily. -/
theorem remaining_equations (p : D →+* B) (hp : Function.Surjective p) (g : B →+* R)
    (y : τ → D) (a : I → τ) (hz : ∀ i, p (y (a i)) = 0)
    (he : RingHom.ker (g.comp p) = Ideal.span (Set.range y)) :
    RingHom.ker g = Ideal.span (Set.range (fun j : ↥(Set.range a)ᶜ ↦ p (y j.val))) := by
  have hk : RingHom.ker g = Ideal.map p (RingHom.ker (g.comp p)) := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective p hp]
    constructor
    · intro hx
      obtain ⟨z,rfl⟩ := hp x
      exact ⟨z,hx,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact hz
  rw [hk,he,Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    by_cases h : j ∈ Set.range a
    · obtain ⟨i,rfl⟩ := h
      rw [hz]; exact Ideal.zero_mem _
    exact Ideal.subset_span ⟨⟨j,h⟩,rfl⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Ideal.subset_span ⟨_,⟨j.val,rfl⟩,rfl⟩

end BUFM.Series

end
end


-- Positive.EliminationOfAllIndependentLinearPartsOverACompleteLocalRing
section




/-! # A presentation with the exact relative tangent dimension -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
variable [Finite (ResidueField Λ)]
/-- Eliminate all independent linear parts over the base. The new
presentation has precisely the relative tangent dimension in variables.
The displayed count of equations uses the given list, with repetitions. -/
theorem minimize_presentation (CA : CommutativeAlgebra.{u})
    (f : MvPowerSeries σ Λ →+* R) (hf : Function.Surjective f)
    (y : τ → MvPowerSeries σ Λ) (hy : RingHom.ker f = Ideal.span (Set.range y)) :
    ∃ (J T : Type u) (_ : Fintype J) (_ : Fintype T)
      (g : MvPowerSeries J Λ →+* R) (w : T → MvPowerSeries J Λ),
      Function.Surjective g ∧ g.comp (C J Λ) = f.comp (C σ Λ) ∧
      RingHom.ker g = Ideal.span (Set.range w) ∧
      Fintype.card J = finrank (ResidueField (MvPowerSeries σ Λ))
        (LinearMap.ker (relativeLinear y).mulVecLin) ∧
      Fintype.card T + (relativeLinear y).rank = Fintype.card τ := by
  classical
  have hz (j : τ) : f (y j) = 0 :=
    RingHom.mem_ker.mp (hy.symm ▸ (Ideal.subset_span (Set.mem_range_self j) :
      y j ∈ Ideal.span (Set.range y)))
  have hm (j : τ) : y j ∈ maximalIdeal _ :=
    fun hu ↦ (hu.map f).ne_zero (hz j)
  obtain ⟨I,J,_,_,a,e,q,ha,hx,hq,hI,hJ⟩ := equations_as_coordinates CA y hm
  obtain ⟨g,p,hs,hp,hgp,hg,hpi⟩ := factor_coordinates CA e (f.comp q.toRingHom)
    (hf.comp q.surjective) (fun i ↦ by change f (q _) = 0; rw [hx,hz])
  let v := p.comp q.symm.toRingHom
  have hv : Function.Surjective v := hp.comp q.symm.surjective
  have hvy (i : I) : v (y (a i)) = 0 := by
    change p (q.symm (y (a i))) = 0
    rw [← hx,q.symm_apply_apply,hpi]
  have hvg : g.comp v = f := by
    ext1 z
    change g (p (q.symm z)) = f z
    exact (DFunLike.congr_fun hgp (q.symm z)).trans (congrArg f (q.apply_symm_apply z))
  let T := ↥(Set.range a)ᶜ
  refine ⟨J,T,inferInstance,inferInstance,g,fun i ↦ v (y i.val),hs,?_,
    remaining_equations v hv g y a hvy (hvg.symm ▸ hy),hJ,?_⟩
  · rw [hg]
    ext1 c
    exact congrArg f (hq c)
  let b := Equiv.ofInjective a ha
  have h := Fintype.card_congr b
  have ht := Fintype.card_le_of_injective a ha
  unfold T
  rw [Fintype.card_compl_set,← h,← hI]
  omega

end BUFM.Series

end
end


-- Extended755.E158
section






/-! # Evaluation of a tensor by two linear lifts of the same algebra homomorphism. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]
variable {C : Type w} [CommRing C] [Algebra R C]
set_option maxHeartbeats 2000000


/-- A separability element, without any choice of a basis. -/
structure Separator (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] where
  elem : A ⊗[R] A
  counit : LinearMap.mul' R A elem = 1
  slide : ∀ x : A, (x ⊗ₜ[R] 1) * elem = (1 ⊗ₜ[R] x) * elem

def pair (s t : A →ₗ[R] B) : A ⊗[R] A →ₗ[R] B :=
  (LinearMap.mul' R B).comp (TensorProduct.map s t)

theorem pair_tmul (s t : A →ₗ[R] B) (x y : A) :
    pair s t (x ⊗ₜ[R] y) = s x * t y := by
  simp only [pair, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]

theorem reduce_pair {q : B →ₐ[R] C} {f : A →ₐ[R] C} {s t : A →ₗ[R] B}
    (hs : ∀ a, q (s a) = f a) (ht : ∀ a, q (t a) = f a) (z : A ⊗[R] A) :
    q (pair s t z) = f (LinearMap.mul' R A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rw [pair_tmul, map_mul, hs, ht, LinearMap.mul'_apply, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem product_left (x : A) (z : A ⊗[R] A) :
    LinearMap.mul' R A ((x ⊗ₜ[R] 1) * z) = x * LinearMap.mul' R A z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero]
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, mul_assoc]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]

end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E159
section


/-! # Products of two errors of a linear lift vanish. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]
variable {C : Type w} [CommRing C] [Algebra R C]
set_option maxHeartbeats 2000000


/-- The two errors in multiplicativity vanish when multiplied.
This identity is first checked before inserting the separability element. -/
theorem two_errors {q : B →ₐ[R] C} {f : A →ₐ[R] C} {t : A →ₗ[R] B}
    (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0)
    (ht : ∀ a, q (t a) = f a) (x y : A) (z : A ⊗[R] A) :
    pair t t ((x ⊗ₜ[R] y) * z) =
      t x * pair t t ((1 ⊗ₜ[R] y) * z) + t y * pair t t ((x ⊗ₜ[R] 1) * z) -
        pair t t z * t x * t y := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero, zero_mul, add_zero, sub_zero]
  | tmul a b =>
    have h : (t (x*a) - t x * t a) * (t (y*b) - t y * t b) = 0 :=
      hz _ _ (by simp only [map_sub, map_mul, ht, sub_self])
        (by simp only [map_sub, map_mul, ht, sub_self])
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pair_tmul]
    linear_combination h
  | add a b ha hb =>
    simp only [mul_add, map_add, ha, hb]
    ring

def moment (d : Separator R A) (t : A →ₗ[R] B) : A →ₗ[R] B :=
  (pair t t).comp
    ((LinearMap.mulRight R d.elem).comp
      (Algebra.TensorProduct.includeLeft (R:=R) (A:=A) (B:=A) (S:=R)).toLinearMap)

theorem moment_apply (d : Separator R A) (t : A →ₗ[R] B) (x : A) :
    moment d t x = pair t t ((x ⊗ₜ[R] 1) * d.elem) := rfl

theorem moment_mul (d : Separator R A) {q : B →ₐ[R] C} {f : A →ₐ[R] C} {t : A →ₗ[R] B}
    (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0)
    (ht : ∀ a, q (t a) = f a) (x y : A) :
    moment d t (x*y) = t x * moment d t y + t y * moment d t x -
      pair t t d.elem * t x * t y := by
  have h : ((x*y) ⊗ₜ[R] (1:A)) * d.elem = (x ⊗ₜ[R] y) * d.elem := by
    calc
      _ = (x ⊗ₜ[R] 1) * ((y ⊗ₜ[R] 1) * d.elem) := by
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = _ := by rw [d.slide y, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
  rw [moment_apply, h, two_errors hz ht, ← d.slide y, moment_apply, moment_apply]

end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E160
section


/-! # The correction of the lift is multiplicative and unital. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]
variable {C : Type w} [CommRing C] [Algebra R C]
set_option maxHeartbeats 2000000


/-- An explicit correction of a linear lift. The linear lift need
only take one to one modulo the kernel. -/
def adjust (d : Separator R A) (t : A →ₗ[R] B) : A →ₗ[R] B :=
  moment d t + (1 - pair t t d.elem) • t

theorem adjust_apply (d : Separator R A) (t : A →ₗ[R] B) (x : A) :
    adjust d t x = moment d t x + (1 - pair t t d.elem) * t x := rfl

theorem reduce_adjust (d : Separator R A) {q : B →ₐ[R] C} {f : A →ₐ[R] C} {t : A →ₗ[R] B}
    (ht : ∀ a, q (t a) = f a) (x : A) :
    q (adjust d t x) = f x := by
  rw [adjust_apply, moment_apply, map_add, map_mul q, map_sub, map_one, reduce_pair ht ht,
    product_left, d.counit, mul_one, reduce_pair ht ht, d.counit, map_one, sub_self,
    zero_mul, add_zero]

theorem adjust_mul (d : Separator R A) {q : B →ₐ[R] C} {f : A →ₐ[R] C} {t : A →ₗ[R] B}
    (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0)
    (ht : ∀ a, q (t a) = f a) (x y : A) :
    adjust d t (x*y) = adjust d t x * adjust d t y := by
  have h : (adjust d t x - t x) * (adjust d t y - t y) = 0 :=
    hz _ _ (by rw [map_sub, reduce_adjust d ht, ht, sub_self])
      (by rw [map_sub, reduce_adjust d ht, ht, sub_self])
  have e : (1 - pair t t d.elem) * (t (x*y) - t x * t y) = 0 :=
    hz _ _ (by rw [map_sub, map_one, reduce_pair ht ht, d.counit, map_one, sub_self])
      (by simp only [map_sub, map_mul, ht, sub_self])
  simp only [adjust_apply] at h ⊢
  rw [moment_mul d hz ht]
  linear_combination e - h

theorem adjust_one (d : Separator R A) {q : B →ₐ[R] C} {f : A →ₐ[R] C} {t : A →ₗ[R] B}
    (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0)
    (ht : ∀ a, q (t a) = f a) : adjust d t 1 = 1 := by
  have e := adjust_mul d hz ht 1 1
  rw [one_mul] at e
  have u : q (adjust d t 1 - 1) = 0 :=
    by rw [map_sub, reduce_adjust d ht, map_one, map_one, sub_self]
  have g := hz _ _ u u
  linear_combination -g - e

end BUFM.PositiveBG.LinePaths.Diagonal

end
end
