import CoreBatch10358
import CoreBatch10310
import CoreBatch10325


-- Positive.FromAFiniteOrbitOverTheCoefficientFieldToFullInertia
section


/-! # Finiteness by restriction to the embeddings of a finite extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

variable [FiniteDimensional ℚ_[p] L]

theorem finite_from_fixing {F : Type v} [Field F] (d : I →* G p) (δ : I →* F)
    (h : (δ '' {g | d g ∈ L.fixingSubgroup}).Finite) : (Set.range δ).Finite := by
  let label (g : I) := (d g).toAlgHom.comp L.val
  let fibre (f : L →ₐ[ℚ_[p]] A p) := δ '' {g | label g = f}
  have hf (f : L →ₐ[ℚ_[p]] A p) : (fibre f).Finite := by
    by_cases he : ∃ g : I, label g = f
    · obtain ⟨g,rfl⟩ := he
      refine (h.image (fun a ↦ δ g * a)).subset ?_
      rintro _ ⟨s,hs,rfl⟩
      refine ⟨δ (g⁻¹ * s),⟨_,?_,rfl⟩,?_⟩
      · apply (IntermediateField.mem_fixingSubgroup_iff L _).mpr
        intro x hx
        rw [map_mul,map_inv,AlgEquiv.mul_apply]
        change (d g).symm (d s x) = x
        apply (d g).symm_apply_eq.mpr
        exact DFunLike.congr_fun (show label s = label g from hs) ⟨x,hx⟩
      · dsimp only
        rw [← map_mul,mul_inv_cancel_left]
    · exact Set.finite_empty.subset (by
        rintro _ ⟨g,hg,rfl⟩
        exact (he ⟨g,hg⟩).elim)
  refine (Set.finite_iUnion hf).subset ?_
  rintro _ ⟨g,rfl⟩
  exact Set.mem_iUnion.mpr ⟨label g,g,rfl,rfl⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.ACompletedPeriodForALabelledHodgeTateWeight
section


/-! # One completed period at a labelled Hodge–Tate weight -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

structure Visible (B : Cp.{0} p) (F₀ : IntermediateField ℚ_[p] (A p))
    (d : I →* G p) (δ : I →* F) (n : ℤ) where
  L : IntermediateField ℚ_[p] (A p)
  contains : F₀ ≤ L
  [finite : FiniteDimensional ℚ_[p] L]
  j : L →+* F
  a : I →* L
  realizes : ∀ g, j (a g) = δ g
  x : B.C
  nonzero : x ≠ 0
  period : ∀ g, d g ∈ L.fixingSubgroup →
    emb B (a g).val * operation B (d g) x = factor B (d g) (-n) * x

attribute [instance] Visible.finite

def Covers (F₀ : IntermediateField ℚ_[p] (A p)) (d : I →* G p) : Prop :=
  (∀ g, Inertia (d g)) ∧
  ∀ s ∈ F₀.fixingSubgroup, Inertia s → ∃ g, d g = s

namespace Visible
variable {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p} {δ : I →* F}
    (P : Visible B F₀ d δ 0)

theorem equation (g : I) (hg : d g ∈ P.L.fixingSubgroup) :
    emb B (P.a g).val * operation B (d g) P.x = P.x := by
  simpa only [factor,neg_zero,zpow_zero,Units.val_one,map_one,one_mul] using P.period g hg

theorem stable (h : Covers F₀ d) : stablyGenerated B P.L P.x := by
  intro s hs hi
  have hh := (IntermediateField.mem_fixingSubgroup_iff P.L s).mp hs
  obtain ⟨g,rfl⟩ := h.2 s ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    fun x hx ↦ hh x (P.contains hx)) hi
  refine ⟨(P.a g)⁻¹,?_⟩
  have hu := ((Group.isUnit g).map P.a).map P.L.val
  have hn : emb B (P.a g).val ≠ 0 := (hu.map (emb B)).ne_zero
  change _ = emb B ((P.a g).val)⁻¹ * _
  conv_rhs => rw [map_inv₀,← P.equation g hs,inv_mul_cancel_left₀ hn]

end Visible
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.OneFiniteExtensionForEveryCoefficientEmbedding
section


/-! # One finite extension for the simultaneous period equations -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

namespace RationalSen

theorem common_field {ι : Type} [Fintype ι] (D : ι → IntermediateField ℚ_[p] (A p))
    (hf : ∀ i, FiniteDimensional ℚ_[p] (D i)) :
    ∃ M : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] M ∧ ∀ i, D i ≤ M := by
  suffices h : ∀ s : Finset ι, ∃ M : IntermediateField ℚ_[p] (A p),
      FiniteDimensional ℚ_[p] M ∧ ∀ i ∈ s, D i ≤ M by
    obtain ⟨M,hm,hM⟩ := h Finset.univ
    exact ⟨M,hm,fun i ↦ hM i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,inferInstance,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    letI := hf i
    refine ⟨D i ⊔ M,IntermediateField.finiteDimensional_sup _ _,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact le_sup_left
    exact le_sup_of_le_right (hM k hk)

def allPeriods (B : Cp.{0} p) (d : I →* G p) (a : I →* L) : Prop :=
  ∀ σ : L →ₐ[ℚ_[p]] A p, ∃ K : IntermediateField ℚ_[p] (A p),
    FiniteDimensional ℚ_[p] K ∧ ∃ x : B.C, x ≠ 0 ∧
      ∀ g, d g ∈ K.fixingSubgroup → emb B (σ (a g)) * operation B (d g) x = x

variable {d : I →* G p} {a : I →* L} [FiniteDimensional ℚ_[p] L]

theorem allPeriods.together (h : allPeriods B d a) :
    ∃ M : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] M ∧ L ≤ M ∧
      (∀ σ : L →ₐ[ℚ_[p]] A p, σ.fieldRange ≤ M) ∧
      ∃ x : (L →ₐ[ℚ_[p]] A p) → B.C, (∀ σ, x σ ≠ 0) ∧
      ∀ g, d g ∈ M.fixingSubgroup → ∀ σ : L →ₐ[ℚ_[p]] A p,
        emb B (σ (a g)) * operation B (d g) (x σ) = x σ := by
  choose K hK x hx he using h
  let D := fun σ : L →ₐ[ℚ_[p]] A p ↦ K σ ⊔ σ.fieldRange
  have hf (σ) : FiniteDimensional ℚ_[p] (D σ) := by
    letI : FiniteDimensional ℚ_[p] σ.fieldRange := σ.toLinearMap.finiteDimensional_range
    letI := hK σ
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨M,hm,hM⟩ := common_field D hf
  have hr (σ : L →ₐ[ℚ_[p]] A p) : σ.fieldRange ≤ M := le_trans le_sup_right (hM σ)
  refine ⟨M,hm,?_,hr,x,hx,fun g hg σ ↦ he σ g ?_⟩
  · exact fun z hz ↦ hr L.val (show z ∈ L.val.fieldRange from ⟨⟨z,hz⟩,rfl⟩)
  exact IntermediateField.fixingSubgroup_anti
    (show K σ ≤ M from le_trans le_sup_left (hM σ)) hg

end RationalSen
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.FiniteInertialImageFromAWeightZeroPeriod
section


/-! # Finite inertia image from weight zero at all embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

open RationalSen

namespace Visible
variable {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p} {δ : I →* F}
    (P : Visible B F₀ d δ 0)

include P in
theorem finite_image (h : Covers F₀ d) (H : criterion B) (hp : allPeriods B d P.a) :
    (Set.range δ).Finite := by
  obtain ⟨M,hm,hl,hr,x,hx,he⟩ := hp.together
  have ha (s : group M) : ∃ b : P.L, relation B x s b := by
    have hf := IntermediateField.fixingSubgroup_anti (P.contains.trans hl) s.property.2
    obtain ⟨g,hg⟩ := h.2 s.val hf s.property.1
    refine ⟨P.a g,fun σ ↦ ?_⟩
    rw [← hg]
    exact he g (hg.symm ▸ s.property.2) σ
  have hv := finite_values H hr hx ha
  have hf : (P.a '' {g | d g ∈ M.fixingSubgroup}).Finite := by
    refine hv.subset ?_
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨d g,h.1 g,hg⟩,he g hg⟩
  refine ((finite_from_fixing d P.a hf).image P.j).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨P.a g,Set.mem_range_self g,P.realizes _⟩

end Visible
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.UniquenessOfALabelledWeightOnOpenInertia
section



/-! # Uniqueness of a labelled weight from vanishing for nonzero Tate twists -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

theorem factor_sum (B : Cp.{0} p) (g : G p) (n m : ℤ) :
    factor B g (n+m) = factor B g n * factor B g m := by
  unfold factor
  rw [zpow_add,Units.val_mul,map_mul,map_mul]

theorem factor_difference (B : Cp.{0} p) (g : G p) (n m : ℤ) :
    factor B g (n-m) = factor B g n / factor B g m := by
  rw [sub_eq_add_neg,factor_sum,div_eq_mul_inv,
    eq_inv_of_mul_eq_one_left (factor_cancel B g m)]

def PeriodAt (B : Cp.{0} p) (L : IntermediateField ℚ_[p] (A p))
    (d : I →* G p) (a : I →* L) (n : ℤ) : Prop :=
  ∃ x : B.C, x ≠ 0 ∧ ∀ g, d g ∈ L.fixingSubgroup →
    emb B (a g).val * operation B (d g) x = factor B (d g) (-n) * x

variable {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p} {a : I →* L} {n m : ℤ}

theorem PeriodAt.unique [FiniteDimensional ℚ_[p] L] (ht : Vanishing B)
    (hc : Covers F₀ d) (hl : F₀ ≤ L) (hx : PeriodAt B L d a n) (hy : PeriodAt B L d a m) :
    n = m := by
  obtain ⟨x,hx,h⟩ := hx
  obtain ⟨y,hy,j⟩ := hy
  by_contra hn
  apply div_ne_zero hx hy
  refine ht L inferInstance (-n - -m) (by omega) (x/y) ?_
  intro s hs hi
  obtain ⟨g,rfl⟩ := hc.2 s ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    (fun z hz ↦ hs ⟨z,hl hz⟩)) hi
  have hf : d g ∈ L.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (fun z hz ↦ hs ⟨z,hz⟩)
  have hu := ((Group.isUnit g).map a).map L.val
  have he : emb B (a g).val ≠ 0 := (hu.map (emb B)).ne_zero
  change _ = factor B (d g) (-n - -m) * (x / y)
  rw [map_div₀,← mul_div_mul_left _ _ he,h g hf,j g hf,factor_difference,div_mul_div_comm]

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TwistingACompletedPeriodInFixedCoordinates
section


/-! # Computing the labelled Tate shift at a single coefficient embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

variable {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {a b : I →* L} {n m : ℤ} [Algebra ℚ_[p] F]

theorem PeriodAt.twist (h : PeriodAt B L d a n) (j : L →ₐ[ℚ_[p]] F)
    (hb : ∀ g, j (b g) = j (a g) * algebraMap ℚ_[p] F
      (algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)) : PeriodAt B L d b (n-1) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,fun g hg ↦ ?_⟩
  have e : b g = a g * algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val) := by
    apply (show Function.Injective j from j.injective)
    rw [map_mul,j.commutes,hb]
  have hz : emb B (b g).val = emb B (a g).val * factor B (d g) 1 := by
    unfold factor
    rw [zpow_one,e]
    exact map_mul _ _ _
  rw [hz,mul_right_comm,he g hg,show -(n-1) = -n + 1 by omega,factor_sum,mul_right_comm]

theorem PeriodAt.finite (h : PeriodAt B L d a 0) [FiniteDimensional ℚ_[p] L]
    (hl : F₀ ≤ L) (hc : Covers F₀ d) (H : RationalSen.criterion B)
    (ha : RationalSen.allPeriods B d a) (δ : I →* F)
    (j : L →ₐ[ℚ_[p]] F) (hj : ∀ g, j (a g) = δ g) :
    (Set.range δ).Finite := by
  obtain ⟨x,hx,he⟩ := h
  let P : Visible B F₀ d δ 0 := ⟨L,hl,j.toRingHom,a,hj,x,hx,he⟩
  exact P.finite_image hc H ha

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.CharactersWithLabelledHodgeTatePeriods
section



/-! # Rank one comparisons at each embedding of a finite coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}

structure Labels (F₀ : IntermediateField ℚ_[p] (A p)) (d : I →* G p)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R) (u₁ : I →* H)
    (ψ : H →* ℚ_[p]ˣ) (F : Type u) [Field F] [Algebra ℚ_[p] F] (m : ℕ) where
  [top : TopologicalSpace F]
  [hausdorff : T1Space F]
  recorded : (H →* F) → Prop
  weight : (H →* F) → Fin m → ℤ
  tate : ∀ δ, recorded δ → recorded (δ * scalarCyc F ψ)
  continuous : ∀ δ, recorded δ → Continuous (δ.comp u₁)
  comparison : ∀ δ, recorded δ → ∃ ω, HasPeriod S c (δ.comp u₁) ω
  labelled : ∀ i : Fin m,
    ∃ L : IntermediateField ℚ_[p] (A p), F₀ ≤ L ∧ FiniteDimensional ℚ_[p] L ∧
    ∃ j : L →ₐ[ℚ_[p]] F, ∀ δ, recorded δ → ∃ a : I →* L,
      (∀ g, j (a g) = δ (u₁ g)) ∧
      (∀ B : Cp.{0} p, PeriodAt B L d a (weight δ i)) ∧
      ((∀ k, weight δ k = 0) → ∀ B : Cp.{0} p, RationalSen.allPeriods B d a)

namespace Labels
variable (Z : Labels F₀ d S c u₁ ψ F m)

def level (δ : H →* F) (n : ℤ) := (Finset.univ.filter (fun i ↦ n ≤ Z.weight δ i)).card

theorem zero_weight {δ : H →* F} (h : Z.level δ 0 = m) (h' : Z.level δ 1 = 0)
    (i : Fin m) : Z.weight δ i = 0 := by
  have hl := Finset.card_filter_eq_iff.mp
    (h.trans (Finset.card_univ.trans (Fintype.card_fin m)).symm) i (Finset.mem_univ _)
  have hh := Finset.card_filter_eq_zero_iff.mp h' i (Finset.mem_univ _)
  omega

end Labels
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.FilteringTheTateTwistFromTheCompletedPeriods
section


/-! # The filtration shift from the individual completed periods -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}
namespace Labels
variable (Z : Labels F₀ d S c u₁ ψ F m)
    (hc : Covers F₀ d) (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)

include hc he

theorem shifted_weight (h : hyodo) (δ : H →* F) (hr : Z.recorded δ) (i : Fin m) :
    Z.weight (δ * scalarCyc F ψ) i = Z.weight δ i - 1 := by
  obtain ⟨L,hl,hL,j,hj⟩ := Z.labelled i
  obtain ⟨a,ha,pa,_⟩ := hj _ hr
  obtain ⟨b,hb,pb,_⟩ := hj _ (Z.tate δ hr)
  obtain ⟨B,hB⟩ := h p
  have hv := (hB.eigenvectors B).all.extend
  refine (pb B).unique hv hc hl ((pa B).twist j ?_)
  intro g
  rw [hb,MonoidHom.mul_apply,ha,← he]
  rfl

theorem shift (h : hyodo) (δ : H →* F) (hr : Z.recorded δ) (n : ℤ) :
    Z.level (δ * scalarCyc F ψ) n = Z.level δ (n+1) := by
  unfold level
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [Z.shifted_weight hc he h _ hr]
  omega

end Labels
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheWeightZeroCaseForTheActualCharacter
section


/-! # The weight zero conclusion from all labelled periods and the rational Sen criterion -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}
namespace Labels
variable (Z : Labels F₀ d S c u₁ ψ F m)
    (hc : Covers F₀ d) (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)

include hc in
theorem finite_zero (hs : senRational) (hm : 0 < m) (δ : H →* F) (hr : Z.recorded δ)
    (h : Z.level δ 0 = m) (h' : Z.level δ 1 = 0) :
    (Set.range (δ.comp u₁)).Finite := by
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨L,hl,hL,j,hj⟩ := Z.labelled i
  obtain ⟨a,ha,hp,hfull⟩ := hj δ hr
  obtain ⟨B,hB⟩ := hs p
  have h₀ := hp B
  rw [Z.zero_weight h h' i] at h₀
  exact h₀.finite hl hc hB (hfull (Z.zero_weight h h') B) _ j ha

def table (hc : Covers F₀ d)
    (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)
    (hs : senRational) (ht : hyodo) (hm : 0 < m) : Table S c u₁ ψ F m where
  top := Z.top
  hausdorff := Z.hausdorff
  recorded := Z.recorded
  level := Z.level
  tate := Z.tate
  shift := Z.shift hc he ht
  continuous := Z.continuous
  sen := Z.finite_zero hc hs hm
  comparison := Z.comparison

end Labels
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.LabelFieldsForTheCompletedPeriods
section


/-! # Fixed coefficient embeddings for completed periods -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}

structure LabelFields (F₀ : IntermediateField ℚ_[p] (A p))
    (F : Type u) [Field F] [Algebra ℚ_[p] F] (m : ℕ) where
  field : Fin m → IntermediateField ℚ_[p] (A p)
  contains : ∀ i, F₀ ≤ field i
  finite : ∀ i, FiniteDimensional ℚ_[p] (field i)
  embed : ∀ i, field i →ₐ[ℚ_[p]] F
  coeff : Subalgebra ℚ_[p] F
  conjugates : ∀ i (σ : field i →ₐ[ℚ_[p]] A p), ∃ j, ∀ z ∈ coeff,
    ∀ (x : field i) (y : field j), embed i x = z → embed j y = z → σ x = y.val

namespace LabelFields
variable (Z : LabelFields F₀ F m)

def At (d : I →* G p) (δ : I →* F) (i : Fin m) (n : ℤ) : Prop :=
  ∃ a : I →* Z.field i, (∀ g, Z.embed i (a g) = δ g) ∧
    ∀ B : Cp.{0} p, PeriodAt B (Z.field i) d a n

omit [TopologicalSpace I] in
theorem unique (ht : hyodo) (hc : Covers F₀ d) {δ : I →* F} {i : Fin m} {n k : ℤ}
    (h : Z.At d δ i n) (h' : Z.At d δ i k) : n = k := by
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨b,hb,pb⟩ := h'
  have e : a = b := MonoidHom.ext fun g ↦
    (Z.embed i).injective ((ha g).trans (hb g).symm)
  subst b
  obtain ⟨B,hB⟩ := ht p
  letI := Z.finite i
  exact (pa B).unique (hB.eigenvectors B).all.extend hc (Z.contains i) (pb B)

end LabelFields
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TensoringTheTwoPeriodsWithTheCyclotomicPeriod
section


/-! # Tensoring completed and semistable periods with the Tate period -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}
namespace LabelFields
variable (Z : LabelFields F₀ F m) {δ : H →* F} {i : Fin m} {n : ℤ}

omit [TopologicalSpace I] in
theorem twist (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)
    (h : Z.At d (δ.comp u₁) i n) :
    Z.At d ((δ * scalarCyc F ψ).comp u₁) i (n-1) := by
  obtain ⟨a,ha,pa⟩ := h
  let b := a * (algebraMap ℚ_[p] (Z.field i)).toMonoidHom.comp
    ((Units.coeHom _).comp (ψ.comp u₁))
  have hb (g : I) : Z.embed i (b g) = Z.embed i (a g) *
      algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val) := by
    rw [← he]
    change Z.embed i (a g * algebraMap ℚ_[p] (Z.field i) (ψ (u₁ g)).val) = _
    rw [map_mul,AlgHom.commutes]
  refine ⟨b,fun g ↦ ?_,fun B ↦ (pa B).twist _ hb⟩
  rw [hb,ha,← he]
  rfl

theorem tensor {ω : I →* F} (ht : TatePeriod S (fun g ↦ ψ (u₁ g)))
    (h : HasPeriod S c (δ.comp u₁) ω) :
    HasPeriod S c ((δ * scalarCyc F ψ).comp u₁) ω := by
  obtain ⟨hω,P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := ht.basis (κ:=(scalarCyc F ψ).comp u₁) c (fun _ ↦ rfl)
  have e := hP.product hQ
  rw [mul_one] at e
  exact ⟨hω,P*Q,e⟩

end LabelFields
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheCharactersAdmittingBothPeriods
section


/-! # Characters having both a semistable basis and completed periods -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}
namespace LabelFields
variable (Z : LabelFields F₀ F m) {δ : H →* F} {i : Fin m} {n : ℤ}

variable [TopologicalSpace F]

def Admits (d : I →* G p) (S : I → R →ₐ[ℚ_[p]] R)
    (c : I → R) (u₁ : I →* H) (δ : H →* F) : Prop :=
  Continuous (δ.comp u₁) ∧ (∃ ω, HasPeriod S c (δ.comp u₁) ω) ∧
    ∀ i, ∃ n, Z.At d (δ.comp u₁) i n

def weight (d : I →* G p) (δ : I →* F) (i : Fin m) : ℤ :=
  if h : ∃ n, Z.At d δ i n then h.choose else 0

theorem has (h : Z.Admits d S c u₁ δ) (i : Fin m) :
    Z.At d (δ.comp u₁) i (Z.weight d (δ.comp u₁) i) := by
  unfold weight
  rw [dif_pos (h.2.2 i)]
  exact (h.2.2 i).choose_spec

theorem closed [ContinuousMul F]
    (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)
    (hc : Continuous ((scalarCyc F ψ).comp u₁))
    (ht : TatePeriod S (fun g ↦ ψ (u₁ g))) (h : Z.Admits d S c u₁ δ) :
    Z.Admits d S c u₁ (δ * scalarCyc F ψ) := by
  refine ⟨h.1.mul hc,?_,fun i ↦ ⟨_,Z.twist he (Z.has h i)⟩⟩
  obtain ⟨ω,hω⟩ := h.2.1
  exact ⟨ω,tensor ht hω⟩

end LabelFields
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.ConjugatePeriodsFromTheLabelledCharacters
section


/-! # Realizing each conjugate of the character at one of the labels -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}
namespace LabelFields
variable (Z : LabelFields F₀ F m) {δ : H →* F} {i : Fin m} {n : ℤ}

variable [TopologicalSpace F]

theorem simultaneous (h : Z.Admits d S c u₁ δ)
    (hδ : ∀ g, δ (u₁ g) ∈ Z.coeff) (i : Fin m)
    (a : I →* Z.field i) (ha : ∀ g, Z.embed i (a g) = δ (u₁ g))
    (hzero : ∀ k, Z.weight d (δ.comp u₁) k = 0) (B : Cp.{0} p) :
    RationalSen.allPeriods B d a := by
  intro σ
  obtain ⟨j,hj⟩ := Z.conjugates i σ
  obtain ⟨b,hb,hp⟩ := Z.has h j
  have hv := hp B
  rw [hzero j] at hv
  obtain ⟨x,hx,he⟩ := hv
  refine ⟨Z.field j,Z.finite j,x,hx,fun g hg ↦ ?_⟩
  rw [hj _ (hδ g) (a g) (b g) (ha g) (hb g)]
  simpa only [factor,neg_zero,zpow_zero,Units.val_one,map_one,one_mul] using he g hg

end LabelFields
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheFiniteFieldsForAllCoefficientEmbeddings
section


/-! # The field of definition of each coefficient embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [Algebra ℚ_[p] F] [Algebra E F] [IsScalarTower ℚ_[p] E F] [IsAlgClosed F]
    {F₀ : IntermediateField ℚ_[p] (A p)} [FiniteDimensional ℚ_[p] F₀]
    {d : I →* G p} {n : ℤ}

namespace CoefficientLabels

def list (p : ℕ) [Fact p.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] :
    Fin (finrank ℚ_[p] E) ≃ (E →ₐ[ℚ_[p]] A p) :=
  (Fintype.equivFinOfCardEq (AlgHom.card ℚ_[p] E (A p))).symm

variable (F₀) (σ : E →ₐ[ℚ_[p]] A p)

abbrev field := F₀ ⊔ σ.fieldRange

theorem finite : FiniteDimensional ℚ_[p] (field F₀ σ) := by
  letI : FiniteDimensional ℚ_[p] σ.fieldRange := σ.toLinearMap.finiteDimensional_range
  exact IntermediateField.finiteDimensional_sup _ _

def value : E →ₐ[ℚ_[p]] field F₀ σ :=
  σ.codRestrict (field F₀ σ).toSubalgebra (fun x ↦
    (show σ.fieldRange ≤ field F₀ σ from le_sup_right) (show σ x ∈ σ.fieldRange from ⟨x,rfl⟩))

variable (F)

omit [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] F₀] in
theorem extend :
    ∃ j : field F₀ σ →ₐ[ℚ_[p]] F, ∀ x : E, j (value F₀ σ x) = algebraMap E F x := by
  letI := σ.toAlgebra
  letI : IsScalarTower ℚ_[p] E (A p) := IsScalarTower.of_algebraMap_eq
    fun x ↦ (σ.commutes x).symm
  letI : Algebra.IsAlgebraic E (A p) := Algebra.IsAlgebraic.tower_top (K:=ℚ_[p]) E
  let ρ : A p →ₐ[E] F := IsAlgClosed.lift
  exact ⟨(ρ.restrictScalars ℚ_[p]).comp (field F₀ σ).val, fun x ↦ ρ.commutes x⟩

end CoefficientLabels

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TransportOfAnIndividualLabelledPeriod
section


/-! # An individual labelled period in any model of the completed closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [Algebra ℚ_[p] F] [Algebra E F] [IsScalarTower ℚ_[p] E F] [IsAlgClosed F]
    {F₀ : IntermediateField ℚ_[p] (A p)} [FiniteDimensional ℚ_[p] F₀]
    {d : I →* G p} {n : ℤ}

theorem PeriodAt.change {a : I →* L} (hx : PeriodAt B L d a n)
    (C : Cp.{0} p) : PeriodAt C L d a n := by
  obtain ⟨x,hx,h⟩ := hx
  obtain ⟨f,hf,_,he⟩ := CompletionData.ring_change B C
  have h₀ (z : A p) : f (emb B z) = emb C z := he (ULift.up z)
  have hc (g : G p) (y : B.C) :
      f (operation B g y) = operation C g (f y) := by
    refine (dense B).induction_on y
      (isClosed_eq (hf.comp (action_cont B g)) ((action_cont C g).comp hf)) ?_
    intro z
    change f (action B g (emb B z)) = action C g (f (emb B z))
    rw [on_base,h₀,h₀,on_base]
  refine ⟨f x,(map_ne_zero_iff f f.injective).mpr hx,?_⟩
  intro g hg
  have e := congrArg f (h g hg)
  rw [map_mul,map_mul,h₀,hc,factor,h₀] at e
  exact e

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.ReadingTheWeightsAtTheCoefficientEmbeddings
section



/-! # The labelled periods and multiplicities at actual embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [Algebra ℚ_[p] F] [Algebra E F] [IsScalarTower ℚ_[p] E F] [IsAlgClosed F]
    {F₀ : IntermediateField ℚ_[p] (A p)} [FiniteDimensional ℚ_[p] F₀]
    {d : I →* G p} {n : ℤ}

namespace CoefficientLabels

variable (F E F₀) in
def labels : LabelFields F₀ F (finrank ℚ_[p] E) where
  field i := field F₀ (list p E i)
  contains _ := le_sup_left
  finite _ := finite _ _
  embed i := (extend F F₀ (list p E i)).choose
  coeff := (IsScalarTower.toAlgHom ℚ_[p] E F).range
  conjugates i σ := by
    let τ := σ.comp (value F₀ (list p E i))
    let j := (list p E).symm τ
    have hj : list p E j = τ := (list p E).apply_symm_apply τ
    refine ⟨j,?_⟩
    rintro _ ⟨a,rfl⟩ x y hx hy
    have ex : x = value F₀ (list p E i) a :=
      (extend F F₀ (list p E i)).choose.injective
        (hx.trans ((extend F F₀ (list p E i)).choose_spec a).symm)
    have ey : y = value F₀ (list p E j) a :=
      (extend F F₀ (list p E j)).choose.injective
        (hy.trans ((extend F F₀ (list p E j)).choose_spec a).symm)
    rw [ex,ey]
    exact (DFunLike.congr_fun hj a).symm

/-- A single period at the indicated coefficient embedding. -/
def has (F₀ : IntermediateField ℚ_[p] (A p)) (d : I →* G p) (δ : I →* E)
    (σ : E →ₐ[ℚ_[p]] A p) (n : ℤ) : Prop :=
  ∃ B : Cp.{0} p, ∃ x : B.C, x ≠ 0 ∧
    ∀ g, d g ∈ (field F₀ σ).fixingSubgroup →
      emb B (σ (δ g)) * operation B (d g) x = factor B (d g) (-n) * x

variable (F) in
theorem has.atLabel {δ : I →* E} {i : Fin (finrank ℚ_[p] E)}
    (h : has F₀ d δ (list p E i) n) :
    (labels F E F₀).At d ((algebraMap E F).toMonoidHom.comp δ) i n := by
  let σ := list p E i
  let a := (value F₀ σ).toMonoidHom.comp δ
  obtain ⟨B,hB⟩ := h
  have hx : PeriodAt B (field F₀ σ) d a n := hB
  exact ⟨a,fun g ↦ (extend F F₀ σ).choose_spec (δ g),fun C ↦ hx.change C⟩

theorem count (w : (E →ₐ[ℚ_[p]] A p) → ℤ) (k : ℤ) :
    (Finset.univ.filter (fun σ ↦ k ≤ w σ)).card =
      (Finset.univ.filter (fun i ↦ k ≤ (w ∘ list p E) i)).card := by
  symm
  refine Finset.card_bij' (fun i _ ↦ list p E i) (fun σ _ ↦ (list p E).symm σ) ?_ ?_
    (fun i _ ↦ (list p E).symm_apply_apply i) (fun σ _ ↦ (list p E).apply_symm_apply σ)
  · simp
  · simp

end CoefficientLabels

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end
