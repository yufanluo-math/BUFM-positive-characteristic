import CoreBatch00339
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import CoreBatch00257
import CoreBatch00327
import CoreBatch00270
import Mathlib.RingTheory.Norm.Transitivity


-- Positive.TameActionOnPairs
section



/-! # Finite permutation representations of the tame relation -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical

namespace Rectangle
variable {a m n q : ℕ}

abbrev Pair (a m : ℕ) := ZMod a × ZMod m

def shift (a m : ℕ) : Equiv.Perm (Pair a m) where
  toFun z := (z.1 + 1,z.2)
  invFun z := (z.1 - 1,z.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl

def step (u : (ZMod a)ˣ) (m : ℕ) : Equiv.Perm (Pair a m) where
  toFun z := (u.val * z.1,z.2 + 1)
  invFun z := ((u⁻¹).val * z.1,z.2 - 1)
  left_inv _ := Prod.ext (by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul]) (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext (by dsimp only; rw [← mul_assoc,Units.mul_inv,one_mul]) (sub_add_cancel _ _)

theorem shift_power (z : Pair a m) (n : ℕ) : (shift a m ^ n) z = (z.1 + n,z.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,Nat.cast_succ,← add_assoc]
    rfl

theorem step_power (u : (ZMod a)ˣ) (m n : ℕ) :
    (step u m ^ n) (0,0) = (0,(n : ZMod m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,Nat.cast_succ]
    exact Prod.ext (mul_zero _) rfl

theorem relation (h : q.Coprime a) (m : ℕ) :
    step (ZMod.unitOfCoprime q h) m * shift a m =
      shift a m ^ q * step (ZMod.unitOfCoprime q h) m := by
  apply Equiv.ext
  intro z
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,shift_power]
  apply Prod.ext
  · change (q : ZMod a) * (z.1+1) = q * z.1 + q
    rw [mul_add,mul_one]
  rfl

theorem read_word (u : (ZMod a)ˣ) (m : ℕ) (b : ℕ × ℕ) :
    word (step u m) (shift a m) b (0,0) = ((b.1 : ZMod a),(b.2 : ZMod m)) := by
  rw [word,Equiv.Perm.mul_apply,step_power,shift_power]
  exact Prod.ext (zero_add _) rfl

end Rectangle
end BUFM.Tame

end
end


-- Positive.TamePositiveWords
section



/-! # Density of positive tame words in the profinite tame quotient -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {σ τ : G} {q : ℕ}

theorem positive_words (h : σ * τ = τ^q * σ)
    (hd : Dense (Subgroup.closure ({σ,τ} : Set G) : Set G)) :
    DenseRange (word σ τ) := by
  let M : Submonoid G := {
    carrier := Set.range (word σ τ)
    one_mem' := ⟨(0,0),by simp [word]⟩
    mul_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨combine q a b, word_mul h a b⟩ }
  have hi : Submonoid.closure ({σ,τ} : Set G) ≤ M := by
    apply Submonoid.closure_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hs
    · exact ⟨(0,1),by simp [word]⟩
    have : x = τ := hs
    subst x
    exact ⟨(1,0),by simp [word]⟩
  exact Dense.mono hi (dense_submonoidClosure_iff_subgroupClosure.mpr hd)
end BUFM.Tame

end
end


-- Positive.CoordinatesFromTamePresentation
section




/-! # Finite residue coordinates from the presentation of the full tame quotient -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {σ τ : G} {p q : ℕ}

/-- The part of the profinite presentation tested on finite groups. -/
structure FullRelation (q : ℕ) (σ τ : G) : Prop where
  action : σ * τ = τ ^ q * σ
  generated : Dense (Subgroup.closure ({σ,τ} : Set G) : Set G)
  maps : ∀ (F : Type) [Group F] [Finite F] (x y : F), x*y = y^q*x →
    ∃ f : G →* F, IsLocallyConstant f ∧ f σ = x ∧ f τ = y

theorem FullRelation.coordinates (h : FullRelation q σ τ) (hp : q.Coprime p) (hpos : p ≠ 0) :
    Coordinates p q σ τ := by
  refine ⟨h.action,positive_words h.action h.generated,?_⟩
  intro n m hm
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero (p^n) := ⟨pow_ne_zero _ hpos⟩
  let F := Equiv.Perm (Rectangle.Pair (p^n) m)
  obtain ⟨f,hf,hs,ht⟩ := h.maps F _ _ (Rectangle.relation (hp.pow_right n) m)
  refine ⟨(fun z : F ↦ z (0,0)) ∘ f,hf.comp _,?_⟩
  intro a
  rw [Function.comp_apply,word,map_mul,map_pow,map_pow,hs,ht]
  exact Rectangle.read_word _ _ a
end BUFM.Tame

end
end


-- Positive.TheImageOfOneEigenspaceOfAFilteredSubspace
section


/-! # Projection of the filtered eigenspace onto one coefficient component -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

variable (hs : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (he : ∀ i e x, c i (T e x) = a i e • c i x)

variable (hj : Function.Injective (joint c))
    {U : Submodule L V} (hu : ∀ b, ∀ x ∈ U, T b x ∈ U)

def coord (i : I) := (LinearMap.proj i).comp (joint c)

include he hs hj hu in
theorem image (i : I) :
    (part T (a i) U).map (coord c i) = Submodule.span F (c i '' (U : Set V)) := by
  have hp := product_image c U a hs (fun b x hx ↦ ⟨_,hu b x hx,fun j ↦ he j b x⟩)
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : joint c x ∈ (U.baseChange F).map (joint c) := ⟨x,hx.1,rfl⟩
    rw [hp] at hx'
    exact Submodule.mem_pi.mp hx' i (Set.mem_univ i)
  intro hy
  let z : I → Fin n → F := fun j ↦ if i = j then y else 0
  have hz : z ∈ (U.baseChange F).map (joint c) := by
    rw [hp]
    apply Submodule.mem_pi.mpr
    intro j _
    by_cases h : i = j
    · subst j
      simpa only [z,if_true] using hy
    simp only [z,if_neg h,zero_mem]
  obtain ⟨x,hx,hx'⟩ := hz
  refine ⟨x,⟨hx,?_⟩,?_⟩
  · intro b
    apply hj
    ext1 j
    rw [coordinate T a c he,map_smul,hx',Pi.smul_apply]
    by_cases h : i = j
    · rw [h]
    simp only [z,if_neg h,smul_zero]
  change joint c x i = y
  rw [hx']
  exact if_pos rfl

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.DimensionOfAProjectedLevelBeforeKnowingItsWeights
section


/-! # Dimension of a projected filtration step before identifying its Hodge–Tate weights -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

variable (hs : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (he : ∀ i e x, c i (T e x) = a i e • c i x)

variable (hj : Function.Injective (joint c))
    {U : Submodule L V} (hu : ∀ b, ∀ x ∈ U, T b x ∈ U)

include he hs hj hu in
theorem dimension (i : I) :
    finrank F (Submodule.span F (c i '' (U : Set V))) =
      finrank F (part T (a i) U) := by
  let X := part T (a i) U
  have hi : Function.Injective ((coord c i).comp X.subtype) := by
    intro x y hxy
    apply Subtype.ext
    apply hj
    funext j
    by_cases h : i = j
    · subst j
      exact hxy
    rw [off_component T a c hs he x.prop.2 h,off_component T a c hs he y.prop.2 h]
  have h := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  rw [← image T a c hs he hj hu i]
  exact h

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.ProjectionsOfASemilinearModuleWithoutRegularity
section



/-! # Coefficient projections of a semilinear module before any regularity assertion -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F] [Normal k F]
    {n : ℕ} (P : Source k F n)

def component (i : P.Label × P.H) : (P.L ⊗[P.K] P.V) →ₗ[P.L] (Fin n → F) where
  toFun z := onEntries (twist F P.H i) (P.project i.1.out (P.descent i.2 z))
  map_add' x y := by simp only [map_add]
  map_smul' l z := by
    have hh : P.embedL i.1.out (P.γ i.2 l) =
        (twist F P.H i).symm (algebraMap P.L F l) :=
      (change_label P.H (algebraMap P.L P.E)
      (fun x ↦ (IsScalarTower.algebraMap_apply P.L P.E F x).symm) P.γ P.restricts i l).symm
    rw [P.scaling,hh]
    ext j
    change twist F P.H i ((twist F P.H i).symm (algebraMap P.L F l) * _) =
      l • twist F P.H i _
    rw [map_mul,RingEquiv.apply_symm_apply,Algebra.smul_def]

def scalarAt (i : P.Label × P.H) (b : P.E) := twist F P.H i (algebraMap P.E F b)

def coefficientOp (b : P.E) := (P.act b).baseChange P.L

theorem component_smul (i : P.Label × P.H) (b : P.E) (z : P.L ⊗[P.K] P.V) :
    P.component i (P.coefficientOp b z) = P.scalarAt i b • P.component i z := by
  simp only [component,coefficientOp,LinearMap.coe_mk,AddHom.coe_mk,P.coefficient]
  ext j
  exact map_mul (twist F P.H i) (algebraMap P.E F b) _

theorem component_level (i : P.Label × P.H) (j : ℕ) :
    Submodule.span F (P.component i '' (P.fil j : Set (P.L ⊗[P.K] P.V))) =
      (P.level i.1 j).map (onEntries (twist F P.H i)).toLinearMap := by
  have h : P.descent i.2 '' (P.fil j : Set (P.L ⊗[P.K] P.V)) =
      (P.fil j : Set (P.L ⊗[P.K] P.V)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (P.preserve i.2 j y).mpr hy
    intro hx
    obtain ⟨y,rfl⟩ := (P.descent i.2).surjective x
    exact ⟨y,(P.preserve i.2 j y).mp hx,rfl⟩
  rw [level,Submodule.map_span]
  conv_rhs => rw [← h,Set.image_image,Set.image_image]
  rfl

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.AllComponentsFromOneSpanningWeilProjection
section


/-! # Spanning on every component from the chosen projection of the Weil module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F] [Normal k F]
    {n : ℕ} (P : Source k F n)

def spans := Submodule.span F (Set.range P.read) = ⊤

theorem spans.component (h : P.spans) (i : P.Label × P.H) :
    Submodule.span F (Set.range (P.component i)) = ⊤ := by
  let e := onEntries (ι:=Fin n) (twist F P.H i)
  have ht : (Submodule.span F (Set.range P.read)).map e.toLinearMap = ⊤ := by
    rw [show Submodule.span F (Set.range P.read) = ⊤ from h,Submodule.map_top,LinearEquiv.range]
  rw [Submodule.map_span] at ht
  apply top_unique
  rw [← ht]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨z,hz⟩ := P.φ.surjective.iterate (P.height i.1.out) x
  obtain ⟨y,hy⟩ := (P.descent i.2).surjective (1 ⊗ₜ[P.K] z)
  refine ⟨y,?_⟩
  change e (P.project i.1.out (P.descent i.2 y)) = e (P.read x)
  rw [hy,P.project_tensor,hz,map_one,one_smul]

theorem spans.injective (h : P.spans) :
    Function.Injective (joint P.component) := by
  apply Grading.injective P.coefficientOp P.scalarAt P.component
    (separate F P.H) P.component_smul _ (spans.component P h)
  rw [finrank_baseChange,P.dim]
  exact congrArg (· * n) (count P.H).symm

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.TheIntrinsicHodgeFiltrationAtACoefficientEmbedding
section


/-! # Identifying the projected filtration with the intrinsic coefficient eigenspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F] [Normal k F]
    {n : ℕ} (P : Source k F n)

def stepAt (τ : P.E →ₐ[k] F) (j : ℕ) :=
  Grading.part P.coefficientOp (fun e ↦ τ e) (P.fil j)

def embeddingAt (i : P.Label × P.H) : P.E →ₐ[k] F :=
  ((enumerate P.H i).liftNormal F).symm.toAlgHom.comp (IsScalarTower.toAlgHom k P.E F)

theorem embeddingAt_apply (i : P.Label × P.H) (x : P.E) :
    P.embeddingAt i x = P.scalarAt i x := rfl

theorem level_dimension (h : P.spans) (i : P.Label × P.H) (j : ℕ) :
    finrank F (P.level i.1 j) = finrank F (P.stepAt (P.embeddingAt i) j) := by
  have hr := Grading.dimension P.coefficientOp P.scalarAt P.component
    (separate F P.H) P.component_smul (spans.injective P h) (P.stable j) i
  rw [P.component_level] at hr
  let e := onEntries (ι:=Fin n) (twist F P.H i)
  exact (semi_rank (twist F P.H i) (Submodule.equivMapOfInjective e.toLinearMap
    e.injective (P.level i.1 j))).symm.trans hr

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.SuccessiveHodgeQuotientsBeforeProjection
section


/-! # Successive quotients on the intrinsic coefficient eigenspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F] [Normal k F]
    {n : ℕ} (P : Source k F n)

def quotientDegree {W : Type u} [AddCommMonoid W] [Module F W] (U D : Submodule F W) : ℕ :=
  letI := Module.addCommMonoidToAddCommGroup F (M:=W)
  finrank F (U ⧸ D.comap U.subtype)

theorem quotientDegree_add {W : Type u} [AddCommMonoid W] [Module F W]
    [Module.Finite F W] (U D : Submodule F W) (h : D ≤ U) :
    quotientDegree U D + finrank F D = finrank F U := by
  letI := Module.addCommMonoidToAddCommGroup F (M:=W)
  have he := Submodule.finrank_quotient_add_finrank (D.comap U.subtype)
  rw [← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_eq_right.mpr h] at he
  exact he

def gradedRank (τ : P.E →ₐ[k] F) (j : ℕ) :=
  quotientDegree (P.stepAt τ j) (P.stepAt τ (j+1))

omit [Normal k F] in
theorem stepAt_anti (τ : P.E →ₐ[k] F) : Antitone (P.stepAt τ) := by
  intro i j hij
  apply inf_le_inf _ le_rfl
  exact Submodule.span_mono (Set.image_mono (P.mono hij))

omit [Normal k F] in
theorem stepAt_degree (τ : P.E →ₐ[k] F) (j : ℕ) :
    P.gradedRank τ j + finrank F (P.stepAt τ (j+1)) =
      finrank F (P.stepAt τ j) :=
  quotientDegree_add (P.stepAt τ j) (P.stepAt τ (j+1)) (P.stepAt_anti τ (Nat.le_succ j))

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.FullFlagsFromTheSuccessiveHodgeQuotients
section



/-! # Full flags from the successive Hodge quotients on the coefficient eigenspaces -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F] [Normal k F]
    {n : ℕ} (P : Source k F n)

open BUFM.Periods.LocalComparison

theorem consecutive (n j : ℕ) :
    DeRhamData.counts (fun i : Fin n ↦ (i.val : ℤ)) j = if j < n then 1 else 0 := by
  unfold DeRhamData.counts
  by_cases h : j < n
  · rw [Finset.sum_eq_single_of_mem (⟨j,h⟩ : Fin n) (Finset.mem_univ _),if_pos h,if_pos rfl]
    intro k _ hk
    exact if_neg (fun e ↦ hk (Fin.ext (Int.ofNat_inj.mp e)))
  rw [if_neg h]
  apply Finset.sum_eq_zero
  intro k _
  exact if_neg (fun e ↦ h ((Int.ofNat_inj.mp e : k.val = j) ▸ k.isLt))

theorem decreasing (d : ℕ → ℕ) (h₀ : d 0 ≤ n)
    (he : ∀ j, (if j < n then 1 else 0) + d (j+1) = d j) :
    ∀ j, d j = n-j := by
  have h (j : ℕ) : d j + min j n = d 0 := by
    induction j with
    | zero => simp
    | succ j ih => have := he j; split at this <;> omega
  intro j
  have := h n
  have := h j
  omega

theorem regular_of_graded (h : P.spans)
    (hw : ∀ (τ : P.E →ₐ[k] F) (j : ℕ),
      P.gradedRank τ j = DeRhamData.counts (fun i : Fin n ↦ (i.val : ℤ)) j) :
    P.regular := by
  intro s
  refine decreasing (fun j ↦ finrank F (P.level s j)) ?_ ?_
  · simpa only [finrank_pi,Fintype.card_fin] using (P.level s 0).finrank_le
  intro j
  have hw' := P.stepAt_degree (P.embeddingAt (s,1)) j
  rw [hw,consecutive,← P.level_dimension h,← P.level_dimension h] at hw'
  exact hw'

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.TheUnprojectedWeakAdmissibilityCondition
section



/-! # Weak admissibility without a choice of flags on the projected factors -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (P : Source k F n)

open Finset Jacquet
variable {q : ℕ} (ν : Slope F q)

def stableUnderFrobenius (U : Submodule P.K P.V) :=
  ∀ x ∈ U, P.φ x ∈ U

theorem power_stable {U : Submodule P.K P.V} (h : P.stableUnderFrobenius U)
    (x : P.V) (hx : x ∈ U) : P.linearPower x ∈ U := by
  have hu (m : ℕ) : P.φ^[m] x ∈ U := by
    induction m with
    | zero => exact hx
    | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hu _

def degreeN (U : Submodule P.K P.V) (h : P.stableUnderFrobenius U) : ℚ :=
  P.f * ν.val (algebraMap P.K F
    (LinearMap.det (P.linearPower.restrict (P.power_stable h)))) / (↑(P.f * P.k) : ℚ)

def quotientRank {L W : Type u} [Field L] [AddCommGroup W] [Module L W]
    (A : Submodule L W) (fil : ℕ → Submodule L W) (i : ℕ) : ℕ :=
  finrank L ((A ⊓ fil i : Submodule L W) ⧸
    (A ⊓ fil (i+1) : Submodule L W).submoduleOf (A ⊓ fil i))

def degreeH (U : Submodule P.K P.V) : ℚ :=
  ∑ i ∈ range n, (i : ℚ) * (quotientRank (U.baseChange P.L) P.fil i : ℚ)

def weak (U : Submodule P.K P.V) : Prop :=
  ∃ h : P.stableUnderFrobenius U, (∀ x ∈ U, P.monodromy x ∈ U) ∧
    P.degreeH U = P.degreeN ν U h ∧
    ∀ C ≤ U, ∀ hc : P.stableUnderFrobenius C, (∀ x ∈ C, P.monodromy x ∈ C) →
      P.degreeH C ≤ P.degreeN ν C hc

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.RationalFrobeniusOnAnArbitraryStableSubspace
section



/-! # Frobenius acting linearly over the rational field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

abbrev overBase : Module ℚ_[p] P.V :=
  Module.compHom P.V (algebraMap ℚ_[p] P.K)

attribute [local instance] overBase

theorem tower_base : IsScalarTower ℚ_[p] P.K P.V :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

attribute [local instance] tower_base

def rationalFrob (h : P.stableUnderFrobenius U) : U →ₗ[ℚ_[p]] U where
  toFun x := ⟨P.φ x.val,h _ x.property⟩
  map_add' x y := Subtype.ext (map_add P.φ x.val y.val)
  map_smul' a x := by
    apply Subtype.ext
    change P.φ ((algebraMap ℚ_[p] P.K a) • x.val) =
      (algebraMap ℚ_[p] P.K a) • P.φ x.val
    rw [P.semi,P.σ.commutes]

theorem rational_iterate (h : P.stableUnderFrobenius U) (m : ℕ) (x : U) :
    ((P.rationalFrob U h ^ m) x).val = P.φ^[m] x.val := by
  rw [Module.End.pow_apply]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (⇑P.φ),← ih]
    rfl

theorem rational_linear_power (h : P.stableUnderFrobenius U) :
    P.rationalFrob U h ^ (P.f * P.k) =
      (P.linearPower.restrict (P.power_stable h)).restrictScalars ℚ_[p] := by
  ext x
  exact P.rational_iterate U h _ x

theorem det_norm (h : P.stableUnderFrobenius U) :
    Algebra.norm ℚ_[p] (LinearMap.det (P.linearPower.restrict (P.power_stable h))) =
      (LinearMap.det (P.rationalFrob U h)) ^ (P.f * P.k) := by
  rw [← LinearMap.det_restrictScalars,← P.rational_linear_power U h,map_pow]

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.EliminatingUnwantedComponentsOfANonzeroPeriod
section


/-! # Eliminating unwanted coefficient components without losing a nonzero period -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

variable (hs : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (he : ∀ i e x, c i (T e x) = a i e • c i x)

variable (hj : Function.Injective (joint c))
    {U : Submodule L V} (hu : ∀ b, ∀ x ∈ U, T b x ∈ U)

variable {W : Type v} [AddCommGroup W] [Module F W]
    (i : I) (f : (F ⊗[L] V) →ₗ[F] W)
    (hf : ∀ b, ∀ x ∈ U.baseChange F, f ((T b).baseChange F x) = a i b • f x)

include hu in
theorem extended_stable (b : E) (x : F ⊗[L] V) (hx : x ∈ U.baseChange F) :
    (T b).baseChange F x ∈ U.baseChange F := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    rw [TensorProduct.mk_apply,LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (hu b y hy)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul b x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [Fintype I] in
include hs he hu hf in
theorem erase_others {x : F ⊗[L] V} (hx : x ∈ U.baseChange F) (hn : f x ≠ 0)
    (s : Finset I) (hi : i ∉ s) :
    ∃ y ∈ U.baseChange F, f y ≠ 0 ∧ ∀ j ∈ s, joint c y j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,hn,by simp⟩
  | @insert j s _ ih =>
    rw [mem_insert,not_or] at hi
    obtain ⟨e,hb⟩ := hs i j hi.1
    obtain ⟨y,hy,hf',hy'⟩ := ih hi.2
    refine ⟨_,(U.baseChange F).sub_mem (extended_stable T hu e y hy)
      ((U.baseChange F).smul_mem (a j e) hy),?_,?_⟩
    · rw [map_sub,hf e y hy,map_smul,← sub_smul]
      exact smul_ne_zero (sub_ne_zero.mpr hb) hf'
    intro k hk
    rw [map_sub,Pi.sub_apply,coordinate T a c he,map_smul,Pi.smul_apply]
    rcases mem_insert.mp hk with rfl|hk
    · exact sub_self _
    simp [hy' k hk]

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.StrictDecreaseWitnessedByAHomogeneousPeriod
section


/-! # A single nonzero homogeneous period forces a strict decrease on its component -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

variable (hs : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (he : ∀ i e x, c i (T e x) = a i e • c i x)

variable (hj : Function.Injective (joint c))
    {U : Submodule L V} (hu : ∀ b, ∀ x ∈ U, T b x ∈ U)

variable {W : Type v} [AddCommGroup W] [Module F W]
    (i : I) (f : (F ⊗[L] V) →ₗ[F] W)
    (hf : ∀ b, ∀ x ∈ U.baseChange F, f ((T b).baseChange F x) = a i b • f x)

include hs he hj hu hf in
theorem on_eigen {x : F ⊗[L] V} (hx : x ∈ U.baseChange F) (hn : f x ≠ 0) :
    ∃ y ∈ part T (a i) U, f y ≠ 0 := by
  obtain ⟨y,hy,hy',hz⟩ := erase_others T a c hs he hu i f hf hx hn (univ.erase i) (by simp)
  refine ⟨y,⟨hy,?_⟩,hy'⟩
  intro b
  apply hj
  funext j
  rw [coordinate T a c he,map_smul,Pi.smul_apply]
  by_cases h : j = i
  · rw [h]
  rw [hz j (mem_erase.mpr ⟨h,mem_univ _⟩),smul_zero,smul_zero]

include hs he hj hu hf in
theorem strict {U' : Submodule L V} (h : U' ≤ U)
    (h₀ : ∀ x ∈ U'.baseChange F, f x = 0)
    (hn : ∃ x ∈ U.baseChange F, f x ≠ 0) :
    part T (a i) U' < part T (a i) U := by
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨y,hy,hy'⟩ := on_eigen T a c hs he hj hu i f hf hx hx'
  refine lt_iff_le_not_le.mpr ⟨inf_le_inf (Submodule.span_mono (Submodule.map_mono h)) le_rfl,?_⟩
  intro hl
  exact hy' (h₀ y (hl hy).1)

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.ExtendingTheDetectionOfAPeriodToTheCoefficientClosure
section


/-! # Detection of the strict decrease before extension of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

variable (hs : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (he : ∀ i e x, c i (T e x) = a i e • c i x)

variable (hj : Function.Injective (joint c))
    {U : Submodule L V} (hu : ∀ b, ∀ x ∈ U, T b x ∈ U)

variable {W : Type v} [AddCommGroup W] [Module F W]
    [Module L W] [IsScalarTower L F W]
    (i : I) (f : V →ₗ[L] W)
    (hf : ∀ b, ∀ x ∈ U, f (T b x) = a i b • f x)

include hf in
omit [Fintype I] in
theorem eigen_lift (b : E) (x : F ⊗[L] V) (hx : x ∈ U.baseChange F) :
    f.liftBaseChange F ((T b).baseChange F x) = a i b • f.liftBaseChange F x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    rw [TensorProduct.mk_apply,LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul,hf b y hy,one_smul,one_smul]
  | zero => rw [map_zero,map_zero,smul_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | smul r x _ hx => rw [map_smul,map_smul,hx,map_smul,smul_comm]

include hs he hj hu hf in
theorem strict_of_period {U' : Submodule L V} (h : U' ≤ U)
    (h₀ : ∀ x ∈ U', f x = 0) (hn : ∃ x ∈ U, f x ≠ 0) :
    part T (a i) U' < part T (a i) U := by
  apply strict T a c hs he hj hu i (f.liftBaseChange F) (eigen_lift T a i f hf) h
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,hy,rfl⟩ := hx
      rw [TensorProduct.mk_apply,LinearMap.liftBaseChange_tmul,h₀ y hy,smul_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | smul r x _ hx => rw [map_smul,hx,smul_zero]
  obtain ⟨x,hx,hx'⟩ := hn
  refine ⟨_,Submodule.tmul_mem_baseChange_of_mem (1:F) hx,?_⟩
  rw [LinearMap.liftBaseChange_tmul,one_smul]
  exact hx'

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.AFullFiltrationForcedByStrictDecreases
section



/-! # Full flags forced by one strict decrease at every expected level -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F] [Normal k F]
    {n : ℕ} (P : Source k F n)

theorem stair (d : ℕ → ℕ) (h₀ : d 0 ≤ n) (ha : Antitone d)
    (hs : ∀ j, j < n → d (j+1) < d j) (i : ℕ) : d i = n-i := by
  have h (j r : ℕ) (hjr : j+r ≤ n) : d (j+r) + r ≤ d j := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h₁ := ih (by omega)
      have h₂ := hs (j+r) (by omega)
      rw [← Nat.add_assoc j r 1]
      omega
  by_cases hi : i ≤ n
  · have h₁ := h 0 i (by omega)
    have h₂ := h i (n-i) (by omega)
    rw [Nat.zero_add] at h₁
    omega
  have h₁ := h 0 n (by omega)
  rw [Nat.zero_add] at h₁
  have h₂ := ha (show n ≤ i by omega)
  omega

theorem step_count {W : Type u} [AddCommMonoid W] [Module F W] [Module.Finite F W]
    (X : ℕ → Submodule F W) (h₀ : finrank F (X 0) ≤ n) (hm : Antitone X)
    (h : ∀ j, j < n → X (j+1) < X j) (i : ℕ) : finrank F (X i) = n-i := by
  letI := Module.addCommMonoidToAddCommGroup F (M:=W)
  exact stair (fun j ↦ finrank F (X j)) h₀
    (fun _ _ h' ↦ Submodule.finrank_mono (hm h'))
    (fun k hk ↦ Submodule.finrank_lt_finrank_of_lt (h k hk)) i

theorem regular_of_strict (h : P.spans)
    (hw : ∀ (i : P.Label × P.H) (j : ℕ), j < n →
      P.stepAt (P.embeddingAt i) (j+1) < P.stepAt (P.embeddingAt i) j) : P.regular := by
  intro s
  let i : P.Label × P.H := (s,1)
  let e := P.embeddingAt i
  have h₀ : finrank F (P.stepAt e 0) ≤ n := by
    rw [show e = P.embeddingAt i from rfl,← P.level_dimension h]
    simpa only [finrank_pi,Fintype.card_fin] using (P.level i.1 0).finrank_le
  intro j
  exact (P.level_dimension h i j).trans (step_count (P.stepAt e) h₀
    (P.stepAt_anti e) (hw i) j)

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end
