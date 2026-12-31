import CoreBatch00244
import CoreBatch00253
import BUFM.DiagonalGroup
import Positive.IntegralEigenvalue
import BUFM.OrderedPrefix
import Mathlib.RingTheory.Valuation.ValuationSubring
import CoreBatch00108
import CoreBatch00109
import CoreBatch00203
import Positive.VisibleOrdinary
import CoreBatch00118


-- Positive.ActionOnConjugateBasis
section


/-! # The matrix on the conjugate factors in the induced product basis -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {F I V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype I] {τ : I → F ≃+* F} {d : ℕ}
set_option maxHeartbeats 2700000


namespace Factors
variable (D : Factors F I V W τ) (b : Basis (Fin d) F W)
open scoped Classical

theorem component (i j : I) (a : Fin d) :
    D.e (D.frame b (a,j)) i = if i = j then b a else 0 := by
  apply b.equivFun.injective
  funext k
  apply (τ i).injective
  rw [← D.entry,Basis.equivFun_self]
  · by_cases h : i = j
    · subst j
      rw [if_pos rfl,Basis.equivFun_self]
      simp
    · rw [if_neg h,map_zero,Pi.zero_apply,map_zero]
      simp [Ne.symm h]

theorem matrix (t : Module.End F V) (f : Module.End F W) (k : ℕ)
    (act : ∀ x i, D.e (t x) i = (f^k) (D.e x i)) :
    LinearMap.toMatrix (D.frame b) (D.frame b) t = conjugate_blocks τ f b k := by
  ext ⟨a,i⟩ ⟨a',i'⟩
  rw [LinearMap.toMatrix_apply,conjugate_blocks,Matrix.blockDiagonal_apply]
  change (D.frame b).equivFun (t (D.frame b (a',i'))) (a,i) =
    if i = i' then τ i (((LinearMap.toMatrix b b f)^k) a a') else 0
  rw [D.entry,act,D.component]
  split
  · rw [LinearMap.toMatrix_pow,LinearMap.toMatrix_apply]
    rfl
  · rw [map_zero,map_zero,Pi.zero_apply,map_zero]

end Factors

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.FrobeniusOnExtendedParts
section



/-! # Restricting the linear Frobenius identity on the full isocrystal -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Jacquet
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {A : Submodule K V} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000


/-- The coordinates of one power of Frobenius on the full period module.
The subspaces, their dimensions and their determinants play no part in
this specification. -/
structure Splits (ν : Slope F q) (I : Type u)
    (t : V →ₗ[K] V) (Φ : Matrix (Fin n) (Fin n) F) (k : ℕ) where
  τ : I → F ≃+* F
  isometric : ∀ i x, ν.val (τ i x) = ν.val x
  c : (F ⊗[K] V) ≃ₗ[F] I → Fin n → F
  action : ∀ x i, onEntries (τ i).symm (c (t.baseChange F x) i) =
    (Matrix.toLin' Φ ^ k) (onEntries (τ i).symm (c x i))

omit [Fintype I] in
theorem restrict_extension (F : Type u) [Field F] [Algebra K F]
    (h : ∀ x ∈ A, t x ∈ A) (x : F ⊗[K] A) :
    A.subtype.baseChange F ((t.restrict h).baseChange F x) =
      t.baseChange F (A.subtype.baseChange F x) := by
  have e : A.subtype.comp (t.restrict h) = t.comp A.subtype := rfl
  exact DFunLike.congr_fun (show (A.subtype.baseChange F).comp ((t.restrict h).baseChange F) =
    (t.baseChange F).comp (A.subtype.baseChange F) from by
      rw [← LinearMap.baseChange_comp,← LinearMap.baseChange_comp,e]) x

theorem apply_restriction (h : ClosedFor Φ U) (k : ℕ) (x : U) :
    ((restriction h ^ k) x).val = (Matrix.toLin' Φ ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact congrArg (Matrix.toLin' Φ) ih

namespace Splits
variable (Y : Splits ν I t Φ k)

def corresponds (A : Submodule K V) (U : Submodule F (Fin n → F)) :=
  (A.baseChange F).map Y.c.toLinearMap = transported Y.τ (fun _ ↦ U)

omit [Fintype I] in
theorem on_part (h : Y.corresponds A U) (ha : ∀ x ∈ A, t x ∈ A)
    (hu : ClosedFor Φ U) (x : F ⊗[K] A) (i : I) :
    (coordinates h).e ((t.restrict ha).baseChange F x) i =
      (restriction hu ^ k) ((coordinates h).e x i) := by
  apply Subtype.ext
  rw [apply_restriction,coordinates_apply,coordinates_apply,restrict_extension F ha,Y.action]

end Splits

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RestrictedFrobeniusBlocks
section


/-! # Obtaining the conjugate blocks on every relevant subobject -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Jacquet
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {A : Submodule K V} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000


namespace Splits
variable (Y : Splits ν I t Φ k)

def blocks (h : Y.corresponds A U) (ha : ∀ x ∈ A, t x ∈ A) (hu : ClosedFor Φ U) :
    Blocks ν I k (t.restrict ha) (restriction hu) where
  τ := Y.τ
  isometric := Y.isometric
  d := finrank F U
  b := Module.finBasis F U
  c := (coordinates h).frame (Module.finBasis F U)
  split := (coordinates h).matrix _ _ _ k (Y.on_part h ha hu)

theorem computes [FiniteDimensional K V] [Nonempty I] (h : Y.corresponds A U)
    (ha : ∀ x ∈ A, t x ∈ A) (hu : ClosedFor Φ U)
    (hm : k ≠ 0) (hi : Function.Injective (t.restrict ha)) :
    ν.val (algebraMap K F (LinearMap.det (t.restrict ha))) =
      Fintype.card I * (k * ν.val (LinearMap.det (restriction hu))) := by
  let b := Y.blocks h ha hu
  rw [b.det,val_conjugates ν b.τ b.isometric (b.nonzero hm hi)]

end Splits

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OrderUnderExtension
section


/-! # Order reflection under extension of the coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Jacquet
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {A : Submodule K V} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000


theorem reflect_order [FiniteDimensional K V] {P : Submodule K V}
    (h : A.baseChange F ≤ P.baseChange F) : A ≤ P := by
  have he : finrank K (A ⊔ P : Submodule K V) = finrank K P := by
    rw [← scalar_dim F (A ⊔ P),scalar_join F,sup_eq_right.mpr h,scalar_dim]
  have hj : P = A ⊔ P := Submodule.eq_of_le_of_finrank_le le_sup_right he.le
  exact sup_eq_right.mp hj.symm

namespace Splits
variable (Y : Splits ν I t Φ k) [FiniteDimensional K V]
    {P : Submodule K V} {W : Submodule F (Fin n → F)}

omit [Fintype I] in
theorem included (ha : Y.corresponds A U) (hp : Y.corresponds P W) (h : U ≤ W) : A ≤ P := by
  apply reflect_order (F := F)
  apply (Submodule.map_le_map_iff_of_injective (f := Y.c.toLinearMap) Y.c.injective _ _).mp
  rw [show (A.baseChange F).map Y.c.toLinearMap = _ from ha,
    show (P.baseChange F).map Y.c.toLinearMap = _ from hp]
  exact Submodule.pi_mono fun _ _ ↦ Submodule.map_mono h

omit [Fintype I] [FiniteDimensional K V] in
theorem all : Y.corresponds ⊤ ⊤ := by
  unfold corresponds
  rw [Submodule.baseChange_top,Submodule.map_top,
    LinearMap.range_eq_top.mpr (show Function.Surjective Y.c.toLinearMap from Y.c.surjective)]
  symm
  apply top_unique
  intro x _ i _
  exact ⟨(onEntries (Y.τ i)).symm (x i),trivial,(onEntries (Y.τ i)).apply_symm_apply _⟩

omit [Fintype I] in
theorem full (ha : Y.corresponds A ⊤) : A = ⊤ := top_unique (Y.included Y.all ha le_rfl)

end Splits

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SubspaceOnOneFactor
section


/-! # Recovering the subspace on one coefficient factor -/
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

namespace Identify
omit [Fintype I]
variable {C : Submodule K V} (Y : Splits ν I t Φ k)

theorem recover (h : Y.corresponds C U) (i : I) :
    Submodule.span F ((fun z ↦ onEntries (Y.τ i).symm (Y.c (1 ⊗ₜ[K] z) i)) ''
      (C : Set V)) = U := by
  have pair :
      ((C.baseChange F).map Y.c.toLinearMap).map (LinearMap.proj i) =
        U.map (onEntries (Y.τ i)).toLinearMap := by
    unfold Splits.corresponds at h
    rw [h]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx i (Set.mem_univ _)
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨fun j ↦ onEntries (Y.τ j) v,fun j _ ↦ ⟨v,hv,rfl⟩,rfl⟩
  apply Submodule.map_injective_of_injective (f:=(onEntries (Y.τ i)).toLinearMap)
    (onEntries (Y.τ i)).injective
  rw [← pair]
  conv_rhs =>
    rw [← Submodule.span_eq C,Submodule.baseChange_span,Submodule.map_span,Submodule.map_span,
      Set.image_image,Set.image_image]
  rw [Submodule.map_span,Set.image_image]
  apply congrArg (Submodule.span F)
  apply congrArg (fun f : V → Fin n → F ↦ f '' (C : Set V))
  funext z j
  exact RingEquiv.apply_symm_apply _ _

end Identify
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ReduceBasis
section


/-! # Reduction of the finite weight basis -/
noncomputable section
namespace BUFM.Diagonal
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {α : Type u} {d m : ℕ}

def reductionMap (α : Type u) (h : d ∣ m) : GroupOf α m →* GroupOf α d where
  toFun x i := AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod d)).toAddMonoidHom (x i)
  map_one' := by funext i; exact map_one _
  map_mul' x y := by funext i; exact map_mul _ _ _

theorem reduce_basis [DecidableEq α] (h : d ∣ m) (i : α) :
    reductionMap α h (generator m i) = generator d i := by
  funext j
  change Multiplicative.ofAdd (ZMod.castHom h (ZMod d) (if j = i then 1 else 0)) = _
  unfold generator
  by_cases he : j = i
  · rw [if_pos he,if_pos he,map_one]
  rw [if_neg he,if_neg he,map_zero]

end BUFM.Diagonal

end
end


-- Positive.FreeDiagonal
section


/-! # Extension of bounded-exponent maps from the distinguished generators -/
noncomputable section
namespace BUFM.Diagonal
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {ι C : Type u} {J : Type v} [Fintype ι] [DecidableEq ι] [CommGroup C]
    {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem power_rem {x : C} (h : x ^ m = 1) (l : ℕ) : x ^ (l % m) = x ^ l := by
  calc
    _ = x^(l % m + m * (l / m)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

variable (x : ι → C) (hx : ∀ i, x i ^ m = 1)

def fromBasis : GroupOf ι m →* C where
  toFun d := ∏ i, x i ^ (d i).toAdd.val
  map_one' := by
    change (∏ i, x i ^ (0 : ZMod m).val) = 1
    simp
  map_mul' d e := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change x i ^ ((d i).toAdd + (e i).toAdd).val = _
    rw [ZMod.val_add,power_rem (hx i),pow_add]

theorem fromBasis_at (i : ι) : fromBasis x hx (generator m i) = x i := by
  change (∏ j, x j ^ (if j = i then (1 : ZMod m) else 0).val) = x i
  rw [Finset.prod_eq_single i]
  · rw [if_pos rfl,ZMod.val_one_eq_one_mod,power_rem (hx i),pow_one]
  · intro j _ hj
    rw [if_neg hj,ZMod.val_zero,pow_zero]
  simp

theorem prescribe_at {f : J → ι} (h : Function.Injective f)
    (hc : ∀ c : C, c^m = 1) (y : J → C) :
    ∃ φ : GroupOf ι m →* C, ∀ j, φ (generator m (f j)) = y j := by
  let x := Function.extend f y (fun _ ↦ 1)
  refine ⟨fromBasis x (fun _ ↦ hc _),fun j ↦ ?_⟩
  rw [fromBasis_at]
  exact h.extend_apply _ _ _

end BUFM.Diagonal

end
end


-- Positive.NewtonMultiplicity
section


/-! # Cancelling the common Frobenius power and coefficient multiplicity -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]
open Jacquet
open scoped Classical
variable [Algebra K F] [FiniteDimensional K V] {I S J : Type u} [Fintype I] [Fintype S]
    [Fintype J] {q k : ℕ} {ν : Slope F q}


/-- Here ν assigns value one to the base residue cardinality. The
linear operator t is the k-th power of relative Frobenius on the
underlying isocrystal. -/
def number (ν : Slope F q) (J : Type u) [Fintype J] (k : ℕ) (t : V →ₗ[K] V) : ℚ :=
  ν.val (algebraMap K F (LinearMap.det t)) / ((Fintype.card J : ℚ) * k)

theorem normalized [Nonempty S] [Nonempty J] {t : V →ₗ[K] V}
    {f : W →ₗ[F] W} (D : Blocks ν (S × J) k t f) (hk : k ≠ 0) (ht : Function.Injective t) :
    number ν J k t = (Fintype.card S : ℚ) * ν.val (LinearMap.det f) := by
  have hj : (Fintype.card J : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  rw [number,D.det,val_conjugates ν D.τ D.isometric (D.nonzero hk ht),
    Fintype.card_prod,Nat.cast_mul,div_eq_iff (mul_ne_zero hj hk')]
  ring

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.IntegralSlope
section




/-! # Ordinary eigenvalues have valuation zero in the period normalization -/
noncomputable section
namespace BUFM.Jacquet.Slope
open Polynomial Control.Adeles
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {O F : Type u} [CommRing O] [Field F] [Algebra O F]
    {q : ℕ} {ν : Slope F q} {x : F}

def AboveRing (O : Type u) [CommRing O] [Algebra O F] (ν : Slope F q) : Prop :=
  ∃ V : ValuationSubring F, (∀ t, algebraMap O F t ∈ V) ∧
    ∀ y : F, y ≠ 0 → y ∈ V → 0 ≤ ν.val y

theorem integral_bound (V : ValuationSubring F) (h : ∀ t, algebraMap O F t ∈ V)
    (hx : IsIntegral O x) : x ∈ V := by
  obtain ⟨f,hm,hx⟩ := hx
  rw [hm.as_sum,eval₂_add,eval₂_pow,eval₂_X,eval₂_finset_sum,
    add_eq_zero_iff_eq_neg] at hx
  let v := V.valuation
  rw [← V.valuation_le_one_iff]
  by_contra! ht
  change 1 < v x at ht
  have hlt : v (x^f.natDegree) > v (-(∑ i ∈ Finset.range f.natDegree,
      eval₂ (algebraMap O F) x (C (f.coeff i) * X^i))) := by
    rw [v.map_neg,v.map_pow]
    apply v.map_sum_lt' (pow_pos (zero_lt_one.trans ht) _)
    intro i hi
    rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,v.map_mul,v.map_pow]
    have hu : v (algebraMap O F (f.coeff i)) ≤ 1 := (V.valuation_le_one_iff _).2 (h _)
    have hle := mul_le_mul_of_nonneg_right hu (show 0 ≤ v x ^ i from zero_le')
    rw [one_mul] at hle
    exact lt_of_le_of_lt hle
      (pow_lt_pow_right₀ ht (Finset.mem_range.mp hi))
  exact hlt.ne (congrArg v hx.symm)

theorem unit_of_integral (h : AboveRing O ν) (hx : IntegralUnit O x) : ν.unit x := by
  obtain ⟨V,hV,he⟩ := h
  have h₁ := he _ hx.1 (integral_bound V hV hx.2.1)
  have h₂ := he _ (inv_ne_zero hx.1) (integral_bound V hV hx.2.2)
  have h₃ := ν.product _ _ hx.1 (inv_ne_zero hx.1)
  rw [mul_inv_cancel₀ hx.1,ν.trivial] at h₃
  exact ⟨hx.1,by linarith⟩

end BUFM.Jacquet.Slope

end
end


-- Positive.JacquetSpace
section




/-! # Separating the torus eigenspace from the local filtered parameter -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods
open Module Finset Jacquet Matrix Ordinary Pattern
universe u
variable {F ι G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G]
    {I : Type u} [Group I] {σ : I →* G} {R : G →* Matrix ι ι F}
    {n p : ℕ} {θ : Fin n → I → F} {ε : I → F} {ξ : G → F}


open Control.Adeles
variable {O : Type u} [CommRing O] [Algebra O F] {q : ℕ} {w : F} {U : ℕ → F}

/-- The data for the Weil parameter of an ordered Jacquet character,
in a basis diagonalizing Frobenius semisimplification. -/
structure FilteredParameter (R : G →* Matrix ι ι F) (σ : I →* G)
    (θ : Fin n → I → F) (ε : I → F) (ν : Slope F q) (a : ℕ → F) where
  M : Matrix (Fin n) (Fin n) F
  Φ : Matrix (Fin n) (Fin n) F
  comm : Φ * diag n a = diag n a * Φ
  nil : IsNilpotent (Φ - diag n a)
  monodromy : M * Φ = (q : F) • (Φ * M)
  S : Type u
  [embeddings : Fintype S]
  [hasEmbedding : Nonempty S]
  B : S → Filtration F n
  L : Lines G I F
  period : Φ = diag n a → Comparison B M ν a θ R L
  rankOne : RankOne σ ε L


attribute [instance] FilteredParameter.embeddings FilteredParameter.hasEmbedding

structure JacquetSpace (F : Type u) [Field F] where
  J : Type u
  [group : Group J]
  W : Type u
  [addW : AddCommGroup W]
  [modW : Module F W]
  V : Type u
  [addV : AddCommGroup V]
  [modV : Module F V]
  r : J →* Module.End F W
  proj : W →ₗ[F] V
  N : Subgroup J
  H : Subgroup J
  s : ℕ → J

attribute [instance] JacquetSpace.group JacquetSpace.addW JacquetSpace.modW
  JacquetSpace.addV JacquetSpace.modV

def JacquetSpace.Torus (D : JacquetSpace F) (n : ℕ) (w : F) (v : D.W) (ψ : ℕ → F) : Prop :=
  D.proj v ≠ 0 ∧ (∀ j < n, ψ j ≠ 0) ∧ ∀ j, 0 < j → j ≤ n →
    D.proj (D.r (D.s j) v) = ((w^(j*(n-j)))⁻¹ * ∏ i ∈ range j, ψ i) • D.proj v

end BUFM.Periods

end
end


-- Positive.MatchFromTorus
section


/-! # The local order from a simultaneous eigenvector and its torus support -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods
open Module Finset Jacquet Matrix Ordinary Pattern
universe u
variable {F ι G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G]
    {I : Type u} [Group I] {σ : I →* G} {R : G →* Matrix ι ι F}
    {n p : ℕ} {θ : Fin n → I → F} {ε : I → F} {ξ : G → F}


open Control.Adeles
variable {O : Type u} [CommRing O] [Algebra O F] {q : ℕ} {w : F} {U : ℕ → F}

namespace JacquetSpace
variable (D : JacquetSpace F) {v : D.W} [CharZero F]

theorem torus (h : PositiveSystem q n D.N D.H D.r v D.proj U D.s)
    (hv : v ≠ 0) (hu : ∀ i ≤ n, U i ≠ 0) (he : w^2 = (q : F)) (hw : w ≠ 0) :
    D.Torus n w v (recovered n w U) := by
  refine ⟨(h.joint hv hu he hw).nonvanishing,recovered_nonzero hw hu,?_⟩
  intro j hj hn
  obtain ⟨_,I,f,R,hc,hs⟩ := h.step j hj hn
  rw [positive_torus h.coinv hs,hc,Nat.cast_pow,recovered_scale he hw h.empty hu hn]

theorem match_of_torus (h : PositiveSystem q n D.N D.H D.r v D.proj U D.s)
    (hv : v ≠ 0) (hu : ∀ i, 0 < i → i ≤ n → IntegralUnit O (U i))
    {ν : Slope F q} (hO : ν.AboveRing O) (he : w^2 = (q : F))
    (hc : ∀ ψ, D.Torus n w v ψ → Split n ν (fun i ↦ w^(n-1) * ψ i) →
      Nonempty (FilteredParameter R σ θ ε ν (fun i ↦ w^(n-1) * ψ i))) :
    Nonempty (Matched R σ θ ε) := by
  have hw : w ≠ 0 := by
    intro h
    exact ν.residue (by rw [← he,h,pow_two,zero_mul])
  have hν (i : ℕ) (hi : i ≤ n) : ν.unit (U i) := by
    rcases i with _|i
    · rw [h.empty]
      exact ⟨one_ne_zero,ν.trivial⟩
    exact Slope.unit_of_integral hO (hu _ (Nat.succ_pos _) hi)
  have hn := fun i hi ↦ (hν i hi).1
  have heq := (h.joint hv hn he hw).prefixes ν.residue
    (a:=fun i ↦ w^(n-1) * recovered n w U i) (fun _ _ ↦ rfl)
  have hs : Split n ν (fun i ↦ w^(n-1) * recovered n w U i) :=
    fun _ hi ↦ ν.ordered heq hν hi
  obtain ⟨P⟩ := hc _ (D.torus h hv hn he hw) hs
  exact ⟨{ q := q
           ν := ν
           J := D.J
           W := D.W
           V := D.V
           r := D.r
           v := v
           proj := D.proj
           w := w
           N := D.N
           H := D.H
           U := U
           ψ := recovered n w U
           joint := h.joint hv hn he hw
           a := fun i ↦ w^(n-1) * recovered n w U i
           twist := fun _ _ ↦ rfl
           ordinary := hν
           M := P.M
           Φ := P.Φ
           comm := P.comm
           nil := P.nil
           monodromy := P.monodromy
           S := P.S
           B := P.B
           L := P.L
           period := P.period
           rankOne := P.rankOne }⟩

end JacquetSpace

end BUFM.Periods

end
end


-- Positive.OrdinarySummand
section



/-! # Local and global data for a single ordinary summand of the full space -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}

/-- The coefficient map and the Galois representation are only needed
for a summand which actually has an ordinary vector. -/
structure OrdinarySummand (D : GoodLabels I O) (φ : I → G)
    (C : Coweights p j l (J × ι) O) (t₀ : W → Module.End O (Y → O))
    (V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)) (α : I → E → ℕ → K)
    (P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop)
    (At : J → G → G → Prop) (i : E) where
  w : Full ιw Ω O p a →+* K
  r : G →* Matrix ι ι K
  scalar : ∀ x, w (algebraMap O (Full ιw Ω O p a) x) = algebraMap O K x
  weight : ∀ (g : Factors ιw Ω p a) f, V₀ i (shift g f) = w (MonoidAlgebra.of O _ g) • V₀ i f
  monomial : ∀ g, ∃ M : Matrix (T i) (T i) K, ∀ x, V₀ i (t₀ g x) = M *ᵥ V₀ i x
  units : ∀ g : GroupOf (J × ι) (p^(2*j)), ∃ M : Matrix (T i) (T i) K,
    ∀ x, V₀ i (shift g x) = M *ᵥ V₀ i x
  satake : ∀ z, Spherical.Parameter (D.q z) (r (φ z)) (α z i) (algebraMap O K (D.u z).val)
  row : P w r
  localAt : ∀ z g v, At z g v →
    LocalOnFull C t₀ V₀ (fun _ ↦ r) i z g v

end Cover
end BUFM.Control

end
end


-- Positive.TowerFromVisible
section


/-! # Obtaining the tower from constituents with nonzero ordinary projection -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}

theorem Tower.from_visible
    (B₀ : Hyperspecial A Q L Z) (R : Cover A₁ (Factors ιw Ω p a) L₀ L)
    (top : Formulas R₀ QY H) (first : Formulas R₀ base H₄)
    (qx : QX.Compatible QY Q.π) (ql : QL.Compatible QX B₀.fibres.π)
    (q₀ : QL₀.Compatible QL R.π)
    (ex : Effective R₀ QX) (el : Effective R₀ QL) (e₀ : Effective R₀ QL₀)
    (ep : R₀.Normalized QY (Factors ιw Ω p a))
    (eq : R₀.Normalized QY (GroupOf (J × ι) (p^(2*j))))
    (d : Lowering R₀ base QL₀)
    (hd : ∀ x, (∀ i, V₀ i x = 0) → x = 0)
    (ht : ∀ z i k x, V₀ i (H.T z k x) = α z i k • V₀ i x)
    (hv : ∀ i, Lives H D V₀ i → Nonempty (OrdinarySummand D φ C t₀ V₀ α P At i)) :
    Tower p j a ιw Ω H₄ D φ P At := by
  let U₁ := {i // Lives H D V₀ i}
  let s : ∀ i : U₁, OrdinarySummand D φ C t₀ V₀ α P At i.val :=
    fun i ↦ (hv i.val i.prop).some
  let V₂ : ∀ i : U₁, (Y → O) →ₗ[O] (T i.val → K) := fun i ↦ V₀ i.val
  let pieces : Pieces (J := J) H D φ t₀ j (fun i ↦ (s i).w)
      (T := fun i ↦ T i.val) V₂ (fun i ↦ (s i).r) :=
    { α := fun z i ↦ α z i.val
      scalar := fun i ↦ (s i).scalar
      weight := fun i ↦ (s i).weight
      visible := fun i ↦ i.prop
      detects := by
        intro x hx hx'
        apply hd
        intro i
        by_contra hi
        exact hi (hx' ⟨i,x,by rwa [hx]⟩)
      monomial := fun g i ↦ (s i).monomial g
      units := fun g i ↦ (s i).units g
      good := fun z i ↦ ht z i.val
      satake := fun z i ↦ (s i).satake z }
  exact Tower.from_formulas B₀ R top first qx ql q₀ ex el e₀ ep eq d pieces
    (fun i ↦ (s i).row) (fun z i ↦ (s i).localAt z)

end Cover
end BUFM.Control

end
end


-- Positive.TowerFromOrdinary
section


/-! # It suffices to attach parameters to actual simultaneous ordinary vectors -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}

theorem Tower.from_ordinary [IsAlgClosed K]
    (B₀ : Hyperspecial A Q L Z) (R : Cover A₁ (Factors ιw Ω p a) L₀ L)
    (top : Formulas R₀ QY H) (first : Formulas R₀ base H₄)
    (qx : QX.Compatible QY Q.π) (ql : QL.Compatible QX B₀.fibres.π)
    (q₀ : QL₀.Compatible QL R.π)
    (ex : Effective R₀ QX) (el : Effective R₀ QL) (e₀ : Effective R₀ QL₀)
    (ep : R₀.Normalized QY (Factors ιw Ω p a))
    (eq : R₀.Normalized QY (GroupOf (J × ι) (p^(2*j))))
    (d : Lowering R₀ base QL₀)
    (hd : ∀ x, (∀ i, V₀ i x = 0) → x = 0)
    (ht : ∀ z i k x, V₀ i (H.T z k x) = α z i k • V₀ i x)
    {J₀ : Type u} {U₀ : J₀ → Module.End O (Y → O)}
    (hu : FactorsOf H U₀) {B : ∀ i, J₀ → Module.End K (T i → K)}
    (hb : ∀ i k x, B i k (V₀ i x) = V₀ i (U₀ k x))
    (ho : ∀ i, ∀ v ∈ Submodule.span K (Set.range (V₀ i)), v ≠ 0 →
      (∀ k, ∃ c : K, B i k v = c • v ∧ IntegralUnit O c) →
      Nonempty (OrdinarySummand D φ C t₀ V₀ α P At i)) :
    Tower p j a ιw Ω H₄ D φ P At := by
  apply Tower.from_visible B₀ R top first qx ql q₀ ex el e₀ ep eq d hd ht
  intro i hi
  obtain ⟨v,hv,hn,he⟩ := hi.ordinary hu (hb i)
  apply ho i v _ hn he
  apply Submodule.span_mono _ hv
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

end Cover
end BUFM.Control

end
end


-- Positive.CharacterFromUnits
section


/-! # Extending from the units and one uniformizer on a Jacquet eigenline -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module Control
universe u v w
set_option maxHeartbeats 1200000

namespace Torus
variable {G E W K : Type u} [Group G] [Field E] [AddCommGroup W] [Module E W]
    [Group K] {H : Subgroup G} {r : G →* Module.End E W}
    {s t : G} {v : W} {a b : E} {g : K →* G}

variable {ϖ : K} (d : Discrete K ϖ)
def Discrete.hom (d : Discrete K ϖ) : K →* Multiplicative ℤ :=
  MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (d.order x)) (fun x y ↦ congrArg _ (d.mul x y))

theorem Discrete.pow (z : ℤ) : d.order (ϖ ^ z) = z := by
  change (d.hom (ϖ ^ z)).toAdd = z
  rw [map_zpow]
  change (Multiplicative.ofAdd (d.order ϖ) ^ z).toAdd = z
  simp [d.uniformizer]

theorem Discrete.decompose (x : K) :
    ∃ y : K, d.order y = 0 ∧ ∃ z : ℤ, x = ϖ^z * y := by
  refine ⟨ϖ^(-d.order x)*x,?_,d.order x,?_⟩
  · rw [d.mul,d.pow,neg_add_cancel]
  rw [zpow_neg,mul_inv_cancel_left]

theorem Discrete.character (hv : image r H v ≠ 0)
    (hn : ∀ x, g x ∈ H.normalizer)
    (hu : ∀ x, d.order x = 0 → ∃ c, Eigen r H v (g x) c)
    (he : ∃ c, Eigen r H v (g ϖ) c) :
    ∃ χ : K →* E, ∀ x, Eigen r H v (g x) (χ x) := by
  have k (x) (h : ∃ c, Eigen r H v (g x) c) : g x ∈ lines r H v := by
    obtain ⟨c,hc⟩ := h
    exact ⟨hn x,c,hc,hc.ne (hn x) hv⟩
  apply of_lines hv
  intro x
  obtain ⟨y,hy,z,rfl⟩ := d.decompose x
  rw [map_mul,map_zpow]
  exact (lines r H v).mul_mem ((lines r H v).zpow_mem (k _ he) z) (k _ (hu y hy))

end Torus
end BUFM.Jacquet

end
end
