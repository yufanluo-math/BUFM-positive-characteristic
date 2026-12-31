import CoreBatch10406
import CoreBatch10390
import CoreBatch10424
import CoreBatch10324
import CoreBatch00270
import CoreBatch10383
import CoreBatch00498
import CoreBatch00492
import CoreBatch10327
import CoreBatch00257
import CoreBatch00388
import CoreBatch10377
import CoreBatch10419
import CoreBatch10393


-- Positive.TheCanonicalPeriodSymbolOnTheAssociatedGraded
section



/-! # The residue map on the associated graded after extension of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D} (Q : Leading k l Λ B)
    [FiniteDimensional k W] {n : ℤ} {x : D ⊗[k] W}

variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))

variable [Module L (B ⊗[k] W)] [IsScalarTower L B (B ⊗[k] W)]

theorem Leading.kills (n : ℤ) :
    (f (n+1)).submoduleOf (f n) ≤ LinearMap.ker (Q.onFiltration hd n) := by
  intro y hy
  exact Q.next (n:=n) (symbol_step Q hd (show y.val ∈ f (n+1) from hy))

include hd in
theorem Leading.exists_graded :
    ∃ g : ∀ n, B ⊗[L] GradedSpace.degree f n →ₗ[B] (B ⊗[k] W), ∀ n (y : f n),
      g n ((1:B) ⊗ₜ[L] GradedSpace.projection f n y) = symbol (Q.τ n) (d (push l y.val)) :=
  descend (B:=B) f (Q.onFiltration hd) (Q.kills hd)

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.PropertiesOfTheComparisonInducedOnAllGradedQuotients
section




/-! # Naturality, coefficients and spanning on all graded quotients -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D} (Q : Leading k l Λ B)
    [FiniteDimensional k W] {n : ℤ} {x : D ⊗[k] W}

variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))

variable (hform : ∀ z, d (push i z) = push j (e z))
    {F : ∀ a, B ⊗[L] GradedSpace.degree f a →ₗ[B] (B ⊗[k] W)}
    (rep : ∀ a (y : f a), F a ((1:B) ⊗ₜ[L] GradedSpace.projection f a y) =
      symbol (Q.τ a) (d (push l y.val)))

include Q hd rep in
theorem generate :
    Submodule.span B (⋃ n, Set.range (F n)) = ⊤ := by
  apply Q.full hd
  intro a y hy
  rw [← rep a ⟨y,hy⟩]
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨a,_,rfl⟩)

omit [FiniteDimensional k W] in
include hform Q rep in
theorem respect (h : Matched e C U) (a : ℤ) (y : f a) (hy : y.val ∈ C.baseChange L) :
    F a ((1:B) ⊗ₜ[L] GradedSpace.projection f a y) ∈ U.baseChange B := by
  rw [rep]
  exact symbol_of_match _ hform h hy

omit [FiniteDimensional k W] in
include hform Q rep in
theorem coefficient (A : V →ₗ[K] V) (b : W →ₗ[k] W)
    (hb : ∀ x, operate (AlgHom.id k R) b (value e x) = value e (A x))
    (a : ℤ) (y z : f a) (hz : z.val = A.baseChange L y.val) :
    F a ((1:B) ⊗ₜ[L] GradedSpace.projection f a z) =
      b.baseChange B (F a ((1:B) ⊗ₜ[L] GradedSpace.projection f a y)) := by
  rw [rep,hz,rep,symbol_linear _ A b hform hb]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTwoEndsOfAFiltrationFromSpanningAndVanishing
section


/-! # The two end terms determined by a spanning graded comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (ht : ∀ j, n ≤ j → ∀ x ∈ A j, f j x = 0)

include ha hn ht in
theorem endpoints [FiniteDimensional C Z] (hd : finrank C Z = finrank L V)
    (hs : space C A f ⊤ = ⊤) : A 0 = ⊤ ∧ A n = ⊥ := by
  let B : ℕ → Submodule L V := fun i ↦ if i = 0 then ⊤ else if i ≤ n then A (i-1) else ⊥
  let g : ℕ → V →ₗ[L] Z := fun i ↦ if i = 0 then 0 else f (i-1)
  have hb (j) : B (j+1) = if j < n then A j else ⊥ := by
    simp only [B,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.succ_le_iff]
  have hg (j) : g (j+1) = f j := by simp [g]
  have h₀ : B 0 = ⊤ := by simp [B]
  have hend : B (n+1) = ⊥ := by rw [hb,if_neg (lt_irrefl n)]
  have h₁ : Antitone B := by
    apply antitone_nat_of_succ_le
    intro j
    cases j with
    | zero => rw [h₀];exact le_top
    | succ i =>
      rw [hb,hb]
      by_cases hi : i+1 < n
      · rw [if_pos hi,if_pos (by omega : i < n)]
        exact ha (Nat.le_succ _)
      rw [if_neg hi]
      exact bot_le
  have h₂ : ∀ j, ∀ x ∈ B (j+1), g j x = 0 := by
    rintro (_|j) x hx
    · simp [g]
    rw [hb] at hx
    rw [hg]
    split at hx
    · exact hn _ _ hx
    rw [Submodule.mem_bot] at hx
    rw [hx,map_zero]
  have h₃ : ∀ j, ∀ x ∈ A n ⊓ B j, g j x = 0 := by
    rintro (_|j) x hx
    · simp [g]
    rw [hg]
    by_cases hj : j < n
    · exact hn _ _ (ha hj hx.1)
    exact ht _ (le_of_not_gt hj) x (hx.2 |> fun h ↦ by
      rw [hb,if_neg hj] at h
      exact (bot_le : (⊥ : Submodule L V) ≤ A j) h)
  have full : space C B g (A 0) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    by_cases hj : j < n
    · apply Submodule.subset_span
      exact Set.mem_iUnion.mpr ⟨j+1,y,⟨ha (Nat.zero_le _) hy.2,
        by rw [hb,if_pos hj];exact hy.2⟩,by rw [hg]⟩
    rw [ht _ (le_of_not_gt hj) _ hy.2]
    exact Submodule.zero_mem _
  have he := upper (C:=C) h₁ h₂ h₃ (ha (Nat.zero_le _)) h₀ hend
  rw [full,finrank_top,hd] at he
  have hh := (A 0).finrank_le
  exact ⟨Submodule.eq_top_of_finrank_eq (by omega),Submodule.finrank_eq_zero.mp (by omega)⟩

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.PowersOfRestrictedSemilinearMaps
section



/-! # A single semilinear iterate on a common invariant subspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3450000
set_option synthInstance.maxHeartbeats 450000
variable {K V F : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] {n d q f : ℕ} {ν : Slope F q}

namespace Coefficient.Source
variable {R : Type v} [Field R] [Algebra R F]
    {P : Source R F n} {C : Submodule P.K P.V}

def onStable (h : P.stableUnderFrobenius C) : Module.End P.K C :=
  P.linearPower.restrict (P.power_stable h)

theorem onStable_inj (h : P.stableUnderFrobenius C) :
    Function.Injective (onStable h) := by
  intro a b he
  exact Subtype.ext ((P.φ.injective.iterate (P.f * P.k)) (congrArg Subtype.val he))

theorem onStable_power (h : P.stableUnderFrobenius C) (m : ℕ) (x : C) :
    ((onStable h ^ m) x).val = P.φ^[P.f * P.k * m] x.val := by
  have he : Function.Semiconj (Subtype.val : C → P.V) (onStable h) P.φ^[P.f * P.k] :=
    fun _ ↦ rfl
  rw [Module.End.pow_apply,Function.iterate_mul]
  exact he.iterate_right m x

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.NewtonDegreesDoNotDependOnTheChoiceOfGeometricLift
section


/-! # Newton degrees on all subspaces are independent of the order of the lift -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 460000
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


variable {Ψ : Matrix (Fin n) (Fin n) F}

open Coefficient.Source
omit [Normal ℚ_[p] F] in
theorem lift_degree (P : Coefficient.Source ℚ_[p] F n) (i : P.H)
    (hi : i.val.restrictNormal P.K = 1)
    {C : Submodule P.K P.V} (h : P.stableUnderFrobenius C) :
    (chooseLift P i hi).degreeN ν C h = P.degreeN ν C h := by
  let Q := chooseLift P i hi
  refine Newton.compare (ν:=ν) (f:=P.f) (n:=Q.k) (d:=P.k)
    (T:=onStable (P:=Q) (C:=C) h) (U:=onStable (P:=P) h)
    (onStable_inj _) (onStable_inj _) Q.pos P.pos P.residue.ne' ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (onStable_power (P:=Q) (C:=C) h P.k x).trans (Eq.trans ?_
    (onStable_power (P:=P) h Q.k x).symm)
  change P.φ^[P.f * Q.k * P.k] x.val = P.φ^[P.f * P.k * Q.k] x.val
  rw [mul_right_comm]

omit [Normal ℚ_[p] F] in
theorem lift_weak (P : Coefficient.Source ℚ_[p] F n) (i : P.H)
    (hi : i.val.restrictNormal P.K = 1) (C : Submodule P.K P.V) :
    (chooseLift P i hi).weak ν C ↔ P.weak ν C := by
  unfold Coefficient.Source.weak
  simp only [lift_degree]
  rfl

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheMatrixOfASemilinearActionAfterRationalBaseChange
section


/-! # Semilinear coordinates in the scalar extension of a rational basis -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison


namespace RationalFrame
variable {m n : ℕ} (b : Basis (Fin m) k W)

theorem operate_at (σ : R →ₐ[k] R) (f : W →ₗ[k] W)
    (x : R ⊗[k] W) (i : Fin m) :
    (b.baseChange R).repr (operate σ f x) i =
      ∑ j, algebraMap k R (LinearMap.toMatrix b b f i j) *
        σ ((b.baseChange R).repr x j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,Finsupp.add_apply,hx,hy,mul_add,Finset.sum_add_distrib]
  | tmul a w =>
    rw [operate_tmul,Basis.baseChange_repr_tmul,Algebra.smul_def]
    have he : b.repr (f w) i =
        ∑ j, LinearMap.toMatrix b b f i j * b.repr w j :=
      congrFun (LinearMap.toMatrix_mulVec_repr b b f w).symm i
    rw [he,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Basis.baseChange_repr_tmul,Algebra.smul_def,map_mul,map_mul,
      σ.commutes,mul_assoc]

end RationalFrame
end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheInvertibleMatrixOfTheRationalPeriodComparison
section


/-! # The comparison isomorphism in two base-changed bases -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison


namespace RationalFrame
variable {m n : ℕ} (b : Basis (Fin m) k W)

variable (d : Basis (Fin m) K V) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

def matrix : GL (Fin m) R where
  val := LinearMap.toMatrix (d.baseChange R) (b.baseChange R) e.toLinearMap
  inv := LinearMap.toMatrix (b.baseChange R) (d.baseChange R) e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp,LinearEquiv.comp_coe]
    simp
  inv_val := by
    rw [← LinearMap.toMatrix_comp,LinearEquiv.comp_coe]
    simp

theorem matrix_entry (i j : Fin m) :
    (matrix b d e).val i j = (b.baseChange R).repr (value e (d j)) i := by
  change LinearMap.toMatrix _ _ e.toLinearMap i j = _
  rw [LinearMap.toMatrix_apply,Basis.baseChange_apply]
  rfl

end RationalFrame
end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.RationalInvariantColumnsFromTheComparisonIsomorphism
section



/-! # Locally invariant columns in the rational period matrix -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison


namespace RationalFrame
variable {m n : ℕ} (b : Basis (Fin m) k W)

variable (d : Basis (Fin m) K V) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

theorem fixed (σ : R →ₐ[k] R) (f : W →ₗ[k] W)
    (h : ∀ x, operate σ f (value e x) = value e x) :
    LocalComparison.PeriodEquation.comparison (algebraMap k R) σ.toRingHom
      (LinearMap.toMatrix b b f) 1 (matrix b d e) := by
  unfold LocalComparison.PeriodEquation.comparison
  rw [mul_one]
  ext i j
  rw [Matrix.mul_apply]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,matrix_entry]
  exact (operate_at b σ f (value e (d j)) i).symm.trans
    (congrArg (fun y ↦ (b.baseChange R).repr y i) (h (d j)))

end RationalFrame
end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheSemilinearActionOnTheUnramifiedScalarField
section



/-! # The semilinear descent action derived from its tensor identity -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 490000
variable {R : Type v} [Field R] {F : Type u} [Field F] [Algebra R F] {n : ℕ}

theorem CoreData.semilinear (P : CoreData R F n) (b : P.H)
    (t : P.K) (x : P.V) : P.op b (t • x) = b.val.restrictNormal P.K t • P.op b x := by
  have ht : P.γ b (algebraMap P.K P.L t) =
      algebraMap P.K P.L (b.val.restrictNormal P.K t) := by
    apply (algebraMap P.L P.E).injective
    rw [← P.restricts,← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      AlgEquiv.restrictNormal_commutes]
  rw [← sub_eq_zero,← Module.FaithfullyFlat.one_tmul_eq_zero_iff P.K P.V (A:=P.L),
    TensorProduct.tmul_sub,sub_eq_zero]
  have h := congrArg (P.descent b) (TensorProduct.smul_tmul t (1:P.L) x)
  rw [P.tensor,P.tensor,map_one,Algebra.smul_def,mul_one,ht] at h
  rw [← h,← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]

end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.CancellationOnTheUnprojectedSemistableModule
section



/-! # Composition of semilinear Frobenius with geometric descent -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 490000
variable {R : Type v} [Field R] {F : Type u} [Field F] [Algebra R F] {n : ℕ}

namespace CoreData
variable (P : CoreData R F n)

theorem iterate (a : ℕ) (x : P.K) (z : P.V) :
    P.φ^[a] (x • z) = (P.σ ^ a) x • P.φ^[a] z := by
  induction a with
  | zero => simp only [pow_zero,AlgEquiv.one_apply,Function.iterate_zero_apply]
  | succ a h =>
    rw [Function.iterate_succ_apply',h,P.semi,pow_succ',AlgEquiv.mul_apply,
      Function.iterate_succ_apply']

def frobenius : Module.End P.K P.V where
  toFun z := P.op P.lift (P.φ^[P.f] z)
  map_add' x y := by rw [iterate_map_add,map_add]
  map_smul' a x := by
    rw [P.iterate,P.semilinear,P.geometric,RingHom.id_apply]
    change (P.σ ^ P.f).symm ((P.σ ^ P.f) a) • _ = _
    rw [AlgEquiv.symm_apply_apply]

theorem frobenius_coeff (b : P.E) (x : P.V) :
    P.frobenius (P.act b x) = P.act b (P.frobenius x) := by
  change P.op _ (P.φ^[P.f] (P.act b x)) = _
  rw [(P.coeff_frob b).iterate_left P.f x,P.coeff_op P.lift b]
  rfl

end CoreData

end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.TheLinearInertiaOperatorBeforeSplittingTheCoefficients
section


/-! # The inertial descent operators and coefficient multiplication -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 490000
variable {R : Type v} [Field R] {F : Type u} [Field F] [Algebra R F] {n : ℕ}

namespace CoreData
variable (P : CoreData R F n)

def inertia (b : P.H) (hb : b.val.restrictNormal P.K = 1) : Module.End P.K P.V where
  toFun := P.op b
  map_add' := map_add _
  map_smul' a x := by rw [P.semilinear,hb,AlgEquiv.one_apply,RingHom.id_apply]

theorem inertia_coeff (b : P.H) (hb : b.val.restrictNormal P.K = 1) (a : P.E) (x : P.V) :
    P.inertia b hb (P.act a x) = P.act a (P.inertia b hb x) := P.coeff_op b a x

end CoreData

end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.AChangeOfCoordinatesOnTheSpanningWeilProjection
section



/-! # Changing the chosen basis while keeping the rational period module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 460000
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


variable {Ψ : Matrix (Fin n) (Fin n) F}

omit [Normal ℚ_[p] F] in
theorem frame_spans (U : Coefficient.Source ℚ_[p] F n) (h : U.spans) (W : GL (Fin n) F) :
    (U.reframe W).spans := by
  have ht : Set.range (U.reframe W).read = (Matrix.toLin' W.val) '' Set.range U.read :=
    (Set.range_comp (f:=U.read) (g:=Matrix.toLin' W.val))
  unfold Coefficient.Source.spans at *
  rw [ht,← Submodule.map_span,h,Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro x
  refine ⟨W.inv *ᵥ x,?_⟩
  rw [Matrix.toLin'_apply,Matrix.mulVec_mulVec,W.val_inv,Matrix.one_mulVec]

def Unprojected.newBasis (Y : Unprojected κ ν Φ M) (W : GL (Fin n) F)
    (h : Ψ * W.val = W.val * Φ) :
    Unprojected κ ν Ψ (W.val * M * W.inv) where
  field := Y.field
  agrees := Y.agrees
  unit := Y.unit
  X := Y.X.reframe W
  spans := frame_spans _ Y.spans W
  degree := Y.degree
  relation := Y.relation
  geometric z := by
    change W.val *ᵥ Y.X.read (Y.X.op Y.X.lift (Y.X.φ^[Y.X.f] z)) =
      Ψ *ᵥ W.val *ᵥ Y.X.read z
    rw [Y.geometric,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h]
  nil z := by
    change W.val *ᵥ Y.X.read (Y.X.monodromy z) =
      (W.val * M * W.inv) *ᵥ W.val *ᵥ Y.X.read z
    rw [Y.nil,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,mul_assoc _ W.inv,
      W.inv_val,mul_one]

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.EveryTateTwistFromTheActionOnOneParameter
section


/-! # Computing the Galois character on all degrees from one parameter -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

namespace Parameter
variable (Q : Parameter k l Λ B)

theorem tate (σ : D →ₐ[k] D) (γ : B →ₐ[k] B)
    (h : ∀ x : Q.O, ∃ y : Q.O, y.val = σ x.val ∧ γ (Q.θ x) = Q.θ y)
    (c : kˣ) (ht : σ Q.t = algebraMap k D c.val * Q.t)
    (n : ℤ) (x : D) (hx : x ∈ Λ n) :
    γ (Q.leading.τ n x) = algebraMap k B (c ^ (-n)).val * Q.leading.τ n (σ x) := by
  have hs (z : D) (hz : z ∈ Q.O) : γ (Q.residue z) = Q.residue (σ z) := by
    obtain ⟨y,hy,hγ⟩ := h ⟨z,hz⟩
    change y.val = σ z at hy
    rw [← hy,Q.inside,show Q.residue z = Q.θ ⟨z,hz⟩ from Q.inside ⟨z,hz⟩,hγ]
  change γ (Q.coefficient n x) = _ * Q.coefficient n (σ x)
  rw [coefficient_apply,coefficient_apply,hs _ ((Q.filtration n x).mp hx),map_mul,
    map_zpow₀,ht,mul_zpow,← map_zpow₀,Units.val_zpow_eq_zpow_val,mul_assoc,
    ← Algebra.smul_def,map_smul,Algebra.smul_def]

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RationalComparisonWithAnEquivalentAdmissibilityTest
section


/-! # Transporting only the admissibility test of a rational comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]


def Rational.changeTest {f : E → V → V} {d : H → V → V}
    {r : G →* Matrix ι ι E} {P Q : Submodule K V → Prop}
    (Z : Rational k R f d r P) (hq : ∀ C, Q C ↔ P C) : Rational k R f d r Q where
  π := Z.π
  onto := Z.onto
  σ := Z.σ
  e := Z.e
  coefficients := Z.coefficients
  descent := Z.descent
  admissible C h := Z.admissible C ((hq C).mp h)
  subrepresentation U h := by
    obtain ⟨C,hC,hU⟩ := Z.subrepresentation U h
    exact ⟨C,(hq C).mpr hC,hU⟩

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheSpanOfTheCompletedGradesCanBeComputedOnRepresentatives
section


/-! # The span of all completed grades is computed on representatives -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GradedSpace
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    (A : ℤ → Submodule L V)

variable {A} (f : ∀ j : ℤ, C ⊗[L] degree A j →ₗ[C] Z)

theorem all_images (hf : Submodule.span C (⋃ j, Set.range (f j)) = ⊤) :
    Submodule.span C (⋃ j, extension (f j) '' (A j : Set V)) = ⊤ := by
  let P := Submodule.span C (⋃ j, extension (f j) '' (A j : Set V))
  apply top_unique
  rw [← hf]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨j,z,rfl⟩ := Set.mem_iUnion.mp hx
  clear hx
  change f j z ∈ P
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero];exact P.zero_mem
  | add a b ha hb => rw [map_add];exact P.add_mem ha hb
  | tmul a y =>
    obtain ⟨v,rfl⟩ := onto A j y
    have hv : extension (f j) v.val ∈ P :=
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,v.val,v.property,rfl⟩)
    have hs := P.smul_mem a hv
    rw [extends_on,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at hs
    exact hs

end BUFM.Periods.Weil.RationalDescent.GradedSpace

end
end


-- Positive.AnAmbientSemistableFrameForcesBothStabilityConditions
section



/-! # A semistable frame forces stability under both Frobenius and monodromy -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

include he hm in
theorem stable_pair [Nontrivial R] (hd : δ 1 = 0)
    (hb : framed δ φ j i Λ T (periodStep l Λ f) N C) :
    preserved ψ C ∧ preserved A C := by
  obtain ⟨Y,_,_,_,u,w,B,hB⟩ := hb
  refine ⟨Induced.invariant (j:=j) (i:=i) (l:=l) (Λ:=Λ) (f:=f) C he ⟨Y,inferInstance,inferInstance,inferInstance,u,w,B⟩,?_⟩
  intro x hx
  have hm₁ : N ((1:R) ⊗ₜ[K] x) = (1:R) ⊗ₜ[K] A x := by
    rw [hm,hd,zero_tmul,zero_add]
  rw [← base_change_mem (R:=R),← B.image,← hm₁]
  have hs : (1:R) ⊗ₜ[K] x ∈ LinearMap.range u := by
    rw [B.image]
    exact Submodule.tmul_mem_baseChange_of_mem _ hx
  obtain ⟨v,hv⟩ := hs
  exact ⟨diff δ v,by rw [← hv,hB]⟩

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
