import CoreBatch10400
import CoreBatch10390
import CoreBatch00270
import CoreBatch10396
import CoreBatch10317
import CoreBatch10348


-- Positive.IntegerFiltrationOnTheIntrinsicFermatCrystal
section



/-! # The integer filtration of the projected crystalline fibre before fixing its rank -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
structure IntegralSteps where
  step : ℤ → Submodule M.L (M.L ⊗[M.K] M.V)
  atNat : ∀ j : ℕ, step j = M.fil j
  comparison : ∀ j x, x ∈ (step j).baseChange F ↔ levels A M.τ D₀ (j-k) (M.split x)

omit [DecidableEq W] [Fintype I] [DecidableEq I] in
theorem step_decreasing (L : Matrix I W F) (w : I → ℤ) : Antitone (step A L w) := by
  intro i j hij x hx
  exact fun a ha ↦ hx a (lt_of_lt_of_le ha hij)

omit [DecidableEq W] in
theorem unchanged (h : ranks A D₀ k n) (hd : ∀ s, Antitone (D₀ s)) (s : S)
    (j : ℤ) (hj : j < 0 ∨ (n : ℤ) ≤ j) :
    D₀ s (j+1-k) = D₀ s (j-k) := by
  apply Submodule.eq_of_le_of_finrank_eq (hd s (by omega))
  rw [h s (j+1),h s j]
  omega

namespace IntegralSteps
variable {M} (T : M.IntegralSteps)

omit [DecidableEq W] in
theorem stationary (h : ranks A D₀ k n) (hd : ∀ s, Antitone (D₀ s))
    (j : ℤ) (hj : j < 0 ∨ (n : ℤ) ≤ j) : T.step (j+1) = T.step j := by
  ext x
  rw [← base_change_mem (R:=F),← base_change_mem (R:=F) (T.step j),
    T.comparison,T.comparison]
  unfold levels
  exact forall_congr' fun i ↦ by rw [unchanged h hd i.1 j hj]

end IntegralSteps

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheHodgeDegreeOfEverySubspaceOfTheProjectedCrystal
section


/-! # Hodge degrees on all subspaces from the same integer filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
namespace IntegralSteps
variable {M} (T : M.IntegralSteps)

def jump (C : Submodule M.K M.V) (j : ℤ) : ℕ :=
  Coefficient.Source.AllSteps.size (C.baseChange M.L) (T.step j) (T.step (j+1))

def degree (C : Submodule M.K M.V) : ℚ :=
  ∑ᶠ j : ℤ, (j : ℚ) * T.jump C j

omit [DecidableEq W] in
theorem jump_nat (C : Submodule M.K M.V) (j : ℕ) :
    T.jump C j = M.grade (C.baseChange M.L) j := by
  rw [jump,← Nat.cast_add_one,T.atNat,T.atNat]
  rfl

omit [DecidableEq W] in
theorem outside (h : ranks A D₀ k n) (hd : ∀ s, Antitone (D₀ s))
    (C : Submodule M.K M.V) (j : ℤ) (hj : j < 0 ∨ (n : ℤ) ≤ j) :
    T.jump C j = 0 := by
  rw [jump,T.stationary h hd j hj]
  exact Coefficient.Source.AllSteps.same_size _ _

omit [DecidableEq W] in
theorem degree_eq (h : ranks A D₀ k n) (hd : ∀ s, Antitone (D₀ s))
    (C : Submodule M.K M.V) : T.degree C = M.hodge n C := by
  let g := fun j : ℤ ↦ (j : ℚ) * T.jump C j
  have hs : Function.support g ⊆ ((Finset.range n).image (fun i : ℕ ↦ (i : ℤ)) : Finset ℤ) := by
    intro j hj
    have hx : ¬(j < 0 ∨ (n : ℤ) ≤ j) := by
      intro hb
      exact hj (by simp [g,T.outside h hd C j hb])
    exact Finset.mem_image.mpr ⟨j.toNat,Finset.mem_range.mpr (by omega),by omega⟩
  rw [degree,finsum_eq_sum_of_support_subset g hs,
    Finset.sum_image (fun _ _ _ _ e ↦ Int.ofNat_inj.mp e),hodge]
  simp only [g,Int.cast_natCast,T.jump_nat]

end IntegralSteps

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheValuationOfTheCoefficientFieldControlsEachUnramifiedEmbedding
section


/-! # Isometric coefficient conjugates give invariance on the unramified field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
theorem lift_embedding {k : Type u} [Field k] [Algebra ℚ_[p] k]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [IsAlgClosed F]
    (e : k →ₐ[ℚ_[p]] E) (a : k →ₐ[ℚ_[p]] F) :
    ∃ s : E →ₐ[ℚ_[p]] F, ∀ t : k, s (e t) = a t := by
  letI : Algebra k E := e.toRingHom.toAlgebra
  letI : Algebra k F := a.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ_[p] k E := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  haveI : IsScalarTower ℚ_[p] k F := IsScalarTower.of_algebraMap_eq fun x ↦ (a.commutes x).symm
  haveI : FiniteDimensional k E := Module.Finite.of_restrictScalars_finite ℚ_[p] k E
  let g : E →ₐ[k] F := IsAlgClosed.lift
  exact ⟨g.restrictScalars ℚ_[p],g.commutes⟩

variable [IsAlgClosed F]

omit [DecidableEq W] in
theorem value_of_embedding (a : M.K →ₐ[ℚ_[p]] F) (t : M.K) :
    ν.val (a t) = ν.val (algebraMap M.E F (M.ι t)) := by
  obtain ⟨s,h⟩ := lift_embedding M.ι a
  obtain ⟨i,rfl⟩ := M.σ.surjective s
  rw [← h t,M.extend,M.isometric]

omit [DecidableEq W] in
theorem frobenius_isometric (t : M.K) :
    ν.val (algebraMap M.K F (M.φ₀ t)) = ν.val (algebraMap M.K F t) := by
  let a := IsScalarTower.toAlgHom ℚ_[p] M.K F
  exact (M.value_of_embedding (a.comp M.φ₀.toAlgHom) t).trans
    (M.value_of_embedding a t).symm

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TensorScalarsAlongTheIteratesOfCrystallineFrobenius
section


/-! # Iterating Frobenius on tensor scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
theorem one_tensor_inj {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [Algebra L F] :
    Function.Injective (fun x : V ↦ (1:F) ⊗ₜ[L] x) := by
  intro x y he
  apply sub_eq_zero.mp
  change x-y ∈ (⊥ : Submodule L V)
  rw [← base_change_mem (R:=F),Submodule.baseChange_bot,TensorProduct.tmul_sub]
  exact sub_eq_zero.mpr he

omit [DecidableEq W] in
theorem iterate_tensor (t : M.K) (x : M.V) (j : ℕ) :
    M.φ^[j] ((t ⊗ₜ[ℚ_[p]] (1:M.E)) • x) =
    (((M.φ₀ ^ j) t) ⊗ₜ[ℚ_[p]] (1:M.E)) • M.φ^[j] x := by
  induction j with
  | zero => rw [pow_zero];rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,M.semilinear,Function.iterate_succ_apply',pow_succ']
    rfl

omit [DecidableEq W] in
theorem twice_extended (t : M.K) (x : M.V) :
    (1:F) ⊗ₜ[M.L] ((1:M.L) ⊗ₜ[M.K] (t • x)) =
    algebraMap M.K F t • ((1:F) ⊗ₜ[M.L] ((1:M.L) ⊗ₜ[M.K] x)) := by
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,
    IsScalarTower.algebraMap_apply M.K M.L F,TensorProduct.smul_tmul',
    smul_eq_mul,mul_one]
  have he := TensorProduct.smul_tmul (R:=M.L) (algebraMap M.K M.L t) (1:F)
    ((1:M.L) ⊗ₜ[M.K] x)
  rw [Algebra.smul_def,mul_one,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at he
  exact he.symm

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.CompatibilityOfTheTwoScalarActionsOnTheProjectedIsocrystal
section


/-! # The splitting detects the base-field action on the rational crystal -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
omit [DecidableEq W] in
theorem align (t : M.K) (x : M.V) :
    (t ⊗ₜ[ℚ_[p]] (1:M.E)) • x = t • x := by
  apply one_tensor_inj (F:=M.L) (L:=M.K) (V:=M.V)
  apply one_tensor_inj (F:=F) (L:=M.L) (V:=M.L ⊗[M.K] M.V)
  apply M.split.injective
  dsimp only
  rw [M.twice_extended,map_smul]
  funext i
  apply Subtype.ext
  let ρ := orbit M.degree M.φ₀ M.order M.ι
  obtain ⟨a,ha,_⟩ := Interpolation.labelled M.σ M.degree ρ i
  rw [Pi.smul_apply,Submodule.coe_smul_of_tower,M.components _ i a ha,
    M.components _ i a ha,M.iterate_tensor,M.scalar,one_mul]
  funext w
  rw [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply]
  exact congrArg (· * _) (ha t)

omit [DecidableEq W] in
theorem semi (t : M.K) (x : M.V) : M.φ (t • x) = M.φ₀ t • M.φ x := by
  rw [← M.align,M.semilinear,M.align]

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheSemilinearActionOnEachRationalSubspaceOfTheFermatCrystal
section


/-! # Frobenius and the determinant line of a rational stable subspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
universe v
variable (C : Submodule M.K M.V) (h : M.fixed C)
  {α : Type v} [Fintype α] [DecidableEq α] (b : Basis α M.K C)

def subFrobenius : C →+ C where
  toFun x := ⟨M.φ x.val,h _ x.property⟩
  map_zero' := Subtype.ext (by
    change M.φ 0 = 0
    simpa using M.semi 0 (0 : M.V))
  map_add' x y := Subtype.ext (M.plus x.val y.val)

omit [DecidableEq W] in
theorem sub_semi (t : M.K) (x : C) :
    M.subFrobenius C h (t • x) = M.φ₀ t • M.subFrobenius C h x :=
  Subtype.ext (M.semi _ _)

omit [DecidableEq W] [DecidableEq α] in
theorem expansion (x : C) :
    M.subFrobenius C h x = ∑ i, M.φ₀ (b.repr x i) • M.subFrobenius C h (b i) := by
  conv_lhs => rw [← b.sum_repr x,map_sum]
  simp only [M.sub_semi]

omit [DecidableEq W] in
theorem sub_matrix (v : α → C) :
    b.toMatrix (M.subFrobenius C h ∘ v) =
    b.toMatrix (M.subFrobenius C h ∘ b) * M.φ₀.mapMatrix (b.toMatrix v) := by
  ext i j
  rw [Basis.toMatrix_apply,Function.comp_apply,M.expansion C h b,map_sum,
    Finsupp.finset_sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  rfl

omit [DecidableEq W] in
theorem sub_wedge (v : α → C) :
    b.det (M.subFrobenius C h ∘ v) =
    b.det (M.subFrobenius C h ∘ b) * M.φ₀ (b.det v) := by
  rw [Basis.det_apply,M.sub_matrix,Matrix.det_mul,Basis.det_apply,Basis.det_apply,M.φ₀.map_det]

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheScalarOfEveryIterateOnTheProjectedDeterminantLine
section


/-! # Iteration and nonvanishing on the determinant line of a Fermat subobject -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
universe v
variable (C : Submodule M.K M.V) (h : M.fixed C)
  {α : Type v} [Fintype α] [DecidableEq α] (b : Basis α M.K C)

def wedgeScalar (m : ℕ) : M.K := b.det ((M.subFrobenius C h)^[m] ∘ b)

omit [DecidableEq W] in
theorem scalar_zero : M.wedgeScalar C h b 0 = 1 := b.det_self

omit [DecidableEq W] in
theorem scalar_succ (m : ℕ) :
    M.wedgeScalar C h b (m+1) = M.wedgeScalar C h b 1 * M.φ₀ (M.wedgeScalar C h b m) := by
  rw [wedgeScalar,Function.iterate_succ']
  exact M.sub_wedge C h b ((M.subFrobenius C h)^[m] ∘ b)

omit [DecidableEq W] in
theorem lift_iterate (x : C) (m : ℕ) :
    ((M.subFrobenius C h)^[m] x).val = M.φ^[m] x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg M.φ ih

omit [DecidableEq W] in
theorem scalar_linear :
    M.wedgeScalar C h b M.f = LinearMap.det (M.onPart C h) := by
  have he : (M.subFrobenius C h)^[M.f] = ⇑(M.onPart C h) := by
    funext x
    exact Subtype.ext ((M.lift_iterate C h x _).trans (M.power x.val).symm)
  rw [wedgeScalar,he,Basis.det_comp,Basis.det_self,mul_one]

omit [DecidableEq W] in
theorem det_nonzero : LinearMap.det (M.onPart C h) ≠ 0 := by
  apply IsUnit.ne_zero
  apply LinearMap.isUnit_det
  rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  intro x y e
  have he : M.t x.val = M.t y.val := congrArg Subtype.val e
  rw [M.power,M.power] at he
  exact Subtype.ext ((M.inj.iterate M.f) he)

omit [DecidableEq W] in
theorem scalar_ne (m : ℕ) : M.wedgeScalar C h b m ≠ 0 := by
  have hn : M.wedgeScalar C h b 1 ≠ 0 := by
    have ht := M.det_nonzero C h
    rw [← M.scalar_linear C h b,← Nat.succ_pred_eq_of_pos M.residue,M.scalar_succ] at ht
    exact left_ne_zero_of_mul ht
  induction m with
  | zero => rw [M.scalar_zero];exact one_ne_zero
  | succ m ih => rw [M.scalar_succ];exact mul_ne_zero hn ((map_ne_zero M.φ₀).mpr ih)

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFermatNewtonDegreeOnTheSemilinearDeterminant
section


/-! # The semilinear determinant and the linear iterate have the same normalized degree -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
universe v
variable (C : Submodule M.K M.V) (h : M.fixed C)
  {α : Type v} [Fintype α] [DecidableEq α] (b : Basis α M.K C)

def determinantDegree : ℚ :=
  ν.val (algebraMap M.K F (b.det (M.subFrobenius C h ∘ b))) / ν.val (p:F)

def newtonDegree : ℚ :=
  M.determinantDegree C h (Module.finBasis M.K C)

variable [IsAlgClosed F]

omit [DecidableEq W] in
theorem wedge_value (m : ℕ) :
    ν.val (algebraMap M.K F (M.wedgeScalar C h b m)) =
      (m : ℚ) * ν.val (algebraMap M.K F (M.wedgeScalar C h b 1)) := by
  induction m with
  | zero => rw [M.scalar_zero,map_one,ν.trivial,Nat.cast_zero,zero_mul]
  | succ m ih =>
    have hn := M.scalar_ne C h b
    rw [M.scalar_succ,map_mul,ν.product _ _ ((map_ne_zero _).mpr (hn 1))
      ((map_ne_zero _).mpr ((map_ne_zero M.φ₀).mpr (hn m))),M.frobenius_isometric,
      ih,Nat.cast_succ,add_mul,one_mul,add_comm]

omit [DecidableEq W] in
theorem determinant_degree_eq : M.determinantDegree C h b = M.newton C h := by
  have hp : (M.f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.residue.ne'
  rw [newton,← M.scalar_linear C h b,M.wedge_value,mul_one,mul_div_assoc,
    mul_div_cancel_left₀ _ hp]
  rfl

omit [DecidableEq W] in
theorem independent : M.determinantDegree C h b = M.newtonDegree C h := by
  rw [newtonDegree,M.determinant_degree_eq,M.determinant_degree_eq]

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.WeakAdmissibilityBeforeAnyBoundOnTheFermatHodgeNumbers
section



/-! # Tests on all the graded pieces and the semilinear determinant -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
omit [DecidableEq W] in
theorem valuation_scale (hq : q = p ^ M.f) : (M.f : ℚ) * ν.val (p:F) = 1 := by
  have he : (q : F) = (p : F) ^ M.f := by rw [← Nat.cast_pow]; exact congrArg (Nat.cast (R:=F)) hq
  have hn : (p : F) ≠ 0 := by
    intro hp
    exact ν.residue (by rw [he,hp,zero_pow M.residue.ne'])
  rw [← Period.power_rule (ν := ν) _ hn,← he,ν.scale]

def absoluteDegree (C : Submodule M.K M.V) (h : M.fixed C) : ℚ :=
  (M.f : ℚ) * ν.val (algebraMap M.K F
    ((Module.finBasis M.K C).det (M.subFrobenius C h ∘ Module.finBasis M.K C)))

omit [DecidableEq W] in
theorem normalized (hq : q = p ^ M.f) (C : Submodule M.K M.V) (h : M.fixed C) :
    M.absoluteDegree C h = M.newtonDegree C h := by
  have he := M.valuation_scale hq
  have hp : ν.val (p:F) ≠ 0 := right_ne_zero_of_mul (by rw [he];exact one_ne_zero :
    (M.f : ℚ) * ν.val (p:F) ≠ 0)
  rw [absoluteDegree,newtonDegree,determinantDegree,eq_div_iff hp,
    mul_right_comm,he,one_mul]

namespace IntegralSteps
variable {M} (T : M.IntegralSteps)

def admissible (C : Submodule M.K M.V) : Prop :=
  ∃ h : M.fixed C, T.degree C = M.absoluteDegree C h ∧
    ∀ B ≤ C, ∀ hb : M.fixed B, T.degree B ≤ M.absoluteDegree B hb

omit [DecidableEq W] in
theorem admissible_iff [IsAlgClosed F] (hq : q = p ^ M.f) (h : ranks A D₀ k n) (hd : ∀ s, Antitone (D₀ s))
    (C : Submodule M.K M.V) : T.admissible C ↔ M.weak n C := by
  simp only [admissible,weak,T.degree_eq h hd,M.normalized hq,newtonDegree,M.determinant_degree_eq]

end IntegralSteps

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ComparisonOnTheProjectedCrystalWithEveryIntegerStep
section


/-! # Naturality on inclusions before choosing a range of weights -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
variable [Group G]

structure FullComparison (T : M.IntegralSteps)
    (Z : RationalPeriods ℚ_[p] G) [Algebra M.K Z.R]
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] (s : G → V₀ →ₗ[M.E] V₀) where
  e : (Z.R ⊗[M.K] M.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] V₀)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E V₀ a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  admissible : ∀ C, T.admissible C → realized e C
  subrepresentation : ∀ U : Submodule ℚ_[p] V₀,
    (∀ g, ∀ y ∈ U, s g y ∈ U) → strictImage e (T.admissible) U
variable {M} {T : M.IntegralSteps}
    {Z : RationalPeriods ℚ_[p] G} [Algebra M.K Z.R]
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] {s : G → V₀ →ₗ[M.E] V₀}

def FullComparison.restrict [IsAlgClosed F] (B : M.FullComparison T Z s) (hq : q = p ^ M.f)
    (hr : ranks A D₀ k n) (hd : ∀ a, Antitone (D₀ a)) : M.RationalComparison n Z s where
  e := B.e
  coefficients := B.coefficients
  galois := B.galois
  admissible C h := B.admissible C ((T.admissible_iff hq hr hd C).mpr h)
  subrepresentation U hu := by
    rw [show M.weak n = T.admissible by
      exact funext fun C ↦ propext (T.admissible_iff hq hr hd C).symm]
    exact B.subrepresentation U hu

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTwoProjectedSpacesWithFullFiltrations
section


/-! # The two projected spaces and their full comparison -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)


variable {W' : Type u} [Fintype W'] [Group G]

def fullProjection (Z : RationalPeriods ℚ_[p] G) (U : IntermediateField ℚ_[p] F)
    (N : Matrix W' W' F) (R : G → Matrix W' W' F) (c : G → F) : Prop :=
  ∃ (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F) (j : U →ₐ[ℚ_[p]] M.E),
    (∀ x : U, algebraMap M.E F (j x) = (x : F)) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∃ T : G → space M.E N →ₗ[M.E] space M.E N,
      (∀ g x, view (T g x) = c g • (R g *ᵥ view x)) ∧
      ∃ H : M.IntegralSteps, Nonempty (M.FullComparison H Z T)

variable {M} {Z : RationalPeriods ℚ_[p] G} {U : IntermediateField ℚ_[p] F}
    {N : Matrix W' W' F} {R : G → Matrix W' W' F} {c : G → F}

omit [DecidableEq W] in
theorem fullProjection.restrict [IsAlgClosed F] (h : M.fullProjection Z U N R c)
    (hq : q = p ^ M.f) (hr : ranks A D₀ k n) (hd : ∀ a, Antitone (D₀ a)) :
    M.projected n Z U N R c := by
  obtain ⟨ι₀,j,hj,h⟩ := h
  refine ⟨ι₀,j,hj,?_⟩
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨T,hT,H,⟨B⟩⟩ := h
  exact ⟨T,hT,⟨B.restrict hq hr hd⟩⟩

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.OrdinaryFilteredComparisonOnTheTensorCrystal
section



/-! # The rational comparison on the original filtration and the one-step operator -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

def stable (C : Submodule M.K M.V) := ∀ x ∈ C, M.φ x ∈ C

def hodge (C : Submodule M.K M.V) : ℚ :=
  ∑ᶠ j : ℤ, (j:ℚ) *
    Coefficient.Source.AllSteps.size (C.baseChange M.L) (M.fil j) (M.fil (j+1))

def newton (C : Submodule M.K M.V) (h : M.stable C) : ℚ :=
  let b := Module.finBasis M.K C
  (M.f:ℚ) * ν.val (algebraMap M.K F (b.det (fun i ↦ ⟨M.φ (b i).val,h _ (b i).property⟩)))

def admissible (C : Submodule M.K M.V) : Prop :=
  ∃ h : M.stable C, M.hodge C = M.newton C h ∧
    ∀ B ≤ C, ∀ hb : M.stable B, M.hodge B ≤ M.newton B hb

variable [Group G] {W' : Type u} [Fintype W']

structure Natural
    (Z : RationalPeriods ℚ_[p] G) [Algebra M.K Z.R]
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] (s : G → V₀ →ₗ[M.E] V₀) where
  e : (Z.R ⊗[M.K] M.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] V₀)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E V₀ a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  admissible : ∀ C, M.admissible C → realized e C
  subrepresentation : ∀ U : Submodule ℚ_[p] V₀,
    (∀ g, ∀ y ∈ U, s g y ∈ U) → strictImage e M.admissible U

def comparison (Z : RationalPeriods ℚ_[p] G) (U : IntermediateField ℚ_[p] F)
    (N : Matrix W' W' F) (R : G → Matrix W' W' F) (c : G → F) : Prop :=
  ∃ (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F) (j : U →ₐ[ℚ_[p]] M.E),
    (∀ x : U, algebraMap M.E F (j x) = (x : F)) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∃ T : G → space M.E N →ₗ[M.E] space M.E N,
      (∀ g x, view (T g x) = c g • (R g *ᵥ view x)) ∧
      Nonempty (M.Natural Z T)

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFermatComparisonBeforeSpecifyingTheProjectedHodgeNumbers
section


/-! # Comparison for every idempotent and twist on the Fermat fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput



open Projected

def unbounded [Algebra ℚ_[p] E] (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    IsIdempotentElem (combination X.onCrystal c l) →
    let A := combination X.onCrystal c l
    let D₀ := fun s ↦ step A (X.lift s).L (X.hodge s).w
    ∀ k : ℤ,
    ∀ (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      c ∈ B → (∀ z, l z ∈ B) →
      (∀ z, Coefficients.entries (u z) ⊆ B) →
      (∀ z, Coefficients.entries (X.onCrystal z) ⊆ B) →
      Coefficients.entries X.full.Φ.val ⊆ B →
      ∃ M : Fibre p X.ν A (((X.q : E) ^ k) • X.full.Φ.val) D₀ k,
        X.q = p ^ M.f ∧ M.fullProjection Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))

variable {X} [Algebra ℚ_[p] E] {Z : Crystalline.RationalPeriods ℚ_[p] G}

theorem unbounded.intrinsic (h : X.unbounded Z u r ε) : X.intrinsic Z u r ε := by
  intro c l hp ha A D₀ k n hn B _ _ hc hl hu he hf
  obtain ⟨M,hq,hM⟩ := h c l hp ha k B hc hl hu he hf
  exact ⟨M,hq,hM.restrict hq hn (fun s ↦ Fibre.step_decreasing _ _)⟩

end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ArchimedeanPointsInRealCoordinates
section



/-! # Real coordinates at the archimedean places -/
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

def realPoint {B : Type u} [CommRing B] (P : B →+* ℂ) (hP : ∀ x, star (P x) = P x) :
    B →+* ℝ where
  toFun x := (P x).re
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' x y := by
    simp only [map_mul,Complex.mul_re,Complex.conj_eq_iff_im.mp (hP x),zero_mul,sub_zero]

theorem realPoint_comp {B : Type u} [CommRing B]
    (P : B →+* ℂ) (hP : ∀ x, star (P x) = P x) (x : B) :
    Complex.ofRealHom (realPoint P hP x) = P x :=
  Complex.conj_eq_iff_re.mp (hP x)

omit [NumberField K] in
theorem real_points (h : RealPoints K A) (σ : K →+* ℝ) :
    ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ := by
  obtain ⟨Q,hQ,r⟩ := h (Complex.ofRealHom.comp σ)
  refine ⟨realPoint Q r,?_⟩
  ext x
  apply Complex.ofRealHom.injective
  exact (realPoint_comp Q r _).trans (DFunLike.congr_fun hQ x)

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end
