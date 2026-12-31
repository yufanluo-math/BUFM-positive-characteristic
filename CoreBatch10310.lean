import CoreBatch10308
import CoreBatch10272
import CoreBatch10295
import BUFM.FixedPower
import CoreBatch10303


-- Positive.ComparisonOfTateCompletions
section


/-! # Comparison of completed fields with prescribed algebraic coefficients -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed


variable {E F : Type u} [Field E] [Field F] {κ : ℤ_[p] →+* E} {β : ℤ_[p] →+* F}
    (D : CompletionData κ) (B : CompletionData β)
    (q : E ≃+* F) (hq : ∀ x, q (κ x) = β x)

include hq in
theorem comparison :
    ∃ f : B.C ≃+* D.C, Continuous f ∧ Continuous f.symm ∧
      ∀ z : E, f (B.i (q z)) = D.i z := by
  let B' := Transport.completion q hq B.algebraic D
  obtain ⟨f,h₁,h₂,he⟩ := B.ring_change B'
  refine ⟨f,h₁,h₂,fun z ↦ ?_⟩
  apply (he _).trans
  exact congrArg D.i (q.symm_apply_apply z)

open BUFM.Periods.Weil.Splitting.Spectral in
theorem identify [IsAlgClosed E] (D : CompletionData κ) :
    ∃ f : E ≃+* Bar.{u} p, ∀ z, f (κ z) = inc p z := by
  letI := scalars D
  haveI := algebraic D
  haveI : IsAlgClosure ℚ_[p] E := ⟨inferInstance, inferInstance⟩
  let g := IsAlgClosure.equiv ℚ_[p] E (A p)
  refine ⟨g.toRingEquiv.trans ULift.ringEquiv.symm,fun z ↦ ?_⟩
  change ULift.up (g (κ z)) = ULift.up (algebraMap ℚ_[p] (A p) (algebraMap ℤ_[p] ℚ_[p] z))
  rw [← g.commutes]
  exact congrArg (fun x ↦ ULift.up (g x)) (IsFractionRing.lift_algebraMap D.scalar_injective z).symm

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.ConjugatingTheTateAction
section


/-! # No cyclotomic eigenvectors after a change of coefficient model -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed


variable {E F : Type u} [Field E] [Field F] {κ : ℤ_[p] →+* E} {β : ℤ_[p] →+* F}
    (D : CompletionData κ) (B : CompletionData β)
    (q : E ≃+* F) (hq : ∀ x, q (κ x) = β x)

include hq in
theorem conjugate (h : B.NoPeriods) : D.NoPeriods := by
  classical
  obtain ⟨f,hf,hf',he⟩ := comparison D B q hq
  intro S n x hx hi
  apply h (S.image q) n (f.symm x) ((map_ne_zero _).mpr hx)
  intro α ha hb hs
  let γ := (f.symm.trans α).trans f
  have hg : Continuous γ := hf.comp (ha.comp hf')
  have eq (z : E) : γ (D.i z) = f (α (B.i (q z))) := by
    change f (α (f.symm (D.i z))) = _
    rw [← he,f.symm_apply_apply]
  have h₁ (z : ℤ_[p]) : γ (D.i (κ z)) = D.i (κ z) := by
    rw [eq,hq,hb,← hq,he]
  have h₂ (z) (hz : z ∈ S) : γ (D.i z) = D.i z := by
    rw [eq,hs _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),he]
  obtain ⟨c,hc,hw⟩ := hi γ hg h₁ h₂
  refine ⟨c,?_,?_⟩
  · intro d y hy
    obtain ⟨z,rfl⟩ := q.surjective y
    have hz : z ^ p ^ d = 1 := q.injective (by rw [map_pow,hy,map_one])
    apply f.injective
    rw [map_pow,he,← eq,hc d z hz]
  · apply f.injective
    rw [map_mul,f.apply_symm_apply,← hq,he]
    exact hw

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.TateOnAnyCoefficientField
section


/-! # Apply the local Tate theorem once for each prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed


theorem LocalTate.all_completions (h : LocalTate.{u}) : TateVanishing.{u} := by
  intro p hp E _ _ _ κ D
  obtain ⟨B,hB⟩ := h p
  obtain ⟨q,hq⟩ := identify D
  exact conjugate D B q hq (on_finite_set B hB)

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.InertiaOfLocalClosure
section




/-! # Inertia on a single algebraic closure of the rational local field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

abbrev O (p : ℕ) [Fact p.Prime] := integralClosure ℤ_[p] (A p)

scoped instance (p : ℕ) [Fact p.Prime] : IsLocalRing (O p) :=
  PlaceRing.DirectArtin.AlgebraicUnits.integral_local ℤ_[p] (O p)

theorem p_mem (p : ℕ) [Fact p.Prime] : (p : O p) ∈ maximalIdeal (O p) := by
  have h : (maximalIdeal (O p)).comap (algebraMap ℤ_[p] (O p)) = maximalIdeal ℤ_[p] :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have he : (p : ℤ_[p]) ∈ (maximalIdeal (O p)).comap (algebraMap ℤ_[p] (O p)) := by
    rw [h,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  change algebraMap ℤ_[p] (O p) p ∈ maximalIdeal (O p) at he
  rwa [map_natCast] at he

/-- Trivial action on the residue of every integral element. -/
def Inertia (g : G p) : Prop :=
  ∀ x : O p, ∃ y ∈ maximalIdeal (O p), y.val = g x.val - x.val

/-- The degree zero vanishing for a nonzero Tate twist over a finite
extension of the completed maximal unramified extension. -/
def Vanishing (D : Cp.{u} p) : Prop :=
  ∀ (K : IntermediateField ℚ_[p] (A p)), FiniteDimensional ℚ_[p] K →
    ∀ n : ℤ, n ≠ 0 → ∀ x : D.C,
      (∀ g : G p, (∀ z : K, g z = z) → Inertia g →
        operation D g x = emb D (base p ((χ g ^ n).val)) * x) → x = 0

def Tate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ D : Cp.{u} p, Vanishing D

theorem Tate.local_tate (h : Tate.{u}) : LocalTate.{u} := by
  intro p hp
  obtain ⟨D,hD⟩ := h p
  exact ⟨D,fun K hK n hn x hx ↦ hD K hK n hn x fun g hg _ ↦ hx g hg⟩

end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.RationalInertiaInsideThePadicClosure
section


/-! # The inertia subgroup in the absolute Galois group of the rational local field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {g h : G p} (D : Cp.{u} p) {x : D.C} {n : ℤ}

def integralMap (g : G p) (a : O p) : O p :=
  ⟨g a.val,IsIntegral.map (g.restrictScalars ℤ_[p]) a.property⟩

theorem Inertia.mul (hg : Inertia g) (hh : Inertia h) : Inertia (g*h) := by
  intro a
  obtain ⟨x,hx,ex⟩ := hg (integralMap h a)
  obtain ⟨y,hy,ey⟩ := hh a
  refine ⟨x+y,(maximalIdeal _).add_mem hx hy,?_⟩
  change x.val + y.val = g (h a.val) - a.val
  rw [ex,ey]
  exact sub_add_sub_cancel _ _ _

theorem Inertia.inv (hg : Inertia g) : Inertia g⁻¹ := by
  intro a
  obtain ⟨x,hx,ex⟩ := hg (integralMap g⁻¹ a)
  refine ⟨-x,(maximalIdeal (O p)).neg_mem hx,?_⟩
  change x.val = g (g.symm a.val) - g.symm a.val at ex
  rw [g.apply_symm_apply] at ex
  exact (congrArg Neg.neg ex).trans (neg_sub _ _)

def subgroup (p : ℕ) [Fact p.Prime] : Subgroup (G p) where
  carrier := {g | Inertia g}
  one_mem' := fun a ↦ ⟨0,(maximalIdeal _).zero_mem,(sub_self a.val).symm⟩
  mul_mem' := fun h k ↦ Inertia.mul h k
  inv_mem' := fun h ↦ Inertia.inv h

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheTwistedActionOnTatePeriods
section


/-! # The cyclotomic twist of the continuous action on the completed closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {g h : G p} (D : Cp.{u} p) {x : D.C} {n : ℤ}

def factor (g : G p) (n : ℤ) : D.C := emb D (base p ((χ g ^ n).val))

theorem factor_mul (g h : G p) (n : ℤ) :
    factor D (g*h) n = factor D g n * factor D h n := by
  have he : χ (g*h) = χ g * χ h :=
    map_mul (CyclotomicCharacter (A p) p) g.toRingEquiv h.toRingEquiv
  rw [factor,factor,factor,he,mul_zpow,Units.val_mul,map_mul,map_mul]

theorem factor_fixed (g h : G p) (n : ℤ) :
    operation D g (factor D h n) = factor D h n := by
  unfold factor
  rw [show operation D g = action D g from rfl,on_base]
  exact congrArg (emb D) (g.commutes _)

theorem factor_cancel (g : G p) (n : ℤ) : factor D g (-n) * factor D g n = 1 := by
  rw [factor,factor,← map_mul,← map_mul,← Units.val_mul,zpow_neg,inv_mul_cancel,
    Units.val_one,map_one,map_one]

def twisted (n : ℤ) (g : G p) (x : D.C) := factor D g (-n) * operation D g x

theorem twisted_mul (n : ℤ) (g h : G p) (x : D.C) :
    twisted D n (g*h) x = twisted D n g (twisted D n h x) := by
  rw [twisted,twisted,twisted,factor_mul,map_mul,map_mul,factor_fixed,mul_assoc]
  rfl

theorem twisted_one (n : ℤ) (x : D.C) : twisted D n 1 x = x := by
  have he : χ (1 : G p) = 1 := map_one (CyclotomicCharacter (A p) p)
  rw [twisted,factor,he,one_zpow,Units.val_one,map_one,map_one,one_mul,map_one]
  rfl

theorem twisted_iff (n : ℤ) (g : G p) (x y : D.C) :
    twisted D n g x = y ↔ operation D g x = factor D g n * y := by
  constructor
  · rintro rfl
    rw [twisted,← mul_assoc,mul_comm (factor D g n),factor_cancel,one_mul]
  intro h
  rw [twisted,h,← mul_assoc,factor_cancel,one_mul]

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.FinitenessOfTheTwistedInertiaOrbit
section


/-! # The twisted inertia orbit factors through finitely many embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {g h : G p} (D : Cp.{u} p) {x : D.C} {n : ℤ}
variable {K : IntermediateField ℚ_[p] (A p)}

def orbit (n : ℤ) (x : D.C) : Set D.C :=
  Set.range fun g : subgroup p ↦ twisted D n g.val x

theorem same_value {g h : subgroup p}
    (hx : ∀ u : G p, (∀ z : K, u z = z) → Inertia u → twisted D n u x = x)
    (he : g.val.toAlgHom.comp K.val = h.val.toAlgHom.comp K.val) :
    twisted D n g.val x = twisted D n h.val x := by
  have hi : Inertia (h.val⁻¹ * g.val) := (h⁻¹ * g).property
  have hf : ∀ z : K, (h.val⁻¹ * g.val) z = z := by
    intro z
    have hz : g.val z.val = h.val z.val := DFunLike.congr_fun he z
    rw [AlgEquiv.mul_apply,hz]
    exact h.val.symm_apply_apply _
  conv_lhs => rw [← mul_inv_cancel_left h.val g.val]
  rw [twisted_mul,hx _ hf hi]

theorem orbit_finite [FiniteDimensional ℚ_[p] K]
    (hx : ∀ u : G p, (∀ z : K, u z = z) → Inertia u → twisted D n u x = x) :
    (orbit D n x).Finite := by
  choose f hf using fun z : orbit D n x ↦
    (show ∃ g : subgroup p, twisted D n g.val x = z.val from z.property)
  haveI : Finite (K →ₐ[ℚ_[p]] A p) := inferInstance
  exact Finite.of_injective (fun z ↦ (f z).val.toAlgHom.comp K.val)
    (fun a b he ↦ Subtype.ext ((hf a).symm.trans ((same_value D hx he).trans (hf b))))

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.MultiplicativeTransferOfTatePeriods
section


/-! # Transfer of an eigenperiod by multiplying its finite twisted orbit -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {g h : G p} (D : Cp.{u} p) {x : D.C} {n : ℤ}

theorem on_orbit (hg : Inertia g) {y : D.C} (hy : y ∈ orbit D n x) :
    twisted D n g y ∈ orbit D n x := by
  obtain ⟨h,rfl⟩ := hy
  exact ⟨⟨g*h.val,hg.mul h.property⟩,twisted_mul D _ _ _ _⟩

theorem undo (n : ℤ) (g : G p) (y : D.C) :
    twisted D n g⁻¹ (twisted D n g y) = y := by
  rw [← twisted_mul,inv_mul_cancel,twisted_one]

theorem nonzero (hx : x ≠ 0) {y : D.C} (hy : y ∈ orbit D n x) : y ≠ 0 := by
  obtain ⟨g,rfl⟩ := hy
  intro h
  change twisted D n g.val x = 0 at h
  apply hx
  have e := undo D n g.val x
  rw [h,twisted,map_zero,mul_zero] at e
  exact e.symm

theorem transferred (T : Finset D.C) (ht : ∀ y, y ∈ T ↔ y ∈ orbit D n x)
    (g : G p) (hg : Inertia g) :
    operation D g (∏ y ∈ T, y) =
      factor D g (n * T.card) * ∏ y ∈ T, y := by
  have hperm : ∏ y ∈ T, twisted D n g y = ∏ y ∈ T, y := by
    refine prod_nbij (twisted D n g)
      (fun y hy ↦ (ht _).mpr (on_orbit D hg ((ht _).mp hy)))
      (Function.LeftInverse.injective (undo D n g)).injOn ?_ (fun _ _ ↦ rfl)
    intro y hy
    exact ⟨_,(ht _).mpr (on_orbit D hg.inv ((ht _).mp hy)),by
      rw [← twisted_mul,mul_inv_cancel,twisted_one]⟩
  have hf : factor D g (n * T.card) = factor D g n ^ T.card := by
    rw [factor,factor,zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,map_pow,map_pow]
  rw [map_prod,hf,← hperm]
  calc
    _ = ∏ y ∈ T, factor D g n * twisted D n g y :=
      prod_congr rfl fun y _ ↦ (twisted_iff D n g y _).mp rfl
    _ = _ := by rw [prod_mul_distrib,prod_const]

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.FromRationalInertiaToAllFiniteExtensions
section


/-! # From the rational inertia group to all finite local extensions -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {g h : G p} (D : Cp.{u} p) {x : D.C} {n : ℤ}

def baseVanishing (D : Cp.{u} p) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x : D.C, (∀ g : G p, Inertia g →
    operation D g x = factor D g n * x) → x = 0

theorem baseVanishing.extend {D : Cp.{u} p} (h : baseVanishing D) : Vanishing D := by
  intro K hK n hn x hx
  by_contra h₀
  have hf : (orbit D n x).Finite := orbit_finite D (K:=K)
    (fun g h₁ h₂ ↦ (twisted_iff D _ _ _ _).mpr (hx g h₁ h₂))
  let T := hf.toFinset
  have ht (y) : y ∈ T ↔ y ∈ orbit D n x := hf.mem_toFinset
  have hp : T.card ≠ 0 := card_ne_zero.mpr ⟨x,(ht _).mpr ⟨1,twisted_one D n x⟩⟩
  have hn' : n * (T.card : ℤ) ≠ 0 := mul_ne_zero hn (by exact_mod_cast hp)
  exact (prod_ne_zero_iff.mpr (fun a ha ↦ nonzero D h₀ ((ht a).mp ha)))
    (h _ hn' _ (transferred D T ht))

def positiveVanishing (D : Cp.{u} p) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : D.C, (∀ g : G p, Inertia g →
    operation D g x = factor D g n * x) → x = 0

theorem positiveVanishing.all {D : Cp.{u} p} (h : positiveVanishing D) : baseVanishing D := by
  intro n hn x hx
  rcases lt_or_gt_of_ne hn with ha|ha
  · apply inv_eq_zero.mp
    refine h (-n).toNat (by omega) _ fun g hg ↦ ?_
    rw [map_inv₀,hx g hg,Int.toNat_of_nonneg (by omega : 0 ≤ -n),mul_inv,
      ← eq_inv_of_mul_eq_one_left (factor_cancel D g n)]
  have hh := h n.toNat (by omega) x
  rw [Int.toNat_of_nonneg ha.le] at hh
  exact hh hx

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.AUniformCopyOfTheRationalCompletion
section


/-! # Transporting one completed algebraic closure to the universe of a coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] (B : Cp.{0} p)

def copiedField (E : Type) [NormedField E] : NormedField (ULift.{u} E) :=
  NormedField.induced _ _ ULift.ringEquiv ULift.ringEquiv.injective

theorem down_isometry (E : Type) [NormedField E] :
    letI := copiedField.{u} E
    Isometry (ULift.down : ULift.{u} E → E) := by
  letI := copiedField.{u} E
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  rfl

theorem copied_algebraic (B : Cp.{0} p) :
    letI := (inc.{u} p).toAlgebra
    Algebra.IsAlgebraic ℤ_[p] (Bar.{u} p) := by
  letI := (inc.{0} p).toAlgebra
  letI := (inc.{u} p).toAlgebra
  haveI := B.algebraic
  let f : Bar.{0} p ≃+* Bar.{u} p := ULift.ringEquiv.trans ULift.ringEquiv.symm
  let e : Bar.{0} p ≃ₐ[ℤ_[p]] Bar.{u} p := AlgEquiv.ofRingEquiv (f:=f) fun _ ↦ rfl
  exact e.isAlgebraic

def liftCompletion (B : Cp.{0} p) : Cp.{u} p := by
  letI := copiedField.{u} B.C
  letI : CompleteSpace (ULift.{u} B.C) :=
    (down_isometry.{u} B.C).isUniformInducing.completeSpace
      (by rw [Set.range_eq_univ.mpr ULift.down_surjective];exact isClosed_univ.isComplete)
  let d : Bar.{u} p ≃+* A p := ULift.ringEquiv
  let a : B.C ≃+* ULift.{u} B.C := ULift.ringEquiv.symm
  refine {
    C := ULift.{u} B.C
    i := a.toRingHom.comp ((emb B).comp d.toRingHom)
    norm := fun x ↦ B.norm x
    algebraic := copied_algebraic B
    dense := ?_
  }
  have hu : Isometry (ULift.up : B.C → ULift.{u} B.C) := by
    intro x y
    exact ((down_isometry.{u} B.C) (ULift.up x) (ULift.up y)).symm
  have hd : DenseRange (fun z ↦ a (emb B z)) :=
    a.surjective.denseRange.comp (dense B) hu.continuous
  intro x
  apply closure_mono _ (hd x)
  rintro _ ⟨z,rfl⟩
  exact ⟨ULift.up z,rfl⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TransportOfVanishingFromOneCompletion
section


/-! # The Tate action on a copy of the fixed completed algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] (B : Cp.{0} p)

def down (B : Cp.{0} p) : (liftCompletion.{u} B).C ≃+* B.C := ULift.ringEquiv

theorem equivariant (g : G p) (x : (liftCompletion.{u} B).C) :
    down B (operation (liftCompletion.{u} B) g x) = operation B g (down B x) := by
  have hd : Continuous (down.{u} B) := (down_isometry.{u} B.C).continuous
  refine (dense (liftCompletion.{u} B)).induction_on x
    (isClosed_eq (hd.comp (action_cont _ _)) ((action_cont _ _).comp hd)) ?_
  intro z
  change down B (action (liftCompletion B) g (emb _ z)) = action B g (emb B z)
  rw [on_base,on_base]
  rfl

theorem vanishing_lifts (h : positiveVanishing B) : Vanishing (liftCompletion.{u} B) := by
  apply baseVanishing.extend
  apply positiveVanishing.all
  intro n hn x hx
  apply (down B).injective
  rw [map_zero]
  apply h n hn
  intro g hg
  rw [← equivariant,hx g hg,map_mul]
  rfl

/-- Tate's vanishing for positive powers in the eigenvalue convention,
on the inertia of the rational local field. -/
def rationalTate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ B : Cp.{0} p, positiveVanishing B

theorem rationalTate.all (h : rationalTate) : Tate.{u} := by
  intro p hp
  obtain ⟨B,hB⟩ := h p
  exact ⟨_,vanishing_lifts B hB⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.PositiveTateTwistsOnRationalInertia
section


/-! # Invariants of positive Tate twists over the completed maximal unramified field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module IsLocalRing Primes Reduction Finset
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] (B : Cp.{0} p)

/-- Degree zero in the calculation of Tate and Hyodo. With the
invariant convention the twist is strictly positive. -/
def noInvariants (B : Cp.{0} p) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ y : B.C,
    (∀ g : G p, Inertia g → factor B g j * operation B g y = y) → y = 0

theorem noInvariants.eigenvectors (h : noInvariants B) : positiveVanishing B := by
  intro j hj y hy
  apply inv_eq_zero.mp
  apply h j hj
  intro g hg
  rw [map_inv₀,hy g hg,mul_inv,← mul_assoc]
  have h₀ : factor B g j ≠ 0 := right_ne_zero_of_mul_eq_one (factor_cancel B g j)
  rw [mul_inv_cancel₀ h₀,one_mul]

def hyodo : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ B : Cp.{0} p, noInvariants B

theorem hyodo.inertia (h : hyodo) : Tate.{u} := by
  apply rationalTate.all
  intro p hp
  obtain ⟨B,hB⟩ := h p
  exact ⟨B,hB.eigenvectors B⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.InertiaPulledBack
section



/-! # Pulling inertia back from a rational local closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

variable {K : Type u} [Field K] [NumberField K]

theorem integral_image {E : Type u} {F R : Type} [Field E] [Field F] [CommRing R] [Algebra R F]
    (f : E →+* F) (x : OK E) : IsIntegral R (f x.val) :=
  (IsIntegral.map f.toIntAlgHom x.property).tower_top

variable (τ : AlgebraicClosure K →+* A p)

def onInt : AInt K →+* O p :=
  (τ.comp (AInt K).val.toRingHom).codRestrict (O p)
    (fun x ↦ integral_image (R:=ℤ_[p]) τ x)
abbrev prime : RootIdeal K := (maximalIdeal (O p)).comap (onInt τ)
abbrev contracted := (prime τ).comap (embedInt K)

omit [NumberField K] in
theorem over : (p : OK K) ∈ contracted τ := by
  change onInt τ (embedInt K (p : OK K)) ∈ maximalIdeal (O p)
  rw [map_natCast,map_natCast]
  exact p_mem p

def place : Place K :=
  ⟨contracted τ,inferInstance,fun he ↦ by
    have hp := over τ
    rw [he,Ideal.mem_bot] at hp
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hp⟩

def point : Induction.PointAt K p :=
  ⟨place τ,prime τ,(not_iff_not.mp below_ne).mpr (over τ),
    (FieldView.above_contract_iff (Ideal.comap_isPrime _ _)).mpr rfl⟩

theorem pull (g : G p) (hg : Inertia g) (s : GK K)
    (hs : ∀ z, g (τ z) = τ (actOn s z)) : InertiaAt (point τ).w s := by
  intro x
  refine ⟨applyInt s x - x,?_,rfl⟩
  change onInt τ (applyInt s x - x) ∈ maximalIdeal (O p)
  obtain ⟨y,hy,he⟩ := hg (onInt τ x)
  convert hy using 1
  apply Subtype.ext
  change τ (actOn s x.val - x.val) = y.val
  rw [map_sub,← hs,he]
  rfl
end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.TateAtInducedPoint
section


/-! # Detecting a weight on the inertial subgroup at the induced place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 470000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

variable {K : Type u} [Field K] [NumberField K]

abbrev induced (τ : AlgebraicClosure K →+* Bar.{u} p) :=
  point (ULift.ringEquiv.toRingHom.comp τ)

theorem at_fixed (D : Cp.{u} p) (hD : Vanishing D)
    (τ : AlgebraicClosure K →+* Bar.{u} p) (S : Finset (Bar.{u} p)) (n : ℤ) (x : D.C)
    (hx : x ≠ 0)
    (h : ∀ (α : D.C ≃+* D.C), Continuous α →
      (∀ z, α (D.i (inc p z)) = D.i (inc p z)) → (∀ z ∈ S, α (D.i z) = D.i z) →
      ∀ s : GK K, (∀ y, α (D.i (τ y)) = D.i (τ (actOn s y))) →
      InertiaAt (induced τ).w s → α x = D.i (inc p (((epsilon K p s)^n).val)) * x) : n = 0 := by
  classical
  let T := S ∪ CompletionData.generators τ
  let U := T.image ULift.down
  let L := IntermediateField.adjoin ℚ_[p] (U : Set (A p))
  have hd : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin
    fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  by_contra hn
  apply hx
  apply hD L hd n hn x
  intro g hg hgi
  have hb : ∀ z, action D g (D.i (inc p z)) = D.i (inc p z) := by
    intro z
    change action D g (emb D (base p z)) = emb D (base p z)
    rw [on_base,show g (base p z) = base p z from g.commutes _]
  have hs : ∀ z ∈ T, action D g (D.i z) = D.i z := by
    intro z hz
    have hu : z.down ∈ U := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hz' : z.down ∈ L := IntermediateField.subset_adjoin _ _ hu
    change action D g (emb D z.down) = emb D z.down
    rw [on_base,show g z.down = z.down from hg ⟨_,hz'⟩]
  obtain ⟨s,he⟩ := D.restrict τ (action D g) (D.fixes_base τ (action D g) fun z hz ↦
    hs z (Finset.mem_union_right _ hz))
  have hi : InertiaAt (induced τ).w s := by
    apply pull _ g hgi
    intro y
    exact (emb D).injective ((on_base D g (τ y).down).symm.trans (he y))
  rw [character D g _ (D.cyclotomic τ (action D g) s he)]
  exact h (action D g) (action_cont D g) hb (fun z hz ↦ hs z (Finset.mem_union_left _ hz)) s he hi

end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.DetectAtAnyPoint
section


/-! # The place for a labelled Hodge basis in arbitrary coordinates -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 470000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

variable {K : Type u} [Field K] [NumberField K]

/-- Once the label and completion are given, the place works simultaneously
for every column, all finite sets of coefficients and every integral exponent. -/
theorem detect (ht : Tate.{u}) {E : Type u} [Field E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* E} (D : CompletionData κ) (τ : AlgebraicClosure K →+* E) :
    ∃ v : Induction.PointAt K p, ∀ (S : Finset E) (n : ℤ) (x : D.C), x ≠ 0 →
    (∀ (α : D.C ≃+* D.C), Continuous α →
      (∀ z, α (D.i (κ z)) = D.i (κ z)) → (∀ z ∈ S, α (D.i z) = D.i z) →
      ∀ s : GK K, (∀ y, α (D.i (τ y)) = D.i (τ (actOn s y))) →
      InertiaAt v.w s → α x = D.i (κ (((epsilon K p s)^n).val)) * x) → n = 0 := by
  classical
  obtain ⟨B,hB⟩ := ht p
  obtain ⟨q,hq⟩ := identify D
  obtain ⟨f,hf,hf',he⟩ := comparison D B q hq
  refine ⟨induced (q.toRingHom.comp τ),?_⟩
  intro S n x hx hi
  apply at_fixed B hB (q.toRingHom.comp τ) (S.image q) n (f.symm x) ((map_ne_zero _).mpr hx)
  intro α ha hb hs s htau hin
  let γ := (f.symm.trans α).trans f
  have hg : Continuous γ := hf.comp (ha.comp hf')
  have eq (z : E) : γ (D.i z) = f (α (B.i (q z))) := by
    change f (α (f.symm (D.i z))) = _
    rw [← he,f.symm_apply_apply]
  have h₁ (z : ℤ_[p]) : γ (D.i (κ z)) = D.i (κ z) := by
    rw [eq,hq,hb,← hq,he]
  have h₂ (z) (hz : z ∈ S) : γ (D.i z) = D.i z := by
    rw [eq,hs _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),he]
  have h₃ (y) : γ (D.i (τ y)) = D.i (τ (actOn s y)) := by
    rw [eq]
    exact (congrArg f (htau y)).trans (he _)
  apply f.injective
  rw [map_mul,f.apply_symm_apply,← hq,he]
  exact hi γ hg h₁ h₂ s h₃ hin

end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.CMPrincipalNorm
section


/-! # The norm of a CM type is the square root of the absolute norm -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

theorem conj_value (h : RealPart F J) (a : (L →ₐ[ℚ] ℂ) → ℕ) (x : Lˣ) :
    (infinityValue a (Dwork.Hecke.conjugate J x)).val =
      starRingEnd ℂ (infinityValue a x).val := by
  rw [infinityValue, monomial_eval, monomial_eval, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [map_zpow₀,← paired h]
  rfl

theorem monomial_norm (h : RealPart F J) (ha : Orientation J a) (x : Lˣ) :
    radius (infinityValue a x) ^ 2 = monomial (fun _ : L →ₐ[ℚ] ℂ ↦ 1) x := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (‖(infinityValue a x).val‖:ℂ)^2 = _
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    ← conj_value h, infinityValue,monomial_eval,monomial_eval,monomial_eval,
    ← Equiv.prod_comp (conjugates J ℂ)
      (fun τ ↦ τ (Dwork.Hecke.conjugate J x).val ^ (a τ:ℤ)),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  change τ x.val ^ (a τ:ℤ) * conjugates J ℂ (conjugates J ℂ τ) x.val ^
    (a (conjugates J ℂ τ):ℤ) = _
  rw [twice h, ← zpow_add₀ ((map_ne_zero _).mpr x.ne_zero),
    ← Nat.cast_add, ha, Nat.cast_one]

theorem norm_descends (h : RealPart F J) (x : Lˣ) :
    ∃ y, realIn F L y = Dwork.Hecke.conjugate J x * x := by
  apply h.descent
  have hi : Dwork.Hecke.conjugate J (Dwork.Hecke.conjugate J x) = x := by
    let τ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)
    exact Units.ext (τ.injective (DFunLike.congr_fun (twice h τ) x.val))
  rw [map_mul,hi,mul_comm]

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
