import CoreBatch00302
import CoreBatch10277
import CoreBatch00136
import CoreBatch00295
import CoreBatch10281
import CoreBatch10278
import CoreBatch00202
import BUFM.LocalPrimes
import CoreBatch10270
import CoreBatch00116
import CoreBatch00753
import BUFM.FixedPower
import CoreBatch00754


-- Positive.RealProjectorLabel
section



/-! # Common exponents for the real projector over two coefficient fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

open Dwork.DualPair.Integral.Diagonal
variable (hz : IsPrimitiveRoot ζ m) (hu : IsPrimitiveRoot u m)

def character (n : ℕ) (hz : IsPrimitiveRoot ζ m) (hu : IsPrimitiveRoot u m) :
    diagonals m F →* Eˣ :=
  (rootsOfUnity m E).subtype.comp ((matchRoots hz hu).toMonoidHom.comp (weight n))

def power (n : ℕ) (hz : IsPrimitiveRoot ζ m) (z : diagonals m F) :=
  Dwork.Fermat.Orientation.index hz (weight n z⁻¹)

theorem evaluation (z : diagonals m F) : character n hz hu z⁻¹ = u ^ power n hz z :=
  rfl

theorem character_rev (z : diagonals m F) : character n hz hu (rev z) = character n hz hu z⁻¹ := by
  simp only [character,MonoidHom.comp_apply,weight_rev,map_inv]

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.MirrorCharacterTest
section


/-! # A diagonal element detecting the character on a single slot -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

def center (m : ℕ) [NeZero m] : Fin m := ⟨m/2,by have := NeZero.pos m; omega⟩

def test (x : rootsOfUnity m F) : diagonals m F :=
  ⟨fun i ↦ (if i = 0 then x else 1) / (if i = center m then x else 1),by
    change ∏ i : Fin m, ((if i = 0 then x else 1) / (if i = center m then x else 1)) = 1
    rw [prod_div_distrib]
    simp⟩

theorem weight_test (hm : n + 2 < m) (x : rootsOfUnity m F) :
    weight n (test x) = x := by
  simp only [weight,MonoidHom.coe_mk,OneHom.coe_mk]
  have hw : 0 < width m n := by unfold width; omega
  have hc : (center m).val = m/2 := rfl
  rw [prod_eq_single (0 : Fin m)]
  · have h₀ : (0 : Fin m) ≠ center m := by simp only [Ne,Fin.ext_iff,Fin.val_zero,hc]; omega
    have hr : (0 : Fin m).rev ≠ center m := by simp only [Ne,Fin.ext_iff,Fin.val_rev,hc,Fin.val_zero]; omega
    have h : (0 : Fin m).rev ≠ 0 := by simp only [Ne,Fin.ext_iff,Fin.val_rev,Fin.val_zero]; omega
    simp [hw,test,h₀,hr,h]
  · intro i _ hi
    split
    next ht =>
      unfold width at ht
      have hj : i ≠ center m := by simp only [Ne,Fin.ext_iff,hc]; omega
      have hx : i.rev ≠ center m := by simp only [Ne,Fin.ext_iff,hc,Fin.val_rev]; omega
      have hy : i.rev ≠ 0 := by simp only [Ne,Fin.ext_iff,Fin.val_rev,Fin.val_zero]; omega
      simp [test,hi,hj,hx,hy]
    · rfl
  · simp

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.MirrorDistinct
section


/-! # Distinctness before applying coordinate reversal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

open Dwork.DualPair.Integral.Diagonal

theorem distinct (hm : n + 2 < m) (hz : IsPrimitiveRoot ζ m) (hu : IsPrimitiveRoot u m) :
    character n hz hu ≠ (character n hz hu)⁻¹ := by
  intro he
  let x : rootsOfUnity m F := ⟨Units.mk0 ζ (hz.ne_zero (NeZero.pos _).ne'),
    Units.ext (by simp only [Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one,hz.pow_eq_one])⟩
  have hh := DFunLike.congr_fun he (test x)
  rw [MonoidHom.inv_apply] at hh
  let f := (rootsOfUnity m E).subtype.comp (matchRoots hz hu).toMonoidHom
  change f (weight n (test x)) = (f (weight n (test x)))⁻¹ at hh
  rw [weight_test hm,← map_inv] at hh
  have hx : x = x⁻¹ := (matchRoots hz hu).injective (Subtype.ext hh)
  have ht : x^2 = 1 := by rw [sq]; conv_lhs => lhs; rw [hx]
                          rw [inv_mul_cancel]
  have hz2 : ζ ^ 2 = 1 := by
    change x.val.val ^ 2 = 1
    rw [← Units.val_pow_eq_pow_val,← Subgroup.coe_pow,ht]
    rfl
  exact (not_le_of_gt (show 2 < m by omega)) (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one _ hz2))

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.ExponentsOfRealPencil
section



/-! # The ordered exponents on the full diagonal group at the Fermat point -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ}

def half (n : ℕ) (i : Fin m) : ZMod m :=
  if i.val < Mirror.width m n then ↑(i.val+1) else 0

def exponents (n : ℕ) (i : Fin m) := half n i - half n i.rev

theorem total (n : ℕ) (b : ZMod m) : ∑ i : Fin m, (exponents n i + b) = 0 := by
  have he : (∑ i : Fin m, half n i.rev) = ∑ i : Fin m, half n i :=
    Equiv.sum_comp Fin.revPerm (half n)
  rw [sum_add_distrib,exponents_sum,he,sub_self,zero_add,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  where
    exponents_sum : ∑ i : Fin m, exponents n i =
        (∑ i : Fin m, half n i) - ∑ i : Fin m, half n i.rev := sum_sub_distrib

theorem on_left (i : Fin m) (hi : i.val < Mirror.width m n) :
    exponents n i = ↑(i.val+1) := by
  have h : ¬i.rev.val < Mirror.width m n := by
    unfold Mirror.width at *
    rw [Fin.val_rev]
    omega
  rw [exponents,half,half,if_pos hi,if_neg h,sub_zero]

theorem opposite (i : Fin m) : exponents n i.rev = - exponents n i := by
  rw [exponents,exponents,Fin.rev_rev,neg_sub]

theorem middle (i : Fin m) (h : Mirror.width m n ≤ i.val)
    (h' : Mirror.width m n ≤ i.rev.val) : exponents n i = 0 := by
  rw [exponents,half,half,if_neg (not_lt.mpr h),if_neg (not_lt.mpr h'),sub_zero]

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.AllowedTranslationsOfRealLabels
section


/-! # Excluding zero coordinates in all translates of the real character -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

theorem central (n : ℕ) : exponents n (Mirror.center m) = 0 := by
  have hm := NeZero.pos m
  apply middle
  · change (m-n-1)/2 ≤ m/2
    omega
  · rw [Fin.val_rev]
    change (m-n-1)/2 ≤ m-(m/2+1)
    omega

theorem left_range {b : ZMod m} (h : b.val ≤ Mirror.width m n) :
    ∃ i, exponents n i = b := by
  by_cases h0 : b.val = 0
  · exact ⟨Mirror.center m,(central n).trans (ZMod.val_injective m (ZMod.val_zero.trans h0.symm))⟩
  let i : Fin m := ⟨b.val-1,lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)⟩
  have hi : i.val < Mirror.width m n := by change b.val - 1 < _; omega
  refine ⟨i,(on_left i hi).trans ?_⟩
  rw [show i.val + 1 = b.val from Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]

omit [NeZero m] in
theorem small_or_negative (n : ℕ) (i : Fin m) :
    (exponents n i).val ≤ Mirror.width m n ∨ (-exponents n i).val ≤ Mirror.width m n := by
  have hl (j : Fin m) (h : j.val < Mirror.width m n) :
      (exponents n j).val ≤ Mirror.width m n := by
    rw [on_left j h,ZMod.val_natCast_of_lt (by unfold Mirror.width at h; omega)]
    omega
  by_cases h : i.val < Mirror.width m n
  · exact Or.inl (hl _ h)
  by_cases h' : i.rev.val < Mirror.width m n
  · rw [← opposite]
    exact Or.inr (hl _ h')
  left
  rw [middle i (le_of_not_gt h) (le_of_not_gt h'),ZMod.val_zero]
  exact Nat.zero_le _

theorem survives (b : ZMod m) :
    (∀ i, exponents n i + b ≠ 0) ↔
    Mirror.width m n < b.val ∧ Mirror.width m n < (-b).val := by
  constructor
  · intro h
    constructor
    · by_contra! he
      obtain ⟨i,rfl⟩ := left_range he
      exact h i.rev (by rw [opposite,neg_add_cancel])
    · by_contra! he
      obtain ⟨i,hi⟩ := left_range he
      exact h i (by rw [hi,neg_add_cancel])
  rintro ⟨h,h'⟩ i he
  rw [add_eq_zero_iff_neg_eq] at he
  exact (small_or_negative n i).elim (fun e ↦ not_le_of_gt h' (by rwa [← he,neg_neg]))
    (fun e ↦ not_le_of_gt h (by rwa [← he]))

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.RankIntervalOnRealPencil
section


/-! # The interval of surviving characters in BLGHT, Lemma 4.1 -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

variable (ho : Odd m) (he : Even n) (hd : n + 2 < m)

omit [NeZero m] in
include ho he hd in
theorem size : 2 * Mirror.width m n + n + 1 = m := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := he
  unfold Mirror.width
  omega

include ho he hd in
theorem interval (b : ZMod m) :
    (∀ i, exponents n i + b ≠ 0) ↔
    Mirror.width m n + 1 ≤ b.val ∧ b.val ≤ Mirror.width m n + n := by
  rw [survives]
  by_cases hb : b = 0
  · rw [hb,ZMod.val_zero]
    omega
  letI : NeZero b := ⟨hb⟩
  rw [ZMod.val_neg_of_ne_zero]
  have h := size ho he hd
  omega

def shift (m : ℕ) [NeZero m] (i : Fin n) : ZMod m :=
  ↑(Mirror.width m n + 1 + i.val)

include ho he hd in
theorem shift_val (i : Fin n) : (shift m i).val = Mirror.width m n + 1 + i.val :=
  ZMod.val_natCast_of_lt (by have := size ho he hd; omega)

include ho he hd in
theorem interval_iff (b : ZMod m) : (∀ i, exponents n i + b ≠ 0) ↔ ∃ j : Fin n, shift m j = b := by
  rw [interval ho he hd]
  constructor
  · intro h
    let j : Fin n := ⟨b.val - (Mirror.width m n + 1),by omega⟩
    refine ⟨j,ZMod.val_injective m ?_⟩
    rw [shift_val ho he hd]
    dsimp only [j]
    omega
  rintro ⟨j,rfl⟩
  rw [shift_val ho he hd]
  omega

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.ProductsOfRealExponents
section



/-! # From the ordered tuple to the diagonal product on the Dwork pencil -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open Matrix Module Finset Primes SinglePlace Coefficient Mirror
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 365000
variable {m n : ℕ} [NeZero m]

variable {F : Type u} [Field F] {ζ : F}

def tuple (b : Fin m → ZMod m) : diagonals m F →* rootsOfUnity m F where
  toFun z := ∏ i, (z.val i) ^ (b i).val
  map_one' := by simp
  map_mul' x y := by simp only [Subgroup.coe_mul,Pi.mul_apply,mul_pow,prod_mul_distrib]

theorem tuple_add (a b : Fin m → ZMod m) (z : diagonals m F) :
    tuple (a+b) z = tuple a z * tuple b z := by
  simp only [tuple,MonoidHom.coe_mk,OneHom.coe_mk,Pi.add_apply,← prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  have he : z.val i ^ m = 1 := Subtype.ext (z.val i).property
  rw [ZMod.val_add,← pow_eq_pow_mod _ he,pow_add]

omit [NeZero m] in
theorem half_power (i : Fin m) (z : rootsOfUnity m F) :
    z ^ (half n i).val = if i.val < Mirror.width m n then z^(i.val+1) else 1 := by
  by_cases hi : i.val < Mirror.width m n
  · rw [half,if_pos hi,if_pos hi,ZMod.val_natCast_of_lt (by unfold Mirror.width at hi; omega)]
  rw [half,if_neg hi,if_neg hi,ZMod.val_zero,pow_zero]

theorem weights (n : ℕ) (z : diagonals m F) :
    tuple (exponents n) z = Mirror.weight n z := by
  let b := fun i : Fin m ↦ half n i.rev
  have hx : exponents n + b = (half n : Fin m → ZMod m) := by
    funext i
    exact sub_add_cancel _ _
  have he : tuple (exponents n) z = tuple (half n) z / tuple b z := by
    rw [← hx,tuple_add,mul_div_cancel_right]
  rw [he]
  have hr : tuple b z = ∏ i : Fin m, z.val i.rev ^ (half n i).val := by
    let q := fun i : Fin m ↦ z.val i ^ (b i).val
    change ∏ i, q i = _
    rw [← Equiv.prod_comp Fin.revPerm q]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    change z.val i.rev ^ (half n i.rev.rev).val = _
    rw [Fin.rev_rev]
  rw [hr]
  simp only [tuple,Mirror.weight,MonoidHom.coe_mk,OneHom.coe_mk,← prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  rw [half_power,half_power]
  split
  · rw [div_pow]
  · rw [div_one]

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels

end
end


-- Positive.TransportCompatibleAt
section



/-! # Field changes for local and global compatibility -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes Dwork.Hecke
    Specialization AuxiliaryPrime Completions
namespace SinglePlace
variable {K H C E Ω ι : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field C] [Field E] [Field Ω] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {T : GK K →* GL ι E} {z : Frobenius K}
    {π : ParameterData K ι C} {i : E →+* C} {j : E →+* Ω}
    {N : Matrix ι ι C} {M : Module.End E (ι → E)}
    (f : C ≃+* Ω)
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3800000

omit [NumberField K] [Fact p.Prime] in
theorem CompatibleAt.move (h : CompatibleAt π p i T) (e : ∀ x, f (i x) = j x) :
    CompatibleAt (π.move f) p j T := by
  obtain ⟨⟨S,hS,hg⟩,h⟩ := h
  refine ⟨⟨S,hS,fun z hz ↦ ?_⟩,fun z hz ↦ ?_⟩
  · exact (e _).symm.trans (congrArg f (hg z hz))
  obtain ⟨b⟩ := h z hz
  exact ⟨⟨b.toInertiaExpansion,b.index,b.nil,b.related.move f e⟩⟩

omit [NumberField K] [Fact p.Prime] in
theorem AutomorphicAt.move [TopologicalSpace E] (h : AutomorphicAt π p i T)
    (e : ∀ x, f (i x) = j x) : AutomorphicAt (π.move f) p j T :=
  ⟨h.toCompatibleAt.move f e,h.semi,h.cont,h.unramified⟩

theorem AlgebraicComparison.move [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    [CharZero C] [IsAlgClosed C] [CharZero Ω] [IsAlgClosed Ω] {κ : ℤ_[p] →+* E}
    (h : AlgebraicComparison κ i) : AlgebraicComparison κ (f.toRingHom.comp i) := by
  cases h with
  | localField V κ c j => exact .localField V κ c (j.trans f)

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TransportHeckeType
section


/-! # Reindexing the infinity type of a Hecke character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes Dwork.Hecke
    Specialization AuxiliaryPrime Completions
namespace SinglePlace
variable {K H C E Ω ι : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field C] [Field E] [Field Ω] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {T : GK K →* GL ι E} {z : Frobenius K}
    {π : ParameterData K ι C} {i : E →+* C} {j : E →+* Ω}
    {N : Matrix ι ι C} {M : Module.End E (ι → E)}
    (f : C ≃+* Ω)
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3800000

open scoped Classical
variable [CharZero C] [CharZero Ω] {a : (K →ₐ[ℚ] C) → ι → ℤ}
    {b : (K →ₐ[ℚ] Ω) → ι → ℤ} {d : (K →ₐ[ℚ] C) → ℤ} {q : ℕ}
    {ψ : Ideals K →* Cˣ}
namespace Form

def axes (K : Type u) [Field K] [NumberField K] (f : C ≃+* Ω) :
    (K →ₐ[ℚ] C) ≃ (K →ₐ[ℚ] Ω) where
  toFun φ := f.toRingHom.toRatAlgHom.comp φ
  invFun φ := f.symm.toRingHom.toRatAlgHom.comp φ
  left_inv φ := by ext x;exact f.symm_apply_apply _
  right_inv φ := by ext x;exact f.apply_symm_apply _

def push (f : C ≃+* Ω) (ψ : Ideals K →* Cˣ) : Ideals K →* Ωˣ :=
  (Units.map f.toMonoidHom).comp ψ

omit [CharZero C] [CharZero Ω] in
theorem push_value (v : Place K) : IdealValues (push f ψ) v = f (IdealValues ψ v) :=
  rfl

theorem infinity (h : InfinityType q d ψ) :
    InfinityType q (d ∘ axes K f.symm) (push f ψ) := by
  intro x hx
  apply Units.ext
  change f (ψ (principal K x)).val = _
  rw [h x hx,monomial_eval,monomial_eval,map_prod]
  refine Finset.prod_equiv (axes K f) (by simp) ?_
  intro φ _
  change f (φ x.val ^ d φ) = f (φ x.val) ^ d ((axes K f).symm (axes K f φ))
  rw [Equiv.symm_apply_apply,map_zpow₀]

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RamificationFromCounts
section




/-! # Extracting finite ramification from the common good set -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

open SinglePlace OrderedFlag
variable {ι E E' Ω : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field E'] [Field Ω]
    [CharZero E'] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} {V' : Curves.Valuation.{u} ℓ}
    {c : FractionRing V.D →+* E} {c' : FractionRing V'.D →+* E'}
    {j : E →+* Ω} {i : E' →+* Ω} {r : GK K →* GL ι V.D} {s : GK K →* GL ι V'.D}

open CutAt
omit [CharZero E'] [Fact p.Prime] [Fact ℓ.Prime] in
theorem Counts.finite (h : Counts c j c' i r s) :
    FiniteRamification r ∧ FiniteRamification s := by
  obtain ⟨S,hS,hs⟩ := h
  have he (x : Place K) (hx : x ∉ S) : Primes.Unramified r x ∧ Primes.Unramified s x := by
    obtain ⟨w,hw⟩ := prime_above x
    obtain ⟨g,hg⟩ := IntegralLevels.frobenius x w hw
    have h₁ := hs ⟨x,w,g,hg⟩ hx
    exact ⟨h₁.1,h₁.2.1⟩
  exact ⟨⟨S,hS,fun x hx ↦ (he x hx).1⟩,⟨S,hS,fun x hx ↦ (he x hx).2⟩⟩

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.PencilLines
section




/-! # Finite sets of projective fixed points along the pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes SinglePlace Dwork Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace GoodPencil
variable {K B : Type u} [Field K] [NumberField K] [Field B] {m q : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m} {v : Place K}
set_option maxHeartbeats 2250000

open DualPair.Integral.Diagonal

/-- Projective fixed points for a diagonal translate of Frobenius. -/
abbrev Lines (t : B) (q : ℕ) (z : symmetry s B) :=
  {l : Submodule B (Slots s → B) // ∃ x : Slots s → B, x ≠ 0 ∧
    (∑ i, (x i)^m) = (m:B)*t*∏ i, x i ∧ ray x = l ∧ ray (frob q z.val x) = l}

def count (t : B) (q : ℕ) (z : symmetry s B) := Nat.card (Lines t q z)

theorem representatives [IsAlgClosed B] (t : B) (hq : 1 < q) (z : symmetry s B)
    (l : Lines t q z) : ∃ y, ray y = l.val ∧ frob q z.val y = y := by
  obtain ⟨x,_,_,hl,he⟩ := l.property
  rw [← hl] at he
  obtain ⟨a,ha⟩ := Submodule.span_singleton_eq_span_singleton.mp he.symm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a.val⁻¹ (Nat.sub_pos_of_lt hq)
  have hn : b ≠ 0 := by
    intro hb0
    rw [hb0,zero_pow (Nat.sub_pos_of_lt hq).ne'] at hb
    exact (inv_ne_zero a.ne_zero) hb.symm
  refine ⟨b • x,(Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) x).trans hl,?_⟩
  rw [twist_scale,← ha,Units.smul_def,smul_smul]
  conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hq.le,pow_succ,hb]
  rw [mul_right_comm,inv_mul_cancel₀ a.ne_zero,one_mul]

theorem lines_finite [IsAlgClosed B] (t : B) (hq : 1 < q) (z : symmetry s B) :
    Finite (Lines t q z) := by
  let A (i : Slots s) := insert (0:B) (Polynomial.nthRootsFinset (q-1) (z.val i).val.inv)
  choose y hy he using representatives t hq z
  have hm (l : Lines t q z) (i : Slots s) : y l i ∈ A i := by
    unfold A
    rw [mem_insert,Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt hq)]
    by_cases hx : y l i = 0
    · exact .inl hx
    right
    have hc : (z.val i).val.val * (y l i)^q = y l i := congrFun (he l) i
    apply mul_right_cancel₀ hx
    rw [← pow_succ,Nat.sub_add_cancel hq.le]
    conv_rhs => rhs; rw [← hc]
    simp only [← mul_assoc,Units.inv_val,one_mul]
  let f : Lines t q z → ∀ i, ↥(A i) := fun l i ↦ ⟨y l i,hm l i⟩
  apply Finite.of_injective f
  intro l r hl
  have he : y l = y r := funext fun i ↦ congrArg Subtype.val (congrFun hl i)
  exact Subtype.ext ((hy l).symm.trans ((congrArg ray he).trans (hy r)))

end GoodPencil
end BUFM.PositiveBG

end
end


-- Positive.GeometricParameter
section



/-! # Well-defined specialization and smoothness -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes SinglePlace Dwork Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace GoodPencil
variable {K B : Type u} [Field K] [NumberField K] [Field B] {m q : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m} {v : Place K}
set_option maxHeartbeats 2250000

local instance specialResidue (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val

namespace ReductionAt
variable {t : K} [v.val.IsMaximal] (r : ReductionAt v t m)

def value (r : ReductionAt v t m) : residueAt v :=
  Ideal.Quotient.mk v.val r.a / Ideal.Quotient.mk v.val r.b

omit [NumberField K] [NeZero m] [v.val.IsMaximal] in
theorem unitDen : Ideal.Quotient.mk v.val r.b ≠ 0 :=
  mt (Ideal.Quotient.eq_zero_iff_mem).mp r.integral

omit [NumberField K] [NeZero m] in
theorem unique (r' : ReductionAt v t m) : value r = value r' := by
  unfold value
  apply (div_eq_div_iff r.unitDen r'.unitDen).mpr
  rw [← map_mul,← map_mul]
  apply congrArg _
  apply Subtype.ext
  change r.a.val * r'.b.val = r'.a.val * r.b.val
  rw [← r.represents,← r'.represents,mul_right_comm]

omit [NumberField K] [NeZero m] in
theorem smooth_value : r.value ^ m ≠ 1 := by
  unfold value
  rw [div_pow,Ne,div_eq_one_iff_eq (pow_ne_zero m r.unitDen),← sub_eq_zero,
    ← map_pow,← map_pow,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  exact r.smooth

def geometric (r : ReductionAt v t m) : AlgebraicClosure (residueAt v) :=
  algebraMap (residueAt v) _ r.value

omit [NumberField K] [NeZero m] in
theorem smooth_geometric : r.geometric ^ m ≠ 1 := by
  unfold geometric
  rw [← map_pow]
  exact fun h ↦ r.smooth_value ((algebraMap (residueAt v) _).injective (h.trans (map_one _).symm))

end ReductionAt

theorem norm_power (v : Place K) (hq : 0 < q) : 1 < Primes.norm v ^ q := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  have he := Fintype.one_lt_card (α := residueAt v)
  rw [← Nat.card_eq_fintype_card] at he
  exact one_lt_pow₀ he hq.ne'

end GoodPencil
end BUFM.PositiveBG

end
end


-- Positive.MirrorReduction
section






/-! # Geometric fibres over a prolongation to the algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

open GoodPencil
variable {t : K} {ω : AlgebraicClosure K}
local instance topPrime (z : Frobenius K) : z.w.IsPrime := z.frob.1.1
local instance bottomPrime (z : Frobenius K) : z.v.val.IsMaximal := res_max z.v
local instance residueField (v : Place K) [v.val.IsMaximal] : Field (residueAt v) :=
  Ideal.Quotient.field v.val

abbrev geometric (z : Frobenius K) := AlgebraicClosure (FractionRing (AInt K ⧸ z.w))

def up (z : Frobenius K) : (AInt K ⧸ z.w) →+* geometric z :=
  (algebraMap _ (geometric z)).comp (algebraMap _ (FractionRing (AInt K ⧸ z.w)))

def down (z : Frobenius K) : residueAt z.v →+* geometric z :=
  (up z).comp (res_map z.frob.1)

def label (z : Frobenius K) (hω : IsPrimitiveRoot ω m) : geometric z :=
  up z (Ideal.Quotient.mk z.w (PositiveBG.Orientation.unitRoot hω))

theorem primitive (z : Frobenius K) (r : ReductionAt z.v t m) (hω : IsPrimitiveRoot ω m) :
    IsPrimitiveRoot (label z hω) m := by
  have hn : (m : residueAt z.v) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk z.v.val),Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact r.good
  have hp : (m : geometric z) ≠ 0 := by
    rw [← map_natCast (down z)]
    exact (map_ne_zero (down z)).mpr hn
  exact reduce_primitive ((up z).comp (Ideal.Quotient.mk z.w)) hp
    (PositiveBG.Orientation.unit_primitive hω)

omit [NeZero m] in
theorem smooth (z : Frobenius K) (r : ReductionAt z.v t m) :
    (down z r.value)^m ≠ 1 := by
  rw [← map_pow]
  exact fun h ↦ r.smooth_value ((down z).injective (h.trans (map_one _).symm))

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.ReductionToFermat
section



/-! # Reduction of the arithmetic section at every auxiliary coefficient place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes SinglePlace Dwork Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace GoodPencil
variable {K B : Type u} [Field K] [NumberField K] [Field B] {m q : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m} {v : Place K}
set_option maxHeartbeats 2250000

open Specialization Completions Avoidance
variable {H : Type u} [Field H] [NumberField H] [Algebra H K] {p : ℕ} [Fact p.Prime]

omit [NumberField K] in
theorem at_coefficient (v : atPrime K p) : Primes.below v.val = p :=
  by_contra fun h ↦ (below_ne.mp h) v.property

omit [NumberField K] [NeZero m] in
theorem degree_unit (hd : m ∣ p - 1) (v : atPrime K p) : v.val ∉ atPrime K m := by
  have hp : p.Prime := Fact.out
  have hn : ¬ p ∣ m := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le;omega)
    (Nat.sub_lt hp.pos Nat.one_pos)) (h.trans hd)
  haveI := v.val.property.1
  intro h
  have he : (m : residueAt v.val) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.val.val),Ideal.Quotient.eq_zero_iff_mem]
    exact h
  exact hn ((at_coefficient v) ▸ (CharP.cast_eq_zero_iff (residueAt v.val)
    (ringChar (residueAt v.val)) m).mp he)

theorem in_maximal {t : H} (ht : ∀ v : Place H, Primes.below v = p → Small v t 1)
    (v : atPrime K p) : Small v.val (algebraMap H K t) 1 := by
  simpa only [map_one] using (ht _ ((RationalSet.same H v.val).trans (at_coefficient v))).over

omit [NumberField K] in
theorem at_zero {x : K} (ht : Small v x 1) (h : v ∉ atPrime K m) :
    ∃ r : ReductionAt v x m, r.a ∈ v.val := by
  obtain ⟨_,a,b,ha,hb,he⟩ := ht
  rw [one_mul] at he
  refine ⟨⟨h,a,b,hb,he,fun u ↦ ?_⟩,ha⟩
  have h' := v.property.1
  have hn := (h'.pow_mem_iff_mem m (NeZero.pos _)).mpr ha
  have h₀ : b ^ m ∈ v.val := by
    simpa only [sub_sub_cancel] using v.val.sub_mem hn u
  exact hb (h'.mem_of_pow_mem _ h₀)

end GoodPencil
end BUFM.PositiveBG

end
end


-- Positive.CommonPencilFibre
section


/-! # Equality of the special-fibre equation with the Fermat equation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes SinglePlace Dwork Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace GoodPencil
variable {K B : Type u} [Field K] [NumberField K] [Field B] {m q : ℕ} [NeZero m]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m} {v : Place K}
set_option maxHeartbeats 2250000

open Specialization Completions Avoidance
variable {H : Type u} [Field H] [NumberField H] [Algebra H K] {p : ℕ} [Fact p.Prime]

local instance residueFieldAt (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val

theorem common_fibre {t : H} (ht : ∀ v : Place H, Primes.below v = p → Small v t 1)
    (hd : m ∣ p - 1) (v : atPrime K p) :
    letI := res_max v.val
    ∃ r : ReductionAt v.val (algebraMap H K t) m, r.geometric = 0 := by
  haveI := res_max v.val
  obtain ⟨r,hr⟩ := at_zero (in_maximal ht v) (degree_unit hd v)
  refine ⟨r,?_⟩
  have ha : Ideal.Quotient.mk v.val.val r.a = (0 : residueAt v.val) :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hr
  erw [ReductionAt.geometric,ReductionAt.value,ha,zero_div,map_zero]

omit [NumberField K] in
theorem fermat_equation {x : K} [v.val.IsMaximal] (r : ReductionAt v x m) (hr : r.geometric = 0)
    (y : Slots s → AlgebraicClosure (residueAt v)) :
    ((∑ i, (y i)^m) = (m:AlgebraicClosure (residueAt v))*r.geometric*∏ i, y i) ↔
      (∑ i, (y i)^m) = 0 := by rw [hr,mul_zero,zero_mul]

end GoodPencil
end BUFM.PositiveBG

end
end


-- Positive.RealMiddleAction
section


/-! # Lefschetz input on the real summand -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
namespace Middle
variable {E F Ω ι V α : Type u} [Fintype ι] [Fintype V] [Field E] [Field F] [Field Ω]
set_option maxHeartbeats 2600000

open Control.Adeles.Pieces
variable [DecidableEq V] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
    {x : V → E} {u : Eˣ} {a : α → ℕ}

variable [LinearOrder ι] {S : Matrix ι ι E}
    {m q : ℕ}

/-- The sum of a character vector and its reversal, with the
cohomological Frobenius operator before the common Tate twist. -/
structure RealAction (S : Matrix ι ι E) (u : Eˣ)
    (a : α → ℕ) (n : Bool × α → ℕ) (m q : ℕ) where
  V : Type u
  [fin : Fintype V]
  [dec : DecidableEq V]
  ρ : α →* Matrix V V E
  χ : α →* Eˣ
  exponent : ∀ g, χ g⁻¹ = u ^ a g
  rev : Reversal ρ χ
  Φ : Matrix V V E
  lefschetz : ∀ g, (n g : E) =
    ∑ i ∈ Finset.range (m-2+1), (q:E)^i - Matrix.trace (rev.automorphism g * Φ)
  j : Matrix V ι E
  faithful : Function.Injective j.mulVec
  character : ∀ x, rev.fixed x ↔ ∃ v, j *ᵥ v = x
  action : j * S = realTwist E m (Fintype.card ι) q • (Φ * j)

attribute [instance] RealAction.fin RealAction.dec

def RealAction.fibre [CharZero E] {n : Bool × α → ℕ} (C : RealAction S u a n m q) :
    Fibre S n (realWeight u a) (realTwist E m (Fintype.card ι) q) (m-2) q := by
  refine ⟨C.V,C.Φ,C.rev.automorphism,C.lefschetz,C.j,C.faithful,?_,?_,C.action⟩
  · rw [C.rev.real_sum C.exponent]
    exact C.rev.idem
  intro x
  rw [C.rev.real_sum C.exponent,← C.character]
  exact ⟨fun h ↦ h ▸ C.rev.image x,C.rev.fixed_point⟩

end Middle
end SinglePlace
end BUFM.PositiveBG

end
end
