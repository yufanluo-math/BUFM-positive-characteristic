import CoreBatch10329
import CoreBatch10335
import CoreBatch10290
import CoreBatch00732
import CoreBatch00734
import CoreBatch10283
import CoreBatch10334
import CoreBatch10333
import CoreBatch10332
import CoreBatch10284


-- Positive.SlideNilpotentPowers
section



/-! # Descending on the degree of a mixed product of two nilpotents -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000


def AboveDegree (X Y : Square n) (d : ℕ) :=
  ∀ i j : ℕ, d ≤ i+j → X^(i+1) * Y^j = X^i * Y^(j+1)

theorem start (hX : X^i = 0) (hY : Y^j = 0) : AboveDegree X Y (i+j) := by
  intro a b h
  by_cases ha : i ≤ a
  · rw [pow_eq_zero_of_le (by omega : i ≤ a+1) hX,pow_eq_zero_of_le ha hX,zero_mul,zero_mul]
  rw [pow_eq_zero_of_le (by omega : j ≤ b) hY,pow_eq_zero_of_le (by omega : j ≤ b+1) hY,
    mul_zero,mul_zero]

theorem slide (h : AboveDegree X Y d) (hle : d+1 ≤ i+j+k) :
    X^(i+k) * Y^j = X^i * Y^(j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc i k 1,h (i+k) j (by omega),ih (j:=j+1) (by omega)]
    rw [show j+1+k=j+(k+1) by omega]
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.MixedExponentialTerms
section


/-! # Matching every term of degree at least two in a truncated exponential -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000


theorem shift_tail (h : AboveDegree X Y (d+1)) (hle : d ≤ i+j) :
    X^i * (X*(X*tail X)) * Y^j = X^i * (Y*(Y*tail Y)) * Y^j := by
  simp only [tail,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have ht := slide (i:=i) (j:=j) (k:=l+2) h (by omega)
  rw [Nat.add_comm j,pow_add X i,pow_add Y (l+2),← mul_assoc] at ht
  simp only [pow_succ' _ (l+1),pow_succ' _ l] at ht
  exact congrArg (fun M : Square n ↦ ((Nat.factorial (l+2) : ℂ)⁻¹) • M) ht

theorem descend (he : series X = series Y) (h : AboveDegree X Y (d+1)) :
    AboveDegree X Y d := by
  intro i j hle
  have ht := congrArg (fun Z ↦ X^i * Z * Y^j) he
  simp only [series,mul_add,mul_one,add_mul,shift_tail h hle] at ht
  rw [pow_succ,pow_succ',← mul_assoc]
  exact add_right_cancel (add_left_cancel ht)
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.ExponentialInjectivity
section


/-! # Injectivity of the specified truncated exponential on all nilpotent matrices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000


theorem injective (hX : IsNilpotent X) (hY : IsNilpotent Y) (he : series X = series Y) :
    X = Y := by
  obtain ⟨i,hi⟩ := hX
  obtain ⟨j,hj⟩ := hY
  have aux (d : ℕ) : AboveDegree X Y d → AboveDegree X Y 0 := by
    induction d with
    | zero => exact id
    | succ d ih => exact fun h ↦ ih (descend he h)
  have ht := aux _ (start hi hj) 0 0 le_rfl
  simpa only [zero_add,pow_zero,pow_one,one_mul,mul_one] using ht

theorem unit (hX : IsNilpotent X) : IsUnit (series X) := by
  unfold series
  have hc : Commute X (1 + X * tail X) :=
    (Commute.one_right X).add_right ((Commute.refl X).mul_right (commutes X))
  exact (hc.isNilpotent_mul_left hX).isUnit_one_add
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.ConjugatingExponential
section


/-! # Conjugation and rescaling of a nilpotent exponential -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000


theorem conj_smul (z : ℂ) (B : GL (Fin n) ℂ) (X : Square n) :
    conjugation B (z • X) = z • conjugation B X := by
  change B.val * (z • X) * B⁻¹.val = z • (B.val * X * B⁻¹.val)
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem conj_series (B : GL (Fin n) ℂ) (X : Square n) :
    conjugation B (series X) = series (conjugation B X) := by
  simp only [series,tail,map_add,map_one,map_mul,map_sum,map_pow,conj_smul]

theorem from_powers (hX : IsNilpotent X) (hY : IsNilpotent Y)
    (hk : 0 < k) (he : conjugation B (series ((k:ℂ) • X)) = series ((k:ℂ) • Y)) :
    conjugation B X = Y := by
  rw [conj_series,conj_smul] at he
  have h := injective ((hX.map (conjugation B)).smul _) (hY.smul _) he
  exact smul_right_injective _ (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0) h
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.KillInertialParts
section


/-! # Comparison after killing both finite parts and a finite-order character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}


def TorsionOn (f : G →* GL (Fin n) ℂ) := ∀ g, IsOfFinOrder (f g)

def Coincide (B : GL (Fin n) ℂ) (α β : G →* GL (Fin n) ℂ)
    (τ σ : G →* Multiplicative ℂ) (X Y : Square n) (χ : G →* ℂˣ) :=
  ∀ g, (χ g).val • conjugation B ((α g).val * series ((τ g).toAdd • X)) =
    (β g).val * series ((σ g).toAdd • Y)

theorem common_power (ha : TorsionOn α) (hb : TorsionOn β) (hc : ∀ g, IsOfFinOrder (χ g))
    (g : G) : ∃ m : ℕ, 0 < m ∧ α (g^m) = 1 ∧ β (g^m) = 1 ∧ χ (g^m) = 1 := by
  obtain ⟨a,ha,he⟩ := (ha g).exists_pow_eq_one
  obtain ⟨b,hb,hf⟩ := (hb g).exists_pow_eq_one
  obtain ⟨c,hc,hg⟩ := (hc g).exists_pow_eq_one
  refine ⟨a*b*c,by positivity,?_,?_,?_⟩
  · rw [map_pow,pow_mul,pow_mul,he,one_pow,one_pow]
  · rw [map_pow,mul_comm a b,pow_mul,pow_mul,hf,one_pow,one_pow]
  · rw [map_pow,mul_comm _ c,pow_mul,hg,one_pow]

theorem on_scalars (h : Coincide B α β τ σ X Y χ)
    (ha : TorsionOn α) (hb : TorsionOn β) (hc : ∀ g, IsOfFinOrder (χ g))
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (g : G) :
    conjugation B ((τ g).toAdd • X) = (σ g).toAdd • Y := by
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := common_power ha hb hc g
  have hh := h (g^k)
  rw [h₁,h₂,h₃,Units.val_one,Units.val_one,one_mul,one_mul,one_smul,
    map_pow τ,map_pow σ,toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul,MulAction.mul_smul,MulAction.mul_smul] at hh
  exact from_powers (hX.smul _) (hY.smul _) hk hh
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.SeparateInertiaOperators
section



/-! # Recovering the finite part and monodromy independently from inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}


theorem simultaneous (hτ : τ ≠ 1) (hσ : σ ≠ 1) :
    ∃ g, (τ g).toAdd ≠ 0 ∧ (σ g).toAdd ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, (τ a).toAdd ≠ 0 := by
    by_contra! he
    exact hτ (MonoidHom.ext fun g ↦ Multiplicative.toAdd.injective (he g))
  obtain ⟨b,hb⟩ : ∃ b, (σ b).toAdd ≠ 0 := by
    by_contra! he
    exact hσ (MonoidHom.ext fun g ↦ Multiplicative.toAdd.injective (he g))
  by_cases hc : (σ a).toAdd = 0
  swap
  · exact ⟨a,ha,hc⟩
  by_cases hd : (τ b).toAdd = 0
  swap
  · exact ⟨b,hd,hb⟩
  exact ⟨a*b,by rwa [map_mul,toAdd_mul,hd,add_zero],by rwa [map_mul,toAdd_mul,hc,zero_add]⟩

theorem monodromy (h : Coincide B α β τ σ X Y χ)
    (ha : TorsionOn α) (hb : TorsionOn β) (hc : ∀ g, IsOfFinOrder (χ g))
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (hτ : τ ≠ 1) (hσ : σ ≠ 1) :
    Satake.Transport X Y := by
  obtain ⟨g,hg,hg'⟩ := simultaneous hτ hσ
  let c := Units.mk0 (σ g).toAdd hg'
  have he := on_scalars h ha hb hc hX hY g
  rw [conj_smul] at he
  refine ⟨c⁻¹ * Units.mk0 (τ g).toAdd hg,B,?_⟩
  change Y = (c.inv * (τ g).toAdd) • conjugation B X
  rw [MulAction.mul_smul,he,smul_smul,show c.inv*(σ g).toAdd=1 from c.inv_val,one_smul]

theorem finite_part (h : Coincide B α β τ σ X Y χ)
    (ha : TorsionOn α) (hb : TorsionOn β) (hc : ∀ g, IsOfFinOrder (χ g))
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (g : G) :
    (β g).val = (χ g).val • conjugation B (α g).val := by
  apply (unit (hY.smul (σ g).toAdd)).mul_right_cancel
  have he := h g
  rw [map_mul,conj_series,on_scalars h ha hb hc hX hY,← Matrix.smul_mul] at he
  exact he.symm
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.ChangeInertialBases
section


/-! # The change of coordinates between two inertial comparisons -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}


theorem conjugation_mul (A B : GL (Fin n) ℂ) (X : Square n) :
    conjugation (A*B) X = conjugation A (conjugation B X) := by
  change (A*B).val * X * (A*B)⁻¹.val = A.val * (B.val * X * B⁻¹.val) * A⁻¹.val
  simp only [Units.val_mul,_root_.mul_inv_rev,Matrix.mul_assoc]

theorem conjugation_cancel (A : GL (Fin n) ℂ) (X : Square n) :
    conjugation A⁻¹ (conjugation A X) = X := (conjugation A).symm_apply_apply X

theorem change_bases {F D : G → Square n} {A C : GL (Fin n) ℂ}
    (hf : ∀ g, conjugation A (F g) = (α g).val * series ((τ g).toAdd • X))
    (hd : ∀ g, conjugation C (D g) = (β g).val * series ((σ g).toAdd • Y))
    (he : ∀ g, D g = (χ g).val • conjugation B (F g)) :
    Coincide (C*B*A⁻¹) α β τ σ X Y χ := by
  intro g
  rw [← hf,← hd,he,conj_smul,conjugation_mul,conjugation_cancel,conjugation_mul]
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.WeilBasisAtComparison
section



/-! # Transporting a conjugacy and a scalar through a coefficient comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}


def change (c : Coefficient.Comparison V.D) (P : GL ι (Closure V.D)) :=
  Units.map (raw (ι:=ι) c.j.symm).toMonoidHom P

theorem raw_conjugate (c : Coefficient.Comparison V.D) (P T : GL ι (Closure V.D)) :
    transported c (P*T*P⁻¹) = conjugation (change c P) (transported c T) := by
  change raw c.j.symm (P.val*T.val*P⁻¹.val) =
    raw c.j.symm P.val * raw c.j.symm T.val * raw c.j.symm P⁻¹.val
  rw [map_mul,map_mul]

theorem raw_scale (c : Coefficient.Comparison V.D) (z : ℂˣ) (T : GL ι (Closure V.D)) :
    transported c (scale (Units.map c.j.toMonoidHom z) T) = z.val • transported c T := by
  ext i j
  change c.j.symm (c.j z.val * T.val _ _) = z.val * c.j.symm (T.val _ _)
  rw [map_mul,c.j.symm_apply_apply]
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.TameAfterFiniteExtension
section




/-! # A nonzero additive tame coordinate stays nonzero in a finite Galois extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}

variable {K N : Type u} [Field K] [Field N] [Algebra N K] {Z : FieldView N K}
    {w : RootIdeal K} {a : RootIdeal N}
    {s : GK N →* GL ι (Closure V.D)} {r : GK K →* GL ι (Closure V.D)}
    {f : inertia w →* inertia a} {μ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    {ν : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X₀ Y₀ : Square (Fintype.card ι)}


theorem finite_order {U : Type v} [Group U] [TopologicalSpace G] [CompactSpace G]
    {l : G →* U} (hl : IsLocallyConstant l) (g : G) : IsOfFinOrder (l g) := by
  haveI : Finite l.range := hl.range_finite.to_subtype
  obtain ⟨m,hm,he⟩ := (isOfFinOrder_of_finite (l.rangeRestrict g)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg l.range.subtype he⟩

variable [NumberField N] [NumberField K] [IsGalois N K]

theorem power_in_range (Z : FieldView N K) (y : inertia (Z.pullPrime w)) :
    ∃ m : ℕ, 0 < m ∧ ∃ x, inertiaMap Z w x = y ^ m := by
  haveI := Completions.normal_range Z
  haveI := Z.finite
  let m := Z.emb.range.index
  obtain ⟨x,hx⟩ := Z.emb.range.pow_index_mem y.val
  have hi : InertiaAt (Z.pullPrime w) (Z.emb x) := by
    rw [hx]
    exact (y ^ m).property
  rw [Z.inert,Z.transfer_back] at hi
  exact ⟨m,Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,⟨x,hi⟩,Subtype.ext hx⟩

theorem restricted_tame (Z : FieldView N K) {l : inertia (Z.pullPrime w) →* Multiplicative ℂ}
    (hl : l ≠ 1) : l.comp (inertiaMap Z w) ≠ 1 := by
  intro he
  apply hl
  apply MonoidHom.ext
  intro y
  obtain ⟨m,hm,x,hx⟩ := power_in_range Z y
  have hh : l (inertiaMap Z w x) = 1 := DFunLike.congr_fun he x
  have hz := congrArg Multiplicative.toAdd hh
  rw [hx,map_pow,toAdd_pow,nsmul_eq_mul,toAdd_one] at hz
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hz).resolve_left
    (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0))
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.LocalCompatibilityByConjugacy
section


/-! # Restriction of the finite and nilpotent parts under a Galois change of base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}

variable {K N : Type u} [Field K] [Field N] [Algebra N K] {Z : FieldView N K}
    {w : RootIdeal K} {a : RootIdeal N}
    {s : GK N →* GL ι (Closure V.D)} {r : GK K →* GL ι (Closure V.D)}
    {f : inertia w →* inertia a} {μ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    {ν : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X₀ Y₀ : Square (Fintype.card ι)}

variable [NumberField N] [NumberField K]
    {μ₀ : inertia (Z.pullPrime w) →* GL (Fin (Fintype.card ι)) ℂ}


theorem local_restriction [IsGalois N K] (A : InertiaFormula c s μ₀ X₀)
    (D : InertiaFormula c r ν Y₀) (hμ : IsLocallyConstant μ₀) (hν : IsLocallyConstant ν)
    (hX : IsNilpotent X₀) (hY : IsNilpotent Y₀) (he : ∀ g, P * s (Z.emb g) * P⁻¹ = r g) :
    (∃ b : GL (Fin (Fintype.card ι)) ℂ, ∀ g, ν g = b * μ₀ (inertiaMap Z w g) * b⁻¹) ∧
      Satake.Transport X₀ Y₀ := by
  let B := D.basis * change c P * A.basis⁻¹
  have hh : Coincide B (μ₀.comp (inertiaMap Z w)) ν
      (A.tame.comp (inertiaMap Z w)) D.tame X₀ Y₀ 1 := by
    refine change_bases (F:=fun g ↦ transported c (s (Z.emb g.val)))
      (D:=fun g ↦ transported c (r g.val)) (fun g ↦ A.comparison (inertiaMap Z w g)) D.comparison ?_
    intro g
    dsimp only
    rw [← he,raw_conjugate,MonoidHom.one_apply,Units.val_one,one_smul]
  haveI := compact_inertia w
  haveI := compact_inertia (Z.pullPrime w)
  have h₁ : TorsionOn (μ₀.comp (inertiaMap Z w)) := fun g ↦ finite_order hμ _
  have h₂ : TorsionOn ν := finite_order hν
  have h₃ : ∀ g, IsOfFinOrder ((1 : inertia w →* ℂˣ) g) := fun _ ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1,one_pos,pow_one _⟩
  refine ⟨⟨B,fun g ↦ Units.ext ?_⟩,
    monodromy hh h₁ h₂ h₃ hX hY (restricted_tame Z A.nontrivial) D.nontrivial⟩
  have h := finite_part hh h₁ h₂ h₃ hX hY g
  rw [MonoidHom.one_apply,Units.val_one,one_smul] at h
  exact h
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.TwistLocalCompatibility
section


/-! # Finite-order twists preserve the local monodromy operator up to transport -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}

variable {K N : Type u} [Field K] [Field N] [Algebra N K] {Z : FieldView N K}
    {w : RootIdeal K} {a : RootIdeal N}
    {s : GK N →* GL ι (Closure V.D)} {r : GK K →* GL ι (Closure V.D)}
    {f : inertia w →* inertia a} {μ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    {ν : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X₀ Y₀ : Square (Fintype.card ι)}

variable [NumberField N] [NumberField K]
    {μ₀ : inertia (Z.pullPrime w) →* GL (Fin (Fintype.card ι)) ℂ}


omit [NumberField K] [Algebra N K] in
theorem local_twist {t : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}
    {ν₀ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    (A : InertiaFormula c s μ X₀) (D : InertiaFormula c t ν₀ Y₀)
    (hμ : IsLocallyConstant μ) (hν : IsLocallyConstant ν₀) (hη : IsLocallyConstant η)
    (hX : IsNilpotent X₀) (hY : IsNilpotent Y₀)
    (he : ∀ g, P * twist s ((Units.map c.j.toMonoidHom).comp η) g * P⁻¹ = t g) :
    Satake.Transport X₀ Y₀ := by
  let B := D.basis * change c P * A.basis⁻¹
  have hh : Coincide B μ ν₀ A.tame D.tame X₀ Y₀ (η.comp (inertia a).subtype) := by
    refine change_bases (A:=A.basis) (C:=D.basis) (B:=change c P)
      (α:=μ) (β:=ν₀) (τ:=A.tame) (σ:=D.tame) (X:=X₀) (Y:=Y₀)
      (χ:=η.comp (inertia a).subtype) (F:=fun g ↦ transported c (s g.val))
      (D:=fun g ↦ transported c (t g.val)) (fun g ↦ A.comparison g) (fun g ↦ D.comparison g) ?_
    intro g
    dsimp only
    rw [← he,raw_conjugate]
    change conjugation _ (transported c (scale (Units.map c.j.toMonoidHom (η g.val)) (s g.val))) = _
    rw [raw_scale,conj_smul]
    rfl
  haveI := compact_inertia a
  haveI := compact_galois (K:=N)
  exact monodromy hh (finite_order hμ) (finite_order hν)
    (fun g ↦ finite_order hη g.val) hX hY A.nontrivial D.nontrivial
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.OneBasisForTheFinitePartAndTheScaledMonodromy
section


/-! # Using the same change of basis for finite inertia and monodromy -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}


theorem scaled_in_the_given_basis (h : Coincide B α β τ σ X Y χ)
    (ha : TorsionOn α) (hb : TorsionOn β) (hc : ∀ g, IsOfFinOrder (χ g))
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (hτ : τ ≠ 1) (hσ : σ ≠ 1) :
    ∃ a : ℂˣ, Y = a.val • conjugation B X := by
  obtain ⟨g,hg,hg'⟩ := simultaneous hτ hσ
  let c := Units.mk0 (σ g).toAdd hg'
  have he := on_scalars h ha hb hc hX hY g
  rw [conj_smul] at he
  refine ⟨c⁻¹ * Units.mk0 (τ g).toAdd hg,?_⟩
  change Y = (c.inv * (τ g).toAdd) • conjugation B X
  rw [MulAction.mul_smul,he,smul_smul,show c.inv*(σ g).toAdd=1 from c.inv_val,one_smul]


end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}

variable {K N : Type u} [Field K] [Field N] [Algebra N K] {Z : FieldView N K}
    {w : RootIdeal K} {a : RootIdeal N}
    {s : GK N →* GL ι (Closure V.D)} {r : GK K →* GL ι (Closure V.D)}
    {f : inertia w →* inertia a} {μ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    {ν : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X₀ Y₀ : Square (Fintype.card ι)}

variable [NumberField N] [NumberField K]
    {μ₀ : inertia (Z.pullPrime w) →* GL (Fin (Fintype.card ι)) ℂ}


theorem restriction_in_one_basis [IsGalois N K] (A : InertiaFormula c s μ₀ X₀)
    (D : InertiaFormula c r ν Y₀) (hμ : IsLocallyConstant μ₀) (hν : IsLocallyConstant ν)
    (hX : IsNilpotent X₀) (hY : IsNilpotent Y₀) (he : ∀ g, P * s (Z.emb g) * P⁻¹ = r g) :
    ∃ b : GL (Fin (Fintype.card ι)) ℂ, (∀ g, ν g = b * μ₀ (inertiaMap Z w g) * b⁻¹) ∧
      ∃ a : ℂˣ, Y₀ = a.val • conjugation b X₀ := by
  let B := D.basis * change c P * A.basis⁻¹
  have hh : Coincide B (μ₀.comp (inertiaMap Z w)) ν
      (A.tame.comp (inertiaMap Z w)) D.tame X₀ Y₀ 1 := by
    refine change_bases (F:=fun g ↦ transported c (s (Z.emb g.val)))
      (D:=fun g ↦ transported c (r g.val)) (fun g ↦ A.comparison (inertiaMap Z w g)) D.comparison ?_
    intro g
    dsimp only
    rw [← he,raw_conjugate,MonoidHom.one_apply,Units.val_one,one_smul]
  haveI := compact_inertia w
  haveI := compact_inertia (Z.pullPrime w)
  have h₁ : TorsionOn (μ₀.comp (inertiaMap Z w)) := fun g ↦ finite_order hμ _
  have h₂ : TorsionOn ν := finite_order hν
  have h₃ : ∀ g, IsOfFinOrder ((1 : inertia w →* ℂˣ) g) := fun _ ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1,one_pos,pow_one _⟩
  refine ⟨B,(fun g ↦ Units.ext ?_),
    scaled_in_the_given_basis hh h₁ h₂ h₃ hX hY (restricted_tame Z A.nontrivial) D.nontrivial⟩
  have h := finite_part hh h₁ h₂ h₃ hX hY g
  rw [MonoidHom.one_apply,Units.val_one,one_smul] at h
  exact h

end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG

end
end


-- Positive.JointFamilies
section




/-! # Finite image from the geometric and automorphic inputs -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

def DyadicFamilies (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        Families Λ A₀ Y


variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀) (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (MB : Specialization.Approximation.{u})
    (D₀ : SymplecticFamilies A₀) (D₁ : DyadicFamilies Λ A₀)
    (G : OddCentered A₀ E) (H : DyadicCentered A₀ E)

include E A S T₀ MB D₁ in
theorem dyadic_of_families : DyadicTraceFibres A₀ := by
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  obtain ⟨hj,hu⟩ := (InductionDomain.cyclotomic V p).base_avoid Z
  have h := cyclotomic_start Y hp hn hF hc hi hr hj hu E.inertia
  exact Families.trace A₀ E A S T₀ MB hp hF
    (D₁ p n hp hn F hF hf φ c hc U V P Z hi hr Y) h

include L T C A S T₀ MB D₀ D₁ G H

theorem torsion_of_families : Torsion.{u,u} :=
  torsion_of_centered E L T A₀ C (D₀.specialize E)
    (dyadic_of_families E A₀ Λ A S T₀ MB D₁) G H

theorem away_of_families : Unramified.{u,u} :=
  away (torsion_of_families E L T A₀ C Λ A S T₀ MB D₀ D₁ G H)

end BUFM.PositiveBG

end
end


-- Positive.JointPackets
section



/-! # The geometric specialization and finite adelic spectra imply the arithmetic conclusions -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

def OddPackets (A₀ : Spectra.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), PacketObligation A₀ E Y

def DyadicPackets (A₀ : Spectra.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        PacketObligation A₀ E Y


variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀) (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (MB : Specialization.Approximation.{u})
    (D₀ : SymplecticFamilies A₀) (D₁ : DyadicFamilies Λ A₀)
    (G : OddPackets A₀ E) (H : DyadicPackets A₀ E)

include L T C A S T₀ MB D₀ D₁ G H

theorem torsion_of_packets : Torsion.{u,u} := by
  apply torsion_of_families E L T A₀ C Λ A S T₀ MB D₀ D₁
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact PacketObligation.centered A₀ E (G p n hp hn F hF hf φ c hc U V P Y)
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact PacketObligation.centered A₀ E (H p n hp hn F hF hf φ c hc U V P Z hi hr Y)

theorem away_of_packets : Unramified.{u,u} :=
  away (torsion_of_packets E L T A₀ C Λ A S T₀ MB D₀ D₁ G H)

end BUFM.PositiveBG

end
end


-- Positive.JointJacquet
section



/-! # Arithmetic conclusions using the inertial Jacquet comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

def OddJacquet (A₀ : Spectra.{u}) (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), JacquetObligation A₀ E L Y

def DyadicJacquet (A₀ : Spectra.{u}) (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        JacquetObligation A₀ E L Y


variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀) (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (MB : Specialization.Approximation.{u})
    (D₀ : SymplecticFamilies A₀) (D₁ : DyadicFamilies Λ A₀)
    (G : OddJacquet A₀ E L) (H : DyadicJacquet A₀ E L)

include L T C A S T₀ MB D₀ D₁ G H

theorem torsion_of_jacquet : Torsion.{u,u} := by
  apply torsion_of_packets E L T A₀ C Λ A S T₀ MB D₀ D₁
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact JacquetObligation.packets A₀ E L (G p n hp hn F hF hf φ c hc U V P Y)
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact JacquetObligation.packets A₀ E L (H p n hp hn F hF hf φ c hc U V P Z hi hr Y)

theorem away_of_jacquet : Unramified.{u,u} :=
  away (torsion_of_jacquet E L T A₀ C Λ A S T₀ MB D₀ D₁ G H)

end BUFM.PositiveBG

end
end


-- Positive.JointSpecialization
section



/-! # The symplectic construction and specialization assembled with the Jacquet argument -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (J : SymplecticSpecialization A₀) (K : DyadicTraceFibres A₀)
    (G : OddJacquet A₀ E L) (H : DyadicJacquet A₀ E L)


include L T C J K G H in
theorem torsion_from_specializations : Torsion.{u,u} := by
  apply torsion_of_centered E L T A₀ C J K
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact PacketObligation.centered A₀ E
      (JacquetObligation.packets A₀ E L (G p n hp hn F hF hf φ c hc U V P Y))
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact PacketObligation.centered A₀ E
    (JacquetObligation.packets A₀ E L (H p n hp hn F hF hf φ c hc U V P Z hi hr Y))

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (D₀ : SymplecticConstruction A₀) (D₁ : DyadicFamilies Λ A₀)
    (M : Specialization.Approximation.{u})


include L T C A S T₀ D₀ D₁ M G H

theorem torsion_of_construction : Torsion.{u,u} :=
  torsion_from_specializations E L T A₀ C (D₀.specialize E M)
    (dyadic_of_families E A₀ Λ A S T₀ M D₁) G H

theorem away_of_construction : Unramified.{u,u} :=
  away (torsion_of_construction E L T A₀ C G H Λ A S T₀ D₀ D₁ M)

end BUFM.PositiveBG

end
end
