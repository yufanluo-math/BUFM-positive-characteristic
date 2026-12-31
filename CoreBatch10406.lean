import CoreBatch10280
import CoreBatch10310
import CoreBatch10350
import CoreBatch10309
import CoreBatch10276
import CoreBatch10397
import CoreBatch10399
import CoreBatch10389
import CoreBatch10393


-- Positive.FirstOrdinaryEntry
section


/-! # The first nonzero entry of a period column in a lower triangular basis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

variable {C : Type u} [Field C] (Y : GL ι C) (a : ι ≃ Fin (Fintype.card ι))

theorem first (j : ι) :
    ∃ t, Y.val t j ≠ 0 ∧ ∀ k, a k < a t → Y.val k j = 0 := by
  classical
  let U := Finset.univ.filter (fun t ↦ Y.val t j ≠ 0)
  obtain ⟨σ,hσ⟩ := transversal Y
  have hu : U.Nonempty := ⟨σ j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hσ j⟩⟩
  obtain ⟨t,ht,h⟩ := Finset.exists_min_image U a hu
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun k hk ↦ by
    by_contra h'
    exact not_le_of_gt hk (h k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))⟩

theorem entry {j t : ι} (h : ∀ k, a k < a t → Y.val k j = 0)
    (M : Matrix ι ι C) (α : C →+* C) (d : ι → C)
    (hl : ∀ k, a t < a k → M t k = 0)
    (he : M * α.mapMatrix Y.val = Y.val * diagonal d) :
    M t t * α (Y.val t j) = Y.val t j * d j := by
  have hj := congrArg (fun U : Matrix ι ι C ↦ U t j) he
  dsimp only at hj
  rw [Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_eq_single t] at hj
  · exact hj
  · intro k _ hk
    change M t k * α (Y.val k j) = 0
    rcases lt_or_gt_of_ne (a.injective.ne hk) with hkt|htk
    · rw [h k hkt,map_zero,mul_zero]
    · rw [hl k htk,zero_mul]
  · exact fun hn ↦ (hn (Finset.mem_univ _)).elim

end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.OrdinaryByFirstEntry
section






/-! # Reading every Hodge exponent from a triangular filtration -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 470000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

variable {K : Type u} [Field K] [NumberField K]

variable {ι : Type u} [Fintype ι] [LinearOrder ι]
variable {E : Type u} [Field E] [IsAlgClosed E] {κ : ℤ_[p] →+* E}
    {r : GK K →* GL ι E} {D : CompletionData κ} {τ : AlgebraicClosure K →+* E}

theorem in_range (ht : Tate.{u}) {b : ι → ℤ}
    (hb : D.BasisAt r τ b) (ho : OrdinaryExponents κ r) (j : ι) :
    ∃ i : Fin (Fintype.card ι), b j = i.val := by
  obtain ⟨v,hv⟩ := detect ht D τ
  obtain ⟨X,a,hl,hd⟩ := ho v
  let s := (MulAut.conj X⁻¹).toMonoidHom.comp r
  have hc : ∀ g, X⁻¹ * r g * (X⁻¹)⁻¹ = s g := fun _ ↦ rfl
  obtain ⟨S,Y,hY⟩ := Transport.basis hc hb
  obtain ⟨t,hy,hm⟩ := first Y a j
  refine ⟨(a t).rev,Eq.symm (sub_eq_zero.mp ?_)⟩
  apply hv S _ _ hy
  intro α ha hz hs g hg hi
  apply D.ratio
  let d : decomp v.w := ⟨g,inertia_le v.w hi⟩
  have he := (hY α ha hz hs).2 g hg
  have hs' : (s g).val = X.inv * (r g).val * X.val := by
    rw [← hc,inv_inv]
    rfl
  rw [hs'] at he
  have hp := entry Y a hm _ _ _ (fun k hk ↦ by
    change D.i ((X.inv * (r g).val * X.val) t k) = 0
    rw [hl d t k hk,map_zero]) he
  have hr := unitPower_rev (a t).rev
  rw [Fin.rev_rev] at hr
  change D.i ((X.inv * (r g).val * X.val) t t) * α (Y.val t j) = _ at hp
  rw [hd d hi t,hr] at hp
  exact hp

end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.RegularImpliesZeroWeight
section




/-! # Regularity and the full set of weight-zero Hodge numbers -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module IsLocalRing Primes Reduction
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 470000
variable {p : ℕ} [Fact p.Prime]
namespace Inertial

variable {K : Type u} [Field K] [NumberField K]

variable {ι : Type u} [Fintype ι] [LinearOrder ι]
variable {E : Type u} [Field E] [IsAlgClosed E] {κ : ℤ_[p] →+* E}
    {r : GK K →* GL ι E} {D : CompletionData κ} {τ : AlgebraicClosure K →+* E}

/-- Regularity turns the bounds supplied by the triangular basis into
an equality of multisets at every embedding. -/
theorem regular (ht : Tate.{u}) {Ω : Type u} [Field Ω] [CharZero Ω]
    {j : E →+* Ω} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}
    (ha : graded κ j r a) (hi : ∀ φ, Function.Injective (a φ))
    (ho : OrdinaryExponents κ r) : weightZero a := by
  obtain ⟨hj,B,hB⟩ := ha
  intro φ
  obtain ⟨τ,rfl⟩ := labels_cover hj φ
  choose f hf using in_range ht (hB τ) ho
  have hm : Function.Injective f := by
    intro i k h
    apply hi _
    rw [hf,hf,h]
  have hs := (Finite.injective_iff_surjective_of_equiv (Fintype.equivFin ι)).mp hm
  exact ⟨Equiv.ofBijective f ⟨hm,hs⟩,hf⟩

end Inertial
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.RescalingCrystallineColumnsByOnePeriodUnit
section


/-! # Frobenius on a rescaled comparison map -/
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

variable {k : Type v} [Field k] [Algebra k R] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Twisting
variable {Λ : ℤ → Set D} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {W : Type u} [AddCommGroup W] [Module k W]

variable (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

def adjust (z : Rˣ) := e.trans (LinearEquiv.smulOfUnit z)

theorem column (z : Rˣ) (x : V) : value (adjust e z) x = z.val • value e x := rfl

theorem value_smul (x : V) (a : K) :
    value e (a • x) = algebraMap K R a • value e x := by
  unfold value
  rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
    ← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]

theorem scaled {ψ ψ' : V → V} {φ : R →ₐ[k] R} (z : Rˣ) (a : K)
    (he : ∀ x, value e (ψ x) = push φ (value e x))
    (hψ : ∀ x, ψ' x = a • ψ x) (hφ : φ z.val = algebraMap K R a * z.val) (x : V) :
    value (adjust e z) (ψ' x) = push φ (value (adjust e z) x) := by
  have h : push φ (z.val • value e x) = φ z.val • push φ (value e x) :=
    operate_semi φ LinearMap.id _ _
  rw [column,column,hψ,value_smul,he,h,hφ,mul_smul,smul_comm]

end Twisting

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.CancellingTheTateFactorInTheRationalGaloisAction
section


/-! # Cancellation of the twist in the Galois condition -/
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

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Twisting
variable {Λ : ℤ → Set D} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {W : Type u} [AddCommGroup W] [Module k W]

omit [Algebra k K] in
theorem op_scaled (s : R →ₐ[k] R) (r r' : W →ₗ[k] W) (c : k)
    (hr : ∀ x, r' x = c • r x) (x : R ⊗[k] W) :
    operate s r' x = algebraMap k R c • operate s r x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,smul_zero]
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]
  | tmul b y =>
    rw [operate_tmul,hr,operate_tmul,← TensorProduct.smul_tmul,Algebra.smul_def,
      TensorProduct.smul_tmul',smul_eq_mul]

omit [Algebra k K] in
theorem invariant (s : R →ₐ[k] R) (r r' : W →ₗ[k] W) (c : kˣ) (z : Rˣ)
    (hr : ∀ x, r' x = (c⁻¹).val • r x)
    (hz : s z.val = algebraMap k R c.val * z.val)
    (x : R ⊗[k] W) (hx : operate s r x = x) :
    operate s r' (z.val • x) = z.val • x := by
  rw [operate_semi,hz,op_scaled s r r' _ hr,hx,← mul_smul,
    mul_comm _ z.val,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

end Twisting

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheFilteredComparisonAfterRescalingByAPeriod
section



/-! # Simultaneous translation of the Hodge and Frobenius data -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 159000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Twisting
variable {Λ : ℤ → Set D} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {W : Type u} [AddCommGroup W] [Module k W]


omit [Algebra k K] [Algebra K R] [Algebra K D] in
theorem ground_smul [Algebra k D] (i : R →ₐ[k] D) (a : R) (x : R ⊗[k] W) :
    push i (a • x) = i a • push i x := by
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul c y =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,map_tmul,AlgHom.toLinearMap_apply,
      map_mul,map_tmul,AlgHom.toLinearMap_apply,TensorProduct.smul_tmul',smul_eq_mul]


variable {σ : K ≃ₐ[k] K} {v : K → ℚ} {ψ ψ' : V → V}
    {P : Arithmetic L t σ v} {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}

theorem rescale (he : P.geometric ψ f e) (r : ℤ) (z : Rˣ) (a : K)
    (hψ : ∀ x, ψ' x = a • ψ x) (hφ : P.φ z.val = algebraMap K R a * z.val)
    (hz : ∀ j x, P.B.j z.val * x ∈ P.Λ j ↔ x ∈ P.Λ (j-r)) :
    P.geometric ψ' (fun j ↦ f (j-r)) (adjust e z) := by
  letI := scalarRing P.B.j k
  obtain ⟨hf,d,hd,hfil⟩ := he
  let zd := Units.map P.B.j.toMonoidHom z
  let j := overGround P.B.j k
  refine ⟨scaled e z a hf hψ hφ,d.trans (LinearEquiv.smulOfUnit zd),?_,?_⟩
  · intro x
    change P.B.j z.val • d (push P.B.j x) = push j (z.val • e x)
    rw [hd]
    exact (ground_smul j z.val (e x)).symm
  · intro n x
    change _ ↔ step P.Λ n (P.B.j z.val • d x)
    rw [step_shift (k:=k) r _ hz,shift (l:=P.B.i) (Λ:=P.Λ) f r n,hfil]

end Twisting

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.OneTatePeriodForTheDecompositionGroupAndBothPeriodRings
section


/-! # A Tate unit before choosing a projector or a twist -/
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

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Twisting
variable {Λ : ℤ → Set D} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {W : Type u} [AddCommGroup W] [Module k W]

variable {p : ℕ} [Fact p.Prime] [Group G]
    (Z : RationalPeriods ℚ_[p] G) (χ : G →* ℚ_[p]ˣ)
    (φ : Z.R →ₐ[ℚ_[p]] Z.R) (b : Z.R →+* D)

structure Tate (Λ : ℤ → Set D) where
  z : Z.Rˣ
  galois : ∀ g, Z.σ g z.val = algebraMap ℚ_[p] Z.R (χ g).val * z.val
  frobenius : φ z.val = algebraMap ℚ_[p] Z.R p * z.val
  filtration : ∀ j x, b z.val * x ∈ Λ j ↔ x ∈ Λ (j-1)

variable {Z χ φ b}
theorem Tate.shifted (H : Tate Z χ φ b Λ) (r j : ℤ) (x : D) :
    b (H.z ^ r).val * x ∈ Λ j ↔ x ∈ Λ (j-r) := by
  let z := Units.map b.toMonoidHom H.z
  have he : b (H.z ^ r).val = (b H.z.val) ^ r := by
    change (Units.map b.toMonoidHom (H.z ^ r)).val = z.val ^ r
    rw [map_zpow,Units.val_zpow_eq_zpow_val]
  rw [he]
  exact power_shift _ z.ne_zero H.filtration r j x

theorem Tate.power (H : Tate Z χ φ b Λ) (r : ℤ) :
    φ (H.z ^ r).val = algebraMap ℚ_[p] Z.R ((p:ℚ_[p]) ^ r) * (H.z ^ r).val := by
  let q : ℚ_[p]ˣ := Units.mk0 p (by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero)
  exact mapped_powers φ H.z q H.frobenius r

end Twisting

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.SpecializingThePeriodFactorOfARationalTensor
section


/-! # Specialization on the period factor of a rational comparison -/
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

def symbol (τ : D →ₗ[k] B) : (D ⊗[k] W) →ₗ[k] (B ⊗[k] W) :=
  TensorProduct.map τ LinearMap.id

theorem symbol_tmul (τ : D →ₗ[k] B) (a : D) (w : W) :
    symbol τ (a ⊗ₜ[k] w) = τ a ⊗ₜ[k] w := by
  rw [symbol,TensorProduct.map_tmul,LinearMap.id_apply]

theorem symbol_map (τ : D →ₗ[k] B) (b : W →ₗ[k] Y) (x : D ⊗[k] W) :
    symbol τ (b.baseChange D x) = b.baseChange B (symbol τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => rw [LinearMap.baseChange_tmul,symbol_tmul,symbol_tmul,LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem symbol_mem (τ : D →ₗ[k] B) {U : Submodule k W}
    {x : D ⊗[k] W} (hx : x ∈ U.baseChange D) : symbol τ x ∈ U.baseChange B := by
  let y := (Integral.inclusionIso D U).symm ⟨x,hx⟩
  have he : U.subtype.baseChange D y = x := Integral.inclusionIso_back U ⟨x,hx⟩
  rw [← he,symbol_map]
  generalize symbol τ y = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a u =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ u.property
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.InductionInAStepOfThePeriodFiltration
section



/-! # Induction by elementary tensors inside one step of a period filtration -/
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

variable [FiniteDimensional k W] {Λ : ℤ → Set D} {n : ℤ}

theorem on_step {x : D ⊗[k] W} (hx : step Λ n x) {P : D ⊗[k] W → Prop}
    (h₀ : P 0) (ha : ∀ y z, P y → P z → P (y+z))
    (ht : ∀ a ∈ Λ n, ∀ w : W, P (a ⊗ₜ[k] w)) : P x := by
  let b := (Module.finBasis k W).reindex (Equiv.ulift.{u}.symm)
  rw [← (b.baseChange D).sum_equivFun x]
  generalize (Finset.univ : Finset (ULift.{u} (Fin (finrank k W)))) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h₀
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ha _ _ ?_ ih
    rw [coordinate,Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    exact ht _ (hx _) _

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.LeadingCoefficientsAtAllIntegralStepsOfAFilteredField
section


/-! # Residues in all integer degrees of a filtered field -/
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

structure Leading (k : Type v) [Field k] {K L D : Type u} [Field K] [Field L]
    [Algebra K L] [Field D] [Algebra K D] [Algebra k D] (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (B : Type w) [Field B] [Algebra k B] [Algebra L B] where
  τ : ℤ → D →ₗ[k] B
  unit : τ 0 1 = 1
  base : ∀ x : k, algebraMap k D x ∈ Λ 0
  mul_mem : ∀ n (c : L) x, x ∈ Λ n → l c * x ∈ Λ n
  scalar : ∀ n (c : L) x, x ∈ Λ n → τ n (l c * x) = algebraMap L B c * τ n x
  vanish : ∀ n x, x ∈ Λ (n+1) → τ n x = 0
  pair : ∀ n x, x ∈ Λ (-n) → ∀ y ∈ Λ n, τ 0 (x*y) = τ (-n) x * τ n y

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.AParameterAndOneResidueMapForAllIntegralDegrees
section


/-! # A parameter and one residue map on the integral period algebra -/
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

structure Parameter (k : Type v) [Field k] {K L D : Type u} [Field K] [Field L]
    [Algebra K L] [Field D] [Algebra K D] [Algebra k D] (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (B : Type w) [Field B] [Algebra k B] [Algebra L B] where
  O : Subalgebra k D
  θ : O →ₐ[k] B
  t : D
  nz : t ≠ 0
  positive : t ∈ O
  zero : θ ⟨t,positive⟩ = 0
  field : ∀ a, ∃ x : O, x.val = l a ∧ θ x = algebraMap L B a
  filtration : ∀ n x, x ∈ Λ n ↔ t ^ (-n) * x ∈ O

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ProductsAndScalarsOnTensorSymbols
section


/-! # The residue of a rational tensor respects local scalars and complementary degrees -/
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

theorem Leading.mul (hx : step Λ n x) (c : L) :
    symbol (Q.τ n) (l c • x) = algebraMap L B c • symbol (Q.τ n) x := by
  refine on_step (P:=fun x ↦ symbol (Q.τ n) (l c • x) = algebraMap L B c • symbol (Q.τ n) x) hx ?_ ?_ ?_
  · simp
  · intro y z hy hz
    rw [smul_add,map_add,hy,hz,← smul_add,← map_add]
  · intro a ha w
    rw [TensorProduct.smul_tmul',smul_eq_mul,symbol_tmul,Q.scalar _ _ _ ha,
      symbol_tmul,TensorProduct.smul_tmul',smul_eq_mul]

theorem Leading.product (hx : step Λ n x) {a : D} (ha : a ∈ Λ (-n)) :
    symbol (Q.τ 0) (a • x) = Q.τ (-n) a • symbol (Q.τ n) x := by
  refine on_step (P:=fun x ↦ symbol (Q.τ 0) (a • x) = Q.τ (-n) a • symbol (Q.τ n) x) hx ?_ ?_ ?_
  · simp
  · intro y z hy hz
    rw [smul_add,map_add,hy,hz,← smul_add,← map_add]
  · intro b hb w
    rw [TensorProduct.smul_tmul',smul_eq_mul,symbol_tmul,Q.pair n a ha b hb,
      symbol_tmul,TensorProduct.smul_tmul',smul_eq_mul]

theorem Leading.next (hx : step Λ (n+1) x) : symbol (Q.τ n) x = 0 := by
  refine on_step (P:=fun x ↦ symbol (Q.τ n) x = 0) hx ?_ ?_ ?_
  · exact map_zero _
  · intro y z hy hz
    rw [map_add,hy,hz,zero_add]
  · intro a ha w
    rw [symbol_tmul,Q.vanish n a ha,zero_tmul]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ExtendingTheResidueLinearlyAcrossThePeriodField
section


/-! # A linear extension of the residue map and all normalized coefficients -/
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

theorem extension : ∃ u : D →ₗ[k] B, ∀ a : Q.O, u a.val = Q.θ a := by
  obtain ⟨u,hu⟩ := LinearMap.exists_extend (p:=Q.O.toSubmodule) Q.θ.toLinearMap
  exact ⟨u,fun a ↦ DFunLike.congr_fun hu a⟩

def residue : D →ₗ[k] B := Q.extension.choose

theorem inside (a : Q.O) : Q.residue a.val = Q.θ a := Q.extension.choose_spec a

theorem mul {x y : D} (hx : x ∈ Q.O) (hy : y ∈ Q.O) :
    Q.residue (x*y) = Q.residue x * Q.residue y := by
  let a : Q.O := ⟨x,hx⟩
  let b : Q.O := ⟨y,hy⟩
  change Q.residue (a*b).val = Q.residue a.val * Q.residue b.val
  rw [Q.inside,Q.inside,Q.inside,map_mul]

def coefficient (n : ℤ) : D →ₗ[k] B :=
  Q.residue.comp (LinearMap.mul k D (Q.t ^ (-n)))

theorem coefficient_apply (n : ℤ) (x : D) :
    Q.coefficient n x = Q.residue (Q.t ^ (-n) * x) := rfl

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ThePeriodSymbolOnEachFilteredSubspace
section




/-! # From each filtered subspace to its leading coefficient -/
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

omit [FiniteDimensional k W] in
include Q hd in
theorem symbol_step {y : L ⊗[K] V} (hy : y ∈ f n) : step Λ n (d (push l y)) := by
  apply (hd n _).mp
  apply Submodule.subset_span
  exact ⟨n,1,by rw [sub_self,← map_one (algebraMap k D)]; exact Q.base _,
    y,hy,one_smul _ _⟩

variable [Module L (B ⊗[k] W)] [IsScalarTower L B (B ⊗[k] W)]

def Leading.onFiltration (hh : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y)) (n : ℤ) : f n →ₗ[L] (B ⊗[k] W) where
  toFun y := symbol (Q.τ n) (d (push l y.val))
  map_add' x y := by simp only [Submodule.coe_add,push,map_add]
  map_smul' c y := by
    rw [Submodule.coe_smul_of_tower,Canonical.push_smul,map_smul,
      Q.mul (symbol_step Q hh y.property),IsScalarTower.algebraMap_smul]
    rfl

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ResiduesOfScalarsInTheLocalCoefficientField
section


/-! # The chosen embedding of the local field on every graded piece -/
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

theorem filtration_zero (x : D) : x ∈ Λ 0 ↔ x ∈ Q.O := by
  rw [Q.filtration,neg_zero,zpow_zero,one_mul]

theorem coefficient_zero (x : D) : Q.coefficient 0 x = Q.residue x := by
  rw [Q.coefficient_apply,neg_zero,zpow_zero,one_mul]

theorem residue_one : Q.residue 1 = 1 := by
  exact (Q.inside (1 : Q.O)).trans (map_one Q.θ)

theorem coefficient_scalar (n : ℤ) (a : L) (x : D) (hx : x ∈ Λ n) :
    l a * x ∈ Λ n ∧ Q.coefficient n (l a * x) =
      algebraMap L B a * Q.coefficient n x := by
  obtain ⟨w,hw,hw'⟩ := Q.field a
  rw [Q.filtration] at hx
  rw [Q.filtration,← hw,Q.coefficient_apply,Q.coefficient_apply,
    mul_left_comm (Q.t ^ (-n)) w.val,Q.mul w.property hx,Q.inside,hw']
  exact ⟨Q.O.mul_mem w.property hx,rfl⟩

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ComplementaryDegreesAndTermsOfHigherOrder
section


/-! # Complementary degrees and terms of higher order for one residue map -/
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

theorem vanish (n : ℤ) (x : D) (hx : x ∈ Λ (n+1)) :
    Q.coefficient n x = 0 := by
  have ht : Q.residue Q.t = 0 := (Q.inside ⟨Q.t,Q.positive⟩).trans Q.zero
  have h : Q.t ^ (-n) = Q.t * Q.t ^ (-(n+1)) := by
    conv_rhs => lhs; rw [← zpow_one Q.t]
    rw [← zpow_add₀ Q.nz]
    congr 1
    omega
  rw [Q.coefficient_apply,h,mul_assoc,Q.mul Q.positive ((Q.filtration _ _).mp hx),ht,zero_mul]

theorem pair (n : ℤ) (x : D) (hx : x ∈ Λ (-n)) (y : D) (hy : y ∈ Λ n) :
    Q.coefficient 0 (x*y) = Q.coefficient (-n) x * Q.coefficient n y := by
  rw [Q.coefficient_zero,Q.coefficient_apply,Q.coefficient_apply,
    ← Q.mul ((Q.filtration _ _).mp hx) ((Q.filtration _ _).mp hy),mul_mul_mul_comm,
    ← zpow_add₀ Q.nz,neg_add_cancel,zpow_zero,one_mul]

def leading : Leading k l Λ B where
  τ := Q.coefficient
  unit := (Q.coefficient_zero 1).trans Q.residue_one
  base a := (Q.filtration_zero _).mpr (Q.O.algebraMap_mem a)
  mul_mem n c x hx := (Q.coefficient_scalar n c x hx).1
  scalar n c x hx := (Q.coefficient_scalar n c x hx).2
  vanish := Q.vanish
  pair := Q.pair

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
