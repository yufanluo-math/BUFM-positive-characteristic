import CoreBatch00738
import BUFM.AbsoluteCyclotomy
import CoreBatch00504
import BUFM.TameDescent
import BUFM.RelativeQuotient
import BUFM.FirstLayer
import CoreBatch00359
import CoreBatch00737
import CoreBatch00330


-- Positive.IntegralStalkAtFinitePrecision
section



/-! # Scalar extension of a continuous integral action at every finite precision -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair
open Matrix Module IsLocalRing Reduction Coefficient
universe u
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 280000
variable {p m : ℕ} [Fact p.Prime] {k : Type u} [Field k] [Finite k] [CharP k p]
    {N : Type u} [Field N] [NumberField N] {ζ : N}

open PadicInt

theorem digits (n : ℕ) : IsLocallyConstant (toZModPow n : ℤ_[p] → ZMod (p^n)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < (p : ℝ)^(-(n : ℤ)) by positivity)]
    with y hy
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow]
  rw [Metric.mem_ball,dist_eq_norm] at hy
  exact hy.le

variable {R W Γ : Type u} [CommRing R] [IsLocalRing R] [CharP (ResidueField R) p]
    [Fintype W] [DecidableEq W] [TopologicalSpace Γ]

theorem finite_precision (κ : ℤ_[p] →+* R) (s : Γ → Matrix W W ℤ_[p])
    (hs : ∀ i j, Continuous fun g ↦ s g i j) (n : ℕ) :
    IsLocallyConstant fun g ↦ (Polar.πn (maximalIdeal R) n).mapMatrix (κ.mapMatrix (s g)) := by
  let f := (Polar.πn (maximalIdeal R) n).comp κ
  have hf (x : ℤ_[p]) : f x = Coefficient.approx p R n x :=
    Coefficient.finite_scalar (Coefficient.p_power p R n) _ _ x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : ∀ᶠ y in nhds x, ∀ i j, toZModPow n (s y i j) = toZModPow n (s x i j) := by
    simp only [Filter.eventually_all]
    exact fun i j ↦ (IsLocallyConstant.iff_eventually_eq _).mp
      ((digits n).comp_continuous (hs i j)) x
  filter_upwards [h] with y hy
  apply Matrix.ext
  intro i j
  change f (s y i j) = f (s x i j)
  rw [hf,hf,Coefficient.approx,RingHom.comp_apply,RingHom.comp_apply]
  exact congrArg _ (hy i j)
end BUFM.PositiveBG.CharacterPair

end
end


-- Positive.AnyContinuousTameCoordinateDetectsTheChosenGenerator
section




/-! # A nonzero integral tame coordinate detects every topological generator after quotient -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 2300000

namespace CyclicInertia
variable {I G B : Type u} [Group I] [Group G] [Group B] {L : Type v} [Group L]
    {i : I →* G} {β : G →* B} {τ : I}

variable {p : ℕ} [Fact p.Prime] [TopologicalSpace G] [TopologicalSpace I]
    {a : I → ℤ_[p]}

theorem vanish (hβ : Tame.PrimeTo p β.ker) (π : β.ker →* I) (hc : Continuous π)
    (ha : Continuous a) (hadd : ∀ x y, a (x*y) = a x + a y) (x : β.ker) :
    a (π x) = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [map_zero]
  have hp (b : ZMod (p^m)) : p^m • b = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  apply hβ.vanish hp ((CharacterPair.digits m).comp_continuous (ha.comp hc)) _ x
  intro u v
  simp only [Function.comp_apply,map_mul,hadd,map_add]

theorem detects {u : I →* B} (hd : Dense (↑((Subgroup.zpowers (u τ)).comap u) : Set I))
    (ha : Continuous a) (hadd : ∀ x y, a (x*y) = a x + a y)
    (h₁ : ∃ x, a x = 1) (hk : ∀ x ∈ u.ker, a x = 0) : a τ ≠ 0 := by
  let f : I →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (a x))
    (fun x y ↦ congrArg Multiplicative.ofAdd (hadd x y))
  intro hτ
  have hT : f τ = 1 := congrArg Multiplicative.ofAdd hτ
  have he : (↑((Subgroup.zpowers (u τ)).comap u) : Set I) ⊆ {x | a x = 0} := by
    intro x hx
    obtain ⟨d,hd⟩ := Subgroup.mem_zpowers_iff.mp (show u x ∈ Subgroup.zpowers (u τ) from hx)
    have hf : f (x * (τ^d)⁻¹) = 1 := congrArg Multiplicative.ofAdd
      (hk _ (by rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hd,mul_inv_cancel]))
    rw [map_mul,map_inv,map_zpow,hT,one_zpow,inv_one,mul_one] at hf
    exact congrArg Multiplicative.toAdd hf
  obtain ⟨x,hx⟩ := h₁
  have hz : a x = 0 := closure_minimal he (isClosed_eq ha continuous_const) (hd x)
  exact one_ne_zero (hx.symm.trans hz)

end CyclicInertia
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.TheCongruenceKernelsOfAnIntegralMonodromyRepresentation
section


/-! # The decreasing family of congruence kernels separates the integral image -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair
open Matrix PadicInt
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
namespace Monodromy
variable {G W : Type u} [Group G] [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]
    (r : G →* Matrix W W ℤ_[p])

def reduced (n : ℕ) : G →* Matrix W W (ZMod (p^n)) :=
  ((toZModPow n).mapMatrix).toMonoidHom.comp r

abbrev finiteImage (n : ℕ) := G ⧸ (reduced r n).ker
abbrev image := G ⧸ r.ker

def project (n : ℕ) : G →* finiteImage r n := QuotientGroup.mk' _
def integral : G →* image r := QuotientGroup.mk' _

theorem mem (n : ℕ) (g : G) :
    g ∈ (reduced r n).ker ↔
      ∀ i j, toZModPow n (r g i j) = toZModPow n (r 1 i j) := by
  rw [MonoidHom.mem_ker,← map_one (reduced r n)]
  exact ⟨fun h i j ↦ congrArg (fun x : Matrix W W (ZMod (p^n)) ↦ x i j) h,Matrix.ext⟩

theorem antitone : Antitone (fun n ↦ (reduced r n).ker) := by
  intro m n h g hg
  refine (mem r m g).mpr (fun i j ↦ ?_)
  rw [← cast_toZModPow m n h,← cast_toZModPow m n h,(mem r n g).mp hg i j]

theorem detects (g : G) (h : ∀ n, g ∈ (reduced r n).ker) : g ∈ r.ker := by
  rw [MonoidHom.mem_ker,← map_one r]
  exact Matrix.ext fun i j ↦ ext_of_toZModPow.mp (fun n ↦ (mem r n g).mp (h n) i j)

end Monodromy
end BUFM.PositiveBG.CharacterPair

end
end


-- Positive.EachFiniteContinuousQuotientIsSeenAtOneMatrixPrecision
section



/-! # Cofinality in the topology of the integral monodromy quotient -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair
open Matrix PadicInt
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
namespace Monodromy
variable {G W : Type u} [Group G] [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]
    (r : G →* Matrix W W ℤ_[p])

variable [TopologicalSpace G]
    (hc : ∀ i j, Continuous (fun g ↦ r g i j))

include hc in
theorem closed_kernel (n : ℕ) : IsClosed ((reduced r n).ker : Set G) := by
  have he : IsLocallyConstant (reduced r n) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : ∀ᶠ y in nhds x, ∀ i j, toZModPow n (r y i j) = toZModPow n (r x i j) := by
      simp only [Filter.eventually_all]
      exact fun i j ↦ (IsLocallyConstant.iff_eventually_eq _).mp
        ((digits n).comp_continuous (hc i j)) x
    exact ht.mono fun _ h ↦ Matrix.ext h
  exact he.isClosed_fiber 1

variable [CompactSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
include hc in
theorem cofinal (U : OpenNormalSubgroup (image r)) :
    ∃ n : ℕ, (reduced r n).ker ≤ U.toSubgroup.comap (integral r) := by
  let D : Set G := (integral r ⁻¹' (U : Set (image r)))ᶜ
  let H : ℕ → Set G := fun n ↦ ((reduced r n).ker : Set G)ᶜ
  have hd : IsCompact D := (U.isOpen.preimage
    (show Continuous (integral r) from QuotientGroup.continuous_mk)).isClosed_compl.isCompact
  have he : D ⊆ ⋃ i, H i := by
    intro x hx
    by_contra hn
    have ht : ∀ n, x ∈ (reduced r n).ker := fun n ↦
      by_contra fun h ↦ hn (Set.mem_iUnion.mpr ⟨n,h⟩)
    apply hx
    change integral r x ∈ U
    have hx1 : integral r x = 1 := (QuotientGroup.eq_one_iff _).mpr (detects r x ht)
    rw [hx1]
    exact U.one_mem
  have hm : Monotone H := fun _ _ h ↦ Set.compl_subset_compl.mpr (antitone r h)
  obtain ⟨n,h⟩ := hd.elim_directed_cover H (fun i ↦ (closed_kernel r hc i).isOpen_compl)
    he hm.directed_le
  exact ⟨n,fun x hx ↦ by_contra fun h' ↦ h h' hx⟩

include hc in
theorem disconnected [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (image r) :=
  BUFM.Relative.disconnected r.ker (isClosed_eq (continuous_matrix hc) continuous_const)

end Monodromy
end BUFM.PositiveBG.CharacterPair

end
end


-- Positive.TheEntirePrincipalUnitImageAtItsLeastDepth
section



/-! # Compactness gives a simultaneous lift of all the digits in the principal image -/

noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {c : G}
    (δ : G →* ℤ) (ε : G →* ℤ_[p]ˣ)
theorem digit_equiv {x y : ℤ_[p]} {m : ℕ} :
    (p : ℤ_[p]) ^ m ∣ x - y ↔ toZModPow m x = toZModPow m y := by
  rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]

theorem powers_at_every_level {x z : ℤ_[p]ˣ} {ν : ℕ}
    (hn : RegularDepth p ν) (hz : First z.val ν) (hz' : (p : ℤ_[p]) ^ ν ∣ z.val - 1)
    (hx : (p : ℤ_[p]) ^ ν ∣ x.val - 1) (m : ℕ) :
    ∃ j : ℕ, toZModPow m ((z ^ j).val) = toZModPow m x.val := by
  let u := Units.coeHom ℤ_[p]
  let H := (red u ν).ker
  have hzH : z ∈ H := div_red.mp hz'
  have hxH : x ∈ H := div_red.mp hx
  let e := u.comp H.subtype
  have hl : powerLevel e ν := fun g ↦ (div_red (e:=u) (x:=g.val)).mpr g.prop
  obtain ⟨j,hj⟩ := First.level (e:=e) (z:=(⟨z,hzH⟩ : H)) hz hn hl ⟨x,hxH⟩ m
  refine ⟨j,?_⟩
  have he : red e m ((⟨z,hzH⟩ : H)^j) = red e m ⟨x,hxH⟩ := by
    rw [← one_mul (red e m _),← hj,← map_mul,inv_mul_cancel_right]
  exact he
end BUFM.PositiveBG.SignedCyclotomic
end


noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {c : G}
    (δ : G →* ℤ) (ε : G →* ℤ_[p]ˣ)
variable [TopologicalSpace G] [CompactSpace G]

theorem principal_image (he : Continuous ε)
    (h₀ : ∃ g, ε g ≠ 1) (h₂ : ∀ g, (p : ℤ_[p]) ^ 2 ∣ (ε g).val - 1) :
    ∃ ν ≥ 2, ∀ x : ℤ_[p]ˣ, x ∈ ε.range ↔ (p : ℤ_[p]) ^ ν ∣ x.val - 1 := by
  let e := (Units.coeHom ℤ_[p]).comp ε
  obtain ⟨g,hg⟩ := h₀
  have hn : e g ≠ 1 := fun h ↦ hg (Units.ext h)
  obtain ⟨ν,hν,hv,z,hz⟩ := least_layer (e:=e) ⟨g,hn⟩ (ν:=2) h₂
  refine ⟨ν,hν,fun x ↦ ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl⟩
    exact hv y
  intro hx
  let V := fun m : ℕ ↦ {g : G | toZModPow m (e g) = toZModPow m x.val}
  have hV : ∀ m, IsClosed (V m) := fun m ↦
    ((CharacterPair.digits (p:=p) m).comp_continuous (Units.continuous_val.comp he)).isClosed_fiber _
  have hm : ∀ m, V (m+1) ⊆ V m := fun m _ ha ↦
    digit_equiv.mp ((pow_dvd_pow _ (Nat.le_succ m)).trans (digit_equiv.mpr ha))
  have hs : ∀ m, (V m).Nonempty := by
    intro m
    obtain ⟨j,hj⟩ := powers_at_every_level (z:=ε z) ⟨by omega,fun _ ↦ hν⟩ hz (hv z) hx m
    rw [← map_pow] at hj
    exact ⟨z^j,hj⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    V hm hs (hV 0).isCompact hV
  exact ⟨a,Units.ext (PadicInt.ext_of_toZModPow.mp (Set.mem_iInter.mp ha))⟩
end BUFM.PositiveBG.SignedCyclotomic

end
end


-- Positive.AllArchimedeanPlacesInTheEulerFormula
section



/-! # The archimedean places represented by a full set of conjugations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction NumberField
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

namespace Sites
open Primes Primes.Catalogue Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
open scoped Classical
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

section
omit [NumberField K]

theorem all_real (R : Infinity K) : Completions.RealBase K := by
  intro ψ x
  obtain ⟨i,rfl⟩ := R.σ.surjective ψ
  obtain ⟨ι,hi,hg⟩ := (R.lift i).lift
  rw [← hi,← hg,AlgEquiv.commutes]

theorem real_embedding (R : Infinity K) (ψ : K →+* ℂ) : ComplexEmbedding.IsReal ψ :=
  ComplexEmbedding.isReal_iff.mpr (RingHom.ext (all_real R ψ))

def archimedean (R : Infinity K) : R.W ≃ InfinitePlace K where
  toFun i := InfinitePlace.mk (R.σ i)
  invFun v := R.σ.symm v.embedding
  left_inv i := by
    dsimp only
    rw [InfinitePlace.embedding_mk_eq_of_isReal (real_embedding R _),Equiv.symm_apply_apply]
  right_inv v := by
    dsimp only
    rw [Equiv.apply_symm_apply,InfinitePlace.mk_embedding]

def archGroup (R : Infinity K) (v : InfinitePlace K) : Subgroup (GK K) :=
  (R.lift ((archimedean R).symm v)).subgroup

def decomposition (v : InfinitePlace K) (H : Subgroup (GK K)) : Prop :=
  (∃ c : GK K, ∃ h : RealLift v.embedding c, H = h.subgroup) ∨ (v.IsComplex ∧ H = ⊥)

theorem archGroup_site (R : Infinity K) (v : InfinitePlace K) :
    decomposition v (archGroup R v) := by
  have e : R.σ ((archimedean R).symm v) = v.embedding := R.σ.apply_symm_apply _
  refine Or.inl ⟨_,e ▸ R.lift ((archimedean R).symm v),?_⟩
  rfl

end

end Sites
end BUFM.PositiveBG

end
end


-- Positive.EulerFromNormalizedArchimedeanAbsoluteValues
section


/-! # Milne, I, Theorem 5.1 with all normalized absolute values at infinity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction NumberField
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

namespace Sites
open Primes Primes.Catalogue Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
open scoped Classical
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The orders are written without denominators. At infinity use ordinary
invariants, with multiplicity two in the absolute value at a complex place. -/
def ArchEuler (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p →
    ∀ (d : InfinitePlace K → Subgroup (GK K)), (∀ v, decomposition v (d v)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (π : GK K →* G), Restricted S π →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action G M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      h₀ A * h₂ A * (∏ v : InfinitePlace K, Nat.card M ^ v.mult) =
        h₁ A * ∏ v : InfinitePlace K, h₀ (A.comp (π.comp (d v).subtype))

theorem normalized_product (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    (∏ v : InfinitePlace K, n ^ v.mult) = n ^ finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

omit [Fact p.Prime] in
theorem ArchEuler.global (h : ArchEuler K p) : GlobalEuler K p := by
  intro S hS hp R G _ _ _ _ π hπ b hb M _ _ A ha hm
  have e := h S hS hp (archGroup R) (archGroup_site R) π hπ b hb M A ha hm
  rw [normalized_product] at e
  refine e.trans (congrArg (h₁ A * ·) ?_)
  symm
  apply Fintype.prod_equiv (archimedean R)
  intro i
  exact congrArg (fun j ↦ h₀ (A.comp (atReal π R j)))
    ((archimedean R).symm_apply_apply i).symm

end Sites
end BUFM.PositiveBG

end
end


-- Positive.TheIndexOfTheOrderOfAPrimaryModule
section



/-! # Normalized finite absolute values on the order of a primary module -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction NumberField
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

namespace Sites
open Primes Primes.Catalogue Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
open scoped Classical
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open PlaceRing Completions Control

theorem primary_order {M : Type u} [AddCommGroup M] [Finite M] {b : ℕ}
    (h : ∀ x, p^b • x = (0 : M)) : ∃ r : ℕ, Nat.card M = p^r := by
  have hP : IsPGroup p (Multiplicative M) := by
    intro g
    refine ⟨b,?_⟩
    exact (ofAdd_nsmul (p^b) g.toAdd).symm.trans (congrArg Multiplicative.ofAdd (h _))
  exact (IsPGroup.iff_card (G:=Multiplicative M)).mp hP

theorem unit_modulus (v : Place K) (h : Primes.below v ≠ p) :
    modulus p (O v) = ⊤ := by
  by_contra hn
  have e := (ram_test v p 1).mpr (by
    rw [pow_one]
    exact IsLocalRing.le_maximalIdeal hn)
  rw [pow_one,extendsTo,rational,Ideal.map_span,Set.image_singleton,map_natCast,
    Ideal.span_singleton_le_iff_mem] at e
  exact (Primes.below_ne.mp h) e

theorem normalized_finite (v : Place K) (r : ℕ) :
    Nat.card (O v ⧸ modulus (p^r) (O v)) = (p^r) ^ localDegree p v := by
  have e : modulus (p^r) (O v) = modulus p (O v) ^ r := by
    rw [modulus,modulus,Nat.cast_pow,Ideal.span_singleton_pow]
  rw [e,localDegree]
  split_ifs with h
  · rw [modulus_exact v h,← pow_mul,power_count,norm_count,h,← pow_mul,← pow_mul]
    congr 1
    change _ = r * (ram v * (rational (Primes.below v)).inertiaDeg (idealOf v))
    rw [h]
    ac_rfl
  rw [unit_modulus _ h,Ideal.top_pow,pow_zero]
  exact Nat.card_unique

end Sites
end BUFM.PositiveBG

end
end


-- Positive.EulerFromTheNormalizedLocalIndex
section


/-! # Milne I, Theorem 2.8 with the reciprocal normalized absolute value -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction NumberField
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

namespace Sites
open Primes Primes.Catalogue Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
open scoped Classical
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open PlaceRing Completions Control

def NonarchEuler (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ (v : Place K) (w : RootIdeal K), Above w v →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action (decomp w) M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      h₁ A = h₀ A * h₂ A * Nat.card (O v ⧸ modulus (Nat.card M) (O v))

theorem NonarchEuler.finite (h : NonarchEuler K p) : FiniteEuler K p := by
  intro v w hw b hb M _ _ A hA hm
  obtain ⟨r,hr⟩ := primary_order hm
  rw [h v w hw b hb M A hA hm,hr,normalized_finite,mul_comm (h₀ A)]

end Sites
end BUFM.PositiveBG

end
end
