import CoreBatch18200
import CoreBatch19183
import CoreBatch10675
import CoreBatch10687
import CoreBatch10414
import CoreBatch00746
import CoreBatch00303
import GCrystal
import CoreBatch10663
import CoreBatch10564
import CoreBatch10622
import CoreBatch18190
import CoreBatch18213
import BrCupCover
import DPeriodConstBridge
import CoreBatch10684


-- RedKAlternating
section

/-! # Alternation through the quartic Kummer lift, including at two -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

namespace Root

theorem twice (Z : Root 2 K) (W : Root 4 K) (x : ZMod 4) :
    2 • W.coeff x = Z.coeff (x.val : ZMod 2) := by
  have he : W.z ^ 2 = Z.z :=
    (IsPrimitiveRoot.eq_neg_one_of_two_right
      (W.primitive.pow (by decide : 0 < 4) (rfl : 4 = 2 * 2))).trans
      Z.primitive.eq_neg_one_of_two_right.symm
  have hz : 2 • W.coeff 1 = Z.coeff 1 := by
    apply sc_injective
    rw [sc_smul,W.val,Z.val,show (1:ZMod 4).val = 1 by decide,show (1:ZMod 2).val = 1 by decide,pow_one,pow_one]
    rw [value,←map_pow,he]
    rfl
  have ht : x = x.val • (1 : ZMod 4) := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
  calc
    _ = 2 • W.coeff (x.val • (1 : ZMod 4)) := congrArg (fun t ↦ 2 • W.coeff t) ht
    _ = _ := by rw [map_nsmul,smul_comm,hz,←map_nsmul,nsmul_eq_mul,mul_one]

theorem reduce_two (Z : Root 2 K) (W : Root 4 K) (x : Kˣ) (g : GK K) :
    (Z.κ x).val g = (((W.κ x).val g).val : ZMod 2) := by
  let b := radical (n:=4) x
  have hb : 2 • (2 • b) = pointUnit x := by rw [←mul_smul];exact radical_spec (n:=4) x
  apply Z.injective
  rw [Z.κ_at x hb,←Z.twice W,W.κ_val,d₀,d₀,map_nsmul,nsmul_sub]

def half (x : ZMod 4) : ZMod 2 := ((x.val / 2 : ℕ) : ZMod 2)

theorem half_carry : ∀ x y : ZMod 4, (x.val : ZMod 2) * (y.val : ZMod 2) =
    half x + half y - half (x+y) := by decide

theorem self_two [CharZero K] (Z : Root 2 K) (W : Root 4 K) (a : Ch 2 (GK K)) :
    Primitive fun g h ↦ a.val g * a.val h := by
  obtain ⟨x,rfl⟩ := Z.κ_onto a
  refine ⟨half ∘ (W.κ x).val,(Ch.lc _).comp _,?_⟩
  intro g h
  simp only [Function.comp_apply,Ch.mul,Z.reduce_two W]
  exact half_carry _ _

theorem self_odd (hp : p ≠ 2) (a : Ch p (GK K)) :
    Primitive fun g h ↦ a.val g * a.val h := by
  have hn : (2 : ZMod p) ≠ 0 := by
    intro e
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by rw [Nat.cast_two];exact e)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  let f := fun x : ZMod p ↦ -(x^2)/2
  refine ⟨f ∘ a.val,(Ch.lc _).comp f,?_⟩
  intro g h
  simp only [Function.comp_apply,Ch.mul,f]
  field_simp
  ring
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedKLocalCup
section



/-! # Nondegeneracy and normalization of local cup products -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


theorem Root.alt [CharZero K] (Z : Root p K)
    (h : p = 2 → Nonempty (Root 4 K)) (φ : Br K →+ CompactSupport.Circle)
    (a : Ch p (GK K)) : Z.cup φ a a = 0 := by
  apply Z.index_of_primitive φ
  by_cases hp : p = 2
  · subst p
    exact self_two Z (h rfl).some a
  exact self_odd hp a

variable (D : BareSymbols (R:=R)) (I : CyclicInvariant D) (Z : Root p (FractionRing R))
    (h4 : p = 2 → Nonempty (Root 4 (FractionRing R)))

theorem separates_cup (a : Ch p G₀) (h : ∀ b, Z.cup I.inv a b = 0) : a = 0 := by
  apply Subtype.ext
  funext g
  obtain ⟨x,hx⟩ := test_full D a g
  exact neg_eq_zero.mp ((congrArg Neg.neg hx.symm).trans
    ((Z.artin_cup I.pair a x).symm.trans (h _)))

def localCup (D : BareSymbols (R:=R)) (I : CyclicInvariant D) (Z : Root p (FractionRing R))
    (h4 : p = 2 → Nonempty (Root 4 (FractionRing R))) : CupData p G₀ := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  exact
    { P := ⟨Z.cup I.inv,Z.alt h4 I.inv,separates_cup D I Z⟩
      exactClass := fun a b x y c h ↦ Z.classPrimitive I.inv I.inj (Cocy.cup a b) x y c h
      spans := Z.spans I.inv I.inj }

theorem oriented_cup (x : F₀ˣ) (g : G₀) (hg : projection _ g = D.finiteLaws.symbol.art x)
    (a : Ch p G₀) : (localCup D I Z h4).P.B a (Z.κ x) = Ch.eval g a * (-1) := by
  change Z.cup I.pair.inv a (Z.κ x) = _
  rw [Z.artin_cup I.pair,mul_neg,mul_one]
  exact congrArg (fun t ↦ -(factorChar a t).toAdd) hg.symm

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQCovariance
section

/-! # Conjugation on the Artin image of the upper primitive root -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


open LocalSymbols.Comparison

variable {m k : ℕ} {A : Orientation p m (FractionRing R)}
    (d : FiniteReciprocity.{u}) (B : LocalSymbols.Comparison.Over R)
local notation "L₀" => FractionRing B.S

theorem Apex.covariant (E : Apex A k) (hB : B.resHom.range = E.U) :
    letI := B.f.toAlgebra
    ∀ x : L₀ˣ, B.J.subfield x.val = E.t → ∀ γ : GK L₀,
      projection _ γ = artin d B.S x →
      ∃ δ : GK L₀, B.J.emb δ = E.y⁻¹ * B.J.emb γ * E.y ∧
        projection _ δ = artin d B.S (x/x^(p^m)) := by
  letI := B.f.toAlgebra
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI : FiniteDimensional F₀ L₀ := B.relative
  intro x hx γ hγ
  have hn : B.J.emb.range.Normal := by change B.resHom.range.Normal;rw [hB];exact E.normal
  obtain ⟨e,he⟩ := lift_normal B.J hn E.y
  obtain ⟨j,hj,he'⟩ := integral_action B e
  have hv : e ((x/x^(p^m)).val) = x.val := by
    apply B.J.subfield.injective
    change B.J.subfield (e ((x/x^(p^m)).val)) = B.J.subfield x.val
    rw [he,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,←div_eq_mul_inv,map_div₀,_root_.map_pow,hx,←E.motion]
    exact (actOn E.y).apply_symm_apply _
  exact ⟨_,shifted_emb B.J e E.y he γ,
    transfer_equiv d j e.toRingEquiv he' (shiftedView B.J e E.y he) x γ hγ (x/x^(p^m)) hv⟩

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQDerived
section


/-! # The cyclotomic abelianization relation on every finite test -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


open LocalSymbols.Comparison

variable {m k : ℕ} {A : Orientation p m (FractionRing R)}
    (d : FiniteReciprocity.{u}) (B : LocalSymbols.Comparison.Over R)
local notation "L₀" => FractionRing B.S

theorem finite_derived {G T : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group T] (f : G →* T) (hf : IsLocallyConstant f) (z : G) (hz : projection G z = 1) :
    f z ∈ ⁅f.range,f.range⁆ := by
  let C := ⁅f.range,f.range⁆
  have hm : commutator G ≤ C.comap f := by
    rw [←Subgroup.map_le_iff_le_comap]
    change (⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆).map f ≤ C
    rw [Subgroup.map_commutator,←MonoidHom.range_eq_map]
  have hc : IsClosed ((C.comap f) : Set G) :=
    isOpen_compl_iff.mp (hf (C : Set T)ᶜ)
  exact Subgroup.topologicalClosure_minimal _ hm hc
    ((QuotientGroup.eq_one_iff (N:=(commutator G).topologicalClosure) z).mp hz)

open Ordinary.Relation AtCoefficient.Demushkin.Primary in
theorem Apex.derived (E : Apex A k) (hB : B.resHom.range = E.U) :
    letI := B.f.toAlgebra
    ∀ x : L₀ˣ, B.J.subfield x.val = E.t → ∀ γ : GK L₀,
      projection _ γ = artin d B.S x → ∀ s : Test p G₀,
      s.f ((B.J.emb γ)^(p^m) * bracket (B.J.emb γ) E.y) ∈ ⁅E.U.map s.f,E.U.map s.f⁆ := by
  letI := B.f.toAlgebra
  haveI : IsTopologicalGroup (GK L₀) := top_group (K:=L₀)
  intro x hx γ hγ s
  obtain ⟨δ,he,hδ⟩ := E.covariant d B hB x hx γ hγ
  let b := γ^(p^m) * (γ⁻¹*δ)
  have hb : projection _ b = 1 := by
    unfold b
    rw [map_mul,map_mul,map_pow,map_inv,hγ,hδ,map_div,map_pow,div_eq_mul_inv]
    group
  let f := s.f.comp B.J.emb
  have hf : IsLocallyConstant f := s.locally.comp_continuous B.J.continuous
  have hr : f.range = E.U.map s.f := by
    rw [←hB]
    exact MonoidHom.range_comp _ _
  have h := finite_derived f hf b hb
  rw [hr] at h
  have hw : B.J.emb b = (B.J.emb γ)^(p^m) * bracket (B.J.emb γ) E.y := by
    unfold b
    rw [map_mul,map_pow,map_mul,map_inv,he,bracket]
    group
  rw [←hw]
  exact h

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQEigensystem
section


/-! # The cyclotomic eigensystem from finite reciprocity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


open LocalSymbols.Comparison

variable {m k : ℕ} {A : Orientation p m (FractionRing R)}
    (d : FiniteReciprocity.{u}) (B : LocalSymbols.Comparison.Over R)
local notation "L₀" => FractionRing B.S

theorem same_coordinates {z g : G₀} {w : TopologicalAbelianization G₀}
    (h : projection _ z = w^p * projection _ g) : Ch.eval (p:=p) z = Ch.eval g := by
  apply LinearMap.ext
  intro χ
  change (factorChar χ (projection _ z)).toAdd = (factorChar χ (projection _ g)).toAdd
  rw [h,map_mul,map_pow,toAdd_mul,toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,zero_add]

open Ordinary.Relation AtCoefficient.Demushkin.Primary in
theorem Apex.coherent (E : Apex A k) (hB : B.resHom.range = E.U)
    (g : G₀) (hg : projection _ g = artin d R A.ζ) :
    ∃ z ∈ E.U, Ch.eval (p:=p) z = Ch.eval g ∧ ∀ s : Test p G₀,
      s.f (z^(p^m) * bracket z E.y) ∈ ⁅E.U.map s.f,E.U.map s.f⁆ := by
  letI := B.f.toAlgebra
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI := FiniteDVR.is_local B.finite.to_isIntegral
  obtain ⟨x,hx,b,hb⟩ := E.norm B.J hB
  obtain ⟨γ,hγ⟩ := projection_onto L₀ (artin d B.S x)
  refine ⟨B.J.emb γ,hB.le ⟨γ,rfl⟩,?_,E.derived d B hB x hx γ hγ⟩
  apply same_coordinates (w:=artin d R b)
  exact (transfer d B.j B.f B.relative B.over B.J x γ hγ).trans
    (by rw [hb,map_mul,map_pow,hg])

theorem eigen (g : G₀) (hg : projection _ g = artin d R A.ζ) :
    Eigensystem (p^m) A.a (Ch.eval g) := by
  intro r
  obtain ⟨E⟩ := A.apex (r+1)
  obtain ⟨B,hB⟩ := LocalBrauer.model E.opened
  exact ⟨r+1,Nat.le_succ _,E.U,E.y,E.rung (Nat.succ_pos _),E.coherent d B hB g hg⟩

end BUFM.PositiveBG.ProPresentation
end

end


-- DualRank
section



/-! # Absolute degree-one characters and the oriented presentation over a model -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
open IsLocalRing Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 185000
variable {p m d : ℕ} [Fact p.Prime] {K : Type u} [Field K]

theorem Root.card_Ch [CharZero K] (Z : Root p K) :
    Nat.card (Ch p (GK K)) = (Deep.power p Kˣ).range.index := by
  let f : Kˣ →* Multiplicative (Ch p (GK K)) := MonoidHom.mk'
    (fun x ↦ .ofAdd (Z.κ x)) (fun x y ↦ congrArg _ (Z.κ_mul x y))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := Z.κ_onto y.toAdd
    exact ⟨x,congrArg Multiplicative.ofAdd hx⟩
  have he : (Deep.power p Kˣ).range = f.ker := by
    ext x
    change (∃ y : Kˣ, y^p = x) ↔ Multiplicative.ofAdd (Z.κ x) = 1
    rw [←Multiplicative.toAdd.injective.eq_iff,toAdd_ofAdd,toAdd_one,Z.κ_zero]
  rw [he,Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv]
  exact Nat.card_congr Multiplicative.ofAdd

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)

theorem char_count (Z : Root p (FractionRing R)) (hp : (p:R) ∈ maximalIdeal R)
    (hd : Nat.card (R ⧸ Ideal.span {(p:R)}) = p ^ d) :
    Nat.card (Ch p G₀) = p ^ (d + 2) := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI := BUFM.KernelSize.index_finite (pow_ne_zero 3
    (show (p:R) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne _)))
  rw [Z.card_Ch,Deep.split_index,Deep.units_index hp (NeZero.ne p),Deep.roots_equal,hd,
    Nat.card_eq_fintype_card,Z.primitive.card_rootsOfUnity,pow_add,pow_two]
  ac_rfl

theorem char_rank (Z : Root p (FractionRing R)) (hp : (p:R) ∈ maximalIdeal R)
    (hd : Nat.card (R ⧸ Ideal.span {(p:R)}) = p ^ d) :
    FiniteDimensional (ZMod p) (Ch p G₀) ∧ Module.finrank (ZMod p) (Ch p G₀) = d+2 := by
  have he := char_count Z hp hd
  haveI := Nat.finite_of_card_ne_zero (he.trans_ne (pow_ne_zero _ (NeZero.ne p)))
  haveI : FiniteDimensional (ZMod p) (Ch p G₀) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,ZMod.card] at he
  exact ⟨inferInstance,(Nat.pow_right_inj (Fact.out : p.Prime).two_le).mp he⟩

variable [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]

theorem on_model (D : FiniteReciprocity.{u}) (A : Orientation p m (FractionRing R))
    (hp : (p:R) ∈ maximalIdeal R) (hd : Nat.card (R ⧸ Ideal.span {(p:R)}) = p ^ d)
    (H : Type u) [Fintype H] (hH : Fintype.card H * 2 = d) :
    ∃ x : Letters H → Q p G₀, Presented p (relation H (p^m)) x := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  haveI : IsTopologicalGroup G₀ := top_group (K:=F₀)
  obtain ⟨hfin,hr⟩ := char_rank A.Z hp hd
  obtain ⟨g,hg⟩ := projection_onto F₀ (artin D R A.ζ)
  let I := LocalBrauer.cyclicInvariant D R
  exact criterion (localCup (D R) I A.Z A.fourth) A.depth.dv A.nonzero
    (oriented_cup (D R) I A.Z A.fourth A.ζ g hg)
    (eigen (A:=A) D g hg) (by rw [hr,hH])



end BUFM.PositiveBG.ProPresentation
end

end


-- DualTransport
section


/-! # Changing the ambient field in a marked pro-p presentation -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
open IsLocalRing Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 185000
variable {p m : ℕ} [Fact p.Prime] {K F : Type u} [Field K] [Field F]

theorem orientation_of (b : K ≃+* F) (hp : ∃ z : F, IsPrimitiveRoot z p)
    (hζ : ∃ z : F, IsPrimitiveRoot z (p^m))
    (hmax : ∀ n, (∃ z : F, IsPrimitiveRoot z (p^n)) → n ≤ m)
    (hne : p^m ≠ 2) : Nonempty (Orientation p m K) := by
  have hm : 0 < m := hmax 1 (by simpa using hp)
  obtain ⟨z,hz⟩ := hζ
  have h := hz.map_of_injective b.symm.injective
  exact ⟨⟨⟨hm,hne⟩,Units.mk0 _ (h.ne_zero (NeZero.ne _)),h,
    fun n ⟨a,ha⟩ ↦ hmax n ⟨b a,ha.map_of_injective b.injective⟩⟩⟩

variable [CharZero K] [CharZero F]
theorem galois_map (b : K ≃+* F) : Nonempty (GK K ≃ₜ* GK F) := by
  letI := b.toRingHom.toAlgebra
  haveI : Module.Finite K F := RingHom.Finite.of_surjective _ b.surjective
  let J : FieldView K F := ⟨IsAlgClosure.equiv K _ _⟩
  have hs : Function.Surjective J.emb := by
    intro g
    apply (J.mem_range g).mpr
    intro x
    obtain ⟨y,rfl⟩ : ∃ y : K, algebraMap K F y = x := b.surjective x
    rw [J.subfield.commutes,AlgEquiv.commutes]
  let E := MulEquiv.ofBijective J.emb ⟨J.injective,hs⟩
  haveI : CompactSpace (GK F) := compact_galois (K:=F)
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have h := (Continuous.homeoOfEquivCompactToT2 (f:=E.toEquiv) J.continuous).continuous_invFun
  exact ⟨⟨E.symm,h,J.continuous⟩⟩

theorem presentation_of {H : Type u} [Fintype H] (b : K ≃+* F)
    (h : ∃ x : Letters H → Q p (GK K), Presented p (relation H (p^m)) x) :
    ∃ x : Letters H → Q p (GK F), Presented p (relation H (p^m)) x := by
  obtain ⟨e⟩ := galois_map b
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := choose_representatives hx
  haveI : CompactSpace (GK F) := compact_galois (K:=F)
  exact ⟨_,(AtCoefficient.Demushkin.Relator.transport e hy).presentation⟩


end BUFM.PositiveBG.ProPresentation
end

end


-- DualPresentation
section



/-! # The local presentation theorem, derived from finite reciprocity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
open IsLocalRing Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 270000

theorem localPresentation (D : FiniteReciprocity.{u}) : LocalPresentation.{u} := by
  intro p _ F _ _ _ hp m hζ hmax hne H _ hH
  obtain ⟨S,_,_,_,_,_,_,⟨b⟩,hs,hd⟩ := Integers.integer_model p F
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  haveI : CharZero (FractionRing S) := IsFractionRing.charZero S
  obtain ⟨A⟩ := orientation_of b hp hζ hmax hne
  obtain ⟨C⟩ := Coefficient.comparison_exists S
  letI := Valued.mk' C.A.valuation
  letI := TopologicalSpace.induced (algebraMap S (Coefficient.Closure S)) inferInstance
  obtain ⟨hC,hT,hR,_⟩ := C.topology
  exact presentation_of b (on_model D A hs hd H hH)


#check localPresentation
end BUFM.PositiveBG.ProPresentation
end

end


-- GOrbitFamily
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

open BUFM.Periods.Specializations Filter

attribute [local instance] valuation_ground fractions_ground
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B]
local notation "S" => Sample (Inertial.O p) B

theorem tilt_congr {r r' : S → Ring p} (h : (tilts p B).valid r)
    (he : ∀ᶠ w in samples (Inertial.O p) B, r' w=r w) : (tilts p B).valid r' := by
  intro n
  obtain ⟨x,hx⟩ := h n
  exact ⟨x,(he.and hx).mono fun w ⟨e,h⟩ ↦ by dsimp only;rw [e];exact h⟩

theorem main_family (H : Curve (Inertial.O p) B) {x : S → disk p}
    (hx : (bounded p B).valid x) :
    ∃ r : S → Ring p, (tilts p B).valid r ∧
      ∀ w, (p:disk p) ∣ mainTerm p (piC p) (th p (repOf (r w)))-x w := by
  obtain ⟨y,hy⟩ := H.approx_root (Fact.out : p.Prime).two_le (disk_dense p) (piC p) hx
  obtain ⟨r,hr,h⟩ := tilt_lift H y
  let Good (w : S) (b : Ring p) :=
    (p:disk p) ∣ mainTerm p (piC p) (th p (repOf b))-x w
  have hg : ∀ᶠ w in samples (Inertial.O p) B, Good w (r w) := by
    refine (hy.and h).mono ?_
    rintro w ⟨he,ht⟩
    unfold Good
    rw [←sub_add_sub_cancel _ (mainTerm p (piC p) (alg p (w.2 y)))]
    exact dvd_add (mainTerm_diff p _ (entry _ _ ht)) he
  choose b hb using fun w ↦ disk_root (piC p) (x w)
  let f (w : S) := if Good w (r w) then r w else b w
  exact ⟨f,tilt_congr hr (hg.mono fun w hw ↦ if_pos hw),fun w ↦ by
    change Good w (f w)
    unfold f
    split
    · assumption
    exact hb w⟩

theorem tilts_later {r : S → Ring p} (hr : (tilts p B).valid r) (k : ℕ) :
    (tilts p B).valid (fun w ↦ later (r w) k) := fun n ↦ hr (n+k)

theorem orbit_teich (r : Ring p) (n : ℕ) :
    orbitA r n=input p (repOf (later (baseDigit p*r^p) n)) := by
  have he : starts r=repOf (baseDigit p*r^p) := by
    unfold starts unitDigit repOf
    rw [map_mul,map_pow]
  have hb := rep_back (baseDigit p*r^p) 1 n
  rw [pow_one,one_mul] at hb
  rw [orbitA,he,hb]

theorem orbit_family {r : S → Ring p} (hr : (tilts p B).valid r)
    {u : S → Acris p} (hu : ∀ w, OrbitSum p (startsFactor (r w)) (orbitA (r w)) (u w)) :
    (crystals p B).valid u := by
  have h₀ : (crystals p B).valid (fun w ↦ input p (repOf (r w))) :=
    crystal_input ((tilts p B).teich p hr)
  have h₁ : (crystals p B).valid (fun w ↦ startsFactor (r w)) :=
    (crystals p B).mul ((crystals p B).fixed _) ((crystals p B).pow ((crystals p B).pow h₀ p) p)
  have h₂ (n : ℕ) : (crystals p B).valid (fun w ↦ orbitA (r w) n) := by
    simp only [orbit_teich]
    exact crystal_input ((tilts p B).teich p (tilts_later ((tilts p B).mul
      ((tilts p B).fixed (baseDigit p)) ((tilts p B).pow hr p)) n))
  exact (crystal_reduction p).orbit (digits p B) (Fact.out : p.Prime).two_le
    (witt_tails p) (tilts p B).witt_closed h₁ h₂ hu



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- GFamilyLift
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

open BUFM.Periods.Specializations Filter

attribute [local instance] valuation_ground fractions_ground
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B]
local notation "S" => Sample (Inertial.O p) B

theorem family_step (H : Curve (Inertial.O p) B) (x : S → disk p)
    (hx : (bounded p B).valid x) :
    ∃ u : S → Acris p, (crystals p B).valid u ∧ ∃ y : S → disk p, (bounded p B).valid y ∧
      ∀ w, frobA p (u w)=(p:Acris p)*u w ∧
        residueA p (u w)=(p:disk p)^3*(x w-p*y w) := by
  obtain ⟨r,hr,h⟩ := main_family H hx
  choose u hu using fun w ↦ bounded_orbit (r w)
  have hv := orbit_family hr hu
  have h₀ (w : S) : (p:disk p)^4 ∣ residueA p (u w)-(p:disk p)^3*x w := by
    have he := (bounded_equations (r w) (hu w)).2
    rw [←sub_add_sub_cancel _ ((p:disk p)^3*mainTerm p (piC p) (th p (repOf (r w)))),
      ←mul_sub]
    apply dvd_add he
    rw [show (p:disk p)^4=(p:disk p)^3*p from pow_succ _ _]
    exact mul_dvd_mul_left _ (h w)
  obtain ⟨y,hy,he⟩ := Specializations.correct H (disk_reflects p) (disk_prime p)
    (f:=x) (g:=fun w ↦ residueA p (u w)) hx (crystal_residue hv) h₀
  exact ⟨u,hv,y,hy,fun w ↦ ⟨(bounded_equations _ (hu w)).1,he w⟩⟩

theorem family_lift (H : Curve (Inertial.O p) B) {x : S → disk p}
    (hx : (bounded p B).valid x) :
    ∃ u : S → Acris p, (crystals p B).valid u ∧
      ∀ w, frobA p (u w)=(p:Acris p)*u w ∧ residueA p (u w)=(p:disk p)^3*x w :=
  geometric_family (crystals p B) (bounded p B) (frobA p).toRingHom (residueA p)
    (separated_A p) (all_tails p) (disk_sep p) crystal_geometric (family_step H) hx


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- JRead
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

open BUFM.Periods.Specializations Filter

attribute [local instance] valuation_ground fractions_ground
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B]
local notation "S" => Sample (Inertial.O p) B

theorem xi_input_ne (p : ℕ) [Fact p.Prime] : inside p (ξ p) ≠ 0 := by
  intro h
  exact (reflected p).regular (congrArg (Odr p).subtype h)

def Reads (a : Acris p) (b : disk p) : Prop :=
  ∃ y : Odr p, toPlus p a = inside p (ξ p)*y ∧ res p y=b.val

theorem read_of_rep {a : Acris p} {u : Witt p}
    (h : (inside p (ξ p))^2 ∣ toPlus p a-inside p (ξ p*u)) : Reads a (th p u) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨inside p u+inside p (ξ p)*z,?_,?_⟩
  · rw [sub_eq_iff_eq_add'.mp hz,map_mul,mul_add,pow_two,mul_assoc]
  rw [map_add,map_mul,xi_res,zero_mul,add_zero]
  exact integral_res _

def readJet (p : ℕ) [Fact p.Prime] : Jet (residueA p) where
  graph := Reads
  res := by
    rintro x b ⟨z,hz,_⟩
    apply Subtype.ext
    change res p (toPlus p x)=0
    rw [hz,map_mul,xi_res,zero_mul]
  witness := by
    intro x hx
    obtain ⟨w,hw⟩ := mod_square x
    obtain ⟨r,rfl⟩ := (theta_kernel_iff w).mp ((mod_square_eq x w hw).symm.trans hx)
    exact ⟨_,read_of_rep hw⟩
  unique := by
    rintro x b c ⟨y,hy,hb⟩ ⟨z,hz,hc⟩
    have h := mul_left_cancel₀ (xi_input_ne p) (hy.symm.trans hz)
    exact Subtype.ext (hb.symm.trans ((congrArg (res p) h).trans hc))
  sub := by
    rintro x y b c ⟨z,hz,hb⟩ ⟨u,hu,hc⟩
    exact ⟨z-u,by rw [map_sub,hz,hu,mul_sub],by rw [map_sub,hb,hc];rfl⟩
  mul := by
    rintro a x b ⟨z,hz,hb⟩
    exact ⟨toPlus p a*z,by rw [map_mul,hz,mul_left_comm],by rw [map_mul,hb];rfl⟩

theorem read_family (H : Curve (Inertial.O p) B)
    (a : S → Acris p) (ha : (crystals p B).valid a)
    (h : ∀ w, residueA p (a w)=0) :
    ∃ f : S → disk p, (bounded p B).valid f ∧
      ∀ w, (readJet p).graph (a w) (f w) := by
  obtain ⟨y,hy,he⟩ := ha
  choose g hg using fun w ↦ (theta_kernel_iff (y w)).mp
    ((mod_square_eq _ _ (he w)).symm.trans (h w))
  have hv : (digits p B).valid (fun w ↦ ξ p*g w) := by rw [←funext hg];exact hy
  refine ⟨_,digit_residue (digit_divide H hv),?_⟩
  intro w
  apply read_of_rep
  rw [←hg]
  exact he w


theorem disk_tails (p : ℕ) [Fact p.Prime] : Tails p (disk p) := by
  intro a
  choose b hb using fun n ↦ (a n).property
  obtain ⟨x,hx⟩ := witt_tails p b
  refine ⟨fun n ↦ th p (x n),?_⟩
  intro n
  dsimp only
  rw [hx,map_add,map_mul,map_natCast,show th p (b n)=a n from Subtype.ext (hb n)]

variable {I : Type u} [Fintype I]
def slopeData (α : I → disk p) (v : I → Acris p)
    (h : ∑ i, residueA p (v i)*α i=0) : Slope p I (Acris p) (disk p) where
  F := (frobA p).toRingHom
  θ := residueA p
  J := readJet p
  α := α
  v := v
  rel := h

theorem disk_alternative (α : I → disk p) (v : I → Acris p)
    (h : ∑ i, residueA p (v i)*α i=0) :
    (slopeData α v h).Thin (alg p) ∨ (slopeData α v h).Full := by
  obtain ⟨B,i,H⟩ := generic_curve p
  letI := i
  exact (slopeData α v h).dichotomy (crystals p B) H (disk_dense p) (disk_prime p)
    (disk_sep p) (separated_A p) (disk_tails p) (all_tails p)
    (fun _ hx ↦ family_lift H hx) (read_family H)



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- BrCupCopies
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

namespace Copies
variable {I : Type u}

def diag (I : Type u) (A : CompactSupport.Action G M) : CompactSupport.Action G (I → M) where
  toFun g := AddMonoidHom.mk' (fun m i ↦ A g (m i))
    (fun _ _ ↦ funext fun _ ↦ map_add _ _ _)
  map_one' := AddMonoidHom.ext fun m ↦ funext fun i ↦ by
    change A 1 (m i) = m i
    rw [map_one,AddMonoid.End.one_apply]
  map_mul' g h := AddMonoidHom.ext fun m ↦ funext fun i ↦ act_mul A g h (m i)

lemma smooth (I : Type u) (ha : IsLocallyConstant A) : IsLocallyConstant (diag I A) :=
  ha.comp (fun z ↦ AddMonoidHom.mk' (fun m : I → M ↦ fun i ↦ z (m i))
    (fun _ _ ↦ funext fun _ ↦ map_add _ _ _))

def ι (i : I) : M →+ (I → M) := AddMonoidHom.mk' (fun x ↦ Pi.single (f:=fun _ ↦ M) i x)
  (fun x y ↦ Pi.single_add (f:=fun _ ↦ M) i x y)

def proj (i : I) : (I → M) →+ M := AddMonoidHom.mk' (fun x ↦ x i) fun _ _ ↦ rfl

lemma incl (A : CompactSupport.Action G M) (i : I) :
    LocalRank.Equivariant A (diag I A) (ι i) := by
  intro g x
  funext j
  change Pi.single (f:=fun _ ↦ M) i (A g x) j = A g (Pi.single (f:=fun _ ↦ M) i x j)
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

lemma project (A : CompactSupport.Action G M) (i : I) :
    LocalRank.Equivariant (diag I A) A (proj i) := fun _ _ ↦ rfl

variable [Fintype I]
def assemble (f : I → (M →+ N)) : (I → M) →+ N :=
  AddMonoidHom.mk' (fun x ↦ ∑ i, f i (x i)) (fun x y ↦ by
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

lemma at_single (f : I → (M →+ N)) (i : I) (x : M) :
    assemble f (ι i x) = f i x := by
  change (∑ j, f j (Pi.single (f:=fun _ ↦ M) i x j)) = _
  rw [Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  simp

lemma assemble_eq {f : I → (M →+ N)} (h : ∀ i, LocalRank.Equivariant A B (f i)) :
    LocalRank.Equivariant (diag I A) B (assemble f) := by
  intro g x
  change (∑ i, f i (A g (x i))) = B g (∑ i, f i (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i g _
lemma decomposition (x : HCThree (diag I A) Ω) :
    (∑ i, cov Ω (incl A i) (cov Ω (project A i) x)) = x := by
  let D := diag I A
  let E := invariants (dual D D)
  let a : I → E := fun i ↦ ⟨(ι i).comp (proj i),fixed_of_eq (A:=D) (B:=D)
    (fun g y ↦ incl A i g (y i))⟩
  let e : E := ⟨AddMonoidHom.id _, fixed_of_eq (A:=D) (B:=D) (fun _ _ ↦ rfl)⟩
  have h : ∑ i, a i = e := by
    apply Subtype.ext
    change E.subtype (∑ i, a i) = AddMonoidHom.id _
    rw [map_sum]
    apply AddMonoidHom.ext
    intro y
    rw [AddMonoidHom.finset_sum_apply]
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact Pi.single_eq_same (f:=fun _ ↦ M) j (y j)
    · intro i _ hi
      exact Pi.single_eq_of_ne (f:=fun _ ↦ M) (Ne.symm hi) (y i)
    simp
  calc
    _ = ∑ i, (ev3 Ω D D (a i)) x := Finset.sum_congr rfl fun i _ ↦
      cov_comp (project A i) (incl A i) (inv_equivariant (a i)) x
    _ = _ := by rw [← AddMonoidHom.finset_sum_apply,← map_sum,h]; exact cov_id x

lemma surj (I : Type u) [Fintype I] (r : HCThree B Ω →+ CompactSupport.Circle)
    (h : Function.Surjective (pair3 A B r)) :
    Function.Surjective (pair3 (diag I A) B r) := by
  intro χ
  choose t ht using fun i : I ↦ h (χ.comp (cov Ω (incl A i)))
  let f := assemble fun i ↦ (t i).val
  have hf : LocalRank.Equivariant (diag I A) B f := assemble_eq (fun i ↦ inv_equivariant (t i))
  let y : invariants (dual (diag I A) B) := ⟨f,fixed_of_eq hf⟩
  have hi (i : I) (z : HCThree A Ω) :
      pair3 (diag I A) B r y (cov Ω (incl A i) z) = χ (cov Ω (incl A i) z) := by
    let u : invariants (dual A B) := ⟨f.comp (ι i),fixed_of_eq (A:=A) (B:=B)
      (fun g x ↦ by rw [AddMonoidHom.comp_apply,incl A i,hf]; rfl)⟩
    change r (cov Ω hf (cov Ω (incl A i) z)) = _
    rw [cov_comp (incl A i) hf (show LocalRank.Equivariant A B (f.comp (ι i)) from
      inv_equivariant u)]
    change pair3 A B r u z = _
    rw [show u = t i from Subtype.ext (AddMonoidHom.ext (at_single _ i)),ht]
    rfl
  refine ⟨y, AddMonoidHom.ext fun x ↦ ?_⟩
  rw [← decomposition x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hi i _

end Copies

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrCupGive
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector Orbit
namespace Context
variable (C : Context K G U p b) [T2Space G] [Fintype U] {H : Subgroup G}

lemma give [Finite M] [Finite N] [Finite (X₀ H)] (E : ZMod (p^b) ≃+ N)
    (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) (hn : ∀ x : N, p^b • x = 0)
    (ho : IsOpen (H:Set G)) (h : ∀ g : H, ∀ m, A g.val m = m)
    (hw : ∀ g : H, ∀ m, C.W g.val m = m)
    (ht : ∃ f : HCThree (perm H N) C.localities → Signed.Slice.tors (p^b) CompactSupport.Circle,
      Function.Injective f) :
    Function.Bijective (pair3 A C.W C.scalar) := by
  haveI := finite_mu K p b
  have he := Orbit.smooth N ho
  have hk := annPi (I:=X₀ H) hn
  have hp : Function.Bijective (pair3 (perm H N) C.W C.scalar) := by
    obtain ⟨f,hf⟩ := ht
    haveI := Nat.finite_of_card_ne_zero
      ((Signed.Complete.circle_card (p^b)).trans_ne (NeZero.ne _))
    haveI := Finite.of_injective f hf
    refine surj_criterion _ (C.inj he hk) ⟨Nat.card_pos,?_⟩
    exact (Nat.card_le_card_of_injective f hf).trans
      ((Signed.Complete.circle_card (p^b)).le.trans
        ((card_roots (K:=K)).ge.trans (lower E annRoots hw)))
  letI := Fintype.ofFinite M
  letI := Fintype.ofFinite (X₀ H)
  have hj := Copies.assemble_eq (fun i ↦ Orbit.eq H E A hm h i)
  have hj' : Function.Surjective (Copies.assemble (send H E A hm)) := by
    intro m
    exact ⟨Copies.ι m (Pi.single (origin H) (E 1)),(Copies.at_single _ _ _).trans
      (generator H E A hm m)⟩
  exact ⟨C.inj ha hm, C.surj_of_cover (Copies.smooth _ he) (annPi hk) ha hm hj hj'
    (Copies.surj M _ hp.2)⟩
end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrCupLiftFinite
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
lemma total_zero {S : Set (Place K)} {π : GK K →* G} {W : CompactSupport.Action G (Mu K p b)}
    (d : FiniteReciprocity.{u}) (q : Restricted S π) (ht : ContainsP S p)
    (hc : KRam.Compatible π W) (hs : S.Finite) (a : Place K → CompactSupport.Circle)
    (ha : ∀ v ∉ S, a v = 0) (hb : ∀ v, p^b • a v = 0)
    (he : ∑ v ∈ hs.toFinset, a v = 0) :
    ∃ z : ZTwo W, ∀ v, finiteAt d v (KRam.image q hc (qTwo _ z)) = a v := by
  obtain ⟨x,hx,hy⟩ := (range_criterion d K hs.toFinset a (fun _ ↦ 0)
    (fun v hv ↦ ha v (mt hs.mem_toFinset.mpr hv)) (fun _ ↦ smul_zero _)).mpr
    (by simp only [he, Finset.sum_const_zero,add_zero])
  have hm : (p^b) • x = 0 := by
    refine separated d K _ (fun v ↦ ?_) (fun σ ↦ ?_)
    · rw [map_nsmul,hx,hb]
    rw [map_nsmul,hy,smul_zero]
  obtain ⟨u,rfl⟩ := (KRam.image_range q ht hc d x).mpr
    ⟨hm,fun v hv ↦ (hx v).trans (ha _ hv)⟩
  obtain ⟨z,rfl⟩ := Segment.onto _ _ u
  exact ⟨z,hx⟩

lemma group_to_tors {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {I : Type u} {n : ℕ} (S : Set I) (hs : S.Finite)
    (f : X →+ Y) (hf : Function.Surjective f)
    (a : I → (X →+ CompactSupport.Circle))
    (hb : ∀ i x, n • a i x = 0)
    (h : ∀ x, ∑ i ∈ hs.toFinset, a i x = 0 → f x = 0) :
    ∃ g : Y → Signed.Slice.tors n CompactSupport.Circle, Function.Injective g := by
  let z := Function.invFun f
  have hz : Function.RightInverse z f := Function.rightInverse_invFun hf
  let y := fun v ↦ ∑ i ∈ hs.toFinset, a i (z v)
  have hy (v) : n • y v = 0 := by
    unfold y
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hb i _
  refine ⟨fun v ↦ ⟨y v,hy v⟩,?_⟩
  intro x v e
  have hx : y x = y v := congrArg Subtype.val e
  have hm := h (z x - z v) (by
    simp only [map_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hx)
  rw [map_sub,hz x,hz v] at hm
  exact sub_eq_zero.mp hm

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrCupUpper
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector Signed.Earth Orbit
namespace Context
variable (C : Context K G U p b) [T2Space G]
variable {F : Type u} [Field F] [NumberField F] [Algebra K F] {H : Subgroup G}
    {V : FieldView K F}

lemma upper_bound [Finite (X₀ H)] (ho : IsOpen (H:Set G))
    (e : V.emb.range = H.comap C.π)
    (hc : KRam.Compatible (on_group e) (LocalRank.trivial H (Mu F p b)))
    (hi : C.FreeAtInfinity H) :
    ∃ f : HCThree (perm H (Mu F p b)) C.localities → Signed.Slice.tors (p^b) CompactSupport.Circle,
      Function.Injective f := by
  haveI := finite_mu F p b
  let Q := perm H (Mu F p b)
  let v₀ (v : C.S) := C.labels (.inl v)
  let J := KRam.image (on_restricted C.q e) hc
  let P := fun v : C.S ↦ HTwo (Q.comp (C.localities.i (v₀ v)))
  have hr (v : C.S) :
      ∃ r : OverSet F v.val → (P v →+ CompactSupport.Circle),
        (∀ a a', (∀ i, r i a = r i a') → a = a') ∧
        (∀ i a, p^b • r i a = 0) ∧
        ∀ z : ZTwo (LocalRank.trivial H (Mu F p b)), ∀ i,
          finiteAt C.d i.val (J (qTwo _ z)) =
            r i (locTwo Q C.localities (qTwo _ (expand₂ ho z)) (v₀ v)) := by
    obtain ⟨w,hw,hw'⟩ := C.at_finite v
    obtain ⟨r,ri,rh,rc⟩ := Orbit.row C.q e hc C.d ho _ hw hw'
    refine ⟨r,ri,rh,fun z i ↦ ?_⟩
    rw [locTwo_apply]
    exact rc z (resTwo _ C.localities (expand₂ ho z) (v₀ v)) (fun _ _ ↦ rfl) i
  choose r ri rh rc using hr
  let L := LTwo Q C.localities
  let T := upper F C.S
  have ht : T.Finite := above_finite C.hs
  let R (v : C.S) (i : OverSet F v.val) : L →+ CompactSupport.Circle :=
    (r v i).comp (Pi.evalAddMonoidHom (fun j ↦ HTwo (Q.comp (C.localities.i j))) (v₀ v))
  let a (u : Place F) : L →+ CompactSupport.Circle :=
    if h : Reduction.below K u ∈ C.S then R ⟨_,h⟩ ⟨u,rfl⟩ else 0
  have ae (v : C.S) (i : OverSet F v.val) : a i.val = R v i := by
    rcases v with ⟨v,hv⟩
    rcases i with ⟨u,hu⟩
    change Reduction.below K u = v at hu
    subst v
    exact dif_pos hv
  have ak (u : Place F) (y : L) : p^b • a u y = 0 := by
    by_cases hu : Reduction.below K u ∈ C.S
    · rw [show a u = R ⟨_,hu⟩ ⟨u,rfl⟩ from dif_pos hu]
      exact rh ⟨_,hu⟩ ⟨u,rfl⟩ _
    rw [show a u = 0 from dif_neg hu, AddMonoidHom.zero_apply,smul_zero]
  refine group_to_tors T ht (connectTwo Q C.localities)
    (C.connect_surj (Orbit.smooth _ ho) (annPi annRoots)) a ak ?_
  intro y hy
  obtain ⟨z,hz⟩ := total_zero C.d (on_restricted C.q e) (above_p C.hp) hc ht (fun u ↦ a u y)
    (fun u hu ↦ by dsimp only; rw [show a u = 0 from dif_neg hu,AddMonoidHom.zero_apply])
    (fun u ↦ ak u y) hy
  rw [← AddMonoidHom.mem_ker,local_two_exact]
  refine ⟨qTwo Q (expand₂ ho z),?_⟩
  funext j
  obtain ⟨v|i,rfl⟩ := C.labels.surjective j
  · apply ri v
    intro i
    have h := hz i.val
    rw [ae v i] at h
    exact (rc v z i).symm.trans h
  exact (C.perm_real hi i _).trans (C.perm_real hi i _).symm

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


end


-- CFDifference
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

open BUFM.Periods.FilteredDescent
open BUFM.Periods.SeriesRing

theorem thick_diff (x : Thick p) : ∃ y : Thick p, y^p-y=x := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective (reduce p) from Ideal.Quotient.mk_surjective) x
  obtain ⟨b,hb⟩ := Unram.diff_root (Fact.out : p.Prime).one_lt a.val
  have h : IsIntegral (Inertial.O p) b := by
    refine ⟨X^p-(X+C a),monic_X_pow_sub ?_,?_⟩
    · rw [degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C]
    exact (sub_add_eq_sub_sub _ _ _).trans hb
  let u : Inertial.O p := ⟨b,isIntegral_trans b h⟩
  have he : u^p-u=a := Subtype.ext (sub_eq_zero.mp hb)
  exact ⟨reduce p u,by rw [←map_pow,←map_sub,he]⟩

theorem tilt_diff (x : Ring p) : ∃ y : Ring p, y^p-y=x := by
  obtain ⟨a,ha⟩ := thick_diff (x.val 0)
  let y (n : ℕ) : Thick p := Nat.rec a (fun n z ↦ z - x.val (n+1)) n
  have hy (n : ℕ) : y (n+1) = y n - x.val (n+1) := rfl
  have hx (n) : x.val (n+1)^p=x.val n := x.property n
  have hh (n : ℕ) : y n^p-y n=x.val n := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [hy,sub_pow_char,hx,←ih]
      abel
  have he (n : ℕ) : y (n+1)^p=y n := by rw [hy,sub_pow_char,hx,←hh n,sub_sub_cancel]
  refine ⟨⟨y,he⟩,Subtype.ext ?_⟩
  change ((Ring p).subtype ((⟨y,he⟩:Ring p)^p-⟨y,he⟩))=x.val
  rw [map_sub,map_pow]
  exact funext hh

theorem witt_separated (p : ℕ) [Fact p.Prime] : Separated p (Witt p) := by
  intro x hx
  apply IsHausdorff.haus (I:=Ideal.span {(p:Witt p)}) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hx n

theorem witt_difference (n : ℕ) (x : Witt p) :
    ∃ y, WittVector.frobenius y - (p:Witt p)^n * y=x := by
  apply lift_witt (witt_tails p) (witt_separated p)
  intro z
  rcases n with _|n
  · obtain ⟨y,hy⟩ := tilt_diff (z.coeff 0)
    refine ⟨WittVector.teichmuller p y,?_⟩
    rw [pow_zero,one_mul,←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ←WittVector.constantCoeff_apply,map_sub,map_sub]
    change (WittVector.frobenius (WittVector.teichmuller p y)).coeff 0 -
      (WittVector.teichmuller p y).coeff 0 - z.coeff 0=0
    rw [WittVector.coeff_frobenius_charP,WittVector.teichmuller_coeff_zero,hy,sub_self]
  obtain ⟨y,hy⟩ := (WittVector.frobeniusEquiv p (Ring p)).surjective z
  change WittVector.frobenius y=z at hy
  exact ⟨y,-((p:Witt p)^n*y),by rw [hy,sub_right_comm,sub_self,zero_sub,pow_succ',mul_assoc]; exact (_root_.mul_neg (p:Witt p) ((p:Witt p)^n*y)).symm⟩


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end
