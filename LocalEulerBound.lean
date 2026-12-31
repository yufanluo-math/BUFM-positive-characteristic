import OpenPowerOrder
import BrCupFinitary

/-! # The sharp local estimate for every noncyclotomic character -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

lemma local_injective (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    [Finite M] (ha : IsLocallyConstant A₀) (hm : ∀ m : M, p^b • m = 0)
    (hd : Compatible D (decomp w).subtype) :
    Function.Injective (test A₀ D ((finiteInvariant (standard d) hw (chart_exists hw).some).comp
      (NormSymbol.brauer hd))) := by
  let X := (chart_exists hw).some
  let r := (finiteInvariant (standard d) hw X).comp (NormSymbol.brauer hd)
  rw [injective_iff_map_eq_zero]
  intro j hj
  by_contra hn
  let k := (Mu K p b).subtype.comp j.val
  have hk : k ≠ 0 := by
    intro e
    apply hn
    exact Subtype.ext (AddMonoidHom.ext (fun m ↦ Subtype.ext (DFunLike.congr_fun e m)))
  have he (g m) : k (A₀ g m) = algebraic (decomp w).subtype g (k m) :=
    (congrArg Subtype.val (inv_equivariant j g m)).trans (hd.acts g _)
  obtain ⟨z,hz⟩ := at_finite (standard d) (dimension d p) hb hw X hm A₀ ha k hk he
  have ee := DFunLike.congr_fun hj (qTwo _ z)
  change r (down (A:=A₀) (B:=D) (f:=j.val) (inv_equivariant j) (qTwo _ z)) = 0 at ee
  unfold r at ee
  rw [down_apply,AddMonoidHom.comp_apply,brauer_value] at ee
  exact hz _ (fun _ _ ↦ rfl) ee

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

theorem epi_order (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    [Finite M] [Finite N]
    {B₀ : CompactSupport.Action (decomp w) N}
    (ha : IsLocallyConstant A₀) (hm : ∀ m : M, p^b • m = 0)
    (hd : NormSymbol.Compatible D (decomp w).subtype)
    (hb₀ : IsLocallyConstant B₀) (hn : ∀ m : N, p^b • m = 0)
    {j : M →+ N} (hj : LocalRank.Equivariant A₀ B₀ j) (hs : Function.Surjective j)
    (hle : Nat.card (HTwo A₀) ≤ Nat.card (invariants (dual A₀ D))) :
    h₂ B₀ = h₀ (dual B₀ D) := by
  haveI := finite_mu K p b
  haveI := (bounded_local d hw hb ha hm).two
  haveI := (bounded_local d hw hb hb₀ hn).two
  let P := subaction (A:=A₀) (B:=B₀) j hj
  have hi : LocalRank.Equivariant P A₀ j.ker.subtype := fun _ _ ↦ rfl
  have hp : IsLocallyConstant P := sub_lc j hj ha
  have hq (x : j.ker) : p^b • x = 0 := Subtype.ext (hm x.val)
  let r := (finiteInvariant (standard d) hw (chart_exists hw).some).comp (NormSymbol.brauer hd)
  exact order_of_cyclic hj hs P hi r (lift_local d hw hb ha hm hj hs)
    (local_injective d hw hb hp hq hd) (local_injective d hw hb ha hm hd)
    (local_injective d hw hb hb₀ hn hd) hle

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

open Vector
variable {H : Subgroup G} [Fintype (X₀ H)]

def augment (H : Subgroup G) [Fintype (X₀ H)] (A : CompactSupport.Action G M) :
    (X₀ H → M) →+ M :=
  AddMonoidHom.mk' (fun x ↦ ∑ i, A (rep H i) (x i))
    (fun _ _ ↦ by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

lemma augment_onto (H : Subgroup G) [Fintype (X₀ H)] (A : CompactSupport.Action G M) :
    Function.Surjective (augment H A) := by
  intro m
  refine ⟨Pi.single (origin H) m,?_⟩
  change (∑ i, A (rep H i) (Pi.single (f:=fun _ ↦ M) (origin H) m i)) = m
  rw [Finset.sum_eq_single (origin H),Pi.single_eq_same,rep_origin,map_one,AddMonoid.End.one_apply]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,map_zero]
  simp

lemma augment_eq (h : H ≤ A.ker) :
    LocalRank.Equivariant (induced G H M) A (augment H A) := by
  intro g x
  let q (z : X₀ H) := A (rep H z) (induced G H M g x z)
  change (∑ z, q z) = A g (∑ i, A (rep H i) (x i))
  rw [← Equiv.sum_comp (MulAction.toPerm g) q,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change A (rep H (g • i)) (induced G H M g x (g • i)) = _
  have ha : induced G H M g x (g • i) = x i := step _ _ _ _
  have hh : A (f H g i).val = 1 := h (f H g i).property
  rw [ha,← act_mul,← mul_f,act_mul,hh,AddMonoid.End.one_apply]

lemma count_of_onto [Finite M] [Finite N] {j : M →+ N}
    (hj : LocalRank.Equivariant A B j) (hs : Function.Surjective j)
    (E : ZMod (p^b) ≃+ N) : p^b ≤ Nat.card (invariants (dual A B)) := by
  haveI := BUFM.PositiveBG.Signed.finite_maps (M:=N) (T:=M)
  let a : invariants (dual A B) := ⟨j,fixed_of_eq hj⟩
  let u := fun x : ZMod (p^b) ↦ x.val • a
  suffices Function.Injective u by
    exact (Nat.card_zmod _).symm.trans_le (Nat.card_le_card_of_injective _ this)
  obtain ⟨m,hm⟩ := hs (E 1)
  intro x y hxy
  have h := DFunLike.congr_fun (congrArg Subtype.val hxy) m
  change (x.val • j) m = (y.val • j) m at h
  rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,hm,← map_nsmul,← map_nsmul,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h
  exact E.injective h

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

open Vector

theorem root_duality (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    {A₁ : CompactSupport.Action (decomp w) (Mu K p b)}
    (ha : IsLocallyConstant A₁) (hd : NormSymbol.Compatible D (decomp w).subtype)
    (he : IsLocallyConstant D) : h₂ A₁ = h₀ (dual A₁ D) := by
  haveI := compact_decomp w
  haveI := finite_mu K p b
  let U := A₁.ker ⊓ D.ker
  have hu : IsOpen (U : Set (decomp w)) := (ha.isOpen_fiber 1).inter (he.isOpen_fiber 1)
  obtain ⟨H,ho,hU,hH⟩ := small_actual hw d p b U hu
  haveI : Finite (X₀ H) := Subgroup.quotient_finite_of_isOpen H ho
  letI := Fintype.ofFinite (X₀ H)
  have h1 : H ≤ A₁.ker := hU.trans inf_le_left
  have h2 : H ≤ D.ker := hU.trans inf_le_right
  have h3 : IsLocallyConstant (induced (decomp w) H (Mu K p b)) :=
    act_lc _ ho (IsLocallyConstant.const 1)
  have h4 (x : Mu K p b) : p^b • x = 0 := Subtype.ext x.property
  have h5 (x : X₀ H → Mu K p b) : p^b • x = 0 := funext fun i ↦ h4 (x i)
  exact epi_order d hw hb h3 h5 hd ha h4 (augment_eq h1) (augment_onto H A₁)
    (hH.trans_le (count_of_onto (augment_eq h2) (augment_onto H D) (coordinate K p b)))

theorem estimate_actual (d : FiniteReciprocity.{u}) (hw : Above w v)
    {χ : decomp w →* ℤ_[p]} (hc : Continuous χ)
    (hne : χ ≠ canonical w p) : estimate K χ (localDegree p v + 1) := by
  obtain ⟨g,hg⟩ : ∃ g, χ g ≠ canonical w p g := by
    by_contra! h
    exact hne (MonoidHom.ext h)
  refine ⟨(χ g - canonical w p g).valuation,fun b hb ↦ ?_⟩
  haveI := finite_mu K p b
  have ha := finite_smooth hc b
  have hm (x : Mu K p b) : p^b • x = 0 := Subtype.ext x.property
  have he := finite_local_order d hw hb ha hm
  have hd := root_duality d hw hb ha (canonical_compatible w p b)
    (finite_smooth (canonical_continuous w p) b)
  exact ⟨(bounded_local d hw hb ha hm).one,finite_estimate χ (canonical w p) K hg _ ha he hd⟩

end BUFM.PositiveBG.Signed.LocalBound
end



#print axioms BUFM.PositiveBG.Signed.LocalBound.root_duality

#print axioms BUFM.PositiveBG.Signed.LocalBound.estimate_actual

