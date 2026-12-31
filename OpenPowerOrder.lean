import TriangularCocycles
import KDLocalEuler

/-! # Local p-power torsion on arbitrarily small open subgroups -/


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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois Slice
open Complete
attribute [local instance] local_top
open Tunnel Dvr
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 2200000
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)

lemma open_two_power {U : Subgroup G₀} (ho : IsOpen (U : Set G₀)) (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] (b : ℕ) :
    Nat.card (HTwo (tor (p^b) ((Sc F₀).comp U.subtype))) = p^b := by
  obtain ⟨B,hB,_⟩ := degree_model ho p
  letI := B.f.toAlgebra
  obtain ⟨e,he⟩ := homeo B hB
  let i := tor_equiv (p^b) (scEquiv B.J)
  let A := tor (p^b) ((Sc F₀).comp U.subtype)
  have ht : LocalRank.Equivariant (A.comp e.toMonoidHom) (tor (p^b) (Sc (FractionRing B.S))) i.toAddMonoidHom := by
    intro g x
    apply Subtype.ext
    change scEquiv B.J (Sc F₀ (e g).val x.val) = Sc (FractionRing B.S) g (scEquiv B.J x.val)
    rw [he]
    exact scChange B.J g x.val
  rw [two_order,← CompactSupport.Chart.second_count e A,(Mirror.orders ht i.bijective).2.2,← two_order]
  exact local_two _ d (p^b)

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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois Slice
open Complete
attribute [local instance] local_top

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

theorem small_actual (hw : Above w v) (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] (b : ℕ) :
    small_covers (decomp w) (Mu K p b) (p^b) := by
  let F := FractionRing (PlaceRing.O v)
  haveI : CharZero F := IsFractionRing.charZero (PlaceRing.O v)
  haveI : Finite (tors (p^b) (Scalars F)) :=
    Nat.finite_of_card_ne_zero (by rw [roots_card];exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let e := (chart_exists hw).some.onto hw
  let i := Primes.NormSymbol.identify (K:=K)
    (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)).choose_spec
  let j := Primes.NormSymbol.identify (K:=F)
    (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (p^b)).choose_spec
  let E : Mu K p b ≃+ tors (p^b) (Scalars F) := i.symm.trans j
  haveI := compact_decomp w
  apply small_of_orders e (cyclotomic_lc F (p^b)) E
  intro H ho
  exact open_two_power (R:=PlaceRing.O v) ho d p b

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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois Slice
open Complete
attribute [local instance] local_top

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

abbrev canonical (w : RootIdeal K) (p : ℕ) [Fact p.Prime] :=
  (cyclotomic K p).comp (decomp w).subtype

lemma canonical_continuous (w : RootIdeal K) (p : ℕ) [Fact p.Prime] :
    Continuous (canonical w p) := by
  have hc : Continuous (cyclotomic K p) :=
    Units.continuous_val.comp (Reduction.epsilon_continuous K)
  exact hc.comp continuous_subtype_val

lemma canonical_compatible (w : RootIdeal K) (p : ℕ) [Fact p.Prime] (b : ℕ) :
    NormSymbol.Compatible (Tate K (canonical w p) b) (decomp w).subtype :=
  on_roots (ε:=canonical w p) (b:=b) (i:=MonoidHom.id (decomp w)) (l:=(decomp w).subtype)
    (fun _ ↦ rfl)

lemma finite_smooth {χ : decomp w →* ℤ_[p]} (hc : Continuous χ) (b : ℕ) :
    IsLocallyConstant (Tate K χ b) :=
  scale_lc (finite_levels hc b)

lemma finite_mu (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (b : ℕ) :
    Finite (Mu K p b) := Nat.finite_of_card_ne_zero
  ((mu_size K p b).trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

end BUFM.PositiveBG.Signed.LocalBound
end



#print axioms BUFM.PositiveBG.Signed.LocalBound.small_actual

#print axioms BUFM.PositiveBG.Signed.LocalBound.canonical_compatible

