import CoreBatch18101



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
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
namespace Complete
attribute [local instance] local_top
open Tunnel Dvr
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 2200000
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)

lemma degree_model {U : Subgroup G₀} (ho : IsOpen (U : Set G₀)) (p : ℕ) [Fact p.Prime] :
    ∃ B : LocalSymbols.Comparison.Over R, B.resHom.range = U ∧ degree B.S p = degree R p * U.index := by
  let E := IntermediateField.fixedField U
  have he : E.fixingSubgroup = U := fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen ho⟩
  haveI : FiniteDimensional F₀ E := (InfiniteGalois.isOpen_iff_finite E).mp (by rwa [he])
  let S := integralClosure R E
  haveI : CharZero (FractionRing R) := IsFractionRing.charZero R
  haveI : Module.Finite R S := IsIntegralClosure.finite R (FractionRing R) E S
  have hf : (algebraMap R S).Finite := finite_base
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  haveI := FiniteDVR.finite_residue hf
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain R (FractionRing R) E
  have hi : Function.Injective (algebraMap R S) := by
    intro x y h
    have hx := congrArg (algebraMap S E) h
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_eq R (FractionRing R) E] at hx
    exact ((algebraMap (FractionRing R) E).injective.comp into_inj) hx
  haveI : IsDiscreteValuationRing S := Scaling.valuation_of_finite (O:=R) S hi
  haveI : CharZero E := charZero_of_injective_algebraMap
    (algebraMap (FractionRing R) E).injective
  haveI : CharZero S := inferInstanceAs (CharZero (integralClosure R E))
  obtain ⟨C⟩ := Coefficient.comparison_exists S
  letI := Valued.mk' C.A.valuation
  letI := TopologicalSpace.induced (algebraMap S (Coefficient.Closure S)) inferInstance
  obtain ⟨hC,hT,hR,_⟩ := C.topology
  obtain ⟨f,hf',he0,J,hJ⟩ := fraction_view E
  letI := f.toAlgebra
  have hd := degree_tower R S (FractionRing R) E p
  rw [E.finrank_eq_fixingSubgroup_index,he] at hd
  exact ⟨{ S := S, j := algebraMap R S, finite := hf, f := f, relative := hf',
           over := he0, J := J },hJ.trans (fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen ho⟩),hd⟩

lemma homeo {U : Subgroup G₀} (B : LocalSymbols.Comparison.Over R) (hB : B.resHom.range = U) :
    ∃ e : GK (FractionRing B.S) ≃ₜ* U, ∀ g, (e g).val = B.resHom g := by
  letI := B.f.toAlgebra
  haveI : T2Space G₀ := inferInstanceAs
    (T2Space (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀))
  haveI : CompactSpace (GK (FractionRing B.S)) := compact_galois (K:=FractionRing B.S)
  let f : GK (FractionRing B.S) →* U :=
    B.resHom.codRestrict U (fun g => hB.le ⟨g,rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun g k h => B.J.injective (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨g,hg⟩ := hB.ge x.property
    exact ⟨g,Subtype.ext hg⟩
  let E := MulEquiv.ofBijective f hf
  have hc : Continuous E := B.J.continuous.subtype_mk _
  exact ⟨⟨E,hc,(Continuous.homeoOfEquivCompactToT2 (f:=E.toEquiv) hc).continuous_invFun⟩,
    fun _ => rfl⟩

lemma open_two {U : Subgroup G₀} (ho : IsOpen (U : Set G₀)) (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] :
    Nat.card (HTwo (tor p ((Sc F₀).comp U.subtype))) = p := by
  obtain ⟨B,hB,_⟩ := degree_model ho p
  letI := B.f.toAlgebra
  obtain ⟨e,he⟩ := homeo B hB
  let i := tor_equiv p (scEquiv B.J)
  let A := tor p ((Sc F₀).comp U.subtype)
  have ht : LocalRank.Equivariant (A.comp e.toMonoidHom) (tor p (Sc (FractionRing B.S))) i.toAddMonoidHom := by
    intro g x
    apply Subtype.ext
    change scEquiv B.J (Sc F₀ (e g).val x.val) = Sc (FractionRing B.S) g (scEquiv B.J x.val)
    rw [he]
    exact scChange B.J g x.val
  rw [two_order,← CompactSupport.Chart.second_count e A,(Mirror.orders ht i.bijective).2.2,← two_order]
  exact local_two _ d p
end Complete
end BUFM.PositiveBG.Signed
end
