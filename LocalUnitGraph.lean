import CoreBatch10479
import CoreBatch10750
import CoreBatch10421
import CoreBatch00744
import CoreBatch10364







/-! # The normalized continuous character into local units -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R}
namespace UnitProjection

open FiniteComparison
attribute [local instance] local_top
variable [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
    [CharZero R] [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]

/-- Every finite unit test extends uniquely along the dense symbol.
The closed graph lets us use all finite tests at once. -/
theorem extend (A : CompleteSymbol R) (hd : DenseRange A.art)
    (r : (FractionRing R)ˣ →* Rˣ) (hr : ∀ u, r (unitsInto R u) = u) :
    ∃ f : TopologicalAbelianization (LocalGroup R) →* Rˣ, Continuous f ∧
      ∀ x, f (A.art x) = r x := by
  let S := Set.range fun x ↦ (A.art x,r x)
  haveI := units_compact R
  have onto : ∀ x, ∃ y, (x,y) ∈ graph S := by
    apply FiniteComparison.onto
    intro U hU h x
    exact closure_minimal (by rintro _ ⟨a,rfl⟩; exact h _ _ ⟨a,rfl⟩) hU (hd x)
  have at_one (u : Rˣ) (hu : (1,u) ∈ graph S) : u = 1 := by
    apply Units.ext
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I:=maximalIdeal R)
    intro n
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero]
    let I := maximalIdeal R ^ n
    haveI : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
    haveI : Finite (R ⧸ I) :=
      Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
    let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
    have hc := finite_units_lc f
    have ht : IsLocallyConstant ((f.comp r).comp (unitsInto R)) := by
      have h : (f.comp r).comp (unitsInto R) = f :=
        MonoidHom.ext fun a ↦ congrArg f (hr a)
      rwa [h]
    obtain ⟨k,hk,he⟩ := A.complete (f.comp r) ht
    have compat (x : TopologicalAbelianization (LocalGroup R)) (y : Rˣ)
        (h : (x,y) ∈ S) : k x = f y := by
      obtain ⟨z,hz⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
      exact DFunLike.congr_fun he z
    have t := (FiniteComparison.test k f hk hc compat hu).symm
    apply (Ideal.Quotient.eq (I:=I)).mp
    exact congrArg Units.val (t.trans ((map_one k).trans (map_one f).symm))
  obtain ⟨f,hf,he⟩ := realize onto at_one
  exact ⟨f,hf,fun x ↦ (he _ _).mp (member ⟨x,rfl⟩)⟩

theorem exists_character (A : CompleteSymbol R) (hd : DenseRange A.art)
    (hπ : Irreducible π) : Nonempty (LocalUnit R A π hπ) := by
  obtain ⟨r,hr,he⟩ := split hπ
  obtain ⟨f,hf,ha⟩ := extend A hd r hr
  exact ⟨⟨f,hf,fun u ↦ (ha _).trans (hr u),(ha _).trans he⟩⟩

end UnitProjection
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.UnitProjection.exists_character
