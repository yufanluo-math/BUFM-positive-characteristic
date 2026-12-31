import CoreBatch10887



/-! # Invariant decompositions of a Weil–Deligne representation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

namespace Journal

def preserved (D : Parameter (reference b) n) (V : Submodule ℂ (Fin n → ℂ)) : Prop :=
  (∀ g, ∀ v ∈ V, (D.r g).val *ᵥ v ∈ V) ∧ (∀ v ∈ V, D.N *ᵥ v ∈ V)

def indecomposableWD (D : Parameter (reference b) n) : Prop :=
  ∀ U V : Submodule ℂ (Fin n → ℂ), preserved D U → preserved D V →
    IsCompl U V → U = ⊥ ∨ V = ⊥

private theorem commutesAt (P T : Module.End ℂ (Fin n → ℂ)) (h : Commute P T)
    (v : Fin n → ℂ) : P (T v) = T (P v) := by
  exact DFunLike.congr_fun h.eq v

theorem indecomposableWD.projector {D : Parameter (reference b) n}
    (h : indecomposableWD D) : noSummand D := by
  intro P hP hN hId
  have hi (x : Fin n → ℂ) : P (P x) = P x := DFunLike.congr_fun hId.eq x
  have hk (A : Matrix (Fin n) (Fin n) ℂ) (ha : Commute P (toLin' A))
      (v : Fin n → ℂ) (hv : v ∈ LinearMap.ker P) : A *ᵥ v ∈ LinearMap.ker P := by
    change P (toLin' A v) = 0
    rw [commutesAt P _ ha v,LinearMap.mem_ker.mp hv,map_zero]
  have hr (A : Matrix (Fin n) (Fin n) ℂ) (ha : Commute P (toLin' A))
      (v : Fin n → ℂ) (hv : v ∈ LinearMap.range P) : A *ᵥ v ∈ LinearMap.range P := by
    obtain ⟨x,rfl⟩ := hv
    exact ⟨toLin' A x,commutesAt P _ ha x⟩
  have hc : IsCompl (LinearMap.ker P) (LinearMap.range P) := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ hv ⟨v,rfl⟩
      exact (hi v).symm.trans (LinearMap.mem_ker.mp hv)
    · apply codisjoint_iff.mpr
      refine Submodule.eq_top_iff'.mpr fun x ↦ Submodule.mem_sup.mpr
        ⟨x - P x,LinearMap.mem_ker.mpr ?_,P x,⟨x,rfl⟩,sub_add_cancel _ _⟩
      rw [map_sub,hi,sub_self]
  rcases h _ _ ⟨fun g ↦ hk _ (hP g),hk _ hN⟩
      ⟨fun g ↦ hr _ (hP g),hr _ hN⟩ hc with e|e
  · exact .inr (LinearMap.ext fun x ↦ (LinearMap.ker_eq_bot.mp e) (hi x))
  · exact .inl (LinearMap.range_eq_bot.mp e)

end Journal
end LocalLanglands
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
