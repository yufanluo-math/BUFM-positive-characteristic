import CoreBatch18107
import CoreBatch18154
import CoreBatch16184





set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5800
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

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest
open BUFM.Jacquet.Transpose BUFM.Jacquet.Whittaker.GK
open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
namespace Truncated
open Chart
variable {a : O y ≃+* O x} {q : Ω y ≃+* Ω x}
def via (ha : Lifts d a) (hq : aboveMap d q) :
    group (reference y) →* group (reference x) :=
  mapWeil hq (weil_image ha hq ⊥).le

theorem via_eq (ha : Lifts d a) (hq : aboveMap d q) (g : group (reference y)) :
    overLoc hq (CompletionOne.localAction y g) =
      CompletionOne.localAction x (via ha hq g) :=
  trivial_quotient_injective x (mapWeil_eq hq _ g)

theorem via_unique (ha : Lifts d a) (hq : aboveMap d q) (g : group (reference y))
    (k : group (reference x)) (hc : Carries q g k) : via ha hq g = k := by
  apply action_injective x
  rw [← via_eq]
  apply AlgEquiv.ext
  intro z
  obtain ⟨u,rfl⟩ := q.surjective z
  change q ((CompletionOne.localAction y g) (q.symm (q u))) = _
  rw [q.symm_apply_apply,hc]

theorem via_frob (ha : Lifts d a) (hq : aboveMap d q) :
    IsFrobenius (reference x).w x (via ha hq (frob (reference y))).val := by
  let z := reference y
  let w := reference x
  let s := CompletionOne.chosen x
  let r := CompletionOne.chosen y
  have hp : PowerAt y (CompletionOne.localAction y (frob z)) (Primes.norm y) :=
    (r.frobenius_back z.frob.1 (Subgroup.inclusion (inside z) (frob z))).mpr z.frob
  have hh := action_pow ha hq hp
  rw [same_norm a,via_eq ha] at hh
  exact (s.frobenius_back w.frob.1 (Subgroup.inclusion (inside w) (via ha hq (frob z)))).mp hh

theorem via_inertia (ha : Lifts d a) (hq : aboveMap d q)
    (i : Primes.inertia (reference y).w) :
    ∃ j, via ha hq (LocalWeil.incl (reference y) i) = LocalWeil.incl (reference x) j := by
  let z := reference y
  let w := reference x
  let s := CompletionOne.chosen x
  let r := CompletionOne.chosen y
  let g := LocalWeil.incl z i
  have hp : PowerAt y (CompletionOne.localAction y g) 1 :=
    (r.inertia_back z.frob.1 (Subgroup.inclusion (inside z) g)).mpr i.property
  have hh := action_pow ha hq hp
  rw [via_eq ha] at hh
  have hi := (s.inertia_back w.frob.1 (Subgroup.inclusion (inside w) (via ha hq g))).mp hh
  exact ⟨⟨_,hi⟩,rfl⟩
end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5800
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

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest
open BUFM.Jacquet.Transpose BUFM.Jacquet.Whittaker.GK
open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
namespace Truncated
open Chart
variable {a : O y ≃+* O x} {q : Ω y ≃+* Ω x}
theorem via_weight (ha : Lifts d a) (hq : aboveMap d q) (R : LocalWeil.Reciprocity R₁)
    (g : group (reference y)) :
    LocalWD.weight R (reference x) 2 (via ha hq g) = LocalWD.weight R (reference y) 2 g := by
  suffices he : (LocalWD.weight R (reference x) 2).comp (via ha hq) = LocalWD.weight R (reference y) 2 from
    DFunLike.congr_fun he g
  apply LocalWeil.hom_ext (reference y) (reference y).frob
  · change LocalWD.weight R (reference x) 2 (via ha hq (LocalWeil.frob (reference y))⁻¹) =
      LocalWD.weight R (reference y) 2 (geometricLift (reference y) (reference y).frob)
    rw [map_inv]
    have he : (via ha hq (LocalWeil.frob (reference y)))⁻¹ = geometricLift (reference x) (via_frob ha hq) := rfl
    rw [he,LocalWD.weight_lift,LocalWD.weight_lift]
    have heq : sqrtNorm x = sqrtNorm y := by
      apply Units.ext
      change ((Real.sqrt (Primes.norm x) : ℝ) : ℂ) = ((Real.sqrt (Primes.norm y) : ℝ) : ℂ)
      rw [same_norm a]
    exact congrArg (fun t : ℂˣ ↦ t ^ (2-1 : ℕ)) heq
  · intro i
    obtain ⟨j,hj⟩ := via_inertia ha hq i
    rw [MonoidHom.comp_apply,hj,LocalWD.weight_inertia,LocalWD.weight_inertia]
end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5800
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

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest
open BUFM.Jacquet.Transpose BUFM.Jacquet.Whittaker.GK
open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
namespace Truncated
open Chart
variable {a : O y ≃+* O x} {q : Ω y ≃+* Ω x}
theorem jm_natural (ha : Lifts d a)
    {D : Parameter (reference y) n} {P : Parameter (reference x) n}
    {φ : Phi y n} {ψ : Phi x n} (hφ : JM R φ D) (hψ : JM R ψ P)
    {S : GL (Fin n) ℂ}
    (hw : ∀ g, D.r g * S = S * P.r (via ha (above_extension d) g))
    (hN : D.N * S.val = S.val * P.N) :
    FourTests d φ ψ := by
  let σ := via ha (above_extension d)
  have h (g) :
      φ (g,torus ((LocalWD.weight R (reference y) 2 g)⁻¹)) * S =
      S * ψ (σ g,torus ((LocalWD.weight R (reference y) 2 g)⁻¹)) := by
    have he := hw g
    rw [hφ.2.1,hψ.2.1,via_weight] at he
    exact he
  obtain ⟨T,ht⟩ := jm_unique (σ:=σ) (fun g ↦ (LocalWD.weight R (reference y) 2 g)⁻¹)
    (φ:=φ) (ψ:=ψ) hφ.1 hψ.1 hφ.2.2 hψ.2.2 hN h
  apply conjugateAcross.tests
  exact ⟨T,fun g k hk t ↦ (via_unique ha (above_extension d) g k hk) ▸ ht g t⟩
end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5800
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

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest
open BUFM.Jacquet.Transpose BUFM.Jacquet.Whittaker.GK
open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
namespace Truncated
open Chart
variable {a : O y ≃+* O x} {q : Ω y ≃+* Ω x}
/-- Equivariance of the WD assignment for genuine isomorphisms of
local fields and of smooth representations, with the Weil action
transported via the chosen extension. -/
def FieldCovariance (T : Bijections R) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L}
    (d : FractionRing (O y) ≃+* FractionRing (O x)) (a : O y ≃+* O x)
    (ha : Lifts d a) {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι} (hU : U.simple) (hV : V.simple)
    (A : U.space ≃ₗ[ULift.{u} ℂ] V.space),
    (∀ g z, A (U.r g z) = V.r (matrixIso d ι g) (A z)) →
    let D := (T.atPlace y).param U hU
    let P := (T.atPlace x).param V hV
    ∃ S : GL (Fin (Fintype.card ι)) ℂ,
      (∀ g, D.r g * S = S * P.r (via ha (above_extension d) g)) ∧ D.N * S.val = S.val * P.N

theorem FieldCovariance.levels {T : Bijections R} (h : FieldCovariance T) :
    restrictionLaw T := by
  intro F L _ _ _ _ x y d ι _ _ _ V U hV hU r l _ _ hid hu _ hh φ ψ hφ hψ
  obtain ⟨a,π,ha,_⟩ := hid
  obtain ⟨A,hA⟩ := hh.reflect ha hU hV hu
  obtain ⟨S,hS,hN⟩ := h d a ha hU hV A hA
  exact jm_natural ha hφ hψ hS hN


end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

