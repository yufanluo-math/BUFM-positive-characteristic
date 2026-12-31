import LocalUnitGraph
import CoreBatch10903




/-! # Recovering the normalized character from finite Lubin–Tate symbols

The normalization in the torsion calculation uses arithmetic reciprocity.
Here the finite isomorphisms send a uniformizer at unramified places to
geometric Frobenius. Both inversions are therefore retained in the test.
-/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison

namespace Independent

variable {a : R} {ha : Irreducible a}

/-- For every positive precision, the action on the torsion is given by the
arithmetic finite reciprocity formula. No compatibility of the finite fields
and no regularity assumption on the proposed character are required. -/
def LubinAtFiniteLevels (ha : Irreducible a) (χ : LocalGroup R →* Rˣ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Layer (FractionRing R), ∃ e : Iso A, normalized e ∧
    ∀ (m : ℤ) (u : Rˣ) (g : LocalGroup R),
      A.res g = (art e (parameterUnit a ha ^ m * unitsInto R u))⁻¹ →
        (χ g).val - (u⁻¹).val ∈ maximalIdeal R ^ n

namespace LubinAtFiniteLevels

variable (F : FiniteLaws (R:=R)) (X : LocalUnit R F.symbol a ha)

/-- One field element tests a prescribed finite symbol and an independent
finite character of the abelianization. -/
theorem simultaneous (A : Layer (FractionRing R)) {e : Iso A} (he : normalized e)
    (t : Test (Target R)) (g : LocalGroup R) :
    ∃ x : (FractionRing R)ˣ, A.res g = (art e x)⁻¹ ∧
      t.χ (projection _ g) = t.χ ((F.symbol.art x)⁻¹) := by
  have heq : art e = F.localData.symbol A :=
    congrArg art (Independent.unique F he (F.single A).choose_spec)
  rw [heq]
  obtain ⟨q,rfl⟩ := realizes A
  let D := cut (q.prod t)
  obtain ⟨x,hx⟩ := F.localData.onto D.layer (D.layer.res g⁻¹)
  have hs := F.localData.restrict D.layer (cut q).layer
    (Reciprocity.smaller (q.prod t) q (MonoidHom.fst q.H t.H) rfl) x g⁻¹ hx.symm
  have ht := F.localData.restrict D.layer (cut t).layer
    (Reciprocity.smaller (q.prod t) t (MonoidHom.snd q.H t.H) rfl) x g⁻¹ hx.symm
  have hv : t.χ (F.symbol.art x) = t.χ (projection _ g⁻¹) :=
    (DFunLike.congr_fun (F.evaluations t) x).trans
      (F.localData.toReciprocity.at_restriction t x g⁻¹ ht)
  rw [map_inv] at hs
  rw [map_inv,map_inv] at hv
  exact ⟨x,by rw [← hs,inv_inv],by rw [map_inv,hv,inv_inv]⟩

omit [IsAdicComplete (maximalIdeal R) R] [CharZero R] [TopologicalSpace R]
  [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
private theorem factor (x : (FractionRing R)ˣ) (ha : Irreducible a) :
    ∃ (m : ℤ) (v : Rˣ), x = parameterUnit a ha ^ m * unitsInto R v := by
  obtain ⟨n,u,he⟩ := Local.factors ha x.val x.ne_zero
  let v := Units.map (integralCopy R).symm.toRingHom.toMonoidHom u
  refine ⟨n,v,Units.ext ?_⟩
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val]
  refine he.trans ?_
  have hv : (unitsInto R v).val = u.val.val :=
    congrArg Subtype.val ((integralCopy R).apply_symm_apply u.val)
  rw [hv]
  rfl

theorem normalized {χ : LocalGroup R →* Rˣ} (H : LubinAtFiniteLevels ha χ) :
    χ = X.χ.comp (projection _) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I:=maximalIdeal R)
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let I := maximalIdeal R ^ n
  haveI : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
  haveI : Finite (R ⧸ I) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  let t : Test (Target R) := {
    H := (R ⧸ I)ˣ, χ := f.comp X.χ,
    locally := (finite_units_lc f).comp_continuous X.continuous }
  obtain ⟨A,e,he,hA⟩ := H n hn
  obtain ⟨x,hg,hx⟩ := simultaneous F A he t g
  obtain ⟨m,u,rfl⟩ := factor x ha
  change f (X.χ (projection _ g)) = f (X.χ ((F.symbol.art _)⁻¹)) at hx
  rw [map_inv X.χ,map_mul,map_zpow,map_mul,map_zpow,
    X.uniformizer,X.units,one_zpow,one_mul] at hx
  apply (Ideal.Quotient.eq (I:=I)).mp
  exact ((Ideal.Quotient.eq (I:=I)).mpr (hA m u g hg)).trans (congrArg Units.val hx.symm)

/-- The canonical character has all the finite tests, each on its own field. -/
theorem from_normalized : LubinAtFiniteLevels ha (X.χ.comp (projection _)) := by
  intro n _
  let I := maximalIdeal R ^ n
  haveI : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
  haveI : Finite (R ⧸ I) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  let t : Test (Target R) := {
    H := (R ⧸ I)ˣ, χ := f.comp X.χ,
    locally := (finite_units_lc f).comp_continuous X.continuous }
  let A := (cut t).layer
  refine ⟨A,(F.single A).choose,(F.single A).choose_spec,?_⟩
  intro m u g hg
  let x := parameterUnit a ha ^ m * unitsInto R u
  have hr : A.res g = F.localData.symbol A x⁻¹ := by
    rw [map_inv]
    exact hg
  have hv : t.χ (F.symbol.art x⁻¹) = t.χ (projection _ g) :=
    (DFunLike.congr_fun (F.evaluations t) x⁻¹).trans
      (F.localData.toReciprocity.at_restriction t x⁻¹ g hr)
  change f (X.χ (F.symbol.art x⁻¹)) = f (X.χ (projection _ g)) at hv
  dsimp only [x] at hv
  rw [map_inv F.symbol.art,map_inv X.χ,map_mul,map_zpow,map_mul,map_zpow,
    X.uniformizer,X.units,one_zpow,one_mul] at hv
  apply (Ideal.Quotient.eq (I:=I)).mp
  exact congrArg Units.val hv.symm

theorem iff_normalized (χ : LocalGroup R →* Rˣ) :
    LubinAtFiniteLevels ha χ ↔ χ = X.χ.comp (projection _) :=
  ⟨fun h ↦ normalized F X h,fun h ↦ h.symm ▸ from_normalized F X⟩

end LubinAtFiniteLevels

end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.LubinAtFiniteLevels.iff_normalized

