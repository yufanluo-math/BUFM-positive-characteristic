import CoreBatch18190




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
    {C : CompactSupport.Action G L} {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open AlgebraicUnits
variable {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

def testLocal (D : CompactSupport.Action (decomp w) (Mu K p b))
    (A : CompactSupport.Action (decomp w) M)
    (r : HTwo D →+ CompactSupport.Circle) :
    invariants (dual A D) →+ HTwo A →+ CompactSupport.Circle :=
  AddMonoidHom.mk' (fun y ↦ r.comp (down (f:=y.val)
    (show LocalRank.Equivariant A D y.val from inv_equivariant y))) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    obtain ⟨t,rfl⟩ := Segment.onto _ _ z
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.add_apply,down_apply,← map_add]
    rfl)

lemma local_lower (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    [Finite M] (ha : IsLocallyConstant A₀) (hm : ∀ m : M, p^b • m = 0)
    (hd : Compatible D (decomp w).subtype) :
    h₀ (dual A₀ D) ≤ h₂ A₀ := by
  let X := (chart_exists hw).some
  let r := (finiteInvariant (standard d) hw X).comp (NormSymbol.brauer hd)
  have h : Function.Injective (testLocal D A₀ r) := by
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
  haveI := (bounded_local d hw hb ha hm).two
  haveI : Finite (HTwo A₀ →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero ((dual_order _).trans_ne Nat.card_pos.ne')
  exact (Nat.card_le_card_of_injective _ h).trans_eq
    ((dual_order (HTwo A₀)).trans (two_order A₀))


lemma finite_local_order (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    [Finite M] (ha : IsLocallyConstant A₀) (hm : ∀ m : M, p^b • m = 0) :
    h₁ A₀ = h₀ A₀ * h₂ A₀ * Nat.card M ^ localDegree p v := by
  have he := (Signed.Complete.completed d p (K:=K)).nonarch v w hw b hb M A₀ ha hm
  obtain ⟨r,hr⟩ := Sites.primary_order hm
  rw [hr,Sites.normalized_finite] at he
  rw [hr]
  exact he

lemma finite_local_ineq (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    [Finite M] (ha : IsLocallyConstant A₀) (hm : ∀ m : M, p^b • m = 0)
    (hd : Compatible D (decomp w).subtype) (hd' : IsLocallyConstant D) :
    h₁ A₀ ≤ h₂ A₀ * h₂ (dual A₀ D) * Nat.card M ^ localDegree p v := by
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  have h := local_lower d hw hb (dual_lc ha hd') (annDual M) hd
  rw [← fix_order (dbl_equiv A₀ D) (bidual K hm)] at h
  rw [finite_local_order d hw hb ha hm,mul_comm (h₀ A₀)]
  gcongr

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


