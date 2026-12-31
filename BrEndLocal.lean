import CoreBatch18184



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
namespace Last
variable {G U : Type u} [Group G] [TopologicalSpace G]
  {p b : ℕ} [Fact p.Prime] {π : GK K →* G} {e : G →* ℤ_[p]}
  {S : Set (Place K)} {R : Infinity K} {f : U → Place K ⊕ R.W}
  {D : U → Subgroup (GK K)} {φ : ∀ i, Invariant (D i).subtype}

variable {H : Subgroup (GK K)} {W : CompactSupport.Action H (Mu K p b)}

lemma roots_inj [CompactSpace H] (h : Compatible W H.subtype) :
    Function.Injective (NormSymbol.brauer h) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨z,rfl⟩ := (Segment.onto _ _) a
  rw [brauer_value] at ha
  obtain ⟨u,hu,he⟩ := (zero_iff _).mp ha
  have eq (g k : H) : (z.val g k).val = d₁ (algebraic H.subtype) u g k :=
    congrFun (congrFun he g) k
  have hc : Z₁ (algebraic H.subtype) (fun g ↦ p^b • u g) := by
    refine ⟨hu.comp (fun x ↦ p^b • x),?_⟩
    intro g k
    rw [Signed.Kummer.mult_d1,← eq]
    exact (z.val g k).prop
  obtain ⟨x,hx⟩ := absolute_hilbert_ninety (l:=H.subtype) continuous_subtype_val
    Subtype.val_injective hc
  obtain ⟨y,rfl⟩ := KRam.divisible (pow_ne_zero b (Fact.out : p.Prime).ne_zero) x
  let t := d₀ (algebraic H.subtype) y
  have hy (g : H) : p^b • (u g - t g) = 0 := by
    rw [nsmul_sub,show p^b • u g = _ from congrFun hx g]
    simp only [t,d₀,map_nsmul,nsmul_sub,sub_self]
  let a : H → Mu K p b := fun g ↦ ⟨_,hy g⟩
  apply (zero_iff _).mpr
  refine ⟨a,?_,funext fun g ↦ funext fun k ↦ Subtype.ext ?_⟩
  · have hl : IsLocallyConstant t :=
      ((smoothSc y).comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const y)
    exact IsLocallyConstant.desc _ Subtype.val (hu.sub hl) Subtype.val_injective
  change (z.val g k).val = (d₁ W a g k).val
  rw [eq,d₁,d₁,AddSubgroup.coe_sub,AddSubgroup.coe_add,h.acts]
  change _ = d₁ (algebraic H.subtype) (fun g ↦ u g - t g) g k
  rw [KRam.sub_d1,show d₁ (algebraic H.subtype) t g k = 0 from d₁_d₀ _ _ _ _,sub_zero]
  rfl

variable {ξ : Place K ⊕ R.W} {ψ : Invariant H.subtype}

lemma site_inj (hφ : TraceAt (traces d) R ξ H ψ)
    (h : Compatible W H.subtype) :
    Function.Injective (ψ.comp (NormSymbol.brauer h)) := by
  cases hφ with
  | finite v w hw =>
    haveI := compact_decomp w
    have hι : Function.Injective ((traces d v).value hw) := AtCompletion.induced_injective _ _ _
    exact hι.comp (roots_inj h)
  | real i =>
    haveI := (R.lift i).finite
    exact (AtReal.brauer_injective (R.lift i)).comp (roots_inj h)

lemma site_killed (h : Compatible W H.subtype) (ψ : Invariant H.subtype)
    (z : HTwo W) : p^b • ψ (NormSymbol.brauer h z) = 0 := by
  rw [← map_nsmul,← map_nsmul,Signed.Tunnel.two_killed W (p:=p^b)
    (fun x ↦ Subtype.ext x.property) z,map_zero,map_zero]

lemma site_real {σ : K →+* ℂ} (hc : RealLift σ c)
    (z : HTwo (algebraic hc.subgroup.subtype)) :
    (2 : ℕ) • AtReal.brauer hc z = 0 := by
  rw [two_smul]
  change AtReal.valueAtTwo z + AtReal.valueAtTwo z = 0
  unfold AtReal.valueAtTwo
  split
  · exact zero_add _
  exact AtReal.double_midpoint

end Last

end BUFM.PositiveBG.GlobalBrauer
end





