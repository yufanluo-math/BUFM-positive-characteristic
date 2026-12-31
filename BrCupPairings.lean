import KDPairings
import CoreBatch19189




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

open Signed.Vector Signed.Earth

theorem Context.top (C : Context K G U p b) [T2Space G] [Fintype U] :
    TopPairing C.scalar := by
  intro M _ _ A ha hm
  obtain ⟨H,ho,h,hw,hi⟩ := C.shrink ha
  obtain ⟨F,iF,hF,aF,V,e,_⟩ := open_field C.q (H:=H) ho
  haveI := compact_galois (K:=K)
  haveI : CompactSpace G := by
    apply isCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr C.q.quotient.surjective]
    exact isCompact_range C.q.quotient.continuous
  haveI : Finite (X₀ H) := Subgroup.quotient_finite_of_isOpen H ho
  haveI := finite_mu F p b
  exact C.give (Orbit.basis F p b) ha hm Orbit.annRoots ho h hw
    (C.upper_bound ho e (Orbit.compat C.compatible e hw) hi)

theorem cups (d : FiniteReciprocity.{u}) (t : RealBase K) (p : ℕ) [Fact p.Prime] :
    CompactSecond.FiniteRing.DetectionAt K p := by
  intro S hs hp R U _ f hf D hd G _ _ _ _ π q e hl he Ω b hb M _ _ _ A ha ht
  let C : Context K G U p b := ⟨d,t,globalLaw d p,S,hs,hp,R,f,hf,D,hd,π,q,e,hl,he,hb⟩
  have hm (x : M) : p^b • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p^b)),ZMod.natCast_self,zero_smul]
  exact C.from_top C.scalar_inj C.top ha hm ht

theorem kernelPairings (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    Published.KernelPairings d K := Signed.Earth.pairings d K (cups d)



end Fibre

end BUFM.PositiveBG.GlobalBrauer
end

