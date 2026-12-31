import CoreBatch10005


-- Positive.ProjectedTameDiagram
section


/-! # The specialization diagram on a character summand -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.DualPair.Integral RootAction.Radical
namespace Specialization
open scoped Classical
variable {K O E H ι V : Type u} [Field K] [NumberField K] [CommRing O] [Field E]
    [CommGroup H] [Fintype H] [Fintype V] [DecidableEq V] [Fintype ι] [LinearOrder ι]
    {w : RootIdeal K} {v : Place K} {t : K} {A : Matrix V V O}
    {s : GK K → Matrix V V O} {a : H →* Matrix V V O}
    {χ : H →* Oˣ} {c : O}
set_option maxHeartbeats 3100000

namespace PuncturedBase
variable (B : PuncturedBase t s w a A)

include B in
theorem diagram (hw : Above w v) (ht : Small v 1 t)
    (F : Dwork.DualPair.Integral.Frame (Dwork.DualPair.Integral.part a χ c) ι)
    (W : GL ι O) (hW : W.val = F.onMatrix A) (f : O →+* E)
    (R : GK K →* GL ι E) (hR : ∀ g, (R g).val = f.mapMatrix (F.onMatrix (s g))) :
    Nonempty (TameDiagram R w (GeneralLinearGroup.map f W)) := by
  obtain ⟨τ,d,hτ,hd,h⟩ := B.specialize hw ht
  let M := F.cut B.mon (fun z ↦ central _ (B.symmetry z))
  let S := F.onUnit B.S (central _ B.preserves)
  have he : S * M B.δ = W * S := by
    apply Units.ext
    change S.val * F.onMatrix (B.mon B.δ) = W.val * S.val
    rw [hW]
    exact F.change _ _ (central _ (B.symmetry _)) B.loop
  let q := GeneralLinearGroup.map (n:=ι) f
  refine ⟨⟨Deck w,B.δ,τ,hτ,d,hd,q.comp M,q S,?_,fun x ↦ ?_⟩⟩
  · change q (M B.δ) = turn (q S) (q W)
    rw [turn,MulAut.conj_apply,inv_inv,mul_assoc,show M B.δ = S⁻¹ * (W*S) from by rw [← he,inv_mul_cancel_left]]
    simp only [map_mul,map_inv]
  apply Units.ext
  rw [hR,h]
  rfl

end PuncturedBase

end Specialization
end BUFM.PositiveBG

end
end


-- Positive.KummerLissePullback
section


/-! # Pulling a lisse representation back along the two maps to the punctured base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype W] [DecidableEq W] [CommRing O]


variable (D : Diagram w t sectionMap loop) (hw : w.IsPrime) (ht : t ≠ 0)
    (ρ : B₀ →* Matrix W W O) (a : H →* Matrix W W O)
    (ha : ∀ g h, ρ g * a h = a h * ρ g)
include D hw ht ha in
theorem lisse :
    Nonempty (PuncturedBase t (fun g ↦ ρ (sectionMap g)) w a (ρ loop)) := by
  let e := D.C.deckEquiv (inv_ne_zero ht) hw
  let μ := (ρ.comp D.toBase).comp e.symm.toMonoidHom
  refine ⟨⟨μ,fun _ _ ↦ ha _ _,e D.liftLoop,ρ.toHomUnits D.path,fun _ ↦ ha _ _,?_,?_⟩⟩
  · change ρ D.path * ρ (D.toBase (e.symm (e D.liftLoop))) = ρ loop * ρ D.path
    rw [e.symm_apply_apply,← map_mul,← map_mul,D.compare]
  · intro x
    refine ⟨e (D.fromInertia x),D.acts ht x,?_⟩
    change ρ (sectionMap x.val) = ρ (D.toBase (e.symm (e (D.fromInertia x))))
    rw [e.symm_apply_apply,D.section_eq]
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end
