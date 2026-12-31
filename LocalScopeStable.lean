import CoreBatch10519
import BUFM.PolarRestriction




/-! The Tate dual action on the span of the block traces, for both parities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.Polar
open CompactSupport Matrix Pattern Dual Characters
universe u
variable {ι G Z R W : Type u} [Fintype ι] [DecidableEq ι] [Group G] [Group Z]
    [CommRing R] [IsNoetherianRing R] [AddCommGroup W]
    {P : ι → ι → Prop} {χ : R →+ W} {n : ℕ} [NeZero n] [Module (ZMod n) W]
    {d : Symmetry P Z} {ν : Z →* Rˣ} (r : G →* Point d ν)
    (ε : G →* ZMod n) (hn : (n : R) = 0)

open Point

omit [IsNoetherianRing R] in
private theorem conjugate_product (U : (Mat ι R)ˣ) (X Y : Mat ι R) :
    U.val * (X*Y) * U.inv = (U.val * X * U.inv) * (U.val * Y * U.inv) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.inv U.val,U.inv_val,one_mul]

theorem central_adjoint (x : Point d ν) {v : Form ι R} (hv : Central P v) :
    Central P (v.comp (adj d ν x)) := by
  intro X Y hX hY
  have he := hv _ _ (x.preserves hX) (x.preserves hY)
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  rcases sign_cases d.δ x.tag with hp|hn'
  · rw [adj_val,adj_val,parity_pos hp,parity_pos hp,conjugate_product,conjugate_product _ Y]
    simpa only [adj_val,parity_pos hp] using he
  · have hn (M N : Mat ι R) :
        adj d ν x (M*N) = -(adj d ν x N * adj d ν x M) := by
      simp only [adj_val,parity_neg hn',transpose_mul,Matrix.mul_neg,Matrix.neg_mul,neg_neg]
      rw [conjugate_product]
    rw [hn,hn Y,map_neg,map_neg,he]

theorem central_stable (g : G) (m : centralValues (system r ε hn) χ) :
    dual ((restricted d ν).comp r) (scale W ε) g m.val ∈ centralValues (system r ε hn) χ := by
  obtain ⟨m,v,hv,rfl⟩ := m
  refine ⟨v.comp (twisted r ε hn g⁻¹),?_,AddMonoidHom.ext fun x ↦ ?_⟩
  · intro X Y hX hY
    have he := central_adjoint (r g⁻¹) hv X Y hX hY
    rw [LinearMap.comp_apply,LinearMap.comp_apply] at he
    change v (scalar ε hn g⁻¹ • adj d ν (r g⁻¹) (X*Y)) =
      v (scalar ε hn g⁻¹ • adj d ν (r g⁻¹) (Y*X))
    rw [map_smul,map_smul,he]
  · have he := asChar_boundary (system r ε hn) (χ := χ) (g := g) v x
    rw [d₀,AddMonoidHom.sub_apply,map_sub,asChar_eval] at he
    exact sub_left_inj.mp he

end BUFM.Polar
#print axioms BUFM.Polar.central_stable

