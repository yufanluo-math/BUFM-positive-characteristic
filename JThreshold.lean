import CoreBatch10143



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

namespace Layers

theorem separation [∀ j, Nonempty (E j)] [∀ i, Nonempty (D i)] [CharZero K]
    (e : K ≃+* ℂ) (T : PanelTopology P) (l : Local.Factors P)
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (hc : ∀ i, Factors.Cuspidal P (s i))
    (hi : Factors.Simple (b.tensor L s (b.normalize P d a) μ))
    {τ : c.group P →* End K V} (hτ : letI := T.top; letI := T.ring; LocallyFixed τ)
    (hu : ∀ x ∈ radicalIn c P, τ x = 1)
    (hd : ∀ j : J, ∀ S : Set (E j), ProperSet S →
      Delta (τ.comp (c.insert P j)) (radical S P.F) = ⊤) :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    ∀ M : Member ((translate t).comp (c.group P).subtype) τ,
    ∃ k : Key ι, test k M.A ∧ ¬ test k M.kernel := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  letI := normal_unipotent (P:=P) c
  intro t M
  let C := parabolic_cells T d b c
  obtain ⟨σ,D,hD,N,he,hp⟩ := C.stratum (σ:=t) (ρ:=τ) (block_compact b T d) M
  have ht : ∀ u ∈ radicalIn b P, t u = 1 := fun u hu ↦
    tensor_on_radical b L s d a μ ⟨u.val,hu⟩
  have hU := inside_bound (unipotent_bounded c T l) (c.contained P)
  have hl : Aligns b c σ.symm := by
    apply aligned_first b L s d a μ c σ hc
    exact fibre_not_zero hU (move_fixed _ _ (tensor_fixed b L s d a μ T hs))
      (cross_closed (block_closed T b) _ _) hu N
  have hr := aligned_second b d c σ e T l hτ hu hd ht N
  obtain ⟨m⟩ := reordered b c σ hl hr
  have F : Geometry (t.comp (twistCross b c σ P)) (radicalIn c P) (lattice c P) :=
    ⟨cross_closed (block_closed T b) _ _,hU,integral_chunk c T,
      left_trivial b L s d a μ c σ hl⟩
  have hker := exact_kernel F (clippingProj b c σ P) m.factor hu
    (simple_at_overlap b c σ hi ht hl) N
  let Z := {w : Equiv.Perm ι | Cells.weyl w ∈ D}
  have hz : zone (b.group P) (c.group P) Z = D := is_zone b c T d hD
  refine ⟨(code c,σ,Z),⟨c.group P,c.unipotentPart P,described c P,?_⟩,?_⟩
  · obtain ⟨y,hy,hn⟩ := N.ne
    rw [he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change alive (c.group P) (c.unipotentPart P) σ (zone (b.group P) (c.group P) Z) M.A
    rw [hz]
    exact ⟨x,hx,fun hh ↦ hn (member_vanish (loc_elliptic hU) (induction_fixed _) hu N _
      (by rw [he]; exact ⟨_,hx,rfl⟩) hh)⟩
  rintro ⟨Q,U,hqu,h⟩
  obtain ⟨rfl,rfl⟩ := unique (described c P) hqu
  change alive (c.group P) (c.unipotentPart P) σ (zone (b.group P) (c.group P) Z) M.kernel at h
  rw [hz] at h
  obtain ⟨x,hx,hn⟩ := h
  have hx' : x ∈ M.A ⊓ away t D := ⟨hx.1.1,hx.2⟩
  apply hn
  apply hker
  exact ⟨by rw [he]; exact ⟨_,hx',rfl⟩,(hp x hx').trans hx.1.2⟩

#print axioms separation

end Layers

end BUFM.LLC
end
