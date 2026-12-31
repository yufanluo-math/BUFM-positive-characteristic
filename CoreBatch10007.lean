import CoreBatch00744
import CoreBatch00293
import CoreBatch00306
import CoreBatch00456
import CoreBatch00388
import CoreBatch00256
import CoreBatch00414
import CoreBatch00487
import CoreBatch00290
import CoreBatch00755
import CoreBatch00425
import CoreBatch00255
import CoreBatch00464
import CoreBatch00259
import CoreBatch00424
import CoreBatch00312


-- Positive.SimpleOnChart
section



/-! # Irreducible smooth representations in the chosen matrix coordinates -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing UnitaryForm OrdinaryGroup
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F]
    {i : I} {L : Panel.Place.{u}} {P}
namespace Chart
variable (C : P.Chart ι i L)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000

variable {D : P.Uniform} {Y : Submodule F (D.points → F)} {a : D.model.AutomorphicPart Y}
    {W : Submodule F Y} {V : Type u} [AddCommGroup V] [Module F V]
    {s : P.G i →* Module.End F V}

def pull (s : P.G i →* Module.End F V) : GL ι L.F →* Module.End F V :=
  s.comp C.e.symm.toMonoidHom

theorem simple {W : Submodule F V} (h : SimplePart s W) :
    SimplePart (C.pull s) W := by
  refine ⟨h.1,fun g ↦ h.2.1 (C.e.symm g),fun E he hp ↦ h.2.2 E he ?_⟩
  intro g
  have hm := hp (C.e g)
  change ∀ v ∈ E, s (C.e.symm (C.e g)) v ∈ E at hm
  rw [C.e.symm_apply_apply] at hm
  exact hm

theorem irred (h : SimplePart (a.atPlace (P.single i).inl) W) :
    letI := C.t.top
    Panel.Frame.IrreducibleSmooth (P:=L) (V:=↥W) (C.pull h.2.1.subaction) := by
  letI := C.t.top
  haveI := C.t.ring
  let m : GL ι L.F →* D.model.H := (P.single i).inl.comp C.e.symm.toMonoidHom
  have hm : Continuous m := (P.insertOne_cont i).comp C.bwd
  have he : SimplePart (a.atPlace m) W := C.simple h
  exact Panel.on_subspace (L:=fun _ : PUnit.{u+1} ↦ L) (k:=PUnit.unit) (ι:=ι) he hm

end Chart

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.OneFactorExists
section




/-! # Obtaining a simple local module on any matrix chart -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing UnitaryForm OrdinaryGroup
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F]
    {i : I} {L : Panel.Place.{u}} {P}
namespace Chart
variable (C : P.Chart ι i L)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000

variable {D : P.Uniform} {Y : Submodule F (D.points → F)} {a : D.model.AutomorphicPart Y}
    {W : Submodule F Y} {V : Type u} [AddCommGroup V] [Module F V]
    {s : P.G i →* Module.End F V}

abbrev incl := (P.atOne C.e).inl

theorem has_simple (a : D.model.AutomorphicPart Y) (j : ℂ ≃+* F) :
    ∃ W : Submodule F Y, SimplePart (a.atPlace (P.single i).inl) W := by
  letI : CharZero F := ⟨fun a b e ↦ by
    have h := congrArg j.symm e
    rw [map_natCast,map_natCast] at h
    exact Nat.cast_injective (R:=ℂ) h⟩
  haveI : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr a.simple.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Y)
  obtain ⟨D,h,_⟩ := a.at_vector j (P.single i)
    (show Continuous ((P.single i).applied) from (P.insertOne_cont i).comp (P.ev_cont i)) hx
  exact ⟨D,h⟩

theorem has_chart_simple (a : D.model.AutomorphicPart Y) (j : ℂ ≃+* F) :
    ∃ W : Submodule F Y, SimplePart (a.atPlace C.incl) W := by
  obtain ⟨D,h⟩ := has_simple (i:=i) a j
  exact ⟨D,C.simple h⟩

end Chart
end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.SphericityOnALocalChart
section



/-! # Sphericity is measured on any one simple local summand -/
noncomputable section
namespace BUFM.Control.Adeles.Bundle.Chart
open Jacquet Jacquet.UnitaryForm
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {P : Bundle I}
    {L : Panel.Place.{u}} {i : I} {C : P.Chart ι i L} {U : Subgroup (GL ι L.F)}
    {D : P.Uniform} {Y : Submodule F (D.points → F)} (a : D.model.AutomorphicPart Y)

theorem fixed_eq (hc : C.Preserves U) :
    FixSpace (F:=F) (V:=↥Y) ((a.atPlace (P.single i).inl).comp (P.K i).subtype) =
    FixSpace (F:=F) (V:=↥Y) ((a.atPlace C.incl).comp U.subtype) := by
  ext x
  constructor
  · intro h g
    have hg : C.e.symm g.val ∈ P.K i := (hc _).mp (by
      rw [C.e.apply_symm_apply]
      exact g.prop)
    exact h ⟨C.e.symm g.val,hg⟩
  · intro h g
    have hg := h ⟨C.e g.val,(hc _).mpr g.prop⟩
    change a.whole (P.insertOne i (C.e.symm (C.e g.val))) x = x at hg
    rw [C.e.symm_apply_apply] at hg
    exact hg

theorem fixed_simple (hc : C.Preserves U) {W : Submodule F Y}
    (h : SimplePart (a.atPlace C.incl) W) :
    FixSpace (F:=F) (V:=↥Y) ((a.atPlace (P.single i).inl).comp (P.K i).subtype) ≠ ⊥ ↔
    FixSpace (F:=F) (V:=↥W) (h.2.1.subaction.comp U.subtype) ≠ ⊥ := by
  rw [fixed_eq a hc]
  exact (P.atOne C.e).fixed_in_simple a.irreducible h U

end BUFM.Control.Adeles.Bundle.Chart

end
end


-- Positive.CompactModuloLower
section




/-! # Compactness for the opposite Borel by reversing the order -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

open Matrix Control.Steinberg
variable {ι E V : Type u} [Fintype ι] [LinearOrder ι] [Field E]
    [TopologicalSpace (GL ι E)] [IsTopologicalGroup (GL ι E)]
    [AddCommGroup V] [Module F V] {s : GL ι E →* Module.End F V} {O : Subring E}

open Isobaric.Chamber PositiveBG.PlaceRing

theorem lower_compact {P : Panel.Place.{u}} (t : PanelTopology P) (d : P.Valuation)
    (ι : Type u) [Fintype ι] [LinearOrder ι] :
    letI := t.top
    CompactMod (lower ι P.F) := by
  letI := t.top
  refine ⟨P.hyp ι,t.compact_gl ι,fun g ↦ ?_⟩
  have h : FactorsThrough (lower ι P.F) (P.hyp ι) := iwasawa d (OrderDual ι)
  obtain ⟨b,k,hg⟩ := h g
  exact ⟨⟨b.val,b.prop⟩,k.val,k.prop,hg⟩

end Rect
end BUFM.Jacquet

end
end


-- Positive.SmoothBorelQuotient
section



/-! # Factoring a smooth quotient character in the normalized Borel convention -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

open Filter Topology

theorem continuous_full [TopologicalSpace P.F] :
    Continuous (P.fullTorus ι) := by
  rw [Units.continuous_iff]
  constructor
  · apply continuous_matrix
    intro i j
    simp only [Function.comp_apply,Place.torus_matrix,diagonal_apply]
    split
    · exact Units.continuous_val.comp (continuous_apply _)
    exact continuous_const
  apply continuous_matrix
  intro i j
  simp only [← map_inv,Place.torus_matrix,diagonal_apply]
  split
  · exact Units.continuous_coe_inv.comp (continuous_apply _)
  exact continuous_const

variable {w : F} (d : P.Valuation) (hw : w ≠ 0)
    (μ : (ι → P.Fˣ) →* F)

def axisChar (i : ι) : P.Fˣ →* F :=
  μ.comp (MonoidHom.mulSingle (fun _ : ι ↦ P.Fˣ) i)

def coordinates (i : ι) : P.Fˣ →* F :=
  axisChar μ i * (D.modAxis d hw i).comp invMonoidHom

theorem normalized_borel :
    D.borelCharacter d hw (D.coordinates d hw μ) = μ.comp (P.diagonalMap ι) := by
  apply MonoidHom.ext
  intro b
  let t := P.diagonalMap ι b
  change (∏ i, D.modAxis d hw i (t i)) * (∏ i, D.coordinates d hw μ i (t i)) = μ t
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, μ (Pi.mulSingle i (t i)) := by
      apply Finset.prod_congr rfl
      intro i _
      change D.modAxis d hw i (t i) *
        (μ (Pi.mulSingle i (t i)) * D.modAxis d hw i (t i)⁻¹) = _
      rw [mul_left_comm,← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = μ t := by rw [← map_prod,Finset.univ_prod_mulSingle]

variable {r} [TopologicalSpace P.F] [IsTopologicalRing P.F]
    (h : IrreducibleSmooth (P:=P) r)
    (q : V →ₗ[F] F) (hq : q ≠ 0)
    (ht : ∀ t v, q (r (P.fullTorus ι t) v) = μ t * q v)

include h hq ht in
theorem open_coordinates (ho : IsOpen {u : P.Fˣ | d.order u = 0}) (i : ι) :
    IsOpen ((D.coordinates d hw μ i).ker : Set P.Fˣ) := by
  obtain ⟨v,hv⟩ : ∃ x, q x ≠ 0 := by
    by_contra! he
    exact hq (LinearMap.ext he)
  obtain ⟨U,hu⟩ := h.smooth v
  let j := MonoidHom.mulSingle (fun _ : ι ↦ P.Fˣ) i
  have hj : Continuous (P.fullTorus ι ∘ j) :=
    continuous_full.comp (continuous_mulSingle (π:=fun _ : ι ↦ P.Fˣ) i)
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  have h₀ : ∀ᶠ a in 𝓝 (1 : P.Fˣ), d.order a = 0 :=
    ho.mem_nhds d.toDiscrete.one
  have h₁ : ∀ᶠ a in 𝓝 (1 : P.Fˣ), P.fullTorus ι (j a) ∈ U :=
    (hj.tendsto 1).eventually (U.isOpen.mem_nhds (by simpa using U.one_mem))
  filter_upwards [h₀,h₁] with a ha ha'
  have he : μ (j a) = 1 := by
    apply mul_right_cancel₀ hv
    rw [← ht,hu _ ha',one_mul]
  change μ (j a) * w^(-Torus.exponent (D.e i) * d.order a⁻¹) = 1
  rw [he,d.inverse,ha,neg_zero,mul_zero,zpow_zero,one_mul]

end BUFM.Control.Panel.Frame

end
end


-- Positive.EmbeddingFromJacquet
section


/-! # Principal series embeddings from the nonvanishing of Jacquet coinvariants -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

open Filter Topology

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]
    {w : F} (d : P.Valuation) (hw : w ≠ 0)

theorem principal_of_nonzero [IsAlgClosed F]
    (hc : IsCompact (P.hyp ι : Set (Matrix ι ι P.F)ˣ))
    (ho : IsOpen {u : P.Fˣ | d.order u = 0}) :
    D.PrincipalCriterion d hw := by
  intro V _ _ r h hr
  obtain ⟨f,hf,μ,he⟩ := D.jacquet_character h d hc
  let q := f.comp (Torus.image r D.H)
  have hq : q ≠ 0 := by
    intro hq
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (coinvKer r D.H).mkQ_surjective v
    exact DFunLike.congr_fun hq x
  have ht (t : ι → P.Fˣ) (v : V) :
      q (r (P.fullTorus ι t) v) = μ t * q v :=
    he t (Torus.image r D.H v)
  let χ := D.coordinates d hw μ
  let η := D.borelCharacter d hw χ
  have hb (b : P.standardB ι) (v : V) : q (r b.val v) = η b * q v := by
    have hη : η b = μ (P.diagonalMap ι b) :=
      DFunLike.congr_fun (D.normalized_borel d hw μ) b
    rw [hη]
    unfold q
    rw [LinearMap.comp_apply,D.upper_action,he]
    rfl
  have hs (v : V) : (fun g ↦ q (r g v)) ∈ induced η := by
    constructor
    · intro b g
      dsimp only
      rw [map_mul,Module.End.mul_apply,hb]
    obtain ⟨U,hu⟩ := h.smooth v
    filter_upwards [U.mem_nhds_one] with a ha
    intro g
    rw [map_mul,Module.End.mul_apply,hu a ha]
  let l : V →ₗ[F] induced η := {
    toFun v := ⟨_,hs v⟩
    map_add' x y := Subtype.ext (funext fun g ↦ by
      change q (r g (x+y)) = q (r g x) + q (r g y)
      rw [map_add,map_add])
    map_smul' a x := Subtype.ext (funext fun g ↦ by
      change q (r g (a • x)) = a • q (r g x)
      rw [map_smul,map_smul]) }
  have hl (g) (v : V) : l (r g v) = Series.action η g (l v) := by
    apply Subtype.ext
    funext x
    change q (r x (r g v)) = q (r (x*g) v)
    rw [map_mul,Module.End.mul_apply]
  have hi : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot]
    have hu : ∀ g, ∀ v ∈ LinearMap.ker l, r g v ∈ LinearMap.ker l := by
      intro g v hv
      rw [LinearMap.mem_ker,hl,LinearMap.mem_ker.mp hv,map_zero]
    rcases h.simple _ hu with h₀|h₀
    · exact h₀
    exfalso
    apply hq
    ext v
    have hv : l v = 0 := LinearMap.mem_ker.mp (by rw [h₀]; trivial)
    have H : q (r 1 v) = 0 := congrFun (congrArg Subtype.val hv) 1
    rw [map_one,Module.End.one_apply] at H
    exact H
  exact ⟨χ,⟨⟨D.open_coordinates d hw μ h q hq ht ho,l,hi,hl⟩⟩⟩

end BUFM.Control.Panel.Frame

end
end


-- Positive.FromIwahoriInvariantsToAnUnramifiedPrincipalEmbedding
section




/-! # An unramified principal series embedding from an Iwahori fixed vector -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

open Filter Topology

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]
    {w : F} (d : P.Valuation) (hw : w ≠ 0)

namespace Spherical

theorem of_iwahori [IsAlgClosed F] [CharZero F]
    (hc : IsCompact (P.hyp ι : Set (Matrix ι ι P.F)ˣ))
    (ho : IsOpen {u : P.Fˣ | d.order u = 0})
    (h : IrreducibleSmooth (P:=P) r) (hfix : FullLevel.HasVector (A:=P) r) :
    D.UnramifiedSupport d hw r := by
  obtain ⟨f,hf,μ,he,hu⟩ := unramified D d h hc hfix
  let q := f.comp (Torus.image r D.H)
  have hq : q ≠ 0 := by
    intro hq
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (coinvKer r D.H).mkQ_surjective v
    exact DFunLike.congr_fun hq x
  have ht (t : ι → P.Fˣ) (v : V) :
      q (r (P.fullTorus ι t) v) = μ t * q v :=
    he t (Torus.image r D.H v)
  let χ := D.coordinates d hw μ
  let η := D.borelCharacter d hw χ
  have hb (b : P.standardB ι) (v : V) : q (r b.val v) = η b * q v := by
    have hη : η b = μ (P.diagonalMap ι b) :=
      DFunLike.congr_fun (D.normalized_borel d hw μ) b
    rw [hη]
    unfold q
    rw [LinearMap.comp_apply,D.upper_action,he]
    rfl
  have hs (v : V) : (fun g ↦ q (r g v)) ∈ induced η := by
    constructor
    · intro b g
      dsimp only
      rw [map_mul,Module.End.mul_apply,hb]
    obtain ⟨U,hu⟩ := h.smooth v
    filter_upwards [U.mem_nhds_one] with a ha
    intro g
    rw [map_mul,Module.End.mul_apply,hu a ha]
  let l : V →ₗ[F] induced η := {
    toFun v := ⟨_,hs v⟩
    map_add' x y := Subtype.ext (funext fun g ↦ by
      change q (r g (x+y)) = q (r g x) + q (r g y)
      rw [map_add,map_add])
    map_smul' a x := Subtype.ext (funext fun g ↦ by
      change q (r g (a • x)) = a • q (r g x)
      rw [map_smul,map_smul]) }
  have hl (g) (v : V) : l (r g v) = Series.action η g (l v) := by
    apply Subtype.ext
    funext x
    change q (r x (r g v)) = q (r (x*g) v)
    rw [map_mul,Module.End.mul_apply]
  have hi : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot]
    have hu : ∀ g, ∀ v ∈ LinearMap.ker l, r g v ∈ LinearMap.ker l := by
      intro g v hv
      rw [LinearMap.mem_ker,hl,LinearMap.mem_ker.mp hv,map_zero]
    rcases h.simple _ hu with h₀|h₀
    · exact h₀
    exfalso
    apply hq
    ext v
    have hv : l v = 0 := LinearMap.mem_ker.mp (by rw [h₀]; trivial)
    have H : q (r 1 v) = 0 := congrFun (congrArg Subtype.val hv) 1
    rw [map_one,Module.End.one_apply] at H
    exact H
  refine ⟨χ,?_,⟨⟨D.open_coordinates d hw μ h q hq ht ho,l,hi,hl⟩⟩⟩
  intro i x hx
  change μ (Pi.mulSingle i x) * w^(-Torus.exponent (D.e i) * d.order x⁻¹) = 1
  rw [hu _ (single_unit d hx i),d.inverse,hx,neg_zero,mul_zero,zpow_zero,one_mul]

end Spherical
end BUFM.Control.Panel.Frame

end
end


-- Positive.TheGeometricallyTransitiveCase
section


/-! # Geometrically transitive sets give smooth geometrically integral covers -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial
open Reduction Primes
universe u
variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {Y Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK K}
    {ρ : Γ →* Equiv.Perm Y} {m : ℕ} {P : LinePaths pr m}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

variable {U : GenericPoint pr m} (V : U.Cover P ρ)
    (orbit : ∀ x y : Y, ∃ g ∈ pr.ker, ρ g x = y)

include orbit in
theorem GenericPoint.Cover.integral [Nonempty Y] :
    IsDomain (V.A ⊗[K] AlgebraicClosure K) := by
  apply geometric_domain V.generic
  intro x y
  obtain ⟨g,hg,rfl⟩ := orbit x y
  obtain ⟨s,rfl⟩ := (show g ∈ U.monodromy.range by rw [U.range_eq];exact hg)
  exact ⟨s,fun a ↦ V.act s a x⟩

def GenericPoint.Cover.family [NumberField K] [Nonempty Y]
    (orbit : ∀ x y : Y, ∃ g ∈ pr.ker, ρ g x = y) (hm : 0 < m) :
    Specialization.Family K where
  A := V.A
  smooth := smooth_over_line (R := U.R) m
  connected := V.integral orbit
  degree := m
  pos := hm
  t := U.parameter V.A
  omitted := line_omits_roots (K := K) (R := U.R) m
  onto := all_parameters (P := P) (ρ := ρ) V.fibre

theorem FiniteEtale.classifies [NumberField K] (h : P.FiniteEtale) (hm : 0 < m) :
    P.Classifies := by
  intro Y _ _ ρ hc ht
  obtain ⟨U,hU⟩ := h
  obtain ⟨V⟩ := hU Y ρ hc
  refine ⟨V.family ht hm,rfl,⟨V.zero.e,V.zero.equivariant⟩,?_⟩
  intro H _ _ _ W t hn
  let f := V.fibre W t hn
  exact ⟨f.e,f.equivariant⟩

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.OrdersOfLeviDeterminants
section



/-! # Valuations of the determinants of the diagonal blocks -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
variable (d : Blocks ι D) (P : Panel.Place.{u})

variable (v : P.Valuation)

def valDet (g : d.group P) (i : I) : ℤ :=
  v.order (GeneralLinearGroup.det (d.project P i g))

theorem valDet_mul (g h : d.group P) (i : I) :
    d.valDet P v (g*h) i = d.valDet P v g i + d.valDet P v h i := by
  rw [valDet,map_mul,map_mul,v.mul]
  rfl

theorem valDet_one (i : I) : d.valDet P v 1 i = 0 := by
  rw [valDet,map_one,map_one,v.toDiscrete.one]

theorem corner_integral (g : d.group P) (h : g.val ∈ P.hyp ι) (i : I) :
    (GeneralLinearGroup.det (d.project P i g)).val ∈ P.O := by
  let x : Matrix (D i) (D i) P.O := Matrix.of fun a b ↦
    ⟨_,Panel.Place.hyp_entry h (d.row i a) (d.row i b)⟩
  have e : P.O.subtype.mapMatrix x = (d.project P i g).val := rfl
  change (d.project P i g).val.det ∈ P.O
  rw [← e,← RingHom.map_det]
  exact x.det.prop

theorem valDet_hyp (g : d.group P) (h : g.val ∈ P.hyp ι) :
    d.valDet P v g = 0 := by
  funext i
  apply v.zero_if (d.corner_integral P g h i)
  rw [← map_inv,← map_inv]
  exact d.corner_integral P g⁻¹ ((P.hyp ι).inv_mem h) i

theorem kernel_open (t : PositiveBG.PlaceRing.PanelTopology P)
    (f : d.group P →* Multiplicative ℤ)
    (h : ∀ g, d.valDet P v g = 0 → f g = 1) :
    letI := t.top
    IsOpen (f.ker : Set (d.group P)) := by
  letI := t.top
  letI := t.ring
  refine Subgroup.isOpen_mono (H₁:=(P.hyp ι).subgroupOf (d.group P))
    (fun g hg ↦ h g (d.valDet_hyp P v g hg)) ?_
  exact (t.open_gl ι).isOpen_range.preimage continuous_subtype_val

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ParabolicModulusAndStringExponents
section


/-! # The integral exponent of the positive square root of the residue cardinality -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped Multiplicative
variable (a : I → ℕ) (s : I → ℤ) (m : I → ℤ)

/-- The upper block (i,j) has action X ↦ gᵢ X gⱼ⁻¹.
The absolute value of a uniformizer is the inverse residue cardinality. -/
def modulusDegree : ℤ :=
  ∑ i, ∑ j, if i < j then (a i:ℤ)*m j - (a j:ℤ)*m i else 0

/-- The shift |det| to the power j - (b-1)/2 contributes s = b-1-2j. -/
def normalizedDegree : ℤ := modulusDegree a m + ∑ i, s i * m i

theorem normalized_add (r : I → ℤ) :
    normalizedDegree a s (m+r) = normalizedDegree a s m + normalizedDegree a s r := by
  unfold normalizedDegree modulusDegree
  rw [add_add_add_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j
    · simp only [if_pos h,Pi.add_apply]
      ring
    · simp [h]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem normalized_zero : normalizedDegree a s 0 = 0 := by
  simp [normalizedDegree,modulusDegree]

variable (d : Blocks ι D) (P : Panel.Place.{u}) (v : P.Valuation)

def normalize (s : I → ℤ) : d.group P →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (normalizedDegree (fun i ↦ Fintype.card (D i)) s
    (d.valDet P v g))
  map_one' := by
    rw [show d.valDet P v 1 = 0 from funext (d.valDet_one P v),normalized_zero]
    rfl
  map_mul' g h := by
    rw [show d.valDet P v (g*h) = d.valDet P v g + d.valDet P v h from
      funext (d.valDet_mul P v g h),normalized_add]
    rfl

theorem normalize_open (s : I → ℤ) (t : PositiveBG.PlaceRing.PanelTopology P) :
    letI := t.top
    IsOpen ((d.normalize P v s).ker : Set (d.group P)) := by
  refine d.kernel_open P v t _ (fun g hg ↦ ?_)
  change Multiplicative.ofAdd (normalizedDegree _ s (d.valDet P v g)) = 1
  rw [hg,normalized_zero]
  rfl

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ProductOfNormalizedParabolicFactors
section


/-! # Separating the parabolic modulus from the absolute value twists -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped Multiplicative
variable (a : I → ℕ) (s : I → ℤ) (m : I → ℤ)

variable {R : Type*} [Field R] (w : Rˣ)

omit [LinearOrder I] [Fintype I] in
theorem zpow_finset (f : I → ℤ) (A : Finset I) : w ^ (∑ i ∈ A, f i) =
    ∏ i ∈ A, w ^ (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i t hi h => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add,h]

theorem modulus_product :
    w ^ modulusDegree a m =
      ∏ i, ∏ j, if i < j then
        (w ^ m j) ^ (a i) / (w ^ m i) ^ (a j) else 1 := by
  rw [modulusDegree,zpow_finset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zpow_finset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : i < j
  · rw [if_pos h,if_pos h,zpow_sub,mul_comm (a i:ℤ),mul_comm (a j:ℤ),
      zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,div_eq_mul_inv]
  rw [if_neg h,if_neg h,zpow_zero]

theorem normalized_product :
    w ^ normalizedDegree a s m =
      (∏ i, ∏ j, if i < j then
        (w ^ m j) ^ (a i) / (w ^ m i) ^ (a j) else 1) *
        ∏ i, (w ^ m i) ^ (s i) := by
  rw [normalizedDegree,zpow_add,modulus_product,zpow_finset]
  refine congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ ↦ ?_))
  rw [mul_comm (s i),zpow_mul]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheDegreeOfTheBorelModulusOnSingletonBlocks
section



/-! # The singleton-block modulus in the standard ordering -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

open Finset

theorem lower_count (e : ι ≃o Fin n) (i : ι) (a : ℤ) :
    (∑ j, if j < i then a else 0) = (e i).val * a := by
  rw [Fintype.sum_equiv e.toEquiv _ (fun j ↦ if j < e i then a else 0)
    (fun j ↦ by simp),← sum_filter]
  have he : univ.filter (fun j ↦ j < e i) = Iio (e i) := by ext; simp
  rw [he,sum_const,Fin.card_Iio,nsmul_eq_mul]

theorem upper_count (e : ι ≃o Fin n) (i : ι) (a : ℤ) :
    (∑ j, if i < j then a else 0) = ((n:ℤ)-1-(e i).val) * a := by
  rw [Fintype.sum_equiv e.toEquiv _ (fun j ↦ if e i < j then a else 0)
    (fun j ↦ by simp),← sum_filter]
  have he : univ.filter (fun j ↦ e i < j) = Ioi (e i) := by ext; simp
  rw [he,sum_const,Fin.card_Ioi,nsmul_eq_mul]
  have hi := (e i).isLt
  congr 1
  omega

theorem exponent_sum (e : ι ≃o Fin n) (m : ι → ℤ) :
    Blocks.normalizedDegree (fun _ ↦ 1) (fun _ ↦ 0) m =
      ∑ i, -Torus.exponent (e i) * m i := by
  have he (i j : ι) : (if i < j then m j - m i else 0) =
      (if i < j then m j else 0) - (if i < j then m i else 0) := by
    split <;> simp
  simp only [Blocks.normalizedDegree,Blocks.modulusDegree,Nat.cast_one,one_mul,
    zero_mul,sum_const_zero,add_zero,he,sum_sub_distrib]
  rw [sum_comm (f:=fun i j ↦ if i < j then m j else 0),← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [lower_count e,upper_count e,Torus.exponent]
  ring

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheDiagonalLeviAsTheStandardBorel
section




/-! # The Borel as the parabolic with one element in every block -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

abbrev Point := PUnit.{u+1}

def blocks (ι : Type u) [LinearOrder ι] : Blocks ι (fun _ : ι ↦ Point.{u}) where
  e := ⟨fun i ↦ ⟨i,default⟩,fun x ↦ x.1,fun _ ↦ rfl,fun ⟨i,t⟩ ↦ by cases t; rfl⟩
  sorted := monotone_id

theorem group_eq : (blocks ι).group P = P.standardB ι := rfl

theorem at_diagonal (g : P.standardB ι) (i : ι) :
    GeneralLinearGroup.det ((blocks ι).project P i g) = P.diagonalMap ι g i := by
  apply Units.ext
  change ((blocks ι).project P i g).val.det = _
  rw [Matrix.det_unique]
  rfl

theorem normalized (e : ι ≃o Fin n) (d : P.Valuation) (g : P.standardB ι) :
    ((blocks ι).normalize P d (fun _ ↦ 0) g).toAdd =
      ∑ i, -Torus.exponent (e i) * d.order (P.diagonalMap ι g i) := by
  change Blocks.normalizedDegree (fun _ : ι ↦ Fintype.card Point.{u}) (fun _ ↦ 0)
    ((blocks ι).valDet P d g) = _
  have hc : Fintype.card Point.{u} = 1 := Fintype.card_unique
  simp only [hc,exponent_sum e,Blocks.valDet,at_diagonal]

omit [Fintype ι] in
theorem power_of_sum (hw : w ≠ 0) (s : Finset ι) (m : ι → ℤ) :
    w ^ (∑ i ∈ s, m i) = ∏ i ∈ s, w ^ m i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ hw,ih]

theorem scale (D : Panel.Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
    (μ : Multiplicative ℤ →* Fˣ) (hμ : ∀ m, (μ m).val = w ^ m.toAdd)
    (g : P.standardB ι) :
    (μ ((blocks ι).normalize P d (fun _ ↦ 0) g)).val = D.halfModulus d hw (P.diagonalMap ι g) := by
  rw [hμ,normalized D.e,power_of_sum hw]
  rfl

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end


-- Positive.SmoothCharactersOnTheOneDimensionalBlocks
section



/-! # A smooth character as a representation of the one-dimensional general linear group -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

def onLine (χ : P.Fˣ →* F) : GL Point.{u} P.F →* Module.End F F :=
  (Algebra.lmul F F).toMonoidHom.comp (χ.comp GeneralLinearGroup.det)

theorem onLine_apply (χ : P.Fˣ →* F) (g : GL Point.{u} P.F) (x : F) :
    onLine (P:=P) χ g x = χ (GeneralLinearGroup.det g) * x := rfl

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

theorem det_continuous (P : Panel.Place.{u}) [TopologicalSpace P.F]
    [IsTopologicalRing P.F] :
    Continuous (GeneralLinearGroup.det : GL Point.{u} P.F → P.Fˣ) := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun g : GL Point.{u} P.F ↦ g.val.det) :=
    Units.continuous_val.matrix_det
  refine ⟨hc,?_⟩
  simp only [← map_inv]
  exact hc.comp continuous_inv

theorem simple_line (χ : P.Fˣ →* F) (hχ : IsOpen (χ.ker : Set P.Fˣ)) :
    Panel.Frame.IrreducibleSmooth (P:=P) (onLine (P:=P) χ) := by
  refine ⟨inferInstance,?_,fun X _ ↦ IsSimpleOrder.eq_bot_or_eq_top X⟩
  intro x
  let U : OpenSubgroup P.Fˣ := ⟨χ.ker,hχ⟩
  refine ⟨U.comap GeneralLinearGroup.det (det_continuous P),?_⟩
  intro g hg
  change χ (GeneralLinearGroup.det g) = 1 at hg
  rw [onLine_apply,hg,one_mul]

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheDistinguishedTensorOfCharacterLines
section


/-! # The pure tensor of the unit vectors of a diagonal Levi representation -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

abbrev productSpace (F ι : Type u) [Field F] := ⨂[F] (_ : ι), F

def vector (F ι : Type u) [Field F] : productSpace F ι :=
  PiTensorProduct.tprod F (fun _ : ι ↦ (1:F))

omit [LinearOrder ι] in
theorem vector_ne : vector F ι ≠ 0 := by
  let m : productSpace F ι →ₗ[F] F :=
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra F ι F)
  have hn : m (vector F ι) = 1 := by
    unfold m vector
    rw [PiTensorProduct.lift.tprod]
    exact Finset.prod_const_one
  intro he
  rw [he,map_zero] at hn
  exact zero_ne_one hn

omit [LinearOrder ι] in
theorem tensor_scale (c : ι → F) (L : ι → Module.End F F)
    (h : ∀ i, L i 1 = c i) :
    PiTensorProduct.map (s:=fun _ : ι ↦ F) (t:=fun _ : ι ↦ F) L (vector F ι) =
      (∏ i, c i) • vector F ι := by
  rw [vector,PiTensorProduct.map_tprod]
  have he : (fun i ↦ L i 1) = fun i ↦ c i • (1:F) := funext fun i ↦ by
    rw [h,smul_eq_mul,mul_one]
  rw [he]
  exact MultilinearMap.map_smul_univ _ _ _

def lineModel (χ : P.Fˣ →* F) : CompactModule F (P.hyp Point.{u}) :=
  ⟨F,(onLine (P:=P) χ).comp (P.hyp Point.{u}).subtype⟩

def onTensor (d : P.Valuation) (μ : Multiplicative ℤ →* Fˣ) (χ : ι → P.Fˣ →* F) :
    P.standardB ι →* Module.End F (productSpace F ι) :=
  (blocks ι).tensor (P:=P) (fun i ↦ lineModel (P:=P) (χ i)) (fun i ↦ onLine (P:=P) (χ i))
    ((blocks ι).normalize P d (fun _ ↦ 0)) μ

theorem tensor_character (D : Panel.Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
    (μ : Multiplicative ℤ →* Fˣ) (hμ : ∀ m, (μ m).val = w ^ m.toAdd)
    (χ : ι → P.Fˣ →* F) (g : P.standardB ι) :
    onTensor d μ χ g (vector F ι) = D.borelCharacter d hw χ g • vector F ι := by
  have h := tensor_scale (fun i ↦ χ i (P.diagonalMap ι g i))
    (fun i ↦ onLine (P:=P) (χ i) ((blocks ι).project P i g))
    (fun i ↦ by rw [onLine_apply,at_diagonal,mul_one])
  change (μ ((blocks ι).normalize P d (fun _ ↦ 0) g)).val •
    (PiTensorProduct.map (s:=fun _ : ι ↦ F) (t:=fun _ : ι ↦ F)
      (fun i ↦ onLine (P:=P) (χ i) ((blocks ι).project P i g)) (vector F ι)) = _
  rw [h,scale D d hw μ hμ,smul_smul]
  rfl

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end


-- Positive.AConcreteSubquotientForTheDiagonalLevi
section




/-! # A principal series embedding as a subquotient of normalized parabolic induction -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

variable {V : Type u} [AddCommGroup V] [Module F V]
  [TopologicalSpace P.F] [IsTopologicalRing P.F]
  {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}

theorem induced_subquotient (D : Panel.Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
    (μ : Multiplicative ℤ →* Fˣ) (hμ : ∀ m, (μ m).val = w ^ m.toAdd)
    (a : D.PrincipalEmbedding d hw r χ) :
    Panel.Frame.SubquotientOf (P:=P)
      (W:=↥(smoothVectors (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ))) r
      (translate (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ)) := by
  have h := tensor_character D d hw μ hμ χ
  let q := includeLine (r:=onTensor d μ χ) (η:=D.borelCharacter d hw χ) (z:=vector F ι) h
  have hq : Function.Injective q := includeLine_injective (r:=onTensor d μ χ)
    (η:=D.borelCharacter d hw χ) (z:=vector F ι) h vector_ne
  refine subquotient_of_injection
    (W:=↥(smoothVectors (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ))) (a:=r)
    (b:=translate (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ)) (q.comp a.map)
    (hq.comp a.inj) ?_
  intro g x
  rw [LinearMap.comp_apply,a.equiv]
  rfl

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end
