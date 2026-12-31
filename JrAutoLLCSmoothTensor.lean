import CoreBatch10105
import CoreBatch10782
import CoreBatch00619
import CoreBatch10459






/-! # Smooth irreducibility of the finite tensor used in normalized parabolic induction -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD


variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands


namespace Journal

open Control





namespace Exterior
open Jacquet Jacquet.Factors FormTests Topology
open scoped TensorProduct

theorem scalar_end {F W G : Type u} [Field F] [IsAlgClosed F] [Uncountable F]
    [AddCommGroup W] [Module F W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] {r : G →* End F W}
    (hs : Factors.Simple r) (hr : LocallyFixed r) {x : W} (hx : x ≠ 0) :
    ProductFactor.ScalarEnd r := by
  intro T hT
  have hm := CountableSchur.small_of_countable (F:=F) _
    (locally_constant_countable (hr.constant x)) (hs.cyclic hx)
  have hc (g : G) : Commute T (r g) := LinearMap.ext (hT g)
  obtain ⟨c,hc⟩ := CountableSchur.scalar T hm (fun U h ↦ hs U
    (fun g ↦ h (r g) (hc g)))
  exact ⟨c,fun y ↦ by rw [hc]; rfl⟩

theorem smooth {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {I : Type u} [Fintype I] {G : I → Type u} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    {R : (∀ i, G i) →* End F W} {P : ∀ i, ProductFactor.Model F (G i)}
    (T : ProductFactor.Tensor P R) (h : ∀ i, LocallyFixed (P i).r) :
    LocallyFixed R := by
  intro w
  have hw : w ∈ Submodule.span F (Set.range T.pure) := by rw [T.gen]; trivial
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    have h' (i : I) : ∀ᶠ g : (∀ j, G j) in 𝓝 1, (P i).r (g i) (x i) = x i :=
      ((continuous_apply i).tendsto (1 : ∀ j, G j)).eventually (h i (x i))
    filter_upwards [Filter.eventually_all.mpr h'] with g hg
    exact (T.equiv g x).trans (congrArg T.pure (funext hg))
  | zero => exact Filter.Eventually.of_forall fun _ ↦ map_zero _
  | add _ _ _ _ ha hb =>
    filter_upwards [ha,hb] with g hg hk
    rw [map_add,hg,hk]
  | smul a _ _ ha =>
    filter_upwards [ha] with g hg
    rw [map_smul,hg]

theorem fixed {V : LocalSpace (panel b) ι} (h : V.simple) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    LocallyFixed V.r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  intro x
  obtain ⟨U,hU⟩ := h.smooth x
  filter_upwards [U.isOpen.mem_nhds U.one_mem] with g hg using hU g hg

theorem scalar {V : LocalSpace (panel b) ι} (h : V.simple) :
    ProductFactor.ScalarEnd V.r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (placeTopology b).sep
  haveI := field_sigma (placeTopology b) (panelVal b)
  haveI : SigmaCompactSpace (GL ι (panel b).F) := gl_sigma
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  haveI : Uncountable (ULift.{u} ℂ) := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.injective.uncountable
  haveI := h.nonzero
  obtain ⟨x,hx⟩ := exists_ne (0 : V.space)
  exact scalar_end h.simple (fixed h) hx

def model (V : LocalSpace (panel b) ι) (h : V.simple) :
    ProductFactor.Model (ULift.{u} ℂ) (GL ι (panel b).F) :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := h.nonzero
  { W := V.space
    r := V.r
    irreducible := h.simple
    scalar := scalar h
    w := (exists_ne (0 : V.space)).choose
    nonzero := (exists_ne (0 : V.space)).choose_spec }

variable {J : Type u} [Fintype J] {L : J → Type u} [∀ i, LinearOrder (L i)]
    [∀ i, Fintype (L i)]

def irreducibleSmooth (r : ∀ i, LocalSpace (panel b) (L i)) : Prop :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  let M := ⨂[ULift.{u} ℂ] i, (r i).space
  let G := ∀ i, GL (L i) (panel b).F
  let ρ (g : G) := PiTensorProduct.map (fun i ↦ (r i).r (g i))
  Nontrivial M ∧
  (∀ x : M, ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g x = x) ∧
    ∀ U : Submodule (ULift.{u} ℂ) M, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

theorem irreducibleSmooth_of_simple (r : ∀ i, LocalSpace (panel b) (L i))
    (h : ∀ i, (r i).simple) : irreducibleSmooth r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  let P := fun i ↦ model (r i) (h i)
  exact ⟨nontrivial (actual P), (smooth (actual P) (fun i ↦ fixed (h i))).open_fix,
    irreducible (actual P)⟩

end Exterior

end Journal
end LocalLanglands
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.Exterior.irreducibleSmooth_of_simple
