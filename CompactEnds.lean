import CoreBatch00615
import CoreBatch00604
import CoreBatch00118





/-! # Two finite sets of representatives at the ends of a Cartan decomposition -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

open Filter Topology
variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem finite_left (C : Set H) (hc : IsCompact C) (K : Subgroup H)
    (ho : IsOpen (K : Set H)) :
    ∃ S : Set H, S.Finite ∧ ∀ g ∈ C, ∃ a ∈ S, ∃ u ∈ K, g = u * a := by
  let D := fun a : H ↦ (fun u ↦ u*a) '' (K : Set H)
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover D (fun a ↦ isOpenMap_mul_right a _ ho)
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g,1,K.one_mem,one_mul g⟩)
  refine ⟨S,S.finite_toSet,fun g hg ↦ ?_⟩
  obtain ⟨a,ha,u,hu,he⟩ := Set.mem_iUnion₂.mp (hS hg)
  exact ⟨a,ha,u,hu,he.symm⟩

theorem finite_right (C : Set H) (hc : IsCompact C) (h : LocallyFixed r) (x : V) :
    ∃ S : Set H, S.Finite ∧ ∀ g ∈ C, ∃ a ∈ S, r g x = r a x := by
  obtain ⟨K,hK⟩ := h.open_fix x
  let D := fun a : H ↦ (fun u ↦ a*u) '' (K : Set H)
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover D (fun a ↦ isOpenMap_mul_left a _ K.isOpen)
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g,1,K.one_mem,mul_one g⟩)
  refine ⟨S,S.finite_toSet,fun g hg ↦ ?_⟩
  obtain ⟨a,ha,u,hu,rfl⟩ := Set.mem_iUnion₂.mp (hS hg)
  exact ⟨a,ha,by rw [map_mul,End.mul_apply,hK u hu]⟩

theorem finite_classes_of_decomposition {I : Type u} {t : I → H}
    (C : Set H) (hc : IsCompact C)
    (h : LocallyFixed r) {K : Subgroup H} (ho : IsOpen (K : Set H))
    (cartan : ∀ g : H, ∃ k ∈ C, ∃ l ∈ C, ∃ i, g = k * t i * l)
    (controls : ∀ a b : H, ∃ D : Set H, D.Finite ∧ ∀ i, ∃ z ∈ D, ∃ c : F,
      Torus.image r K (r (a * t i) (r b x)) = c • Torus.image r K (r z x)) :
    FiniteClasses r K x := by
  obtain ⟨A,hA,ha⟩ := finite_left C hc K ho
  obtain ⟨B,hB,hb⟩ := finite_right C hc h x
  choose D hD hd using controls
  refine ⟨⋃ a ∈ A, ⋃ b ∈ B, D a b,hA.biUnion (fun a _ ↦ hB.biUnion (fun b _ ↦ hD a b)),
    fun g ↦ ?_⟩
  obtain ⟨k,hk,l,hl,i,rfl⟩ := cartan g
  obtain ⟨a,h₁,u,hu,rfl⟩ := ha k hk
  obtain ⟨b,h₂,hv⟩ := hb l hl
  obtain ⟨z,hz,c,he⟩ := hd a b i
  refine ⟨z,Set.mem_iUnion₂.mpr ⟨a,h₁,Set.mem_iUnion₂.mpr ⟨b,h₂,hz⟩⟩,
    c,(Submodule.Quotient.eq _).mp ?_⟩
  let q := Torus.image r K
  change q _ = q _
  rw [map_smul, map_mul r _ l,End.mul_apply,hv,mul_assoc u a (t i),
    map_mul r u,End.mul_apply]
  exact (Torus.fixed r hu _).trans he

end BUFM.Jacquet.Factors
end
