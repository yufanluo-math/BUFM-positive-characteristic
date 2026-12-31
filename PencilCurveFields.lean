import PencilCurveOver
import Mathlib.FieldTheory.Galois.Infinite

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset

variable {I : Type v}

def wordProduct (f : I → R) (t : Fin n → I) := ∏ i, f (t i)

omit [Nontrivial R] in
theorem generated_power (f : I → R) (n : ℕ) :
    (Ideal.span (Set.range f)) ^ n =
      Ideal.span (Set.range (fun t : Fin n → I => wordProduct f t)) := by
  induction n with
  | zero =>
    have he : Set.range (fun t : Fin 0 → I => wordProduct f t) = {1} := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩; simp [wordProduct]
      · rintro rfl; exact ⟨Fin.elim0,by simp [wordProduct]⟩
    rw [pow_zero,he,Ideal.span_singleton_one,Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ',ih,Ideal.span_mul_span]
    congr 1
    ext x
    constructor
    · simp only [Set.mem_iUnion,Set.mem_range,Set.mem_singleton_iff]
      rintro ⟨_,⟨i,rfl⟩,_,⟨t,rfl⟩,rfl⟩
      exact ⟨Fin.cons i t,by simp [wordProduct,Fin.prod_univ_succ]⟩
    · rintro ⟨t,rfl⟩
      simp only [Set.mem_iUnion,Set.mem_range,Set.mem_singleton_iff]
      exact ⟨f (t 0),⟨_,rfl⟩,wordProduct f (fun i : Fin n => t i.succ),
        ⟨_,rfl⟩,by rw [wordProduct,Fin.prod_univ_succ]; rfl⟩


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset

omit [Nontrivial R] in
theorem Power.support [IsNoetherianRing R] {a : R} (h : Power n a) :
    ∃ t : Set R, t.Finite ∧
      ∀ {D : Type v} [CommRing D] (ι : D →+* R), Injective ι → t ⊆ Set.range ι →
        ∀ b, ι b = a → Power n b := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨s,hs,hs'⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian A)
  let f : s → R := Subtype.val
  haveI := hs.fintype
  have h₀ : Ideal.span (Set.range f) = A := by rw [show Set.range f = s from Subtype.range_coe];exact hs'
  let g := fun t : Fin n → s => wordProduct f t
  have he : Ideal.span (Set.range g) = Ideal.span {a} := by
    rw [←show (Ideal.span (Set.range f)) ^ n = Ideal.span (Set.range g) from generated_power f n,h₀,hA]
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show a ∈ Ideal.span (Set.range g) by rw [he]; exact Ideal.mem_span_singleton_self _)
  have hd (i) : ∃ d, g i = a*d := Ideal.mem_span_singleton.mp (he ▸ Ideal.subset_span ⟨i,rfl⟩)
  choose d hd using hd
  let t := Set.range f ∪ (Set.range c ∪ Set.range d)
  refine ⟨t,(Set.finite_range f).union ((Set.finite_range c).union (Set.finite_range d)),?_⟩
  intro D _ ι hi ht b hb
  choose f' hf' using fun i => ht (show f i ∈ t from Or.inl ⟨i,rfl⟩)
  choose c' hc' using fun i => ht (show c i ∈ t from Or.inr (Or.inl ⟨i,rfl⟩))
  choose d' hd' using fun i => ht (show d i ∈ t from Or.inr (Or.inr ⟨i,rfl⟩))
  refine ⟨Ideal.span (Set.range f'),?_⟩
  rw [generated_power]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨d' i,hi (by simp only [wordProduct,map_prod,map_mul,hb,hf',hd']; exact hd _)⟩
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_range_iff_exists_fun]
  exact ⟨c',hi (by simp only [map_sum,map_mul,map_prod,wordProduct,hc',hf',hb]; exact hc)⟩


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset
variable (L : Type u) [Field L] [Algebra L k] [IsGalois L k]

theorem small_coefficients (a : RingAt k m) :
    ∃ t : Set k, t.Finite ∧ ∀ E : IntermediateField L k, t ⊆ E →
      a ∈ Set.range (coeffMap E.val.toRingHom m) := by
  obtain ⟨N,hN⟩ := expansion a
  let s := ((univ : Finset (Fin m)) ×ˢ range N).image (fun z => term a z.1 z.2)
  refine ⟨s,s.finite_toSet,?_⟩
  intro E h
  have ht (j : Fin m) (i : ℕ) (hi : i<N) : term a j i ∈ E := h
    (show term a j i ∈ s from mem_image.mpr
      ⟨(j,i),mem_product.mpr ⟨mem_univ _,mem_range.mpr hi⟩,rfl⟩)
  let c := fun j i => if h : i<N then (⟨term a j i,ht j i h⟩ : E) else 0
  refine ⟨expandAt c N,?_⟩
  rw [coeffMap_expand]
  exact (show expandAt _ N = expandAt (term a) N from sum_congr rfl
    (fun j _ => sum_congr rfl (fun i hi => by simp [c,mem_range.mp hi]))).trans hN.symm

theorem small_subfield {s : Set (RingAt k m)} (hs : s.Finite) {t : Set k} (ht : t.Finite) :
    ∃ E : IntermediateField L k, FiniteDimensional L E ∧ IsGalois L E ∧ t ⊆ E ∧
      s ⊆ Set.range (coeffMap E.val.toRingHom m) := by
  choose d hd he using small_coefficients (k:=k) (m:=m) L
  let u := t ∪ ⋃ a ∈ s, d a
  have hu : u.Finite := ht.union (hs.biUnion fun a _ => hd a)
  letI := hu.fintype
  let E := FiniteGaloisIntermediateField.adjoin L u
  have h : u ⊆ E.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin L u
  refine ⟨E.toIntermediateField,E.finiteDimensional,E.isGalois,fun a ha => h (Or.inl ha),?_⟩
  intro f hf
  exact he _ _ fun x hx => h (Or.inr (Set.mem_biUnion hf hx))


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset
variable (L : Type u) [Field L] [Algebra L k] [IsGalois L k]

theorem Window.small {a : RingAt k m} {ζ : k} (hζ : ζ^m = -1) (h : Window ζ n a)
    {t : Set k} (ht : t.Finite) :
    ∃ E : IntermediateField L k, FiniteDimensional L E ∧ IsGalois L E ∧ t ⊆ E ∧
      ∃ (u : E) (f : RingAt E m), u^m = -1 ∧ (u:k)=ζ ∧
        coeffMap E.val.toRingHom m f = a ∧ Window u n f := by
  obtain ⟨ha,N,b,hF,hb⟩ := h
  obtain ⟨s,hs,hs'⟩ := Power.support.{u,u} ha
  obtain ⟨r,hr,hr'⟩ := Power.support.{u,u} hb
  obtain ⟨E,hE,hE',he1,he2⟩ := small_subfield L (((hs.union hr).insert a).insert b) (ht.insert ζ)
  obtain ⟨f,hf⟩ := he2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨g,hg⟩ := he2 (Set.mem_insert _ _)
  let u : E := ⟨ζ,he1 (Set.mem_insert _ _)⟩
  have h₀ : u^m = -1 := Subtype.ext hζ
  have hi := cmap_inj E.val.toRingHom m E.val.injective
  refine ⟨E,hE,hE',fun c hc => he1 (Set.mem_insert_of_mem _ hc),u,f,h₀,rfl,hf,
    hs' _ hi (fun x hx => he2 (Or.inr (Or.inr (Or.inl hx)))) _ hf,N,g,?_,
    hr' _ hi (fun x hx => he2 (Or.inr (Or.inr (Or.inr hx)))) _ hg⟩
  apply Flip.of_map E.val.toRingHom E.val.injective h₀
  rw [hf,hg]
  exact @hF


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.Window.small
