import CoreBatch10519
import Mathlib.NumberTheory.NumberField.Embeddings




/-! # Primes, the maximal extension, and the statement of Theorem 1.3

We use prime ideals for finite primes and absolute values arising from complex
embeddings for infinite primes. At a real prime outside the allowed set every
extension of a real embedding must remain real. The field below is the
compositum in a fixed algebraic closure of the allowed finite Galois extensions.
-/

noncomputable section
namespace BUFM.Theorem13

open NumberField IntermediateField IsLocalRing
open Primes Primes.GaloisModel
open scoped PositiveBG.Boston
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
universe u v

abbrev Prime (K : Type u) [Field K] := Place K ⊕ InfinitePlace K

variable {K : Type u} [Field K] (S : Set (Prime K))

def finitePart : Set (Place K) := Sum.inl ⁻¹' S

theorem finitePart_finite (hS : S.Finite) : (finitePart S).Finite :=
  hS.preimage Sum.inl_injective.injOn

def away (p : ℕ) : Prop :=
  ∀ v : Place K, Sum.inl v ∈ S → (p : OK K) ∉ v.val

/-- A real prime outside S does not become complex in E. -/
def archimedean (E : IntermediateField K (AlgebraicClosure K)) : Prop :=
  ∀ φ : AlgebraicClosure K →+* ℂ,
    ComplexEmbedding.IsReal (φ.comp (algebraMap K (AlgebraicClosure K))) →
    Sum.inr (InfinitePlace.mk (φ.comp (algebraMap K (AlgebraicClosure K)))) ∉ S →
    ∀ x ∈ E, ComplexEmbedding.conjugate φ x = φ x

def admissible (E : IntermediateField K (AlgebraicClosure K)) : Prop :=
  goodLayer (finitePart S) E ∧ archimedean S E

def extension : IntermediateField K (AlgebraicClosure K) :=
  ⨆ E : {E : IntermediateField K (AlgebraicClosure K) // admissible S E}, E.val

theorem le_extension {E : IntermediateField K (AlgebraicClosure K)} (h : admissible S E) :
    E ≤ extension S :=
  le_iSup (fun E : {E : IntermediateField K (AlgebraicClosure K) // admissible S E} => E.val)
    ⟨E,h⟩

theorem extension_le : extension S ≤ maximal (finitePart S) := by
  apply iSup_le
  intro E
  exact le_sSup (s:={F | goodLayer (finitePart S) F}) E.property.1

theorem archimedean_extension : archimedean S (extension S) := by
  intro φ hφ hv
  let F : IntermediateField K (AlgebraicClosure K) :=
    { (ComplexEmbedding.conjugate φ).eqLocusField φ with
      algebraMap_mem' := fun x => DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp hφ) x }
  have hF : extension S ≤ F := by
    apply iSup_le
    intro E x hx
    exact E.property.2 φ hφ hv x hx
  exact fun x hx => hF hx

instance normal_extension : Normal K (extension S) := by
  letI (E : {E : IntermediateField K (AlgebraicClosure K) // admissible S E}) :
      Normal K E.val := E.property.1.2.1.to_normal
  unfold extension
  infer_instance

variable [NumberField K]

theorem extension_criterion (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [IsGalois K E] :
    E ≤ extension S ↔ (∀ v ∉ finitePart S, indexOne E v) ∧ archimedean S E := by
  refine ⟨fun h => ⟨(maximal_criterion (finitePart S) E).mp (h.trans (extension_le S)), ?_⟩,
    fun h => le_extension S ⟨⟨inferInstance, inferInstance, h.1⟩, h.2⟩⟩
  exact fun φ hφ hv x hx => archimedean_extension S φ hφ hv x (h hx)

/-- The Krull topology on the Galois group of the maximal extension. -/
abbrev GKS := extension S ≃ₐ[K] extension S

theorem restriction_onto :
    ∃ f : Gal (finitePart S) →* GKS S, Continuous f ∧ Function.Surjective f := by
  let q := restriction (finitePart S)
  let π : GK K →* GKS S := AlgEquiv.restrictNormalHom (extension S)
  have hp : Continuous π := InfiniteGalois.restrictNormalHom_continuous (extension S)
  have hs : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  have hq : Topology.IsQuotientMap q := (restricted (finitePart S)).quotient
  have h : q.ker ≤ π.ker := by
    rw [show q.ker = relations (finitePart S) from (restricted (finitePart S)).kernel]
    unfold π
    rw [IntermediateField.restrictNormalHom_ker, ← IntermediateField.le_iff_le, ← field_eq]
    exact extension_le S
  let f := MonoidHom.liftOfSurjective q hq.surjective ⟨π,h⟩
  have hf : f.comp q = π := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective q hq.surjective).symm_apply_apply ⟨π,h⟩)
  have he : f ∘ q = π := funext (DFunLike.congr_fun hf)
  refine ⟨f,hq.continuous_iff.mpr (he.symm ▸ hp),?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨q x, congrFun he x⟩

/-- The assertion of Theorem 1.3. -/
def Statement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (S : Set (Prime K)), S.Finite → away S p →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p],
    ringChar A ≠ 0 →
    letI := (maximalIdeal A).adicTopology
    ∀ (n : ℕ), 1 ≤ n → ∀ ρ : GKS S →* GLn n A, Continuous ρ → (Set.range ρ).Finite

theorem of_finite_primes (H : GaloisModel.FiniteImage.{u,v}) : Statement.{u,v} := by
  intro K _ _ p _ T hT hTp A _ _ _ _ _ _ hA n _ ρ hρ
  letI := (maximalIdeal A).adicTopology
  obtain ⟨f,hf,hf'⟩ := restriction_onto T
  rw [←hf'.range_comp ρ]
  exact H K (finitePart T) (finitePart_finite T hT) A hA
    (by rw [ringChar.eq (ResidueField A) p]; exact hTp) n (ρ.comp f) (hρ.comp hf)

#print axioms of_finite_primes
#print axioms extension_criterion

end BUFM.Theorem13
end


