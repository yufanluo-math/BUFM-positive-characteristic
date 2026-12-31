import CoreBatch00197
import CoreBatch00726
import CoreBatch00198


-- Positive.InitialFlags
section



/-! # From inertia formulas to an integral regular ordinary flag -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]
    (G : Primes.Ground U p ρ) (L : ExactLift ρ S t f)

variable [Finite (ResidueField O)] [CharP (ResidueField O) p] {X : FullSpace U p b ι O}

/-- An integral basis for each of the saturated flags at p. -/
structure InitialFlags (X : FullSpace U p b ι O)
    (r : Reps U ι O) (B : X.Frames O) : Prop where
  atP : ∀ j : X.t, Nonempty (InitialInertia (X.ord j) (X.idx j)
    (transport (B j)⁻¹ (r j)))
  order : ∀ j : X.t, ∃ a, (X.ord j).q ∣ p^a

variable {B : X.Frames O}
theorem InitialFlags.regular (h : InitialFlags X (initialLocal G L) B) (S₀ : X.Directions) :
    X.OrdinaryBasis (initialLocal G L) B ∧
    X.distinctWeights (prescribed S₀ (initialLocal G L) B) := by
  have hs : X.OrdinaryBasis (initialLocal G L) B := by
    refine ⟨local_trivial G L,fun i ↦ ?_⟩
    · obtain ⟨a,ha⟩ := h.order i
      have hr := local_trivial G L i
      exact (h.atP i).some.standard
        ⟨hr.1.transport_by _,fun g ↦ Units.ext
          (transported_residue _ (fun x ↦ congrArg Units.val (hr.2 x)) g)⟩ ha
  refine ⟨hs,InitialPowers.separated ?_ hs S₀⟩
  intro i
  let w := (h.atP i).some
  obtain ⟨z,hz⟩ := w.infinite
  exact ⟨w.σ z,_,_,w.into z,hz,w.ordered z⟩

end BUFM.PositiveBG

end
end


-- Positive.GaloisDegree
section




/-! # Degree formulas for a Galois step in the real tower -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

open IntermediateField InfiniteGalois Sites
variable [IsGalois L A]

omit [Fact p.Prime] in
theorem normal_range (R : FieldView L A) : R.emb.range.Normal := by
  rw [R.range_eq]
  let e : A ≃ₐ[L] R.subfield.fieldRange := AlgEquiv.ofInjectiveField R.subfield
  exact ((isOpen_and_normal_iff_finite_and_isGalois _).mpr
    ⟨e.toLinearEquiv.finiteDimensional,IsGalois.of_algEquiv e⟩).2

omit [Fact p.Prime] in
theorem galois_degree (E : Arithmetic.{u}) (R : FieldView L A)
    (h : Above l v) (hy : Reduction.below L y = v) :
    degree y = degree v * R.emb.range.relindex (decomp l) := by
  haveI := normal_range R
  exact degree_index R (E.fields.conjugate L) (E.fields.conjugate A) h hy

omit [Fact p.Prime] in
theorem split_degree (E : Arithmetic.{u}) (R : FieldView L A)
    (h : Above l v) (hy : Reduction.below L y = v) (hs : decomp l ≤ R.emb.range) :
    degree y = degree v := by
  rw [galois_degree E R h hy,Subgroup.relindex_eq_one.mpr hs,mul_one]

omit [Fact p.Prime] in
theorem split_size (E : Arithmetic.{u}) (R : FieldView L A) (h : Above l v)
    (hs : decomp l ≤ R.emb.range) : Nat.card (Fibre A v) = Module.finrank L A := by
  haveI := normal_range R
  rw [fibre_size R (E.fields.conjugate L) (E.fields.conjugate A) h,sup_eq_left.mpr hs,R.index]

end Completions

end BUFM.PositiveBG

end
end
