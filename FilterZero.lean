import CoreBatch00667
import Mathlib.Algebra.Exact




/-! # The two ends of the fundamental sequence in filtration degree zero -/
noncomputable section
namespace BUFM.Periods.FilterZero
set_option maxHeartbeats 1800000
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Field E] {R : Type w} [CommRing R]
    [Algebra K R] (i : R →+* E) (O : Subring E)
    (h : ∀ a, i (algebraMap K R a) ∈ O)

abbrev part := O.comap i

def scalars (h : ∀ a, i (algebraMap K R a) ∈ O) : K →+* part i O :=
  (algebraMap K R).codRestrict (part i O) h

def difference (φ : R →ₐ[K] R) : part i O →+ R :=
  (φ.toRingHom.comp (part i O).subtype).toAddMonoidHom - (part i O).subtype.toAddMonoidHom

def Fundamental (h : ∀ a, i (algebraMap K R a) ∈ O) (φ : R →ₐ[K] R) : Prop :=
  Function.Exact (scalars i O h) (difference i O φ) ∧
    Function.Surjective (difference i O φ)

variable {i O h} {φ : R →ₐ[K] R}

theorem Fundamental.constants (H : Fundamental i O h φ)
    (a : R) (ha : φ a = a) (hi : i a ∈ O) : ∃ c : K, algebraMap K R c = a := by
  have hd : difference i O φ ⟨a,hi⟩ = 0 := sub_eq_zero.mpr ha
  obtain ⟨c,hc⟩ := (H.1 _).mp hd
  exact ⟨c,congrArg Subtype.val hc⟩

theorem Fundamental.onto (H : Fundamental i O h φ) (a : R) :
    ∃ b : R, i b ∈ O ∧ φ b - b = a := by
  obtain ⟨b,hb⟩ := H.2 a
  exact ⟨b.val,b.property,hb⟩

end BUFM.Periods.FilterZero
