import CoreBatch10048


-- Positive.OppositeCoordinatesOnTheSameSphericalFactor
section


/-! # Inverse transpose on the two distinct embeddings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)


open scoped Classical
namespace Orientation
variable {F : Type u} [Field F] {P : Panel.Place} (σ : F ≃+* F)
  (D : PanelTopology P) (a b d : F →+* P.F)
  (h : b ≠ a → b = a.comp σ.toRingHom)
  (k : d ≠ a → d = a.comp σ.toRingHom)

theorem opposite (hne : d ≠ b) (g : (sphericalFactor σ D a ι).G) :
    (choose σ D a d k ι).e g = Hermitian.dual ((choose σ D a b h ι).e g) := by
  by_cases hb : b = a
  · subst b
    have hd := k hne
    subst d
    simp only [choose,dif_pos rfl,dif_neg hne]
    rfl
  have hd : d = a := by
    by_contra hh
    exact hne ((k hh).trans (h hb).symm)
  subst d
  have ha := h hb
  subst b
  simp only [choose,dif_pos rfl,dif_neg hb]
  exact (flip_twice g).symm

end Orientation

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.TheCompletedEmbeddingDistinguishesTheTwoPrimes
section



/-! # Recovering the upper ideal from a split embedding by integral inverses -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)


open scoped Classical
omit [IsGalois K L] in
theorem inverse_test (x : Place L) (a : OK L) :
    atField x (algebraMap (OK L) L 1 / algebraMap (OK L) L a) ∈ (into (O x)).range ↔
      a ∉ x.val ∨ a = 0 := by
  constructor
  · intro ht
    by_cases h : a = 0
    · exact Or.inr h
    left
    intro hm
    have hn : algebraMap (OK L) L a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h
    have hd := in_ring_test ht (a:=(1 : OK L)) (b:=a)
      (mul_div_cancel₀ _ hn).symm 1 (by simpa only [pow_one] using hm)
    rw [pow_one] at hd
    exact x.prop.1.ne_top ((Ideal.eq_top_iff_one _).mpr hd)
  rintro (h|rfl)
  · exact quotient_integral x 1 h
  simp

theorem branch_injective (hs : SplitAt J v) {x y : Place L}
    (hx : Reduction.below K x = v) (hy : Reduction.below K y = v)
    (he : Split.branch E hs hx = Split.branch E hs hy) : x = y := by
  apply Subtype.ext
  ext a
  by_cases h : a = 0
  · simp [h]
  have hi : (a ∉ x.val ∨ a = 0) ↔ (a ∉ y.val ∨ a = 0) := by
    rw [← inverse_test,← inverse_test,← Split.branch_iff E hs hx,← Split.branch_iff E hs hy,he]
  simp only [h,or_false,not_iff_not] at hi
  exact hi

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.InverseTransposeOnTheStandardDefiniteLocalFactors
section




/-! # The transition matrix for distinct orientations of a split place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)


open scoped Classical
def oppositeProjection (D : LocalData E C A c ι v) : Prop :=
  ∀ (hv : v ∉ S) (hs : SplitAt J v) {w w' : RootIdeal K} (hw : Above w v)
    (hw' : Above w' v), Split.overRoot hw J ≠ Split.overRoot hw' J →
    ∀ g, (D.away hv hs hw).e g = Hermitian.dual ((D.away hv hs hw').e g)

theorem split_flip (hv : v ∉ S) (hs : SplitAt J v) :
    oppositeProjection c C E A ι (atSplit c C E A ι hn hv hs) := by
  intro _ hs' w w' hw hw' hy g
  have hb : Split.evaluate E hs' hw ≠ Split.evaluate E hs' hw' := by
    intro h
    exact hy (branch_injective E hs' _ _ h)
  refine Orientation.opposite ι c.toRingEquiv (placeTopology v) _ _ _ ?_ ?_ hb g
  all_goals
    intro ht
    refine (Nonsplit.two_embeddings A.degree c hn _ _ ?_).resolve_left ht
    exact (Split.eval_base E hs' _).trans (Split.eval_base E hs _).symm

theorem standard_flip (v : Place K) :
    oppositeProjection c C E A ι (factors c C E A ι hn v) := by
  unfold factors
  split
  · intro hv
    contradiction
  split
  · exact split_flip c C E A ι hn _ _
  intro _ hs
  contradiction

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.IndependenceOfProlongationForTheDefiniteCoordinates
section



/-! # Equality of coordinates for prolongations defining the same upper place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


variable (E C A c) (ι : Type u) [Fintype ι] [LinearOrder ι] (hn : c ≠ 1)


open scoped Classical
def sameProjection (D : LocalData E C A c ι v) : Prop :=
  ∀ (hv : v ∉ S) (hs : SplitAt J v) {w w' : RootIdeal K} (hw : Above w v)
    (hw' : Above w' v), Split.overRoot hw J = Split.overRoot hw' J →
    (D.away hv hs hw).e = (D.away hv hs hw').e

theorem split_orientation (hv : v ∉ S) (hs : SplitAt J v) :
    sameProjection c C E A ι (atSplit c C E A ι hn hv hs) := by
  intro _ hs' w w' hw hw' hy
  refine Orientation.same ι c.toRingEquiv (placeTopology v) _ _ ?_ ?_
    (eval_same E hs' hw hw' hy)
  all_goals
    intro ht
    refine (Nonsplit.two_embeddings A.degree c hn _ _ ?_).resolve_left ht
    exact (Split.eval_base E hs' _).trans (Split.eval_base E hs _).symm

theorem standard_orientation (v : Place K) :
    sameProjection c C E A ι (factors c C E A ι hn v) := by
  unfold factors
  split
  · intro hv
    contradiction
  split
  · exact split_orientation c C E A ι hn _ _
  intro _ hs
  contradiction

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end
