import CoreBatch10047
import CoreBatch10004


-- Positive.TheLaurentSeriesBranchGivesThePrescribedMapOnTheIntegralBase
section



/-! # Agreement of the Laurent series branch with both base coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open OpenLine
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}

variable {F : Type u} [Field F] [IsLocalRing A] {e : R →+* A}
    {b : A →+* C₀} {u₀ : Punctured A →+* Laurent C₀}

theorem Germ.agree (D : Germ U c a) (h : ¬ ringChar (IsLocalRing.ResidueField A) ∣ m*p)
    (he : ∀ x, b (e x) = c x) (hz : u₀ (parameter A (Punctured A)) = z C₀)
    (hc : ∀ x, u₀ (algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A x)) = scalar C₀ (b x))
    (j : Root C₀ D.d →+* F) :
    (j.comp D.β).comp (algebraMap (Base R m p) U.V) =
      ((j.comp (inc C₀ D.d)).comp u₀).comp (mapToDisc e h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R m p))
  apply Polynomial.ringHom_ext
  · intro x
    change j (D.β (algebraMap _ _ (ofPoly m p (C x)))) =
      j (inc _ _ (u₀ (mapToDisc e h (ofPoly m p (C x)))))
    rw [D.fixed,disc_C,hc,he]
  · change j (D.β (algebraMap _ _ (ofPoly m p X))) =
      j (inc _ _ (u₀ (mapToDisc e h (ofPoly m p X))))
    have h₁ := congrArg j D.reciprocal
    rw [map_mul,map_one] at h₁
    have h₂ := congrArg ((j.comp (inc C₀ D.d)).comp u₀) (disc_inverse e h)
    rw [map_mul,map_one] at h₂
    simp only [RingHom.comp_apply,hz] at h₂
    exact (eq_inv_of_mul_eq_one_right h₁).trans (eq_inv_of_mul_eq_one_right h₂).symm

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheSingleBranchRealizesTheLoopOnEveryAdmissibleFormalDisc
section


/-! # The geometric endomorphism on every admissible disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open OpenLine
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}

def Realizes (U : Torsor R m p G) (a : G) {S : Type u} [CommRing S]
    (p₀ : Base R m p →+* S) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F)
    (s : S →+* F) (r : U.V →+* F) (σ : F →+* F),
      r.comp (algebraMap (Base R m p) U.V) = s.comp p₀ ∧
      (∀ x, σ (s x) = s x) ∧ (∀ y, σ (r y) = r (U.r a y))

variable [IsLocalRing A]

theorem Germ.comparison [CharZero C₀] (D : Germ U c a)
    {e : R →+* A} {b : A →+* C₀} (he : ∀ x, b (e x) = c x)
    (h : ¬ ringChar (IsLocalRing.ResidueField A) ∣ m*p) :
    Realizes U a (mapToDisc e h) := by
  letI : Fact (Irreducible (equation D.d (z C₀))) := ⟨equation_irreducible C₀ D.pos⟩
  obtain ⟨F,hF,hcF,j,σ,hσ⟩ := extend_turn D.ξ D.power
  obtain ⟨u,hz,hc⟩ := toLaurent b
  let k := j.comp (inc C₀ D.d)
  letI : CharZero F := (RingHom.charZero_iff (k.comp (scalar C₀)).injective).mp inferInstance
  refine ⟨F,hF,hcF,inferInstance,k.comp u,j.comp D.β,σ,D.agree h he hz hc j,?_,?_⟩
  · intro x
    change σ (j (inc _ _ (u x))) = _
    rw [hσ,inc,AlgHom.commutes]
    rfl
  · intro y
    change σ (j (D.β y)) = _
    rw [hσ,D.action]
    rfl

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ARegularLabelAtTheGeometricGenericPointOfTheRestrictedCover
section


/-! # The geometric point of the restricted cover and the turn at the puncture -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open OpenLine
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}

open Pullback

theorem Realizes.atPuncture [Finite G] {S : Type u} [CommRing S]
    [Algebra (Base R m p) S] {u : S} (hu : IsUnit u)
    (h : Realizes U a (algebraMap (Base R m p) S)) :
    ∃ (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F)
      (_ : Algebra S F), Nonempty (AtPuncture u (deck S U.r) a F) := by
  obtain ⟨F,hF,hcF,h₀,s,b,σ,hb,hσ,hm⟩ := h
  letI : Algebra S F := s.toAlgebra
  letI : Algebra (Base R m p) F := (s.comp (algebraMap (Base R m p) S)).toAlgebra
  letI : IsScalarTower (Base R m p) S F := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let β : U.V →ₐ[Base R m p] F := { b with commutes' := DFunLike.congr_fun hb }
  let α : F →ₐ[S] F := { σ with commutes' := hσ }
  refine ⟨F,hF,hcF,h₀,s.toAlgebra,?_⟩
  exact ⟨⟨coordinates U.regular β,(hu.map (algebraMap S F)).ne_zero,
    α,motion U.regular β α hm⟩⟩

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RestrictionOfASingleRegularTorsorToTheDiscWithBothMarkedPoints
section


/-! # The finite flat étale pullback and its two geometric fibres -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open Pullback Unramified IsLocalRing
open scoped PowerSeries
variable {R G : Type u} [CommRing R] [Group G] {m p : ℕ}
    {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}
    {s : GK K →* G} {a : G} {i : R →+* OK K}

open Branch
variable [Finite G]

theorem Torsor.restrict [CharZero K]
    (U : Torsor R m p G) (D : Strict v w)
    (hq : ¬ringChar (ResidueField D.A) ∣ m*p)
    (h : Small v 1 t) (hm : U.marked i t s)
    (h₀ : Realizes U a (mapToDisc (D.e.comp i) hq)) :
    Nonempty (DiscModel v t (s.comp (inertia w).subtype) a) := by
  let L := mapToDisc (D.e.comp i) hq
  letI : Algebra (Base R m p) (Punctured D.A) := L.toAlgebra
  obtain ⟨u,⟨M⟩⟩ := U.sectionPoint D hq rfl h hm
  have ha : Realizes U a (algebraMap (Base R m p) (Punctured D.A)) := h₀
  have hu : IsUnit (parameter D.A (Punctured D.A)) :=
    IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨F,hF,hc,hz,R₀,⟨B⟩⟩ := ha.atPuncture hu
  letI := D.char_A
  letI := D.char_E
  exact ⟨{
    A := D.A
    residue := D.residue_prime
    V := Punctured D.A ⊗[Base R m p] U.V
    r := deck (Punctured D.A) U.r
    E := D.E
    j := D.j
    sectionPoint := M
    F := F
    geometric := B
  }⟩

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.UsingTheSameGeometricBranchAtEveryPlaceOfEveryExtension
section



/-! # Transport of the geometric branch along the fixed embedding of constants -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open Pullback Unramified IsLocalRing
open scoped PowerSeries
variable {R G : Type u} [CommRing R] [Group G] {m p : ℕ}
    {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}
    {s : GK K →* G} {a : G} {i : R →+* OK K}

open Branch
variable [Finite G] {N : Type u} [Field N] [Algebra N K]
    {U : Torsor (OK N) m p G}

def atBase (N : Type u) [Field N] : OK N →+* AlgebraicClosure N :=
  atConstants (RingHom.id _)

theorem Torsor.from_branch [CharZero K] (Y : FieldView N K)
    (D : Strict v w) (hv : ¬Primes.below v ∣ m*p)
    (h : Small v 1 t) (hm : U.marked (PlaceRing.Split.basic N K) t s)
    (H : Germ U (atBase N) a) :
    Nonempty (DiscModel v t (s.comp (inertia w).subtype) a) := by
  letI := D.char_E
  have hq : ¬ringChar (ResidueField D.A) ∣ m*p := D.residue_prime.symm ▸ hv
  let j := D.j.comp Y.e.toRingEquiv.toRingHom
  apply U.restrict D hq h hm
  apply (H.extendCoefficients j).comparison (b:=D.b)
  intro x
  rw [RingHom.comp_apply,D.agrees]
  change D.j (algebraMap K (AlgebraicClosure K) (algebraMap N K x.val)) =
    D.j (Y.e (algebraMap N (AlgebraicClosure N) x.val))
  rw [Y.e.commutes,IsScalarTower.algebraMap_apply N K (AlgebraicClosure K)]

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
