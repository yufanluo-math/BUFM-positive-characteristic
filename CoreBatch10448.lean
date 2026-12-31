import CoreBatch10397
import CoreBatch10399
import CoreBatch10406
import CoreBatch10047
import CoreBatch10293
import CoreBatch10094
import CoreBatch10308
import BUFM.CyclotomicKernel
import CoreBatch10276


-- Positive.TheTwoDirectionsOfWeakAdmissibilityForTheNaturalMaps
section



/-! # Colmez–Fontaine and Fontaine for the canonical comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

def theoremFor (direction : Prop → Prop → Prop) (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  letI := scalarRing i k
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      direction (numerical v ψ f ⊤)
        (Canonical.admissible T i (overGround i k) (fun _ ↦ rfl) Λ (periodStep l Λ f))

structure FontaineData (L : Type u) [Field L] [Algebra K L]
    (t : G → R ≃ₐ[K] R) (σ : K ≃ₐ[k] K) (v : K → ℚ) where
  B : Envelope K L R t
  φ : R →ₐ[k] R
  over : ∀ x, φ (algebraMap K R x) = algebraMap K R (σ x)
  Λ : ℤ → Set B.D
  basic : letI := scalarRing B.j k
          fundamental φ (overGround B.j k) Λ
  colmez_fontaine : theoremFor (fun weak adm ↦ weak → adm) φ B.j B.i Λ σ v
  fontaine : theoremFor (fun weak adm ↦ adm → weak) φ B.j B.i Λ σ v

variable [Nontrivial R] {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (P : FontaineData L t σ v)

theorem FontaineData.full :
    whole P.φ P.B.j P.B.i P.Λ σ v := by
  letI := scalarRing P.B.j k
  intro V _ _ _ ψ f hj hp hs hf lo up T ht he
  have h₁ := P.colmez_fontaine V ψ f hj hp hs hf lo up T ht he
  have h₂ := P.fontaine V ψ f hj hp hs hf lo up T ht he
  rw [Canonical.split_iff (i:=P.B.j) (j:=overGround P.B.j k)
    (fun _ ↦ rfl) P.basic ht (Induced.semilinear ht he)]
  exact ⟨h₁,h₂⟩

def FontaineData.wholeTest : FullTest L t σ v where
  B := P.B
  φ := P.φ
  over := P.over
  Λ := P.Λ
  basic := P.basic
  theoremCF := P.full

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheFilteredPeriodFieldForThePrescribedFrobeniusAndTatePeriod
section



/-! # The filtered field and comparison theorems for a fixed period and Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral


structure FilteredField (L : Type u) [Field L] [Algebra K L]
    (t : G → R ≃ₐ[K] R) (σ : K ≃ₐ[k] K) (v : K → ℚ) (φ : R →ₐ[k] R) (z : Rˣ) where
  B : Envelope K L R t
  Λ : ℤ → Set B.D
  zero : ∀ j, 0 ∈ Λ j
  add : ∀ j a b, a ∈ Λ j → b ∈ Λ j → a+b ∈ Λ j
  shift : ∀ j x, B.j z.val * x ∈ Λ j ↔ x ∈ Λ (j-1)
  basic : letI := scalarRing B.j k
          fundamental φ (overGround B.j k) Λ
  colmez_fontaine : theoremFor (fun weak adm ↦ weak → adm) φ B.j B.i Λ σ v
  fontaine : theoremFor (fun weak adm ↦ adm → weak) φ B.j B.i Λ σ v

namespace FilteredField
variable {σ : K ≃ₐ[k] K} {v : K → ℚ} {φ : R →ₐ[k] R} {z : Rˣ}

def data (P : FilteredField L t σ v φ z)
    (h : ∀ x, φ (algebraMap K R x) = algebraMap K R (σ x)) :
    FontaineData L t σ v :=
  ⟨P.B,φ,h,P.Λ,P.basic,P.colmez_fontaine,P.fontaine⟩

end FilteredField

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RestrictionOnAbsoluteGaloisGroupsForAnExtensionOfFields
section



/-! # The map on absolute Galois groups and its continuity -/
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
open scoped PowerSeries
open PlaceRing.DirectArtin.AlgebraicUnits
variable {C E : Type u} [Field C] [Field E] [CharZero C] [CharZero E]
    [Algebra C E]
omit [CharZero C] [CharZero E] in
theorem choose_restriction (i : AlgebraicClosure C →ₐ[C] AlgebraicClosure E) :
    ∃ f : GK E →* GK C, Continuous f ∧
      ∀ (g : GK E) x, i (actOn (f g) x) = actOn g (i x) := by
  letI := i.toAlgebra
  letI : IsScalarTower C (AlgebraicClosure C) (AlgebraicClosure E) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (i.commutes a).symm
  let j : GK E →* (AlgebraicClosure E ≃ₐ[C] AlgebraicClosure E) :=
    { toFun := fun g ↦ (actOn g).restrictScalars C
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let f : GK E →* GK C := (AlgEquiv.restrictNormalHom (AlgebraicClosure C)).comp j
  have h (g : GK E) (x : AlgebraicClosure C) : i (actOn (f g) x) = actOn g (i x) :=
    (j g).restrictNormal_commutes _ _
  exact ⟨f,krull_embedding f i.toRingHom h,h⟩


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ComputingTheFixedFieldOfRestrictionAcrossARegularExtension
section


/-! # The elements of the smaller algebraic closure fixed after extension -/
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
open scoped PowerSeries
open PlaceRing.DirectArtin.AlgebraicUnits
variable {C E : Type u} [Field C] [Field E] [CharZero C] [CharZero E]
    [Algebra C E]
theorem fixed_by_all {x : AlgebraicClosure E} (h : ∀ g : GK E, actOn g x = x) :
    ∃ y : E, algebraMap E (AlgebraicClosure E) y = x := by
  apply (IntermediateField.mem_bot (F:=E) (x:=x)).mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (⊥ : IntermediateField E (AlgebraicClosure E))]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr fun g _ ↦ h g

omit [CharZero C] in
theorem fixed_in_smaller (h : ∀ y : E, IsIntegral C y → ∃ z : C, algebraMap C E z = y)
    (i : AlgebraicClosure C →ₐ[C] AlgebraicClosure E) {x : AlgebraicClosure C}
    (hx : ∀ g : GK E, actOn g (i x) = i x) :
    ∃ z : C, algebraMap C (AlgebraicClosure C) z = x := by
  obtain ⟨y,hy⟩ := fixed_by_all hx
  let j := IsScalarTower.toAlgHom C E (AlgebraicClosure E)
  have hi : IsIntegral C y := by
    apply (isIntegral_algHom_iff j j.injective).mp
    change IsIntegral C (algebraMap E (AlgebraicClosure E) y)
    rw [hy]
    exact (Algebra.IsIntegral.isIntegral (R:=C) x).map i
  obtain ⟨z,hz⟩ := h y hi
  refine ⟨z,i.injective ?_⟩
  change i (algebraMap C (AlgebraicClosure C) z) = i x
  rw [i.commutes,IsScalarTower.algebraMap_apply C E (AlgebraicClosure E),hz,hy]


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.SurjectivityOnGaloisGroupsFromRelativeAlgebraicClosedness
section


/-! # Lifting an automorphism over a relatively algebraically closed field -/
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
open scoped PowerSeries
open PlaceRing.DirectArtin.AlgebraicUnits
variable {C E : Type u} [Field C] [Field E] [CharZero C] [CharZero E]
    [Algebra C E]
theorem extend_automorphism
    (h : ∀ y : E, IsIntegral C y → ∃ z : C, algebraMap C E z = y)
    (i : AlgebraicClosure C →ₐ[C] AlgebraicClosure E) (τ : GK C) :
    ∃ σ : GK E, ∀ x, actOn σ (i x) = i (actOn τ x) := by
  obtain ⟨f,hc,hf⟩ := choose_restriction i
  letI : T2Space (GK C) := inferInstanceAs
    (T2Space (AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C))
  letI : CompactSpace (GK E) := inferInstanceAs
    (CompactSpace (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E))
  have hclosed : IsClosed (f.range : Set (GK C)) := (isCompact_range hc).isClosed
  have e : (IntermediateField.fixedField f.range).fixingSubgroup = f.range :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨f.range,hclosed⟩
  have hτ : τ ∈ f.range := by
    rw [← e]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_
    have hv (g : GK E) : actOn g (i x) = i x := by
      rw [← hf]
      exact congrArg i ((IntermediateField.mem_fixedField_iff _ _).mp hx _ ⟨g,rfl⟩)
    obtain ⟨z,hz⟩ := fixed_in_smaller h i hv
    rw [← hz]
    exact (actOn τ).commutes z
  obtain ⟨σ,rfl⟩ := hτ
  exact ⟨σ,fun x ↦ (hf σ x).symm⟩


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.LiftingTheGeometricInertiaElementUnderExtensionOfLaurentCoefficients
section


/-! # The same geometric turn over an arbitrary field of constants -/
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
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
abbrev ClosedLaurent (C : Type u) [Field C] := AlgebraicClosure (Laurent C)
abbrev toClosed (C : Type u) [Field C] := algebraMap (Laurent C) (ClosedLaurent C)

theorem laurent_zero (C : Type u) [Field C] [CharZero C] : CharZero (Laurent C) :=
  (RingHom.charZero_iff (scalar C).injective).mp inferInstance

attribute [local instance] laurent_zero

theorem lift_turn [IsAlgClosed C] [CharZero C] [CharZero E]
    (b : C →+* E) (τ : GK (Laurent C)) :
    ∃ (j : ClosedLaurent C →+* ClosedLaurent E) (σ : GK (Laurent E)),
      (∀ y, j (toClosed C y) = toClosed E (extend b y)) ∧
      ∀ x, actOn σ (j x) = j (actOn τ x) := by
  letI := (extend b).toAlgebra
  let i : ClosedLaurent C →ₐ[Laurent C] ClosedLaurent E := IsAlgClosed.lift
  have h (y : Laurent E) (hy : IsIntegral (Laurent C) y) :
      ∃ z : Laurent C, algebraMap (Laurent C) (Laurent E) z = y := relative_laurent (b:=b) hy
  obtain ⟨σ,hσ⟩ := extend_automorphism h i τ
  refine ⟨i.toRingHom,σ,fun y ↦ ?_,hσ⟩
  exact (i.commutes y).trans
    (IsScalarTower.algebraMap_apply (Laurent C) (Laurent E) (ClosedLaurent E) y)


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheGenericMarkedPointViewedInTheClosedLaurentField
section



/-! # A point at the geometric puncture with a chosen automorphism -/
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
open scoped PowerSeries
open OpenLine
attribute [local instance] laurent_zero
variable {C₀ E : Type u} [Field C₀] [Field E]
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}
structure LaurentPoint (U : Torsor R m p G) (c : R →+* C₀) (a : G) where
  τ : GK (Laurent C₀)
  β : U.V →+* ClosedLaurent C₀
  fixed : ∀ x, β (algebraMap (Base R m p) U.V (ofPoly m p (C x))) =
    toClosed C₀ (scalar C₀ (c x))
  reciprocal : toClosed C₀ (z C₀) * β (algebraMap (Base R m p) U.V (ofPoly m p X)) = 1
  action : ∀ y, actOn τ (β y) = β (U.r a y)

variable [IsLocalRing A] {e : R →+* A} {b : A →+* E} {i : C₀ →+* E}
    {u₀ : Punctured A →+* Laurent E}

theorem LaurentPoint.agree (D : LaurentPoint U c a)
    (h : ¬ ringChar (IsLocalRing.ResidueField A) ∣ m*p)
    (he : ∀ x, b (e x) = i (c x)) (hz : u₀ (parameter A (Punctured A)) = z E)
    (hc : ∀ x, u₀ (algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A x)) = scalar E (b x))
    {j : ClosedLaurent C₀ →+* ClosedLaurent E}
    (hj : ∀ y, j (toClosed C₀ y) = toClosed E (extend i y)) :
    (j.comp D.β).comp (algebraMap (Base R m p) U.V) =
      ((toClosed E).comp u₀).comp (mapToDisc e h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R m p))
  apply Polynomial.ringHom_ext
  · intro x
    change j (D.β (algebraMap _ _ (ofPoly m p (C x)))) =
      toClosed E (u₀ (mapToDisc e h (ofPoly m p (C x))))
    rw [D.fixed,disc_C,hc,he,hj,extend_scalar]
  · change j (D.β (algebraMap _ _ (ofPoly m p X))) =
      toClosed E (u₀ (mapToDisc e h (ofPoly m p X)))
    have h₁ := congrArg j D.reciprocal
    rw [map_mul,map_one,hj,extend_z] at h₁
    have h₂ := congrArg ((toClosed E).comp u₀) (disc_inverse e h)
    rw [map_mul,map_one] at h₂
    simp only [RingHom.comp_apply,hz] at h₂
    exact (eq_inv_of_mul_eq_one_right h₁).trans (eq_inv_of_mul_eq_one_right h₂).symm


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TransportOfTheGeometricPunctureToEveryStrictDisc
section


/-! # The geometric action in an arbitrary strictly local disc -/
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
open scoped PowerSeries
open OpenLine
attribute [local instance] laurent_zero
variable {C₀ E : Type u} [Field C₀] [Field E]
    {R G A : Type u} [CommRing R] [Group G] [CommRing A] {m p : ℕ}
    {U : Torsor R m p G} {a : G} {c : R →+* C₀}
theorem LaurentPoint.comparison [IsLocalRing A] [IsAlgClosed C₀] [CharZero C₀] [CharZero E]
    (D : LaurentPoint U c a) {e : R →+* A} {b : A →+* E} {i : C₀ →+* E}
    (he : ∀ x, b (e x) = i (c x))
    (h : ¬ ringChar (IsLocalRing.ResidueField A) ∣ m*p) :
    Realizes U a (mapToDisc e h) := by
  obtain ⟨j,σ,hj,hσ⟩ := lift_turn i D.τ
  obtain ⟨u,hz,hc⟩ := toLaurent b
  refine ⟨ClosedLaurent E,inferInstance,inferInstance,inferInstance,
    (toClosed E).comp u,j.comp D.β,(actOn σ).toRingEquiv.toRingHom,
    D.agree h he hz hc hj,?_,?_⟩
  · intro x
    exact (actOn σ).commutes (u x)
  · intro y
    change actOn σ (j (D.β y)) = j (D.β (U.r a y))
    rw [hσ,D.action]


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RealizingTheLaurentPointOverAllAlgebraicSections
section



/-! # Specialization from one Laurent point at the geometric puncture -/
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
variable [Finite G] {N : Type u} [Field N] [CharZero N] [Algebra N K]
    {U : Torsor (OK N) m p G}

theorem Torsor.from_geometric [CharZero K] (Y : FieldView N K)
    (D : Strict v w) (hv : ¬Primes.below v ∣ m*p)
    (h : Small v 1 t) (hm : U.marked (PlaceRing.Split.basic N K) t s)
    (H : LaurentPoint U (atBase N) a) :
    Nonempty (DiscModel v t (s.comp (inertia w).subtype) a) := by
  letI := D.char_E
  have hq : ¬ringChar (ResidueField D.A) ∣ m*p := D.residue_prime.symm ▸ hv
  let j := D.j.comp Y.e.toRingEquiv.toRingHom
  apply U.restrict D hq h hm
  apply H.comparison (b:=D.b) (i:=j)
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


-- Positive.RestrictionOfAnAutomorphismOfTheCompletionToTheRationalClosure
section




/-! # Continuous automorphisms of the completed algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

theorem extends_action (C : Cp.{u} p) (α : C.C ≃+* C.C) (hc : Continuous α)
    (h : ∀ z : ℤ_[p], α (emb C (base p z)) = emb C (base p z)) :
    ∃ g : G p, α = action C g := by
  let i := (emb C).comp (algebraMap ℚ_[p] (A p))
  have hq : α.toRingHom.comp i = i := IsFractionRing.ringHom_ext (A:=ℤ_[p]) h
  letI := (emb C).toAlgebra
  letI := i.toAlgebra
  letI : IsScalarTower ℚ_[p] (A p) C.C := IsScalarTower.of_algebraMap_eq' rfl
  let β : C.C ≃ₐ[ℚ_[p]] C.C := {α with commutes' := RingHom.congr_fun hq}
  refine ⟨β.restrictNormal (A p),ext C hc (action_cont _ _) ?_⟩
  intro z
  rw [on_base]
  exact (β.restrictNormal_commutes (A p) z).symm

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.TheLocalGroupAtAnEmbeddingOfTheNumberField
section



/-! # The local subgroup at an embedding of the number field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

variable (s : AlgebraicClosure K →+* A p)

def localGroup : Subgroup (G p) where
  carrier := {u | ∀ x : K, u (s (algebraMap K _ x)) = s (algebraMap K _ x)}
  one_mem' := fun _ ↦ rfl
  mul_mem' := by
    intro a b ha hb x
    exact (congrArg a (hb x)).trans (ha x)
  inv_mem' := by
    intro a ha x
    apply a.injective
    exact (a.apply_symm_apply _).trans (ha x).symm

theorem liftGlobal (u : localGroup s) :
    ∃ g : GK K, ∀ x, u.val (s x) = s (actOn g x) := by
  letI := s.toAlgebra
  letI := (s.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (A p) := IsScalarTower.of_algebraMap_eq' rfl
  let a : A p ≃ₐ[K] A p := {u.val.toRingEquiv with commutes' := u.property}
  exact ⟨a.restrictNormal (AlgebraicClosure K),
    fun x ↦ (a.restrictNormal_commutes (AlgebraicClosure K) x).symm⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.TheHomomorphismToTheAbsoluteGaloisGroupAtTheChosenEmbedding
section


/-! # The restriction homomorphism attached to the embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

variable (s : AlgebraicClosure K →+* A p)

def atEmbedding : localGroup s →* GK K where
  toFun g := (liftGlobal s g).choose
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply s.injective
    exact ((liftGlobal s 1).choose_spec x).symm
  map_mul' := by
    intro a b
    apply AlgEquiv.ext
    intro x
    apply s.injective
    exact ((liftGlobal s (a*b)).choose_spec x).symm.trans
      ((congrArg a.val ((liftGlobal s b).choose_spec x)).trans
        ((liftGlobal s a).choose_spec _))

theorem embedding_apply (a : localGroup s) (x : AlgebraicClosure K) :
    a.val (s x) = s (actOn (atEmbedding s a) x) :=
  (liftGlobal s a).choose_spec x

theorem determined (a : localGroup s) {g : GK K}
    (h : ∀ x, a.val (s x) = s (actOn g x)) : atEmbedding s a = g := by
  apply AlgEquiv.ext
  intro x
  exact s.injective ((embedding_apply s a x).symm.trans (h x))

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.EqualityOfTheLocalAndGlobalTwistsAtEveryDepth
section


/-! # Compatibility of the twists on all roots of prime power order -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

open PadicInt in
theorem character_embedding (s : AlgebraicClosure K →+* A p) [NumberField K]
    (g : localGroup s) : χ g.val = epsilon K p (atEmbedding s g) := by
  apply Units.ext
  apply ext_of_toZModPow.mp
  intro n
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^n)
  have hr := hz.map_of_injective s.injective
  have h₁ : g.val (s z) =
      s z ^ (toZModPow n (χ g.val).val).val :=
    CyclotomicCharacter.spec p g.val.toRingEquiv _ (n:=n) hr.pow_eq_one
  have h₂ : actOn (atEmbedding s g) z = z ^ (toZModPow n (epsilon K p (atEmbedding s g)).val).val :=
    CyclotomicCharacter.spec p (actOn (atEmbedding s g)).toRingEquiv z (n:=n) hz.pow_eq_one
  rw [embedding_apply s,h₂,map_pow] at h₁
  exact ZMod.val_injective _ (hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h₁.symm)

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.EveryCompatiblePairIsObtainedFromTheLocalGroup
section


/-! # Compatible automorphisms on the two closures -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

theorem compatible (s : AlgebraicClosure K →+* A p)
    (C : Cp.{v} p) (α : C.C ≃+* C.C) (hc : Continuous α)
    (h : ∀ z : ℤ_[p], α (emb C (base p z)) = emb C (base p z))
    (g : GK K) (hg : ∀ x, α (emb C (s x)) = emb C (s (actOn g x))) :
    ∃ a : localGroup s, α = action C a.val ∧ atEmbedding s a = g := by
  obtain ⟨a,rfl⟩ := extends_action C α hc h
  have h₀ (x) : a (s x) = s (actOn g x) :=
    (emb C).injective ((on_base _ _ (s x)).symm.trans (hg x))
  have ha : a ∈ localGroup s := by
    intro x
    rw [h₀,(actOn g).commutes]
  exact ⟨⟨a,ha⟩,rfl,determined _ _ h₀⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.AFieldOfFiniteDegreeForTheLocalStabilizer
section


/-! # The finite local field spanned by the images of a rational basis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

open IntermediateField
variable [NumberField K] (s : AlgebraicClosure K →+* A p)

def finiteBase : IntermediateField ℚ_[p] (A p) :=
  adjoin ℚ_[p] (Set.range fun i ↦ s (algebraMap K _ (finBasis ℚ K i)))

instance finiteBaseDegree : FiniteDimensional ℚ_[p] (finiteBase s) := by
  unfold finiteBase
  exact finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)

theorem fixes_basis {a : G p} (h : a ∈ (finiteBase s).fixingSubgroup) :
    a ∈ localGroup s := by
  let i := s.comp (algebraMap K (AlgebraicClosure K))
  have ht : (a.toRingEquiv.toRingHom.comp i).toRatAlgHom.toLinearMap =
      i.toRatAlgHom.toLinearMap := by
    apply LinearMap.ext_on (finBasis ℚ K).span_eq
    rintro _ ⟨j,rfl⟩
    exact (mem_fixingSubgroup_iff _ _).mp h _ (subset_adjoin _ _ ⟨j,rfl⟩)
  intro x
  exact LinearMap.congr_fun ht x

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.TheLocalStabilizerIsAnOpenAbsoluteGaloisGroup
section


/-! # The subgroup fixing the finite local field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

open IntermediateField
variable [NumberField K] (s : AlgebraicClosure K →+* A p)

theorem localField_group : localGroup s = (finiteBase s).fixingSubgroup := by
  apply le_antisymm _ (fun _ h ↦ fixes_basis s h)
  intro a ha
  apply (mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  apply adjoin_induction ℚ_[p] (p:=fun x _ ↦ a x = x) _ _ _ _ _ hx
  · rintro _ ⟨i,rfl⟩
    exact ha _
  · exact a.commutes
  · intro u v _ _ hu hv
    rw [map_add,hu,hv]
  · intro u _ hu
    rw [map_inv₀,hu]
  · intro u v _ _ hu hv
    rw [map_mul,hu,hv]

theorem open_local : IsOpen (localGroup s : Set (G p)) := by
  rw [localField_group]
  exact (finiteBase s).fixingSubgroup_isOpen

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end
