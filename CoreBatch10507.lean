import CoreBatch10236
import CoreBatch00154
import CoreBatch10387
import CoreBatch00300
import CoreBatch00497
import Mathlib.FieldTheory.Galois.Profinite
import CoreBatch00749
import CoreBatch10201
import CoreBatch00269
import CoreBatch10258
import CoreBatch10366
import CoreBatch10479
import BUFM.HenselBasis
import CoreBatch10297
import CoreBatch00635


-- ResidueSpecialization
section




/-! # Lifting a common specialization and extending the inertia action
A finite layer need not be fixed by the two specializations. The orbit
polynomial argument only needs their agreement on the integral base. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Module NumberField IntermediateField BUFM.Reduction
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 340000

open IntegralLevels
variable {K : Type u} [Field K] [NumberField K]
    {D : Type v} [CommRing D] [IsDomain D]

theorem on_integers (f j : AInt K →+* D)
    (h : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x) = j (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x)) :
    ∃ σ : GK K, ∀ x, f (applyInt σ x) = j x := by
  apply IntegralLevels.simultaneous (P:=fun x y ↦ f y = j x)
  intro L _ _
  haveI := NumberField.of_module_finite K L
  haveI := finite_aut L
  haveI := Algebra.isInvariant_of_isGalois' (𝓞 K) K L (𝓞 L)
  apply Orbit.simultaneous (𝓞 L ≃ₐ[𝓞 K] 𝓞 L) (f.comp (embed L)) (j.comp (embed L))
  intro x hx
  obtain ⟨a,rfl⟩ := Algebra.IsInvariant.isInvariant (A:=𝓞 K) x hx
  exact h a

variable (E : Layer K)

omit [NumberField K] in
theorem embedded (x : 𝓞 E) : (FieldView.fromSubfield E).integers (embed E x) =
    algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x := by
  apply Subtype.ext
  have h := (FieldView.fromSubfield E).over x.val
  rw [FieldView.natural_map] at h
  exact h

theorem on_layer [FiniteDimensional K E] (f j : AInt K →+* D)
    (h : ∀ x : 𝓞 E, f (embed E x) = j (embed E x)) :
    ∃ σ : GK K, σ ∈ E.fixingSubgroup ∧ ∀ x, f (applyInt σ x) = j x := by
  letI := NumberField.of_module_finite K E
  let V := FieldView.fromSubfield E
  let i := V.integers.symm.toRingHom
  have hb : ∀ x : 𝓞 E, (f.comp i) (algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x) =
      (j.comp i) (algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x) := by
    intro x
    rw [← embedded E]
    change f (V.integers.symm (V.integers (embed E x))) =
      j (V.integers.symm (V.integers (embed E x)))
    rw [V.integers.symm_apply_apply,h]
  obtain ⟨g,hg⟩ := on_integers (K:=E) _ _ hb
  refine ⟨V.emb g,?_,fun x ↦ ?_⟩
  · have hr : V.emb.range = E.fixingSubgroup := by
      rw [V.range_eq,FieldView.natural_range]
    rw [← hr]
    exact ⟨g,rfl⟩
  · have e := hg (V.integers x)
    rw [← V.integral_compat] at e
    change f (V.integers.symm (V.integers (applyInt (V.emb g) x))) =
      j (V.integers.symm (V.integers x)) at e
    rwa [V.integers.symm_apply_apply,V.integers.symm_apply_apply] at e

theorem inertia_extension [FiniteDimensional K E] (w : RootIdeal K) [w.IsPrime] (g : GK K)
    (h : ∀ x : 𝓞 E, applyInt g (embed E x) - embed E x ∈ w) :
    ∃ τ : GK K, InertiaAt w τ ∧ g⁻¹ * τ ∈ E.fixingSubgroup := by
  let f := Ideal.Quotient.mk w
  obtain ⟨σ,hσ,he⟩ := on_layer E f (f.comp (ringAt g))
    (fun x ↦ (Ideal.Quotient.eq.mpr (h x)).symm)
  refine ⟨g * σ⁻¹,inert_sub.mpr ?_,by rw [inv_mul_cancel_left]; exact E.fixingSubgroup.inv_mem hσ⟩
  intro x
  have eq := he (applyInt σ⁻¹ x)
  rw [← apply_mul,mul_inv_cancel,apply_one] at eq
  rw [apply_mul]
  exact Ideal.Quotient.eq.mp eq.symm

end BUFM.Primes.GaloisModel
end

end


-- RamificationAndInertia
section




/-! # Ramification index one is precisely trivial absolute inertia
The primes in the first assertion are ideals of the finite extension.
Those in the second assertion are all their prolongations to the fixed
algebraic closure. The comparison is proved in both directions. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Module NumberField IntermediateField BUFM.Reduction
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 340000

open IntegralLevels
variable {K : Type u} [Field K] [NumberField K] (E : Layer K)

abbrev primeIdeal (v : Place K) : Ideal (𝓞 K) := v.val

def indexOne (v : Place K) : Prop :=
  ∀ P : Ideal (𝓞 E), P.IsPrime → P.under (𝓞 K) = (primeIdeal v) →
    Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 E)) (primeIdeal v) P = 1

variable [FiniteDimensional K E] [IsGalois K E]

theorem trivial_reduction (v : Place K) (P : Ideal (𝓞 E)) [P.IsPrime]
    (h : P.under (𝓞 K) = (primeIdeal v)) :
    (∀ g : 𝓞 E ≃ₐ[𝓞 K] 𝓞 E, (∀ x : 𝓞 E, g x - x ∈ P) → g = 1) ↔
      Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 E)) (primeIdeal v) P = 1 := by
  haveI := NumberField.of_module_finite K E
  haveI : (primeIdeal v).IsMaximal := Ideal.IsPrime.isMaximal (R:=𝓞 K) v.property.1 v.property.2
  haveI : P.LiesOver (primeIdeal v) := ⟨h.symm⟩
  haveI := finite_aut E
  haveI := Algebra.isInvariant_of_isGalois' (𝓞 K) K E (𝓞 E)
  obtain ⟨w,hw,he⟩ := prolong E h
  haveI : Finite (𝓞 E ⧸ P) := by rw [← he]; exact finite_coefficient E hw
  apply kernel_iff_one (primeIdeal v) P (𝓞 E ≃ₐ[𝓞 K] 𝓞 E)
  have hc := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (p:=(primeIdeal v)) v.property.2 (𝓞 E) K E
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P K E,Ideal.inertiaDegIn_eq_inertiaDeg _ P K E] at hc
  rw [hc,← Nat.card_congr (galRestrict (𝓞 K) K E (𝓞 E)).toEquiv,
    Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

theorem absolute_iff (v : Place K) :
    indexOne E v ↔ Unramified (AlgEquiv.restrictNormalHom (K₁:=AlgebraicClosure K) E) v := by
  constructor
  · intro h w hw g hg
    haveI : (atFinite E w).IsPrime := hw.1.comap _
    have ht := (trivial_reduction E v _ (under E hw)).mpr
      (h _ inferInstance (under E hw))
    apply (galRestrict (𝓞 K) K E (𝓞 E)).injective
    rw [map_one]
    apply ht
    intro x
    change embed E (down E g x - x) ∈ w
    rw [map_sub,← down_apply]
    exact inert_sub.mp hg _
  · intro hu P hp he
    apply (trivial_reduction E v P he).mp
    intro a ha
    obtain ⟨w,hw,hw'⟩ := prolong E he
    haveI := hw.1
    obtain ⟨σ,rfl⟩ := (galRestrict (𝓞 K) K E (𝓞 E)).surjective a
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) σ
    have ht (x : 𝓞 E) : applyInt g (embed E x) - embed E x ∈ w := by
      rw [down_apply,← map_sub]
      change down E g x - x ∈ atFinite E w
      rw [hw']
      exact ha x
    obtain ⟨τ,hτ,hfix⟩ := inertia_extension E w g ht
    rw [← E.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv,hu w hw τ hτ,
      mul_one,inv_eq_one] at hfix
    exact (congrArg (galRestrict (𝓞 K) K E (𝓞 E)) hfix).trans (map_one _)

end BUFM.Primes.GaloisModel
end

end


-- MaximalUnramifiedField
section




/-! # The maximal extension unramified outside a finite set
Take the compositum inside the fixed algebraic closure using ramification
indices of prime ideals of finite Galois extensions. There is no
condition at an infinite place. The finite set may in fact be arbitrary. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Module NumberField IntermediateField BUFM.Reduction
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 340000

open IntegralLevels InfiniteGalois
variable {K : Type u} [Field K] [NumberField K] (S : Set (Place K))

def goodLayer (E : Layer K) : Prop :=
  FiniteDimensional K E ∧ IsGalois K E ∧ ∀ v ∉ S, indexOne E v

noncomputable def maximal : Layer K := sSup {E : Layer K | goodLayer S E}

theorem fixed_subgroup :
    (fixedField (relations S)).fixingSubgroup = relations S :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_,Subgroup.isClosed_topologicalClosure _⟩

theorem fixed_galois : IsGalois K (fixedField (relations S)) := by
  rw [← normal_iff_isGalois,fixed_subgroup]
  exact Subgroup.is_normal_topologicalClosure _

theorem allowed (E : Layer K) [FiniteDimensional K E] [IsGalois K E] :
    E ≤ fixedField (relations S) ↔ ∀ v ∉ S, indexOne E v := by
  haveI : E.fixingSubgroup.Normal := (normal_iff_isGalois E).mpr inferInstance
  rw [IntermediateField.le_iff_le,rel_le (InfiniteGalois.fixingSubgroup_isClosed E)]
  constructor
  · intro h v hv
    apply (absolute_iff E v).mpr
    intro w hw g hg
    rw [← MonoidHom.mem_ker,E.restrictNormalHom_ker]
    exact h ⟨v,hv,w,hw,hg⟩
  · rintro h g ⟨v,hv,w,hw,hg⟩
    rw [← E.restrictNormalHom_ker]
    exact (absolute_iff E v).mp (h v hv) w hw g hg

theorem finite_piece {x : AlgebraicClosure K} (h : x ∈ fixedField (relations S)) :
    ∃ E : Layer K, goodLayer S E ∧ x ∈ E := by
  haveI := fixed_galois S
  let F := IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))
  haveI : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin (fun y _ ↦ Algebra.IsIntegral.isIntegral y)
  let E := normalClosure K F (AlgebraicClosure K)
  haveI : FiniteDimensional K E := by unfold E; infer_instance
  haveI : IsGalois K E := by unfold E; infer_instance
  have he : E ≤ fixedField (relations S) := by
    unfold E
    rw [normalClosure_le_iff_of_normal]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h)
  exact ⟨E,⟨inferInstance,inferInstance,(allowed S E).mp he⟩,
    le_normalClosure F (IntermediateField.subset_adjoin K _ (Set.mem_singleton x))⟩

theorem field_eq : maximal S = fixedField (relations S) := by
  apply le_antisymm
  · apply sSup_le
    rintro E ⟨hF,hG,h⟩
    exact (allowed S E).mpr h
  · intro x hx
    obtain ⟨E,he,hx⟩ := finite_piece S hx
    exact (le_sSup (s:={E : Layer K | goodLayer S E}) (a:=E) he) hx

theorem mem_maximal (x : AlgebraicClosure K) :
    x ∈ maximal S ↔ ∃ E : Layer K, goodLayer S E ∧ x ∈ E := by
  constructor
  · rw [field_eq]
    exact finite_piece S
  · rintro ⟨E,he,hx⟩
    exact (le_sSup (s:={E : Layer K | goodLayer S E}) (a:=E) he) hx

instance : IsGalois K (maximal S) := by
  rw [field_eq]
  exact fixed_galois S

theorem maximal_fixing : (maximal S).fixingSubgroup = relations S := by
  rw [field_eq,fixed_subgroup]

theorem maximal_criterion (E : Layer K) [FiniteDimensional K E] [IsGalois K E] :
    E ≤ maximal S ↔ ∀ v ∉ S, indexOne E v := by
  rw [field_eq,allowed]

end BUFM.Primes.GaloisModel
end

end


-- MaximalGalois
section


/-! # Two descriptions of the unramified-outside-S group
The comparison is a homeomorphism of groups compatible with the map
from the absolute Galois group, hence with each inertia subgroup. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Module NumberField IntermediateField BUFM.Reduction
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 340000

open InfiniteGalois PositiveBG.Boston
variable {K : Type u} [Field K] [NumberField K] (S : Set (Place K))

abbrev Gal := (maximal S ≃ₐ[K] maximal S)

noncomputable def restriction : GK K →* Gal S :=
  AlgEquiv.restrictNormalHom (maximal S)

theorem restricted : Restricted S (restriction S) := by
  haveI := compact_galois (K:=K)
  have hc : Continuous (restriction S) :=
    InfiniteGalois.restrictNormalHom_continuous (maximal S)
  have hs : Function.Surjective (restriction S) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  refine ⟨hc.isClosedMap.isQuotientMap hc hs,?_⟩
  rw [restriction,IntermediateField.restrictNormalHom_ker,maximal_fixing]

theorem equivalence :
    ∃ e : GKS K S ≃ₜ* Gal S, ∀ g, e (projection S g) = restriction S g := by
  have h := restricted S
  have h' := PositiveBG.Boston.restricted S
  obtain ⟨f,hf,hc⟩ := h.compare h' le_rfl
  obtain ⟨j,hj,hj'⟩ := h'.compare h le_rfl
  let e : GKS K S ≃ₜ* Gal S :=
    { toFun := f
      invFun := j
      left_inv := by
        intro x
        obtain ⟨g,rfl⟩ := h'.quotient.surjective x
        exact (congrArg j (hc g)).trans (hj' g)
      right_inv := by
        intro x
        obtain ⟨g,rfl⟩ := h.quotient.surjective x
        exact (congrArg f (hj' g)).trans (hc g)
      map_mul' := map_mul f
      continuous_toFun := hf.continuous
      continuous_invFun := hj.continuous }
  exact ⟨e,hc⟩

noncomputable def identify : GKS K S ≃ₜ* Gal S := (equivalence S).choose

theorem identify_projection (g : GK K) :
    identify S (projection S g) = restriction S g := (equivalence S).choose_spec g

theorem identify_restriction (g : GK K) :
    (identify S).symm (restriction S g) = projection S g := by
  rw [← identify_projection,(identify S).symm_apply_apply]

end BUFM.Primes.GaloisModel
end

end


-- InertiaAlgebraOnField
section



/-! # Inertial characteristic polynomials of a representation of the maximal field -/
noncomputable section
namespace BUFM.Primes.GaloisModel
open Matrix Module IsLocalRing BUFM.Reduction
open PositiveBG PositiveBG.Boston PositiveBG.Deformation
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {n p : ℕ}
variable {k W R : Type u} [Field k] [CommRing W] [CommRing R]

def oneInertia (Z : Prolongations S p) : Set (Gal S) :=
  {g | ∃ v, ∃ y, InertiaAt (Z.place v) y ∧ restriction S y = g}

def allInertia (S : Set (Place K)) (p : ℕ) : Set (Gal S) :=
  restriction S '' sources K p

theorem preimage_one (Z : Prolongations S p) :
    (identify S) ⁻¹' oneInertia Z = Z.elements := by
  ext x
  constructor
  · rintro ⟨v,y,hy,h⟩
    exact ⟨v,y,hy,(identify S).injective ((identify_projection S y).trans h)⟩
  · rintro ⟨v,y,hy,rfl⟩
    exact ⟨v,y,hy,(identify_projection S y).symm⟩

theorem preimage_all (S : Set (Place K)) (p : ℕ) :
    (identify S) ⁻¹' allInertia S p = inertiaElements S p := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,(identify S).injective ((identify_projection S y).trans h)⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(identify_projection S y).symm⟩

variable [IsLocalRing R]

/-- The closure is for the topology of the maximal ideal of R. -/
def coefficients (w : W →+* R) (r : Gal S →* GLn n R) (T : Set (Gal S)) :
    Subring R :=
  closedSubring (Set.range w ∪ {x | ∃ g ∈ T, ∃ i, (r g).val.charpoly.coeff i = x})

theorem coefficients_eq (w : W →+* R) (r : Gal S →* GLn n R) (T : Set (Gal S)) :
    coefficients w r T =
      coefficientRing w (r.comp (identify S).toMulEquiv.toMonoidHom) ((identify S) ⁻¹' T) := by
  apply congrArg (closedSubring (R:=R))
  ext x
  constructor
  · rintro (h | ⟨g,hg,i,hi⟩)
    · exact Or.inl h
    obtain ⟨b,rfl⟩ := (identify S).surjective g
    exact Or.inr ⟨b,hg,i,hi⟩
  · rintro (h | ⟨g,hg,i,hi⟩)
    · exact Or.inl h
    exact Or.inr ⟨identify S g,hg,i,hi⟩

theorem same_coefficients (w : W →+* R) (r : Gal S →* GLn n R) (Z : Prolongations S p) :
    coefficients w r (oneInertia Z) = coefficients w r (allInertia S p) := by
  rw [coefficients_eq, coefficients_eq w r (allInertia S p), preimage_all, preimage_one]
  exact Z.same_ring w _

/-- A finite list with one specified set of prolongations, valid also for
every enlargement of the list. -/
theorem finite_list (w : W →+* R) (r : Gal S →* GLn n R) (T : Set (Gal S))
    (h : ∃ t : Finset (GKS K S), (t : Set (GKS K S)) ⊆ (identify S) ⁻¹' T ∧
      ∀ V : Set (GKS K S), (t : Set (GKS K S)) ⊆ V →
        Module.Finite (coefficientRing w (r.comp (identify S).toMulEquiv.toMonoidHom) V) R) :
    ∃ s : Finset (Gal S), (s : Set (Gal S)) ⊆ T ∧ ∀ U : Set (Gal S),
      (s : Set (Gal S)) ⊆ U → Module.Finite (coefficients w r U) R := by
  obtain ⟨t,hs,hf⟩ := h
  refine ⟨t.image (identify S),?_,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    exact hs hx
  · intro U hu
    rw [coefficients_eq]
    exact hf _ (fun _ hx ↦ hu (Finset.mem_image_of_mem _ hx))

end BUFM.Primes.GaloisModel
end

end


-- FiniteInertiaGenerators
section




/-! # A finite list generating the full closed inertia coefficient algebra -/
noncomputable section
namespace BUFM.Primes.GaloisModel
open Matrix Module IsLocalRing BUFM.Reduction
open PositiveBG PositiveBG.Boston PositiveBG.Deformation
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {n p : ℕ}
variable {k W R : Type u} [Field k] [CommRing W] [CommRing R]

open BUFM.TameGeometry PositiveBG.Deformation.Mazur
variable [IsLocalRing R] {w : W →+* R} {r : Gal S →* GLn n R}

theorem coefficients_mono (w : W →+* R) (r : Gal S →* GLn n R) :
    Monotone (coefficients w r) := by
  intro T U h
  apply closed_mono
  rintro _ (hx | ⟨x,hx,i,hi⟩)
  · exact Or.inl hx
  exact Or.inr ⟨x,h hx,i,hi⟩

theorem coefficients_generated {T U : Set (Gal S)}
    (h : ∀ x ∈ T, coefficients w r {x} ≤ coefficients w r U) :
    coefficients w r T ≤ coefficients w r U := by
  apply closed_le
  rintro _ (hx | ⟨x,hx,i,hi⟩)
  · exact in_closedSubring (Or.inl hx)
  exact h x hx (in_closedSubring (Or.inr ⟨x,rfl,i,hi⟩))

def entries (r : Gal S →* GLn n R) (s : Finset (Gal S)) (i : (↥s × Fin (n+1))) : R :=
  (r i.1.val).val.charpoly.coeff i.2.val

theorem entries_generate (w : W →+* R) (r : Gal S →* GLn n R) (s : Finset (Gal S)) :
    coefficients w r s = closedSubring (Set.range w ∪ Set.range (entries r s)) := by
  have eq : Set.range w ∪ {x | ∃ g ∈ (s : Set (Gal S)), ∃ i, (r g).val.charpoly.coeff i = x} =
      Set.range w ∪ Set.range (entries r s) := by
    ext a
    constructor
    · rintro (h | ⟨g,hg,i,rfl⟩)
      · exact Or.inl h
      by_cases hi : i < n+1
      · exact Or.inr ⟨(⟨g,hg⟩,⟨i,hi⟩),rfl⟩
      left
      refine ⟨0,?_⟩
      rw [map_zero,Polynomial.coeff_eq_zero_of_natDegree_lt]
      rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
      omega
    · rintro (h | ⟨i,rfl⟩)
      · exact Or.inl h
      exact Or.inr ⟨i.1.val,i.1.property,i.2.val,rfl⟩
  exact congrArg closedSubring eq

variable [IsLocalRing W] [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W]
    [Finite (ResidueField W)] [IsLocalHom w]

theorem finite_coefficients_noetherian (hw : OverRing w) (r : Gal S →* GLn n R)
    (s : Finset (Gal S)) : IsNoetherianRing (coefficients w r s) := by
  rw [entries_generate]
  exact closed_noetherian hw _

theorem finite_generators (hw : OverRing w) {T : Set (Gal S)}
    (h : ∃ s : Finset (Gal S), (s : Set (Gal S)) ⊆ T ∧
      ∀ U : Set (Gal S), (s : Set (Gal S)) ⊆ U → Module.Finite (coefficients w r U) R) :
    ∃ t : Finset (Gal S), (t : Set (Gal S)) ⊆ T ∧
      coefficients w r t = coefficients w r T ∧ Module.Finite (coefficients w r t) R := by
  obtain ⟨s,hs,hf⟩ := h
  obtain ⟨t,ht,hu,hx⟩ := stabilize (coefficients w r) (coefficients_mono w r) hs
    (finite_coefficients_noetherian hw r s) (hf s Set.Subset.rfl)
  exact ⟨t,hu,le_antisymm (coefficients_mono w r hu) (coefficients_generated hx),hf t ht⟩

end BUFM.Primes.GaloisModel
end

end


-- LocalFramesOnField
section




/-! # The framed local tensor map for automorphisms of the maximal field -/
noncomputable section
namespace BUFM.Primes.GaloisModel
open Matrix Module IsLocalRing BUFM.Reduction
open PositiveBG PositiveBG.Boston PositiveBG.Deformation
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {n p : ℕ}
open BUFM.TameGeometry PositiveBG.Deformation.Mazur PositiveBG.Deformation.LocalTensor
variable {k : Type u} [Field k] [Finite k] [Fact p.Prime] [CharP k p]
    {r₀ : Gal S →* GLn n k}
attribute [local instance] WittVector.isDiscreteValuationRing localIndex

variable {R : Type u} [CommRing R]

def framed (r : Gal S →* GLn n R) (z : RootIdeal K) (U : GLn n R) :
    decomp z →* GLn n R :=
  (MulAut.conj U⁻¹).toMonoidHom.comp ((r.comp (restriction S)).comp (decomp z).subtype)

theorem framed_eq (r : Gal S →* GLn n R) :
    framed r = inFrame (r.comp (identify S).toMulEquiv.toMonoidHom) := by
  funext z U
  apply MonoidHom.ext
  intro x
  change (MulAut.conj U⁻¹) (r (restriction S x.val)) =
    (MulAut.conj U⁻¹) (r (identify S (projection S x.val)))
  rw [identify_projection]

open scoped TensorProduct

section
variable [IsLocalRing R] {A : atPrime K p → Type u} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    [∀ i, Algebra (WittVector p k) (A i)] [Algebra (WittVector p k) R]

def assigns (F : ∀ z : RootIdeal K, GLn n R → decomp z →* GLn n R)
    (Z : LocalPlaces K p) (U : atPrime K p → GLn n R)
    (θ : ∀ i, decomp (Z.place i) →* GLn n (A i))
    (b : completed (WittVector p k) A →+* R) : Prop :=
  ∃ l : ∀ i, A i →ₐ[WittVector p k] R,
    ((∀ i, IsLocalHom (l i).toRingHom) ∧ ∀ i x,
      GeneralLinearGroup.map (l i).toRingHom (θ i x) = F (Z.place i) (U i) x) ∧
    Induced l b

end

/-- Local frames for the universal lift reduce to the corresponding frames
of the residual representation. For every choice there are actual
unrestricted framed local rings with a unique finite classifying map. -/
def FramedTensor (X : Lift (initial p k) r₀) : Prop :=
  letI := X.base.toAlgebra
  ∀ (Z : LocalPlaces K p) (U : atPrime K p → GLn n X.R),
  ∃ D : ∀ i, Lift (initial p k) (framed r₀ (Z.place i) (GeneralLinearGroup.map X.red (U i))),
    letI : ∀ i, Algebra (WittVector p k) (D i).R := fun i ↦ (D i).base.toAlgebra
    (∀ i, FramesAll (WittVector p k) (D i).rep) ∧
    (∃! l : completed (WittVector p k) (fun i ↦ (D i).R) →+* X.R,
      assigns (framed X.rep) Z U (fun i ↦ (D i).rep) l) ∧
    ∀ l : completed (WittVector p k) (fun i ↦ (D i).R) →+* X.R,
      assigns (framed X.rep) Z U (fun i ↦ (D i).rep) l → l.Finite

end BUFM.Primes.GaloisModel
end

end


-- FieldWittTransfer
section





/-! # Universal rings and a finite set generating the inertia algebra
All representations in the conclusions have domain Gal(K_S/K). -/
noncomputable section
namespace BUFM.Primes.GaloisModel
open Matrix Module IsLocalRing BUFM.Reduction
open PositiveBG PositiveBG.Boston PositiveBG.Deformation
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {n p : ℕ}
open BUFM.TameGeometry PositiveBG.Deformation.Mazur PositiveBG.Deformation.LocalTensor
variable {k : Type u} [Field k] [Finite k] [Fact p.Prime] [CharP k p]
    {r₀ : Gal S →* GLn n k}
attribute [local instance] WittVector.isDiscreteValuationRing localIndex

def fromField (X : Lift (initial p k) r₀) :
    WittLifts p (r₀.comp (identify S).toMulEquiv.toMonoidHom) :=
  X.transport (identify S) (fun _ ↦ rfl)

omit [Finite k] in
theorem universal_of_field {X : Lift (initial p k) r₀} (hX : X.Universal) :
    (fromField X).Universal :=
  hX.transport (identify S) (fun _ ↦ rfl)

omit [Finite k] in
theorem exists_on_field
    (h : ∃ Y : WittLifts p (r₀.comp (identify S).toMulEquiv.toMonoidHom), Y.Universal) :
    ∃ X : Lift (initial p k) r₀, X.Universal := by
  obtain ⟨Y,hy⟩ := h
  have eq (x : Gal S) : r₀ (identify S ((identify S).symm x)) = r₀ x :=
    congrArg r₀ ((identify S).apply_symm_apply x)
  exact ⟨Y.transport (identify S).symm eq,hy.transport (identify S).symm eq⟩

theorem field_tensor (X : Lift (initial p k) r₀) (ht : HasTensor (fromField X)) :
    FramedTensor X := by
  let Q (F₀ : ∀ z : RootIdeal K, GLn n k → decomp z →* GLn n k)
      (F : ∀ z : RootIdeal K, GLn n X.R → decomp z →* GLn n X.R) : Prop :=
    letI := X.base.toAlgebra
    ∀ (Z : LocalPlaces K p) (U : atPrime K p → GLn n X.R),
    ∃ D : ∀ i, Lift (initial p k) (F₀ (Z.place i) (GeneralLinearGroup.map X.red (U i))),
      letI : ∀ i, Algebra (WittVector p k) (D i).R := fun i ↦ (D i).base.toAlgebra
      (∀ i, FramesAll (WittVector p k) (D i).rep) ∧
      (∃! l : completed (WittVector p k) (fun i ↦ (D i).R) →+* X.R,
        assigns (F) Z U (fun i ↦ (D i).rep) l) ∧
      ∀ l : completed (WittVector p k) (fun i ↦ (D i).R) →+* X.R,
        assigns (F) Z U (fun i ↦ (D i).rep) l → l.Finite
  change Q (framed r₀) (framed X.rep)
  rw [framed_eq r₀,framed_eq X.rep]
  exact ht

/-- The same finite list gives the entire closed inertia algebra,
module finiteness over it and noetherianity of the algebra itself. -/
structure FiniteInertia (X : Lift (initial p k) r₀) : Prop where
  finite : Module.Finite (coefficients X.base X.rep (allInertia S p)) X.R
  noetherian : IsNoetherianRing (coefficients X.base X.rep (allInertia S p))
  list : ∀ Z : Prolongations S p, ∃ t : Finset (Gal S),
    (t : Set (Gal S)) ⊆ oneInertia Z ∧
    coefficients X.base X.rep t = coefficients X.base X.rep (allInertia S p) ∧
    Module.Finite (coefficients X.base X.rep t) X.R
  away : Away S p → X.base.Finite
  truncations : Away S p → ∀ a : ℕ, Finite (X.R ⧸ Ideal.span {(p : X.R)^a})

theorem field_inertia (X : Lift (initial p k) r₀) (h : Conclusions (fromField X)) :
    FiniteInertia X := by
  haveI := wittAdic (p:=p) (k:=k)
  haveI := wittResidueFinite (p:=p) (k:=k)
  have select (Z : Prolongations S p) : ∃ t : Finset (Gal S),
      (t : Set (Gal S)) ⊆ oneInertia Z ∧
      coefficients X.base X.rep t = coefficients X.base X.rep (allInertia S p) ∧
      Module.Finite (coefficients X.base X.rep t) X.R := by
    rw [← same_coefficients X.base X.rep Z]
    apply finite_generators X.over
    apply finite_list
    rw [preimage_one]
    exact (h.2.2.2 Z).1.list
  obtain ⟨t,_,he,hf⟩ := select (Prolongations.choose S p)
  refine ⟨?_,?_,select,h.1.away,h.1.truncations⟩
  · rw [← he]
    exact hf
  rw [← he]
  exact finite_coefficients_noetherian X.over X.rep t

end BUFM.Primes.GaloisModel
end

end


-- WittOnMaximalField
section


/-! # The unrestricted universal ring for the actual maximal field -/
noncomputable section
namespace BUFM.Primes.GaloisModel
open Matrix Module IsLocalRing BUFM.Reduction
open PositiveBG PositiveBG.Boston PositiveBG.Deformation
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {n p : ℕ}
open BUFM.TameGeometry PositiveBG.Deformation.Mazur PositiveBG.Deformation.LocalTensor
variable {k : Type u} [Field k] [Finite k] [Fact p.Prime] [CharP k p]
    {r₀ : Gal S →* GLn n k}
attribute [local instance] WittVector.isDiscreteValuationRing localIndex

/-- One strict universal object exists. All such objects satisfy the
finite-list assertion and the tensor statement. Finite positive-
characteristic lifts are equivalent to finiteness over the Witt ring. -/
def UniversalWitt.{a} : Prop :=
  ∀ {K k : Type a} [Field K] [NumberField K] [Field k] [Finite k]
    {n p : ℕ} [Fact p.Prime] [CharP k p] {S : Set (Place K)} {r₀ : Gal S →* GLn n k},
    S.Finite → 0 < n → IsLocallyConstant r₀ → Absolute r₀ →
    (∃ X : Lift (initial p k) r₀, X.Universal) ∧
    ∀ X : Lift (initial p k) r₀, (Classifies X ↔ X.Universal) ∧
      (X.Universal → FiniteInertia X ∧ FramedTensor X ∧ (X.base.Finite ↔ FiniteLifts r₀))

theorem to_field (H : CompleteWitt.{u}) : UniversalWitt.{u} := by
  intro K k _ _ _ _ n p _ _ S r₀ hS hn hr hi
  have hc : IsLocallyConstant (r₀.comp (identify S).toMulEquiv.toMonoidHom) :=
    hr.comp_continuous (identify S).continuous
  have ha := absolute_of_onto (φ:=(identify S).toMulEquiv.toMonoidHom)
    (identify S).surjective hi
  obtain ⟨hex,h⟩ := H (p:=p) hS hn hc ha
  refine ⟨exists_on_field hex,fun X ↦ ⟨intrinsic_iff,fun hX ↦ ?_⟩⟩
  obtain ⟨hc',ht,_⟩ := (h (fromField X)).2 (universal_of_field hX)
  exact ⟨field_inertia X hc', field_tensor X ht, finite_iff hX hn hi⟩

end BUFM.Primes.GaloisModel
end

end


-- AnyWeightInertia
section




/-! # The kernel of the free local coordinate on arithmetic inertia -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.UnitLevel
open Primes IsLocalRing AtCoefficient
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem project_one_iff (c : ℕ) (x : (O v)ˣ) :
    project (O v) c x = 1 ↔ ∃ ζ : (O v)ˣ, IsOfFinOrder ζ ∧ π v ^ c ∣ x.val - ζ.val := by
  rw [project_one,← (show Ideal.span {π v} = maximalIdeal (O v) from
    (parameter v).choose_spec.2),Ideal.span_singleton_pow]
  simp only [Ideal.mem_span_singleton]

omit [Fact p.Prime] in
/-- An inertia element trivial on all finite abelian p-quotients is invisible after
taking a (q−1)-st power on the units. The same exponent works at all levels. -/
theorem torsion_of_abelian (A : Abelian w p) (r : Artin v w)
    (hw : Above w v) (hp : Primes.below v = p)
    (x : inertia w) (hx : A.art.ab (AtCoefficient.incl w x) = 1) :
    IsOfFinOrder (r.δ x) := by
  haveI : CharP (ResidueField (O v)) p := residue_char v hp
  obtain ⟨φ,hφ⟩ := IntegralLevels.frobenius v w hw
  apply torsion_if_primary (p:=p)
  intro C _ _ hC f hf
  have hd : InertiaAt w (φ * φ⁻¹) := by
    rw [mul_inv_cancel]
    exact (inertia w).one_mem
  obtain ⟨g,hg,_,he⟩ := r.extension f hf φ hφ φ hd
  change (f.comp r.δ) x = 1
  rw [← he,MonoidHom.comp_apply]
  exact (A.art.universal _ 1 (hx.trans (map_one _).symm)
    hC g hg).trans (map_one g)

/-- Torsion in the pro-p abelianization gives genuine torsion in the
completed unit group. No choice of splitting of the two Artin maps is needed. -/
theorem torsion_of_free (A : Abelian w p) (r : Artin v w)
    (hw : Above w v) (hp : Primes.below v = p)
    (x : inertia w) (hx : A.art.projection (AtCoefficient.incl w x) = 1) :
    IsOfFinOrder (r.δ x) := by
  obtain ⟨m,hm⟩ := A.primary (A.art.ab (AtCoefficient.incl w x)).1
  have he : A.art.ab (AtCoefficient.incl w (x^(p^m))) = 1 := by
    rw [map_pow,map_pow]
    apply Prod.ext
    · exact hm
    change (A.art.projection (AtCoefficient.incl w x))^(p^m) = 1
    rw [hx,one_pow]
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion_of_abelian A r hw hp _ he)
  rw [map_pow,← pow_mul] at h
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hn,h⟩

theorem project_free_power (A : Abelian w p) (r : Artin v w)
    (hw : Above w v) (hp : Primes.below v = p) {c i : ℕ} (hi : c ≤ i)
    (x y : inertia w)
    (he : A.art.projection (AtCoefficient.incl w y)^(p^i) =
      A.art.projection (AtCoefficient.incl w x)) : project (O v) c (r.δ x) = 1 := by
  haveI : CharP (ResidueField (O v)) p := residue_char v hp
  have hx : A.art.projection (AtCoefficient.incl w (x / y^(p^i))) = 1 := by
    rw [map_div,map_pow,map_div,map_pow,he,div_self']
  have h := kills (torsion_of_free A r hw hp _ hx) c
  have hy : project (O v) c (r.δ y ^ (p^i)) = 1 := by
    obtain ⟨d,hd⟩ := pow_dvd_pow p hi
    rw [hd,pow_mul,map_pow,project_pow,one_pow]
  rw [map_div,map_pow,map_div,hy,div_one] at h
  exact h

end BUFM.PositiveBG.PlaceRing.UnitLevel
end
#print axioms BUFM.PositiveBG.PlaceRing.UnitLevel.project_free_power


end


-- ReductionOfThirtySeven
section


/-! # Good reduction, the simple discriminant, and points at 2 and 3
The point counts use the actual nonsingular-point type of the reduced model.
The added singleton is the point at infinity. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

open WeierstrassCurve
namespace ImageTest

def integralModel : WeierstrassCurve ℤ := ⟨0,0,1,-1,0⟩

theorem specialize (F : Type u) [Field F] :
    integralModel.map (Int.castRingHom F) = model F := by
  simp [integralModel,WeierstrassCurve.map,model]

theorem integral_discriminant : integralModel.Δ = 37 := by
  norm_num [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,integralModel]

theorem invariant : integralModel.c₄ = 48 := by
  norm_num [WeierstrassCurve.c₄,b₂,b₄,integralModel]

def simpleReduction : Prop :=
  (37 : ℤ) ∣ integralModel.Δ ∧ ¬ (37 : ℤ)^2 ∣ integralModel.Δ ∧
  ¬ (37 : ℤ) ∣ integralModel.c₄ ∧
  ∀ q : ℕ, ∀ [Fact q.Prime], q ≠ 37 → (model (ZMod q)).Δ ≠ 0

theorem good {q : ℕ} [Fact q.Prime] (h : q ≠ 37) : (model (ZMod q)).Δ ≠ 0 := by
  rw [← specialize,map_Δ,integral_discriminant]
  intro h₀
  have hd := (CharP.cast_eq_zero_iff (ZMod q) q 37).mp (by norm_num at h₀ ⊢; exact h₀)
  exact h ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp hd)

theorem simple : simpleReduction := by
  refine ⟨?_,?_,?_,fun _ _ ↦ good⟩
  · rw [integral_discriminant]
  · rw [integral_discriminant]
    decide
  · rw [invariant]
    decide

abbrev Reduced (q : ℕ) :=
  Affine.Point (integralModel.map (Int.castRingHom (ZMod q))).toAffine

def solutions (q : ℕ) : Set (ZMod q × ZMod q) :=
  {z | z.2^2 + z.2 = z.1^3 - z.1}

theorem on_model {q : ℕ} [Fact q.Prime] (h : q ≠ 37) (x y : ZMod q) :
    (integralModel.map (Int.castRingHom (ZMod q))).toAffine.Nonsingular x y ↔ (x,y) ∈ solutions q := by
  rw [specialize,← Affine.equation_iff_nonsingular_of_Δ_ne_zero (good h),Affine.equation_iff]
  simp [solutions,model,sub_eq_add_neg]

noncomputable def enumerate {q : ℕ} [Fact q.Prime] (h : q ≠ 37) :
    Reduced q ≃ Option (solutions q) where
  toFun
    | .zero => none
    | .some (x:=x) (y:=y) t => some ⟨(x,y),(on_model h x y).mp t⟩
  invFun
    | none => .zero
    | some ⟨(x,y),t⟩ => .some ((on_model h x y).mpr t)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|⟨⟨x,y⟩,t⟩) <;> rfl

def affineCount (q : ℕ) [NeZero q] : ℕ :=
  (Finset.univ.filter fun z : ZMod q × ZMod q ↦ z.2^2 + z.2 = z.1^3 - z.1).card

theorem count {q : ℕ} [Fact q.Prime] (h : q ≠ 37) :
    Nat.card (Reduced q) = affineCount q + 1 := by
  rw [Nat.card_congr (enumerate h)]
  change Nat.card (Option {z : ZMod q × ZMod q // z.2^2 + z.2 = z.1^3 - z.1}) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype]
  rfl

theorem count_two : Nat.card (Reduced 2) = 5 := by
  rw [count (by decide)]
  decide

theorem count_three : Nat.card (Reduced 3) = 7 := by
  rw [count (by decide)]
  decide

end ImageTest

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- TorsionPolynomial
section




/-! # Arithmetic Frobenius on the prime torsion of the model of discriminant 37
The point term uses the reduced Weierstrass model. The norm and action
use the same prolongation. No choice of Frobenius eigenvalues is made. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

namespace ImageTest
abbrev SerreBase.{a} := ULift.{a} ℚ
abbrev Frame.{a} (p : ℕ) [Fact p.Prime] := Vec.{a} p ≃+ Torsion SerreBase.{a} p

variable {p : ℕ} [Fact p.Prime]

def triangular (b : Frame.{u} p) : Prop := ∀ g, (representation b g).val 1 0 = 0

def trivialFactor (b : Frame.{u} p) : Prop :=
  (∀ g, (representation b g).val 0 0 = 1) ∨ (∀ g, (representation b g).val 1 1 = 1)

open Polynomial

def goodPolynomials (b : Frame.{u} p) : Prop :=
  ∀ z : Frobenius SerreBase.{u}, Primes.below z.v ≠ p → Primes.below z.v ≠ 37 →
    (representation b z.φ).val.charpoly =
      X^2 - C ((Primes.norm z.v : PrimeField.{u} p) + 1 -
        Nat.card (Reduced (Primes.below z.v))) * X + C (Primes.norm z.v : PrimeField.{u} p)

theorem at_zero {b : Frame.{u} p} (h : goodPolynomials b)
    (z : Frobenius SerreBase.{u}) (hp : Primes.below z.v ≠ p) (hr : Primes.below z.v ≠ 37) :
    (representation b z.φ).val.det = (Primes.norm z.v : PrimeField.{u} p) := by
  have he := congrArg (Polynomial.eval (0 : PrimeField.{u} p)) (h z hp hr)
  rw [LocalBasis.eval_det_shift] at he
  simpa [det_neg] using he

theorem at_one {b : Frame.{u} p} (h : goodPolynomials b)
    (z : Frobenius SerreBase.{u}) (hp : Primes.below z.v ≠ p) (hr : Primes.below z.v ≠ 37) :
    (1 - (representation b z.φ).val).det =
      (Nat.card (Reduced (Primes.below z.v)) : PrimeField.{u} p) := by
  have he := congrArg (Polynomial.eval (1 : PrimeField.{u} p)) (h z hp hr)
  rw [LocalBasis.eval_det_shift,diagonal_one] at he
  rw [he]
  simp
  <;> ring

theorem zero_at_one {b : Frame.{u} p} (h : triangular b) (hd : trivialFactor b)
    (g : GK SerreBase.{u}) : (1 - (representation b g).val).det = 0 := by
  rcases hd with t|t <;> simp [det_fin_two,Matrix.one_apply,h g,t g]

end ImageTest

open ImageTest
/-- Standard arithmetic of a semistable elliptic curve over ℚ.
Serre, Invent. Math. 15 (1972), §§1.5, 2.2–2.4, Prop. 21 and §5.5.6.
The transvection has no prescribed matrix in the supplied coordinates. -/
structure TorsionArithmetic.{a} : Prop where
  rank : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Frame.{a} p)
  inertia : simpleReduction → ∀ p : ℕ, ∀ [Fact p.Prime], ∀ b : Frame.{a} p,
    ∀ (v : Place SerreBase.{a}) (w : RootIdeal SerreBase.{a}), Primes.below v = 37 → Above w v →
    ∃ τ : GK SerreBase.{a}, InertiaAt w τ ∧ (representation b τ).val ≠ 1 ∧
      ((representation b τ).val - 1)^2 = 0
  line : simpleReduction → ∀ p : ℕ, ∀ [Fact p.Prime], ∀ b : Frame.{a} p,
    triangular b → trivialFactor b
  good : simpleReduction → ∀ p : ℕ, ∀ [Fact p.Prime], ∀ b : Frame.{a} p, goodPolynomials b


end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- TorsionCyclotomy
section



/-! # The determinant on the full absolute group
Use one finite quotient tracking both actions. The determinant is read
from the constant term at good primes and extended by Chebotarev. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

namespace ImageTest
variable {p : ℕ} [Fact p.Prime] {b : Frame.{u} p}

def cyclotomicDet (b : Frame.{u} p) : Prop :=
  ∀ g, (representation b g).val.det = identify p (epsBar SerreBase.{u} p g).val

theorem determinant (C : Chebotarev SerreBase.{u}) (h : goodPolynomials b) :
    cyclotomicDet b := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  intro g
  let r := (representation b).prod (epsBar SerreBase.{u} p)
  have hr : IsLocallyConstant r := (constant b).prodMk PositiveBG.SinglePlace.Induction.local_bar
  obtain ⟨z,_,hz,_,he⟩ := Chebotarev.at_element C r hr g Set.finite_empty
    (B:={p,37}) (by simp)
  have hx : Primes.below z.v ≠ p := fun e ↦ hz (Or.inl e)
  have hy : Primes.below z.v ≠ 37 := fun e ↦ hz (Or.inr e)
  have h₁ : representation b z.φ = representation b g := congrArg Prod.fst he
  have h₂ : epsBar SerreBase.{u} p z.φ = epsBar SerreBase.{u} p g := congrArg Prod.snd he
  rw [← h₁,← h₂,at_zero h z hx hy]
  change _ = identify p (PadicInt.toZModPow 1 (epsilon SerreBase.{u} p z.φ).val)
  rw [Primes.frobenius_law _ p z hx,map_natCast,map_natCast]

theorem determinant_onto (h : cyclotomicDet b) (a : (PrimeField.{u} p)ˣ) :
    ∃ g, (representation b g).val.det = a.val := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  have hF : finrank ℚ SerreBase.{u} = 1 :=
    (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).finrank_eq.trans (finrank_self _)
  have he : Function.Surjective (epsilon SerreBase.{u} p) := by
    intro x
    obtain ⟨v,hv,_⟩ := FieldView.place_over SerreBase.{u} p
    obtain ⟨w,hw⟩ := prime_above v
    obtain ⟨g,_,hg⟩ := Rational.rational_inertia SerreBase.{u} hF p v hv w hw x
    exact ⟨g,hg⟩
  obtain ⟨y,hy⟩ := (Units.mapEquiv (identify p).toMulEquiv).surjective a
  obtain ⟨g,hg⟩ := PositiveBG.SinglePlace.Induction.onto_bar he y
  exact ⟨g,by rw [h g,hg]; exact congrArg Units.val hy⟩

end ImageTest

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- NoStableLine
section



/-! # The two good primes exclude a stable line in every characteristic
An upper triangular action would have a trivial composition factor. At
each good prime different from p the reduced point count would be 0 mod p.
For p = 2 the test at 3 alone suffices. For p = 5 we also use 3. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

namespace ImageTest
variable {p : ℕ} [Fact p.Prime]

theorem divides {b : Frame.{u} p} (h : triangular b) (ht : trivialFactor b)
    (hf : goodPolynomials b) (q : ℕ) [Fact q.Prime] (hp : q ≠ p) (hr : q ≠ 37) :
    p ∣ Nat.card (Reduced q) := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  obtain ⟨v,_,hv⟩ := FieldView.place_over SerreBase.{u} q
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨φ,hφ⟩ := IntegralLevels.frobenius v w hw
  let z : Frobenius SerreBase.{u} := ⟨v,w,φ,hφ⟩
  have e : Primes.below z.v = q := hv
  have he := at_one hf z (by rwa [e]) (by rwa [e])
  rw [zero_at_one h ht,e] at he
  exact (CharP.cast_eq_zero_iff (PrimeField.{u} p) p _).mp he.symm

theorem test {b : Frame.{u} p} (h : triangular b) (ht : trivialFactor b)
    (hf : goodPolynomials b) : False := by
  have h₂ : 2 = p ∨ p = 5 := by
    by_cases hp : 2 = p
    · exact Or.inl hp
    have he := divides h ht hf 2 hp (by decide)
    rw [count_two] at he
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp he)
  have h₃ := divides h ht hf 3 (by omega) (by decide)
  rw [count_three] at h₃
  rcases h₂ with h₂|h₂ <;> subst p <;> revert h₃ <;> decide

theorem moves (S : TorsionArithmetic.{u}) (b : Frame.{u} p) :
    ∃ g, (representation b g).val 1 0 ≠ 0 := by
  by_contra! h
  exact test h (S.line simple p b h) (S.good simple p b)

end ImageTest

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- TorsionExterior
section



/-! # Constructing the equivariant exterior square
Transport the determinant line to the actual roots of unity. No
particular primitive root and no additional pairing are assumed. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

namespace ImageTest
variable {p : ℕ} [Fact p.Prime] {b : Frame.{u} p}

theorem exponent (z : PrimeField.{u} p ≃+ Mu SerreBase.{u} p 1)
    (g : GK SerreBase.{u}) (x : PrimeField.{u} p) :
    actOn g (NormSymbol.valMu (z x)) =
      NormSymbol.valMu (z (identify p (epsBar SerreBase.{u} p g).val * x)) := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  let a := (epsBar SerreBase.{u} p g).val
  have e : z (identify p a * x) = a • z x := by
    calc
      z (identify p a * x) = z ((a.val : PrimeField.{u} p) * x) := by
        rw [← map_natCast (identify p),ZMod.natCast_zmod_val]
      _ = a.val • z x := by rw [← nsmul_eq_mul,map_nsmul]
      _ = a • z x := by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^1)),ZMod.natCast_zmod_val]
  rw [action_root (p:=p) (n:=1) g (NormSymbol.val_power (z x)),e,NormSymbol.scalar_valMu]
  rfl

theorem from_det {k W Γ Y : Type u} [Field k] [AddCommGroup W]
    (r : Γ → Plane.V k →ₗ[k] Plane.V k) (j : W → Y) (s : Γ → Y → Y) (z : k ≃+ W)
    (h : ∀ g x, s g (j (z x)) = j (z (LinearMap.det (r g) * x))) :
    Plane.intertwines r j s := by
  let B : Basis (Fin 2) k (Plane.V k) := Pi.basisFun k (Fin 2)
  let e : (⋀[k]^2 (Plane.V k)) ≃+ k := (Plane.orientation B).toAddEquiv
  unfold Plane.intertwines
  refine Exists.intro (e.trans z) ?_
  intro g x
  change s g (j (z (Plane.orientation B x))) =
    j (z (Plane.orientation B (exteriorPower.map 2 (r g) x)))
  rw [Plane.top_action,h]

theorem exterior (h : cyclotomicDet b) : squareLaw b := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  obtain ⟨z⟩ := roots (F:=SerreBase.{u}) (p:=p)
  unfold squareLaw
  refine from_det (linear b) (fun w : Mu SerreBase.{u} p 1 ↦ NormSymbol.valMu w)
    (fun g y ↦ actOn g y) z ?_
  intro g x
  have he : LinearMap.det (linear b g) = identify p (epsBar SerreBase.{u} p g).val := by
    rw [← LinearMap.det_toMatrix']
    exact h g
  rw [he]
  exact exponent z g x

end ImageTest

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- PrimeTorsionImage
section







/-! # Full image and the natural determinant line for every prime
The Chebotarev input is the one already used for the number fields in the
main theorem. In particular the argument makes no exception for p = 37. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module BUFM.Reduction BUFM.Primes
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 370000

open ImageTest

theorem TorsionArithmetic.adapted (S : TorsionArithmetic.{u}) (p : ℕ) [Fact p.Prime] :
    ∃ b : Frame.{u} p, HasMatrix (G:=GK SerreBase.{u}) (k:=PrimeField.{u} p) (representation b) (up 1) := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  letI : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨b⟩ := S.rank p
  obtain ⟨v,_,hv⟩ := FieldView.place_over SerreBase.{u} 37
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨τ,_,hn,hs⟩ := S.inertia ImageTest.simple p b v w hv hw
  obtain ⟨c,hc⟩ := adapt b τ hn hs
  exact ⟨c,τ,hc⟩

theorem TorsionArithmetic.full_image (S : TorsionArithmetic.{u})
    (C : Chebotarev SerreBase.{u}) (p : ℕ) [Fact p.Prime] :
    ∃ b : Frame.{u} p, Function.Surjective (representation b) ∧ squareLaw b := by
  obtain ⟨b,hu⟩ := S.adapted p
  have hs := ImageTest.generate (ImageTest.upper hu) (ImageTest.moves S b)
  have hd := ImageTest.determinant C (S.good ImageTest.simple p b)
  exact ⟨b,ImageTest.onto hs (ImageTest.determinant_onto hd),ImageTest.exterior hd⟩

theorem TorsionArithmetic.exterior (S : TorsionArithmetic.{u})
    (C : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F) :
    SerreExterior.{u} := by
  letI : NumberField SerreBase.{u} := NumberField.of_module_finite ℚ _
  exact fun p _ ↦ S.full_image (C SerreBase.{u}).exact.quotients p

end BUFM.Dwork.Binary.Elliptic.Curve
end

end
