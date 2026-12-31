import CoreBatch10133
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Polynomial.Expand


-- PencilAbsoluteInertia
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Polynomial
namespace Purity.Orbit
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [IsDomain B]
  {G : Type w} [Group G] {ρ : G → A →+* A}


structure Action (ρ : G → A →+* A) : Prop where
  one : ρ 1 = RingHom.id A
  mul : ∀ g h, ρ (g*h) = (ρ g).comp (ρ h)
  finite : ∀ x : A, (Set.range fun g => ρ g x).Finite

theorem Action.finite_map (h : Action ρ) (p : A[X]) :
    (Set.range fun g => p.map (ρ g)).Finite := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (Set.Finite.image2 (· + ·) hp hq).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,_,⟨g,rfl⟩,(Polynomial.map_add _).symm⟩
  | monomial n a =>
    apply ((h.finite a).image (monomial n)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,(Polynomial.map_monomial _).symm⟩

def Action.orbit (h : Action ρ) (p : A[X]) : Finset A[X] := (h.finite_map p).toFinset

theorem Action.mem (h : Action ρ) (p q : A[X]) : q ∈ h.orbit p ↔ ∃ g, p.map (ρ g) = q :=
  Set.Finite.mem_toFinset _

theorem Action.closed (h : Action ρ) (p : A[X]) (g : G) {q : A[X]}
    (hq : q ∈ h.orbit p) : q.map (ρ g) ∈ h.orbit p := by
  obtain ⟨y,rfl⟩ := (h.mem _ _).mp hq
  exact (h.mem _ _).mpr ⟨g*y,by rw [h.mul, Polynomial.map_map]⟩

def Action.norm (h : Action ρ) (p : A[X]) : A[X][X] :=
  ∏ q ∈ h.orbit p, (X - C q)

theorem Action.norm_invariant (h : Action ρ) (p : A[X]) (g : G) :
    (h.norm p).map (mapRingHom (ρ g)) = h.norm p := by
  unfold norm
  rw [Polynomial.map_prod]
  refine Finset.prod_bij' (fun q _ => q.map (ρ g)) (fun q _ => q.map (ρ g⁻¹)) ?_ ?_ ?_ ?_ ?_
  · exact fun q hq => h.closed _ _ hq
  · exact fun q hq => h.closed _ _ hq
  · intro q _
    dsimp only
    rw [Polynomial.map_map, ← h.mul, inv_mul_cancel, h.one, Polynomial.map_id]
  · intro q _
    dsimp only
    rw [Polynomial.map_map, ← h.mul, mul_inv_cancel, h.one, Polynomial.map_id]
  · intro q _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
end Purity.Orbit
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Polynomial
namespace Purity.Orbit
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [IsDomain B]
  {G : Type w} [Group G] {ρ : G → A →+* A}


def Agree (ρ : G → A →+* A) (f g : A →+* B) : Prop :=
  ∀ x, (∀ t, ρ t x = x) → f x = g x

variable {f g : A →+* B}

theorem Agree.norm_map (hf : Agree ρ f g) (h : Action ρ) (p : A[X]) :
    (h.norm p).map (mapRingHom f) = (h.norm p).map (mapRingHom g) := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, coeff_map]
  change ((h.norm p).coeff i).map f = ((h.norm p).coeff i).map g
  apply Polynomial.ext
  intro j
  rw [coeff_map, coeff_map]
  apply hf
  intro t
  have ht := congrArg (fun q => coeff q i) (h.norm_invariant p t)
  dsimp only at ht
  rw [coeff_map] at ht
  change ((h.norm p).coeff i).map (ρ t) = (h.norm p).coeff i at ht
  rw [← coeff_map, ht]

theorem Action.eval_norm (h : Action ρ) (p : A[X]) (f : A →+* B) (b : B[X]) :
    eval b ((h.norm p).map (mapRingHom f)) = 0 ↔ ∃ t, p.map (f.comp (ρ t)) = b := by
  unfold norm
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨t,rfl⟩ := (h.mem _ _).mp hq
    exact ⟨t,(Polynomial.map_map _ _ _).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨p.map (ρ t),(h.mem _ _).mpr ⟨t,rfl⟩,(Polynomial.map_map _ _ _).symm⟩

theorem Agree.polynomial (hf : Agree ρ f g) (h : Action ρ) (p : A[X]) :
    ∃ t, p.map (f.comp (ρ t)) = p.map g := by
  rw [← h.eval_norm, hf.norm_map h, h.eval_norm]
  exact ⟨1, by rw [h.one]; rfl⟩

theorem polynomial_code (s : Finset A) : ∃ p : A[X],
    ∀ f g : A →+* B, p.map f = p.map g → ∀ a ∈ s, f a = g a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨C a + X * p, fun f g h b hb => ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X] at h
    have ha : f a = g a := by
      simpa only [coeff_add, coeff_X_mul_zero, coeff_C_zero, add_zero] using
        congrArg (fun q => coeff q 0) h
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ha
    · rw [ha] at h
      exact hp f g (mul_left_cancel₀ X_ne_zero (add_left_cancel h)) b hbs

theorem Agree.finite (hf : Agree ρ f g) (h : Action ρ) (s : Finset A) :
    ∃ t, ∀ a ∈ s, f (ρ t a) = g a := by
  obtain ⟨p,hp⟩ := polynomial_code (B := B) s
  obtain ⟨t,ht⟩ := hf.polynomial h p
  exact ⟨t,hp _ _ ht⟩

theorem Agree.global [TopologicalSpace G] [CompactSpace G] (hf : Agree ρ f g)
    (h : Action ρ) (hc : ∀ a, IsClosed {t | f (ρ t a) = g a}) :
    ∃ t, ∀ a, f (ρ t a) = g a := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.inter_iInter_nonempty _ hc
    (fun s => by
      obtain ⟨t,ht⟩ := hf.finite h s
      exact ⟨t,Set.mem_univ _,Set.mem_iInter₂.mpr ht⟩)
  exact ⟨t,Set.mem_iInter.mp ht⟩
end Purity.Orbit
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
variable [IsGalois K E]

def integralAction (R : Type u) [CommRing R] [Algebra R K] [Algebra R E]
    [IsScalarTower R K E] (H : Subgroup (E ≃ₐ[K] E))
    (h : H) : integralClosure R E →+* integralClosure R E :=
  integralEmbedding R h.val.toAlgHom

theorem integral_orbit (H : Subgroup (E ≃ₐ[K] E)) : Orbit.Action (integralAction R H) := by
  refine ⟨RingHom.ext (fun x => rfl), fun g h => RingHom.ext (fun x => rfl), ?_⟩
  intro x
  have h := (minpoly K (x : E)).rootSet_finite E
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at h
  apply (h.preimage (f := fun a : integralClosure R E => (a : E))
    (fun _ _ _ _ he => Subtype.ext he)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val.toAlgHom,rfl⟩

theorem integral_closed (H : Subgroup (E ≃ₐ[K] E)) (Q : integralClosure R E → Prop)
    (x : integralClosure R E) : IsClosed {g : H | Q (integralAction R H g x)} := by
  let F := IntermediateField.adjoin K {(x : E)}
  haveI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) (x : E))
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h : H => g.val⁻¹ * h.val) ⁻¹' (F.fixingSubgroup : Set _), ?_,
    F.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_subtype_val),?_⟩
  · intro h hh
    have e := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh _
      (IntermediateField.mem_adjoin_simple_self K (x : E))
    have e' : integralAction R H h x = integralAction R H g x := by
      apply Subtype.ext
      change h.val x = g.val x
      calc
        _ = g.val ((g.val⁻¹ * h.val) x) := by
          rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
        _ = _ := congrArg g.val e
    exact fun hq => hg (show Q (integralAction R H g x) from e' ▸ (show Q (integralAction R H h x) from hq))
  · change g.val⁻¹ * g.val ∈ F.fixingSubgroup
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E] in
theorem extend_hom (σ τ : L →ₐ[K] E) : ∃ g : E ≃ₐ[K] E, ∀ a, g (σ a) = τ a := by
  letI := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  exact ⟨AlgEquiv.ofBijective (τ.liftNormal E) (Algebra.IsAlgebraic.algHom_bijective _),
    fun x => τ.liftNormal_commutes E x⟩
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
variable [IsGalois K E]

def Inertia (P : Ideal (integralClosure R E)) (g : E ≃ₐ[K] E) : Prop :=
  ∀ a : integralClosure R E, integralEmbedding R g.toAlgHom a - a ∈ P

theorem inertia_transitive {P : Ideal (integralClosure R E)} (hP : P.IsPrime)
    (σ τ : L →ₐ[K] E)
    (he : (Ideal.Quotient.mk P).comp (integralEmbedding R σ) =
          (Ideal.Quotient.mk P).comp (integralEmbedding R τ)) :
    ∃ g : E ≃ₐ[K] E, Inertia P g ∧ ∀ a, g (σ a) = τ a := by
  let H := σ.fieldRange.fixingSubgroup
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed σ.fieldRange).isCompact
  obtain ⟨g,hg⟩ := extend_hom σ τ
  let r := Ideal.Quotient.mk P
  let s := r.comp (integralEmbedding R g.toAlgHom)
  have h : Orbit.Agree (integralAction R H) s r := by
    intro a ha
    have ha' : (a : E) ∈ σ.fieldRange := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup σ.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun u hu =>
        congrArg Subtype.val (ha ⟨u,hu⟩)
    obtain ⟨b,hb⟩ := AlgHom.mem_fieldRange.mp ha'
    have hi : IsIntegral R b := by
      apply (isIntegral_algHom_iff (σ.restrictScalars R) σ.injective).mp
      change IsIntegral R (σ b)
      rw [hb]
      exact a.2
    let b' : integralClosure R L := ⟨b,hi⟩
    have hσ : integralEmbedding R σ b' = a := Subtype.ext hb
    have hτ : integralEmbedding R τ b' = integralEmbedding R g.toAlgHom a := by
      apply Subtype.ext
      change τ b = g a
      rw [← hb, hg]
    have h' : r (integralEmbedding R σ b') = r (integralEmbedding R τ b') :=
      DFunLike.congr_fun he b'
    rw [hσ,hτ] at h'
    exact h'.symm
  obtain ⟨u,hu⟩ := h.global (integral_orbit H)
    (fun a => integral_closed H (fun z => s z = r a) a)
  refine ⟨g * u.val, fun a => Ideal.Quotient.eq.mp (hu a), fun a => ?_⟩
  have hu' : u.val (σ a) = σ a :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp u.prop _ (AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩)
  rw [AlgEquiv.mul_apply, hu', hg]

theorem separated_iff {P : Ideal (integralClosure R E)} (hP : P.IsPrime) :
    Separated R K L P ↔
      ∀ g : E ≃ₐ[K] E, Inertia P g → ∀ (σ : L →ₐ[K] E) a, g (σ a) = σ a := by
  constructor
  · intro hs g hg σ
    have he : g.toAlgHom.comp σ = σ := hs (a₁ := g.toAlgHom.comp σ) (a₂ := σ)
      (RingHom.ext fun a => Ideal.Quotient.eq.mpr (hg (integralEmbedding R σ a)))
    exact fun a => DFunLike.congr_fun he a
  · intro hs σ τ h
    obtain ⟨g,hg,hσ⟩ := inertia_transitive hP σ τ h
    exact AlgHom.ext fun a => (hs g hg σ a).symm.trans (hσ a)
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.separated_iff

end


-- PencilGenericModel
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {K E : Type u} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {X : Type u} [MulAction (E ≃ₐ[K] E) X]

/-- The elementary open-stabilizer condition for a discrete set of sheets. -/
def DiscreteAction (K E X : Type u) [Field K] [Field E] [Algebra K E]
    [MulAction (E ≃ₐ[K] E) X] : Prop :=
  ∀ x : X, IsOpen (MulAction.stabilizer (E ≃ₐ[K] E) x : Set (E ≃ₐ[K] E))

namespace DiscreteAction

variable (h : DiscreteAction K E X)

def field (K E : Type u) [Field K] [Field E] [Algebra K E]
    [MulAction (E ≃ₐ[K] E) X] (x : X) : IntermediateField K E :=
  IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[K] E) x)

include h in
theorem fixing (x : X) :
    (field K E x).fixingSubgroup = MulAction.stabilizer (E ≃ₐ[K] E) x := by
  let U : OpenSubgroup (E ≃ₐ[K] E) := ⟨_,h x⟩
  let V : ClosedSubgroup (E ≃ₐ[K] E) := ⟨U.toSubgroup,U.isClosed⟩
  exact InfiniteGalois.fixingSubgroup_fixedField V

include h in
theorem finite (x : X) : FiniteDimensional K (field K E x) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [h.fixing]
  exact h x

include h in
theorem move_iff (x : X) (g k : E ≃ₐ[K] E) :
    g • x = k • x ↔ ∀ a : field K E x, g a = k a := by
  have h1 : g • x = k • x ↔ k⁻¹ * g ∈ MulAction.stabilizer (E ≃ₐ[K] E) x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  rw [h1, ← h.fixing, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h a
    have ha := h a a.2
    rw [AlgEquiv.mul_apply] at ha
    exact (k.apply_symm_apply (g a)).symm.trans (congrArg k ha)
  · intro h a ha
    rw [AlgEquiv.mul_apply, show g a = k a from h ⟨a,ha⟩]
    exact k.symm_apply_apply a

def lift {x : X} (σ : field K E x →ₐ[K] E) : E ≃ₐ[K] E :=
  (extend_hom (field K E x).val σ).choose

theorem lift_apply {x : X} (σ : field K E x →ₐ[K] E) (a : field K E x) :
    lift σ a = σ a := (extend_hom (field K E x).val σ).choose_spec a

include h in
theorem point_inj {x : X} (σ τ : field K E x →ₐ[K] E)
    (he : lift σ • x = lift τ • x) : σ = τ := by
  apply AlgHom.ext
  intro a
  rw [← lift_apply, ← lift_apply]
  exact (h.move_iff x _ _).mp he a

include h in
theorem point_equivariant {x : X} (σ : field K E x →ₐ[K] E) (g : E ≃ₐ[K] E) :
    lift (g.toAlgHom.comp σ) • x = g • (lift σ • x) := by
  rw [← mul_smul, h.move_iff]
  intro a
  rw [lift_apply, AlgEquiv.mul_apply, lift_apply]
  rfl
end DiscreteAction
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {K E : Type u} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {X : Type u} [MulAction (E ≃ₐ[K] E) X]

namespace DiscreteAction

variable (h : DiscreteAction K E X)

def orbitEquiv (h : DiscreteAction K E X) (x : X) :
    (field K E x →ₐ[K] E) ≃ MulAction.orbit (E ≃ₐ[K] E) x :=
  Equiv.ofBijective (fun σ => ⟨lift σ • x, MulAction.mem_orbit_iff.mpr ⟨_,rfl⟩⟩) (by
    constructor
    · exact fun σ τ he => h.point_inj σ τ (congrArg Subtype.val he)
    · rintro ⟨y,hy⟩
      obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
      refine ⟨g.toAlgHom.comp (field K E x).val, Subtype.ext ?_⟩
      apply (h.move_iff x _ _).mpr
      intro a
      exact lift_apply _ a)

abbrev Orbits (K E X : Type u) [Field K] [Field E] [Algebra K E]
    [MulAction (E ≃ₐ[K] E) X] := MulAction.orbitRel.Quotient (E ≃ₐ[K] E) X

abbrev component (i : Orbits K E X) : IntermediateField K E := field K E i.out

abbrev Branch (K E X : Type u) [Field K] [Field E] [Algebra K E]
    [MulAction (E ≃ₐ[K] E) X] := Σ i : Orbits K E X, component i →ₐ[K] E

def sheets (h : DiscreteAction K E X) : Branch K E X ≃ X :=
  (Equiv.sigmaCongrRight (fun i : Orbits K E X => h.orbitEquiv i.out)).trans
    (MulAction.selfEquivSigmaOrbits (E ≃ₐ[K] E) X).symm

theorem sheets_apply (i : Orbits K E X) (σ : component i →ₐ[K] E) :
    h.sheets ⟨i,σ⟩ = lift σ • i.out := rfl

theorem sheets_act (i : Orbits K E X) (σ : component i →ₐ[K] E) (g : E ≃ₐ[K] E) :
    h.sheets ⟨i,g.toAlgHom.comp σ⟩ = g • h.sheets ⟨i,σ⟩ :=
  h.point_equivariant _ _
end DiscreteAction
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {K E : Type u} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {X : Type u} [MulAction (E ≃ₐ[K] E) X]

theorem projective_product (R : Type u) [CommRing R]
    {J : Type u} [Finite J] (D : J → Type u)
    [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)] [∀ j, Module.Projective R (D j)] :
    Module.Projective R (∀ j, D j) := by
  letI := Fintype.ofFinite J
  apply Module.Projective.of_lifting_property
  intro M N _ _ _ _ f g hf
  choose h hh using fun j =>
    Module.projective_lifting_property f (g.comp (LinearMap.single R D j)) hf
  refine ⟨∑ j, (h j).comp (LinearMap.proj j), LinearMap.ext fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
  calc
    _ = ∑ j, g (LinearMap.single R D j (x j)) :=
      Finset.sum_congr rfl (fun j _ => DFunLike.congr_fun (hh j) (x j))
    _ = _ := by
      rw [← map_sum]
      apply congrArg g
      funext j
      rw [Finset.sum_apply, Fintype.sum_eq_single j]
      · simp
      · intro k hk
        simp [Ne.symm hk]

theorem etale_product (R : Type u) [CommRing R] [IsNoetherianRing R]
    {J : Type u} [Finite J] (D : J → Type u) [∀ j, CommRing (D j)] [∀ j, Algebra R (D j)]
    [∀ j, Module.Finite R (D j)] [∀ j, Module.Projective R (D j)] [∀ j, Algebra.Etale R (D j)] :
    Module.Finite R (∀ j, D j) ∧ Module.Flat R (∀ j, D j) ∧ Algebra.Etale R (∀ j, D j) := by
  haveI := projective_product R D
  exact ⟨inferInstance,inferInstance,⟨inferInstance,
    Algebra.FinitePresentation.of_finiteType.mp (Module.Finite.finiteType _)⟩⟩
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {K E : Type u} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {X : Type u} [MulAction (E ≃ₐ[K] E) X]
open Polynomial DiscreteAction
variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
    {O : Type u} [CommRing O] [IsDomain O] [IsDedekindDomain O]

/-- The inertia condition involves only primes lying over characteristic zero
and the generic points of the residue lines. -/
def UnramifiedAction (f : O[X] →+* R) (K E X : Type u) [Field K] [Field E]
    [Algebra K E] [Algebra R K] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E] [IsGalois K E] [MulAction (E ≃ₐ[K] E) X] : Prop :=
  ∀ (P : Ideal (integralClosure R E)), P.IsPrime →
    CodimensionTest ((algebraMap R (integralClosure R E)).comp f) P →
      ∀ g : E ≃ₐ[K] E, Inertia P g → ∀ x : X, g • x = x

namespace DiscreteAction

abbrev model (R K E X : Type u) [CommRing R] [Field K] [Field E] [Algebra R K]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [MulAction (E ≃ₐ[K] E) X] :=
  ∀ i : Orbits K E X, integralClosure R (component i)

variable (h : DiscreteAction K E X)

include h in
theorem branch_test {f : O[X] →+* R} (hu : UnramifiedAction f K E X)
    (i : Orbits K E X) : UnramifiedTest f K (component i) E := by
  haveI : FiniteDimensional K (component i) := h.finite i.out
  intro P hP hp
  apply (separated_iff hP).mpr
  intro g hg σ a
  have he : g.toAlgHom.comp σ = σ := by
    apply h.point_inj
    rw [h.point_equivariant]
    exact hu P hP hp g hg _
  exact DFunLike.congr_fun he a

include h in
theorem finite_etale [Finite X] [Algebra O[X] R] {d : O[X]} [IsLocalization.Away d R]
    (hd : d ≠ 0) (hu : UnramifiedAction (algebraMap O[X] R) K E X) :
    Module.Finite R (model R K E X) ∧ Module.Flat R (model R K E X) ∧
      Algebra.Etale R (model R K E X) := by
  haveI := IsLocalization.isNoetherianRing (Submonoid.powers d) R inferInstance
  let D (i : Orbits K E X) : Type u := integralClosure R (component i)
  have e (i : Orbits K E X) :
      Module.Finite R (D i) ∧ Module.Projective R (D i) ∧ Algebra.Etale R (D i) := by
    haveI : FiniteDimensional K (component i) := h.finite i.out
    exact (h.branch_test hu i).purity hd (D i)
  haveI : ∀ i, Module.Finite R (D i) := fun i => (e i).1
  haveI : ∀ i, Module.Projective R (D i) := fun i => (e i).2.1
  haveI : ∀ i, Algebra.Etale R (D i) := fun i => (e i).2.2
  exact etale_product (J := Orbits K E X) R D
end DiscreteAction
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.DiscreteAction.finite_etale

end


-- PencilModelFibre
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [IsDomain B]
    {J : Type u} [Finite J] {D : J → Type u} [∀ j, CommRing (D j)] [∀ j, Algebra R (D j)]

def productCharacter (f : Σ j, D j →ₐ[R] B) : (∀ j, D j) →ₐ[R] B :=
  f.snd.comp (Pi.evalAlgHom R D f.fst)

theorem productCharacter_apply (j : J) (f : D j →ₐ[R] B) (x : ∀ j, D j) :
    productCharacter (D := D) ⟨j,f⟩ x = f (x j) := rfl

def productCharacters (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [IsDomain B]
    {J : Type u} [Finite J] (D : J → Type u) [∀ j, CommRing (D j)] [∀ j, Algebra R (D j)] :
    (Σ j, D j →ₐ[R] B) ≃ ((∀ j, D j) →ₐ[R] B) :=
  Equiv.ofBijective productCharacter (by
    letI := Fintype.ofFinite J
    constructor
    · rintro ⟨i,f⟩ ⟨j,g⟩ h
      have he (x : ∀ j, D j) : f (x i) = g (x j) := DFunLike.congr_fun h x
      have hij : j = i := by
        by_contra hne
        have hc := he (Pi.single i 1)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, map_one, map_zero] at hc
        exact one_ne_zero hc
      subst j
      have hfg : f = g := by
        ext x
        simpa using he (Pi.single i x)
      rw [hfg]
    · intro f
      have he : ∑ j, f (Pi.single j 1) = 1 := by
        rw [← map_sum, ← map_one f]
        apply congrArg f
        funext j
        rw [Finset.sum_apply, Fintype.sum_eq_single j]
        · simp
        · exact fun k hk => Pi.single_eq_of_ne hk.symm _
      obtain ⟨j,hj⟩ : ∃ j, f (Pi.single j 1) ≠ 0 := by
        by_contra! hc
        simp only [hc, Finset.sum_const_zero] at he
        exact zero_ne_one he
      have h1 : f (Pi.single j 1) = 1 := by
        apply mul_left_cancel₀ hj
        rw [← map_mul, ← Pi.single_mul, mul_one, mul_one]
      let g := f.toLinearMap.comp (LinearMap.single R D j)
      have hmul (x y : D j) : g (x*y) = g x * g y := by
        change f (Pi.single j (x*y)) = f (Pi.single j x) * f (Pi.single j y)
        rw [Pi.single_mul, map_mul]
      refine ⟨⟨j,AlgHom.ofLinearMap g h1 hmul⟩,AlgHom.ext fun x => ?_⟩
      change f (Pi.single j (x j)) = f x
      have h' := Pi.single_mul_left (f := x) (i := j) 1
      rw [one_mul] at h'
      rw [h', map_mul, h1, one_mul])
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
variable [IsGalois K E]

open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] [Algebra R A] [Algebra A L] [IsScalarTower R A L]
    [IsIntegralClosure A R L]

def integralCharacter (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra R K] [Algebra A L] [Algebra R L] [Algebra R E] [IsScalarTower R A L]
    [IsScalarTower R K L] [IsScalarTower R K E] (σ : L →ₐ[K] E) : A →ₐ[R] E :=
  (σ.restrictScalars R).comp (IsScalarTower.toAlgHom R A L)

def integralCharacters : (L →ₐ[K] E) ≃ (A →ₐ[R] E) := by
  haveI := IsIntegralClosure.isLocalization R K L A
  let M := Algebra.algebraMapSubmonoid A R⁰
  refine Equiv.ofBijective (integralCharacter R A) ⟨?_,?_⟩
  · intro f g he
    have h : f.toRingHom = g.toRingHom :=
      IsLocalization.ringHom_ext M (RingHom.ext fun a => DFunLike.congr_fun he a)
    exact AlgHom.ext fun a => DFunLike.congr_fun h a
  · intro f
    have hu : ∀ m : M, IsUnit (f.toRingHom m) := by
      rintro ⟨_,r,hr,rfl⟩
      change IsUnit (f (algebraMap R A r))
      rw [f.commutes, IsScalarTower.algebraMap_apply R K E]
      exact (IsLocalization.map_units K (⟨r,hr⟩ : R⁰)).map (algebraMap K E)
    let g : L →+* E := IsLocalization.lift hu
    have hg (a : A) : g (algebraMap A L a) = f a := IsLocalization.lift_eq hu a
    have he : g.comp (algebraMap K L) = algebraMap K E := by
      apply IsFractionRing.ringHom_ext (A := R)
      intro r
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R A L, hg, f.commutes, ← IsScalarTower.algebraMap_apply]
    let σ : L →ₐ[K] E := { g with commutes' := fun k => DFunLike.congr_fun he k }
    exact ⟨σ, AlgHom.ext hg⟩
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
namespace Purity
variable {K E : Type u} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {X : Type u} [MulAction (E ≃ₐ[K] E) X]
open Polynomial DiscreteAction
variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
    {O : Type u} [CommRing O] [IsDomain O] [IsDedekindDomain O]

namespace DiscreteAction
variable [Finite X] (h : DiscreteAction K E X)

abbrev factor (R : Type u) [CommRing R] [Algebra R K] [Algebra R E]
    [IsScalarTower R K E] (i : Orbits K E X) := integralClosure R (component i)

def characters (h : DiscreteAction K E X) :
    Branch K E X ≃ (model R K E X →ₐ[R] E) := by
  haveI : ∀ i : Orbits K E X, FiniteDimensional K (component i) := fun i => h.finite i.out
  exact (Equiv.sigmaCongrRight fun i : Orbits K E X =>
    integralCharacters (A := factor R i) (K := K) (L := component i) (E := E)).trans
      (productCharacters R E (fun i : Orbits K E X => factor R i))

theorem characters_apply (i : Orbits K E X) (σ : component i →ₐ[K] E)
    (x : model R K E X) : h.characters ⟨i,σ⟩ x = σ (x i) := rfl

def generic (h : DiscreteAction K E X) : X ≃ (model R K E X →ₐ[R] E) :=
  h.sheets.symm.trans h.characters

theorem generic_sheets (i : Orbits K E X) (σ : component i →ₐ[K] E)
    (x : model R K E X) : h.generic (h.sheets ⟨i,σ⟩) x = σ (x i) := by
  rw [generic, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem generic_act (g : E ≃ₐ[K] E) (a : X) (x : model R K E X) :
    h.generic (g • a) x = g (h.generic a x) := by
  obtain ⟨⟨i,σ⟩,rfl⟩ := h.sheets.surjective a
  rw [← h.sheets_act, h.generic_sheets, h.generic_sheets]
  rfl
end DiscreteAction
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.DiscreteAction.generic_act

end


-- PencilModelCriterion
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

def readTensor : (V →ₐ[R] E) ≃ (S ⊗[R] V →ₐ[S] E) where
  toFun f := Algebra.TensorProduct.lift (Algebra.ofId S E) f (fun _ _ => Commute.all _ _)
  invFun f := (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
  left_inv f := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.lift (Algebra.ofId S E) f (fun _ _ => Commute.all _ _)
      (1 ⊗ₜ[R] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  right_inv f := by
    apply Algebra.TensorProduct.ext'
    intro a x
    rw [Algebra.TensorProduct.lift_tmul]
    change algebraMap S E a * f (1 ⊗ₜ[R] x) = _
    rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem readTensor_apply (f : V →ₐ[R] E) (s : S) (a : V) :
    readTensor f (s ⊗ₜ[R] a) = algebraMap S E s * f a :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _

theorem readTensor_natural (f h : V →ₐ[R] E) (g : E ≃ₐ[S] E)
    (he : ∀ a, h a = g (f a)) (x : S ⊗[R] V) :
    readTensor h x = g (readTensor f x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a b => rw [readTensor_apply, readTensor_apply, he, map_mul, g.commutes]

theorem Fractional.isFraction [IsDomain R] (h : Fractional (algebraMap R K))
    (hinj : Injective (algebraMap R K)) : IsFractionRing R K := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero s.prop))
  · intro x
    obtain ⟨a,b,hb,he⟩ := h x
    have hb' : b ≠ 0 := (map_ne_zero_iff _ hinj).mp hb.ne_zero
    exact ⟨⟨a,b,mem_nonZeroDivisors_of_ne_zero hb'⟩,he⟩
  · intro x y he
    exact ⟨1,by rw [hinj he]⟩

theorem Fractional.descend [IsDomain R] [IsDomain S] [IsFractionRing S K]
    (h : Fractional (algebraMap R S)) (hinj : Injective (algebraMap R S)) : IsFractionRing R K := by
  apply Fractional.isFraction
  · rw [IsScalarTower.algebraMap_eq R S K]
    exact (Fractional.localization S⁰).comp h
  · rw [IsScalarTower.algebraMap_eq R S K]
    exact (IsFractionRing.injective S K).comp hinj
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

open Polynomial

variable {X O : Type u} [CommRing O]

def linearInertia (P : Ideal (integralClosure R E)) (g : E ≃ₐ[S] E) : Prop :=
  ∀ a : integralClosure R E,
    (⟨g a, (isIntegral_algHom_iff (g.restrictScalars R).toAlgHom g.injective).mpr a.2⟩ :
      integralClosure R E) - a ∈ P

structure Test (f : O[X] →+* R) (ρ : (E ≃ₐ[S] E) →* Equiv.Perm X) : Prop where
  finite : ∀ x : X, ∃ T : Finset E, ∀ g : E ≃ₐ[S] E, (∀ a ∈ T, g a = a) → ρ g x = x
  inertia : ∀ P : Ideal (integralClosure R E), P.IsPrime →
    CodimensionTest ((algebraMap R (integralClosure R E)).comp f) P →
      ∀ g : E ≃ₐ[S] E, linearInertia P g → ∀ x, ρ g x = x

structure IntegralModel (R : Type u) [CommRing R] [Algebra R S]
    (ρ : (E ≃ₐ[S] E) →* Equiv.Perm X) where
  A : Type u
  [ring : CommRing A]
  [algebra : Algebra R A]
  [finite : Module.Finite R A]
  [flat : Module.Flat R A]
  [etale : Algebra.Etale R A]
  η : X ≃ (S ⊗[R] A →ₐ[S] E)
  equivariant : ∀ g x a, η (ρ g x) a = g (η x a)

attribute [instance] IntegralModel.ring IntegralModel.algebra IntegralModel.finite
  IntegralModel.flat IntegralModel.etale

variable [IsDomain R] [IsDomain S] [IsFractionRing R K] [IsFractionRing S K]
    [Algebra K E] [IsScalarTower R K E] [IsScalarTower S K E]
    [IsAlgClosed E] [IsGalois K E] [Finite X] [IsDomain O] [IsDedekindDomain O]

include K in
theorem Test.realize [Algebra O[X] R] {d : O[X]} [IsLocalization.Away d R]
    (hd : d ≠ 0) {ρ : (E ≃ₐ[S] E) →* Equiv.Perm X}
    (h : Test (algebraMap O[X] R) ρ) : Nonempty (IntegralModel R ρ) := by
  let π : (E ≃ₐ[K] E) →* (E ≃ₐ[S] E) :=
    ⟨⟨fun g => g.restrictScalars S,rfl⟩,fun _ _ => rfl⟩
  letI := MulAction.compHom X (ρ.comp π)
  have H : DiscreteAction K E X := by
    intro x
    obtain ⟨T,hT⟩ := h.finite x
    let F := IntermediateField.adjoin K (T : Set E)
    haveI : FiniteDimensional K F :=
      IntermediateField.finiteDimensional_adjoin (fun a _ => Algebra.IsIntegral.isIntegral a)
    apply Subgroup.isOpen_mono _ F.fixingSubgroup_isOpen
    intro g hg
    exact hT (π g) fun a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg a
      (IntermediateField.subset_adjoin K _ ha)
  have HU : UnramifiedAction (algebraMap O[X] R) K E X := by
    intro P hP hp g hg x
    exact h.inertia P hP hp (π g) hg x
  obtain ⟨hfin,hflat,het⟩ := H.finite_etale hd HU
  refine ⟨⟨DiscreteAction.model R K E X,H.generic.trans readTensor,?_⟩⟩
  intro g x a
  apply readTensor_natural
  have hc : g.toRingEquiv.toRingHom.comp (algebraMap K E) = algebraMap K E := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro s
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply S K E]
    exact g.commutes s
  let u : E ≃ₐ[K] E := { g.toRingEquiv with commutes' := DFunLike.congr_fun hc }
  exact fun b => H.generic_act u x b
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

/-- Two characters of a finite unramified algebra into a domain cannot
coalesce after any specialization. -/
theorem unramified_ext [Module.Finite R V] [Algebra.FormallyUnramified R V]
    [IsDomain S] (P : Ideal S) (hP : P ≠ ⊤) {f g : V →ₐ[R] S}
    (he : ∀ x : V, f x - g x ∈ P) : f = g := by
  obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let Δ (i : Fin n) := f (b i) - g (b i)
  let I := Ideal.span (Set.range Δ)
  have hI : I ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he _
  let q := Ideal.Quotient.mkₐ R (I^2)
  let J := I.map q
  have hJ : J ^ 2 = ⊥ := by
    rw [show J = I.map q from rfl, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hfg : q.comp f = q.comp g := by
    apply Algebra.FormallyUnramified.iff_comp_injective.mp
      (inferInstance : Algebra.FormallyUnramified R V) J hJ
    apply LinearMap.ext_on_range hb
    intro i
    apply Ideal.Quotient.eq.mpr
    change q (f (b i)) - q (g (b i)) ∈ J
    rw [← map_sub]
    exact Ideal.mem_map_of_mem q (Ideal.subset_span (Set.mem_range_self i))
  have hI2 : I ≤ I • I := by
    change I ≤ I * I
    rw [← pow_two]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hfg (b i))
  obtain ⟨r,hr,hr'⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I I
    (fg_span (Set.finite_range Δ)) hI2
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0,zero_sub] at hr
    exact hP ((Ideal.eq_top_iff_one P).mpr (neg_mem_iff.mp (hI hr)))
  apply LinearMap.ext_on_range hb
  intro i
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (hr' (Δ i) (Ideal.subset_span (Set.mem_range_self i)))).resolve_left hr0
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

open Polynomial

variable {X O : Type u} [CommRing O] {ρ : (E ≃ₐ[S] E) →* Equiv.Perm X}

def IntegralModel.characters (D : IntegralModel R ρ) : X ≃ (D.A →ₐ[R] E) :=
  D.η.trans readTensor.symm

theorem IntegralModel.characters_act (D : IntegralModel R ρ)
    (g : E ≃ₐ[S] E) (x : X) (a : D.A) : D.characters (ρ g x) a = g (D.characters x a) :=
  D.equivariant g x (1 ⊗ₜ[R] a)

theorem IntegralModel.finite_action (D : IntegralModel R ρ) (x : X) :
    ∃ T : Finset E, ∀ g : E ≃ₐ[S] E, (∀ a ∈ T, g a = a) → ρ g x = x := by
  obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R := R) (M := D.A)
  refine ⟨Finset.univ.image (fun i => D.characters x (b i)),fun g hg => D.characters.injective ?_⟩
  apply LinearMap.ext_on_range hb
  intro i
  rw [D.characters_act]
  exact hg _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem IntegralModel.no_inertia (D : IntegralModel R ρ)
    (P : Ideal (integralClosure R E)) (hp : P ≠ ⊤)
    (g : E ≃ₐ[S] E) (hg : linearInertia P g) (x : X) : ρ g x = x := by
  let F (y : X) := (D.characters y).codRestrict (integralClosure R E)
    (fun a => (IsIntegral.of_finite R a).map (D.characters y))
  have e : F (ρ g x) = F x := by
    apply unramified_ext P hp
    intro a
    have eq : F (ρ g x) a =
        (⟨g (D.characters x a), by rw [← D.characters_act]; exact (F _ a).2⟩ :
          integralClosure R E) := Subtype.ext (D.characters_act g x a)
    rw [eq]
    exact hg (F x a)
  exact D.characters.injective (AlgHom.ext fun a => congrArg Subtype.val (DFunLike.congr_fun e a))

theorem IntegralModel.test (D : IntegralModel R ρ) (f : O[X] →+* R) : Test f ρ :=
  ⟨D.finite_action,fun P hp _ => D.no_inertia P hp.ne_top⟩
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Test.realize
#print axioms BUFM.PoleProof.Purity.IntegralModel.test

end


-- PencilVerticalCriterion
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

variable (M : Submonoid R) [IsLocalization M S]

/-- Extend a prime ideal of the absolute integral closure across inversion
of a set of constants. We only need that the ideal remains proper. -/
def clearIdeal (P : Ideal (integralClosure R E)) :
    Ideal (integralClosure S E) where
  carrier := {x | ∃ m : M, ∃ a : integralClosure R E, a ∈ P ∧
    (a : E) = algebraMap R E m * x}
  zero_mem' := ⟨1,0,zero_mem P,by simp⟩
  add_mem' := by
    rintro x y ⟨m,a,ha,hea⟩ ⟨n,b,hb,heb⟩
    refine ⟨m*n, algebraMap R (integralClosure R E) n * a +
      algebraMap R (integralClosure R E) m * b,
      P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb), ?_⟩
    change algebraMap R E n * (a : E) + algebraMap R E m * (b : E) =
      algebraMap R E (m.val * n.val) * ((x : E) + y)
    rw [hea,heb,map_mul]
    ring
  smul_mem' := by
    rintro x y ⟨m,a,ha,hea⟩
    obtain ⟨n,hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (x : E)
      (show IsIntegral S (x : E) from x.2)
    let b : integralClosure R E := ⟨n • (x : E), hn⟩
    refine ⟨n*m,b*a,P.mul_mem_left _ ha,?_⟩
    change n • (x : E) * (a : E) =
      algebraMap R E (n.val * m.val) * ((x : E) * y)
    rw [Submonoid.smul_def, Algebra.smul_def, hea,map_mul]
    ring

theorem clearIdeal_proper {P : Ideal (integralClosure R E)}
    (hp : ∀ m : M, algebraMap R (integralClosure R E) m ∉ P) :
    clearIdeal (S := S) M P ≠ ⊤ := by
  intro h
  obtain ⟨m,a,ha,he⟩ := (Ideal.eq_top_iff_one _).mp h
  rw [OneMemClass.coe_one,mul_one] at he
  have he' : a = algebraMap R (integralClosure R E) m := Subtype.ext he
  exact hp m (he' ▸ ha)

theorem horizontal_character {A : Type u} [CommRing A] [Algebra S A]
    [Module.Finite S A] [Algebra.FormallyUnramified S A]
    (f : A →ₐ[S] E) {P : Ideal (integralClosure R E)}
    (hp : ∀ m : M, algebraMap R (integralClosure R E) m ∉ P)
    (g : E ≃ₐ[S] E) (hg : linearInertia P g) (a : A) : g (f a) = f a := by
  let F (t : A →ₐ[S] E) := t.codRestrict (integralClosure S E)
    (fun a => (IsIntegral.of_finite S a).map t)
  have he : F (g.toAlgHom.comp f) = F f := by
    apply unramified_ext _ (clearIdeal_proper M hp)
    intro x
    obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (f x)
      ((IsIntegral.of_finite S x).map f)
    let b : integralClosure R E := ⟨m • f x,hm⟩
    refine ⟨m,_,hg b,?_⟩
    change g (m • f x) - m • f x = algebraMap R E m * (g (f x) - f x)
    rw [Submonoid.smul_def, Algebra.smul_def, map_mul, mul_sub]
    exact congrArg (fun b => b * g (f x) - algebraMap R E m * f x) ((g.restrictScalars R).commutes _)
  exact congrArg Subtype.val (DFunLike.congr_fun he a)
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

theorem Fractional.injective {A : Type u} [CommRing A] {j : A →+* R}
    (hj : Fractional j) {g : R →+* S} (h : Injective (g.comp j)) : Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain ⟨a,b,hb,ha⟩ := hj x
  have he : a = 0 := by
    apply h
    rw [RingHom.comp_apply, ← ha, map_mul, hx, zero_mul, map_zero]
  apply hb.mul_right_cancel
  rw [ha,he,map_zero,zero_mul]

theorem localization_square {A D : Type u} [CommRing A] [CommRing D] [Algebra A R]
    [Algebra A D] [Algebra D S] (M : Submonoid A) (d : A)
    [IsLocalization.Away d R] [IsLocalization M D]
    [IsLocalization.Away (algebraMap A D d) S]
    (hi : Injective (algebraMap A D)) (hj : Injective (algebraMap D S))
    (he : ∀ a, algebraMap R S (algebraMap A R a) = algebraMap D S (algebraMap A D a)) :
    Injective (algebraMap R S) ∧ IsLocalization (M.map (algebraMap A R)) S := by
  have h : Injective (algebraMap R S) := by
    apply (Fractional.localization (B := R) (Submonoid.powers d)).injective
    rw [show (algebraMap R S).comp (algebraMap A R) =
      (algebraMap D S).comp (algebraMap A D) from RingHom.ext he]
    exact hj.comp hi
  refine ⟨h, ⟨?_, ?_, fun {_ _} h' => ⟨1,by rw [h h']⟩⟩⟩
  · rintro ⟨_,m,hm,rfl⟩
    dsimp only
    rw [he]
    exact (IsLocalization.map_units D (⟨m,hm⟩ : M)).map _
  · intro x
    obtain ⟨⟨y,_,n,rfl⟩,hy⟩ := IsLocalization.surj
      (Submonoid.powers (algebraMap A D d)) x
    obtain ⟨⟨a,m⟩,ha⟩ := IsLocalization.surj M y
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ((IsLocalization.Away.algebraMap_isUnit
      (S := R) d).pow n)
    refine ⟨⟨algebraMap A R a * b,algebraMap A R m, m,m.2,rfl⟩,?_⟩
    dsimp only at hy ha ⊢
    rw [he, map_mul, he, ← ha, map_mul]
    have hb' : algebraMap D S (algebraMap A D d ^ n) * algebraMap R S b = 1 := by
      rw [← map_pow, ← he, ← map_mul, map_pow (algebraMap A R), hb, map_one]
    rw [← hy]
    calc
      _ = x * algebraMap D S (algebraMap A D m) *
          (algebraMap D S (algebraMap A D d ^ n) * algebraMap R S b) := by rw [hb',mul_one]
      _ = _ := by ring
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

open Polynomial
variable {X O : Type u} [CommRing O] [IsDomain O]

/-- On a finite étale generic cover, horizontal inertia is automatic. -/
theorem Test.of_character (f : O[X] →+* R)
    [IsLocalization ((O⁰.map C).map f) S]
    {A : Type u} [CommRing A] [Algebra S A] [Module.Finite S A] [Algebra.Etale S A]
    {ρ : (E ≃ₐ[S] E) →* Equiv.Perm X} (e : X ≃ (A →ₐ[S] E))
    (he : ∀ g x a, e (ρ g x) a = g (e x a))
    (hv : ∀ P : Ideal (integralClosure R E), P.IsPrime →
      (∃ v : Ideal O, v.IsMaximal ∧
       ∀ q, algebraMap R (integralClosure R E) (f q) ∈ P ↔ q.map (Ideal.Quotient.mk v) = 0) →
      ∀ g : E ≃ₐ[S] E, linearInertia P g → ∀ x, ρ g x = x) : Test f ρ := by
  constructor
  · intro x
    obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R := S) (M := A)
    refine ⟨Finset.univ.image (fun i => e x (b i)),fun g hg => e.injective ?_⟩
    apply LinearMap.ext_on_range hb
    intro i
    rw [he]
    exact hg _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro P hP hp
    rcases hp with hp | hp
    · intro g hg x
      apply e.injective
      apply AlgHom.ext
      intro a
      rw [he]
      apply horizontal_character ((O⁰.map C).map f) _ _ g hg
      rintro ⟨_,_,⟨c,hc,rfl⟩,rfl⟩
      exact hp c (nonZeroDivisors.ne_zero hc)
    · exact hv P hP hp
end Purity
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Module Submodule
open scoped TensorProduct nonZeroDivisors
namespace Purity
variable {R S V : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing V] [Algebra R V]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R E] [Algebra S E] [IsScalarTower R S E]

open Polynomial

variable {A O : Type u} [CommRing A] [Algebra S A] [CommRing O] [IsDomain O]

def postcompose (A : Type u) [CommRing A] [Algebra S A] :
    (E ≃ₐ[S] E) →* Equiv.Perm (A →ₐ[S] E) where
  toFun g := (AlgEquiv.refl : A ≃ₐ[S] A).arrowCongr g
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem postcompose_apply (g : E ≃ₐ[S] E) (χ : A →ₐ[S] E) (a : A) :
    postcompose A g χ a = g (χ a) := rfl

def GoodReduction (f : O[X] →+* R) (A E : Type u) [CommRing A] [Algebra S A]
    [Field E] [Algebra R E] [Algebra S E] [IsScalarTower R S E] : Prop :=
  ∀ P : Ideal (integralClosure R E), P.IsPrime →
    (∃ v : Ideal O, v.IsMaximal ∧
      ∀ q, algebraMap R (integralClosure R E) (f q) ∈ P ↔ q.map (Ideal.Quotient.mk v) = 0) →
    ∀ g : E ≃ₐ[S] E, linearInertia P g → ∀ (χ : A →ₐ[S] E) a, g (χ a) = χ a

theorem good_iff [Module.Finite S A] [Algebra.Etale S A]
    (f : O[X] →+* R) [IsLocalization ((O⁰.map C).map f) S] :
    GoodReduction (S := S) f A E ↔ Test f (postcompose (S := S) (E := E) A) := by
  constructor
  · intro h
    apply Test.of_character f (Equiv.refl _) (fun _ _ _ => rfl)
    exact fun P hp hv g hg χ => AlgHom.ext (h P hp hv g hg χ)
  · intro h P hp hv g hg χ a
    exact DFunLike.congr_fun (h.inertia P hp (Or.inr hv) g hg χ) a
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.good_iff
#print axioms BUFM.PoleProof.Purity.localization_square

end


-- PencilTaylorRing
section





set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}

section Fraction
open TrivSqZeroExt
variable {A : Type u} [CommRing A] [IsDomain A] [Algebra A F] [IsFractionRing A F]

theorem extend_diff (d : A →+ A) (hd : ∀ a b, d (a*b) = d a*b + a*d b) :
    ∃ D : F →+ F, (∀ a b, D (a*b) = D a*b + a*D b) ∧
      ∀ a, D (algebraMap A F a) = algebraMap A F (d a) := by
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    rw [one_mul, one_mul, mul_one] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  let g : A →+* TrivSqZeroExt F F :=
    { toFun a := ⟨algebraMap A F a, algebraMap A F (d a)⟩
      map_one' := TrivSqZeroExt.ext (map_one _) (by
        change algebraMap A F (d 1) = 0
        rw [hd1, map_zero])
      map_zero' := TrivSqZeroExt.ext (map_zero _) (by
        change algebraMap A F (d 0) = 0
        rw [map_zero,map_zero])
      map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (by
        change algebraMap A F (d (a + b)) = algebraMap A F (d a) + algebraMap A F (d b)
        rw [map_add,map_add])
      map_mul' a b := TrivSqZeroExt.ext (map_mul _ _ _) (by
        change algebraMap A F (d (a * b)) = algebraMap A F a * algebraMap A F (d b) +
          algebraMap A F (d a) * algebraMap A F b
        rw [hd, map_add, map_mul, map_mul, add_comm]) }
  have hg (a : A⁰) : IsUnit (g (a:A)) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero a.2)))
  let G : F →+* TrivSqZeroExt F F := IsLocalization.lift hg
  have hG (a : A) : G (algebraMap A F a) = g a := IsLocalization.lift_eq hg a
  have hF : (fstHom F F F).toRingHom.comp G = RingHom.id F := by
    refine IsLocalization.ringHom_ext A⁰ ?_
    exact RingHom.ext fun x => congrArg TrivSqZeroExt.fst (hG x)
  have H (x : F) : (G x).fst = x := RingHom.congr_fun hF x
  let D : F →+ F :=
    { toFun x := (G x).snd
      map_zero' := by rw [map_zero,snd_zero]
      map_add' _ _ := by rw [map_add,snd_add] }
  refine ⟨D, fun a b => ?_, fun a => congrArg TrivSqZeroExt.snd (hG a)⟩
  change (G (a*b)).snd = _
  rw [map_mul,snd_mul,H,H,add_comm]
  rfl
end Fraction

theorem power_diff (e : k →+* F) :
    let j := (algebraMap F⟦X⟧ (FractionRing F⟦X⟧)).comp
      (coeToPowerSeries.ringHom.comp (mapRingHom e))
    ∃ D : FractionRing F⟦X⟧ →+ FractionRing F⟦X⟧,
      (∀ a b, D (a*b) = D a*b + a*D b) ∧
      ∀ a, D (j a) = j (derivative a) := by
  obtain ⟨D,h,hD⟩ := extend_diff (F := FractionRing F⟦X⟧)
      (PowerSeries.derivative F).toLinearMap.toAddMonoidHom (fun a b => by
        change (PowerSeries.derivative F) (a*b) =
          (PowerSeries.derivative F) a*b + a*(PowerSeries.derivative F) b
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm b])
  refine ⟨D,h,fun a => ?_⟩
  change D (algebraMap F⟦X⟧ _ (a.map e)) = algebraMap F⟦X⟧ _ ((derivative a).map e)
  rw [hD]
  exact congrArg _ ((PowerSeries.derivative_coe _).trans
    (congrArg (fun f : F[X] => (f : F⟦X⟧)) (derivative_map _ _)))

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}

def lower (P : k[X][X]) : k[X][X] :=
  .ofFinsupp (P.toFinsupp.mapRange derivative (map_zero _))

@[simp] theorem lower_coeff (P : k[X][X]) (n : ℕ) :
    (lower P).coeff n = derivative (P.coeff n) := rfl

theorem lower_degree (P : k[X][X]) : (lower P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [lower_coeff,coeff_eq_zero_of_natDegree_lt hn,map_zero]

theorem lower_formula (D : F →+ F) (hD : ∀ a b, D (a*b) = D a*b + a*D b)
    (e : k[X] →+* F) (he : ∀ a, D (e a) = e (derivative a))
    (P : k[X][X]) (x : F) :
    D (P.eval₂ e x) = (lower P).eval₂ e x + (derivative P).eval₂ e x * D x := by
  have pow (n : ℕ) : D (x^n) = (n : F) * x^(n-1) * D x := by
    induction n with
    | zero =>
      have h := hD 1 1
      rw [one_mul, one_mul, mul_one] at h
      simp only [pow_zero,Nat.cast_zero,zero_mul]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | succ n ih =>
      rw [pow_succ,hD,ih, Nat.succ_sub_one, Nat.cast_succ]
      cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one,pow_succ]; ring
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have h : lower (P+Q) = lower P + lower Q := by ext; simp
    rw [eval₂_add,map_add,hP,hQ,h,map_add,eval₂_add,eval₂_add]
    ring
  | monomial n c =>
    have h : lower ((monomial n) c) = (monomial n) (derivative c) := by
      ext j
      rw [lower_coeff,coeff_monomial,coeff_monomial]
      split <;> simp
    rw [eval₂_monomial,hD,he,h,eval₂_monomial,derivative_monomial,eval₂_monomial,pow]
    simp only [map_mul,map_natCast]
    ring

section Perfect
variable [Fact p.Prime] [CharP k p] [PerfectRing k p]

theorem pth_root {f : k[X]} (h : derivative f = 0) :
    ∃ g : k[X], g ^ p = f := by
  obtain ⟨g,hg⟩ := Polynomial.map_surjective (frobenius k p)
    (frobeniusEquiv k p).surjective (contract p f)
  exact ⟨g,by rw [← expand_char, map_expand, hg, expand_contract _ h (Fact.out : p.Prime).ne_zero]⟩

theorem joint_root {P : k[X][X]} (h : derivative P = 0) (h' : lower P = 0) :
    ∃ Q : k[X][X], Q ^ p = P := by
  have hp := (Fact.out : p.Prime).ne_zero
  let U := contract p P
  have hh (n : ℕ) : derivative (U.coeff n) = 0 := by
    unfold U
    rw [coeff_contract hp, ← lower_coeff,h',coeff_zero]
  choose g hg using fun n => pth_root (p := p) (hh n)
  let Q := ∑ i ∈ Finset.range (U.natDegree + 1), monomial i (g i)
  have hQ : Q.map (frobenius k[X] p) = U := by
    apply Polynomial.ext
    intro i
    rw [coeff_map,frobenius_def]
    simp only [Q,finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
    split
    · exact hg _
    · next hn => rw [zero_pow hp,coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨Q,?_⟩
  rw [← expand_char,map_expand,hQ,expand_contract _ h hp]
end Perfect

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}

theorem simple_relation (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (D : F →+ F) (hD : ∀ a b, D (a*b) = D a*b + a*D b)
    (e : k[X] →+* F) (he : ∀ a, D (e a) = e (derivative a)) (hi : Injective e)
    {x : F} (hx : ∃ P : k[X][X], P ≠ 0 ∧ P.eval₂ e x = 0) :
    ∃ P : k[X][X], P.eval₂ e x = 0 ∧ (derivative P).eval₂ e x ≠ 0 := by
  have h1 : ∃ d, ∃ P : k[X][X], P ≠ 0 ∧ P.eval₂ e x = 0 ∧ P.natDegree = d := by
    obtain ⟨P,h,h'⟩ := hx
    exact ⟨_,P,h,h',rfl⟩
  have h2 : ∃ n, ∃ P : k[X][X], P ≠ 0 ∧ P.eval₂ e x = 0 ∧ P.natDegree = Nat.find h1 ∧
      P.leadingCoeff.natDegree = n := by
    obtain ⟨P,h,h',h''⟩ := Nat.find_spec h1
    exact ⟨_,P,h,h',h'',rfl⟩
  obtain ⟨P,hP,h0,hdeg,hl⟩ := Nat.find_spec h2
  have hn : P.natDegree ≠ 0 := by
    intro hc
    rw [eq_C_of_natDegree_eq_zero hc,eval₂_C] at h0
    apply hP
    rw [eq_C_of_natDegree_eq_zero hc,(map_eq_zero_iff _ hi).mp h0,map_zero]
  have hmin (Q : k[X][X]) (hne : Q ≠ 0) (hq : Q.eval₂ e x = 0) :
      P.natDegree ≤ Q.natDegree := by
    rw [hdeg]
    exact Nat.find_min' h1 ⟨Q,hne,hq,rfl⟩
  refine ⟨P,h0,?_⟩
  intro hd
  have heq : derivative P = 0 :=
    by_contra fun hne => not_le.mpr (natDegree_derivative_lt hn) (hmin _ hne hd)
  have hL : (lower P).eval₂ e x = 0 := by
    have e' := lower_formula D hD e he P x
    rw [h0,map_zero,hd,zero_mul,add_zero] at e'
    exact e'.symm
  have hLL : lower P = 0 := by
    by_contra hne
    have hd' := le_antisymm (lower_degree P) (hmin _ hne hL)
    have hll : P.leadingCoeff.natDegree ≤ (lower P).leadingCoeff.natDegree :=
      by rw [hl]; exact Nat.find_min' h2 ⟨lower P,hne,hL, hd'.trans hdeg,rfl⟩
    have hcoeff : (lower P).leadingCoeff = derivative P.leadingCoeff := by
      rw [leadingCoeff,hd',lower_coeff]; rfl
    rw [hcoeff] at hll
    apply leadingCoeff_ne_zero.mpr hne
    rw [hcoeff]
    exact derivative_of_natDegree_zero (by_contra (fun h => not_le.mpr (natDegree_derivative_lt h) hll))
  obtain ⟨Q,hQ⟩ := joint_root (p := p) heq hLL
  have hp := (Fact.out : p.Prime)
  have hne : Q ≠ 0 := fun h => hP (by rw [←hQ,h,zero_pow hp.ne_zero])
  rw [←hQ, eval₂_pow] at h0
  have hle := hmin Q hne (pow_eq_zero h0)
  rw [←hQ,natDegree_pow] at hn hle
  have ht : 0 < Q.natDegree := Nat.pos_of_ne_zero (fun h => hn (by rw [h,mul_zero]))
  exact not_le.mpr (lt_mul_of_one_lt_left ht hp.one_lt) hle

def powerMap (e : k →+* F) : k[X] →+* FractionRing F⟦X⟧ :=
  (algebraMap F⟦X⟧ (FractionRing F⟦X⟧)).comp
    (coeToPowerSeries.ringHom.comp (mapRingHom e))

theorem powerMap_injective (e : k →+* F) : Injective (powerMap e) :=
  (IsFractionRing.injective _ _).comp ((Polynomial.coe_injective F).comp
    (Polynomial.map_injective _ e.injective))

theorem power_simple [Finite k] (e : k →+* F)
    {x : FractionRing F⟦X⟧} (h : ∃ P : k[X][X], P ≠ 0 ∧ P.eval₂ (powerMap e) x = 0) :
    ∃ P : k[X][X], P.eval₂ (powerMap e) x = 0 ∧
      (derivative P).eval₂ (powerMap e) x ≠ 0 := by
  let p := ringChar k
  haveI : NeZero p := by
    constructor
    intro h
    haveI : CharP k 0 := h ▸ ringChar.charP k
    haveI := CharP.charP_to_charZero k
    exact Finite.false (Finite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective)
  haveI : Fact p.Prime := CharP.char_is_prime_of_pos k p
  haveI : PerfectRing k p := ⟨(frobenius k p).injective,
    Finite.injective_iff_surjective.mp (frobenius k p).injective⟩
  obtain ⟨D,hd,hc⟩ := power_diff e
  exact simple_relation p D hd _ hc (powerMap_injective e) h

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
abbrev seriesPrime (O : Type u) [CommRing O] [IsLocalRing O] :=
  RingHom.ker (PowerSeries.map (residue O))

instance (O : Type u) [CommRing O] [IsLocalRing O] : (seriesPrime O).IsPrime :=
  RingHom.ker_isPrime (PowerSeries.map (residue O))

abbrev Gauss (O : Type u) [CommRing O] [IsLocalRing O] :=
  Localization.AtPrime (seriesPrime O)

theorem dvd_coefficient_iff {c : O} (x : O⟦X⟧) :
    (PowerSeries.C O c) ∣ x ↔ ∀ n, c ∣ PowerSeries.coeff O n x := by
  constructor
  · rintro ⟨y,rfl⟩ n
    rw [PowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose y hy using h
    refine ⟨PowerSeries.mk y, PowerSeries.ext fun n => ?_⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,hy]

theorem finite_content {c : O} (hc : Irreducible c) {x : O⟦X⟧} (hx : x ≠ 0) :
    FiniteMultiplicity (PowerSeries.C O c) x := by
  have h : ∃ n, PowerSeries.coeff O n x ≠ 0 := by
    by_contra! h
    exact hx (PowerSeries.ext fun n => (h n).trans (map_zero _).symm)
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := FiniteMultiplicity.of_not_isUnit hc.not_isUnit hn
  exact ⟨m, fun h => hm ((dvd_coefficient_iff _).mp (by rwa [map_pow]) n)⟩

theorem seriesPrime_eq {c : O} (hc : Irreducible c) :
    seriesPrime O = Ideal.span {PowerSeries.C O c} := by
  ext x
  rw [Ideal.mem_span_singleton,dvd_coefficient_iff]
  change PowerSeries.map (residue O) x = 0 ↔ _
  constructor
  · intro h n
    rw [← Ideal.mem_span_singleton,← hc.maximalIdeal_eq, ← residue_eq_zero_iff,
      ← PowerSeries.coeff_map,h,map_zero]
  · intro h
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map,map_zero,residue_eq_zero_iff,hc.maximalIdeal_eq,
      Ideal.mem_span_singleton]
    exact h n

abbrev into (O : Type u) [CommRing O] [IsLocalRing O] :=
  algebraMap O⟦X⟧ (Gauss O)

theorem into_injective : Injective (into O) :=
  IsLocalization.injective _ ((seriesPrime O).primeCompl_le_nonZeroDivisors)

theorem into_irred {c : O} (hc : Irreducible c) :
    Irreducible (into O (PowerSeries.C O c)) := by
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
  · exact (map_ne_zero_iff _ into_injective).mpr
      ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hc.ne_zero)
  · have h : Ideal.map (into O) (seriesPrime O) = maximalIdeal (Gauss O) :=
      Localization.AtPrime.map_eq_maximalIdeal
    rw [← h]
    conv_lhs => arg 2; rw [seriesPrime_eq hc]
    rw [Ideal.map_span, Set.image_singleton]

theorem gauss_dvr (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsDiscreteValuationRing (Gauss O) := by
  obtain ⟨c,hc⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨_,into_irred hc,?_⟩
  intro x hx
  obtain ⟨⟨z,y⟩,he⟩ := IsLocalization.surj (seriesPrime O).primeCompl x
  change x * into O (y : O⟦X⟧) = into O z at he
  have hy : IsUnit (into O (y : O⟦X⟧)) := IsLocalization.map_units _ y
  have hz : z ≠ 0 := fun h => mul_ne_zero hx hy.ne_zero (he.trans (by rw [h,map_zero]))
  let n := multiplicity (PowerSeries.C O c) z
  obtain ⟨b,hb⟩ := pow_dvd_of_le_multiplicity (a := PowerSeries.C O c) (b := z) le_rfl
  have hu : IsUnit (into O b) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff _ (seriesPrime O) b).mpr
    change b ∉ seriesPrime O
    rw [seriesPrime_eq hc, Ideal.mem_span_singleton]
    intro h
    apply (finite_content hc hz).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    conv_rhs => rw [hb]
    exact mul_dvd_mul_left _ h
  refine ⟨n,?_⟩
  rw [hb,map_mul,map_pow] at he
  change x * _ = into O (PowerSeries.C O c) ^ n * into O b at he
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hy
  rw [←hu,←hv] at he
  exact ⟨u * v⁻¹,by rw [Units.val_mul,← mul_assoc,←he,mul_assoc,Units.mul_inv, mul_one]⟩

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev FractionSeries (k : Type u) [Field k] := FractionRing k⟦X⟧

abbrev reduceSeries (O : Type u) [CommRing O] [IsLocalRing O] :=
  (algebraMap (ResidueField O)⟦X⟧ (FractionSeries (ResidueField O))).comp
    (PowerSeries.map (residue O))

theorem reduceSeries_zero (x : O⟦X⟧) : reduceSeries O x = 0 ↔ x ∈ seriesPrime O :=
  (map_eq_zero_iff _ (IsFractionRing.injective (ResidueField O)⟦X⟧
    (FractionSeries (ResidueField O))) (x := PowerSeries.map (residue O) x))

theorem reduced_isUnit (x : (seriesPrime O).primeCompl) : IsUnit (reduceSeries O x.val) :=
  isUnit_iff_ne_zero.mpr (mt (reduceSeries_zero _).mp x.2)

def gaussMap (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Gauss O →+* FractionSeries (ResidueField O) := IsLocalization.lift (M := (seriesPrime O).primeCompl) (g := reduceSeries O) reduced_isUnit

theorem gaussMap_into (x : O⟦X⟧) : gaussMap O (into O x) = reduceSeries O x :=
  IsLocalization.lift_eq (M := (seriesPrime O).primeCompl) (g := reduceSeries O) reduced_isUnit x

theorem gaussMap_zero (x : Gauss O) : gaussMap O x = 0 ↔ x ∈ maximalIdeal (Gauss O) := by
  obtain ⟨⟨z,y⟩,he⟩ := IsLocalization.surj (seriesPrime O).primeCompl x
  change x * into O (y : O⟦X⟧) = into O z at he
  have u : IsUnit (into O (y : O⟦X⟧)) := IsLocalization.map_units _ y
  have hu := (u.map (gaussMap O)).ne_zero
  have ha : gaussMap O x = 0 ↔ gaussMap O (x * into O (y:O⟦X⟧)) = 0 := by
    rw [map_mul,mul_eq_zero,or_iff_left hu]
  rw [ha,he,gaussMap_into,reduceSeries_zero,← IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Gauss O) (seriesPrime O) z]
  change into O z ∈ _ ↔ _
  rw [← he]
  exact ⟨fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).resolve_right
    (fun h' => h' u), fun h => Ideal.mul_mem_right _ _ h⟩

theorem gaussMap_poly {A : Type u} [CommRing A] (e : A →+* O)
    (e' : A →+* k) (j : k →+* ResidueField O) (h : ∀ a, residue O (e a) = j (e' a))
    (f : A[X]) :
    gaussMap O (into O (f.map e)) = powerMap j (f.map e') := by
  rw [gaussMap_into]
  change algebraMap (ResidueField O)⟦X⟧ _ (PowerSeries.map (residue O) _) =
    algebraMap (ResidueField O)⟦X⟧ _ (((f.map e').map j) : (ResidueField O)⟦X⟧)
  apply congrArg (algebraMap (ResidueField O)⟦X⟧ (FractionSeries (ResidueField O)))
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,coeff_coe,coeff_coe,coeff_map,coeff_map,coeff_map,h]

end Purity.Taylor
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Taylor.power_simple
#print axioms BUFM.PoleProof.Purity.Taylor.gauss_dvr
#print axioms BUFM.PoleProof.Purity.Taylor.gaussMap_poly

end
