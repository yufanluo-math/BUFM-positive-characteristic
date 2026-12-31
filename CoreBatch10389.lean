import CoreBatch10385
import CoreBatch10383
import CoreBatch10377


-- Positive.AllScalarExtensionsOfVectorSubspacesAreSaturated
section



/-! # Extension of a subspace is a saturated direct summand over a domain -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
variable {L : Type v} {F I V G : Type u} [Field L] [CommRing F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

theorem extension (F : Type u) [CommRing F] [Algebra L F] [IsDomain F]
    (U : Submodule L V) : saturated (U.baseChange F) := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  have he : (p.baseChange F).comp (U.subtype.baseChange F) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id]
  have hr : U.baseChange F = LinearMap.range (U.subtype.baseChange F) := by
    rw [ComparisonMaps.rangeChange,Submodule.range_subtype]
  rw [hr]
  rintro a ha x ⟨y,hy⟩
  refine ⟨p.baseChange F x,smul_right_injective _ ha ?_⟩
  change a • (U.subtype.baseChange F (p.baseChange F x)) = a • x
  rw [← map_smul,← map_smul,← hy,← LinearMap.comp_apply (p.baseChange F),he,LinearMap.id_apply]

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.ConjugatingCoordinatesOverACommutativePeriodAlgebra
section


/-! # The action on the first factor in base coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
variable {L : Type v} {F I V G : Type u} [Field L] [CommRing F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

variable (b : Basis I L V)

def conjugate (g : F ≃ₐ[L] F) := TensorProduct.map g.toLinearMap (LinearMap.id : V →ₗ[L] V)

theorem pure (g : F ≃ₐ[L] F) (a : F) (x : V) :
    conjugate g (a ⊗ₜ[L] x) = g a ⊗ₜ[L] x := rfl

theorem on_basis (g : F ≃ₐ[L] F) (x : F ⊗[L] V) :
    (b.baseChange F).equivFun (conjugate g x) = g ∘ (b.baseChange F).equivFun x := by
  induction x using TensorProduct.induction_on with
  | zero => ext i; simp only [map_zero,Pi.zero_apply,Function.comp_apply]
  | add x y h j =>
    rw [map_add,map_add,h,j,map_add]
    exact funext fun i ↦ (map_add g _ _).symm
  | tmul a x =>
    ext i
    change (b.baseChange F).repr (g a ⊗ₜ[L] x) i = g ((b.baseChange F).repr (a ⊗ₜ[L] x) i)
    rw [Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,Algebra.smul_def,Algebra.smul_def,
      map_mul,AlgEquiv.commutes]

theorem from_coordinates (a : I → L) :
    (b.baseChange F).equivFun ((1 : F) ⊗ₜ[L] b.equivFun.symm a) = algebraMap L F ∘ a := by
  ext i
  change (b.baseChange F).repr _ i = algebraMap L F (a i)
  rw [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  change algebraMap L F (b.equivFun (b.equivFun.symm a) i) = _
  rw [LinearEquiv.apply_symm_apply]

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.DescentOfSaturatedSubmodulesOverAPeriodDomain
section


/-! # Descent over a period domain by the invariant quotient property -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
variable {L : Type v} {F I V G : Type u} [Field L] [CommRing F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]
variable (D : Submodule F (F ⊗[L] V))

theorem preimage {X : Type u} [AddCommGroup X] [Module F X] {W : Type w} [AddCommGroup W] [Module F W] {B : Submodule F W}
    (h : saturated B) (f : X →ₗ[F] W) : saturated (B.comap f) := by
  intro a ha x hx
  change f (a • x) ∈ B at hx
  rw [map_smul] at hx
  exact h a ha _ hx

def rational : Submodule L V :=
  (D.restrictScalars L).comap (TensorProduct.mk L F V 1)

theorem inclusion : (rational D).baseChange F ≤ D := by
  rw [Submodule.baseChange,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem descend_subspace [IsDomain F] {σ : G → F ≃ₐ[L] F} (r : ratios σ) (hs : saturated D) (b : Basis I L V)
    (hD : ∀ (g : G) (x : F ⊗[L] V), x ∈ D → conjugate (σ g) x ∈ D) :
    (rational D).baseChange F = D := by
  let e := (b.baseChange F).equivFun
  let H := D.comap e.symm.toLinearMap
  let U := ((rational D).baseChange F).comap e.symm.toLinearMap
  have h (g : G) (x) (hx : x ∈ H) : σ g ∘ x ∈ H := by
    obtain ⟨y,rfl⟩ := e.surjective x
    change e.symm (e y) ∈ D at hx
    rw [LinearEquiv.symm_apply_apply] at hx
    change e.symm (σ g ∘ e y) ∈ D
    rw [← show e (conjugate (σ g) y) = σ g ∘ e y from on_basis b (σ g) y,LinearEquiv.symm_apply_apply]
    exact hD g y hx
  have u (a : I → L) (hx : algebraMap L F ∘ a ∈ H) : algebraMap L F ∘ a ∈ U := by
    change e.symm (algebraMap L F ∘ a) ∈ D at hx
    change e.symm (algebraMap L F ∘ a) ∈ (rational D).baseChange F
    have he : e ((1 : F) ⊗ₜ[L] b.equivFun.symm a) = algebraMap L F ∘ a :=
      from_coordinates b a
    rw [← he,LinearEquiv.symm_apply_apply] at hx ⊢
    exact Submodule.tmul_mem_baseChange_of_mem _ (show b.equivFun.symm a ∈ rational D from hx)
  refine le_antisymm (inclusion D) ?_
  intro x hx
  have he : e x ∈ H := show e.symm (e x) ∈ D by rwa [LinearEquiv.symm_apply_apply]
  have hh := lower r h (preimage hs e.symm.toLinearMap)
    (preimage (extension F (rational D)) e.symm.toLinearMap) u Finset.univ _ he (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  change e.symm (e x) ∈ (rational D).baseChange F at hh
  rwa [LinearEquiv.symm_apply_apply] at hh


end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.ConjugateActionOnTheInverseImageOfAnInvariantSubspace
section



/-! # Equivariance on the full tensor product and stability of the inverse image -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000

variable {k : Type v} {K R V W G : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    {C : Submodule K V} {U : Submodule k W}

theorem equivariant (t : R ≃ₐ[K] R) (s : R →ₐ[k] R)
    (ht : ∀ a, t a = s a) (g : W →ₗ[k] W)
    (h : ∀ x, operate s g (value e x) = value e x) (x : R ⊗[K] V) :
    e (conjugate t x) = operate s g (e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a v =>
    rw [pure,ht,show s a ⊗ₜ[K] v = s a • ((1:R) ⊗ₜ[K] v) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one], map_smul]
    rw [show a ⊗ₜ[K] v = a • ((1:R) ⊗ₜ[K] v) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one], map_smul,operate_semi]
    exact congrArg (s a • ·) (h v).symm

theorem preserves (s : R →ₐ[k] R) (g : W →ₗ[k] W)
    (h : ∀ x ∈ U, g x ∈ U) : ∀ y ∈ U.baseChange R, operate s g y ∈ U.baseChange R := by
  rw [generators]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    rw [TensorProduct.mk_apply,operate_tmul,map_one s]
    exact Submodule.subset_span ⟨g x,h x hx,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a x _ hx => rw [operate_semi]; exact Submodule.smul_mem _ _ hx

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.RationalSubobjectsFromInvariantSubrepresentationsOverAPeriodDomain
section


/-! # The compared subspace of any stable subrepresentation by integral descent -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000

variable {k : Type v} {K R V W G : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    {C : Submodule K V} {U : Submodule k W}

theorem descend [IsDomain R] [FiniteDimensional K V]
    (t : G → R ≃ₐ[K] R) (s : G → R →ₐ[k] R)
    (ht : ∀ g a, t g a = s g a) (hR : ratios t) (a : G → W →ₗ[k] W)
    (h : ∀ g x, operate (s g) (a g) (value e x) = value e x)
    (hU : ∀ g, ∀ x ∈ U, a g x ∈ U) : ∃ C : Submodule K V, Matched e C U := by
  let D := (U.baseChange R).comap e.toLinearMap
  have hD : saturated D := preimage (extension R U) e.toLinearMap
  have hσ (g : G) (x : R ⊗[K] V) (hx : x ∈ D) : conjugate (t g) x ∈ D := by
    change e (conjugate (t g) x) ∈ U.baseChange R
    rw [equivariant e _ (s g) (ht g) (a g) (h g)]
    exact preserves (s g) (a g) (hU g) _ hx
  let b := (Module.finBasis K V).reindex (Equiv.ulift.{u}.symm)
  refine ⟨rational D,?_⟩
  unfold Matched
  rw [descend_subspace D hR hD b hσ]
  exact Submodule.map_comap_eq_of_surjective e.surjective _

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.TheCanonicalIdentificationOfATensoredSubspaceWithItsImage
section


/-! # The extension of an inclusion as an equivalence onto its image -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
variable {L : Type v} {F I V G : Type u} [Field L] [CommRing F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

theorem inject (F : Type u) [CommRing F] [Algebra L F] (U : Submodule L V) :
    Function.Injective (U.subtype.baseChange F) := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  apply LinearMap.injective_of_comp_eq_id _ (p.baseChange F)
  rw [← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id]

def inclusionIso (F : Type u) [CommRing F] [Algebra L F] (U : Submodule L V) :
    (F ⊗[L] U) ≃ₗ[F] U.baseChange F :=
  (LinearEquiv.ofInjective _ (inject F U)).trans (LinearEquiv.ofEq _ _
    (by rw [ComparisonMaps.rangeChange,Submodule.range_subtype]))

theorem inclusionIso_value (U : Submodule L V) (x : F ⊗[L] U) :
    (inclusionIso F U x).val = U.subtype.baseChange F x := rfl

theorem inclusionIso_back (U : Submodule L V) (x : U.baseChange F) :
    U.subtype.baseChange F ((inclusionIso F U).symm x) = x.val := by
  rw [← inclusionIso_value,LinearEquiv.apply_symm_apply]

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.TestingTensorColumnsByAllRationalFunctionals
section



/-! # Evaluating tensor columns by scalar valued linear forms -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

def component (R : Type u) [CommRing R] [Algebra k R] (f : W →ₗ[k] k) :
    (R ⊗[k] W) →ₗ[R] R :=
  (AlgebraTensorModule.rid k R R).toLinearMap.comp (f.baseChange R)

theorem component_tmul (f : W →ₗ[k] k) (a : R) (x : W) :
    component R f (a ⊗ₜ[k] x) = algebraMap k R (f x) * a := by
  unfold component
  rw [LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul,Algebra.smul_def]

def push (j : R →ₐ[k] D) (x : R ⊗[k] W) :=
  TensorProduct.map j.toLinearMap (LinearMap.id : W →ₗ[k] W) x

theorem component_push (j : R →ₐ[k] D) (f : W →ₗ[k] k) (x : R ⊗[k] W) :
    component D f (push j x) = j (component R f x) := by
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [TensorProduct.map_tmul,component_tmul,component_tmul,map_mul,j.commutes]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem component_map (f : Y →ₗ[k] k) (a : W →ₗ[k] Y) (x : R ⊗[k] W) :
    component R f (a.baseChange R x) = component R (f.comp a) x := by
  unfold component
  rw [LinearMap.baseChange_comp]
  rfl

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RationalityByTestingTheEntriesOfAnExtendedBasis
section


/-! # Detecting rational vectors by scalar coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

theorem coordinate (b : Basis I k W) (i : I) (x : R ⊗[k] W) :
    (b.baseChange R).equivFun x i = component R (b.coord i) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [component_tmul,Basis.coord_apply,Basis.equivFun_apply,
      Basis.baseChange_repr_tmul,Algebra.smul_def]
  | add x y hx hy => rw [map_add,Pi.add_apply,hx,hy,map_add]

theorem rational [FiniteDimensional k W] (x : R ⊗[k] W)
    (h : ∀ f : W →ₗ[k] k, ∃ c : k, algebraMap k R c = component R f x) :
    ∃ w : W, (1:R) ⊗ₜ[k] w = x := by
  let b := (Module.finBasis k W).reindex (Equiv.ulift.{u}.symm)
  choose c hc using fun i ↦ h (b.coord i)
  refine ⟨b.equivFun.symm c,(b.baseChange R).equivFun.injective ?_⟩
  ext i
  rw [coordinate,component_tmul,mul_one,coordinate,← hc]
  change algebraMap k R (b.equivFun (b.equivFun.symm c) i) = _
  rw [LinearEquiv.apply_symm_apply]

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTensorFormOfTheFundamentalCrystallineEquality
section


/-! # Rational vectors are the Frobenius fixed vectors of filtration degree at least zero -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

def step (Λ : ℤ → Set D) (i : ℤ) (x : D ⊗[k] W) : Prop :=
  ∀ f : W →ₗ[k] k, component D f x ∈ Λ i

def fundamental (φ : R →ₐ[k] R) (j : R →ₐ[k] D) (Λ : ℤ → Set D) : Prop :=
  ∀ z : R, φ z = z ∧ j z ∈ Λ 0 ↔ ∃ c : k, algebraMap k R c = z

variable {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {Λ : ℤ → Set D}

theorem fixed_step [FiniteDimensional k W] (h : fundamental φ j Λ) (x : R ⊗[k] W) :
    push φ x = x ∧ step Λ 0 (push j x) ↔ ∃ w : W, (1:R) ⊗ₜ[k] w = x := by
  constructor
  · rintro ⟨hx,hy⟩
    apply rational
    intro f
    refine (h _).mp ⟨?_,?_⟩
    · rw [← component_push,hx]
    · rw [← component_push]
      exact hy f
  · rintro ⟨w,rfl⟩
    refine ⟨?_,fun f ↦ ?_⟩
    · unfold push
      rw [TensorProduct.map_tmul,AlgHom.toLinearMap_apply,map_one φ,LinearMap.id_apply]
    · rw [component_push,component_tmul,mul_one]
      exact ((h _).mpr ⟨_,rfl⟩).2

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.AllFiltrationStepsAreStrictForRationalInclusions
section


/-! # Strictness for the extension of a rational inclusion at every period degree -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

theorem step_subspace (Λ : ℤ → Set D) (i : ℤ) (U : Submodule k W)
    (x : D ⊗[k] U) : step Λ i (U.subtype.baseChange D x) ↔ step Λ i x := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  constructor
  · intro h f
    have ht := h (f.comp p)
    rw [component_map,LinearMap.comp_assoc,hp,LinearMap.comp_id] at ht
    exact ht
  · intro h f
    rw [component_map]
    exact h _

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ExtendingSubspaceInclusionsFromCrystallineToDeRhamPeriods
section


/-! # Scalar extension along a homomorphism of period rings preserves rational subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

theorem push_one (j : R →ₐ[k] D) (x : W) :
    push j ((1:R) ⊗ₜ[k] x) = (1:D) ⊗ₜ[k] x := by
  unfold push
  rw [TensorProduct.map_tmul,AlgHom.toLinearMap_apply,map_one j,LinearMap.id_apply]

theorem push_base (j : R →ₐ[k] D) (f : W →ₗ[k] Y) (x : R ⊗[k] W) :
    push j (f.baseChange R x) = f.baseChange D (push j x) := by
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [LinearMap.baseChange_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      LinearMap.baseChange_tmul]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem push_mem (j : R →ₐ[k] D) {C : Submodule k W}
    {x : R ⊗[k] W} (h : x ∈ C.baseChange R) : push j x ∈ C.baseChange D := by
  have he : x = C.subtype.baseChange R ((Integral.inclusionIso R C).symm ⟨x,h⟩) :=
    (Integral.inclusionIso_back C ⟨x,h⟩).symm
  have ht := (Integral.inclusionIso D C (push j ((Integral.inclusionIso R C).symm ⟨x,h⟩))).property
  rw [Integral.inclusionIso_value,← push_base,← he] at ht
  exact ht

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.MatchedRationalImagesStayMatchedInTheDeRhamPeriodField
section


/-! # Extension of a compared pair of subspaces to de Rham periods -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

theorem base_extension (h : Matched e C U)
    (he : ∀ x, d (push i x) = push j (e x)) : Matched d C U := by
  unfold Matched
  apply le_antisymm
  · rw [generators,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have ht : e ((1:R) ⊗ₜ[K] x) ∈ U.baseChange R :=
      h ▸ (show e ((1:R) ⊗ₜ[K] x) ∈ (C.baseChange R).map e.toLinearMap from
        ⟨_,Submodule.tmul_mem_baseChange_of_mem _ hx,rfl⟩)
    have hu := push_mem j ht
    rw [← he,push_one] at hu
    exact hu
  · rw [generators,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have ht : (1:R) ⊗ₜ[k] x ∈ (C.baseChange R).map e.toLinearMap := by
      rw [show (C.baseChange R).map e.toLinearMap = U.baseChange R from h]
      exact Submodule.tmul_mem_baseChange_of_mem _ hx
    obtain ⟨y,hy,ey⟩ := ht
    change e y = _ at ey
    exact ⟨_,push_mem i hy,(he y).trans (by rw [ey,push_one]; rfl)⟩

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.AFilteredFrobeniusTrivializationOfASubspace
section


/-! # A filtered Frobenius trivialization with a rational space of constants -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

structure Compatible (φ : R →ₐ[k] R) (j : R →ₐ[k] D) (i : R →ₐ[K] D)
    (Λ : ℤ → Set D) (T : (R ⊗[K] V) → (R ⊗[K] V)) (P : ℤ → Set (D ⊗[K] V))
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)) : Prop where
  extend : ∀ x, d (push i x) = push j (e x)
  frobenius : ∀ x, e (T x) = push φ (e x)
  filtered : ∀ a x, x ∈ P a ↔ step Λ a (d x)

structure BasisOn (φ : R →ₐ[k] R) (j : R →ₐ[k] D) (i : R →ₐ[K] D)
    (Λ : ℤ → Set D) (T : (R ⊗[K] V) → (R ⊗[K] V)) (P : ℤ → Set (D ⊗[K] V))
    (C : Submodule K V)
    (f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)) (g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)) : Prop where
  inject : Function.Injective f
  injectD : Function.Injective g
  image : LinearMap.range f = C.baseChange R
  imageD : LinearMap.range g = C.baseChange D
  extend : ∀ x, push i (f x) = g (push j x)
  frobenius : ∀ x, T (f x) = f (push φ x)
  filtered : ∀ a x, g x ∈ P a ↔ step Λ a x

def split (φ : R →ₐ[k] R) (j : R →ₐ[k] D) (i : R →ₐ[K] D)
    (Λ : ℤ → Set D) (T : (R ⊗[K] V) → (R ⊗[K] V)) (P : ℤ → Set (D ⊗[K] V))
    (C : Submodule K V) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module k Y) (_ : FiniteDimensional k Y)
    (f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)) (g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)),
      BasisOn φ j i Λ T P C f g

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RestrictingAFilteredFrobeniusComparisonToAMatchedSubspace
section


/-! # A matched subspace carries the induced trivialization at all filtration steps -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

theorem inverse_image (h : Matched e C U) :
    LinearMap.range (e.symm.toLinearMap.comp (U.subtype.baseChange R)) = C.baseChange R := by
  rw [LinearMap.range_comp,ComparisonMaps.rangeChange,Submodule.range_subtype,
    ← show (C.baseChange R).map e.toLinearMap = U.baseChange R from h]
  ext x
  rw [Submodule.mem_map_equiv,Submodule.mem_map_equiv,LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

theorem Compatible.restrict (H : Compatible φ j i Λ T P e d) (h : Matched e C U) :
    BasisOn φ j i Λ T P C (e.symm.toLinearMap.comp (U.subtype.baseChange R))
      (d.symm.toLinearMap.comp (U.subtype.baseChange D)) where
  inject := e.symm.injective.comp (Integral.inject R U)
  injectD := d.symm.injective.comp (Integral.inject D U)
  image := inverse_image h
  imageD := inverse_image (base_extension h H.extend)
  extend x := by
    apply d.injective
    simp only [H.extend,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,push_base]
  frobenius x := by
    apply e.injective
    simp only [H.frobenius,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,push_base]
  filtered a x := by
    rw [H.filtered,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,step_subspace]

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheRationalColumnsOfAFilteredFrobeniusTrivialization
section


/-! # Recognizing the rational constant columns using the fundamental equality -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

variable {f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

theorem BasisOn.rational_image [FiniteDimensional k W] [FiniteDimensional k Y]
    (h : fundamental φ j Λ) (H : Compatible φ j i Λ T P e d) (B : BasisOn φ j i Λ T P C f g)
    (y : Y) : ∃ x : W, (1:R) ⊗ₜ[k] x = e (f ((1:R) ⊗ₜ[k] y)) := by
  apply (fixed_step h _).mp
  constructor
  · rw [← H.frobenius,B.frobenius,push_one]
  · rw [← H.extend,← H.filtered,B.extend,B.filtered]
    exact ((fixed_step h _).mpr ⟨y,rfl⟩).2

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheRationalImageCriterionForFilteredCrystallineTrivializations
section


/-! # Descent of precisely the subspaces with a filtered Frobenius trivialization -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

variable {f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}


theorem BasisOn.matched [FiniteDimensional k W] [FiniteDimensional k Y]
    (h : fundamental φ j Λ) (H : Compatible φ j i Λ T P e d) (B : BasisOn φ j i Λ T P C f g) :
    ∃ U : Submodule k W, Matched e C U := by
  choose w hw using B.rational_image h H
  refine ⟨Submodule.span k (Set.range w),?_⟩
  unfold Matched
  rw [← B.image,← Submodule.map_top,← Submodule.baseChange_top (R:=k) (M:=Y) R,
      generators,Submodule.map_span,Submodule.map_span,Submodule.baseChange_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨y,_,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨y,rfl⟩,hw y⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨y,Submodule.mem_top,rfl⟩,rfl⟩,(hw y).symm⟩

theorem Compatible.criterion [FiniteDimensional k W]
    (h : fundamental φ j Λ) (H : Compatible φ j i Λ T P e d) (C : Submodule K V) :
    split φ j i Λ T P C ↔ ∃ U, Matched e C U := by
  constructor
  · rintro ⟨Y,_,_,_,f,g,B⟩
    exact B.matched h H
  · rintro ⟨U,hu⟩
    exact ⟨U,inferInstance,inferInstance,inferInstance,_,_,H.restrict hu⟩

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
