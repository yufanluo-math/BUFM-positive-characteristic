import CoreBatch10325
import CoreBatch10324
import CoreBatch00312


-- Positive.AComparisonMapOnEachFilteredLineQuotient
section



/-! # The semistable comparison map on a quotient of two subobjects -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}

/-- The comparison map before choosing the inertial character.
Its values on the larger subobject vanish on the smaller subobject. -/
structure OnLine (Y : Description κ ν Φ M)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ρ : I →* F) (b : I →* Y.X.H)
    (U V : Y.subobjects) where
  read : Y.X.V →+ Polynomial (F ⊗[ℚ_[p]] R)
  kill : ∀ x ∈ U.val, read x = 0
  linear : ∀ x ∈ V.val, ∀ a : Y.X.E, read (Y.X.act a x) =
    Polynomial.C (algebraMap F _ (algebraMap Y.X.E F a)) * read x
  basis : ∃ x ∈ V.val, IsUnit (read x)
  stable : ∀ i, ∀ x ∈ V.val, Y.X.op (b i) x ∈ V.val
  equivariant : ∀ i, ∀ x ∈ V.val, read (Y.X.op (b i) x) =
    Polynomial.C (algebraMap F _ (ρ i)) * semistable F (S i) (c i) (read x)
  scalar : ∀ i, ∃ a : Y.X.E, ∀ x ∈ V.val, Y.X.op (b i) x - Y.X.act a x ∈ U.val

namespace OnLine
variable {b : I →* Y.X.H} {ρ : I →* F} {U V : Y.subobjects} (Z : Y.OnLine S c ρ b U V)

def entry (i : I) : Y.X.E := (Z.scalar i).choose

def constant (Y : Description κ ν Φ M) (R : Type u) [CommRing R] [Algebra ℚ_[p] R] :
    Y.X.E →+* Polynomial (F ⊗[ℚ_[p]] R) :=
  Polynomial.C.comp ((algebraMap F _).comp (algebraMap Y.X.E F))

omit [TopologicalSpace I] [Nontrivial R] in
theorem computed (i : I) (x : Y.X.V) (hx : x ∈ V.val) :
    Z.read (Y.X.op (b i) x) = constant Y R (Z.entry i) * Z.read x := by
  have h := Z.kill _ ((Z.scalar i).choose_spec x hx)
  rw [map_sub,sub_eq_zero] at h
  exact h.trans (Z.linear _ hx _)

end OnLine
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheSmoothCharacterOnTheQuotientBasis
section


/-! # Multiplicativity and smoothness of the scalar on the quotient -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
namespace OnLine
variable {b : I →* Y.X.H} {ρ : I →* F} {U V : Y.subobjects} (Z : Y.OnLine S c ρ b U V)

def action : I →* Y.X.E where
  toFun := Z.entry
  map_one' := by
    obtain ⟨x,hx,hu⟩ := Z.basis
    apply (constant Y R).injective
    apply hu.mul_right_cancel
    rw [← Z.computed 1 _ hx,map_one,map_one,Y.X.identity,one_mul]
  map_mul' i j := by
    obtain ⟨x,hx,hu⟩ := Z.basis
    apply (constant Y R).injective
    apply hu.mul_right_cancel
    rw [← Z.computed (i*j) _ hx,map_mul,map_mul,Y.X.compose,
      Z.computed _ _ (Z.stable _ _ hx),Z.computed j _ hx,mul_assoc]

theorem smooth (hb : IsLocallyConstant b) : IsLocallyConstant Z.action := by
  obtain ⟨x,hx,hu⟩ := Z.basis
  rw [IsLocallyConstant.iff_exists_open]
  intro i
  refine ⟨_,hb.isOpen_fiber (b i),rfl,?_⟩
  intro j hj
  change b j = b i at hj
  change Z.entry j = Z.entry i
  apply (constant Y R).injective
  apply hu.mul_right_cancel
  rw [← Z.computed _ _ hx,← Z.computed _ _ hx,hj]

def realized : I →* F := (algebraMap Y.X.E F).toMonoidHom.comp Z.action

theorem basis_action (hb : IsLocallyConstant b) : HasPeriod S c ρ Z.realized := by
  obtain ⟨x,hx,P,hP⟩ := Z.basis
  refine ⟨(Z.smooth hb).comp (algebraMap Y.X.E F),P,?_⟩
  intro i
  rw [hP,← Z.equivariant i _ hx,Z.computed i _ hx]
  rfl

end OnLine
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ExactnessOfThePeriodCoordinateOnALine
section


/-! # Exactness from the dimension of the period coordinate -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]

theorem exact_dimension (U V : Submodule K W) (h : U ≤ V)
    (f : W →ₗ[K] Z) (b : T →ₗ[K] Z)
    (hk : U ≤ LinearMap.ker f) (he : LinearMap.range b ≤ V.map f)
    (hi : Function.Injective b) (hd : finrank K V = finrank K U + finrank K T) :
    U = V ⊓ LinearMap.ker f ∧ V.map f = LinearMap.range b := by
  have hr := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,hd] at hr
  have hh := le_inf h hk
  have hm := Submodule.finrank_mono hh
  have hn := Submodule.finrank_mono he
  have hb := LinearMap.finrank_range_of_inj hi
  exact ⟨Submodule.eq_of_le_of_finrank_le hh (by omega),
    (Submodule.eq_of_le_of_finrank_le he (by omega)).symm⟩

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.FrobeniusFixedTensorsOverTheCoefficientField
section


/-! # Fixed tensors for the cyclic unramified Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]

def act (σ : K ≃ₐ[k] K) (E : Type u) [Field E] [Algebra k E] :
    K ⊗[k] E →+* K ⊗[k] E :=
  (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k E)).toRingHom

theorem act_tmul (σ : K ≃ₐ[k] K) (x : K) (a : E) :
    act σ E (x ⊗ₜ[k] a) = σ x ⊗ₜ[k] a :=
  Algebra.TensorProduct.map_tmul σ.toAlgHom (AlgHom.id k E) _ _

theorem coordinate (σ : K ≃ₐ[k] K) (x : K ⊗[k] E)
    {ι : Type*} [DecidableEq ι] (b : Basis ι k E) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (act σ E x) i =
      σ (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add t z h j => simp only [map_add,Finsupp.add_apply,h,j]
  | tmul x a =>
    rw [act_tmul,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,map_smul]

variable [IsGalois k K] {σ : K ≃ₐ[k] K}

theorem fixed_scalar (hs : ∀ g, g ∈ Submonoid.powers σ) {a : K} (ha : σ a = a) :
    ∃ b, algebraMap k K b = a := by
  rw [← Set.mem_range,← IntermediateField.mem_bot,← InfiniteGalois.fixedField_bot]
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro g hg
  clear hg
  obtain ⟨n,rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hs g)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,ha,ih]

theorem fixed_tensor [FiniteDimensional k E] (hs : ∀ g, g ∈ Submonoid.powers σ)
    {x : K ⊗[k] E} (hx : act σ E x = x) : ∃ a : E, (1:K) ⊗ₜ[k] a = x := by
  let b := Module.finBasis k E
  let L := TensorProduct.equivFinsuppOfBasisRight (M:=K) b
  have he (i : Fin (finrank k E)) : σ (L x i) = L x i := by
    rw [← coordinate σ x b i,hx]
  choose y hy using fun i ↦ fixed_scalar hs (he i)
  let z := Finsupp.equivFunOnFinite.symm y
  refine ⟨b.repr.symm z,L.injective ?_⟩
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    LinearEquiv.apply_symm_apply,Algebra.smul_def,mul_one]
  exact hy i

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.EmbeddingTheCoefficientTensorInThePeriodRing
section


/-! # Embedding the coordinate algebra into the polynomial period ring -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]

def embed (F E : Type u) [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] (j : K →ₐ[k] R) :
    K ⊗[k] E →+* Polynomial (F ⊗[k] R) :=
  Polynomial.C.comp (((Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E F) j).toRingHom).comp
    (Algebra.TensorProduct.comm k K E).toRingEquiv.toRingHom)

variable {j : K →ₐ[k] R}

theorem embed_injective (j : K →ₐ[k] R) : Function.Injective (embed F E j) := by
  let f := IsScalarTower.toAlgHom k E F
  have h := TensorProduct.map_injective_of_flat_flat f.toLinearMap j.toLinearMap
    f.injective j.injective
  exact Polynomial.C_injective.comp (h.comp (Algebra.TensorProduct.comm k K E).injective)

omit [Nontrivial R] in
theorem embed_tmul (j : K →ₐ[k] R) (x : K) (a : E) :
    embed F E j (x ⊗ₜ[k] a) = Polynomial.C (algebraMap E F a ⊗ₜ[k] j x) := by
  change Polynomial.C (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E F) j
    (Algebra.TensorProduct.comm k K E (x ⊗ₜ[k] a))) = _
  rw [Algebra.TensorProduct.comm_tmul,Algebra.TensorProduct.map_tmul]
  rfl

omit [Nontrivial R] in
theorem embed_coeff (j : K →ₐ[k] R) (a : E) :
    embed F E j (1 ⊗ₜ[k] a) =
      Polynomial.C (algebraMap F (F ⊗[k] R) (algebraMap E F a)) := by
  rw [embed_tmul,map_one]
  rfl

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.TheCoordinateAlgebraOfASemistableQuotient
section


/-! # Generating a quotient by a comparison basis -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}

structure Frame (U V : Submodule K W) (L : E → W →ₗ[K] W) (i : K ⊗[k] E →+* B) where
  injective : Function.Injective i
  le : U ≤ V
  dim : finrank K V = finrank K U + finrank k E
  coeff : ∀ a, ∀ x ∈ V, L a x ∈ V
  f : W →+ B
  kill : ∀ x ∈ U, f x = 0
  smul : ∀ t x, f (t • x) = i (algebraMap K _ t) * f x
  linear : ∀ x ∈ V, ∀ a : E, f (L a x) = i (1 ⊗ₜ[k] a) * f x
  unit : ∃ x ∈ V, IsUnit (f x)

namespace Frame
variable (D : Frame U V L i) {x : W}

omit [FiniteDimensional K W] in
theorem coeff_smul (hx : x ∈ V) (a : E) (t : K) :
    D.f (t • L a x) = i (t ⊗ₜ[k] a) * D.f x := by
  rw [D.smul,D.linear _ hx,← mul_assoc,← map_mul,
    Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]
  rfl

omit [FiniteDimensional K W] in
theorem multiples (hx : x ∈ V) (r : K ⊗[k] E) :
    ∃ y ∈ V, D.f y = i r * D.f x := by
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0,V.zero_mem,by simp⟩
  | tmul t a => exact ⟨_,V.smul_mem t (D.coeff a x hx),D.coeff_smul hx a t⟩
  | add s t hs ht =>
    obtain ⟨y,hy,ey⟩ := hs
    obtain ⟨z,hz,ez⟩ := ht
    exact ⟨_,V.add_mem hy hz,by rw [map_add,map_add,add_mul,ey,ez]⟩

end Frame
end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.KernelAndImageOfTheSemistableCoordinate
section


/-! # The kernel and image of the coordinate on a one dimensional quotient -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}
namespace Frame
variable [FiniteDimensional k E] (D : Frame U V L i) {x : W}

theorem exact (hx : x ∈ V) (hu : IsUnit (D.f x)) :
    (∀ y ∈ V, D.f y = 0 → y ∈ U) ∧
    (∀ y ∈ V, ∃ a : K ⊗[k] E, D.f y = i a * D.f x) := by
  letI := (i.comp (algebraMap K _)).toAlgebra
  let l : W →ₗ[K] B := {
    toAddHom := D.f
    map_smul' := fun t v ↦ (D.smul t v).trans (Algebra.smul_def t (D.f v)).symm }
  let b : K ⊗[k] E →ₗ[K] B := {
    toFun := fun a ↦ i a * D.f x
    map_add' := by intro a z; rw [map_add,add_mul]
    map_smul' := by
      intro t a
      rw [Algebra.smul_def,map_mul,mul_assoc,Algebra.smul_def]
      rfl }
  have hb : Function.Injective b := fun _ _ e ↦ D.injective (hu.mul_right_cancel e)
  have hr : LinearMap.range b ≤ V.map l := by
    rintro _ ⟨a,rfl⟩
    exact D.multiples hx a
  have hd : finrank K V = finrank K U + finrank K (K ⊗[k] E) := by
    rw [Module.finrank_baseChange,D.dim]
  have hk : U ≤ LinearMap.ker l := D.kill
  obtain ⟨h,h'⟩ := exact_dimension U V D.le l b hk hr hb hd
  refine ⟨fun y hy hz ↦ h.ge ⟨hy,hz⟩,fun y hy ↦ ?_⟩
  have hmem : D.f y ∈ LinearMap.range b := h'.le ⟨y,hy,rfl⟩
  obtain ⟨a,ha⟩ := hmem
  exact ⟨a,ha.symm⟩

theorem kernel (y : W) (hy : y ∈ V) (hz : D.f y = 0) : y ∈ U := by
  obtain ⟨x,hx,hu⟩ := D.unit
  exact (D.exact hx hu).1 y hy hz

end Frame
end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.CoefficientAnnihilatorsOnALine
section


/-! # Annihilators over a reduced finite coefficient algebra -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}
variable {A : Type u} [CommRing A] {f : A →+* B} {P : Set B}

theorem square_factor (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    [IsReduced A] (a : A) : ∃ d : A, a = a * a * d := by
  let t := LinearMap.mul K A a
  let J := LinearMap.range t
  let l : J →ₗ[K] J := t.restrict (fun x _ ↦ LinearMap.mem_range_self t x)
  have hin : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).2
    rintro ⟨x,hx⟩ he
    have hm : a * x = 0 := congrArg Subtype.val he
    obtain ⟨y,hy⟩ := hx
    change a * y = x at hy
    apply Subtype.ext
    change x = 0
    apply IsReduced.eq_zero
    refine ⟨2,?_⟩
    calc
      x ^ 2 = x * x := sq x
      _ = (a * y) * x := by rw [hy]
      _ = a * x * y := by rw [mul_right_comm]
      _ = 0 := by rw [hm,zero_mul]
  have hs := LinearMap.injective_iff_surjective.mp hin
  obtain ⟨⟨x,hx⟩,e⟩ := hs ⟨a,⟨1,mul_one a⟩⟩
  have em : a * x = a := congrArg Subtype.val e
  obtain ⟨d,ed⟩ := hx
  change a * d = x at ed
  exact ⟨d,by rw [mul_assoc,ed,em]⟩

def kills (f : A →+* B) (x : B) : Ideal A where
  carrier := {a | f a * x = 0}
  add_mem' := by
    intro a b ha hb
    change f (a+b) * x = 0
    rw [map_add,add_mul,show f a * x = 0 from ha,show f b * x = 0 from hb,add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro r a ha
    change f (r*a) * x = 0
    rw [map_mul,mul_assoc,show f a * x = 0 from ha,mul_zero]

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.TransportingAQuotientCoordinateThroughASemilinearMap
section


/-! # Equivariance of the coefficient tensor on the quotient -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}
namespace Frame
variable [FiniteDimensional k E] (D : Frame U V L i) {x : W}

structure Preserves (U V : Submodule K W) (L : E → W →ₗ[K] W)
    (g : W ≃+ W) (σ : K ≃ₐ[k] K) : Prop where
  small : ∀ x ∈ U, g x ∈ U
  large : ∀ x ∈ V, g x ∈ V
  coeff : ∀ a : E, Function.Commute g (L a)
  semi : ∀ t y, g (t • y) = σ t • g y

variable {g : W ≃+ W} {σ : K ≃ₐ[k] K}

omit [FiniteDimensional k E] [FiniteDimensional K W] in
theorem lift_equation (h : Preserves U V L g σ) (hx : x ∈ V) (a : K ⊗[k] E) :
    ∃ y ∈ V, D.f y = i a * D.f x ∧ D.f (g y) = i (act σ E a) * D.f (g x) := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0,V.zero_mem,by simp⟩
  | tmul t r =>
    refine ⟨_,V.smul_mem t (D.coeff r x hx),D.coeff_smul hx r t,?_⟩
    rw [h.semi,h.coeff r x,act_tmul,D.coeff_smul (h.large _ hx)]
  | add s t hs ht =>
    obtain ⟨y,hy,ey,fy⟩ := hs
    obtain ⟨z,hz,ez,fz⟩ := ht
    exact ⟨_,V.add_mem hy hz,by rw [map_add,map_add,add_mul,ey,ez],
      by rw [map_add,map_add,map_add,map_add,add_mul,fy,fz]⟩

theorem transport (h : Preserves U V L g σ) (hx : x ∈ V)
    {y : W} (hy : y ∈ V) {a : K ⊗[k] E} (e : D.f y = i a * D.f x) :
    D.f (g y) = i (act σ E a) * D.f (g x) := by
  obtain ⟨z,hz,ez,fz⟩ := D.lift_equation h hx a
  have hk := D.kernel _ (V.sub_mem hy hz) (by rw [map_sub,e,ez,sub_self])
  have he := D.kill _ (h.small _ hk)
  rw [map_sub,map_sub,sub_eq_zero] at he
  exact he.trans fz

end Frame
end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.AnEndomorphismCommutingWithFrobeniusOnALine
section


/-! # The scalar of an endomorphism which commutes with Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}
namespace Frame
variable [FiniteDimensional k E] (D : Frame U V L i) {x : W}

variable {g φ : W ≃+ W} {σ : K ≃ₐ[k] K}

omit [FiniteDimensional k E] in
theorem act_one (a : K ⊗[k] E) : act (1 : K ≃ₐ[k] K) E a = a := by
  induction a using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul t z => rw [act_tmul]; rfl
  | add a b ha hb => rw [map_add,ha,hb]

theorem diagonal (hg : Preserves U V L g (1 : K ≃ₐ[k] K)) :
    ∃ a : K ⊗[k] E, ∀ y ∈ V, D.f (g y) = i a * D.f y := by
  obtain ⟨x,hx,hu⟩ := D.unit
  have h := (D.exact hx hu).2
  obtain ⟨a,ha⟩ := h _ (hg.large _ hx)
  refine ⟨a,fun y hy ↦ ?_⟩
  obtain ⟨r,hr⟩ := h _ hy
  rw [D.transport hg hx hy hr,act_one,ha,hr,mul_left_comm]

include D in
theorem rational [IsGalois k K] (hg : Preserves U V L g (1 : K ≃ₐ[k] K))
    (hφ : Preserves U V L φ σ) (hs : ∀ f, f ∈ Submonoid.powers σ)
    (ho : ∀ x ∈ V, ∃ y ∈ V, φ y = x) (hc : Function.Commute g φ) :
    ∃ a : E, ∀ y ∈ V, g y - L a y ∈ U := by
  obtain ⟨a,ha⟩ := D.diagonal hg
  obtain ⟨x,hx,hu⟩ := D.unit
  obtain ⟨y,hy,rfl⟩ := ho _ hx
  have e := D.transport hφ hy (hg.large y hy) (ha y hy)
  rw [← hc y,ha _ hx] at e
  have hfix := D.injective (hu.mul_right_cancel e.symm)
  obtain ⟨b,he⟩ := fixed_tensor hs hfix
  refine ⟨b,fun z hz ↦ D.kernel _ (V.sub_mem (hg.large _ hz) (D.coeff _ _ hz)) ?_⟩
  rw [map_sub,ha _ hz,D.linear _ hz,he,sub_self]

end Frame
end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.FindingAPeriodWithZeroAnnihilator
section


/-! # A spanning stable set over a reduced finite algebra has a faithful element -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}
variable {A : Type u} [CommRing A] {f : A →+* B} {P : Set B}

theorem test_nonzero (h : Ideal.span P = ⊤) {z : B} (hz : z ≠ 0) :
    ∃ y ∈ P, z * y ≠ 0 := by
  by_contra! hc
  have hl : Ideal.span P ≤ kills (RingHom.id B) z := by
    apply Ideal.span_le.mpr
    intro y hy
    change y * z = 0
    rw [mul_comm,hc y hy]
  have e : (1:B) * z = 0 := hl (by rw [h]; trivial : (1:B) ∈ Ideal.span P)
  exact hz ((one_mul z).symm.trans e)

theorem strict_drop (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    [IsReduced A] {a : A} {x y : B} (hx : f a * x = 0) (hy : f a * y ≠ 0) :
    kills f (x + f a * y) < kills f x := by
  obtain ⟨d,hd⟩ := square_factor K a
  have eq (b : A) (hb : b ∈ kills f (x + f a * y)) :
      f b * (f a * y) = 0 := by
    change f b * (x + f a * y) = 0 at hb
    have e : f a * (x + f a * y) = f a * (f a * y) := by rw [mul_add,hx,zero_add]
    calc
      f b * (f a * y) = f b * (f (a * a * d) * y) := by rw [← hd]
      _ = f d * (f b * (f a * (f a * y))) := by rw [map_mul,map_mul]; ring
      _ = f d * (f a * (f b * (x + f a * y))) := by rw [← e,mul_left_comm (f b)]
      _ = 0 := by rw [hb,mul_zero,mul_zero]
  refine ⟨?_,?_⟩
  · intro b hb
    have hd' := eq b hb
    change f b * (x + f a * y) = 0 at hb
    rwa [mul_add,hd',add_zero] at hb
  · intro hl
    have he := eq a (hl hx)
    apply hy
    calc
      f a * y = f (a * a * d) * y := by rw [← hd]
      _ = f d * (f a * (f a * y)) := by rw [map_mul,map_mul]; ring
      _ = 0 := by rw [he,mul_zero]

theorem faithful_period (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    [IsReduced A] (hf : Function.Injective f) (hz : (0:B) ∈ P)
    (h : Ideal.span P = ⊤) (hp : ∀ x ∈ P, ∀ y ∈ P, ∀ a, x + f a * y ∈ P) :
    ∃ x ∈ P, Function.Injective (fun a ↦ f a * x) := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := wellFounded_lt.has_min (kills f '' P) ⟨_,0,hz,rfl⟩
  refine ⟨x,hx,?_⟩
  intro a b hab
  by_contra hn
  have hh : f (a-b) ≠ 0 := fun he ↦ hn (sub_eq_zero.mp (hf (he.trans (map_zero f).symm)))
  obtain ⟨y,hy,hne⟩ := test_nonzero h hh
  have he : f (a-b) * x = 0 := by rw [map_sub,sub_mul]; exact sub_eq_zero.mpr hab
  exact hm _ ⟨_,hp x hx y hy (a-b),rfl⟩ (strict_drop K he hne)

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.InertiaAndFrobeniusOnTheRankOneQuotient
section


/-! # Linearity of inertia and surjectivity of Frobenius on subobjects -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}

open LineScalars
variable {U V : Y.subobjects}

omit [Normal ℚ_[p] F] in
theorem unramified_linear (b : Y.X.H) (hb : b.val.restrictNormal Y.X.K = 1)
    (t : Y.X.K) (x : Y.X.V) : Y.X.op b (t • x) = t • Y.X.op b x := by
  have ht : Y.X.γ b (algebraMap Y.X.K Y.X.L t) = algebraMap Y.X.K Y.X.L t := by
    apply (algebraMap Y.X.L Y.X.E).injective
    rw [← Y.X.restricts,← IsScalarTower.algebraMap_apply,
      ← AlgEquiv.restrictNormal_commutes,hb]
    rfl
  rw [← sub_eq_zero,← Module.FaithfullyFlat.one_tmul_eq_zero_iff Y.X.K Y.X.V (A:=Y.X.L),
    TensorProduct.tmul_sub,sub_eq_zero]
  have h := congrArg (Y.X.descent b) (TensorProduct.smul_tmul t (1:Y.X.L) x)
  rw [Y.X.tensor,Y.X.tensor,map_one,Algebra.smul_def,mul_one,ht] at h
  rw [← h,← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]

theorem onto_subobject (V : Y.subobjects) (x : Y.X.V) (hx : x ∈ V.val) :
    ∃ y ∈ V.val, Y.X.φ y = x := by
  have h : Y.period.fixed V.val := V.2.2.1.1
  have hi := Y.period.part_injective h
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  have he : Y.period.t y.val = x := congrArg Subtype.val hy
  rw [Y.period.power] at he
  let d := Y.period.f * Y.period.k - 1
  have hd : Y.period.f * Y.period.k = d+1 := (Nat.succ_pred_eq_of_pos
    (Nat.mul_pos Y.period.residue (Nat.pos_of_ne_zero Y.period.positive))).symm
  rw [hd,Function.iterate_succ_apply'] at he
  exact ⟨_,Y.period.repeated h d _ y.property,he⟩

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RationalityOfTheScalarOnEachSemistableLine
section


/-! # Rationality of the scalar on a semistable line with coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}

open LineScalars
variable {U V : Y.subobjects} {b : I →* Y.X.H} {ρ : I →* F}

/-- A period map, extended linearly off the larger subobject. On that
subobject this is the comparison on the quotient, evaluated on a
fixed basis of the Galois line. -/
structure PeriodMap (Y : Description κ ν Φ M)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ρ : I →* F) (b : I →* Y.X.H)
    (U V : Y.subobjects) where
  j : Y.X.K →ₐ[ℚ_[p]] R
  read : Y.X.V →+ Polynomial (F ⊗[ℚ_[p]] R)
  kill : ∀ x ∈ U.val, read x = 0
  base : ∀ (t : Y.X.K) x, read (t • x) =
    Polynomial.C (1 ⊗ₜ[ℚ_[p]] j t) * read x
  coeff : ∀ x ∈ V.val, ∀ a : Y.X.E, read (Y.X.act a x) =
    Polynomial.C (algebraMap F _ (algebraMap Y.X.E F a)) * read x
  basis : ∃ x ∈ V.val, IsUnit (read x)
  equivariant : ∀ i, ∀ x ∈ V.val, read (Y.X.op (b i) x) =
    Polynomial.C (algebraMap F _ (ρ i)) * semistable F (S i) (c i) (read x)

variable (Z : Y.PeriodMap S c ρ b U V)

def PeriodMap.frame (h : U ≤ V)
    (hd : finrank Y.X.K V.val = finrank Y.X.K U.val + finrank ℚ_[p] Y.X.E) :
    Frame U.val V.val Y.X.act (embed F Y.X.E Z.j) where
  injective := embed_injective Z.j
  le := h
  dim := hd
  coeff := V.2.1.1
  f := Z.read
  kill := Z.kill
  smul := by
    intro t x
    rw [Z.base,Algebra.TensorProduct.algebraMap_apply,embed_tmul,map_one]
    rfl
  linear := by intro x hx a; rw [Z.coeff _ hx,embed_coeff]
  unit := Z.basis

def PeriodMap.line (h : U ≤ V)
    (hd : finrank Y.X.K V.val = finrank Y.X.K U.val + finrank ℚ_[p] Y.X.E)
    (hb : ∀ i, (b i).val.restrictNormal Y.X.K = 1) : Y.OnLine S c ρ b U V where
  read := Z.read
  kill := Z.kill
  linear := Z.coeff
  basis := Z.basis
  stable := fun t ↦ V.2.1.2 (b t)
  equivariant := Z.equivariant
  scalar := by
    intro i
    haveI : IsGalois ℚ_[p] Y.X.K := {}
    have hg : Frame.Preserves U.val V.val Y.X.act (Y.X.op (b i)) (1 : Y.X.K ≃ₐ[ℚ_[p]] Y.X.K) :=
      ⟨U.2.1.2 _,V.2.1.2 _,Y.X.coeff_op _,unramified_linear _ (hb i)⟩
    have hf : Frame.Preserves U.val V.val Y.X.act Y.X.φ Y.X.σ :=
      ⟨U.2.2.1.1,V.2.2.1.1,Y.X.coeff_frob,Y.X.semi⟩
    exact (Z.frame h hd).rational hg hf Y.X.cyclic (onto_subobject V) (Y.X.frob _).symm

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SubobjectsAndTheirRankOneComparisonMaps
section


/-! # Rank one comparison maps on the coefficient subobjects -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}

structure Comparisons (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G) (ψ : G →* ℚ_[p]ˣ)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R) where
  characters : CharacterPeriods.Table S c u₁ ψ F (finrank ℚ_[p] Y.X.E)
  restrict : I →* Y.X.H
  locally : IsLocallyConstant restrict
  unramified : ∀ t, (restrict t).val.restrictNormal Y.X.K = 1
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  objects : Y.subobjects ≃o {V : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Weil.Stable model V}
  dimension : ∀ C : Y.subobjects, finrank Y.X.K C.val =
    finrank ℚ_[p] Y.X.E * finrank Y.X.E (objects C).val
  line : ∀ (C D : Y.subobjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (objects D).val = finrank Y.X.E (objects C).val + 1 →
    Weil.ByScalar model (objects C).val (objects D).val δ →
    let χ := (algebraMap Y.X.E F).toMonoidHom.comp δ
    characters.recorded χ ∧
    (∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) = characters.level χ j) ∧
    Nonempty (Y.PeriodMap S c (χ.comp u₁) restrict C D)

def Comparisons.correspondence (D : Y.Comparisons s u₁ ψ S c)
    (hf : SameFixed S) (ht : TatePeriod S (fun g ↦ ψ (u₁ g)))
    (he : ∀ t, ε t = (scalarCyc F ψ (u₁ t))⁻¹) : Y.Correspondence s u₁ ε where
  characters := D.characters.data hf ht he
  restrict := D.restrict
  model := D.model
  realizes := D.realizes
  objects := D.objects
  dimension := D.dimension
  line := by
    intro C B δ h hd hδ
    let χ := (algebraMap Y.X.E F).toMonoidHom.comp δ
    obtain ⟨hr,hl,⟨Z⟩⟩ := D.line C B δ h hd hδ
    have hn : finrank Y.X.K B.val = finrank Y.X.K C.val + finrank ℚ_[p] Y.X.E := by
      rw [D.dimension,D.dimension,hd,mul_add,mul_one]
    let X := Z.line h hn D.unramified
    have hx : D.characters.action χ = X.realized :=
      D.characters.action_of_period hf hr (X.basis_action D.locally)
    refine ⟨hr,hl,fun t ↦ ⟨X.entry t,?_,(X.scalar t).choose_spec⟩⟩
    change algebraMap Y.X.E F (X.entry t) = D.characters.action χ t
    rw [hx]
    rfl

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AFieldOfDefinitionForPeriodMatricesAndTheirInverses
section



/-! # Finite supports for scalar coefficients in a period matrix -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type w}
    [Fintype ι] [DecidableEq ι]

def includeField (E : IntermediateField k F) (R : Type u) [CommRing R] [Algebra k R] :
    E ⊗[k] R →+* F ⊗[k] R :=
  (Algebra.TensorProduct.map E.val (AlgHom.id k R)).toRingHom

theorem includeField_tmul (a : E) (r : R) :
    includeField E R (a ⊗ₜ[k] r) = a.val ⊗ₜ[k] r := by
  change Algebra.TensorProduct.map _ _ _ = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl

theorem includeField_injective (E : IntermediateField k F) (R : Type u)
    [CommRing R] [Algebra k R] : Function.Injective (includeField E R) :=
  TensorProduct.map_injective_of_flat_flat E.val.toLinearMap (AlgHom.id k R).toLinearMap
    E.val.injective Function.injective_id

theorem finite_tensor_support (x : F ⊗[k] R) :
    ∃ S : Finset F, ∀ E : IntermediateField k F, (∀ a ∈ S, a ∈ E) →
      ∃ y, includeField E R y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun _ _ ↦ ⟨0,map_zero _⟩⟩
  | tmul a r =>
    exact ⟨{a},fun _ h ↦ ⟨(⟨a,h a (Finset.mem_singleton_self _)⟩ : _) ⊗ₜ[k] r,
      includeField_tmul _ _⟩⟩
  | add x y hx hy =>
    obtain ⟨S,hS⟩ := hx
    obtain ⟨T,hT⟩ := hy
    refine ⟨S ∪ T,?_⟩
    intro E h
    obtain ⟨a,rfl⟩ := hS E (fun i hi ↦ h i (Finset.mem_union_left T hi))
    obtain ⟨b,rfl⟩ := hT E (fun i hi ↦ h i (Finset.mem_union_right S hi))
    exact ⟨a+b,map_add _ _ _⟩

theorem finite_matrix_support (M : Matrix ι ι (F ⊗[k] R)) :
    ∃ S : Finset F, ∀ E : IntermediateField k F, (∀ a ∈ S, a ∈ E) →
      ∃ N, (includeField E R).mapMatrix N = M := by
  choose S hS using fun i j ↦ finite_tensor_support (M i j)
  refine ⟨Finset.univ.biUnion (fun i ↦ Finset.univ.biUnion (S i)),?_⟩
  intro E h
  choose N hN using fun i j ↦ hS i j E (fun a ha ↦ h a
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩))
  exact ⟨Matrix.of N,Matrix.ext hN⟩

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end
