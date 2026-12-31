import CoreBatch00312
import CoreBatch10362
import CoreBatch10327
import CoreBatch10325
import CoreBatch10371
import CoreBatch00270


-- Positive.SeparatingTheCoefficientEmbeddings
section



/-! # Elementary interpolation on the coefficient embeddings of a local field -/
noncomputable section
namespace BUFM.Periods.LubinTate
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type u} {M : Type v} {F : Type w} [Field k] [Field M] [Field F]
    [Algebra k M] [Algebra k F]

def evaluate (k M F : Type*) [Field k] [Field M] [Field F] [Algebra k M] [Algebra k F] :
    (F ⊗[k] M) →ₐ[F] ((M →ₐ[k] F) → F) :=
  Pi.algHom F (fun _ ↦ F) fun s ↦
    Algebra.TensorProduct.lift (AlgHom.id F F) s fun _ _ ↦ Commute.all _ _

theorem eval_tmul (x : F) (a : M) (s : M →ₐ[k] F) :
    evaluate k M F (x ⊗ₜ[k] a) s = x * s a := by
  change Algebra.TensorProduct.lift (AlgHom.id F F) s (fun _ _ ↦ Commute.all _ _)
    (x ⊗ₜ[k] a) = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

theorem distinguish {s t : M →ₐ[k] F} (h : t ≠ s) :
    ∃ x : F ⊗[k] M, evaluate k M F x s = 1 ∧ evaluate k M F x t = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, s a ≠ t a := by
    by_contra! hx
    exact h (AlgHom.ext fun a ↦ (hx a).symm)
  let c := (s a - t a)⁻¹
  refine ⟨c ⊗ₜ[k] a - (c*t a) ⊗ₜ[k] (1 : M),?_,?_⟩
  · rw [map_sub,Pi.sub_apply,eval_tmul,eval_tmul,map_one,mul_one,← mul_sub]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr ha)
  rw [map_sub,Pi.sub_apply,eval_tmul,eval_tmul,map_one,mul_one,sub_self]

end BUFM.Periods.LubinTate

end
end


-- Positive.CoordinateIdempotentsOfTheCoefficientAlgebra
section


/-! # Constructing every coordinate idempotent of the scalar extension -/
noncomputable section
namespace BUFM.Periods.LubinTate
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type u} {M : Type v} {F : Type w} [Field k] [Field M] [Field F]
    [Algebra k M] [Algebra k F]

variable [FiniteDimensional k M]

theorem isolate (s : M →ₐ[k] F) :
    ∃ x : F ⊗[k] M, ∀ t, evaluate k M F x t = if s = t then 1 else 0 := by
  have h (t : M →ₐ[k] F) :
      ∃ x : F ⊗[k] M, evaluate k M F x s = 1 ∧ (s ≠ t → evaluate k M F x t = 0) := by
    by_cases e : s = t
    · exact ⟨1,by simp,fun hn ↦ (hn e).elim⟩
    obtain ⟨x,hx,ht⟩ := distinguish (Ne.symm e)
    exact ⟨x,hx,fun _ ↦ ht⟩
  choose x hx ht using h
  refine ⟨∏ t, x t,fun t ↦ ?_⟩
  rw [map_prod,Finset.prod_apply]
  split
  · subst t
    simp only [hx,Finset.prod_const_one]
  · next he => exact Finset.prod_eq_zero (Finset.mem_univ t) (ht t he)

theorem onto : Function.Surjective (evaluate k M F) := by
  intro b
  choose x hx using (isolate (k:=k) (M:=M) (F:=F))
  refine ⟨∑ t, b t • x t,?_⟩
  funext s
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,hx,smul_eq_mul,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end BUFM.Periods.LubinTate

end
end


-- Positive.TheSplitCoefficientAlgebra
section


/-! # Splitting the coefficient algebra and its action after scalar extension -/
noncomputable section
namespace BUFM.Periods.LubinTate
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type u} {M : Type v} {F : Type w} [Field k] [Field M] [Field F]
    [Algebra k M] [Algebra k F]

variable [FiniteDimensional k M] [Algebra.IsSeparable k M] [IsAlgClosed F]

def coordinates (k M F : Type*) [Field k] [Field M] [Field F] [Algebra k M] [Algebra k F]
    [FiniteDimensional k M] [Algebra.IsSeparable k M] [IsAlgClosed F] :
    (F ⊗[k] M) ≃ₐ[F] ((M →ₐ[k] F) → F) := by
  have h : finrank F (F ⊗[k] M) = finrank F ((M →ₐ[k] F) → F) := by
    rw [finrank_baseChange,finrank_pi,AlgHom.card]
  refine AlgEquiv.ofBijective (evaluate k M F) ⟨?_,onto⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f:=(evaluate k M F).toLinearMap)).mpr onto

def vector (s : M →ₐ[k] F) : F ⊗[k] M :=
  (coordinates k M F).symm (Pi.single s 1)

theorem read_vector (s t : M →ₐ[k] F) :
    coordinates k M F (vector s) t = if t = s then 1 else 0 := by
  rw [vector,AlgEquiv.apply_symm_apply]
  simp [Pi.single_apply]

theorem vector_ne (s : M →ₐ[k] F) : vector s ≠ 0 := by
  intro he
  have h := read_vector s s
  rw [he,map_zero,Pi.zero_apply,if_pos rfl] at h
  exact zero_ne_one h

theorem scalar_on (s : M →ₐ[k] F) (x : F ⊗[k] M) (a : M) :
    coordinates k M F ((1 ⊗ₜ[k] a) * x) s = s a * coordinates k M F x s := by
  rw [map_mul,Pi.mul_apply]
  change evaluate k M F (1 ⊗ₜ[k] a) s * _ = _
  rw [eval_tmul,one_mul]

end BUFM.Periods.LubinTate

end
end


-- Positive.ReducednessOfTheTensorOfCoefficientFields
section



/-! # Separability and the absence of nilpotents in the comparison algebra -/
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

theorem reduced_tensor (k K E : Type*) [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [FiniteDimensional k E] [Algebra.IsSeparable k E] :
    IsReduced (K ⊗[k] E) := by
  let F := AlgebraicClosure K
  let f := IsScalarTower.toAlgHom k K F
  let g := AlgHom.id k E
  let a : K ⊗[k] E →ₐ[k] F ⊗[k] E := Algebra.TensorProduct.map f g
  have hi : Function.Injective a :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap f.injective g.injective
  let c := LubinTate.coordinates k E F
  constructor
  intro z hz
  apply hi
  apply c.injective
  rw [map_zero,map_zero]
  exact IsReduced.eq_zero _ ((hz.map a).map c)

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.UnitsOnAFiniteDimensionalComparisonLine
section


/-! # A spanning comparison on a quotient of the right dimension gives a unit -/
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

theorem unit_of_span [Algebra K A] [FiniteDimensional K A] [IsReduced A]
    (hf : Function.Injective f) (g : W →+ B) (hu : U ≤ V)
    (hk : ∀ x ∈ U, g x = 0)
    (hs : ∀ t x, g (t • x) = f (algebraMap K A t) * g x)
    (hm : ∀ y ∈ V, ∀ a : A, ∃ z ∈ V, g z = f a * g y)
    (hd : finrank K V = finrank K U + finrank K A)
    (ht : Ideal.span (g '' (V : Set W)) = ⊤) :
    ∃ x ∈ V, IsUnit (g x) := by
  have hp : ∀ x ∈ g '' (V : Set W), ∀ y ∈ g '' (V : Set W), ∀ a,
      x + f a * y ∈ g '' (V : Set W) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a
    obtain ⟨z,hz,ez⟩ := hm y hy a
    exact ⟨_,V.add_mem hx hz,by rw [map_add,ez]⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hin⟩ := faithful_period (P:=g '' (V : Set W)) K hf ⟨0,V.zero_mem,map_zero g⟩ ht hp
  letI := (f.comp (algebraMap K A)).toAlgebra
  let l : W →ₗ[K] B := {
    toAddHom := g
    map_smul' := fun t v ↦ (hs t v).trans (Algebra.smul_def t (g v)).symm }
  let b : A →ₗ[K] B := {
    toFun := fun a ↦ f a * g x
    map_add' := by intro a z; rw [map_add,add_mul]
    map_smul' := by
      intro t a
      rw [Algebra.smul_def,map_mul,mul_assoc,Algebra.smul_def]
      rfl }
  have hr : LinearMap.range b ≤ V.map l := by
    rintro _ ⟨a,rfl⟩
    exact hm x hx a
  have eq := (exact_dimension U V hu l b hk hr hin hd).2
  have hl : Ideal.span (g '' (V : Set W)) ≤ Ideal.span {g x} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    have hmem : g y ∈ LinearMap.range b := eq.le ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩ := hmem
    exact Ideal.mem_span_singleton.mpr ⟨f a,ha.symm.trans (mul_comm _ _)⟩
  refine ⟨x,hx,isUnit_of_dvd_one ?_⟩
  exact Ideal.mem_span_singleton.mp (hl (by rw [ht]; trivial : (1:B) ∈ Ideal.span (g '' (V : Set W))))

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.ExtendingTheSpanningMapOnASubquotient
section


/-! # Extending a comparison defined on the larger of two subobjects -/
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

theorem extend_generating [FiniteDimensional k E] [Algebra.IsSeparable k E]
    (hi : Function.Injective i) (g : V →+ B) (hu : U ≤ V)
    (hk : ∀ x : V, x.val ∈ U → g x = 0)
    (hs : ∀ (t : K) (x : V), g (t • x) = i (algebraMap K _ t) * g x)
    (he : ∀ (x : V) (a : E), ∃ y : V, g y = i (1 ⊗ₜ[k] a) * g x)
    (hd : finrank K V = finrank K U + finrank k E)
    (ht : Ideal.span (Set.range g) = ⊤) :
    ∃ G : W →+ B, (∀ x : V, G x = g x) ∧
      (∀ t x, G (t • x) = i (algebraMap K _ t) * G x) ∧
      ∃ x ∈ V, IsUnit (G x) := by
  obtain ⟨C,hc⟩ := V.exists_isCompl
  let r := V.linearProjOfIsCompl C hc
  let G := g.comp r.toAddMonoidHom
  have hg (x : V) : G x = g x := congrArg g (Submodule.linearProjOfIsCompl_apply_left hc x)
  have hb (t : K) (x : W) : G (t • x) = i (algebraMap K _ t) * G x := by
    change g (r (t • x)) = i _ * g (r x)
    rw [map_smul,hs]
  refine ⟨G,hg,hb,?_⟩
  haveI : IsReduced (K ⊗[k] E) := reduced_tensor k K E
  refine unit_of_span hi G hu ?_ hb ?_ (by rw [Module.finrank_baseChange,hd]) ?_
  · intro x hx
    exact (hg ⟨x,hu hx⟩).trans (hk _ hx)
  · intro y hy a
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨0,V.zero_mem,by simp⟩
    | tmul t a =>
      obtain ⟨z,hz⟩ := he ⟨y,hy⟩ a
      refine ⟨_,V.smul_mem t z.property,?_⟩
      rw [hb,hg,hz,← mul_assoc,← map_mul,Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,← hg]
      rfl
    | add a b ha hb =>
      obtain ⟨x,hx,ex⟩ := ha
      obtain ⟨z,hz,ez⟩ := hb
      exact ⟨_,V.add_mem hx hz,by rw [map_add,map_add,add_mul,ex,ez]⟩
  · apply top_unique
    rw [← ht]
    apply Ideal.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨x,x.property,hg x⟩

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end


-- Positive.ComparisonOnALineOverItsFiniteFieldOfDefinition
section




/-! # The comparison on a line over the original finite coefficient extension -/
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
variable {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}

open LineScalars
variable {U V : Y.subobjects} {b : I →* Y.X.H} {ρ : I →* F}

variable {δ : I →* Y.X.E}

/-- The comparison on V/U, written in a basis on the Galois side.
Surjectivity after extension of scalars means that its image generates
the period ring with coefficients as an ideal. -/
structure SpanningLine (Y : Description κ ν Φ M)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R) (δ : I →* Y.X.E) (b : I →* Y.X.H)
    (U V : Y.subobjects) where
  j : Y.X.K →ₐ[ℚ_[p]] R
  read : V.val →+ Polynomial (Y.X.E ⊗[ℚ_[p]] R)
  kill : ∀ x : V.val, x.val ∈ U.val → read x = 0
  base : ∀ (t : Y.X.K) (x : V.val), read (t • x) =
    Polynomial.C (1 ⊗ₜ[ℚ_[p]] j t) * read x
  coeff : ∀ (x : V.val) (a : Y.X.E),
    read ⟨Y.X.act a x,V.2.1.1 a _ x.property⟩ =
    Polynomial.C (algebraMap Y.X.E _ a) * read x
  generates : Ideal.span (Set.range read) = ⊤
  equivariant : ∀ (i : I) (x : V.val),
    read ⟨Y.X.op (b i) x,V.2.1.2 (b i) _ x.property⟩ =
    Polynomial.C (algebraMap Y.X.E _ (δ i)) * semistable Y.X.E (S i) (c i) (read x)

theorem SpanningLine.extended (D : Y.SpanningLine S c δ b U V) (h : U ≤ V)
    (hd : finrank Y.X.K V.val = finrank Y.X.K U.val + finrank ℚ_[p] Y.X.E) :
    ∃ G : Y.X.V →+ Polynomial (Y.X.E ⊗[ℚ_[p]] R), (∀ x : V.val, G x = D.read x) ∧
      (∀ (t : Y.X.K) x, G (t • x) = Polynomial.C (1 ⊗ₜ[ℚ_[p]] D.j t) * G x) ∧
      ∃ x ∈ V.val, IsUnit (G x) := by
  have he (t : Y.X.K) : embed Y.X.E Y.X.E D.j (algebraMap Y.X.K _ t) =
      Polynomial.C (1 ⊗ₜ[ℚ_[p]] D.j t) := by
    rw [Algebra.TensorProduct.algebraMap_apply,embed_tmul,map_one]
    rfl
  obtain ⟨G,hG,hb,hu⟩ := extend_generating (embed_injective (F:=Y.X.E) (E:=Y.X.E) D.j)
    D.read h D.kill (by intro t x; rw [he,D.base])
    (fun x a ↦ ⟨_,by rw [embed_coeff]; exact D.coeff x a⟩) hd D.generates
  exact ⟨G,hG,fun t x ↦ by rw [hb,he],hu⟩

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ObtainingThePeriodMapOverTheClosure
section


/-! # Scalar extension of the comparison on the given subquotient -/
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
variable {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}

open LineScalars
variable {U V : Y.subobjects} {b : I →* Y.X.H} {ρ : I →* F}

variable {δ : I →* Y.X.E}

theorem SpanningLine.period (D : Y.SpanningLine S c δ b U V) (h : U ≤ V)
    (hd : finrank Y.X.K V.val = finrank Y.X.K U.val + finrank ℚ_[p] Y.X.E) :
    Nonempty (Y.PeriodMap S c ((algebraMap Y.X.E F).toMonoidHom.comp δ) b U V) := by
  obtain ⟨G,hG,hb,x,hx,hu⟩ := D.extended h hd
  let T := enlarge ℚ_[p] Y.X.E F R
  let r := T.toAddMonoidHom.comp G
  have hr (y : Y.X.V) : r y = T (G y) := rfl
  refine ⟨⟨D.j,r,?_,?_,?_,⟨x,hx,hu.map T⟩,?_⟩⟩
  · intro y hy
    have e := (hG ⟨y,h hy⟩).trans (D.kill _ hy)
    rw [hr,show G y = 0 from e,map_zero]
  · intro t y
    rw [hr,hr,hb,map_mul,enlarge_right]
  · intro y hy a
    have e := (hG _).trans (D.coeff ⟨y,hy⟩ a)
    rw [hr,hr,show G (Y.X.act a y) = _ from e,← hG,map_mul,enlarge_left]
  · intro i y hy
    have e := (hG _).trans (D.equivariant i ⟨y,hy⟩)
    rw [hr,hr,show G (Y.X.op (b i) y) = _ from e,← hG,map_mul,enlarge_left,enlarge_action]
    rfl

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SubquotientComparisonWithSpanningPeriods
section



/-! # Finite coefficients suffice for the comparison on subobjects -/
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
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F]

structure SpanningComparison (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (F₀ : IntermediateField ℚ_[p] (A p))
    (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) where
  restrict : I →* Y.X.H
  locally : IsLocallyConstant restrict
  unramified : ∀ t, (restrict t).val.restrictNormal Y.X.K = 1
  continuous : ∀ i j, Continuous (fun g ↦ s (u₁ g) i j)
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  objects : Y.subobjects ≃o {V : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Weil.Stable model V}
  dimension : ∀ C : Y.subobjects, finrank Y.X.K C.val =
    finrank ℚ_[p] Y.X.E * finrank Y.X.E (objects C).val
  line : ∀ (C D : Y.subobjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (objects D).val = finrank Y.X.E (objects C).val + 1 →
    Weil.ByScalar model (objects C).val (objects D).val δ →
    (∃ w : (Y.X.E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d (δ.comp u₁) σ (w σ)) ∧
      ∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) =
        (Finset.univ.filter (fun i ↦ (j:ℤ) ≤ w i)).card) ∧
    Nonempty (Y.SpanningLine S c (δ.comp u₁) restrict C D)

def SpanningComparison.lines (D : Y.SpanningComparison s u₁ S c F₀ d) :
    Y.LineComparison s u₁ S c F₀ d where
  restrict := D.restrict
  locally := D.locally
  unramified := D.unramified
  continuous := D.continuous
  model := D.model
  realizes := D.realizes
  objects := D.objects
  dimension := D.dimension
  line := by
    intro U V δ h hd hδ
    obtain ⟨w,⟨Z⟩⟩ := D.line U V δ h hd hδ
    refine ⟨w,Z.period h ?_⟩
    rw [D.dimension,D.dimension,hd,mul_add,mul_one]

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SemistableSubobjectsWithTheirOriginalDegrees
section



/-! # Semistable subobjects with the original Hodge and Newton numbers -/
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
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F]

abbrev gradedObjects (Y : Description κ ν Φ M) :=
  {C : Submodule Y.X.K Y.X.V // Y.X.invariant C ∧ Y.period.weak C}

def toGraded (Y : Description κ ν Φ M) : Y.subobjects ≃o Y.gradedObjects :=
  Y.period.objects Y.X.invariant

omit [TopologicalSpace F] in
/-- The valuation used before division by the coefficient multiplicity
assigns value one to p. -/
theorem at_prime (Y : Description κ ν Φ M) :
    Y.period.absoluteValuation (p : F) = 1 := Y.period.normalized_at_p Y.degree

structure GradedComparison (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (F₀ : IntermediateField ℚ_[p] (A p))
    (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) where
  restrict : I →* Y.X.H
  locally : IsLocallyConstant restrict
  unramified : ∀ t, (restrict t).val.restrictNormal Y.X.K = 1
  continuous : ∀ i j, Continuous (fun g ↦ s (u₁ g) i j)
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  objects : Y.gradedObjects ≃o {V : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Weil.Stable model V}
  dimension : ∀ C : Y.gradedObjects, finrank Y.X.K C.val =
    finrank ℚ_[p] Y.X.E * finrank Y.X.E (objects C).val
  line : ∀ (C D : Y.gradedObjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (objects D).val = finrank Y.X.E (objects C).val + 1 →
    Weil.ByScalar model (objects C).val (objects D).val δ →
    (∃ w : (Y.X.E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d (δ.comp u₁) σ (w σ)) ∧
      ∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) =
        (Finset.univ.filter (fun i ↦ (j:ℤ) ≤ w i)).card) ∧
    Nonempty (Y.SpanningLine S c (δ.comp u₁) restrict (Y.toGraded.symm C) (Y.toGraded.symm D))

def GradedComparison.spanning (D : Y.GradedComparison s u₁ S c F₀ d) :
    Y.SpanningComparison s u₁ S c F₀ d where
  restrict := D.restrict
  locally := D.locally
  unramified := D.unramified
  continuous := D.continuous
  model := D.model
  realizes := D.realizes
  objects := Y.toGraded.trans D.objects
  dimension C := D.dimension (Y.toGraded C)
  line C D' := D.line (Y.toGraded C) (Y.toGraded D')

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ReflectingSubspacesThroughThePeriodAlgebra
section


/-! # Subspace membership is detected after tensoring with the period algebra -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

theorem generators (R : Type u) [CommRing R] [Algebra k R] (U : Submodule k W) :
    U.baseChange R = Submodule.span R ((TensorProduct.mk k R W 1) '' (U : Set W)) := by
  conv_lhs => rw [← Submodule.span_eq U, Submodule.baseChange_span]

theorem base_change_mem [Nontrivial R] (U : Submodule k W) (x : W) :
    (1 : R) ⊗ₜ[k] x ∈ U.baseChange R ↔ x ∈ U := by
  refine ⟨fun hx ↦ ?_, Submodule.tmul_mem_baseChange_of_mem _⟩
  have le : U.baseChange R ≤ LinearMap.ker (U.mkQ.baseChange R) := by
    rw [generators, Submodule.span_le]
    rintro _ ⟨y,hy,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,TensorProduct.mk_apply,LinearMap.baseChange_tmul,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hy,tmul_zero]
  have hf := LinearMap.mem_ker.mp (le hx)
  rw [LinearMap.baseChange_tmul, Module.FaithfullyFlat.one_tmul_eq_zero_iff,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hf
  exact hf

theorem base_change_order [Nontrivial R] {U U' : Submodule k W} :
    U.baseChange R ≤ U'.baseChange R ↔ U ≤ U' := by
  constructor
  · exact fun h x hx ↦ (base_change_mem (R:=R) U' x).mp (h
      (Submodule.tmul_mem_baseChange_of_mem 1 hx))
  intro h
  rw [generators, generators]
  exact Submodule.span_mono (Set.image_mono h)

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.SubspacesWithTheSameImageUnderComparison
section


/-! # Matched subspaces of two vector spaces over different fields -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

def Matched (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V)
    (U : Submodule k W) : Prop :=
  (C.baseChange R).map e.toLinearMap = U.baseChange R

def value (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (v : V) :=
  e (1 ⊗ₜ[K] v)

theorem Matched.left [Nontrivial R] (h : Matched e C U) (v : V) :
    value e v ∈ U.baseChange R ↔ v ∈ C := by
  unfold Matched at h
  rw [← h,Submodule.mem_map_equiv,value,LinearEquiv.symm_apply_apply,base_change_mem]

theorem Matched.span (h : Matched e C U) :
    U.baseChange R = Submodule.span R (value e '' (C : Set V)) := by
  unfold Matched at h
  rw [← h,generators,Submodule.map_span,Set.image_image]
  rfl

theorem Matched.order [Nontrivial R] {C' : Submodule K V} {U' : Submodule k W}
    (h : Matched e C U) (h' : Matched e C' U') : C ≤ C' ↔ U ≤ U' := by
  constructor
  · intro hc
    rw [← base_change_order (R:=R), h.span, h'.span]
    exact Submodule.span_mono (Set.image_mono hc)
  exact fun hu v hv ↦ (h'.left v).mp
    ((base_change_order (R:=R)).mpr hu ((h.left v).mpr hv))

theorem extension_rank (R : Type u) [CommRing R] [Nontrivial R] [Algebra k R]
    (U : Submodule k W) : finrank R (U.baseChange R) = finrank k U := by
  have hi : Function.Injective (U.subtype.baseChange R) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Flat.lTensor_preserves_injective_linearMap _ U.subtype_injective
  have he : U.baseChange R = LinearMap.range (U.subtype.baseChange R) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨1 ⊗ₜ[k] (⟨x,hx⟩ : U),LinearMap.baseChange_tmul _ _ _⟩
    rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a b.property
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  rw [he,LinearMap.finrank_range_of_inj hi,Module.finrank_baseChange]

theorem Matched.dimension [Nontrivial R] (h : Matched e C U) : finrank K C = finrank k U := by
  rw [← extension_rank R C,← extension_rank R U]
  unfold Matched at h
  rw [← h]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ReflectingStabilityInASemilinearComparison
section


/-! # Reflecting stability through the span of the period vectors -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

theorem stable_span {X : Type u} [AddCommGroup X] [Module R X]
    (T : X →+ X) (σ : R → R) (ht : ∀ a x, T (a • x) = σ a • T x)
    {S : Set X} (h : ∀ x ∈ S, T x ∈ S) :
    ∀ x ∈ Submodule.span R S, T x ∈ Submodule.span R S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a x _ hx => rw [ht]; exact Submodule.smul_mem _ _ hx

theorem Matched.stable [Nontrivial R] (h : Matched e C U)
    (f : V → V) (g : W → W) (T : (R ⊗[k] W) →+ (R ⊗[k] W))
    (σ : R → R) (ht : ∀ a x, T (a • x) = σ a • T x)
    (hf : ∀ x, T (value e x) = value e (f x))
    (hg : ∀ y, T (1 ⊗ₜ[k] y) = 1 ⊗ₜ[k] g y) :
    (∀ x ∈ C, f x ∈ C) ↔ ∀ y ∈ U, g y ∈ U := by
  constructor
  · intro hc y hy
    rw [← base_change_mem (R:=R),← hg,h.span]
    refine stable_span T σ ht ?_ _ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨f x,hc x hx,(hf x).symm⟩
    rw [← h.span,base_change_mem]
    exact hy
  intro hu x hx
  rw [← h.left,← hf,generators]
  refine stable_span T σ ht ?_ _ ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨g y,hu y hy,(hg y).symm⟩
  rw [← generators,h.left]
  exact hx

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheTensorCriterionForPreservingASubspace
section


/-! # The tensor criterion for stability under a linear or semilinear operator -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

def operate (σ : R →ₐ[k] R) (g : W →ₗ[k] W) :=
  TensorProduct.map σ.toLinearMap g

theorem operate_tmul (σ : R →ₐ[k] R) (g : W →ₗ[k] W) (x : R) (y : W) :
    operate σ g (x ⊗ₜ[k] y) = σ x ⊗ₜ[k] g y :=
  TensorProduct.map_tmul _ _ _ _

theorem operate_semi (σ : R →ₐ[k] R) (g : W →ₗ[k] W) (a : R) (x : R ⊗[k] W) :
    operate σ g (a • x) = σ a • operate σ g x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul b y => rw [smul_tmul',operate_tmul,operate_tmul,smul_tmul',
      smul_eq_mul,smul_eq_mul,map_mul]
  | add _ _ h h' => rw [smul_add,map_add,h,h',map_add,smul_add]

theorem Matched.operator [Nontrivial R] (h : Matched e C U)
    (f : V → V) (σ : R →ₐ[k] R) (g : W →ₗ[k] W)
    (hf : ∀ x, operate σ g (value e x) = value e (f x)) :
    (∀ x ∈ C, f x ∈ C) ↔ ∀ y ∈ U, g y ∈ U := by
  refine h.stable f g (operate σ g).toAddMonoidHom σ (operate_semi σ g) hf ?_
  intro y
  exact (operate_tmul σ g 1 y).trans (by rw [map_one])

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.RationalSubspacesBeforeCoefficientAndGaloisDescent
section


/-! # Subspaces over the rational base before adding coefficients or descent -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

def scalarOp (k : Type v) [Field k] [Algebra k E] (ι : Type u) (a : E) :
    (ι → E) →ₗ[k] (ι → E) :=
  (LinearMap.lsmul E (ι → E) a).restrictScalars k

def matrixOp (k : Type v) [Field k] [Algebra k E] (r : G →* Matrix ι ι E)
    (g : G) : (ι → E) →ₗ[k] (ι → E) :=
  (r g).mulVecLin.restrictScalars k

def invariant (f : E → V → V) (d : H → V → V) (C : Submodule K V) :=
  (∀ a, ∀ x ∈ C, f a x ∈ C) ∧ (∀ j, ∀ x ∈ C, d j x ∈ C)

def overKernel (π : G →* H) (r : G →* Matrix ι ι E) (U : Submodule k (ι → E)) :=
  ∀ g, π g = 1 → ∀ x ∈ U, r g *ᵥ x ∈ U

/-- The usual comparison on the ambient representation. The two
subspace assertions concern only the rational representation over
the field where it is semistable. No stability under the extra
coefficients or descent is part of these two assertions. -/
structure Rational (k : Type v) [Field k] [Algebra k E]
    (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    (f : E → V → V) (d : H → V → V)
    (r : G →* Matrix ι ι E) (weak : Submodule K V → Prop) where
  π : G →* H
  onto : Function.Surjective π
  σ : G → R →ₐ[k] R
  e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))
  coefficients : ∀ a x, operate (AlgHom.id k R) (scalarOp k ι a) (value e x) = value e (f a x)
  descent : ∀ g x, operate (σ g) (matrixOp k r g) (value e x) = value e (d (π g) x)
  admissible : ∀ C, weak C → ∃ U : Submodule k (ι → E), Matched e C U
  subrepresentation : ∀ U : Submodule k (ι → E), overKernel π r U →
    ∃ C, weak C ∧ Matched e C U

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.RecoveringCoefficientsAndDescentFromRationalSubspaces
section


/-! # Recovering coefficients and the full Galois action from rational subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

namespace Rational
variable {f : E → V → V} {d : H → V → V} {r : G →* Matrix ι ι E}
    {weak : Submodule K V → Prop} (D : Rational k R f d r weak)
    [Nontrivial R] {M : Submodule k (ι → E)}

theorem coefficient (h : Matched D.e C M) (a : E) :
    (∀ x ∈ C, f a x ∈ C) ↔ ∀ y ∈ M, a • y ∈ M :=
  h.operator (f a) (AlgHom.id k R) (scalarOp k ι a) (D.coefficients a)

theorem action (h : Matched D.e C M) (g : G) :
    (∀ x ∈ C, d (D.π g) x ∈ C) ↔ ∀ y ∈ M, r g *ᵥ y ∈ M :=
  h.operator (d (D.π g)) (D.σ g) (matrixOp k r g) (D.descent g)

theorem descend (h : Matched D.e C M) (hi : invariant f d C) :
    ∃ U : Submodule E (ι → E), Stable r U ∧ U.restrictScalars k = M := by
  let U : Submodule E (ι → E) :=
    { carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      smul_mem' := fun a _ he ↦ (D.coefficient h a).mp (hi.1 a) _ he }
  exact ⟨U,fun g ↦ (D.action h g).mp (hi.2 (D.π g)),rfl⟩

theorem ascend {U : Submodule E (ι → E)} (h : Matched D.e C (U.restrictScalars k))
    (hu : Stable r U) : invariant f d C := by
  refine ⟨fun a ↦ (D.coefficient h a).mpr (fun _ hu ↦ U.smul_mem a hu),fun j ↦ ?_⟩
  obtain ⟨g,rfl⟩ := D.onto j
  exact (D.action h g).mpr (hu g)

end Rational
end BUFM.Periods.Weil.RationalDescent

end
end
