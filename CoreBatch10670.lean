import RedGVariableJets
import BUFM.SeriesCoordinates
import BUFM.SeriesPresentation
import CoreBatch10613
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Divisibility.Units
import CoreBatch10601
import CoreBatch10653
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.Basic


-- RedGLinearCone
section

/-! # Completing homogeneous Frobenius variables preserves each linear component -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {I : Ideal R} {M : Matrix ι ι R}

theorem linear_dilates (g : OnePoly ι R →+* B)
    (hg : linearEquations I M ≤ RingHom.ker g) :
    linearEquations I M ≤ RingHom.ker (dilated g) := by
  obtain ⟨hi,hc⟩ := (linear_test g).mp hg
  have h : (dilated g).comp MvPolynomial.C = Polynomial.C.comp (g.comp MvPolynomial.C) :=
    RingHom.ext (dilated_C g)
  rw [linear_test,h,dilated_polyX]
  constructor
  · intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (hi hx),map_zero]
  change (Polynomial.X : Polynomial B) • Polynomial.C.mapMatrix (g.mapMatrix (polyX ι R)) * Polynomial.C.mapMatrix ((g.comp MvPolynomial.C).mapMatrix M) =
    Polynomial.C.mapMatrix ((g.comp MvPolynomial.C).mapMatrix M) * _
  rw [smul_mul_assoc,mul_smul_comm,(hc.map Polynomial.C.mapMatrix).eq]

theorem linear_no_split [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] :
    NoSplit (includePolys (ι × ι) R) (linearEquations I M) := by
  haveI := (Geometry.Arbitrary.commutative.complete R (ι × ι)).1
  intro W hw hn
  refine scaling_prime variable_jets ?_ hw ?_ (linear_dilates _
    (by rw [Ideal.mk_ker]; exact hw.1.2)) hn
  · rw [vertex,Ideal.span_le,Set.range_subset_iff]
    exact Series.variable_mem
  rw [vertex,Ideal.map_span,← Set.range_comp,vertex]

end BUFM.TameGeometry.Direct
end


end


-- RedGNestedSeries
section



/-! # Separating the completed Frobenius and inertia coordinates -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Series MvPowerSeries Geometry.Arbitrary
theorem free_equiv [IsLocalRing R] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal B) B]
    [Finite (ResidueField R)] [Finite (ResidueField B)] {σ : Type u}
    {b : A →+* R} {c : A →+* B} {x : σ → R} {y : σ → B}
    (hr : FreeVars b x) (hs : FreeVars c y) :
    ∃ e : R ≃+* B, e.toRingHom.comp b = c ∧ ∀ i, e (x i) = y i := by
  obtain ⟨f,⟨hb,hx⟩,_⟩ := hr.eval B c y hs.small
  obtain ⟨g,⟨hc,hy⟩,_⟩ := hs.eval R b x hr.small
  have hfg : f.comp g = RingHom.id B := by
    apply (hs.eval B c y hs.small).unique _ ⟨rfl,fun _ ↦ rfl⟩
    exact ⟨by rw [RingHom.comp_assoc,hc,hb],fun i ↦ by rw [RingHom.comp_apply,hy,hx]⟩
  have hgf : g.comp f = RingHom.id R := by
    apply (hr.eval R b x hr.small).unique _ ⟨rfl,fun _ ↦ rfl⟩
    exact ⟨by rw [RingHom.comp_assoc,hb,hc],fun i ↦ by rw [RingHom.comp_apply,hx,hy]⟩
  exact ⟨RingEquiv.ofRingHom f g hfg hgf,hb,hx⟩

def cellEquiv (ι : Type u) : Cells ι ≃ ((ι × ι) ⊕ (ι × ι)) where
  toFun c := if c.1 then .inr c.2 else .inl c.2
  invFun := Sum.elim (fun i ↦ (false,i)) (fun i ↦ (true,i))
  left_inv := by rintro ⟨(_|_),i⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem nest [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] :
    ∃ e : Single ι (Single ι A) ≃+* AmbientRing ι A,
      e.toRingHom.comp ((coefficient ι (Single ι A)).comp (coefficient ι A)) = base ι A ∧
      (∀ i, e (X i) = X (false,i)) ∧
      ∀ i, e (coefficient ι (Single ι A) (X i)) = X (true,i) := by
  obtain ⟨_,_⟩ := commutative.complete A (ι × ι)
  obtain ⟨_,_⟩ := commutative.complete (Single ι A) (ι × ι)
  obtain ⟨_,_⟩ := commutative.complete A (Cells ι)
  haveI := Polar.residue_series (Λ:=A) (τ:=ι × ι)
  haveI := Polar.residue_series (Λ:=Single ι A) (τ:=ι × ι)
  haveI := Polar.residue_series (Λ:=A) (τ:=Cells ι)
  obtain ⟨e,he,h⟩ := free_equiv
    (((free_indets A (ι × ι)).extend (ι × ι)).reindex (cellEquiv ι)) (free_indets A (Cells ι))
  exact ⟨e,he,fun i ↦ h (false,i),fun i ↦ h (true,i)⟩

end BUFM.TameGeometry.Direct
end


end


-- RedGPairModel
section

/-! # Flat partial polynomial presentation without component splitting -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem flat_after_equiv {f : R →+* B} (hf : Geometry.Flat f) (e : B ≃+* A) :
    Geometry.Flat (e.toRingHom.comp f) := by
  letI := f.toAlgebra
  letI := (e.toRingHom.comp f).toAlgebra
  haveI : Module.Flat R B := hf
  let a : B ≃ₐ[R] A := AlgEquiv.ofRingEquiv (f:=e) (fun _ ↦ rfl)
  exact Module.Flat.of_linearEquiv a.symm.toLinearEquiv

theorem noSplit_after_equiv {f : R →+* B} {I : Ideal R} (hf : NoSplit f I) (e : B ≃+* A) :
    NoSplit (e.toRingHom.comp f) I := by
  intro W hw hn
  rw [← Ideal.map_map] at hn ⊢
  haveI := hf W hw (fun h ↦ hn (by rw [h,Ideal.map_top]))
  exact Ideal.map_isPrime_of_surjective e.surjective
    (((RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective).le.trans bot_le)

structure PairModel (j : OnePoly ι (Single ι A) →+* AmbientRing ι A) : Prop where
  flat : Geometry.Flat j
  noSplit (α : ι → A) : NoSplit j (pairIdeal α)
  constant : (j.comp MvPolynomial.C).comp (coefficient ι A) = base ι A
  frobenius : j.mapMatrix (polyX ι (Single ι A)) = mat (coords ι A) false
  generator : (j.comp MvPolynomial.C).mapMatrix (singleX ι A) = dev (coords ι A)

theorem pair_model [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] :
    ∃ j : OnePoly ι (Single ι A) →+* AmbientRing ι A, PairModel j := by
  obtain ⟨e,he,hx,hy⟩ := nest (ι:=ι) (A:=A)
  obtain ⟨_,_⟩ := Geometry.Arbitrary.commutative.complete A (ι × ι)
  let j := e.toRingHom.comp (includePolys (ι × ι) (Single ι A))
  have h (x : Single ι A) : j (MvPolynomial.C x) = e (coefficient ι (Single ι A) x) :=
    congrArg e (include_scalar (ι × ι) x)
  refine ⟨j,flat_after_equiv flat_include e,fun _ ↦ noSplit_after_equiv linear_no_split e,?_,?_,?_⟩
  · exact RingHom.ext fun a ↦ (h (coefficient ι A a)).trans (DFunLike.congr_fun he a)
  · exact Matrix.ext fun u v ↦ (congrArg e (include_var (u,v))).trans (hx (u,v))
  exact Matrix.ext fun u v ↦ (h (singleX ι A u v)).trans (hy (u,v))

end BUFM.TameGeometry.Direct
end


end


-- RedGPairMap
section

/-! # The partial polynomial ideal defines the required completed split scheme -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {α : ι → A} {j : OnePoly ι (Single ι A) →+* AmbientRing ι A}

theorem PairModel.test [IsDomain A] (H : PairModel j)
    (hq : 1 ≤ q) (hi : Function.Injective α) (hu : ∀ i, α i ^ (q-1) = 1)
    (f : AmbientRing ι A →+* B) :
    (pairIdeal α).map j ≤ RingHom.ker f ↔ splitType q α ≤ RingHom.ker f := by
  let g := (f.comp j).comp MvPolynomial.C
  have h : g.comp (coefficient ι A) = f.comp (base ι A) := by
    exact congrArg f.comp H.constant
  have he : g.mapMatrix (1+singleX ι A) = f.mapMatrix (inertia (coords ι A)) := by
    rw [map_add,map_one,inertia,map_add,map_one,← H.generator]
    rfl

  have hz : g ∘ coefficient ι A ∘ α = f ∘ base ι A ∘ α :=
    funext fun i ↦ DFunLike.congr_fun h (α i)
  have hx : (f.comp j).mapMatrix (polyX ι (Single ι A)) =
      f.mapMatrix (mat (coords ι A) false) := congrArg f.mapMatrix H.frobenius
  rw [Ideal.map_le_iff_le_comap]
  change pairIdeal α ≤ RingHom.ker (f.comp j) ↔ _
  rw [pairIdeal,linear_test,prescribed,charType,charIdeal_test,typePolynomial_map,hz,
    split_test hq hi hu,charIdeal_test,typePolynomial_map,commuteIdeal_test,hx,he]
  refine and_congr_right fun _ ↦ ?_
  rw [phi,map_add f.mapMatrix 1 (mat (coords ι A) false),map_one,add_mul,one_mul,mul_add,mul_one,add_right_inj]
  rfl

theorem PairModel.extends_pair [IsDomain A] (H : PairModel j)
    (hq : 1 ≤ q) (hi : Function.Injective α) (hu : ∀ i, α i ^ (q-1) = 1) :
    (pairIdeal α).map j = splitType q α := by
  have h (T : Ideal (AmbientRing ι A)) :
      (pairIdeal α).map j ≤ T ↔ splitType q α ≤ T := by
    simpa only [Ideal.mk_ker] using H.test hq hi hu (Ideal.Quotient.mk T)
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end BUFM.TameGeometry.Direct
end


end


-- RedGSplitOnly
section

/-! # Irreducibility of the completed split tame lifting ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

variable [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Nonempty ι]
    {α : ι → A}

theorem split_exists (q : ℕ) (hr : ∀ i, residue A (α i) = 1) :
    ∃ T, T ∈ (splitType q α).minimalPrimes := by
  let f := (residue A).comp (MvPowerSeries.constantCoeff (Cells ι) A)
  haveI := RingHom.ker_isPrime f
  have h : splitType q α ≤ RingHom.ker f := by
    have h₀ : f ∘ (MvPowerSeries.X : Cells ι → AmbientRing ι A) = fun _ ↦ 0 := by
      funext i
      rw [Function.comp_apply,RingHom.comp_apply,MvPowerSeries.constantCoeff_X,map_zero]
    have h₁ : f ∘ base ι A ∘ α = fun _ ↦ 1 := by
      funext i
      rw [Function.comp_apply,Function.comp_apply,RingHom.comp_apply,base,
        MvPowerSeries.constantCoeff_C,hr]
    rw [splitType,type_equations,h₀,typePolynomial_map,h₁,tame]
    have he (b) : mat (fun _ : Cells ι ↦ (0 : ResidueField A)) b = 0 := rfl
    simp only [he,typePolynomial,Polynomial.C_1,Finset.prod_const,Finset.card_univ]
    exact ⟨unipotent ⟨1,pow_one _⟩,by rw [add_zero,one_pow]⟩
  obtain ⟨T,hT,_⟩ := Ideal.exists_minimalPrimes_le h
  exact ⟨T,hT⟩

variable {j : OnePoly ι (Single ι A) →+* AmbientRing ι A}

omit [Finite (ResidueField A)] in
theorem PairModel.on_branch (H : PairModel j) (ha : Irreducible a) (hq : 1 ≤ q)
    (hi : Function.Injective α) (hr : ∀ i, residue A (α i) = 1) (hu : ∀ i, α i ^ (q-1) = 1)
    (hp : P ∈ (splitType q α).minimalPrimes) :
    ∃ (k : Type u) (_ : Field k) (f : OnePoly ι (Single ι A) →+* k),
      RingHom.ker f ∈ (pairIdeal α).minimalPrimes ∧
      Function.Injective ((f.comp MvPolynomial.C) ∘ coefficient ι A ∘ α) ∧
      (RingHom.ker f).map j = P := by
  haveI := hp.1.1
  have hz := horizontal_split ha hq hi hr hu hp
  rw [← H.extends_pair hq hi hu] at hp
  have hc := contract H.flat hp
  let k := FractionRing (AmbientRing ι A ⧸ P)
  let g := algebraMap (AmbientRing ι A ⧸ P) k
  have hg : Function.Injective g := IsFractionRing.injective _ _

  let t := g.comp (Ideal.Quotient.mk P)
  have ht : RingHom.ker t = P := by
    unfold t
    rw [RingHom.ker_comp_of_injective _ hg,Ideal.mk_ker]
  let f := t.comp j
  have he : RingHom.ker f = P.comap j := by
    change (RingHom.ker t).comap j = _
    rw [ht]
  refine ⟨k,inferInstance,f,he.symm ▸ hc,?_,?_⟩
  · change Function.Injective (t ∘ ((j.comp MvPolynomial.C).comp (coefficient ι A)) ∘ α)
    rw [H.constant]
    exact hg.comp ((injective_base hp.1.1 ha hz).comp hi)
  rw [he]
  exact (H.noSplit α).above hp hc le_rfl

theorem split_only (ha : Irreducible a) (hq : 1 ≤ q)
    (hi : Function.Injective α) (hr : ∀ i, residue A (α i) = 1) (hu : ∀ i, α i ^ (q-1) = 1) :
    ∃! P, P ∈ (splitType q α).minimalPrimes := by
  obtain ⟨j,H⟩ := pair_model (A:=A) (ι:=ι)
  obtain ⟨P,hP⟩ := split_exists q hr
  obtain ⟨k,_,f,hf,hf',he⟩ := H.on_branch ha hq hi hr hu hP
  refine ⟨P,hP,?_⟩
  intro Q hQ
  obtain ⟨K,_,g,hg,hg',he'⟩ := H.on_branch ha hq hi hr hu hQ
  rw [← he',← he,pair_only ha hr hg hf hg' hf']

#print axioms split_only

end BUFM.TameGeometry.Direct
end


end


-- RedGThorne
section

/-! # The two assertions of the tame matrix lifting theorem for every prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open MatrixTheorem
theorem case_two [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Nonempty ι]
    {α : ι → A} {a : A}
    (ha : Irreducible a) (hq : 1 < q) (hi : Function.Injective α)
    (hr : ∀ i, residue A (α i) = 1) (hu : ∀ i, α i ^ (q-1) = 1) :
    CaseTwo (allEquations q α) (base ι A a) (Fintype.card ι ^ 2) := by
  refine ⟨whole_type ha hq (Or.inr hi) ?_,single_on_quotient ?_⟩
  · rw [all_distinct]
    exact fun _ hp ↦ horizontal_split ha hq.le hi hr hu hp
  rw [all_distinct]
  exact split_only ha hq.le hi hr hu

theorem thorne (p : ℕ) [Fact p.Prime] : MatrixTheorem.Thorne.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ a q ha hq hc
  exact ⟨case_one ha hq.one_lt hc,fun _ hi hr hu ↦ case_two ha hq.one_lt hi hr hu⟩

#print axioms thorne

end BUFM.TameGeometry.Direct
end


end


-- RedSDivideEquation
section


/-! # Exact division of a characteristic equation by a parameter power -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {T A : Type u} [CommRing T] [CommRing A] [Algebra T A]

theorem divide_equation {t : T} (ht : IsUnit (algebraMap T A t))
    {n : ℕ} (c : ℕ → T) (hc : ∀ i < n, t^(n-i) ∣ c i)
    {z y : A} (hz : z = t • y)
    (he : z^n + (∑ i ∈ Finset.range n, c i • z^i) = 0) : IsIntegral T y := by
  have hh (i : ℕ) : ∃ a : T, i < n → c i = t^(n-i)*a := by
    by_cases h : i < n
    · obtain ⟨v,hv⟩ := hc i h
      exact ⟨v,fun _ ↦ hv⟩
    · exact ⟨0,fun e ↦ (h e).elim⟩
  choose u hu using hh
  apply integral_relation (n:=n) u
  apply (ht.pow n).mul_left_cancel
  rw [mul_zero,← map_pow,← Algebra.smul_def,smul_add,Finset.smul_sum]
  apply Eq.trans _ he
  rw [hz,smul_pow]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [smul_pow,hu _ (mem_range.mp hi),mul_smul,smul_comm (u i),
    ← mul_smul (t^(n-i)) (t^i),← pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSEval
section



/-! # Describing linear forms by generic geometric sections -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct
variable {R S V K : Type u} [CommRing R] [CommRing S] [CommRing V] [Field K]
  [Algebra R S] [Algebra R V] [Algebra S V] [IsScalarTower R S V]
  [Algebra R K] [Algebra S K] [IsScalarTower R S K]

theorem linear_as_evaluations (R S V K : Type u) [CommRing R] [CommRing S]
    [CommRing V] [Field K] [Algebra R S] [Algebra R V] [Algebra S V] [IsScalarTower R S V]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K] [IsAlgClosed K] [Algebra.Etale S V] :
    ∃ (I : Type u) (_ : Fintype I) (σ : I → V →ₐ[R] K),
      ∀ f : V →ₗ[S] S, ∃ c : I → K, ∀ v, algebraMap S K (f v) = ∑ i, σ i v * c i := by
  obtain ⟨I,_,⟨e⟩⟩ := etale_split K (K ⊗[S] V)
  let φ : V →ₐ[S] (I → K) := (e.restrictScalars S).toAlgHom.comp
    Algebra.TensorProduct.includeRight
  let σ := fun i ↦ ((Pi.evalAlgHom S (fun _ : I ↦ K) i).comp φ).restrictScalars R
  refine ⟨I,inferInstance,σ,fun f ↦ ?_⟩
  let ℓ := ((Algebra.linearMap S K).comp f).liftBaseChange K
  let p := ℓ.comp e.symm.toLinearMap
  refine ⟨fun i ↦ p (Pi.basisFun K I i),fun v ↦ ?_⟩
  have e₁ : p (φ v) = algebraMap S K (f v) := by
    change ℓ (e.symm (e ((1:K) ⊗ₜ[S] v))) = _
    rw [e.symm_apply_apply,LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  rw [← e₁, ← (Pi.basisFun K I).sum_repr (φ v),map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,Pi.basisFun_repr,smul_eq_mul]
  rfl

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSBound
section



/-! # A uniform algebraic denominator for the values of linear forms -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct
variable {R S V K : Type u} [CommRing R] [CommRing S] [CommRing V] [Field K]
  [Algebra R S] [Algebra R V] [Algebra S V] [IsScalarTower R S V]
  [Algebra R K] [Algebra S K] [IsScalarTower R S K]

theorem integral_bound [IsDomain R] [Algebra.Etale S V]
    [IsAlgClosed K] [Algebra.IsAlgebraic R K] (hi : Function.Injective (algebraMap S K))
    {ι : Type v} [Fintype ι] (f : ι → V →ₗ[S] S) :
    ∃ a : R, a ≠ 0 ∧ ∀ j v, IsIntegral R v → IsIntegral R (a • f j v) := by
  obtain ⟨I,_,σ,hσ⟩ := linear_as_evaluations R S V K
  choose c hc using fun j ↦ hσ (f j)
  let m : ι × I → K := fun p ↦ c p.1 p.2
  obtain ⟨a,ha,hm⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (univ.image m)
  refine ⟨a,ha,fun j v hv ↦ (isIntegral_algebraMap_iff hi).mp ?_⟩
  rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply R S,hc,Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [mul_left_comm,← Algebra.smul_def]
  exact (hv.map (σ i)).mul (hm _ (mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩))

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSMinimal
section




/-! # Minimal generating families have no relation with a unit coefficient -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]
  {ι : Type v} [Fintype ι] {b : ι → M}

def Minimal (T : Type u) [CommRing T] [Module T M] (b : ι → M) : Prop :=
  ∀ c : ι → T, ∑ i, c i • b i = 0 → ∀ i, ¬ IsUnit (c i)

theorem mem_of_unit_relation (N : Submodule T M) {c : ι → T}
    (hc : ∑ i, c i • b i = 0) (j : ι) (hu : IsUnit (c j))
    (h : ∀ i, i ≠ j → b i ∈ N) : b j ∈ N := by
  have he : ∑ i ∈ univ.erase j, c i • b i ∈ N :=
    N.sum_mem fun i hi ↦ N.smul_mem _ (h i (mem_erase.mp hi).1)
  have hh := Finset.sum_erase_add _ (fun i ↦ c i • b i) (mem_univ j)
  rw [hc] at hh
  have h' := N.neg_mem he
  rw [neg_eq_of_add_eq_zero_right hh] at h'
  obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp hu
  have h'' := N.smul_mem r h'
  rwa [← mul_smul,mul_comm,← hr,one_smul] at h''

theorem minimal_subset (T : Type u) [CommRing T] [Module T M] (s : Finset M)
    (hs : Submodule.span T (s:Set M) = ⊤) :
    ∃ t : Finset M, t ⊆ s ∧ Submodule.span T (t:Set M) = ⊤ ∧ Minimal T (fun i : t ↦ i.val) := by
  let P := s.powerset.filter fun t : Finset M ↦ Submodule.span T (t:Set M) = ⊤
  have hp : s ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩
  obtain ⟨t,ht,hmin⟩ := P.exists_min_image Finset.card ⟨s,hp⟩
  obtain ⟨ht',hsp⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht'
  refine ⟨t,hsub,hsp,fun c hc j hu ↦ ?_⟩
  let N := Submodule.span T (↑(t.erase j.val) : Set M)
  have hh (i : t) (hi : i ≠ j) : i.val ∈ N :=
    Submodule.subset_span (mem_erase.mpr ⟨fun h ↦ hi (Subtype.ext h),i.property⟩)
  have hn : N = ⊤ := by
    apply top_unique
    rw [← hsp]
    apply Submodule.span_le.mpr
    intro a ha
    let i : t := ⟨a,ha⟩
    change i.val ∈ N
    by_cases hij : i=j
    · rw [hij]
      exact mem_of_unit_relation N hc j hu hh
    · exact hh i hij
  exact not_le_of_gt (Finset.card_erase_lt_of_mem j.property)
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hn⟩))

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPureQuotient
section


/-! # Division by the radical preserves homogeneity after inverting the base parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

theorem pure_quotient (hx : IsUnit x) {a : Root d x} {s : ZMod d} (ha : Pure s a) :
    ∃ (j : ZMod d) (b : Root d x), Pure j b ∧ a = rad d x * b := by
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp hx
  refine ⟨_,_,((pure_rad d x).pow (d-1)).mul ((pure_const d x u).mul ha),?_⟩
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (NeZero.pos d),rad_pow,
    ← mul_assoc,← map_mul,← hu,map_one,one_mul]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSLift
section





/-! # Homogeneous lifts of nilpotent elements are divisible by the root parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
  {g : I → ZMod d}

open scoped TensorProduct

def Divisible (n d : ℕ) : Prop := ∀ i : ℕ, 0 < i → i ≤ n → i ∣ d

theorem Cover.vanish_of_equation (h : Cover x V) {n : ℕ} (hd : Divisible n d)
    {s : ZMod d} (hz : Pure s z.val) (c : ℕ → Root d x)
    (hc : ∀ i < n, reduce d x (c i) = 0)
    (he : z^n + (∑ i ∈ Finset.range n, c i • z^i) = 0) :
    ∃ w : Lat d x V, z = rad d x • w := by
  have hv := congrArg (lattice d x V).val he
  rw [map_add,map_sum,map_zero,map_pow] at hv
  simp only [map_smul,map_pow,Subalgebra.val_apply] at hv
  have hh := project_equation hz c hv
  obtain ⟨j,y,hy,eq⟩ := pure_quotient h.unit hz
  have ht : IsUnit (algebraMap (Root d x) (Ext d x V) (rad d x)) := by
    rw [ext_map,extend_rad]
    exact h.rad_unit d
  have hh' : IsIntegral (Root d x) y := by
    refine divide_equation ht _ ?_ ?_ hh
    · intro i hi
      exact cut_dvd (hd _ (Nat.sub_pos_of_lt hi) (Nat.sub_le n i)) s _ (hc i hi)
    · rw [Algebra.smul_def,ext_map,extend_rad]
      exact eq
  haveI := root_finite d x
  have hy' : IsIntegral R y := isIntegral_trans y hh'
  refine ⟨⟨y,Good.of_pure hy hy'⟩,Subtype.ext ?_⟩
  rw [lat_smul,extend_rad]
  exact eq

theorem Cover.nil_lift (h : Cover x V) (b : Basis I (Root d x) (Lat d x V))
    (hd : Divisible (Fintype.card I) d)
    {F : Type u} [Field F] [Algebra (Root d x) F]
    (hF : ∀ a : Root d x, algebraMap (Root d x) F a = 0 → reduce d x a = 0)
    {s : ZMod d} (hz : Pure s z.val) (hn : IsNilpotent ((1:F) ⊗ₜ[Root d x] z)) :
    ∃ w : Lat d x V, z = rad d x • w := by
  haveI := root_nontrivial d x
  obtain ⟨c,hc,he⟩ := nil_relation b z hn
  exact h.vanish_of_equation hd hz c (fun i hi ↦ hF _ (hc i hi)) he

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPushout
section



/-! # The image of a basis detects a pushout square -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct
variable {R S T W : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing W]
    [Algebra R S] [Algebra R T] [Algebra T W] [Algebra S W] [Algebra R W]
    [IsScalarTower R T W] [IsScalarTower R S W]

theorem pushout_basis {I : Type v} (b : Basis I R T) (c : Basis I S W)
    (h : ∀ i, algebraMap T W (b i) = c i) : Algebra.IsPushout R S T W := by
  let e := (b.baseChange S).equiv c (Equiv.refl I)
  have he : (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S T (1:S)) =
      (IsScalarTower.toAlgHom R T W).toLinearMap := by
    apply b.ext
    intro i
    change e ((1:S) ⊗ₜ[R] b i) = algebraMap T W (b i)
    rw [← Basis.baseChange_apply,h]
    exact Basis.equiv_apply _ _ _ _
  exact ⟨IsBaseChange.of_equiv e (fun x ↦ DFunLike.congr_fun he x)⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSSquare
section



/-! # Pushouts and scalar towers after localization at a single element -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct

theorem away_pushout {R S T W : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing W]
    [Algebra R S] [Algebra R T] [Algebra T W] [Algebra S W] [Algebra R W]
    [IsScalarTower R T W] [IsScalarTower R S W] (x : R) [IsLocalization.Away x S]
    [IsLocalization.Away (algebraMap R T x) W] : Algebra.IsPushout R S T W := by
  haveI : IsLocalization (Algebra.algebraMapSubmonoid T (Submonoid.powers x)) W := by
    simp only [Algebra.algebraMapSubmonoid,Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization.Away _ W)
  exact (Algebra.isPushout_of_isLocalization (Submonoid.powers x) S T W).symm

theorem away_tower {R S U W : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing W]
    [Algebra R S] [Algebra R U] [Algebra R W] [Algebra S U] [Algebra U W] [Algebra S W]
    [IsScalarTower R S U] [IsScalarTower R S W] [IsScalarTower R U W]
    (x : R) [IsLocalization.Away x S] : IsScalarTower S U W := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  ext r
  simp only [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGlue
section




/-! # A root extension commutes with arbitrary base change and with restriction to the open -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

open scoped TensorProduct
variable {S U : Type u} [CommRing S] [CommRing U]
    [Algebra R S] [Algebra S V] [IsScalarTower R S V]
    [Algebra R U] [Algebra S U] [Algebra (Root d x) U]
    [IsScalarTower R S U] [IsScalarTower R (Root d x) U]
    [IsLocalization.Away x S] [IsLocalization.Away (algebraMap R (Root d x) x) U]

theorem root_pushout (d : ℕ) [NeZero d] (x : R) (V : Type u) [CommRing V] [Nontrivial V]
    [Algebra R V] : Algebra.IsPushout R V (Root d x) (Ext d x V) := by
  apply pushout_basis (basis d x) (basis d (algebraMap R V x))
  intro i
  rw [basis_apply,basis_apply,ext_map,map_pow,extend_rad]

theorem glue_open {R S T U V W : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing U] [CommRing V] [CommRing W] [Algebra R S] [Algebra R T] [Algebra R U]
    [Algebra R V] [Algebra R W] [Algebra S U] [Algebra T U] [Algebra S V]
    [Algebra V W] [Algebra T W] [Algebra S W] [Algebra U W]
    [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower R S V]
    [IsScalarTower R V W] [IsScalarTower R T W] [IsScalarTower R S W]
    [IsScalarTower S V W] [IsScalarTower T U W] [IsScalarTower R U W] [IsScalarTower S U W]
    (x : R) [IsLocalization.Away x S] [IsLocalization.Away (algebraMap R T x) U]
    [Algebra.IsPushout R V T W] : Algebra.IsPushout S U V W := by
  haveI : Algebra.IsPushout R S T U := away_pushout x
  apply Algebra.IsPushout.symm
  rw [← Algebra.IsPushout.comp_iff (R:=R) (S:=S) (R':=T) (S':=U) (T:=V) (T':=W)]
  infer_instance

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSComparison
section



/-! # The open model comparison via two pushout squares -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

open scoped TensorProduct
variable {S U : Type u} [CommRing S] [CommRing U]
    [Algebra R S] [Algebra S V] [IsScalarTower R S V]
    [Algebra R U] [Algebra S U] [Algebra (Root d x) U]
    [IsScalarTower R S U] [IsScalarTower R (Root d x) U]
    [IsLocalization.Away x S] [IsLocalization.Away (algebraMap R (Root d x) x) U]

theorem Cover.comparison (h : Cover x V) :
    Nonempty ((U ⊗[S] V) ≃ₐ[U] (U ⊗[Root d x] (Lat d x V))) := by
  let W := Ext d x V
  let T := Root d x
  let r := algebraMap R T x
  have hu : IsUnit (algebraMap T W r) := by
    dsimp only [r,T,W]
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R V (Ext d x V)]
    exact h.unit.map _
  let ψ : U →+* W := IsLocalization.Away.lift r hu
  letI := ψ.toAlgebra
  haveI : IsScalarTower T U W := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp (S:=U) r hu).symm
  haveI : IsScalarTower R U W := by
    apply IsScalarTower.of_algebraMap_eq
    intro y
    rw [IsScalarTower.algebraMap_apply R T W,IsScalarTower.algebraMap_apply R T U,
      ← IsScalarTower.algebraMap_apply T U W]
  haveI : IsScalarTower S U W := away_tower x
  haveI : Algebra.IsPushout R V T W := root_pushout d x V
  haveI : Algebra.IsPushout S U V W := glue_open (T:=T) x
  haveI : IsLocalization.Away (algebraMap T (Lat d x V) r) W := h.lat_localization d
  haveI : Algebra.IsPushout T U (Lat d x V) W := away_pushout r
  exact ⟨(Algebra.IsPushout.equiv S U V W).trans
    (Algebra.IsPushout.equiv T U (Lat d x V) W).symm⟩

#print axioms Cover.comparison

end BUFM.PositiveBG.Specialization.Surface
end

end
