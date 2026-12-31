import CoreBatch00335
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Etale.Basic
import CoreBatch00332
import CoreBatch00327


-- Positive.ValuationFlatness
section



/-! # A domain over a valuation ring is flat when the structure map is injective -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


variable {ι : Type v} [IsDomain Λ]

theorem divides_all [ValuationRing Λ] (f : ι → Λ) (S : Finset ι) (hs : S.Nonempty) :
    ∃ j ∈ S, ∀ i ∈ S, f j ∣ f i := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    by_cases he : s.Nonempty
    · obtain ⟨j,hj,h⟩ := ih he
      rcases ValuationRing.dvd_total (f a) (f j) with h₁|h₁
      · refine ⟨a,Finset.mem_insert_self _ _,fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl|hm
        · exact dvd_refl _
        exact h₁.trans (h _ hm)
      refine ⟨j,Finset.mem_insert_of_mem hj,fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hm
      · exact h₁
      exact h _ hm
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨a,by simp,by simp⟩

variable [Algebra Λ R]

omit [IsDomain Λ] in
theorem relation {n : ℕ} (f c : Fin n → Λ) (x : Fin n → R) (j : Fin n)
    (hc : ∀ i, f i = f j * c i) (hx : ∑ i, c i • x i = 0) : Module.IsTrivialRelation f x := by
  refine ⟨n,fun i k ↦ (if i = k then 1 else 0) - (if i = j then c k else 0),x,?_,?_⟩
  · intro i
    rw [show (∑ k, ((if i = k then 1 else 0) - (if i = j then c k else 0)) • x k) =
        ∑ k, (((if i = k then 1 else 0):Λ) • x k - (if i = j then c k else 0) • x k) from
        Finset.sum_congr rfl fun _ _ ↦ sub_smul _ _ _]
    by_cases hi : i = j <;> simp [Finset.sum_sub_distrib, ite_smul, hi, hx]
  intro k
  simp [mul_sub, Finset.sum_sub_distrib,mul_ite,sub_eq_zero,hc k]

theorem flat_of_injective [ValuationRing Λ] [IsDomain R]
    (hin : Function.Injective (algebraMap Λ R)) : Module.Flat Λ R := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro n f x hx
  by_cases h : ∀ i, f i = 0
  · refine ⟨n,fun i j ↦ if i = j then (1:Λ) else 0,x,?_,?_⟩
    · intro i; simp [ite_smul]
    intro i; simp [h]
  push_neg at h
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,_,hj⟩ := divides_all f Finset.univ ⟨k,Finset.mem_univ _⟩
  choose c hc using fun i ↦ hj i (Finset.mem_univ _)
  have hn : f j ≠ 0 := fun he ↦ hk (by rw [hc k,he,zero_mul])
  apply relation f c x j hc
  have ha : f j • ∑ i, c i • x i = 0 := by
    rw [Finset.smul_sum]
    simp only [← mul_smul, ← hc]
    exact hx
  rw [Algebra.smul_def] at ha
  exact (mul_eq_zero.mp ha).resolve_left (fun he ↦ hn (hin (he.trans (map_zero _).symm)))

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.FlatBaseInjection
section


/-! # Injectivity of the structure map into a nontrivial flat algebra over a domain -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


variable [IsDomain Λ] [Algebra Λ R]

theorem injective_of_flat [Nontrivial R] (h : Module.Flat Λ R) :
    Function.Injective (algebraMap Λ R) := by
  have hz (x : Λ) (hx : algebraMap Λ R x = 0) : x = 0 := by
    by_contra hn
    let f : Fin 1 → Λ := fun _ ↦ x
    let y : Fin 1 → R := fun _ ↦ 1
    have he : ∑ i, f i • y i = 0 := by simp [f,y,Algebra.smul_def,hx]
    obtain ⟨l,a,b,hb,ha⟩ := Module.Flat.iff_forall_isTrivialRelation.mp h he
    have hc (k : Fin l) : a 0 k = 0 := by
      have ht : x * a 0 k = 0 := by simpa [f] using ha k
      exact (mul_eq_zero.mp ht).resolve_left hn
    have := hb 0
    simp [hc,y] at this
  intro x y he
  exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,he,sub_self]))

theorem dvr_flat [IsDiscreteValuationRing Λ] [IsDomain R] :
    Module.Flat Λ R ↔ Function.Injective (algebraMap Λ R) :=
  ⟨injective_of_flat,flat_of_injective⟩

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.TensorAndPushout
section


/-! # The ordinary tensor product as a ring pushout -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}

variable [Algebra Λ R] [Algebra Λ K]


abbrev firstMap (Λ R K : Type u) [CommRing Λ] [CommRing R] [CommRing K]
    [Algebra Λ R] [Algebra Λ K] : R →+* R ⊗[Λ] K := algebraMap R _

abbrev secondMap (Λ R K : Type u) [CommRing Λ] [CommRing R] [CommRing K]
    [Algebra Λ R] [Algebra Λ K] : K →+* R ⊗[Λ] K :=
  Algebra.TensorProduct.includeRight.toRingHom

theorem ordinary :
    Pushout (algebraMap Λ R) (algebraMap Λ K) (firstMap Λ R K) (secondMap Λ R K) := by
  let l := algebraMap Λ R
  let k := algebraMap Λ K
  let D := R ⊗[Λ] K
  let j := algebraMap R D
  let i : K →+* D := Algebra.TensorProduct.includeRight.toRingHom
  have hj (x : R) : j x = x ⊗ₜ[Λ] (1 : K) := rfl
  have hi (y : K) : i y = (1 : R) ⊗ₜ[Λ] y := rfl
  refine ⟨fun x ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul x,?_⟩
  intro V _ a b h
  letI := (a.comp l).toAlgebra
  let f : R →ₐ[Λ] V := ⟨a,fun _ ↦ rfl⟩
  let g : K →ₐ[Λ] V := ⟨b,fun x ↦ (h x).symm⟩
  let w := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  have hw : (∀ x, w.toRingHom (j x) = a x) ∧ ∀ y, w.toRingHom (i y) = b y := by
    constructor
    · intro x
      change w (x ⊗ₜ[Λ] (1 : K)) = f x
      unfold w
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    · intro y
      change w ((1 : R) ⊗ₜ[Λ] y) = g y
      unfold w
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  refine ⟨w.toRingHom,hw,?_⟩
  rintro u ⟨hu,hv⟩
  ext t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul x y =>
    have he : x ⊗ₜ[Λ] y = j x * i y := by rw [hj,hi,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he,map_mul,map_mul,hu,hv,hw.1,hw.2]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem domain_iff :
    IntegralAfter (algebraMap Λ R) (algebraMap Λ K) ↔ IsDomain (R ⊗[Λ] K) := by
  constructor
  · rintro ⟨T,_,_,a,b,H⟩
    obtain ⟨g,⟨hg,hg'⟩,-⟩ := ordinary.univ a b H.comm
    obtain ⟨h,⟨hh,hh'⟩,-⟩ := H.univ (firstMap Λ R K) (secondMap Λ R K) ordinary.comm
    have hi : h.comp g = RingHom.id _ := by
      apply tensor_ext ordinary
      · exact RingHom.ext fun x ↦ (congrArg h (hg x)).trans (hh x)
      exact RingHom.ext fun x ↦ (congrArg h (hg' x)).trans (hh' x)
    have hm : Function.Injective g := Function.LeftInverse.injective
      (g:=h) (fun x ↦ DFunLike.congr_fun hi x)
    exact Function.Injective.isDomain g hm
  intro h
  exact ⟨_,_,h,_,_,ordinary⟩

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.ConcreteCompletedPair
section


/-! # Identifying the common coefficient algebra with the standard adic tensor product -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}

variable [Algebra Λ R] [Algebra Λ K]


variable [IsLocalRing R] [IsLocalRing K]

abbrev joint (Λ R K : Type u) [CommRing Λ] [CommRing R] [CommRing K]
    [Algebra Λ R] [Algebra Λ K] [IsLocalRing R] [IsLocalRing K] :=
  center (firstMap Λ R K) (secondMap Λ R K)

abbrev Completed (Λ R K : Type u) [CommRing Λ] [CommRing R] [CommRing K]
    [Algebra Λ R] [Algebra Λ K] [IsLocalRing R] [IsLocalRing K] :=
  AdicCompletion (joint Λ R K) (R ⊗[Λ] K)

variable [IsLocalRing B] {j : R →+* B} {i : K →+* B}

theorem concrete (H : CompletedPair (algebraMap Λ R) (algebraMap Λ K) j i) :
    ∃ e : Completed Λ R K ≃+* B, ∀ t,
      e (algebraMap Λ (Completed Λ R K) t) = j (algebraMap Λ R t) := by
  obtain ⟨w,⟨hw,hw'⟩,-⟩ := ordinary.univ j i (DFunLike.congr_fun H.comm)
  let D : Diagram (algebraMap Λ R) (algebraMap Λ K) j i (firstMap Λ R K) (secondMap Λ R K) w :=
    ⟨H,ordinary,RingHom.ext hw,RingHom.ext hw'⟩
  obtain ⟨e,he⟩ := D.completion
  refine ⟨e,fun t ↦ ?_⟩
  have hEq : algebraMap Λ (Completed Λ R K) t =
      AdicCompletion.of (joint Λ R K) (R ⊗[Λ] K) (firstMap Λ R K (algebraMap Λ R t)) := by
    rw [IsScalarTower.algebraMap_apply Λ (R ⊗[Λ] K) (Completed Λ R K)]
    rw [IsScalarTower.algebraMap_apply Λ R (R ⊗[Λ] K)]
    rfl
  rw [hEq,he,hw]

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.GeometricTensorTests
section


/-! # Geometric integrality tested on the algebraic scalar extensions -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


def ClosedIntegral (F R : Type u) [Field F] [CommRing R] [Algebra F R] :=
  ∀ (A : Type u) [Field A] [Algebra F A] [Module.Finite F A], IsDomain (R ⊗[F] A)

def GenericIntegral (O R : Type u) [CommRing O] [CommRing R] [Algebra O R] :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra O A] [Module.Finite O A] [FaithfulSMul O A]
    [IsLocalHom (algebraMap O A)] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)], IsDomain (R ⊗[O] A)

theorem field_criterion {F : Type u} [Field F] [Algebra F R] :
    GeoField (algebraMap F R) ↔ ClosedIntegral F R :=
  ⟨fun h A _ _ _ ↦ domain_iff.mp (h A),fun h A _ _ _ ↦ domain_iff.mpr (h A)⟩

theorem dvr_criterion [Algebra Λ R] :
    GeoDVR (algebraMap Λ R) ↔ GenericIntegral Λ R := by
  constructor <;> intro h A _ _ _ _ _ _ _ _ _
  · exact domain_iff.mp (h A)
  exact domain_iff.mpr (h A)

theorem whole_criterion [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsDomain R]
    [Algebra Λ R] :
    GeoWhole (algebraMap Λ R) ↔ Module.Flat Λ R ∧ GenericIntegral Λ R :=
  and_congr dvr_flat.symm dvr_criterion

theorem transport_whole [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsDomain R] [Algebra Λ R]
    {f : Λ →+* B} (e : R ≃+* B) (he : ∀ x, e (algebraMap Λ R x) = f x)
    (h : Module.Flat Λ R) (g : GenericIntegral Λ R) :
    GeoWhole f := by
  obtain ⟨hi,hg⟩ := whole_criterion.mpr ⟨h,g⟩
  refine ⟨fun x y hxy ↦ hi (e.injective (by rw [he,he,hxy])),?_⟩
  intro A _ _ _ _ _ _ _ _ _
  exact (hg A).transport e he

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.StandardTensorTheorems
section


/-! # The domain statements of BLGHT, Lemma 3.3, for ordinary adic completions -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


/-- The statements concern only explicit tensor products. The base field
of fractions is a finite extension of the rational local field. -/
structure BLGHT.{a} : Prop where
  dimension : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    OverRing (algebraMap O R) → OverRing (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → ∀ {d e : ℕ},
    ringKrullDim R = ↑(d+1) → ringKrullDim K = ↑(e+1) →
      ringKrullDim (Completed O R K) = ↑(d+e+1)
  integral : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    OverRing (algebraMap O R) → OverRing (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → GenericIntegral O R → GenericIntegral O K →
      Module.Flat O (Completed O R K) ∧ GenericIntegral O (Completed O R K)
  special : ∀ {F R K : Type a} [Field F] [Finite F]
    [CommRing R] [CommRing K] [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K]
    [Algebra F R] [Algebra F K],
    OverRing (algebraMap F R) → OverRing (algebraMap F K) →
    ClosedIntegral F R → ClosedIntegral F K → ClosedIntegral F (Completed F R K)

theorem field_domain {F : Type u} [Field F] [Algebra F R] (h : ClosedIntegral F R) :
    IsDomain R := by
  haveI := h F
  exact Function.Injective.isDomain (firstMap F R F)
    (by
      let e := Algebra.TensorProduct.rid F R R
      exact Function.LeftInverse.injective (g:=e) (fun x ↦ by
        change e (x ⊗ₜ[F] 1) = x
        simp [e]))

theorem dvr_domain [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    [Algebra Λ R] (h : GenericIntegral Λ R) : IsDomain R := by
  haveI := toward_finite (algebraMap Λ Λ)
  haveI := h Λ
  exact Function.Injective.isDomain (firstMap Λ R Λ)
    (by
      let e := Algebra.TensorProduct.rid Λ R R
      exact Function.LeftInverse.injective (g:=e) (fun x ↦ by
        change e (x ⊗ₜ[Λ] 1) = x
        simp [e]))

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.ProductsFromBLGHT
section


/-! # Conversion of the completed tensor product theorem to its two universal forms -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


theorem BLGHT.products (T : BLGHT.{u}) : DomainProducts.{u} where
  dvr := by
    intro O R K B _ _ _ _ _ _ _ _ _ _ _ _ _ _ l k j i H hl hk
    letI := l.toAlgebra
    letI := k.toAlgebra
    obtain ⟨e,he⟩ := concrete (Λ:=O) H
    obtain ⟨fr,gr⟩ := (whole_criterion (Λ:=O) (R:=R)).mp hl
    obtain ⟨fk,gk⟩ := (whole_criterion (Λ:=O) (R:=K)).mp hk
    obtain ⟨fb,gb⟩ := T.integral H.left H.right fr fk gr gk
    haveI := dvr_domain gb
    refine ⟨Function.Injective.isDomain e.symm e.symm.injective,
      transport_whole (f:=j.comp l) e he fb gb,?_⟩
    intro d m hd hm
    rw [← ringKrullDim_eq_of_ringEquiv e]
    exact T.dimension H.left H.right fr fk hd hm
  field := by
    intro F R K B _ _ _ _ _ _ _ _ _ _ l k j i H hl hk
    letI := l.toAlgebra
    letI := k.toAlgebra
    obtain ⟨e,he⟩ := concrete (Λ:=F) H
    have g := T.special H.left H.right ((field_criterion (F:=F) (R:=R)).mp hl)
      ((field_criterion (F:=F) (R:=K)).mp hk)
    haveI := field_domain g
    refine ⟨Function.Injective.isDomain e.symm e.symm.injective,?_⟩
    intro A _ _ _
    exact ((field_criterion.mpr g) A).transport e he

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.LocalRingOfFibre
section


/-! # The local ring of the fibre is the localization modulo the base prime -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 2400000

theorem localization {j : R →+* T}
    {i : ResidueField (Localization.AtPrime (base l P)) →+* T}
    (H : Pushout l (point (base l P)) j i) :
    ∃ (N : Ideal T) (_ : N.IsPrime),
      Nonempty (Localization.AtPrime N ≃+* layer (equation l P) P) := by
  let I := equation l P
  letI := nonzero (P := P) (beneath l P)
  letI : IsLocalRing (layer I P) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨v,hv⟩ := factor H
  let N := (maximalIdeal (layer I P)).comap v
  have hn : Ideal.comap j N = P := by
    unfold N
    rw [Ideal.comap_comap,show v.comp j = project I P from RingHom.ext hv,project_comap]
  haveI : N.IsPrime := Ideal.comap_isPrime v _
  have hvu (x : N.primeCompl) : IsUnit (v x) := not_not.mp x.property
  let f : Localization.AtPrime N →+* layer I P := IsLocalization.lift hvu
  have he (x : R) : f (localMap N (j x)) = project I P x :=
    (IsLocalization.lift_eq hvu _).trans (hv x)
  have hju (x : P.primeCompl) : IsUnit (((localMap N).comp j) x) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff _ N (j x)).mpr
    change (x : R) ∉ Ideal.comap j N
    rw [hn]
    exact x.property
  obtain ⟨g,hg⟩ := on_local_quotients ((localMap N).comp j) (I := I)
    (fun x hx ↦ by rw [RingHom.comp_apply,downstairs H x hx,map_zero]) hju
  refine ⟨N,inferInstance,⟨RingEquiv.ofRingHom f g ?_ ?_⟩⟩
  · apply local_ext
    intro x
    change f (g (project I P x)) = project I P x
    rw [hg]
    exact he x
  apply IsLocalization.ringHom_ext N.primeCompl
  apply base_ext H
  intro x
  change g (f (localMap N (j x))) = localMap N (j x)
  rw [he,hg]
  rfl

end Fibres
end BUFM.Geometry

end
end


-- Positive.RegularFibres
section


/-! # Local tests implied by geometric regularity of the fibres -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 2400000

/-- Every finite extension of every residue field gives a regular fibre.
The tensor product here is given by its universal property. -/
def Geometric (l : A →+* R) : Prop :=
  ∀ {E T : Type u} [Field E] [CommRing T] (k : A →+* E) (j : R →+* T) (i : E →+* T),
    FiniteResidue k → Pushout l k j i → ∀ (N : Ideal T) [N.IsPrime],
      RegularLocal (Localization.AtPrime N)

theorem localized_flat (hl : Flat l) (P : Ideal R) [P.IsPrime] :
    Flat ((localMap P).comp l) := by
  apply Ordinary.flat_comp hl
  have he : (localMap P).toAlgebra = (inferInstance : Algebra R (Localization.AtPrime P)) :=
    Algebra.algebra_ext _ _ (fun _ ↦ rfl)
  unfold Flat
  simp only [he]
  infer_instance

theorem ambient (hl : Flat l) (hg : Geometric l) (P : Ideal R) [P.IsPrime] : Ambient l P := by
  refine ⟨localized_flat hl P,?_,fun k j i hk h N _ _ ↦ hg k j i hk h N⟩
  have he : closed ((localMap P).comp l) = base l P := by
    rw [closed,← Ideal.comap_comap,localMap,Localization.AtPrime.comap_maximalIdeal]
  rw [he,← Ideal.map_map]
  obtain ⟨T,_,j,i,h⟩ := exists_pushout l (point (base l P))
  obtain ⟨N,_,⟨e⟩⟩ := localization h
  exact Series.Variables.transfer e (hg _ _ _ finite h N)

theorem replace_target {r : A →+* S} (e : R ≃+* S) (he : ∀ a, e (l a) = r a)
    (hl : Geometric l) : Geometric r := by
  intro E T _ _ k j i hk h N _
  apply hl k (j.comp e.toRingHom) i hk _ N
  refine ⟨fun a ↦ (congrArg j (he a)).trans (h.comm a),?_⟩
  intro V _ f g hf
  have h₁ (x) : (f.comp e.symm.toRingHom) (r x) = g (k x) := by
    rw [← he]
    change f (e.symm (e (l x))) = _
    rw [e.symm_apply_apply]
    exact hf x
  obtain ⟨w,⟨hw₁,hw₂⟩,hu⟩ := h.univ _ _ h₁
  refine ⟨w,⟨fun x ↦ ?_,hw₂⟩,?_⟩
  · exact (hw₁ (e x)).trans (congrArg f (e.symm_apply_apply x))
  rintro v ⟨hv₁,hv₂⟩
  apply hu v
  refine ⟨fun x ↦ ?_,hv₂⟩
  change v (j x) = f (e.symm x)
  exact (congrArg (fun s ↦ v (j s)) (e.apply_symm_apply x)).symm.trans (hv₁ (e.symm x))

end Fibres
end BUFM.Geometry

end
end


-- Positive.GeometricPowerSeries
section



/-! # Geometric regularity via smoothness and completion of excellent rings -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 2400000

open Series.Variables TameGeometry

/-- The regular morphism theorems of EGA IV, second part, §§6.8 and
7.8.  The last clause specializes the theorem on completion of excellent
rings to finite type algebras over complete Noetherian local rings. -/
structure RegularMaps.{a} : Prop where
  smooth : ∀ (B D : Type a) [CommRing B] [CommRing D] [Algebra B D]
    [IsNoetherianRing B] [Algebra.Smooth B D], Geometric (algebraMap B D)
  compose : ∀ {B D F : Type a} [CommRing B] [CommRing D] [CommRing F]
    [IsNoetherianRing B] [IsNoetherianRing D] [IsNoetherianRing F]
    (f : B →+* D) (g : D →+* F), Flat f → Geometric f → Flat g → Geometric g →
      Geometric (g.comp f)
  excellent : ∀ (B D : Type a) [CommRing B] [CommRing D] [Algebra B D] [IsLocalRing B]
    [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Algebra.FiniteType B D]
    (J : Ideal D), Geometric (algebraMap D (AdicCompletion J D))

theorem power_series (H : RegularMaps.{u}) [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (σ : Type u) [Fintype σ] :
    Geometric (MvPowerSeries.C σ A) := by
  let D := MvPolynomial σ A
  let m := polynomials σ A
  let f := algebraMap A D
  letI : Algebra.Smooth A D := ⟨inferInstance,Algebra.FinitePresentation.mvPolynomial _ _⟩
  have hf : Flat f := by
    have he : f.toAlgebra = (inferInstance : Algebra A D) := Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold Flat
    simp only [he]
    infer_instance
  have hD : Geometric f := H.smooth A D
  letI := augmentation_complete (σ := σ) (A := A)
  obtain ⟨e,he⟩ := (jets (A := A) σ).equiv
  have hg : Geometric (includePolys σ A) := replace_target e he (H.excellent A D m)
  letI := noetherian (σ := σ) (A := A)
  have h : MvPowerSeries.C σ A = (includePolys σ A).comp f :=
    RingHom.ext fun a ↦ (include_scalar σ a).symm
  have ht : Geometric ((includePolys σ A).comp f) :=
    H.compose f (includePolys σ A) hf hD inclusion_flat hg
  rw [← h] at ht
  intro E T _ _ k j i
  exact ht k j i

end Fibres
end BUFM.Geometry

end
end


-- Positive.SeriesRegularity
section



/-! # Formal power series and the ordinary regular morphism theorems -/
noncomputable section
namespace BUFM.Series
open Geometry Conormal IsLocalRing MvPowerSeries
universe u

structure SeriesRegularity.{v} : Prop where
  flat : FlatSequence.{v}
  normal : NormalAscent.{v}
  bounds : Parameters.DimensionTheorems.{v}
  regular : Fibres.RegularMaps.{v}

theorem SeriesRegularity.bounds_of (H : SeriesRegularity.{u})
    (d : RegularTheory.{u}) : SeriesBounds.{u} :=
  ⟨H.flat,H.normal,H.bounds,
    fun _ _ _ _ _ _ _ h ↦ Variables.dimension_formula d h,
    fun _ σ _ _ _ _ _ Q _ ↦ Fibres.ambient Variables.flat (Fibres.power_series H.regular σ) Q⟩

end BUFM.Series

end
end


-- Positive.SeriesWithFlatCuts
section



/-! # Power series inputs with the fibrewise sequence criterion proved internally -/
noncomputable section
namespace BUFM.Series
open Geometry Conormal IsLocalRing MvPowerSeries
universe u

structure SeriesInputs.{v} : Prop where
  normal : NormalAscent.{v}
  bounds : Parameters.DimensionTheorems.{v}
  regular : Fibres.RegularMaps.{v}

theorem SeriesInputs.theory (h : SeriesInputs.{u}) : SeriesRegularity.{u} :=
  ⟨FlatCut.flat_sequence,h.normal,h.bounds,h.regular⟩

end BUFM.Series

end
end


-- Positive.DetectingUnitsInAQuotientOfALocalization
section


/-! # Detection of units on a localized quotient by clearing the denominator -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

theorem projected_unit (x : P.primeCompl) : IsUnit (project I P x) :=
  ((IsLocalization.AtPrime.isUnit_to_map_iff _ P x.val).mpr x.prop).map (Ideal.Quotient.mk _)

theorem fraction (x : layer I P) :
    ∃ (a : R) (s : P.primeCompl), x * project I P s = project I P a := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj P.primeCompl y
  exact ⟨a,s,by
    rw [project,RingHom.comp_apply,RingHom.comp_apply,← map_mul]
    exact congrArg (Ideal.Quotient.mk _) hs⟩

theorem reflects {g : layer I P →+* T}
    (h : ∀ a, IsUnit (g (project I P a)) → a ∉ P) {x : layer I P}
    (hx : IsUnit (g x)) : IsUnit x := by
  obtain ⟨a,s,he⟩ := fraction x
  have hu := hx.mul ((projected_unit (I:=I) s).map g)
  rw [← map_mul,he] at hu
  apply isUnit_of_mul_isUnit_left (y:=project I P s)
  rw [he]
  exact projected_unit (I:=I) (P:=P) ⟨a,h a hu⟩

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.TheMapBetweenTwoFibresAfterLocalizingAndTakingAQuotient
section


/-! # The map on fibres attached to a localization followed by a quotient -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change
variable {k : A →+* S} {j : R →+* T} {i : S →+* T}
    {a : layer I P →+* U} {b : S →+* U}

structure Square (l : A →+* R) (k : A →+* S) (j : R →+* T) (i : S →+* T)
    (a : layer I P →+* U) (b : S →+* U) (φ : T →+* U) : Prop where
  first : Pushout l k j i
  second : Pushout ((project I P).comp l) k a b
  left : ∀ x, φ (j x) = a (project I P x)
  right : ∀ x, φ (i x) = b x

theorem induced (h : Pushout l k j i) (g : Pushout ((project I P).comp l) k a b) :
    ∃ φ, Square l k j i a b φ := by
  obtain ⟨w,hw,-⟩ := h.univ (a.comp (project I P)) b (fun x ↦ g.comm x)
  exact ⟨w,h,g,hw.1,hw.2⟩

namespace Square
variable (D : Square l k j i a b φ)
include D

theorem kills_image : Ideal.map j I ≤ RingHom.ker φ := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change φ (j x) = 0
  rw [D.left,show project I P x = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx),map_zero]

theorem contains (Q : Ideal U) [Q.IsPrime] : Ideal.map j I ≤ Ideal.comap φ Q := by
  intro x hx
  change φ x ∈ Q
  rw [show φ x = 0 from D.kills_image hx]
  exact Q.zero_mem

theorem below (Q : Ideal U) [Q.IsPrime] : Ideal.comap j (Ideal.comap φ Q) ≤ P := by
  intro x hx
  by_contra hs
  have hh : IsUnit (φ (j x)) := by
    rw [D.left]
    exact (projected_unit (I:=I) (P:=P) ⟨x,hs⟩).map a
  exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q hx hh)

end Square
end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.TwoMapsForTheLocalRingOfTheNewFibre
section


/-! # Construction of the maps between local rings of the two fibres -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change
variable {k : A →+* S} {j : R →+* T} {i : S →+* T}
    {a : layer I P →+* U} {b : S →+* U}

namespace Square
variable (D : Square l k j i a b φ)
include D

theorem from_old (Q : Ideal U) [Q.IsPrime] :
    ∃ g : layer (Ideal.map j I) (Q.comap φ) →+* Localization.AtPrime Q,
      ∀ x, g (project _ _ x) = localMap Q (φ x) := by
  apply on_local_quotients ((localMap Q).comp φ)
  · intro x hx
    rw [RingHom.comp_apply,show φ x = 0 from D.kills_image hx,map_zero]
  · intro y
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q (φ y)).mpr y.prop

theorem to_old (Q : Ideal U) [Q.IsPrime] :
    ∃ t : U →+* layer (Ideal.map j I) (Q.comap φ),
      ∀ x, t (φ x) = project (Ideal.map j I) (Q.comap φ) x := by
  let p := project (Ideal.map j I) (Q.comap φ)
  have hI (x : R) (hx : x ∈ I) : (p.comp j) x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  have hu (x : P.primeCompl) : IsUnit ((p.comp j) x) :=
    projected_unit (P:=Q.comap φ) (I:=Ideal.map j I)
      ⟨j x,fun hx ↦ x.prop (D.below Q hx)⟩
  obtain ⟨a',ha⟩ := on_local_quotients (p.comp j) hI hu
  have hh (x) : a' (((project I P).comp l) x) = (p.comp i) (k x) := by
    rw [RingHom.comp_apply,ha,RingHom.comp_apply,D.first.comm]
    rfl
  obtain ⟨t,⟨ht,hs⟩,-⟩ := D.second.univ a' (p.comp i) hh
  obtain ⟨w,_,hw⟩ := D.first.univ (p.comp j) (p.comp i)
    (fun x ↦ congrArg p (D.first.comm x))
  have he : t.comp φ = p := by
    refine (hw (t.comp φ) ⟨?_,?_⟩).trans (hw p ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩).symm
    · intro x
      rw [RingHom.comp_apply,D.left,ht,ha]
    · intro x
      rw [RingHom.comp_apply,D.right,hs]
  exact ⟨t,fun x ↦ DFunLike.congr_fun he x⟩

end Square
end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.TheMapToTheSecondFibreIsARingEpimorphism
section


/-! # Cancellation on the right after changing the ambient fibre -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change
variable {k : A →+* S} {j : R →+* T} {i : S →+* T}
    {a : layer I P →+* U} {b : S →+* U}

namespace Square
variable (D : Square l k j i a b φ)
include D

theorem epi {f g : U →+* V} (h : ∀ y, f (φ y) = g (φ y)) : f = g := by
  obtain ⟨w,_,hw⟩ := D.second.univ (f.comp a) (f.comp b)
    (fun x ↦ congrArg f (D.second.comm x))
  have ha : g.comp a = f.comp a := by
    apply local_ext
    intro x
    change g (a (project I P x)) = f (a (project I P x))
    rw [← D.left,h]
  refine (hw f ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩).trans (hw g ⟨?_,?_⟩).symm
  · exact fun x ↦ DFunLike.congr_fun ha x
  · intro x
    rw [RingHom.comp_apply,← D.right,h]

theorem compare (Q : Ideal U) [Q.IsPrime] :
    Nonempty (layer (Ideal.map j I) (Q.comap φ) ≃+* Localization.AtPrime Q) := by
  let N := Q.comap φ
  let J := Ideal.map j I
  obtain ⟨g,hg⟩ := D.from_old Q
  obtain ⟨t,ht⟩ := D.to_old Q
  have he : g.comp t = localMap Q := by
    apply D.epi
    intro x
    rw [RingHom.comp_apply,ht,hg]
  have hu (x : Q.primeCompl) : IsUnit (t x) := by
    apply reflects (g:=g)
    · intro z hz
      rw [hg] at hz
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q (φ z)).mp hz
    · change IsUnit ((g.comp t) x)
      rw [he]
      exact IsLocalization.map_units (Localization.AtPrime Q) x
  let s : Localization.AtPrime Q →+* layer J N := IsLocalization.lift hu
  have hs (x : U) : s (localMap Q x) = t x := IsLocalization.lift_eq hu _
  refine ⟨RingEquiv.ofRingHom g s ?_ ?_⟩
  · apply IsLocalization.ringHom_ext Q.primeCompl
    apply RingHom.ext
    intro x
    change g (s (localMap Q x)) = localMap Q x
    rw [hs]
    exact DFunLike.congr_fun he x
  · apply local_ext
    intro x
    change s (g (project J N x)) = project J N x
    exact (congrArg s (hg x)).trans ((hs _).trans (ht x))

end Square
end Change
end Fibres
end BUFM.Geometry

end
end
