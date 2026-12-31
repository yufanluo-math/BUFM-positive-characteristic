import CoreBatch10235
import RedGUnrestrictedSeries
import BUFM.EmptyTypes
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Module


-- RedGHorizontalHeight
section



/-! # An unconditional height bound for horizontal components -/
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

open Polynomial
variable {P Q I J : Ideal R} {a : A} {π : R} {b : A →+* R}
    {f : R →+* K} {g : R →+* B}
    {M F : Matrix ι ι R} {y : Cells ι → R}

open Parameters

theorem entries_height [P.IsPrime] [IsNoetherianRing R] {α : Type u} [Fintype α]
    {v : α → R} (hp : P ∈ (Ideal.span (Set.range v)).minimalPrimes) :
    P.primeHeight ≤ Fintype.card α := by
  let e := (Fintype.equivFin α).symm
  have he : equations (v ∘ e) = Ideal.span (Set.range v) := by
    rw [equations,Set.range_comp,e.surjective.range_eq,Set.image_univ]
  rw [← he] at hp
  have hu := HeightBound.height _ _ _ hp
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,Ideal.height_eq_primeHeight] at hu
  exact_mod_cast hu

theorem relation_height [P.IsPrime] [IsNoetherianRing R] (hp : P ∈ (relation q y).minimalPrimes) :
    P.primeHeight ≤ ↑(Fintype.card ι ^ 2) := by
  simpa only [Fintype.card_prod,sq] using entries_height hp

abbrev coords (ι A : Type u) [CommRing A] : Cells ι → AmbientRing ι A := MvPowerSeries.X

theorem unit_phi : IsUnit (phi (coords ι A)) := by
  rw [isUnit_iff_isUnit_det,MvPowerSeries.isUnit_iff_constantCoeff,RingHom.map_det,map_phi]
  have hv : (MvPowerSeries.constantCoeff (Cells ι) A) ∘ coords ι A = fun _ ↦ 0 :=
    funext fun _ ↦ MvPowerSeries.constantCoeff_X _
  have hz : mat (fun _ : Cells ι ↦ (0:A)) false = 0 := rfl
  rw [hv,phi,hz,add_zero,det_one]
  exact isUnit_one

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
    {T : Ideal (AmbientRing ι A)} {χ : A[X]}

theorem horizontal_height [T.IsPrime] (hq : 1 < q) (ha : Irreducible a)
    (ht : T ∈ (typeEquations q (χ.map (base ι A)) (coords ι A)).minimalPrimes)
    (h : base ι A a ∉ T) : T.primeHeight ≤ ↑(Fintype.card ι ^ 2) := by
  haveI := (commutative.complete A (Cells ι)).1
  exact relation_height (relation_minimal hq unit_phi ht (injective_base ht.1.1 ha h))

theorem dimension_of_height (ha : Irreducible a) [T.IsPrime]
    (ht : T.primeHeight = ↑(Fintype.card ι ^ 2)) :
    ringKrullDim (AmbientRing ι A ⧸ T) = ↑(Fintype.card ι ^ 2) + 1 := by
  obtain ⟨hno,hco⟩ := commutative.complete A (Cells ι)
  haveI : IsDomain (AmbientRing ι A) := NoZeroDivisors.to_isDomain _
  have hd := commutative.heights.complete T
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk T) Ideal.Quotient.mk_surjective
  obtain ⟨d,hd'⟩ := HeightBound.finite_dimension (R:=AmbientRing ι A ⧸ T)
  have he := commutative.dim A (Cells ι) (d:=1) (by simpa using dim_dvr commutative ha)
  rw [he,IsLocalization.AtPrime.ringKrullDim_eq_height T,Ideal.height_eq_primeHeight,ht,hd'] at hd
  have hi : 1 + Fintype.card (Cells ι) = Fintype.card ι ^ 2 + d := by exact_mod_cast hd
  have hc : Fintype.card (Cells ι) = 2 * (Fintype.card ι ^ 2) := by
    simp only [Cells,Fintype.card_prod,Fintype.card_bool,sq]
  rw [hd']
  exact_mod_cast (show d = Fintype.card ι ^ 2 + 1 by omega)

end BUFM.TameGeometry.Direct
end


end


-- RedGCommonMinor
section

/-! # An independent Jacobian minor gives a common horizontal generalization -/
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

open Polynomial
variable {P Q I J : Ideal R} {a : A} {π : R} {b : A →+* R}
    {f : R →+* K} {g : R →+* B}
    {M F : Matrix ι ι R} {y : Cells ι → R}

open Geometry.Arbitrary Conormal

/-- A common horizontal generalization with the stated codimension. -/
def Common (b : A →+* R) (I P : Ideal R) (n : ℕ) : Prop :=
  ∃ T : Ideal R, ∃ _ : T.IsPrime, (↑n : ℕ∞) ≤ T.primeHeight ∧
    Function.Injective ((Ideal.Quotient.mk T).comp b) ∧
    ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → Q ≤ P → T ≤ Q

theorem Common.rigid [Q.IsPrime] (h : Common b I P n) (hiq : I ≤ Q) (hqp : Q ≤ P)
    (hQ : Q.primeHeight ≤ ↑n) :
    Q.primeHeight = ↑n ∧ Function.Injective ((Ideal.Quotient.mk Q).comp b) ∧
      ∀ U : Ideal R, U.IsPrime → I ≤ U → U ≤ P → Q ≤ U := by
  obtain ⟨T,ht,hd,hi,he⟩ := h
  have eq : T = Q := by
    by_contra hn
    have hs := Ideal.primeHeight_add_one_le_of_lt
      (lt_of_le_of_ne (he Q inferInstance hiq hqp) hn)
    have hh : (↑n : ℕ∞) + 1 ≤ ↑n := (add_le_add_right hd _).trans (hs.trans hQ)
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hh)
  subst T
  exact ⟨hQ.antisymm hd,hi,he⟩

theorem project_le [P.IsPrime] [Q.IsPrime] (hi : I ≤ Q) (hq : Q ≤ P) :
    RingHom.ker (project I P) ≤ Q := by
  intro x hx
  have hy : localMap P x ∈ I.map (localMap P) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨s,hs,he⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)
      I x).mp hy
  exact (Ideal.IsPrime.mem_or_mem (I:=Q) inferInstance (hi he)).resolve_left
    (fun h ↦ hs (hq h))

theorem common_minor [IsDomain A] [IsNoetherianRing A] [IsNoetherianRing R] [P.IsPrime]
    (ha : NormalLocal A) (h : ∀ U : Ideal R, ∀ [U.IsPrime], Ambient b U) (hi : I ≤ P)
    {x : Fin m → R} (hx : equations x ≤ I) (hn : n ≤ m)
    (D : Fin m → Differential b (RingHom.id R)) (hu : determinant D x ∉ P) :
    Common b I P n := by
  let J := equations x
  let T := RingHom.ker (project J P)
  have htp : T ≤ P := project_le (hx.trans hi) le_rfl
  obtain ⟨_,hr⟩ := relative_jacobian commutative.jac commutative.flat (h P) (hx.trans hi) D hu
  haveI := (commutative.normal b J P (hx.trans hi) ha hr).2.1
  haveI : T.IsPrime := RingHom.ker_isPrime _
  have hj : J ≤ T := fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem (localMap P) hy)
  have hm := (relative_jacobian commutative.jac commutative.flat
    (h T) hj D (fun he ↦ hu (htp he))).1
  haveI := IsLocalization.isNoetherianRing T.primeCompl (Localization.AtPrime T) inferInstance
  have hl := commutative.heights.depth _ hm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height T,Ideal.height_eq_primeHeight] at hl
  refine ⟨T,inferInstance,(Nat.cast_le.mpr hn).trans (by exact_mod_cast hl),?_,?_⟩
  · intro x y he
    apply sub_eq_zero.mp
    apply hr.1.no_kernel
    rw [RingHom.comp_apply,map_sub]
    exact Ideal.Quotient.eq.mp he
  intro U hU hIU hUP
  exact project_le (hx.trans hIU) hUP

end BUFM.TameGeometry.Direct
end


end


-- RedGTangentCriterion
section

/-! # Tangent dimension bounds produce common horizontal generalizations -/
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

open Conormal Geometry.Arbitrary Series
variable {τ : Type u} [Fintype τ]
  {f : MvPowerSeries τ A →+* K} {I P : Ideal (MvPowerSeries τ A)}

def TangentBound (I : Ideal (MvPowerSeries τ A)) (f : MvPowerSeries τ A →+* K)
    (n : ℕ) : Prop :=
  ∀ V : Submodule K (τ → K),
    (∀ v ∈ V, ∀ x ∈ I, (gradient f v).d x = 0) → finrank K V ≤ n

theorem TangentBound.common [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [P.IsPrime]
    (ha : NormalLocal A) (hf : RingHom.ker f = P) (hi : I ≤ P)
    (hc : n + m ≤ Fintype.card τ) (h : TangentBound I f m) :
    Common (MvPowerSeries.C τ A) I P n := by
  haveI := (commutative.complete A τ).1
  have ht : I ≤ RingHom.ker f := hf.symm ▸ hi
  obtain ⟨s,hs⟩ := minimal_exists f I
  have hk : KernelSize.nullity (jacobian f s) ≤ m := by
    apply h
    intro v hv x hx
    exact differential_zero hs.gen ht (gradient f v)
      (fun i hi ↦ congrFun (LinearMap.mem_ker.mp hv) (⟨i,hi⟩ : s)) ⟨x,hx⟩
  have hn : n ≤ (jacobian f s).rank := by
    have := KernelSize.rank_nullity (jacobian f s)
    omega
  obtain ⟨row,col,_,_,hu,_⟩ := at_rank hf.ge s
  exact common_minor (x:=Subtype.val ∘ row) ha (commutative.ambient A τ) hi
    (equations_le.mpr fun i ↦ (row i).property) hn (fun i ↦ partialDiff (col i)) hu

theorem normal_dvr (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    NormalLocal A := ⟨inferInstance,inferInstance,inferInstance⟩

theorem matrix_common [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A]
    {f : AmbientRing ι A →+* K} {I P : Ideal (AmbientRing ι A)} [P.IsPrime]
    (hf : RingHom.ker f = P) (hi : I ≤ P) (h : TangentBound I f (Fintype.card ι ^ 2)) :
    Common (base ι A) I P (Fintype.card ι ^ 2) := by
  refine h.common (normal_dvr A) hf hi ?_
  simp only [Cells,Fintype.card_prod,Fintype.card_bool,sq,two_mul,le_refl]

end BUFM.TameGeometry.Direct
end


end


-- RedGInertiaDifferential
section

/-! # Matrix differentials of the tame equation and the directions fixing inertia -/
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

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


theorem deriv_one (D : Differential b f) : D.d 1 = 0 := by
  simpa only [map_one] using D.base 1

theorem d_matrix_one (D : Differential b f) :
    D.d.mapMatrix (1 : Matrix ι ι R) = 0 := by
  ext i j
  change D.d ((1 : Matrix ι ι R) i j) = 0
  rw [Matrix.one_apply]
  split
  · exact deriv_one D
  exact map_zero _

theorem d_matrix_mul (D : Differential b f) (M : Matrix σ ι R) (N : Matrix ι τ R) :
    D.d.mapMatrix (M*N) = D.d.mapMatrix M * N.map f + M.map f * D.d.mapMatrix N := by
  ext i j
  change D.d ((M*N) i j) = _
  rw [Matrix.mul_apply,map_sum,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [D.leibniz,add_comm,mul_comm (f (N k j))]
  rfl

theorem d_matrix_pow (D : Differential b f) (M : Matrix ι ι R) (n : ℕ)
    (h : D.d.mapMatrix M = 0) : D.d.mapMatrix (M ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero,d_matrix_one]
  | succ n ih => rw [pow_succ,d_matrix_mul,ih,h,zero_mul,mul_zero,add_zero]

def Vanishes (D : Differential b f) (I : Ideal R) : Prop :=
  ∀ x ∈ I, D.d x = 0

theorem Vanishes.matrix {D : Differential b f} (h : Vanishes D I)
    {M N : Matrix σ τ R} (he : ∀ i j, (M-N) i j ∈ I) :
    D.d.mapMatrix M = D.d.mapMatrix N := by
  rw [← sub_eq_zero,← _root_.map_sub]
  exact Matrix.ext fun i j ↦ h _ (he i j)

theorem Vanishes.intertwine {D : Differential b f} (h : Vanishes D I)
    (hi : relation q y ≤ I) (hz : D.d.mapMatrix (dev y) = 0) :
    D.d.mapMatrix (phi y) * f.mapMatrix (inertia y) =
      f.mapMatrix (inertia y) ^ q * D.d.mapMatrix (phi y) := by
  have hu : D.d.mapMatrix (inertia y) = 0 := by
    rw [inertia,_root_.map_add,d_matrix_one,hz,add_zero]
  have he : D.d.mapMatrix (phi y * inertia y) =
      D.d.mapMatrix (inertia y ^ q * phi y) :=
    h.matrix (fun i j ↦ hi (Ideal.subset_span ⟨(i,j),rfl⟩))
  rw [d_matrix_mul,d_matrix_mul,d_matrix_pow D _ _ hu,hu,zero_mul,mul_zero,add_zero,zero_add]
    at he
  rw [← map_pow]
  exact he

end BUFM.TameGeometry.Direct
end


end


-- RedGOrbitDimension
section

/-! # The orbit directions and the Frobenius centralizer have complementary dimensions -/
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

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


def bracket (N : Matrix ι ι K) := LinearMap.mulRight K N - LinearMap.mulLeft K N

theorem bracket_apply (N X : Matrix ι ι K) : bracket N X = X*N - N*X := rfl

theorem paired_rank {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F N : Matrix ι ι K) (x y : V →ₗ[K] Matrix ι ι K)
    (hi : ∀ v w, x v = x w → y v = y w → v = w)
    (hf : IsUnit F) (he : F * N = N ^ q * F)
    (hx : ∀ v, x v = 0 → y v * N = N ^ q * y v)
    (hy : ∀ v, ∃ Z, x v = Z*N - N*Z) : finrank K V ≤ Fintype.card ι ^ 2 := by
  let a := bracket N
  have hr : LinearMap.range x ≤ LinearMap.range a := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨Z,hZ⟩ := hy v
    exact ⟨Z,hZ.symm⟩
  let g := (hf.unit⁻¹).val
  have hfg : F * g = 1 := hf.unit.val_inv
  have hgf : g * F = 1 := hf.unit.inv_val
  have hleft : g * N ^ q = N * g := by
    calc
      g * N ^ q = g * (N ^ q * (F*g)) := by rw [hfg,mul_one]
      _ = N * g := by rw [← mul_assoc (N^q) F g,← he,← mul_assoc,← mul_assoc,hgf,one_mul]
  let t : LinearMap.ker x →ₗ[K] Matrix ι ι K :=
    (LinearMap.mulLeft K g).comp (y.comp (LinearMap.ker x).subtype)
  have ht (v : LinearMap.ker x) : t v ∈ LinearMap.ker a := by
    rw [LinearMap.mem_ker]
    change (g*y v.val)*N - N*(g*y v.val) = 0
    rw [mul_assoc,hx _ (LinearMap.mem_ker.mp v.2),← mul_assoc,hleft,mul_assoc,sub_self]
  have hj : Function.Injective (t.codRestrict _ ht) := by
    intro v w h
    have eq : g * y v.val = g * y w.val := congrArg Subtype.val h
    have he' : F * (g*y v.val) = F * (g*y w.val) := congrArg (F * ·) eq
    rw [← mul_assoc,← mul_assoc,hfg,one_mul,one_mul] at he'
    exact Subtype.ext (hi _ _ ((LinearMap.mem_ker.mp v.2).trans
      (LinearMap.mem_ker.mp w.2).symm) he')
  rw [← x.finrank_range_add_finrank_ker]
  refine (Nat.add_le_add (Submodule.finrank_mono hr)
    (LinearMap.finrank_le_finrank_of_injective hj)).trans ?_
  rw [a.finrank_range_add_finrank_ker,finrank_matrix,finrank_self,mul_one,sq]

end BUFM.TameGeometry.Direct
end


end


-- RedGOrbitCriterion
section

/-! # Application of the centralizer count to a formal matrix chart -/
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

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


def Orbital (b : A →+* R) (f : R →+* K) (I : Ideal R) (M : Matrix ι ι R) : Prop :=
  ∀ D : Differential b f, Vanishes D I →
    ∃ Z, D.d.mapMatrix M = Z * f.mapMatrix M - f.mapMatrix M * Z

theorem Orbital.add_one (h : Orbital b f I N) : Orbital b f I (1+N) := by
  intro D hD
  obtain ⟨Z,hZ⟩ := h D hD
  refine ⟨Z,?_⟩
  rw [_root_.map_add,d_matrix_one,zero_add,hZ,_root_.map_add,map_one,
    mul_add,add_mul,mul_one,one_mul,add_sub_add_left_eq_sub]

def coordinate (K ι : Type u) [Field K] (b : Bool) : (Cells ι → K) →ₗ[K] Matrix ι ι K where
  toFun v := mat v b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Series
variable {f : AmbientRing ι A →+* K} {I : Ideal (AmbientRing ι A)}

theorem deriv_coord (v : Cells ι → K) (b : Bool) :
    (gradient f v).d.mapMatrix (1 + mat (coords ι A) b) = coordinate K ι b v := by
  rw [_root_.map_add,d_matrix_one,zero_add]
  exact Matrix.ext fun i j ↦ at_variable v (b,i,j)

theorem tangent_orbit (hi : I ≤ RingHom.ker f) (hr : relation q (coords ι A) ≤ I)
    (ho : Orbital (base ι A) f I (inertia (coords ι A))) :
    TangentBound I f (Fintype.card ι ^ 2) := by
  intro V hv
  let F := f.mapMatrix (phi (coords ι A))
  let M := f.mapMatrix (inertia (coords ι A))
  refine paired_rank F M ((coordinate K ι true).comp V.subtype)
    ((coordinate K ι false).comp V.subtype) ?_ (unit_phi.map f.mapMatrix)
    ((relation_test f).mp (hr.trans hi)) ?_ ?_
  · intro v w h₁ h₂
    apply Subtype.ext
    funext t
    rcases t with ⟨(_|_),i,j⟩
    · exact congrArg (fun z : Matrix ι ι K ↦ z i j) h₂
    exact congrArg (fun z : Matrix ι ι K ↦ z i j) h₁
  · intro v hz
    let D := gradient f v.val
    have he : D.d.mapMatrix (dev (coords ι A)) = 0 := by
      have ht := deriv_coord (f:=f) v.val true
      rw [_root_.map_add,d_matrix_one,zero_add] at ht
      exact ht.trans hz
    have hh : Vanishes D I := hv v v.property
    have ht := hh.intertwine hr he
    rw [phi,deriv_coord] at ht
    exact ht
  intro v
  obtain ⟨Z,hZ⟩ := ho (gradient f v.val) (hv _ v.property)
  rw [inertia,dev,deriv_coord] at hZ
  exact ⟨Z,hZ⟩

end BUFM.TameGeometry.Direct
end


end


-- RedETrace
section


/-! # Traces and the two exponents in the exceptional case -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

def tr (g : SL(2,k)) : k := g 0 0 + g 1 1

@[simp] theorem tr_one : tr (1:SL(2,k)) = 2 := by simp [tr,one_add_one_eq_two]

theorem tr_sq (g : SL(2,k)) : tr (g^2) = tr g ^ 2 - 2 := by
  simp only [tr,sq,entry_mul]
  linear_combination -2 * det g

theorem tr_prod (g h : SL(2,k)) : tr (g*h) + tr (g*h⁻¹) = tr g * tr h := by
  simp [tr,entry_mul,Matrix.SpecialLinearGroup.SL2_inv_expl]
  ring

theorem tr_succ (g : SL(2,k)) (n : ℕ) :
    tr (g^(n+2)) = tr (g^(n+1)) * tr g - tr (g^n) := by
  have h := tr_prod (g^(n+1)) g
  rw [← pow_succ,pow_succ g n,mul_inv_cancel_right,← pow_succ] at h
  exact eq_sub_of_add_eq h

theorem tr_cube (g : SL(2,k)) (hc : (3:k) = 0) :
    tr (g^3) = tr g ^ 3 := by
  have ht := tr_succ g 1
  norm_num [tr_sq] at ht
  linear_combination ht - tr g * hc

theorem tr_five (g : SL(2,k)) (hc : (3:k) = 0) :
    tr (g^5) = tr g ^ 5 + tr g ^ 3 - tr g := by
  have h₁ := tr_succ g 2
  have h₂ := tr_succ g 3
  norm_num [tr_sq,tr_cube g hc] at h₁ h₂
  linear_combination h₂ + tr g * h₁ + (tr g - tr g ^ 3) * hc

theorem tr_twelve (g : SL(2,k)) (hc : (3:k) = 0) (hg : g ^ 12 = 1) :
    tr g = 0 ∨ tr g ^ 2 = 1 := by
  have hh := congrArg tr hg
  rw [show 12 = 3 * 2 * 2 by decide,pow_mul,pow_mul,tr_sq,tr_sq,
      tr_cube g hc,tr_one] at hh
  have hv : tr g ^ 6 * (tr g ^ 2 - 1) ^ 3 = 0 := by
    linear_combination hh + (-(tr g)^10 + (tr g)^8 + (tr g)^6) * hc
  rcases mul_eq_zero.mp hv with ht|ht
  · exact .inl (pow_eq_zero ht)
  · exact .inr (sub_eq_zero.mp (pow_eq_zero ht))

theorem tr_ten (g : SL(2,k)) (hc : (3:k) = 0) (hg : g ^ 10 = 1) :
    tr g ^ 2 = 1 ∨ tr g ^ 4 + 1 = 0 := by
  have hh := congrArg tr hg
  rw [show 10 = 5 * 2 by decide,pow_mul,tr_sq,tr_five g hc,tr_one] at hh
  have hv : (tr g ^ 2 - 1) * (tr g ^ 4 + 1) ^ 2 = 0 := by
    linear_combination hh + (-(tr g)^8 + (tr g)^6 + 1) * hc
  rcases mul_eq_zero.mp hv with ht|ht
  · exact .inl (sub_eq_zero.mp ht)
  · exact .inr (pow_eq_zero ht)

def exceptional (t : k) : k := t * (t^2-1) * (t^4+1)

theorem tr_exceptional {g : SL(2,k)} (hc : (3:k) = 0) (hg : g ^ 12 = 1 ∨ g ^ 10 = 1) :
    exceptional (tr g) = 0 := by
  unfold exceptional
  rcases hg with h|h
  · rcases tr_twelve g hc h with ht|ht <;> simp [ht]
  · rcases tr_ten g hc h with ht|ht <;> simp [ht]

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEWheel
section


/-! # Opposite unipotents from the affine projective orbit -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

def wheel (s : k) : SL(2,k) := upper (-s⁻¹) * lower s * upper (-s⁻¹)

theorem wheel_val {s : k} (hs : s ≠ 0) :
    (wheel s).val = !![0,-s⁻¹;s,0] := by
  change ((upper (-s⁻¹)).val * (lower s).val) * (upper (-s⁻¹)).val = _
  simp [upper,lower,Matrix.mul_fin_two,hs]

theorem chart.inv_mem (h : chart H E) {s : k} (hs : s ≠ 0) (hl : lower s ∈ H) :
    s⁻¹ ∈ params H := by
  rw [← h s⁻¹,← lower_act hs]
  exact mem_orbit _ (⟨lower s,hl⟩ : H)

theorem chart.wheel_mem (h : chart H E) {s : k} (hs : s ≠ 0) (hl : lower s ∈ H) :
    wheel s ∈ H := by
  have ht : upper (-s⁻¹) ∈ H := (params H).neg_mem (h.inv_mem hs hl)
  exact H.mul_mem (H.mul_mem ht hl) ht

theorem wheel_act {s x : k} (hs : s ≠ 0) (hx : x ≠ 0) :
    wheel s • aff (algebraMap k E x) = aff (algebraMap k E (-(s^2*x)⁻¹)) := by
  change Point.act _ _ = _
  simp [Point.act,wheel_val hs,ofPair,hs,hx,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem wheel_lower {s x : k} (hs : s ≠ 0) (hx : x ≠ 0) :
    wheel s * upper ((s^2*x)⁻¹) * (wheel s)⁻¹ = lower (-x⁻¹) := by
  apply mul_right_cancel (b:=wheel s)
  rw [inv_mul_cancel_right]
  apply Subtype.ext
  change ((wheel s).val * (upper _).val) = (lower _).val * (wheel s).val
  rw [wheel_val hs]
  apply Matrix.ext
  simp [upper,lower,Matrix.mul_fin_two,Fin.forall_fin_two]
  field_simp
  ring

theorem chart.lower_mem (h : chart H E) {s x : k} (hs : s ≠ 0) (hl : lower s ∈ H)
    (hx : x ≠ 0) (ha : x ∈ params H) : lower (-x⁻¹) ∈ H := by
  have hw := h.wheel_mem hs hl
  have ht : -(s^2*x)⁻¹ ∈ params H := by
    rw [← h _,← wheel_act hs hx,← orbit_eq_iff.mpr ((h x).mpr ha)]
    exact mem_orbit _ (⟨wheel s,hw⟩ : H)
  rw [← wheel_lower hs hx]
  exact H.mul_mem (H.mul_mem hw ((params H).neg_mem_iff.mp ht)) (H.inv_mem hw)

theorem wheel_upper {x : k} (hx : x ≠ 0) :
    wheel (-x⁻¹) * lower (-1) * (wheel (-x⁻¹))⁻¹ = upper (x^2) := by
  apply mul_right_cancel (b:=wheel (-x⁻¹))
  rw [inv_mul_cancel_right]
  apply Subtype.ext
  change ((wheel (-x⁻¹)).val * (lower _).val) = (upper _).val * (wheel (-x⁻¹)).val
  rw [wheel_val (by simp [hx])]
  apply Matrix.ext
  simp [upper,lower,Matrix.mul_fin_two,Fin.forall_fin_two]
  field_simp
  ring

theorem chart.squares (h : chart H E) {s : k} (hs : s ≠ 0) (hl : lower s ∈ H)
    (hu : upper 1 ∈ H) (x : k) (ha : x ∈ params H) : x ^ 2 ∈ params H := by
  by_cases hx : x = 0
  · rw [hx,zero_pow (by decide : 2 ≠ 0)]; exact (params H).zero_mem
  have hw := h.wheel_mem (by simp [hx]) (h.lower_mem hs hl hx ha)
  have ht : lower (-1) ∈ H := by simpa using h.lower_mem hs hl one_ne_zero hu
  rw [mem_params,← wheel_upper hx]
  exact H.mul_mem (H.mul_mem hw ht) (H.inv_mem hw)

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedESmall
section




/-! # The translation group of order three -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

theorem three_params (hu : upper 1 ∈ H) (hq : Fintype.card (params H) = 3) :
    (3:k) = 0 := by
  have h := card_nsmul_eq_zero (x:=(⟨1,hu⟩ : params H))
  rw [hq] at h
  have hh : (3:ℕ) • (1:k) = 0 := congrArg Subtype.val h
  simpa using hh

theorem small_params (hu : upper 1 ∈ H) (hq : Fintype.card (params H) = 3)
    {s : k} (hs : s ≠ 0) (ht : s ∈ params H) : s^2 = 1 := by
  let P : Finset k := {a : k | a ∈ params H}
  have h₁ : (1:k) ∈ params H := hu
  have hp : ({-1,0,1}:Finset k) ⊆ P := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (params H).neg_mem h₁
    · exact (params H).zero_mem
    · exact h₁
  have he := eq_of_subset_of_card_le hp (by
    have h₅ : Fintype.card (params H) = #P := Fintype.card_subtype (· ∈ params H)
    rw [← h₅,hq,card_insert_of_not_mem (by simp [neg_one_distinct k]),card_pair zero_ne_one])
  have hmem : s ∈ P := mem_filter.mpr ⟨mem_univ _,ht⟩
  rw [← he] at hmem
  simp only [mem_insert,mem_singleton,hs,false_or] at hmem
  exact sq_eq_one_iff.mpr hmem.symm

theorem small_squares (hu : upper 1 ∈ H) (hq : Fintype.card (params H) = 3) :
    ∀ s ∈ params H, s^2 ∈ params H := by
  intro s ht
  by_cases hs : s = 0
  · rw [hs,zero_pow (by decide : 2 ≠ 0)]; exact (params H).zero_mem
  rw [small_params hu hq hs ht]
  exact hu

theorem exceptional_fourth {s : k} (hc : (3:k) = 0) (hs : s ≠ 0)
    (hp : exceptional (2+s) = 0) (hn : exceptional (2-s) = 0) : s^4 = 1 := by
  rw [show 2+s = s-1 by linear_combination hc] at hp
  rw [show 2-s = -(s+1) by linear_combination hc] at hn
  unfold exceptional at hp hn
  have hh : 2 * s^2 * (s^4-1) = 0 := by
    linear_combination -hp - hn - (4*s^6 + 20*s^4 + 10*s^2)*hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hs)))

theorem exceptional_lower (hu : upper 1 ∈ H) (hq : Fintype.card (params H) = 3)
    (he : ∀ g ∈ H, g ^ 12 = 1 ∨ g ^ 10 = 1) {s : k}
    (hs : s ≠ 0) (hl : lower s ∈ H) : s ^ 4 = 1 := by
  have hc := three_params hu hq
  have hm : upper (-1) ∈ H := (params H).neg_mem (show (1:k) ∈ params H from hu)
  apply exceptional_fourth hc hs
  · have ht := tr_exceptional hc (he _ (H.mul_mem hu hl))
    rw [show tr (upper 1 * lower s) = 2 + s by simp [tr,entry_mul,upper,lower]; ring] at ht
    exact ht
  · have ht := tr_exceptional hc (he _ (H.mul_mem hm hl))
    rw [show tr (upper (-1) * lower s) = 2 - s by simp [tr,entry_mul,upper,lower]; ring] at ht
    exact ht

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEDickson
section


/-! # The rank-two result for opposite unipotents -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

theorem opposite (hm : -1 ∈ H) (hu : upper 1 ∈ H) {s : k} (hs : s ≠ 0)
    (hl : lower s ∈ H) :
    (∀ x ∈ params H, x ^ 2 ∈ params H) ∧
    (Fintype.card (params H) = 3 → (3:k) = 0 ∧ s ^ 4 = 1) ∧
    (Fintype.card (params H) ≠ 3 → s ∈ params H) := by
  obtain h|⟨hq,he⟩ := dichotomy hm hu hs hl
  · have hc := h.squares hs hl hu
    have ht := cancel_mem (params H) hc hu (h.inv_mem hs hl)
    rw [inv_inv] at ht
    refine ⟨hc,fun hq ↦ ⟨three_params hu hq,?_⟩,fun _ ↦ ht⟩
    rw [show 4 = 2 * 2 by decide,pow_mul,small_params hu hq hs ht,one_pow]
  · exact ⟨small_squares hu hq,fun _ ↦ ⟨three_params hu hq,exceptional_lower hu hq he hs hl⟩,
      fun hn ↦ (hn hq).elim⟩

theorem order_five (hm : -1 ∈ H) (hu : upper 1 ∈ H) {s : k} (hs : s ≠ 0)
    (hl : lower s ∈ H) (hq : Fintype.card (params H) = 3) {b : SL(2,k)} (hb : b ∈ H)
    (h₁ : b ^ 5 = 1) (h₂ : b ≠ 1) : ∀ g ∈ H, g ^ 12 = 1 ∨ g ^ 10 = 1 := by
  let E := AlgebraicClosure k
  letI : NeZero (2:E) := ⟨by simpa only [map_ofNat] using
    ((map_ne_zero (algebraMap k E)).mpr (NeZero.ne (2:k)))⟩
  have h : Binary H (Point E) := projective_binary hm
  have t := affine_count h hm hu hs hl
  rcases h.alternatives t with hw|⟨_,hg⟩
  · obtain ⟨d,hd,hu,he,hf⟩ := t.stabilizer
    have hc := card_track H (inf : Point E)
    rw [hf,hw,hq] at hc
    rw [hq] at hu
    have hj := H.orderOf_dvd_natCard hb
    rw [Nat.card_eq_fintype_card,← hc] at hj
    have hb₅ := orderOf_dvd_iff_pow_eq_one.mpr h₁
    have hb₁ : orderOf b ≠ 1 := mt orderOf_eq_one_iff.mp h₂
    have hf₅ : orderOf b = 5 := ((Nat.prime_five).eq_one_or_self_of_dvd _ hb₅).resolve_left hb₁
    rw [hf₅] at hj
    omega
  · intro g hg'
    rcases hg ⟨g,hg'⟩ with ha|ha
    · exact .inl (congrArg Subtype.val ha)
    · exact .inr (congrArg Subtype.val ha)

#print axioms opposite
#print axioms order_five

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEForm
section




/-! # Symplectic spaces and transvections -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

structure Form (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] where
  B : LinearMap.BilinForm k V
  alt : B.IsAlt
  nd : B.Nondegenerate

namespace Form

variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

@[simp] theorem self (F : Form k V) (x : V) : F.B x x = 0 := F.alt.self_eq_zero x

theorem skew (F : Form k V) (x y : V) : F.B x y = -F.B y x := (F.alt.neg_eq y x).symm

theorem nonzero (h : F.B x y ≠ 0) : F.B y x ≠ 0 := by
  rw [F.skew y x]
  exact neg_ne_zero.mpr h

theorem detect (F : Form k V) {x : V} (hx : x ≠ 0) : ∃ y : V, F.B x y ≠ 0 := by
  by_contra! h
  exact hx (F.nd x h)

theorem left_ne (h : F.B x y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (by simp)

theorem right_ne (h : F.B x y ≠ 0) : y ≠ 0 := left_ne (nonzero h)

def Iso (F : Form k V) (g : V ≃ₗ[k] V) : Prop := ∀ x y, F.B (g x) (g y) = F.B x y

theorem Iso.one (F : Form k V) : F.Iso 1 := fun _ _ ↦ rfl

theorem Iso.mul (hg : F.Iso g) (hh : F.Iso h) : F.Iso (g*h) :=
  fun x y ↦ (hg (h x) (h y)).trans (hh x y)

theorem Iso.inv (hg : F.Iso g) : F.Iso g⁻¹ := by
  intro x y
  simpa using (hg (g.symm x) (g.symm y)).symm

def symplectic (F : Form k V) : Subgroup (V ≃ₗ[k] V) where
  carrier := {g | F.Iso g}
  one_mem' := Iso.one F
  mul_mem' := Iso.mul
  inv_mem' := Iso.inv

def tau (F : Form k V) (v : V) (t : k) : V ≃ₗ[k] V where
  toFun x := x + (t * F.B v x) • v
  invFun x := x + (-t * F.B v x) • v
  map_add' x y := by simp only [map_add]; module
  map_smul' a x := by simp only [BilinForm.smul_right,RingHom.id_apply]; module
  left_inv x := by simp [BilinForm.smul_right]
  right_inv x := by simp [BilinForm.smul_right]

@[simp] theorem tau_apply (F : Form k V) (v : V) (t : k) (x : V) :
    F.tau v t x = x + (t * F.B v x) • v := rfl

@[simp] theorem tau_zero (F : Form k V) (v : V) : F.tau v 0 = 1 := by
  apply LinearEquiv.ext; intro x; simp

theorem tau_add (F : Form k V) (v : V) (s t : k) :
    F.tau v (s+t) = F.tau v s * F.tau v t := by
  apply LinearEquiv.ext; intro x
  simp [LinearEquiv.mul_apply,BilinForm.smul_right]
  module

@[simp] theorem tau_inv (F : Form k V) (v : V) (s : k) : (F.tau v s)⁻¹ = F.tau v (-s) := by
  rw [inv_eq_iff_mul_eq_one,← tau_add,add_neg_cancel,tau_zero]

theorem tau_scale (F : Form k V) (v : V) (s t : k) :
    F.tau (s • v) t = F.tau v (t*s^2) := by
  apply LinearEquiv.ext; intro x
  simp only [tau_apply,BilinForm.smul_left]
  module

theorem tau_iso (F : Form k V) (v : V) (t : k) : F.Iso (F.tau v t) := by
  intro x y
  simp only [tau_apply,BilinForm.add_left,BilinForm.add_right,
    BilinForm.smul_left,BilinForm.smul_right,F.self,F.skew x v]
  ring

theorem Iso.conj (hg : F.Iso g) (v : V) (t : k) :
    F.tau (g v) t = g * F.tau v t * g⁻¹ := by
  apply mul_right_cancel (b:=g)
  rw [inv_mul_cancel_right]
  apply LinearEquiv.ext; intro x
  simp only [LinearEquiv.mul_apply,tau_apply,hg v x,map_add,map_smul]

def scalars (F : Form k V) (H : Subgroup (V ≃ₗ[k] V)) (u : V) : AddSubgroup k where
  carrier := {s | F.tau u s ∈ H}
  zero_mem' := by change F.tau u 0 ∈ H; rw [tau_zero]; exact H.one_mem
  add_mem' := by
    intro x y hx hy
    change F.tau u (x+y) ∈ H
    rw [tau_add]; exact H.mul_mem hx hy
  neg_mem' := by
    intro s hs
    change F.tau u (-s) ∈ H
    rw [← tau_inv]; exact H.inv_mem hs

theorem mem_scalars {s : k} : s ∈ F.scalars H u ↔ F.tau u s ∈ H := Iff.rfl

theorem Iso.scalars_eq (hg : F.Iso g) (h : g ∈ H) (u : V) :
    F.scalars H (g u) = F.scalars H u := by
  ext s
  rw [mem_scalars,mem_scalars,hg.conj]
  constructor
  · intro ht
    simpa using H.mul_mem (H.inv_mem h) (H.mul_mem ht h)
  · exact fun ht ↦ H.mul_mem (H.mul_mem h ht) (H.inv_mem h)

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEPlane
section


/-! # Isometries acting on a nondegenerate plane -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

open RankTwo
variable {A D : SL(2,k)}

structure OnPlane (F : Form k V) (u v : V) (g : V ≃ₗ[k] V) (A : SL(2,k)) : Prop where
  first : g u = A 0 0 • u + A 1 0 • v
  second : g v = A 0 1 • u + A 1 1 • v
  fix : ∀ x, F.B u x = 0 → F.B v x = 0 → g x = x

theorem OnPlane.one (F : Form k V) (u v : V) : F.OnPlane u v 1 1 := by
  constructor
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · exact fun x _ _ ↦ rfl

theorem OnPlane.mul (hg : F.OnPlane u v g A) (hh : F.OnPlane u v h D) :
    F.OnPlane u v (g*h) (A*D) := by
  constructor
  · simp only [LinearEquiv.mul_apply,hh.first,map_add,map_smul,hg.first,hg.second,entry_mul]
    module
  · simp only [LinearEquiv.mul_apply,hh.second,map_add,map_smul,hg.first,hg.second,entry_mul]
    module
  · intro x hx hy
    rw [LinearEquiv.mul_apply,hh.fix _ hx hy,hg.fix _ hx hy]

theorem OnPlane.pow (hg : F.OnPlane u v g A) (n : ℕ) :
    F.OnPlane u v (g^n) (A^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one _ _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hg

theorem OnPlane.unique (huv : F.B u v = 1) (hg : F.OnPlane u v g A)
    (hh : F.OnPlane u v h A) : g = h := by
  apply LinearEquiv.ext
  intro x
  let y := x + F.B v x • u - F.B u x • v
  have hx : F.B u y = 0 := by simp [y,huv,BilinForm.smul_right]
  have hy : F.B v y = 0 := by simp [y,F.skew v u,huv,BilinForm.smul_right]
  have e := (hg.fix y hx hy).trans (hh.fix y hx hy).symm
  simp only [y,map_sub,map_add,map_smul,hg.first,hg.second,hh.first,hh.second,
    sub_left_inj,add_left_inj] at e
  exact e

theorem OnPlane.read (huv : F.B u v = 1) (hg : F.OnPlane u v g A)
    (hh : F.OnPlane u v g D) : A = D := by
  have h₁ := hg.first.symm.trans hh.first
  have h₂ := hg.second.symm.trans hh.second
  have h₃ := congrArg (F.B u) h₁
  have h₄ := congrArg (F.B u) h₂
  have h₅ := congrArg (F.B v) h₁
  have h₆ := congrArg (F.B v) h₂
  simp [huv,F.skew v u,BilinForm.smul_right] at h₃ h₄ h₅ h₆
  apply Matrix.SpecialLinearGroup.ext
  simp only [Fin.forall_fin_two]
  exact ⟨⟨h₅,h₆⟩,h₃,h₄⟩

theorem plane_upper (huv : F.B u v = 1) (t : k) :
    F.OnPlane u v (F.tau u t) (upper t) := by
  constructor
  · simp [upper]
  · simp [upper,huv,add_comm]
  · intro x hx _
    simp [hx]

theorem plane_lower (huv : F.B u v = 1) (t : k) :
    F.OnPlane u v (F.tau v t) (lower (-t)) := by
  constructor
  · simp [lower,F.skew v u,huv]
  · simp [lower]
  · intro x _ hx
    simp [hx]

def block (F : Form k V) (H : Subgroup (V ≃ₗ[k] V)) (u v : V) :
    Submonoid SL(2,k) where
  carrier := {A | ∃ g ∈ H, F.OnPlane u v g A}
  one_mem' := ⟨1,H.one_mem,.one _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,hg'⟩ ⟨h,hh,hh'⟩
    exact ⟨g*h,H.mul_mem hg hh,hg'.mul hh'⟩

def signed (M : Submonoid SL(2,k)) [Finite k] : Subgroup SL(2,k) :=
  let S : Submonoid SL(2,k) := {
    carrier := {A | A ∈ M ∨ -A ∈ M}
    one_mem' := .inl M.one_mem
    mul_mem' := by
      intro A D hA hD
      change A * D ∈ M ∨ -(A * D) ∈ M
      rcases hA with hA|hA <;> rcases hD with hD|hD
      · exact .inl (M.mul_mem hA hD)
      · exact .inr (by simpa using M.mul_mem hA hD)
      · exact .inr (by simpa using M.mul_mem hA hD)
      · exact .inl (by simpa using M.mul_mem hA hD) }
  { S with
    inv_mem' := by
      intro A hA
      change A⁻¹ ∈ S
      have he : A ^ (orderOf A - 1) = A⁻¹ := by
        apply mul_right_cancel (b:=A)
        rw [← pow_succ,Nat.sub_one_add_one_eq_of_pos (orderOf_pos A),
          pow_orderOf_eq_one,inv_mul_cancel]
      rw [← he]
      exact S.pow_mem hA _ }

theorem signed_neg [Finite k] (M : Submonoid SL(2,k)) : -1 ∈ signed M :=
  Or.inr (by simpa using M.one_mem)

theorem signed_mem [Finite k] {M : Submonoid SL(2,k)} (ha : A ∈ M) : A ∈ signed M :=
  Or.inl ha

theorem signed_square [Finite k] {M : Submonoid SL(2,k)} (ha : A ∈ signed M) :
    A * A ∈ M := by
  rcases ha with h|h
  · exact M.mul_mem h h
  · simpa using M.mul_mem h h

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEPair
section


/-! # Squares of pairings in a group of symplectic transvections -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable [Fintype k] [NeZero (2:k)]

open RankTwo

theorem signed_upper (huv : F.B u v = 1) {a : k} :
    upper a ∈ signed (F.block H u v) ↔ F.tau u a ∈ H := by
  constructor
  · intro ha
    have h := signed_square ha
    rw [← upper_add] at h
    obtain ⟨g,hg,hg'⟩ := h
    rw [OnPlane.unique huv hg' (plane_upper huv (a+a))] at hg
    exact cancel_two_mem (F.scalars H u) hg
  · exact fun h ↦ signed_mem ⟨_,h,plane_upper huv a⟩

theorem signed_params (huv : F.B u v = 1) (H : Subgroup (V ≃ₗ[k] V)) :
    params (signed (F.block H u v)) = F.scalars H u := by
  ext a
  exact signed_upper huv

theorem signed_opposite (h : F.B u v ≠ 0) (h₁ : F.tau u 1 ∈ H) (h₂ : F.tau v 1 ∈ H) :
    let w := (F.B u v)⁻¹ • v
    let G := signed (F.block H u w)
    F.B u w = 1 ∧ upper 1 ∈ G ∧ lower (-(F.B u v)^2) ∈ G := by
  let w := (F.B u v)⁻¹ • v
  have hw : F.B u w = 1 := by simp [w,BilinForm.smul_right,h]
  have he : F.tau w ((F.B u v)^2) = F.tau v 1 := by
    rw [show w = _ from rfl,tau_scale,← mul_pow,mul_inv_cancel₀ h,one_pow]
  exact ⟨hw,(signed_upper hw).mpr h₁,
    signed_mem ⟨_,he.symm ▸ h₂,plane_lower hw ((F.B u v)^2)⟩⟩

theorem pair (h : F.B u v ≠ 0) (h₁ : F.tau u 1 ∈ H) (h₂ : F.tau v 1 ∈ H) :
    (∀ x ∈ F.scalars H u, x ^ 2 ∈ F.scalars H u) ∧
    (Fintype.card (F.scalars H u) = 3 → (3:k) = 0 ∧ (F.B u v) ^ 8 = 1) ∧
    (Fintype.card (F.scalars H u) ≠ 3 → (F.B u v)^2 ∈ F.scalars H u) := by
  obtain ⟨hw,hu,hl⟩ := signed_opposite h h₁ h₂
  have ht := opposite (signed_neg _) hu (neg_ne_zero.mpr (pow_ne_zero _ h)) hl
  rw [signed_params hw] at ht
  refine ⟨ht.1,fun hq ↦ ⟨(ht.2.1 hq).1,?_⟩,fun hq ↦ (F.scalars H u).neg_mem_iff.mp (ht.2.2 hq)⟩
  have he := (ht.2.1 hq).2
  rw [Even.neg_pow (show Even 4 by decide),← pow_mul] at he
  exact he

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEFive
section


/-! # The obstruction to order five in the exceptional case -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

theorem forbidden_trace (hc : (3:k) = 0) {t : k} (ht : t^2+1 = 0) :
    exceptional t ≠ 0 := by
  have h₁ : t ≠ 0 := by
    rintro rfl
    simp at ht
  have h₂ : t^2-1 ≠ 0 := by
    intro he
    exact NeZero.ne (2:k) (by linear_combination ht - he)
  have h₄ : t^4+1 ≠ 0 := by
    intro he
    exact NeZero.ne (2:k) (by linear_combination he - (t^2-1)*ht)
  exact mul_ne_zero (mul_ne_zero h₁ h₂) h₄

theorem trace_fifth (hc : (3:k) = 0) {b : SL(2,k)} (hb : b^5=1) (ht : tr b ≠ 2) :
    tr b ^ 2 + tr b - 1 = 0 := by
  have h := tr_five b hc
  rw [hb,tr_one] at h
  have ha : (tr b - 2) * (tr b ^ 2 + tr b - 1)^2 = 0 := by
    linear_combination -h + (2 * tr b - 2 * (tr b)^3)*hc
  exact pow_eq_zero ((mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr ht))

theorem unipotent_five (hm : -1 ∈ H) (hu : upper 1 ∈ H) {s : k} (hs : s ≠ 0)
    (hl : lower s ∈ H) (hb : (upper 1 * lower s) ^ 5 = 1) :
    Fintype.card (params H) ≠ 3 := by
  intro hq
  have hc := three_params hu hq
  have ht : tr (upper 1 * lower s) = 2 + s := by simp [tr,entry_mul,upper,lower]; ring
  have ht' : tr (upper 1 * lower s) ≠ 2 := by simpa [ht] using hs
  have hn : upper 1 * lower s ≠ 1 := fun e ↦ ht' (by rw [e,tr_one])
  have he := order_five hm hu hs hl hq (H.mul_mem hu hl) hb hn
  have h₁ := trace_fifth hc hb ht'
  rw [ht] at h₁
  have h₂ : (2-s)^2+1 = 0 := by linear_combination h₁ - 3*s*hc
  have h₃ := tr_exceptional hc (he _ (H.mul_mem hu (H.inv_mem hl)))
  rw [show tr (upper 1 * (lower s)⁻¹) = 2 - s by
    simp [tr,entry_mul,upper,lower,Matrix.SpecialLinearGroup.SL2_inv_expl]; ring] at h₃
  exact forbidden_trace hc h₂ h₃

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEDirection
section


/-! # One spanning orbit of transvection centers -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

def directions (H : Subgroup (V ≃ₗ[k] V)) (u : V) : Set V :=
  {v | ∃ g ∈ H, g u = v}

def roots (F : Form k V) (D : Set V) : Set (V ≃ₗ[k] V) :=
  {g | ∃ v ∈ D, F.tau v 1 = g}

structure Family (F : Form k V) (H : Subgroup (V ≃ₗ[k] V)) (u : V) : Prop where
  nz : u ≠ 0
  preserves : H ≤ F.symplectic
  meridian : F.tau u 1 ∈ H
  spans : ∀ x : V, x ≠ 0 → ∃ v ∈ directions H u, F.B x v ≠ 0
  generates : H ≤ Subgroup.closure (F.roots (directions H u))

theorem start (H : Subgroup (V ≃ₗ[k] V)) (u : V) : u ∈ directions H u := ⟨1,H.one_mem,rfl⟩

theorem move (hg : g ∈ H) (hv : v ∈ directions H u) : g v ∈ directions H u := by
  obtain ⟨f,hf,rfl⟩ := hv
  exact ⟨g*f,H.mul_mem hg hf,rfl⟩

theorem Family.iso (t : F.Family H u) (hg : g ∈ H) : F.Iso g := t.preserves hg

theorem Family.constant (t : F.Family H u) (hv : v ∈ directions H u) :
    F.scalars H v = F.scalars H u := by
  obtain ⟨g,hg,rfl⟩ := hv
  exact (t.iso hg).scalars_eq hg _

theorem Family.member (t : F.Family H u) (hv : v ∈ directions H u) :
    F.tau v 1 ∈ H := by
  rw [← mem_scalars,t.constant hv]
  exact t.meridian

theorem Family.word (t : F.Family H u) {P : (V ≃ₗ[k] V) → Prop}
    (base : P 1)
    (step : ∀ v ∈ directions H u, ∀ b ∈ H, P b → ∀ s : k, s = 1 ∨ s = -1 →
      P (F.tau v s * b)) (hg : g ∈ H) : P g := by
  have eq : Subgroup.closure (F.roots (directions H u)) = H := by
    refine le_antisymm ((Subgroup.closure_le H).mpr ?_) t.generates
    rintro _ ⟨v,hv,rfl⟩
    exact t.member hv
  apply Subgroup.closure_induction_left (p:=fun y _ ↦ P y) base _ _ (t.generates hg)
  · rintro _ ⟨v,hv,rfl⟩ b hb hp
    exact step v hv b (eq ▸ hb) hp 1 (.inl rfl)
  · rintro _ ⟨v,hv,rfl⟩ b hb hp
    rw [tau_inv]
    exact step v hv b (eq ▸ hb) hp (-1) (.inr rfl)

theorem Family.chain (t : F.Family H u) {P : V → Prop}
    (base : P u)
    (step : ∀ v ∈ directions H u, ∀ b ∈ directions H u, P b → ∀ s : k,
      s = 1 ∨ s = -1 → P (F.tau v s b))
    (hx : x ∈ directions H u) : P x := by
  obtain ⟨g,hg,rfl⟩ := hx
  exact t.word (P:=fun a ↦ P (a u)) base
    (fun v hv b hb h s hs ↦ step v hv (b u) ⟨b,hb,rfl⟩ h s hs) hg

theorem Family.span_eq_top (t : F.Family H u) [FiniteDimensional k V] :
    Submodule.span k (directions H u) = ⊤ := by
  let W := Submodule.span k (directions H u)
  by_contra hn
  obtain ⟨f,hnf,hf⟩ := W.exists_le_ker_of_lt_top
    (show W < ⊤ from lt_top_iff_ne_top.mpr hn)
  let x := (F.B.toDual F.nd).symm f
  have hx : F.B x = f := (F.B.toDual F.nd).apply_symm_apply f
  have nz : x ≠ 0 := by
    intro he
    apply hnf
    rw [← hx,he,map_zero]
  obtain ⟨v,hv,ne⟩ := t.spans x nz
  rw [hx] at ne
  exact ne (hf (Submodule.subset_span hv))

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEConnect
section


/-! # Pairs of nonorthogonal directions in a transvection orbit -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

theorem bridge (hx : x ∈ directions H u) (hy : y ∈ directions H u) :
    ∃ g ∈ H, g x = y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  refine ⟨b*a⁻¹,H.mul_mem hb (H.inv_mem ha),?_⟩
  rw [LinearEquiv.mul_apply,show a⁻¹ (a u) = u from a.symm_apply_apply u]

theorem Family.connected (t : F.Family H u) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ v ∈ directions H u, F.B x v ≠ 0 ∧ F.B y v ≠ 0 := by
  by_contra! hn
  let P := fun g : V ≃ₗ[k] V ↦ ∀ v ∈ directions H u, F.B (g x) v ≠ 0 → F.B y v = 0
  have step : ∀ v ∈ directions H u, ∀ b ∈ H, P b → ∀ s : k, s = 1 ∨ s = -1 →
      P (F.tau v s * b) := by
    intro v hv b _ hb s hs w hw hw'
    rw [LinearEquiv.mul_apply] at hw'
    by_cases he : F.B (b x) v = 0
    · rw [tau_apply,F.skew v (b x),he] at hw'
      simp only [neg_zero,mul_zero,zero_smul,add_zero] at hw'
      exact hb w hw hw'
    · let f := F.tau v s
      have hf : f ∈ H := by
        rcases hs with rfl|rfl
        · exact t.member hv
        · dsimp only [f]
          rw [← tau_inv]; exact H.inv_mem (t.member hv)
      have hfy : f y = y := by simp [f,F.skew v y,hb v hv he]
      obtain ⟨w,rfl⟩ := f.surjective w
      have hw₀ : w ∈ directions H u := by
        have hh : f⁻¹ (f w) ∈ directions H u := move (H.inv_mem hf) hw
        exact (show f⁻¹ (f w) = w from f.symm_apply_apply w) ▸ hh
      change F.B (f (b x)) (f w) ≠ 0 at hw'
      rw [t.iso hf] at hw'
      exact (congrArg (fun q ↦ F.B q (f w)) hfy.symm).trans
        ((t.iso hf y w).trans (hb w hw₀ hw'))
  obtain ⟨a,ha,ha'⟩ := t.spans x hx
  obtain ⟨b,hb,hb'⟩ := t.spans y hy
  obtain ⟨g,hg,rfl⟩ := bridge ha hb
  have he := t.word (P:=P) hn step hg
  exact hb' (he _ hb (by rw [t.iso hg]; exact ha'))

def Full (F : Form k V) (H : Subgroup (V ≃ₗ[k] V)) (x : V) : Prop :=
  ∀ s, F.tau x s ∈ H

theorem Full.zero (F : Form k V) (H : Subgroup (V ≃ₗ[k] V)) : F.Full H 0 := by
  intro s
  have he : F.tau 0 s = 1 := by ext x; simp
  rw [he]
  exact H.one_mem

theorem Full.scale (hx : F.Full H x) (s : k) : F.Full H (s • x) := by
  intro t
  rw [tau_scale]
  exact hx _

theorem Full.neg (hx : F.Full H x) : F.Full H (-x) := by
  simpa using hx.scale (-1:k)

theorem Full.plus (hx : F.Full H x) (hy : F.Full H y) (hne : F.B x y ≠ 0)
    (s : k) : F.Full H (x+s • y) := by
  let f := F.tau y (s / F.B y x)
  have hf : f ∈ H := hy _
  have e : f x = x+s • y := by rw [show f = _ from rfl,tau_apply,div_mul_cancel₀ _ (nonzero hne)]
  intro t
  rw [← e,(F.tau_iso _ _).conj]
  exact H.mul_mem (H.mul_mem hf (hx _)) (H.inv_mem hf)

theorem Full.add (hx : F.Full H x) (hy : F.Full H y) (hne : F.B x y ≠ 0) :
    F.Full H (x+y) := by simpa using hx.plus hy hne 1

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end
