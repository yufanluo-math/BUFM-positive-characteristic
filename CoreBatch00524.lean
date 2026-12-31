import CoreBatch00519
import CoreBatch00515
import BUFM.CompletedPairs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.LocallyConstant.Basic
import BUFM.PieceMinimal
import BUFM.TraceVariables
import CoreBatch00480
import CoreBatch00134
import CoreBatch00345
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases


-- Positive.AContinuousMapFromTheCompletedTensorOfLocalCoefficientRings
section




/-! # Assembling local maps on the completed tensor product -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open scoped TensorProduct
open IsLocalRing PiTensorProduct
universe u
set_option maxHeartbeats 1000000

variable {W R : Type u} [CommRing W] [CommRing R] [Algebra W R]
    {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra W (A i)]
    [Fintype ι] [DecidableEq ι]

variable [IsLocalRing W] [∀ i, IsLocalRing (A i)]

variable [IsLocalRing R] [IsLocalHom (algebraMap W R)]
    (f : ∀ i, A i →ₐ[W] R) [∀ i, IsLocalHom (f i).toRingHom]

theorem to_maximal : defining W A ≤ Ideal.comap (assemble f).toRingHom (maximalIdeal R) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_)
    (iSup_le fun i ↦ Ideal.map_le_iff_le_comap.mpr ?_)
  · intro x hx
    change assemble f (algebraMap W _ x) ∈ maximalIdeal R
    rw [AlgHom.commutes]
    exact map_nonunit _ x hx
  · intro x hx
    change assemble f (singleAlgHom i x) ∈ maximalIdeal R
    rw [assemble_single]
    exact map_nonunit (f i).toRingHom _ hx

abbrev completed (W : Type u) [CommRing W] [IsLocalRing W] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] [∀ i, Algebra W (A i)] :=
  AdicCompletion (defining W A) (⨂[W] i, A i)

def Induced (b : completed W A →+* R) : Prop :=
  Extends (maximalIdeal R) (assemble f).toRingHom b

theorem induced_exists [IsAdicComplete (maximalIdeal R) R] :
    ∃! b : completed W A →+* R, Induced f b :=
  extension (to_maximal f)

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.TheCompletedTensorMapHasClosedImageAndExtendsEveryMarkedMap
section


/-! # The closed image contains the base and the images of all the factors -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open scoped TensorProduct
open IsLocalRing PiTensorProduct
universe u
set_option maxHeartbeats 1000000

variable {W R : Type u} [CommRing W] [CommRing R] [Algebra W R]
    {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra W (A i)]
    [Fintype ι] [DecidableEq ι]

variable [IsLocalRing W] [∀ i, IsLocalRing (A i)]

open TameGeometry
variable [IsLocalRing R] [IsHausdorff (maximalIdeal R) R]
    {f : ∀ i, A i →ₐ[W] R} {b : completed W A →+* R}

theorem Induced.closed [Finite (ResidueField W)] [IsNoetherianRing W]
    (h : Induced f b) (ha : ∀ i, OverRing (algebraMap W (A i))) :
    Series.ClosedAt b.range.toAddSubgroup := by
  haveI : ∀ i, IsNoetherianRing (A i) := fun i ↦ (ha i).noeth
  haveI := residue_finite (W := W) (A := A) (fun i ↦ (ha i).onto)
  exact Extends.closed h defining_fg

theorem Induced.scalar (h : Induced f b) (x : W) :
    b (algebraMap (⨂[W] i, A i) _ (algebraMap W _ x)) = algebraMap W R x :=
  (Extends.base h _).trans ((assemble f).commutes _)

theorem Induced.factor (h : Induced f b) (i : ι) (x : A i) :
    b (algebraMap (⨂[W] i, A i) _ (singleAlgHom i x)) = f i x :=
  (Extends.base h _).trans (assemble_single f i x)

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.TheIntegralModelOfTheTwoDeterminationsOfOneFunction
section






/-! # The polynomial image in two factors subject to integrality -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology
/-- The integral model for the two values of one function. We take
the polynomial image over the function field and require integrality
in both factors. This makes sense without a prior identification
of the two generic components. -/
def pairModel (α β : ClosedAt k) :
    Subalgebra k[X] ((integralClosure k[X] (ClosedAt k)) × (integralClosure k[X] (ClosedAt k))) where
  carrier := {t | ∃ p : (FunctionFieldAt k)[X], aeval α p = t.1.val ∧ aeval β p = t.2.val}
  one_mem' := ⟨1,map_one _,map_one _⟩
  zero_mem' := ⟨0,map_zero _,map_zero _⟩
  mul_mem' := by
    rintro x y ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    exact ⟨p*q,by rw [map_mul,hp,hq]; rfl,by rw [map_mul,hp',hq']; rfl⟩
  add_mem' := by
    rintro x y ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    exact ⟨p+q,by rw [map_add,hp,hq]; rfl,by rw [map_add,hp',hq']; rfl⟩
  algebraMap_mem' r := by
    refine ⟨C (algebraMap k[X] (FunctionFieldAt k) r),?_,?_⟩
    · rw [aeval_C,← IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) (ClosedAt k)]
      rfl
    · rw [aeval_C,← IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) (ClosedAt k)]
      rfl

theorem pairModel.integral (α β : ClosedAt k) (x : pairModel α β) :
    IsIntegral k[X] x := by
  letI : Algebra.IsIntegral k[X] (pairModel α β) :=
    Algebra.IsIntegral.of_injective (pairModel α β).val Subtype.val_injective
  exact Algebra.IsIntegral.isIntegral x

end BUFM.PoleInertia

end
end


-- Positive.TheValuesOfIntegralFunctionsOnPointsJoinedOverShrinkingDiscs
section


/-! # Integral functions on points joined over every neighbourhood of zero -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology
/-- Join the two points in the inverse image of every neighbourhood of
the origin. The topology on points is pointwise convergence. -/
def joinedOverZero [TopologicalSpace k] [Algebra k[X] R] (l r : R →+* k) : Prop :=
  ∀ U ∈ 𝓝 (0 : k), ∃ A : Set (k × (R → k)),
    IsPreconnected A ∧ (0,⇑l) ∈ A ∧ (0,⇑r) ∈ A ∧
    ∀ t ∈ A, t.1 ∈ U ∧ ∃ f : R →+* k, (⇑f : R → k) = t.2 ∧
      f.comp (algebraMap k[X] R) = evalRingHom t.1

theorem planeValue.on_point [Algebra k[X] R] (f : R →+* k) {z : k}
    (hf : f.comp (algebraMap k[X] R) = evalRingHom z)
    {x : R} {P : k[X][X]} (he : aeval x P = 0) : planeValue P z (f x) = 0 := by
  rw [planeValue,← hf,← Polynomial.map_map,eval_map,eval₂_at_apply,eval_map,← aeval_def,he,map_zero]

theorem joinedOverZero.eq_on_integral [MetricSpace k] [ProperSpace k] [IsTopologicalRing k]
    [Algebra k[X] R] {l r : R →+* k} (h : joinedOverZero l r)
    (x : R) (hx : IsIntegral k[X] x) : l x = r x := by
  by_contra hne
  obtain ⟨P,hP,he⟩ := hx
  obtain ⟨d,hd,hd',hs⟩ := radius_missing_the_roots P hP _ _ hne
  obtain ⟨U,hU,hu⟩ := no_roots_near_the_sphere P _ _ hs
  obtain ⟨A,hA,hl,hr,hc⟩ := h U hU
  let g := fun t : k × (R → k) ↦ dist (t.2 x) (l x)
  have hg : Continuous g :=
    ((continuous_apply x).comp continuous_snd).dist continuous_const
  have hdA : d ∈ Set.Icc (g (0,⇑l)) (g (0,⇑r)) :=
    ⟨by simpa only [g,dist_self] using hd.le,hd'.le⟩
  obtain ⟨t,ht,htd⟩ := hA.intermediate_value hl hr hg.continuousOn hdA
  obtain ⟨hz,f,hf,heq⟩ := hc t ht
  apply hu t.1 hz (t.2 x) (Metric.mem_sphere.mpr htd)
  rw [← hf]
  exact planeValue.on_point f heq he

end BUFM.PoleInertia

end
end


-- Positive.ConnectivityOverSmallDiscsImpliesPreservationOfZeros
section



/-! # Connected sets over shrinking discs imply preservation of zeros -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology
theorem joinedOverZero.left [TopologicalSpace k] [Algebra k[X] R]
    {l r : R →+* k} (h : joinedOverZero l r) :
    l.comp (algebraMap k[X] R) = evalRingHom 0 := by
  obtain ⟨A,_,hl,_,hp⟩ := h Set.univ Filter.univ_mem
  obtain ⟨_,f,hf,he⟩ := hp _ hl
  have e : f = l := DFunLike.coe_injective hf
  exact e ▸ he

def firstPoint (α β : ClosedAt k) (ν : integralClosure k[X] (ClosedAt k) →+* k) :
    pairModel α β →+* k :=
  ν.comp (((AlgHom.fst k[X] _ _).comp (pairModel α β).val).toRingHom)

def secondPoint (α β : ClosedAt k) (ν : integralClosure k[X] (ClosedAt k) →+* k) :
    pairModel α β →+* k :=
  ν.comp (((AlgHom.snd k[X] _ _).comp (pairModel α β).val).toRingHom)

def smallConnection [TopologicalSpace k] (α β : ClosedAt k)
    (ν : integralClosure k[X] (ClosedAt k) →+* k) : Prop :=
  joinedOverZero (firstPoint α β ν) (secondPoint α β ν)

theorem smallConnection.above [TopologicalSpace k] {α β : ClosedAt k}
    {ν : integralClosure k[X] (ClosedAt k) →+* k} (h : smallConnection α β ν) :
    algebraMap k[X] (integralClosure k[X] (ClosedAt k)) X ∈ RingHom.ker ν := by
  have he := DFunLike.congr_fun (joinedOverZero.left h) X
  exact he.trans (Polynomial.eval_X (x:=(0 : k)))

theorem smallConnection.preserves [MetricSpace k] [ProperSpace k] [IsTopologicalRing k]
    {α β : ClosedAt k} {ν : integralClosure k[X] (ClosedAt k) →+* k}
    (h : smallConnection α β ν) : PreservesZeros (FunctionFieldAt k) (RingHom.ker ν) α β := by
  intro p x y hx hy hP
  let t : pairModel α β := ⟨(x,y),p,hx,hy⟩
  have e : ν x = ν y := joinedOverZero.eq_on_integral h t (pairModel.integral α β t)
  exact e.symm.trans (show ν x = 0 from hP)

end BUFM.PoleInertia

end
end


-- Positive.PolynomialOrbitsForCompactActionsOnADiscreteRing
section



/-! # Invariant polynomials for compact groups acting on discrete rings -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open scoped BigOperators
variable {G : Type u} [Group G]
/-- An action on a discrete ring, with all evaluation maps locally constant. -/
structure OnRing (G R : Type u) [Group G] [TopologicalSpace G] [CommRing R] where
  a : G → R →+* R
  unit : a 1 = RingHom.id R
  mul : ∀ g h, a (g * h) = (a g).comp (a h)
  lc : ∀ x, IsLocallyConstant (fun g ↦ a g x)

variable [TopologicalSpace G] (A : OnRing G R)

theorem OnRing.map_lc (p : R[X]) :
    IsLocallyConstant (fun g ↦ p.map (A.a g)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add]
    exact hp.comp₂ hq (· + ·)
  | monomial n r =>
    simp only [Polynomial.map_monomial]
    exact (A.lc r).comp (monomial n)

variable [CompactSpace G]

def OnRing.orbit (p : R[X]) : Finset R[X] := (A.map_lc p).range_finite.toFinset

theorem OnRing.mem_orbit (p q : R[X]) :
    q ∈ A.orbit p ↔ ∃ g, p.map (A.a g) = q := Set.Finite.mem_toFinset _

theorem OnRing.fixed_product (p : R[X]) (g : G) :
    (∏ q ∈ A.orbit p, q).map (A.a g) = ∏ q ∈ A.orbit p, q := by
  rw [Polynomial.map_prod]
  refine Finset.prod_bij (fun q _ ↦ q.map (A.a g)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq
    obtain ⟨h,rfl⟩ := (A.mem_orbit _ _).mp hq
    exact (A.mem_orbit _ _).mpr ⟨g * h,by dsimp only; rw [Polynomial.map_map,A.mul]⟩
  · intro q _ r _ eq
    have he := congrArg (Polynomial.map (A.a g⁻¹)) eq
    simpa only [Polynomial.map_map,← A.mul,inv_mul_cancel,A.unit,Polynomial.map_id] using he
  · intro q hq
    obtain ⟨h,rfl⟩ := (A.mem_orbit _ _).mp hq
    exact ⟨_, (A.mem_orbit _ _).mpr ⟨g⁻¹ * h,rfl⟩,
      by dsimp only; rw [Polynomial.map_map,← A.mul,mul_inv_cancel_left]⟩

end BUFM.PoleInertia

end
end


-- Positive.ConjugatingPrimesBySimultaneousNormTests
section


/-! # Conjugating two primes by a simultaneous test on finite sets -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open scoped BigOperators
variable {G : Type u} [Group G]
def recordTuple : List R → R[X]
  | [] => 0
  | x :: l => C x + X * recordTuple l

theorem recordTuple_zero (l : List R) (f : R →+* S) :
    (recordTuple l).map f = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp [recordTuple]
  | cons x l ih =>
    rw [recordTuple,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
      List.forall_mem_cons,← ih]
    constructor
    · intro h
      have h₀ := congrArg (fun p : S[X] ↦ p.coeff 0) h
      simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,coeff_zero] at h₀
      refine ⟨h₀,?_⟩
      rw [h₀,map_zero,zero_add] at h
      ext n
      rw [← coeff_X_mul _ n,h,coeff_zero,coeff_zero]
    · rintro ⟨h,k⟩
      rw [h,k,mul_zero,map_zero,zero_add]

variable [TopologicalSpace G] [CompactSpace G] (A : OnRing G R)

/-- A polynomial norm tests the simultaneous membership of finitely
many elements in a translate of a prime. -/
theorem OnRing.tuple_in_prime (P Q : Ideal R) [Q.IsPrime]
    (hf : ∀ x, (∀ g, A.a g x = x) → x ∈ P → x ∈ Q)
    (l : List R) (hl : ∀ x ∈ l, x ∈ P) :
    ∃ g, ∀ x ∈ l, A.a g x ∈ Q := by
  let p := recordTuple l
  let N := ∏ q ∈ A.orbit p, q
  have hp : N.map (Ideal.Quotient.mk P) = 0 := by
    rw [show N = ∏ q ∈ A.orbit p, q from rfl, Polynomial.map_prod]
    exact Finset.prod_eq_zero ((A.mem_orbit p p).mpr ⟨1,by rw [A.unit,Polynomial.map_id]⟩)
      ((recordTuple_zero _ _).mpr fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hl x hx))
  have hq : N.map (Ideal.Quotient.mk Q) = 0 := by
    ext n
    rw [coeff_zero,coeff_map,Ideal.Quotient.eq_zero_iff_mem]
    apply hf
    · intro g
      rw [← Polynomial.coeff_map]
      exact congrArg (fun t : R[X] ↦ t.coeff n) (A.fixed_product p g)
    · rw [← Ideal.Quotient.eq_zero_iff_mem,← Polynomial.coeff_map,hp,coeff_zero]
  dsimp only [N] at hq
  rw [Polynomial.map_prod,Finset.prod_eq_zero_iff] at hq
  obtain ⟨q,hq,h⟩ := hq
  obtain ⟨g,rfl⟩ := (A.mem_orbit p q).mp hq
  dsimp only [p] at h
  rw [Polynomial.map_map,recordTuple_zero] at h
  exact ⟨g,fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)⟩

/-- Primes with the same contraction to the invariant ring are conjugate
when the source is maximal. Only inclusion of the contractions is needed. -/
theorem OnRing.conjugate (P Q : Ideal R) (hP : P.IsMaximal) [Q.IsPrime]
    (hf : ∀ x, (∀ g, A.a g x = x) → x ∈ P → x ∈ Q) :
    ∃ g, ∀ x, A.a g x ∈ Q ↔ x ∈ P := by
  let t : P → Set G := fun x ↦ {g | A.a g x.val ∈ Q}
  have hc (x : P) : IsClosed (t x) :=
    isOpen_compl_iff.mp (A.lc x.val (Q : Set R)ᶜ)
  have hfin (u : Finset P) : (Set.univ ∩ ⋂ x ∈ u, t x).Nonempty := by
    let l := u.toList.map (fun x : P ↦ x.val)
    have hl : ∀ x ∈ l, x ∈ P := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.prop
    obtain ⟨g,hg⟩ := A.tuple_in_prime P Q hf l hl
    exact ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr (fun x hx ↦
      hg x.val (List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩))⟩
  obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty t hc hfin
  have e : P = Ideal.comap (A.a g) Q := hP.eq_of_le
    (Ideal.comap_isPrime (A.a g) Q).ne_top (fun x hx ↦ Set.mem_iInter.mp hg ⟨x,hx⟩)
  exact ⟨g,fun x ↦ by rw [e]; rfl⟩

end BUFM.PoleInertia

end
end


-- Positive.ThePolynomialAlgebraOnPositiveWordsAlone
section



/-! # The polynomial algebra on positive word variables -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
open Polar (Symmetry Point)
universe u
variable {R S V D : Type u} [CommRing R] [CommRing S] [CommRing V] [CommRing D]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {t : (d.δ.comp τ).ker → D} {u : ξ → U}

variable [Algebra S R] {κ : Type u} [Fintype κ] [DecidableEq κ]
    {a : V →+* Matrix κ κ S} {P : Ideal R} {j : V →+* R}
    {z : (d.δ.comp τ).ker → V} {J : Type u} [IsEmpty J] {p : J → V}
    {ν : Z →* Rˣ}

open MvPolynomial
def readPositive {G : Type u} (r : G → R) : MvPolynomial G S →+* R :=
  eval₂Hom (algebraMap S R) r

theorem positive_determines {G : Type u} (a : MvPolynomial G S →+* Matrix κ κ S) (r : G → R) :
    Determines a (readPositive r) (0 : ULift.{u} Empty → MvPolynomial G S) X := by
  intro D _ _ _ b _ v _ hs _ ht
  suffices he : v = b.comp (readPositive r) from DFunLike.congr_fun he
  apply MvPolynomial.ringHom_ext
  · intro s
    rw [RingHom.comp_apply,readPositive,eval₂Hom_C]
    exact hs s
  exact ht

end BUFM.Patch

end
end


-- Positive.DimensionOfTheTraceSupportWithoutTheFirstFrame
section



/-! # Dimension of the trace support at a spanning point in the frame convention of Section 15 -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
open Polar (Symmetry Point)
universe u
variable {R S V D : Type u} [CommRing R] [CommRing S] [CommRing V] [CommRing D]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {t : (d.δ.comp τ).ker → D} {u : ξ → U}

variable [Algebra S R] {κ : Type u} [Fintype κ] [DecidableEq κ]
    {a : V →+* Matrix κ κ S} {P : Ideal R}
    {z : (d.δ.comp τ).ker → V} {J : Type u} [IsEmpty J] {p : J → V}
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]

variable [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [Module.Flat S R] [IsDomain S]
    {I : ℕ → Ideal S} 
    {Ω : Ideal R → Prop} {n b : ℕ}

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    [IsLocalHom (algebraMap S R)] {h₀ : ξ}


open MvPolynomial
omit [IsDomain S] in
theorem dimension_of_the_trace_support
    (CA : Heights.{u}) (CF : CompleteFinite.{u}) (RB : RestrictedBurnside.{u})
    (T : System (MvPolynomial (d.δ.comp τ).ker S) κ I)
    (h : OpLaws T.op d τ (u h₀) ω X)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hc : Polar.AdicPoints σ) (hu : Marked.Generates u)
    (hw : T.Traces X (Fintype.card ι))
    (hp : P ∈ (Ideal.map (readPositive fun g ↦ (evenMat σ he g).trace)
        (RingHom.ker T.op)).minimalPrimes)
    (hs : SpansAt (evenMat σ he) P)
    {s : ℕ} (hd : ringKrullDim R =
      ((n + (Fintype.card ξ + s - 1) * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞)) :
    ((n + s * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  let r := fun g ↦ (evenMat σ he g).trace
  haveI : Nonempty ξ := ⟨h₀⟩
  have hx : Fintype.card ξ + s - 1 = s + (Fintype.card ξ - 1) := by
    have := Fintype.card_pos (α := ξ)
    omega
  rw [hx, Nat.add_mul, ← Nat.add_assoc] at hd
  exact T.profinite_trace_lower CA CF RB h hν he hc hu (fun _ ↦ eval₂Hom_C _ _ _)
    (positive_determines T.op r) hw (fun _ ↦ eval₂Hom_X' _ _ _) hp hs hd

end BUFM.Patch

end
end


-- Positive.TheDimensionOfTheTraceSupportInSectionFifteen
section





/-! # The dimension of the support on the spanning locus in Section 15 -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
open Polar (Symmetry Point)
universe u
variable {R S V D : Type u} [CommRing R] [CommRing S] [CommRing V] [CommRing D]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {t : (d.δ.comp τ).ker → D} {u : ξ → U}

variable [Algebra S R] {κ : Type u} [Fintype κ] [DecidableEq κ]
    {a : V →+* Matrix κ κ S} {P : Ideal R}
    {z : (d.δ.comp τ).ker → V} {J : Type u} [IsEmpty J] {p : J → V}
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]

variable [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [Module.Flat S R] [IsDomain S]
    {I : ℕ → Ideal S} 
    {Ω : Ideal R → Prop} {n b : ℕ}

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    [IsLocalHom (algebraMap S R)] {h₀ : ξ}


open MvPolynomial
open Parameters.Punctured.Cohomology
omit [IsDomain S] in
theorem positive_word_support
    (C : ClassicalResults.{u}) (NS : OpenPowers.{u})
    (T : System (MvPolynomial (d.δ.comp τ).ker S) κ I)
    (h : OpLaws T.op d τ (u h₀) ω X)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hc : Polar.AdicPoints σ) (hu : Marked.Generates u)
    (hw : T.Traces X (Fintype.card ι))
    (hp : P ∈ (Ideal.map (readPositive fun g ↦ (evenMat σ he g).trace)
        (RingHom.ker T.op)).minimalPrimes)
    (hs : SpansAt (evenMat σ he) P)
    {s : ℕ} (hd : ringKrullDim R =
      ((n + (Fintype.card ξ + s - 1) * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞)) :
    ((n + s * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) :=
  dimension_of_the_trace_support (heights_from_local_cohomology C)
    CompleteAlgebra.complete_finite NS.bounded T h hν he hc hu hw hp hs hd

end BUFM.Patch

end
end


-- Extended755.E182
section


/-! # A short difference escapes any prescribed complex hyperplane. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

omit [Nonempty I] in
theorem missing_le (j : I) (w : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ ‖w j‖)
    (hj : 0 < ‖w j‖) (z : I → ℤ) (hz : ∑ i, (z i : ℂ)*w i = 0) :
    (z j).natAbs ≤ ∑ i, if i = j then 0 else (z i).natAbs := by
  let t (i : I) := (z i : ℂ)*w i
  have e : (∑ i, if i = j then 0 else t i) = -t j := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (∑ i, if i = j then 0 else t i) + ∑ i, if i = j then t i else 0 := by
        rw [Fintype.sum_ite_eq']
      _ = ∑ i, t i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ ↦ by split <;> simp)
      _ = 0 := hz
  have nt (i : I) : ‖t i‖ = ((z i).natAbs:ℝ) * ‖w i‖ := by
    simp only [t,norm_mul,Complex.norm_intCast,Int.cast_natAbs,Int.cast_abs]
  let v (i : I) := if i = j then 0 else (z i).natAbs
  have h : ((z j).natAbs:ℝ) * ‖w j‖ ≤ (↑(∑ i, v i):ℝ) * ‖w j‖ := by
    calc
      _ = ‖∑ i, if i = j then 0 else t i‖ := by rw [e,norm_neg,nt]
      _ ≤ ∑ i, ‖if i = j then 0 else t i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (v i : ℝ) * ‖w j‖ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases he : i = j
        · simp [he,v]
        · simp only [if_neg he,nt,v]
          exact mul_le_mul_of_nonneg_left (hw i) (by positivity)
      _ = _ := by rw [Nat.cast_sum, Finset.sum_mul]
  have e' := (mul_le_mul_iff_of_pos_right hj).mp h
  exact_mod_cast e'

theorem missing_small (j : I) {d C : ℕ} (hd : 0 < d)
    (z : I → ℤ) (h : ∀ i, i ≠ j → Fintype.card I*C*(z i).natAbs < d)
    (hj : (z j).natAbs ≤ ∑ i, if i = j then 0 else (z i).natAbs) :
    ∀ i, C * (z i).natAbs < d := by
  have hn : 0 < Fintype.card I := Fintype.card_pos
  intro i
  by_cases he : i = j
  · subst i
    refine lt_of_le_of_lt (Nat.mul_le_mul_left C hj) ?_
    apply (Nat.mul_lt_mul_left hn).mp
    rw [← mul_assoc,Finset.mul_sum]
    let v (i : I) := Fintype.card I * C * (if i = j then 0 else (z i).natAbs)
    have hv (i : I) : v i < d := by
      by_cases e : i = j
      · simpa only [v,if_pos e,mul_zero] using hd
      · simpa only [v,if_neg e] using h i e
    have ha : ∑ i, v i < ∑ _ : I, d := Finset.sum_lt_sum
      (fun i _ ↦ (hv i).le) ⟨j,Finset.mem_univ _, hv j⟩
    rw [Finset.sum_const, Finset.card_univ,smul_eq_mul] at ha
    exact ha
  · have r := h i he
    rw [mul_assoc] at r
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn) r

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

/-- A bounded difference escapes any one prescribed complex hyperplane.
The bound depends only on the separation constant and the number of
coordinates. Both arrays are allowed to vary with the denominator. -/
theorem escape {C d : ℕ} (hc : 0 < C) (hd : 0 < d)
    (red : (I → ℕ) → I → ℕ) (hr : ∀ a i, red a i < d*d)
    (hs : ∀ a b, (∀ i, C * (diff (red a) (red b) i).natAbs < d) → red a = red b)
    (ht : ∀ a b, red a = red b → (∀ i, C * (diff a b i).natAbs < d) → a = b)
    (w : I → ℂ) (hw : ∃ i, w i ≠ 0) :
    ∃ a b, red a = red b ∧ (∀ i, (diff a b i).natAbs < bound (Fintype.card I) C * d) ∧
      ∑ i, (diff a b i : ℂ)*w i ≠ 0 := by
  obtain ⟨j,-,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖w i‖)
    Finset.univ_nonempty
  obtain ⟨k,hk⟩ := hw
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hj k (Finset.mem_univ _))
  obtain ⟨a,b,ne,h,h₁,h₂⟩ := collision j hc hd red hr
  have e := hs a b h₁
  refine ⟨a,b,e,h,fun z ↦ ne (ht a b e ?_)⟩
  exact missing_small j hd _ h₂ (missing_le j w (fun i ↦ hj i (Finset.mem_univ _)) hp _ z)

end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E183
section


/-! # A spanning set of short vectors with bounds independent of the denominator. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

variable {L V : Type u} [Field L] [CharZero L] [AddCommGroup V] [Module L V]

def realize (e : I → V) (z : I → ℤ) : V := ∑ i, z i • e i

def short (L : Type u) [Field L] [Module L V] (e : I → V)
    (d : ℕ) (z : I → ℤ) : V := (d : L)⁻¹ • realize e z

omit [Fintype I] [DecidableEq I] [Nonempty I] [CharZero L] in
theorem detects (σ : L →+* ℂ) (e : I → V)
    (he : Submodule.span L (Set.range e) = ⊤) (f : V →ₗ[L] L) (hf : f ≠ 0) :
    ∃ i, σ (f (e i)) ≠ 0 := by
  by_contra! h
  have hle : Submodule.span L (Set.range e) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (σ.injective ((h i).trans (map_zero σ).symm))
  exact hf (LinearMap.ker_eq_top.mp (top_unique (he ▸ hle)))

omit [DecidableEq I] [Nonempty I] in
theorem test_short (σ : L →+* ℂ) (e : I → V) {d : ℕ} (hd : 0 < d)
    (f : V →ₗ[L] L) (z : I → ℤ) (h : f (short L e d z) = 0) :
    ∑ i, (z i : ℂ)*σ (f (e i)) = 0 := by
  have h₀ : (d:L) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [short,map_smul,smul_eq_mul,mul_eq_zero] at h
  have h' := congrArg σ (h.resolve_left (inv_ne_zero h₀))
  simpa only [realize,map_sum,map_zsmul,zsmul_eq_mul,map_mul,map_intCast,map_zero] using h'

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

variable {L V : Type u} [Field L] [CharZero L] [AddCommGroup V] [Module L V]

def bounded (L : Type u) [Field L] [Module L V] (e : I → V) (C d : ℕ) (P : V → Prop) :
    Set V :=
  {v | P v ∧ ∃ z : I → ℤ, (∀ i, (z i).natAbs < bound (Fintype.card I) C * d) ∧
    short L e d z = v}

theorem spanning (σ : L →+* ℂ) (e : I → V) (he : Submodule.span L (Set.range e) = ⊤)
    {C d : ℕ} (hc : 0 < C) (hd : 0 < d)
    (red : (I → ℕ) → I → ℕ) (hr : ∀ a i, red a i < d*d)
    (hs : ∀ a b, (∀ i, C * (diff (red a) (red b) i).natAbs < d) → red a = red b)
    (ht : ∀ a b, red a = red b → (∀ i, C * (diff a b i).natAbs < d) → a = b)
    (P : V → Prop) (hp : ∀ a b, red a = red b → P (short L e d (diff a b))) :
    Submodule.span L (bounded L e C d P) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hk⟩ :=
    (Submodule.span L (bounded L e C d P)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  obtain ⟨a,b,hab,hm,hz⟩ := escape hc hd red hr hs ht (fun i ↦ σ (f (e i)))
    (detects σ e he f hf)
  apply hz
  apply test_short σ e hd f
  exact LinearMap.mem_ker.mp (hk (Submodule.subset_span
    (show short L e d (diff a b) ∈ bounded L e C d P from ⟨hp a b hab,_,hm,rfl⟩)))

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

variable {L V : Type u} [Field L] [CharZero L] [AddCommGroup V] [Module L V]

def separated (L : Type u) [Field L] [Module L V] (e : I → V)
    (C d : ℕ) (P : V → Prop) : Prop :=
  ∀ z : I → ℤ, P (short L e d z) → (∀ i, C * (z i).natAbs < d) → ∀ i, z i = 0

omit [DecidableEq I] [Nonempty I] [CharZero L] in
theorem eq_of_small_diff {e : I → V} {C d : ℕ} {P : V → Prop} (hs : separated L e C d P)
    (a b : I → ℕ) (hp : P (short L e d (diff a b)))
    (h : ∀ i, C * (diff a b i).natAbs < d) : a = b := by
  funext i
  exact Nat.cast_injective (R:=ℤ) (sub_eq_zero.mp (hs _ hp h i))

/-- Only a two-sided separation estimate and the two reduction properties
are needed, even if the chosen denominator is highly composite. -/
theorem spanning_reduced (σ : L →+* ℂ) (e : I → V) (he : Submodule.span L (Set.range e) = ⊤)
    {C d : ℕ} (hc : 0 < C) (hd : 0 < d) {P Q : V → Prop}
    (sp : separated L e C d P) (sq : separated L e C d Q)
    (red : (I → ℕ) → I → ℕ) (hr : ∀ a i, red a i < d*d)
    (hq : ∀ a b, Q (short L e d (diff (red a) (red b))))
    (hp : ∀ a b, red a = red b → P (short L e d (diff a b))) :
    Submodule.span L (bounded L e C d P) = ⊤ :=
  spanning σ e he hc hd red hr
    (fun a b ↦ eq_of_small_diff sq _ _ (hq a b))
    (fun a b h ↦ eq_of_small_diff sp _ _ (hp a b h)) P hp

end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E184
section







/-! # A Hermitian norm that is integral and small in every embedding vanishes. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Module Matrix
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

theorem small_integer {a : L} (h : IsIntegral ℤ a) (hs : ∀ φ : L →+* ℂ, ‖φ a‖ < 1) :
    a = 0 := by
  by_contra ha
  let b : 𝓞 L := ⟨a,h⟩
  have hb : b ≠ 0 := fun e ↦ ha (congrArg (fun x : 𝓞 L ↦ (x:L)) e)
  have k (w : InfinitePlace L) : w (b:L) < 1 := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact hs _
  let w := Classical.arbitrary (InfinitePlace L)
  exact not_le.mpr (k w) (InfinitePlace.one_le_of_lt_one hb (fun {_} _ ↦ k _))

def inner (c : L →+* L) (x y : ι → L) : L := ∑ i, x i * c (y i)

def complexConjugation (c : L →+* L) : Prop :=
  ∀ (φ : L →+* ℂ) a, φ (c a) = star (φ a)

omit [Nonempty ι] [NumberField L] in
theorem inner_zero {c : L →+* L} (hc : complexConjugation c) (φ : L →+* ℂ)
    {x : ι → L} (h : inner c x x = 0) : x = 0 := by
  have e : ∑ i, ‖φ (x i)‖^2 = 0 := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum,Complex.ofReal_zero,← map_zero φ,← h]
    unfold inner
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hc, Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq]
  funext j
  have hv : ‖φ (x j)‖^2 ≤ 0 := (Finset.single_le_sum
    (f:=fun i ↦ ‖φ (x i)‖^2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq e
  exact φ.injective ((norm_eq_zero.mp (by nlinarith : ‖φ (x j)‖ = 0)).trans (map_zero φ).symm)

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Module Matrix
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

omit [Nonempty ι] [NumberField L] in
theorem inner_bound {c : L →+* L} (hc : complexConjugation c) (φ : L →+* ℂ)
    {x y : ι → L} {B : ℝ} (hx : ∀ i, ‖φ (x i)‖ ≤ B) (hy : ∀ i, ‖φ (y i)‖ ≤ B) :
    ‖φ (inner c x y)‖ ≤ (Fintype.card ι : ℝ) * (B * B) := by
  unfold inner
  rw [map_sum]
  calc
    _ ≤ ∑ i, ‖φ (x i * c (y i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, B * B := Finset.sum_le_sum fun i _ ↦ by
      rw [map_mul,norm_mul,hc,Complex.star_def,RCLike.norm_conj]
      exact mul_le_mul (hx i) (hy i) (norm_nonneg _) ((norm_nonneg _).trans (hx i))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem separated_zero {c : L →+* L} (hc : complexConjugation c)
    (φ : L →+* ℂ) {x : ι → L} (h : IsIntegral ℤ (inner c x x))
    {B : ℝ} (hb : (Fintype.card ι : ℝ) * B < 1)
    (hx : ∀ ψ : L →+* ℂ, ∀ i, ‖ψ (x i)‖ ≤ B) : x = 0 := by
  have h₀ : 0 ≤ B := (norm_nonneg _).trans (hx φ (Classical.arbitrary ι))
  have hn : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α:=ι))
  have h₁ : B ≤ 1 := le_trans (by nlinarith : B ≤ (Fintype.card ι : ℝ) * B) hb.le
  apply inner_zero hc φ
  apply small_integer h
  intro ψ
  refine lt_of_le_of_lt (inner_bound hc ψ (hx ψ) (hx ψ)) ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith : B * B ≤ B)
    (by positivity : 0 ≤ (Fintype.card ι : ℝ))) hb

end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E185
section


/-! # Uniform separation for every positive denominator. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Module Matrix
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

variable {I : Type u} [Fintype I]

omit [NumberField L] [Nonempty ι] [Fintype ι] in
theorem short_entry (e : I → ι → L) {d : ℕ} (hd : 0 < d)
    (z : I → ℤ) (φ : L →+* ℂ) (j : ι) {A B : ℝ} (ha : 0 ≤ A)
    (he : ∀ i, ‖φ (e i j)‖ ≤ A) (hz : ∀ i, ((z i).natAbs:ℝ) ≤ B*d) :
    ‖φ (short L e d z j)‖ ≤ (Fintype.card I:ℝ) * A * B := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [short, Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_natCast,norm_mul,norm_inv,
    Complex.norm_natCast,inv_mul_le_iff₀ hd']
  simp only [realize, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]
  simp only [zsmul_eq_mul]
  calc
    _ ≤ ∑ i, ‖(z i:ℂ) * φ (e i j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, B * d * A := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul,Complex.norm_intCast,← Int.cast_abs,← Int.cast_natAbs]
      exact (mul_le_mul_of_nonneg_left (he i) (by positivity : (0:ℝ) ≤ (z i).natAbs)).trans
        (mul_le_mul_of_nonneg_right (hz i) ha)
    _ = (d:ℝ) * (↑(Fintype.card I) * A * B) := by
      rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
      ring

omit [Nonempty ι] in
theorem simultaneous_bound (e : I → ι → L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ : L →+* ℂ) j i, ‖φ (e i j)‖ ≤ A := by
  let f : (L →+* ℂ) × ι × I → ℝ := fun s ↦ ‖s.1 (e s.2.2 s.2.1)‖
  obtain ⟨a,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max a 0,le_max_right _ _,fun φ j i ↦
    (h (Set.mem_range_self (f:=f) (φ,j,i))).trans (le_max_left _ _)⟩

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Module Matrix
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

variable {I : Type u} [Fintype I]

/-- A common separation constant for every lattice whose Hermitian norms
are integral, at every choice of the common denominator. -/
theorem uniform_separation (e : I → ι → L)
    (he : ∀ z : I → ℤ, realize e z = 0 → ∀ i, z i = 0)
    {c : L →+* L} (hc : complexConjugation c) (φ : L →+* ℂ) :
    ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ P : (ι → L) → Prop,
      (∀ x, P x → IsIntegral ℤ (inner c x x)) → separated L e C d P := by
  obtain ⟨A,ha,hb⟩ := simultaneous_bound e
  obtain ⟨C,hC⟩ := exists_nat_gt ((Fintype.card ι : ℝ) * (Fintype.card I * A))
  have hp : (0:ℝ) < C := lt_of_le_of_lt (by positivity) hC
  refine ⟨C,by exact_mod_cast hp,?_⟩
  intro d hd P hP z hz h
  have v : (Fintype.card ι : ℝ) * (Fintype.card I * A * (C:ℝ)⁻¹) < 1 := by
    rw [← mul_assoc,mul_inv_lt_iff₀ hp,one_mul]
    exact hC
  have ht (i : I) : ((z i).natAbs:ℝ) ≤ (C:ℝ)⁻¹ * d := by
    rw [le_inv_mul_iff₀ hp]
    exact_mod_cast (h i).le
  have hx := separated_zero hc φ (hP _ hz) v
    (fun ψ j ↦ short_entry e hd z ψ j ha (hb ψ j) ht)
  have hne : (d:L) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact he z ((smul_eq_zero.mp hx).resolve_left (inv_ne_zero hne))

end BUFM.PositiveBG.LatticeCount

end
end
