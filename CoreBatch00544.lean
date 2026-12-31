import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Localization.FractionRing
import CoreBatch00312
import CoreBatch00464
import CoreBatch00515
import Mathlib.Order.Filter.Ultrafilter.Basic
import BUFM.SingleSemisimple
import Positive.Generic
import BUFM.FiniteSeparation
import CoreBatch00525
import CoreBatch00118
import CoreBatch00524


-- Positive.EmbeddingAPrincipalOpenInAFormalDiscAtAnyPoint
section




/-! # The formal disc at a point of a principal open of the affine line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Split
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
open Polynomial
variable {K k : Type u} [Field K] [Field k]
def shift (f : K[X] →+* k) : K[X] →+* PowerSeries k :=
  coeToPowerSeries.ringHom.comp
    ((taylorAlgHom (f X)).toRingHom.comp (mapRingHom (f.comp C)))

theorem shift_injective (f : K[X] →+* k) : Function.Injective (shift f) :=
  (Polynomial.coe_injective k).comp
    ((taylor_injective (f X)).comp (Polynomial.map_injective _ (f.comp C).injective))

theorem shift_constant (f : K[X] →+* k) :
    (PowerSeries.constantCoeff k).comp (shift f) = f := by
  apply Polynomial.ringHom_ext'
  · ext a
    change PowerSeries.constantCoeff k
      ((taylor (f X) (Polynomial.map (f.comp C) (C a)) : k[X]) : PowerSeries k) = f (C a)
    simp
  · change PowerSeries.constantCoeff k
      ((taylor (f X) (Polynomial.map (f.comp C) X) : k[X]) : PowerSeries k) = f X
    simp

theorem shifted_section {R : Type u} [CommRing R] [Algebra K[X] R]
    (d : K[X]) [IsLocalization.Away d R] (f : R →+* k) :
    ∃ j : R →+* PowerSeries k, Function.Injective j ∧
      (PowerSeries.constantCoeff k).comp j = f := by
  let g := f.comp (algebraMap K[X] R)
  have hu : IsUnit (shift g d) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← RingHom.comp_apply, shift_constant]
    exact (IsLocalization.Away.algebraMap_isUnit (S := R) d).map f
  let j : R →+* PowerSeries k := IsLocalization.Away.lift d hu
  have hj (x : K[X]) : j (algebraMap K[X] R x) = shift g x :=
    IsLocalization.Away.lift_eq d hu x
  refine ⟨j, ?_, ?_⟩
  · rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)]
    intro x y
    refine ⟨congrArg j, ?_⟩
    rw [hj, hj]
    exact fun h ↦ congrArg (algebraMap K[X] R) (shift_injective g h)
  · apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro x
    change PowerSeries.constantCoeff k (j (algebraMap K[X] R x)) = g x
    rw [hj, ← RingHom.comp_apply, shift_constant]
end BUFM.PositiveBG.LinePaths.Split

end
end


-- Positive.SubstitutionByAParameterOfOrderOne
section




/-! # Substituting a unit times the parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 410000
variable {k : Type u} [Field k]
def substituteUnit (u : k⟦X⟧ˣ) : k⟦X⟧ →ₐ[k] k⟦X⟧ :=
  MvPowerSeries.substAlgHom (a:=fun _ : Unit ↦ (u.val * X : k⟦X⟧))
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ ↦ by
      change constantCoeff k (u.val * X) = 0
      simp))

theorem substituteUnit_X (u : k⟦X⟧ˣ) : substituteUnit u X = u.val * X :=
  MvPowerSeries.substAlgHom_X _ ()

theorem substituteUnit_C (u : k⟦X⟧ˣ) (a : k) :
    substituteUnit u (C k a) = C k a := (substituteUnit u).commutes a
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TheInverseOfAFormalChangeOfParameter
section


/-! # The inverse by successive division by a uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 410000
variable {k : Type u} [Field k]
def peel (f : k⟦X⟧) := PowerSeries.mk fun i ↦ coeff k (i+1) f

theorem reassemble (f : k⟦X⟧) : f = peel f * X + C k (constantCoeff k f) :=
  eq_shift_mul_X_add_const f

def nextSeries (u : k⟦X⟧ˣ) (g : k⟦X⟧) := u.inv * peel g

def digits (u : k⟦X⟧ˣ) : ℕ → k⟦X⟧ → k
  | 0, g => constantCoeff k g
  | n+1, g => digits u n (nextSeries u g)

def development (u : k⟦X⟧ˣ) (g : k⟦X⟧) := PowerSeries.mk fun n ↦ digits u n g

theorem develop_step (u : k⟦X⟧ˣ) (g : k⟦X⟧) :
    development u g = development u (nextSeries u g) * X + C k (constantCoeff k g) := by
  have ht : peel (development u g) = development u (nextSeries u g) := by
    ext n
    rw [peel,coeff_mk,development,coeff_mk,development,coeff_mk,digits]
  have hc : constantCoeff k (development u g) = constantCoeff k g := by
    rw [← coeff_zero_eq_constantCoeff,development,coeff_mk,digits,coeff_zero_eq_constantCoeff]
  exact (reassemble (development u g)).trans (by rw [ht,hc])

theorem replace_step (u : k⟦X⟧ˣ) (f : k⟦X⟧) :
    substituteUnit u f =
      (substituteUnit u (peel f) * u.val) * X + C k (constantCoeff k f) := by
  conv_lhs => rw [reassemble f]
  rw [map_add,map_mul,substituteUnit_X,substituteUnit_C,mul_assoc]

theorem replace_constant (u : k⟦X⟧ˣ) (f : k⟦X⟧) :
    constantCoeff k (substituteUnit u f) = constantCoeff k f := by
  rw [replace_step]
  simp

theorem replace_next (u : k⟦X⟧ˣ) (f : k⟦X⟧) :
    nextSeries u (substituteUnit u f) = substituteUnit u (peel f) := by
  have he := (reassemble (substituteUnit u f)).symm.trans (replace_step u f)
  rw [replace_constant] at he
  have hp := mul_right_cancel₀ X_ne_zero (add_right_cancel he)
  rw [nextSeries,hp,mul_comm _ u.val, ← mul_assoc,u.inv_val,one_mul]

theorem replace_left (u : k⟦X⟧ˣ) : Function.LeftInverse (development u) (substituteUnit u) := by
  intro f
  ext n
  rw [development,coeff_mk]
  induction n generalizing f with
  | zero => rw [digits,coeff_zero_eq_constantCoeff,replace_constant]
  | succ n ih => rw [digits,replace_next,ih,peel,coeff_mk]

theorem next_reassemble (u : k⟦X⟧ˣ) (g : k⟦X⟧) :
    g = nextSeries u g * (u.val * X) + C k (constantCoeff k g) := by
  rw [nextSeries,mul_comm u.inv,← mul_assoc, mul_assoc (peel g),u.inv_val,mul_one]
  exact reassemble g

theorem replace_right (u : k⟦X⟧ˣ) : Function.RightInverse (development u) (substituteUnit u) := by
  intro g
  ext n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    conv_lhs => rw [develop_step u g,map_add,map_mul,substituteUnit_X,substituteUnit_C]
    conv_rhs => rw [next_reassemble u g]
    rw [map_add,map_add,coeff_mul,coeff_mul]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro ij h
    by_cases hj : ij.2 = 0
    · rw [hj, coeff_zero_eq_constantCoeff]
      simp
    · have hm := Finset.mem_antidiagonal.mp h
      rw [ih ij.1 (by omega)]

def changeParameter (u : k⟦X⟧ˣ) : k⟦X⟧ ≃+* k⟦X⟧ :=
  RingEquiv.ofBijective (substituteUnit u).toRingHom
    ⟨(replace_left u).injective,(replace_right u).surjective⟩

theorem changeParameter_X (u : k⟦X⟧ˣ) : changeParameter u X = u.val * X :=
  substituteUnit_X u

theorem changeParameter_C (u : k⟦X⟧ˣ) (a : k) : changeParameter u (C k a) = C k a :=
  substituteUnit_C u a
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.FunctorialityOfInductionOnSmoothVectors
section


/-! # Smooth induction respects intertwiners -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

/-- Composition with an intertwiner preserves the transformation rule
and the open stabilizer of a smooth induced vector. -/
def pushVector {σ : P →* Module.End F W} (e : V ≃ₗ[F] W)
    (h : ∀ p x, e (ρ p x) = σ p (e x)) (x : smoothVectors ρ) : smoothVectors σ :=
  ⟨fun g ↦ e (x.val g),fun p g ↦ by
    dsimp only
    rw [x.prop.1 p g,h],by
    filter_upwards [x.prop.2] with a ha
    exact fun g ↦ congrArg e (ha g)⟩

theorem push_iso {σ : P →* Module.End F W}
    (e : V ≃ₗ[F] W) (h : ∀ p x, e (ρ p x) = σ p (e x)) :
    ∃ f : smoothVectors ρ ≃ₗ[F] smoothVectors σ,
      ∀ g x, f (translate ρ g x) = translate σ g (f x) := by
  have h' : ∀ p x, e.symm (σ p x) = ρ p (e.symm x) := by
    intro p x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [← h,e.symm_apply_apply,e.symm_apply_apply]
  let f : smoothVectors ρ ≃ₗ[F] smoothVectors σ :=
    { toFun := pushVector e h
      invFun := pushVector e.symm h'
      left_inv := fun x ↦ Subtype.ext (funext fun g ↦ e.symm_apply_apply (x.val g))
      right_inv := fun x ↦ Subtype.ext (funext fun g ↦ e.apply_symm_apply (x.val g))
      map_add' := fun x y ↦ Subtype.ext (funext fun g ↦ map_add e (x.val g) (y.val g))
      map_smul' := fun a x ↦ Subtype.ext (funext fun g ↦ map_smul e a (x.val g)) }
  exact ⟨f,fun _ _ ↦ rfl⟩

end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheIsomorphismOfNormalizedInductionsOfIsomorphicFactors
section



/-! # The tensor isomorphism commutes with the normalizing scalar and projection to each block -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative
variable {F : Type u} [Field F] {d : Blocks ι D}
    {C : ∀ i, CompactModule F (P.hyp (D i))} {T : CompactModule F (P.hyp ι)}

/-- The normalized tensor action respects changes of representative
in each of the factors. -/
theorem tensor_iso {H : ∀ i, CompactModule F (P.hyp (D i))}
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (s : ∀ i, GL (D i) P.F →* Module.End F (H i).space)
    (degree : d.group P →* Multiplicative ℤ) (scale : Multiplicative ℤ →* Fˣ)
    (e : ∀ i, (C i).space ≃ₗ[F] (H i).space)
    (h : ∀ i g x, e i (r i g x) = s i g (e i x))
    (g : d.group P) (x : ⨂[F] i, (C i).space) :
    PiTensorProduct.congr e (d.tensor C r degree scale g x) =
      d.tensor H s degree scale g (PiTensorProduct.congr e x) := by
  have hm : (fun i ↦ (e i).toLinearMap ∘ₗ r i (d.project P i g)) =
      (fun i ↦ s i (d.project P i g) ∘ₗ (e i).toLinearMap) :=
    funext fun i ↦ LinearMap.ext (h i _)
  have hi := congrArg PiTensorProduct.map hm
  rw [PiTensorProduct.map_comp (fun i ↦ (e i).toLinearMap) (fun i ↦ r i (d.project P i g)),
    PiTensorProduct.map_comp (fun i ↦ s i (d.project P i g)) (fun i ↦ (e i).toLinearMap)] at hi
  change PiTensorProduct.congr e ((scale (degree g)).val •
    PiTensorProduct.map (fun i ↦ r i (d.project P i g)) x) = (scale (degree g)).val •
      PiTensorProduct.map (fun i ↦ s i (d.project P i g)) (PiTensorProduct.congr e x)
  rw [map_smul]
  exact congrArg ((scale (degree g)).val • ·) (LinearMap.congr_fun hi x)

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

theorem induced_tensor_iso {H : ∀ i, CompactModule F (P.hyp (D i))}
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (s : ∀ i, GL (D i) P.F →* Module.End F (H i).space)
    (degree : d.group P →* Multiplicative ℤ) (scale : Multiplicative ℤ →* Fˣ)
    (e : ∀ i, (C i).space ≃ₗ[F] (H i).space)
    (h : ∀ i g x, e i (r i g x) = s i g (e i x)) :
    ∃ f : smoothVectors (d.tensor C r degree scale) ≃ₗ[F] smoothVectors (d.tensor H s degree scale),
      ∀ g x, f (translate (d.tensor C r degree scale) g x) =
        translate (d.tensor H s degree scale) g (f x) :=
  push_iso (PiTensorProduct.congr e) (tensor_iso (d:=d) (C:=C) (H:=H) r s degree scale e h)

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.StabilizationOfRootsAndOfFractionsAlongAnUltrafilter
section



/-! # Pointwise stabilization along an ultrafilter for fractions and algebraic elements -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter
variable {ι : Type*} {D : Type*} (V : Ultrafilter ι)
/-- A family is constant on a member of the chosen ultrafilter. -/
def Settles (f : ι → D) : Prop := ∃ c, ∀ᶠ t in (V : Filter ι), f t = c

theorem Settles.const (c : D) : Settles V (fun _ ↦ c) :=
  ⟨c, Eventually.of_forall fun _ ↦ rfl⟩

variable {V}

theorem Settles.comp {D' : Type*} {f : ι → D} (hf : Settles V f) (g : D → D') :
    Settles V (fun i ↦ g (f i)) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨g c,hc.mono fun i hi ↦ congrArg g hi⟩

theorem Settles.two {D' D'' : Type*} {f : ι → D} {g : ι → D'}
    (hf : Settles V f) (hg : Settles V g) (l : D → D' → D'') :
    Settles V (fun i ↦ l (f i) (g i)) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨l c d,(hc.and hd).mono fun i hi ↦ congrArg₂ l hi.1 hi.2⟩

theorem Settles.finite_values {f : ι → D} (s : Finset D)
    (hf : ∀ᶠ i in (V : Filter ι), f i ∈ s) : Settles V f := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi⟩ := hf.exists
    simp at hi
  | @insert x s _ ih =>
    simp only [Finset.mem_insert,Ultrafilter.eventually_or] at hf
    exact hf.elim (fun h ↦ ⟨x,h⟩) ih

theorem Settles.polynomial {R : Type*} [CommRing R] (f : ι → R →+* E)
    (hc : ∀ x, Settles V (fun i ↦ f i x)) (p : R[X]) :
    Settles V (fun i ↦ p.map (f i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add]
    exact hp.two hq (· + ·)
  | monomial n x =>
    simp only [Polynomial.map_monomial]
    exact (hc x).comp (monomial n)

theorem Settles.algebraic {F : Type*} [Field F] [Algebra F L]
    (f : ι → L →+* E)
    (hc : ∀ x : F, Settles V (fun i ↦ f i (algebraMap F L x)))
    (x : L) (hx : IsAlgebraic F x) : Settles V (fun i ↦ f i x) := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq⟩ := Settles.polynomial (fun i ↦ (f i).comp (algebraMap F L)) hc p
  obtain ⟨j,hj⟩ := hq.exists
  have hn : q ≠ 0 := hj ▸ Polynomial.map_ne_zero hp
  refine Settles.finite_values q.roots.toFinset (hq.mono fun i hi ↦ ?_)
  dsimp only at hi
  rw [Multiset.mem_toFinset,mem_roots hn,Polynomial.IsRoot.def,← hi,← Polynomial.map_map,
    eval_map,eval₂_at_apply,eval_map,← aeval_def,he,map_zero]

theorem Settles.localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (f : ι → S →+* E)
    (hc : ∀ x : R, Settles V (fun i ↦ f i (algebraMap R S x))) (x : S) :
    Settles V (fun i ↦ f i x) := by
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj M x
  have e : (fun i ↦ f i x) =
      (fun i ↦ f i (algebraMap R S a) / f i (algebraMap R S b.val)) := by
    funext i
    apply (eq_div_iff ((IsLocalization.map_units S b).map (f i)).ne_zero).mpr
    rw [← map_mul]
    exact congrArg (f i) hab
  rw [e]
  exact (hc _).two (hc _) (· / ·)

end BUFM.PoleInertia

end
end


-- Positive.TheRingMapAndThePrimeDefinedByAFamilyOfBranches
section


/-! # Ultrafilter limits of homomorphisms and of primes -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter
variable {ι : Type*} {D : Type*} (V : Ultrafilter ι)
theorem hom_of_settles (f : ι → R →+* E)
    (hf : ∀ x : R, Settles V (fun i ↦ f i x)) :
    ∃ j : R →+* E, ∀ x, ∀ᶠ i in (V : Filter ι), f i x = j x := by
  choose j hj using hf
  refine ⟨{
    toFun := j
    map_zero' := ?_
    map_one' := ?_
    map_mul' := ?_
    map_add' := ?_
  },hj⟩
  · obtain ⟨i,hi⟩ := (hj 1).exists
    exact hi.symm.trans (map_one _)
  · intro x y
    obtain ⟨i,hxy,hx,hy⟩ := ((hj (x*y)).and ((hj x).and (hj y))).exists
    exact hxy.symm.trans ((map_mul (f i) x y).trans (congrArg₂ (· * ·) hx hy))
  · obtain ⟨i,hi⟩ := (hj 0).exists
    exact hi.symm.trans (map_zero _)
  · intro x y
    obtain ⟨i,hxy,hx,hy⟩ := ((hj (x+y)).and ((hj x).and (hj y))).exists
    exact hxy.symm.trans ((map_add (f i) x y).trans (congrArg₂ (· + ·) hx hy))

def commonIdeal (P : ι → Ideal R) : Ideal R where
  carrier := {x | ∀ᶠ i in (V : Filter ι), x ∈ P i}
  zero_mem' := Eventually.of_forall fun i ↦ zero_mem (P i)
  add_mem' hx hy := (Eventually.and hx hy).mono fun _ h ↦ add_mem h.1 h.2
  smul_mem' a _ hx := Eventually.mono hx fun i h ↦ (P i).smul_mem a h

theorem commonIdeal_prime (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) :
    (commonIdeal V P).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · apply (Ideal.ne_top_iff_one _).mpr
    intro h
    obtain ⟨i,hi⟩ := (show ∀ᶠ i in (V : Filter ι), (1 : R) ∈ P i from h).exists
    exact (Ideal.ne_top_iff_one _).mp (hP i).ne_top hi
  · intro x y h
    have hh : ∀ᶠ i in (V : Filter ι), x*y ∈ P i := h
    exact Ultrafilter.eventually_or.mp (hh.mono fun i hi ↦ (hP i).mem_or_mem hi)

theorem on_directed_tests {T : Type*} [Nonempty T] (A : T → Set ι)
    (hd : Directed (· ⊇ ·) A) (hn : ∀ t, (A t).Nonempty) :
    ∃ W : Ultrafilter ι, ∀ t, ∀ᶠ i in (W : Filter ι), i ∈ A t := by
  let F := fun t ↦ principal (A t)
  haveI : Nonempty ι := (hn (Classical.arbitrary T)).to_subtype.map Subtype.val
  have hF : Directed (· ≥ ·) F := by
    intro s t
    obtain ⟨r,hs,ht⟩ := hd s t
    exact ⟨r,principal_mono.mpr hs,principal_mono.mpr ht⟩
  haveI := iInf_neBot_of_directed hF (fun t ↦ principal_neBot_iff.mpr (hn t))
  refine ⟨Ultrafilter.of (iInf F),fun t ↦ ?_⟩
  exact (Ultrafilter.of_le _ (mem_iInf_of_mem t (mem_principal.mpr (Set.Subset.refl _))))

end BUFM.PoleInertia

end
end


-- Positive.OnlyTheParameterOfTheLineNeedsToBeFixed
section


/-! # Pointwise stabilization on the algebraic generic field -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter
variable {ι : Type*} {D : Type*} (V : Ultrafilter ι)
theorem Settles.numbers [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    (f : ι → L →+* E) (x : L) : Settles V (fun i ↦ f i x) := by
  apply Settles.algebraic (F:=ℚ) f _ x (Algebra.IsAlgebraic.isAlgebraic x)
  intro r
  have e : algebraMap ℚ L r = (r : L) := by simp
  exact ⟨(r : E),Eventually.of_forall fun i ↦ (congrArg (f i) e).trans (map_ratCast _ _)⟩

variable {V}

theorem Settles.from_X [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    (f : ι → L[X] →+* E) (ht : Settles V (fun i ↦ f i X)) (p : L[X]) :
    Settles V (fun i ↦ f i p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.two hq (· + ·)
  | monomial n x =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact (Settles.numbers V (fun i ↦ (f i).comp C) x).two
      (ht.comp (fun z ↦ z ^ n)) (· * ·)

/-- An arbitrary family of embeddings of the algebraic generic field
has a pointwise limit as soon as the parameter has a limit. The embeddings
on the algebraic constants can vary. -/
theorem Settles.generic_line [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    [Algebra L[X] R] (s : L[X]) [IsLocalization.Away s R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra R K] [Algebra F K] [IsScalarTower R F K] [Algebra.IsAlgebraic F K]
    (f : ι → K →+* E)
    (ht : Settles V (fun i ↦ f i (algebraMap R K (algebraMap L[X] R X))))
    (x : K) : Settles V (fun i ↦ f i x) := by
  apply Settles.algebraic (F:=F) f _ x (Algebra.IsAlgebraic.isAlgebraic x)
  apply Settles.localization (nonZeroDivisors R) (fun i ↦ (f i).comp (algebraMap F K))
  simp only [RingHom.comp_apply,← IsScalarTower.algebraMap_apply R F K]
  apply Settles.localization (Submonoid.powers s) (fun i ↦ (f i).comp (algebraMap R K))
  exact Settles.from_X (fun i ↦ ((f i).comp (algebraMap R K)).comp (algebraMap L[X] R)) ht

end BUFM.PoleInertia

end
end


-- Positive.ARegularInertiaElementThroughEveryInjectiveCoefficientMap
section


/-! # Powers detecting one inertia block after a change of coefficient embedding -/
set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {k : Type v} [Field k] {K : Type w} [Field K]
set_option maxHeartbeats 2200000
theorem Block.powers_iff {A : GL ι k} :
    Block A ↔ (A.val - 1)^Fintype.card ι = 0 ∧
      ∀ i < Fintype.card ι, (A.val - 1)^i ≠ 0 := by
  let f := Matrix.toLinAlgEquiv' (R := k) (n := ι)
  have h (d : ℕ) : (A.val - 1)^d = 0 ↔ (action A - 1)^d = 0 := by
    rw [← f.injective.eq_iff, map_pow, map_sub, map_one, map_zero]
    rfl
  constructor
  · intro ha
    obtain ⟨hz,hl⟩ := ha
    rw [finrank_pi] at hz hl
    exact ⟨(h _).mpr hz,fun i hi he ↦ hl i hi ((h _).mp he)⟩
  rintro ⟨hz,hl⟩
  constructor
  · rw [finrank_pi]
    exact (h _).mp hz
  intro i hi he
  rw [finrank_pi] at hi
  exact hl i hi ((h _).mpr he)
end BUFM.SingleBlock
end

set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {k : Type v} [Field k] {K : Type w} [Field K]
set_option maxHeartbeats 2200000
variable {O : Type*} [CommRing O]
theorem Block.injected_power_iff (i : O →+* k) (hi : Function.Injective i)
    (A : GL ι O) (m : ℕ) :
    ((GeneralLinearGroup.map i A).val - 1)^m = 0 ↔ (A.val - 1)^m = 0 := by
  have hin : Function.Injective (i.mapMatrix (m := ι)) := by
    intro B C h
    ext x y
    exact hi (congrFun (congrFun h x) y)
  change (i.mapMatrix A.val - 1)^m = 0 ↔ _
  rw [← hin.eq_iff,map_pow,map_sub,map_one,map_zero]

theorem Block.change_embedding {i : O →+* k} {j : O →+* K}
    (hi : Function.Injective i) (hj : Function.Injective j)
    {A : GL ι O} (h : Block (GeneralLinearGroup.map i A)) :
    Block (GeneralLinearGroup.map j A) := by
  rw [powers_iff] at h ⊢
  simp only [ne_eq, injected_power_iff i hi, injected_power_iff j hj] at h ⊢
  exact h
end BUFM.SingleBlock
end

set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {k : Type v} [Field k] {K : Type w} [Field K]
set_option maxHeartbeats 2200000
theorem Simple.completely_reducible {S : Subgroup (GL ι k)} (h : Simple S) :
    Semisimple S := by
  intro W hW
  rcases h W hW with rfl|rfl
  · exact ⟨⊤,fun _ _ _ _ ↦ Submodule.mem_top,isCompl_bot_top⟩
  refine ⟨⊥,?_,isCompl_top_bot⟩
  intro A _ x hx
  simp only [Submodule.mem_bot] at *
  rw [hx,map_zero]
end BUFM.SingleBlock

end
end


-- Positive.KillingTheResidualImageAndAdjoiningRootsInASingleField
section


/-! # Trivial reduction and prescribed roots of unity after one finite extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
open scoped PowerSeries
open Geometry Curves
variable {p n : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- A single finite extension both kills the residual representation and
contains the chosen roots of unity. No restriction on their intersection
with the residual field extension is needed. -/
theorem Witness.kill_and_adjoin (U : Witness.{u,v} p n) (m : ℕ) [NeZero m] :
    ∃ V : Witness.{u,v} p n, V.Trivial ∧ ∃ z : V.K, IsPrimitiveRoot z m := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure U.K) m
  let L := IntermediateField.adjoin U.K ({ζ} : Set (AlgebraicClosure U.K))
  have hf : FiniteDimensional U.K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let H : Subgroup (GK U.K) := (reduct U.r).ker ⊓ L.fixingSubgroup
  have ho : IsOpen (H : Set (GK U.K)) :=
    (open_reduction U.cont).inter ((InfiniteGalois.isOpen_iff_finite L).mpr hf)
  obtain ⟨T⟩ := realization ho
  have hz : T.e ζ ∈ Set.range (algebraMap T.E (AlgebraicClosure T.E)) := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    intro g _
    change actOn g (T.e ζ) = _
    rw [← T.compat]
    have h : (T.f g).val ∈ L.fixingSubgroup := (T.f g).property.2
    have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h ζ
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ))
    exact congrArg T.e he
  obtain ⟨z,he⟩ := hz
  refine ⟨U.restrictTo T ho,fun g ↦ (T.f g).property.1,z,?_⟩
  apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap T.E (AlgebraicClosure T.E))
    _ (algebraMap T.E (AlgebraicClosure T.E)).injective
  rw [he]
  exact hζ.map_of_injective T.e.injective

end BUFM.PositiveBG

end
end


-- Positive.SimplicityOnAnOpenSubgroupOfAnAbelianKernel
section



/-! # Irreducibility and the discriminant for restrictions of finite index -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

variable [IsAlgClosed k] [Nonempty ι]

theorem IdentityPart.simple_on_kernel (h : IdentityPart r H)
    (L : BorelLaws.{u}) (E : Reduction.EndDensity.{u,u,u}) (hr : Simple r.range)
    (ha : A ∈ H) (hu : Block A) (χ : G →* Q) (V : Subgroup G) [V.FiniteIndex] :
    Simple ((V ⊓ χ.ker).map r) := by
  have hs := hr.restrict h.normalized ha hu
  intro W hw
  apply hs W
  intro x hx
  obtain ⟨y,hy,a,ha',he⟩ := adjust_any L E h.closed h.connected hs hx
  have hy' := hw.on_hull y (h.derived χ V hy)
  exact hy'.rescale (a:=a⁻¹) (by rw [he,inv_smul_smul₀ ha'])

theorem IdentityPart.regular_in_coset (h : IdentityPart r H)
    (L : BorelLaws.{u}) (E : Reduction.EndDensity.{u,u,u}) (hr : Simple r.range)
    (ha : A ∈ H) (hu : Block A) (hM : M ∈ H) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i))
    (χ : G →* Q) (V : Subgroup G) [V.FiniteIndex] (g : G) :
    ∃ t ∈ V ⊓ χ.ker, Discriminant.value (r (t*g)).val ≠ 0 := by
  have hs := hr.restrict h.normalized ha hu
  obtain ⟨Z,hZ,hD⟩ := flag_component L E h.closed h.connected hs hu hf hp hm ha
    Nat.one_pos (by rw [pow_one]; exact hM) (h.normalized (show r g ∈ r.range from ⟨_,rfl⟩))
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := descend_discriminant (h.derived χ V hZ) hD
  exact ⟨t,ht,by rw [map_mul]; exact he⟩

end BUFM.SingleBlock

end

noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]

theorem open_in_kernel (U : Subgroup χ.ker) (ho : IsOpen (U : Set χ.ker)) :
    ∃ V : Subgroup G, V.Normal ∧ V.FiniteIndex ∧ V ⊓ χ.ker ≤ U.map χ.ker.subtype := by
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp ho
  have h₀ : (1 : G) ∈ W := by
    have e := U.one_mem
    change (1 : χ.ker) ∈ (U : Set χ.ker) at e
    rw [← he] at e
    exact e
  obtain ⟨V,hV⟩ := Marked.separates hW h₀
  haveI := Subgroup.quotient_finite_of_isOpen V.toSubgroup V.toOpenSubgroup.isOpen'
  refine ⟨V.toSubgroup,inferInstance,⟨Nat.card_pos.ne'⟩,?_⟩
  intro x hx
  refine ⟨⟨x,hx.2⟩,?_,rfl⟩
  change (⟨x,hx.2⟩ : χ.ker) ∈ (U : Set χ.ker)
  rw [← he]
  exact hV x ((QuotientGroup.eq_one_iff _ |>.mpr hx.1).trans (map_one _).symm)

end BUFM.SingleBlock

end
end


-- Positive.SimpleSpectrumInEveryCosetInArbitraryCharacteristic
section



/-! # Both conclusions of the coset lemma on the full profinite kernel -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsAlgClosed k] [Nonempty ι]

/-- Lemma 3.2, including the case of positive characteristic. The small
element can be taken in a normal subgroup so both coset conventions apply. -/
theorem open_kernel_cosets (L : BorelLaws.{u})
    (hr : Simple r.range) (h : IdentityPart r H)
    (ha : A ∈ H) (hu : Block A) (hM : M ∈ H) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i))
    (χ : G →* Q) (U : Subgroup χ.ker) (ho : IsOpen (U : Set χ.ker)) :
    Simple (U.map (r.comp χ.ker.subtype)) ∧
      ∀ g : G, (∃ t ∈ U, (r (t.val * g)).val.charpoly.Separable) ∧
        ∃ t ∈ U, (r (g * t.val)).val.charpoly.Separable := by
  have E : Reduction.EndDensity.{u,u,u} := Reduction.Density.image_spanning.{u}
  obtain ⟨V,hn,_,hle⟩ := open_in_kernel U ho
  constructor
  · rw [← Subgroup.map_map]
    exact (h.simple_on_kernel L E hr ha hu χ V).mono (Subgroup.map_mono hle)
  intro g
  obtain ⟨t,ht,he⟩ := h.regular_in_coset L E hr ha hu hM hf hp hm χ V g
  have hs := (Discriminant.separable_iff _).mpr he
  have hi : g⁻¹*t*g ∈ V ⊓ χ.ker := by
    have h₀ := (inferInstance : (V ⊓ χ.ker).Normal).conj_mem _ ht g⁻¹
    rwa [inv_inv] at h₀
  obtain ⟨x,hx,hx'⟩ := hle ht
  obtain ⟨y,hy,hy'⟩ := hle hi
  refine ⟨⟨x,hx,?_⟩,y,hy,?_⟩
  · change x.val = t at hx'
    rwa [hx']
  · change y.val = g⁻¹*t*g at hy'
    rwa [hy',← mul_assoc,mul_inv_cancel_left]

end BUFM.SingleBlock

end
end


-- Extended755.E186
section


/-! # A basis in the bounded set and a common finite list of Gram matrices. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Module Matrix
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

variable [DecidableEq ι]

def column (g : GL ι L) (j : ι) : ι → L := fun i ↦ g.val i j

omit [NumberField L] [Nonempty ι] in
theorem extract_frame {S : Set (ι → L)} (h : Submodule.span L S = ⊤) :
    ∃ g : GL ι L, ∀ j, column g j ∈ S := by
  let p := linearIndepOn_empty L (id : (ι → L) → (ι → L))
  let q := Set.empty_subset S
  let b := Basis.extendLe p q h.ge
  let e := Pi.basisFun L ι
  let a := b.indexEquiv e
  let d := b.reindex a
  let g : GL ι L := ⟨e.toMatrix d,d.toMatrix e,
    e.toMatrix_mul_toMatrix_flip d,d.toMatrix_mul_toMatrix_flip e⟩
  refine ⟨g,fun j ↦ ?_⟩
  have he : column g j = d j := funext (fun i ↦ Pi.basisFun_repr L ι (d j) i)
  rw [he]
  simp only [d,b,Basis.reindex_apply,Basis.extendLe_apply_self]
  exact p.extend_subset q (a.symm j).property

def gram (c : L →+* L) (g : GL ι L) : Matrix ι ι L :=
  Matrix.of (fun i j ↦ inner c (column g j) (column g i))

omit [Nonempty ι] in
theorem finite_grams {c : L →+* L} (hc : complexConjugation c) (B : ℝ) :
    {H : Matrix ι ι L | ∃ g : GL ι L, H = gram c g ∧
      (∀ i j, IsIntegral ℤ (inner c (column g j) (column g i))) ∧
      (∀ (φ : L →+* ℂ) i j, ‖φ (g.val i j)‖ ≤ B)}.Finite := by
  let S := {a : L | IsIntegral ℤ a ∧ ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Fintype.card ι * (B*B)}
  have fs : S.Finite := Embeddings.finite_of_norm_le L ℂ _
  have fm : {H : ι → ι → L | ∀ i j, H i j ∈ S}.Finite :=
    Set.Finite.pi' (fun _ ↦ Set.Finite.pi' (fun _ ↦ fs))
  have hi : Function.Injective (fun H : Matrix ι ι L ↦ fun i j ↦ H i j) :=
    fun _ _ e ↦ Matrix.ext (fun i j ↦ congrFun (congrFun e i) j)
  refine (fm.preimage hi.injOn).subset ?_
  rintro _ ⟨g,rfl,hg,hm⟩ i j
  exact ⟨hg i j,fun φ ↦ inner_bound hc φ (fun k ↦ hm φ k j) (fun k ↦ hm φ k i)⟩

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

variable [DecidableEq ι]

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Two sets of vectors and a reduction map at a common denominator. -/
structure ReductionData (e : I → ι → L) (P Q : (ι → L) → Prop) where
  d : ℕ
  positive : 0 < d
  red : (I → ℕ) → I → ℕ
  range : ∀ a i, red a i < d*d
  backward : ∀ a b, Q (short L e d (diff (red a) (red b)))
  forward : ∀ a b, red a = red b → P (short L e d (diff a b))

omit [DecidableEq I] [Nonempty I] [DecidableEq ι] [Nonempty ι] in
theorem box_size (e : I → ι → L) (C : ℕ) :
    ∃ B : ℝ, ∀ d : ℕ, 0 < d → ∀ P : (ι → L) → Prop, ∀ x ∈ bounded L e C d P,
      ∀ (φ : L →+* ℂ) j, ‖φ (x j)‖ ≤ B := by
  obtain ⟨A,ha,hb⟩ := simultaneous_bound e
  refine ⟨Fintype.card I * A * bound (Fintype.card I) C,?_⟩
  rintro d hd P _ ⟨_,z,hz,rfl⟩ φ j
  exact short_entry e hd z φ j ha (hb φ j) (fun i ↦ by exact_mod_cast (hz i).le)

theorem finite_frame_list (e : I → ι → L)
    (he : ∀ z : I → ℤ, realize e z = 0 → ∀ i, z i = 0)
    (hs : Submodule.span L (Set.range e) = ⊤)
    {c : L →+* L} (hc : complexConjugation c) (φ : L →+* ℂ) :
    ∃ T : Set (Matrix ι ι L), T.Finite ∧
      ∀ P Q : (ι → L) → Prop, (∀ x, P x → ∀ y, P y → IsIntegral ℤ (inner c x y)) →
      (∀ x, Q x → IsIntegral ℤ (inner c x x)) → ReductionData e P Q →
      ∃ g : GL ι L, (∀ j, P (column g j)) ∧ gram c g ∈ T := by
  obtain ⟨C,hC,hsep⟩ := uniform_separation e he hc φ
  obtain ⟨B,hb⟩ := box_size e C
  refine ⟨_,finite_grams (ι:=ι) hc B,?_⟩
  intro P Q hp hq r
  have ht := spanning_reduced φ e hs hC r.positive
    (hsep _ r.positive P (fun x h ↦ hp x h x h)) (hsep _ r.positive Q hq)
    r.red r.range r.backward r.forward
  obtain ⟨g,hg⟩ := extract_frame ht
  exact ⟨g,fun j ↦ (hg j).1,g,rfl,fun i j ↦ hp _ (hg j).1 _ (hg i).1,
    fun ψ i j ↦ hb _ r.positive P _ (hg j) ψ i⟩

end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E187
section


/-! # An integral basis of the free module over the rational integers spans the columns over the number field. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount.IntegerBox
universe u
open NumberField Module
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

abbrev Labels (L ι : Type u) [Field L] [NumberField L] [Fintype ι] :=
  Free.ChooseBasisIndex ℤ (ι → 𝓞 L)

def basis (L ι : Type u) [Field L] [NumberField L] [Fintype ι] :
    Basis (Labels L ι) ℤ (ι → 𝓞 L) := Free.chooseBasis ℤ (ι → 𝓞 L)

def integral (z : Labels L ι → ℤ) : ι → 𝓞 L := (basis L ι).equivFun.symm z

def vectors (L ι : Type u) [Field L] [NumberField L] [Fintype ι] :
    Labels L ι → ι → L := fun i j ↦ ((basis L ι i j : 𝓞 L) : L)

omit [Nonempty ι] in
theorem integral_coord (z : Labels L ι → ℤ) (j : ι) :
    realize (vectors L ι) z j = (integral z j : L) := by
  rw [integral,Basis.equivFun_symm_apply]
  simp only [realize,vectors,Finset.sum_apply,Pi.smul_apply]
  change _ = algebraMap (𝓞 L) L _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ (map_zsmul _ _ _).symm)

omit [Nonempty ι] in
theorem independent (z : Labels L ι → ℤ) (h : realize (vectors L ι) z = 0) :
    ∀ i, z i = 0 := by
  have e : integral z = 0 := by
    funext j
    apply RingOfIntegers.coe_injective
    change (integral z j : L) = algebraMap (𝓞 L) L 0
    rw [map_zero,← integral_coord,h,Pi.zero_apply]
  have he : z = 0 := (basis L ι).equivFun.symm.injective
    (e.trans (map_zero _).symm)
  exact fun i ↦ congrFun he i

end BUFM.PositiveBG.LatticeCount.IntegerBox

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount.IntegerBox
universe u
open NumberField Module
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

omit [Nonempty ι] in
theorem spans : Submodule.span L (Set.range (vectors L ι)) = ⊤ := by
  let S := Submodule.span L (Set.range (vectors L ι))
  have base (x : ι → 𝓞 L) : (fun j ↦ (x j : L)) ∈ S := by
    let z := (basis L ι).equivFun x
    have h : integral z = x := (basis L ι).equivFun.symm_apply_apply x
    have hv : realize (vectors L ι) z = fun j ↦ (x j : L) := by
      funext j
      rw [integral_coord,h]
    rw [← hv]
    apply Submodule.sum_mem
    intro i _
    exact S.toAddSubgroup.zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  apply top_unique
  intro x _
  have hs (i : ι) : Pi.single i (1:L) ∈ S := by
    convert base (Pi.single i (1:𝓞 L)) using 1
    funext j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same,Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
      rfl
  have e : x = ∑ i, x i • (Pi.single i (1:L) : ι → L) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Pi.smul_apply,Pi.single_eq_same, smul_eq_mul,mul_one]
    · intro i _ hi
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
  rw [e]
  exact S.sum_mem (fun i _ ↦ S.smul_mem _ (hs i))

end BUFM.PositiveBG.LatticeCount.IntegerBox

end
end
