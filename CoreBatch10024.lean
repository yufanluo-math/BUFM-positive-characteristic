import CoreBatch10022
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.AdjoinRoot


-- Positive.OneNormalCoverOfTheIntegralLineRestrictedToTheDisc
section


/-! # Equivariant permutations of the fibre of one normal cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

namespace SingleCover
variable {X Y : Type u} [Group X] [Group Y] {s : X →* B} {q : X →* H} {j : Y →* B} {a : H}

/-- Identify the fibre with the left regular set of its group. The right
translations are maps of covers. No condition involves two different covers. -/
def permutations (s : X →* B) (q : X →* H) (j : Y →* B) (a : H)
    (U : OpenNormalSubgroup H) : Prop :=
  ∃ ρ : B →* Equiv.Perm (H ⧸ U.toSubgroup),
    IsLocallyConstant (fun b ↦ ρ b 1) ∧
    (∀ b x, ρ b x = ρ b 1 * x) ∧
    (∀ x, ρ (s x) 1 = projAt U (q x)) ∧
    ∃ u y, ρ (j y) u = u * projAt U a

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem realizes (h : permutations s q j a U) : ∃ f : MapAt B U, fits s q j a U f := by
  obtain ⟨ρ,hl,hr,hs,u,y,hy⟩ := h
  let f : B →* H ⧸ U.toSubgroup :=
    { toFun := fun b ↦ ρ b 1
      map_one' := by simp only [map_one ρ,Equiv.Perm.one_apply]
      map_mul' b c := by rw [map_mul ρ,Equiv.Perm.mul_apply,hr b] }
  refine ⟨⟨f,hl⟩,hs,u⁻¹,y,?_⟩
  change u⁻¹ * ρ (j y) 1 = projAt U a * u⁻¹
  rw [hr] at hy
  calc
    _ = u⁻¹ * (ρ (j y) 1 * u) * u⁻¹ := by group
    _ = _ := by rw [hy];group

end SingleCover
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ARegularFibreTrivializedByOnePrimeToResidueCharacteristicRoot
section



/-! # The descent action for an individual normal cover on a single root cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000



open SingleCover

def DeckTest (w : RootIdeal K) (t : K) (sectionMap : GK K →* H) (loop : H)
    (U : OpenNormalSubgroup H) : Prop :=
  ∃ (i : Level w) (ρ : rootsOfUnity i.degree (AInt K) →* Equiv.Perm (H ⧸ U.toSubgroup)),
    (∀ z x y, ρ z (x*y) = ρ z x * y) ∧
    (∃ r : Fibre t⁻¹ i, ∀ (g : inertia w) z, actOn g.val r.val = (rotate r z).val →
      ρ z 1 = projAt U (sectionMap g.val)) ∧
    ∃ u b, ρ b u = u * projAt U loop

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem DeckTest.extend [CharZero K] {ha : a ≠ 0}
    {s : inertia w →* GroupAt j₀ ha w}
    (hs : ∀ (i : Level w) (x : inertia w) (r : Fibre t⁻¹ i),
      (rotate r (coord j₀ ha i (s x))).val = actOn x.val r.val)
    (hg : ∀ i : Level w, Function.Surjective (kummer j₀ ha i))
    {U : OpenNormalSubgroup H} (h : DeckTest w t sectionMap loop U) :
    SingleCover.permutations s (sectionMap.comp (inertia w).subtype) (proj j₀ ha w) loop U := by
  obtain ⟨i,ρ,hd,⟨r,hr⟩,u,b,hb⟩ := h
  refine ⟨ρ.comp (coord j₀ ha i),(coord_lc j₀ ha i).comp (fun c ↦ ρ c 1),?_,?_,?_⟩
  · intro g x
    simpa only [one_mul] using hd (coord j₀ ha i g) 1 x
  · exact fun g ↦ hr g _ (hs i g r).symm
  · obtain ⟨g,rfl⟩ := hg i b
    exact ⟨u,g,hb⟩

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.DescentOfTheDeckTestToAnyQuotientOfTheFiniteMonodromy
section


/-! # Right deck transformations make the finite test functorial in the monodromy image -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000



open SingleCover

def FiniteTest {D : Type u} [Group D] (w : RootIdeal K) (t : K)
    (s : inertia w →* D) (a : D) : Prop :=
  ∃ (i : Level w) (ρ : rootsOfUnity i.degree (AInt K) →* Equiv.Perm D),
    (∀ z x y, ρ z (x*y) = ρ z x * y) ∧
    (∃ r : Fibre t⁻¹ i, ∀ (g : inertia w) z, actOn g.val r.val = (rotate r z).val →
      ρ z 1 = s g) ∧
    ∃ u b, ρ b u = u * a

theorem FiniteTest.map {D E : Type u} [Group D] [Group E] {s : inertia w →* D} {a : D}
    (h : FiniteTest w t s a) (f : D →* E) :
    FiniteTest w t (f.comp s) (f a) := by
  obtain ⟨i,ρ,hd,⟨r,hr⟩,u,b,hb⟩ := h
  have ht : ∀ z x, ρ z x = ρ z 1 * x := fun z x ↦ by simpa only [one_mul] using hd z 1 x
  let l : rootsOfUnity i.degree (AInt K) →* E := {
    toFun z := f (ρ z 1)
    map_one' := by simp only [map_one,Equiv.Perm.one_apply]
    map_mul' z y := by rw [map_mul ρ,Equiv.Perm.mul_apply,ht z,map_mul] }
  let σ := (MulAction.toPermHom E E).comp l
  refine ⟨i,σ,fun z x y ↦ (mul_assoc (l z) x y).symm,⟨r,?_⟩, f u,b,?_⟩
  · intro g z he
    change f (ρ z 1) * 1 = f (s g)
    rw [hr g z he,mul_one]
  · change f (ρ b 1) * f u = f u * f a
    rw [← map_mul,← ht,hb,map_mul]

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.PointsOfAConstantFiniteAlgebraOverADomain
section



/-! # Coordinates of each map from a constant finite algebra to a domain -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

def marker (T : Type u) [CommRing T] (i : J) : J → T :=
  fun j ↦ if i = j then 1 else 0

theorem projection [IsDomain E] (α : T →ₐ[S] E) (f : (J → T) →ₐ[S] E)
    (h : ∀ a, f (fun _ ↦ a) = α a) :
    ∃ i, ∀ x : J → T, f x = α (x i) := by
  have hu : ∑ i : J, marker T i = 1 := by
    ext j
    simp [Finset.sum_apply,marker]
  have ha : ∃ i, f (marker T i) ≠ 0 := by
    by_contra! hn
    have hh := congrArg f hu
    simp only [map_sum,hn,Finset.sum_const_zero,map_one] at hh
    exact zero_ne_one hh
  obtain ⟨i,hi⟩ := ha
  refine ⟨i,fun x ↦ mul_left_cancel₀ hi ?_⟩
  rw [← h,← map_mul,← map_mul]
  congr 1
  funext j
  by_cases hh : i = j
  · subst j
    simp [marker]
  · simp [marker,hh]

omit [Fintype J] in
theorem labels [Nontrivial E] (α : T →ₐ[S] E)
    (i j : J) (h : ∀ x : J → T, α (x i) = α (x j)) : i = j := by
  by_contra hn
  have hh := h (marker T i)
  simp [marker,hn] at hh

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EachPointOfASplitCoverSpecializesFromADefinedSection
section


/-! # Each point of a split finite cover specializes from a section -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable (β : T ⊗[S] V ≃ₐ[T] (J → T)) (α : T →ₐ[S] E)

def leg (i : J) : V →ₐ[S] T :=
  (Pi.evalAlgHom S (fun _ : J ↦ T) i).comp
    ((β.restrictScalars S).toAlgHom.comp Algebra.TensorProduct.includeRight)

omit [Fintype J] in
theorem leg_apply (i : J) (x : V) : leg β i x = β ((1:T) ⊗ₜ[S] x) i := rfl

theorem lift_point [IsDomain E] (x : V →ₐ[S] E) :
    ∃ i, x = α.comp (leg β i) := by
  let f := Algebra.TensorProduct.lift α x (fun _ _ ↦ Commute.all _ _)
  let g := f.comp (β.symm.restrictScalars S).toAlgHom
  have h (a : T) : g (fun _ ↦ a) = α a := by
    change f (β.symm (algebraMap T (J → T) a)) = _
    rw [β.symm.commutes,Algebra.TensorProduct.algebraMap_apply]
    simp [f,Algebra.TensorProduct.lift_tmul]
  obtain ⟨i,hi⟩ := projection α g h
  refine ⟨i,AlgHom.ext fun v ↦ ?_⟩
  have ht := hi (β ((1:T) ⊗ₜ[S] v))
  change f (β.symm (β _)) = _ at ht
  rw [AlgEquiv.symm_apply_apply] at ht
  rw [AlgHom.comp_apply,leg_apply,← ht]
  simp [f,Algebra.TensorProduct.lift_tmul]

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EvaluationOfAllSectionsOfATrivializedCoverAtAGeometricPoint
section


/-! # Evaluation at a geometric point of a connected trivializing cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable (β : T ⊗[S] V ≃ₐ[T] (J → T)) (α : T →ₐ[S] E)

omit [Fintype J] in
theorem distinguish [Nontrivial E] {i j : J}
    (h : α.comp (leg β i) = α.comp (leg β j)) : i = j := by
  have eq (x : T ⊗[S] V) : α (β x i) = α (β x j) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,Pi.zero_apply,Pi.zero_apply]
    | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
    | tmul a x =>
      have hx : α (β ((1:T) ⊗ₜ[S] x) i) = α (β ((1:T) ⊗ₜ[S] x) j) :=
        DFunLike.congr_fun h x
      rw [show a ⊗ₜ[S] x = a • ((1:T) ⊗ₜ[S] x) by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,hx]
  apply labels α
  intro z
  obtain ⟨x,rfl⟩ := β.surjective z
  exact eq x

include β in
theorem points [IsDomain T] [IsDomain E] :
    Function.Bijective (fun x : V →ₐ[S] T ↦ α.comp x) := by
  constructor
  · intro x y h
    obtain ⟨i,hi⟩ := lift_point β (AlgHom.id S T) x
    obtain ⟨j,hj⟩ := lift_point β (AlgHom.id S T) y
    change x = leg β i at hi
    change y = leg β j at hj
    subst x y
    exact congrArg (leg β) (distinguish β α h)
  · intro x
    obtain ⟨i,hi⟩ := lift_point β α x
    exact ⟨leg β i,hi.symm⟩

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheAlgebraOfOneRootOfAPunctureParameter
section



/-! # The algebra obtained by adjoining one root of the parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

abbrev equation (d : ℕ) (z : S) := X^d - C z

abbrev RootRing (d : ℕ) (z : S) := AdjoinRoot (equation d z)

def radical (d : ℕ) (z : S) : RootRing d z := AdjoinRoot.root _

theorem satisfies (d : ℕ) (z : S) :
    radical d z ^ d = algebraMap S (RootRing d z) z := by
  let a := radical d z
  have h : aeval a (equation d z) = 0 := by
    rw [show a = AdjoinRoot.root (equation d z) from rfl,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  simpa only [equation,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] using h

def evaluate (x : E) (h : x ^ d = algebraMap S E z) : RootRing d z →ₐ[S] E :=
  AdjoinRoot.liftHom _ x (by rw [equation,map_sub,map_pow,aeval_X,aeval_C,h,sub_self])

theorem evaluate_apply (x : E) (h : x ^ d = algebraMap S E z) :
    evaluate x h (radical d z) = x := AdjoinRoot.liftHom_root _ _

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheDeckTransformationsOfTheRadicalAlgebra
section


/-! # Deck transformations and their composition on the radical algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

def rotation (z : S) (u : M →* S) (hu : ∀ b, u b ^ d = 1) (b : M) :
    RootRing d z →ₐ[S] RootRing d z :=
  evaluate (radical d z * algebraMap S (RootRing d z) (u b))
    (by rw [mul_pow,satisfies,← map_pow,hu,map_one,mul_one])

theorem rotation_apply (b : M) : rotation z u hu b (radical d z) =
    radical d z * algebraMap S (RootRing d z) (u b) := evaluate_apply _ _

theorem rotation_one : rotation z u hu 1 = AlgHom.id S (RootRing d z) := by
  apply AdjoinRoot.algHom_ext
  change rotation z u hu 1 (radical d z) = radical d z
  rw [rotation_apply,map_one,map_one,mul_one]

theorem rotation_mul (a b : M) :
    rotation z u hu (a*b) = (rotation z u hu a).comp (rotation z u hu b) := by
  apply AdjoinRoot.algHom_ext
  change rotation z u hu (a*b) (radical d z) = rotation z u hu a (rotation z u hu b (radical d z))
  rw [rotation_apply,rotation_apply,map_mul (rotation z u hu a),rotation_apply,AlgHom.commutes,map_mul,map_mul,
    mul_assoc]

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.PrimeToResidueCharacteristicRootsInTheTwoGeometricFibres
section


/-! # Roots of unity remain distinct under specialization into a field of characteristic zero -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable [IsDomain S] [CharZero E] [NeZero d]

theorem root_one {x : S} (hx : x^d = 1) (h : algebraMap S E x = 1) : x = 1 := by
  by_contra hn
  have hh := geom_sum_mul x d
  rw [hx,sub_self] at hh
  have hz := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn)
  have hm := congrArg (algebraMap S E) hz
  simp only [map_sum,map_pow,h,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,map_zero] at hm
  exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) hm

theorem roots_separate {x y : S} (hx : x^d = 1) (hy : y^d = 1)
    (he : algebraMap S E x = algebraMap S E y) : x = y := by
  have h : y^(d-1) * y = 1 := by
    rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos d),hy]
  have hr : y^(d-1) * x = 1 := by
    apply root_one (E:=E) (d:=d)
    · rw [mul_pow,hx,pow_right_comm,hy,one_pow,one_mul]
    · rw [map_mul,he,← map_mul,h,map_one]
  calc
    x = (y^(d-1)*y)*x := by rw [h,one_mul]
    _ = y := by rw [mul_right_comm,hr,one_mul]

theorem primitive {x : S} (hx : IsPrimitiveRoot x d) :
    IsPrimitiveRoot (algebraMap S E x) d := by
  refine ⟨by rw [← map_pow,hx.pow_eq_one,map_one],?_⟩
  intro m hm
  rw [← map_pow] at hm
  exact hx.dvd_of_pow_eq_one _ (root_one (d:=d) (by rw [pow_right_comm,hx.pow_eq_one,one_pow]) hm)

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ThePermutationOfSectionsAboveARadicalCover
section


/-! # A permutation representation on an arbitrary labelling of sections -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} (e : G ≃ (V →ₐ[S] RootRing d z))

def turn (b : M) (x : G) : G := e.symm ((rotation z u hu b).comp (e x))

theorem turn_apply (b : M) (x : G) :
    e (turn u hu e b x) = (rotation z u hu b).comp (e x) :=
  Equiv.apply_symm_apply _ _

theorem turn_one (x : G) : turn u hu e 1 x = x := by
  apply e.injective
  rw [turn_apply,rotation_one]
  rfl

theorem turn_mul (a b : M) (x : G) :
    turn u hu e (a*b) x = turn u hu e a (turn u hu e b x) := by
  apply e.injective
  rw [turn_apply,turn_apply,turn_apply,rotation_mul]
  rfl

def perm : M →* Equiv.Perm G where
  toFun b :=
    { toFun := turn u hu e b
      invFun := turn u hu e b⁻¹
      left_inv x := by rw [← turn_mul,inv_mul_cancel,turn_one]
      right_inv x := by rw [← turn_mul,mul_inv_cancel,turn_one] }
  map_one' := Equiv.ext (turn_one u hu e)
  map_mul' a b := Equiv.ext (turn_mul u hu e a b)

theorem perm_apply (b : M) (x : G) :
    e (perm u hu e b x) = (rotation z u hu b).comp (e x) := turn_apply u hu e b x

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RegularFibresGiveTheRightActionOnSections
section


/-! # Right deck transformations on a regular fibre and their action on sections -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} [Group G] (r : G → V →ₐ[S] V)

structure Chart (r : G → V →ₐ[S] V) (E : Type u) [CommRing E] [Algebra S E] where
  label : G ≃ (V →ₐ[S] E)
  right : ∀ x y, label (x*y) = (label x).comp (r y)

variable {r}

def overPoint (α : T →ₐ[S] E)
    (h : Function.Bijective (fun q : V →ₐ[S] T ↦ α.comp q))
    (A : Chart r E) : G ≃ (V →ₐ[S] T) :=
  A.label.trans (Equiv.ofBijective _ h).symm

theorem overPoint_apply (α : T →ₐ[S] E)
    (h : Function.Bijective (fun q : V →ₐ[S] T ↦ α.comp q))
    (A : Chart r E) (x : G) :
    α.comp (overPoint α h A x) = A.label x :=
  (Equiv.ofBijective _ h).apply_symm_apply _

theorem overPoint_right (α : T →ₐ[S] E)
    (h : Function.Bijective (fun q : V →ₐ[S] T ↦ α.comp q))
    (A : Chart r E) (x y : G) :
    overPoint α h A (x*y) = (overPoint α h A x).comp (r y) := by
  apply h.injective
  change α.comp (overPoint α h A (x*y)) = (α.comp (overPoint α h A x)).comp (r y)
  rw [overPoint_apply,overPoint_apply,A.right]

theorem right (e : G ≃ (V →ₐ[S] RootRing d z))
    (h : ∀ x y, e (x*y) = (e x).comp (r y)) (b : M) (x y : G) :
    perm u hu e b (x*y) = perm u hu e b x * y := by
  apply e.injective
  rw [h,perm_apply,perm_apply,h]
  rfl

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.LabellingIntegralRootsByTheRootsSeenAtTheSection
section


/-! # Lifting a labelled group of roots along the given specialization -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable [IsDomain S] [IsDomain E] [CharZero E] [NeZero d]

variable {K : Type u} [Field K] (j : AlgebraicClosure K →+* E)
    {c : S} (hc : IsPrimitiveRoot c d)

omit [NeZero d] in
theorem root_power (b : rootsOfUnity d (AInt K)) :
    b.val.val.val ^ d = 1 :=
  congrArg (fun x : AInt K ↦ x.val) ((mem_rootsOfUnity' _ _).mp b.property)

include hc in
theorem lift_roots :
    ∃ u : rootsOfUnity d (AInt K) →* S, (∀ b, u b ^ d = 1) ∧
      ∀ b, algebraMap S E (u b) = j b.val.val.val := by
  have step (b : rootsOfUnity d (AInt K)) :
      ∃ x : S, x^d = 1 ∧ algebraMap S E x = j b.val.val.val := by
    have h : j b.val.val.val ^ d = 1 := by rw [← map_pow,root_power,map_one]
    obtain ⟨m,_,hm⟩ := (primitive (E:=E) hc).eq_pow_of_pow_eq_one h
    exact ⟨c^m,by rw [pow_right_comm,hc.pow_eq_one,one_pow],by rw [map_pow,hm]⟩
  choose u hu he using step
  refine ⟨⟨⟨u,?_⟩,?_⟩,hu,he⟩
  · apply roots_separate (E:=E) (hu _) (one_pow d)
    rw [he,map_one]
    exact map_one j
  · intro a b
    apply roots_separate (E:=E) (hu _) (show (u a * u b)^d = 1 by rw [mul_pow,hu,hu,one_mul])
    change algebraMap S E (u (a*b)) = algebraMap S E (u a * u b)
    rw [he,map_mul,he,he]
    exact map_mul j _ _

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheSameRootLabelsAtTheGeometricPuncture
section


/-! # The labels supplied by the section exhaust the roots at the puncture -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable [IsDomain S] [IsDomain E] [CharZero E] [NeZero d]

variable {K : Type u} [Field K] (j : AlgebraicClosure K →+* E)
    {c : S} (hc : IsPrimitiveRoot c d)

theorem constants [CharZero K] {x : E} (hx : x ^ d = 1) :
    ∃ b : rootsOfUnity d (AInt K), j b.val.val.val = x := by
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) d
  obtain ⟨m,_,hm⟩ := (hξ.map_of_injective j.injective).eq_pow_of_pow_eq_one hx
  have ht : (ξ^m)^d = 1 := by rw [pow_right_comm,hξ.pow_eq_one,one_pow]
  have hi : IsIntegral ℤ (ξ^m) := IsIntegral.of_pow (NeZero.pos d) (ht.symm ▸ isIntegral_one)
  let b : AInt K := ⟨_,hi⟩
  refine ⟨rootsOfUnity.mkOfPowEq b (Subtype.ext ht),?_⟩
  change j (ξ^m) = x
  rw [map_pow,hm]

include hc in
theorem all_roots [CharZero K] {F : Type u} [Field F] [CharZero F] [Algebra S F]
    (u : rootsOfUnity d (AInt K) →* S) (hu : ∀ b, u b ^ d = 1)
    (he : ∀ b, algebraMap S E (u b) = j b.val.val.val)
    {x : F} (hx : x^d = 1) :
    ∃ b, algebraMap S F (u b) = x := by
  obtain ⟨m,_,hm⟩ := (primitive (E:=F) hc).eq_pow_of_pow_eq_one hx
  have ht : (c^m)^d = 1 := by rw [pow_right_comm,hc.pow_eq_one,one_pow]
  obtain ⟨b,hb⟩ := constants j (d:=d)
    (show (algebraMap S E (c^m))^d = 1 by rw [← map_pow,ht,map_one])
  have heq := roots_separate (hu b) ht ((he b).trans hb)
  exact ⟨b,by rw [heq,map_pow,hm]⟩

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TwoFibreLabelsAndTheElementOfConjugacyAtTheSecondPoint
section


/-! # Transport of two labelled points and the change of base point element -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} [Group G] (r : G → V →ₐ[S] V)

variable {r} (α : RootRing d z →ₐ[S] E)
    (h : Function.Bijective (fun q : V →ₐ[S] RootRing d z ↦ α.comp q))
    (A : Chart r E)
    (b : M) (σ : E →ₐ[S] E) (g : G)
    (hb : σ (α (radical d z)) = α (radical d z) * algebraMap S E (u b))
    (hg : σ.comp (A.label 1) = A.label g)

include hb hg in
theorem lift_action : (rotation z u hu b).comp (overPoint α h A 1) = overPoint α h A g := by
  have ht : α.comp (rotation z u hu b) = σ.comp α := by
    apply AdjoinRoot.algHom_ext
    change α (rotation z u hu b (radical d z)) = σ (α (radical d z))
    rw [rotation_apply,map_mul,AlgHom.commutes,hb]
  apply h.injective
  change (α.comp (rotation z u hu b)).comp (overPoint α h A 1) = α.comp (overPoint α h A g)
  rw [ht,overPoint_apply]
  change σ.comp (α.comp (overPoint α h A 1)) = A.label g
  rw [overPoint_apply,hg]

include hb hg in
theorem primary :
    perm u hu (overPoint α h A) b 1 = g := by
  apply (overPoint α h A).injective
  rw [perm_apply]
  exact lift_action u hu α h A b σ g hb hg

include h hb hg in
theorem secondary (e : G ≃ (V →ₐ[S] RootRing d z))
    (he : ∀ x y, e (x*y) = (e x).comp (r y)) :
    ∃ v, perm u hu e b v = v * g := by
  obtain ⟨v,hv⟩ := e.surjective (overPoint α h A 1)
  refine ⟨v,e.injective ?_⟩
  rw [perm_apply,he,hv,lift_action u hu α h A b σ g hb hg,
      ← overPoint_right,one_mul]

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.GeometricPointsOverTheSectionAndThePunctureOfAnAffineCover
section



/-! # The section and puncture of the same affine regular cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} [Group G] (r : G → V →ₐ[S] V)

variable {K : Type u} [Field K] {w : RootIdeal K} {t : K}
    {s : inertia w →* G} {a : G} {F : Type u} [Field F] [Algebra S F]
    {j : AlgebraicClosure K →+* E}

structure AtSection (z : S) (r : G → V →ₐ[S] V) (t : K) (s : inertia w →* G)
    (j : AlgebraicClosure K →+* E) where
  chart : Chart r E
  eq : algebraMap S E z = j (algebraMap K (AlgebraicClosure K) t⁻¹)
  action : ∀ g : inertia w, ∃ σ : E →ₐ[S] E,
    (∀ x, σ (j x) = j (actOn g.val x)) ∧ σ.comp (chart.label 1) = chart.label (s g)

structure AtPuncture (z : S) (r : G → V →ₐ[S] V) (a : G)
    (F : Type u) [Field F] [Algebra S F] where
  chart : Chart r F
  nz : algebraMap S F z ≠ 0
  action : ∃ σ : F →ₐ[S] F, σ.comp (chart.label 1) = chart.label a

variable {r} (A : AtSection z r t s j) {i : Level w}

include A in
theorem AtSection.value (x : Fibre t⁻¹ i) :
    j x.val ^ i.degree = algebraMap S E z := by
  rw [← map_pow,x.property,A.eq]

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ComputingTheInertiaPermutationFromTheValueOfOneRoot
section


/-! # Computing the inertia permutation at a root above the given section -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} [Group G] (r : G → V →ₐ[S] V)

variable {K : Type u} [Field K] {w : RootIdeal K} {t : K}
    {s : inertia w →* G} {a : G} {F : Type u} [Field F] [Algebra S F]
    {j : AlgebraicClosure K →+* E}

variable {r} (A : AtSection z r t s j) (P : AtPuncture z r a F) {i : Level w}
    (v : rootsOfUnity i.degree (AInt K) →* S) (hv : ∀ b, v b ^ i.degree = 1)
    (he : ∀ b, algebraMap S E (v b) = j b.val.val.val)
    [IsDomain (RootRing i.degree z)] {I : Type u} [Fintype I]
    (β : RootRing i.degree z ⊗[S] V ≃ₐ[RootRing i.degree z] (I → RootRing i.degree z))

variable [IsDomain E] (x : Fibre t⁻¹ i)
def AtSection.named : G ≃ (V →ₐ[S] RootRing i.degree z) :=
  overPoint (evaluate (j x.val) (A.value x)) (points β _) A.chart

theorem AtSection.compatible (g h : G) :
    A.named β x (g*h) = (A.named β x g).comp (r h) :=
  overPoint_right _ _ _ g h

include he in
theorem AtSection.inertia_action (g : inertia w) (b)
    (hb : actOn g.val x.val = (rotate x b).val) :
    perm v hv (A.named β x) b 1 = s g := by
  obtain ⟨σ,hσ,hs⟩ := A.action g
  refine primary v hv _ _ A.chart b σ _ ?_ hs
  rw [evaluate_apply,hσ,hb,he]
  exact map_mul j _ _

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
