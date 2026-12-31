import CoreBatch00726
import CoreBatch00197
import CoreBatch00198
import CoreBatch00204
import CoreBatch00201


-- Positive.OrdinaryData
section


/-! # Data required at the final totally real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν}
open SectionTen Flags Ordinary
variable [Fintype T] [NumberField K] [Finite Z] 
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]

structure OrdinaryData (U : Catalogue S T) (p : ℕ) [Fact p.Prime]
    (ρ : GK K →* Point d ν) where
  ring : Curves.Valuation.{u} p
  [zero : CharZero ring.D]
  exponent : ℕ
  X : FullSpace U p exponent (Rows ι ω) ring.D
  χ : Z →* ring.Dˣ
  f : ResidueField D →+* ResidueField ring.D
  ready : ReadySpace ρ X χ f
  finite : S.Finite
  contains : ContainsP S p
  initial : OrdinarySeed ρ X χ f

attribute [instance] OrdinaryData.zero

end BUFM.PositiveBG

end
end


-- Positive.OrdinaryExclusion
section


/-! # Invoking the marked-space argument after the arithmetic choices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν}
open SectionTen Flags Ordinary
variable [Fintype T] [NumberField K] [Finite Z] 
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]

variable [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D]
    [CharP D p] [CharP (ResidueField D) p] [IsDomain D] [IsDiscreteValuationRing D]
    [Subsingleton ω] [Nonempty ι]

def OrdinaryData.operators (E : Arithmetic.{u}) (Y : OrdinaryData U p ρ) : Prop :=
  ∃ (π : Y.ring.D) (A : Set ℕ), Irreducible π ∧ A.Finite ∧
    Y.initial.traces (E.primes K p) Y.finite A π

theorem OrdinaryData.exclude (E : Arithmetic.{u}) (H : ResidualLattice U p ρ)
    (Y : OrdinaryData U p ρ) (h : Y.operators E) : False := by
  obtain ⟨π,A,hp,hA,ht⟩ := h
  obtain ⟨M,hM⟩ := E.dual K p Y.finite Y.contains U
  have co : Coefficient p Y.ring.D := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  exact Y.initial.exclude (E.charts p) (E.equal p) H Y.ready co hp (E.primes K p)
    Y.finite Y.contains hA M hM ht

end BUFM.PositiveBG

end
end


-- Positive.ExcludeLaunch
section


/-! # Excluding a launch once it has its simultaneous CM data and operators -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

variable [Fintype T] [Subsingleton O]

omit [NumberField M] in
theorem exclude (E : Arithmetic.{u}) (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2)
    (hI : FullInertia F p) (L : Compatible Y B)
    (R : OrdinaryData X p (result Y B)) (h : R.operators E) : False := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nonempty D.JAny := ⟨QuotientGroup.mk 1⟩
  haveI := Whole.label_finite Y.dual Y.list
  exact R.exclude E (Y.lattice B hn ho hI L) h

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.Specialization
section


/-! # The joint arithmetic existence statement for either prime case -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

inductive Realized (E : Arithmetic.{u}) (Y : D.LaunchAny P J c η O) : Prop
  | of_fields {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
      {S : Set (Place A)} {T : Type u} [Fintype T] {X : Catalogue S T}
      {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
      [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
      (B : CMStep D.j (D.conjugate c) W V' X)
      (L : Compatible Y B) (R : OrdinaryData X p (result Y B)) (h : R.operators E)

omit [NumberField M] in
theorem Realized.exclude [Subsingleton O] {E : Arithmetic.{u}}
    (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2) (hI : FullInertia F p)
    (H : Realized E Y) : False := by
  cases H with
  | of_fields B L R h => exact Y.exclude B E hn ho hI L R h

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.JointReduction
section



/-! # A conditional reduction to two arithmetic constructions -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

/-- These are outstanding existence statements, not declarations of published results. -/
def OddSpecializations (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), Y.Realized E

def DyadicSpecializations (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        Y.Realized E

theorem torsion_of_specializations (E : Arithmetic.{u}) (A : OddSpecializations E)
    (B : DyadicSpecializations E) : Torsion.{u,u} := by
  apply torsion_of_launch E.fields E.inertia
  intro p n _ hn F _ _ hF hI φ c hc U _ V P y
  cases y with
  | odd hp Y =>
    have H := A p n hp hn F hF hI φ c hc U V P Y
    exact LaunchAny.Realized.exclude Y hn (by simp [hp]) hI H
  | dyadic hp Z hi hr Y =>
    have H := B p n hp hn F hF hI φ c hc U V P Z hi hr Y
    exact LaunchAny.Realized.exclude Y hn ⟨fun _ ↦ hp,fun _ ↦ ⟨PUnit.unit⟩⟩ hI H

theorem away_of_specializations (E : Arithmetic.{u}) (A : OddSpecializations E)
    (B : DyadicSpecializations E) : Unramified.{u,u} :=
  away (torsion_of_specializations E A B)

end BUFM.PositiveBG

end
end


-- Positive.DegreeSumBound
section


/-! # Bounding the total number of finite sites by the local degrees -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

theorem size_from_degrees (B : Finset ℕ) (l d : T → ℕ) (r c : ℕ)
    (hB : 0 < B.card) (hf : ∀ i, l i ∈ B)
    (hs : ∀ y ∈ B, ∑ i ∈ Finset.univ.filter (fun j ↦ l j = y), d i = r)
    (hd : ∀ i, B.card * c ≤ d i) :
    c * Fintype.card T ≤ r := by
  have ha : ∑ i, d i = B.card * r := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hf i)]
    rw [Finset.sum_congr rfl hs,Finset.sum_const,smul_eq_mul]
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [← ha]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hd i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm, mul_assoc] at hb
  exact hb

open scoped Classical

abbrev rationalBelow (U : Catalogue S T) (i : T) := Primes.below (U.primes i).val

theorem overPrime_eq (U : Catalogue S T) (p : ℕ) [Fact p.Prime] :
    overPrime U p = Finset.univ.filter (fun i ↦ rationalBelow U i = p) := by
  ext i
  simp only [overPrime,Finset.mem_filter,Finset.mem_univ,true_and]
  exact not_iff_not.mp below_ne.symm

theorem sum_along_prime (U : Catalogue S T) (p : ℕ) [Fact p.Prime] (d : T → ℕ) :
    (∑ i : overPrime U p, d i) =
      ∑ i ∈ Finset.univ.filter (fun j ↦ rationalBelow U j = p), d i := by
  rw [← overPrime_eq]
  exact Finset.sum_attach _ (fun i ↦ d i)

end BUFM.PositiveBG

end
end


-- Positive.SplittingLists
section


/-! # Doubling the lists of local degrees at a completely split step -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

namespace Sites

def Copies (m : ℕ) (d : T → ℕ) := ∃ k : ℕ, ∃ e : Fin m × Fin k ≃ T,
  ∀ i l j, d (e (i,j)) = d (e (l,j))

theorem one_copy (d : T → ℕ) : Copies 1 d := by
  let e : Fin 1 × Fin (Fintype.card T) ≃ T :=
    ⟨fun v ↦ (Fintype.equivFin T).symm v.2, fun t ↦ (0,Fintype.equivFin T t),
      fun v ↦ Prod.ext (Subsingleton.elim _ _) ((Fintype.equivFin T).apply_symm_apply _),
      fun t ↦ (Fintype.equivFin T).symm_apply_apply t⟩
  exact ⟨_,e,fun i l _ ↦ by rw [Subsingleton.elim i l]⟩

omit [Fintype T] in
theorem Copies.double {T' : Type u} {d : T → ℕ} {d' : T' → ℕ} {m : ℕ}
    (a : Copies m d) (e : Bool × T ≃ T') (split : ∀ i t, d' (e (i,t)) = d t) :
    Copies (m * 2) d' := by
  obtain ⟨k,g,h⟩ := a
  let q : Fin (m*2) ≃ Bool × Fin m :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_fin,mul_comm])
  let z := (((q.prodCongr (Equiv.refl (Fin k))).trans
    (Equiv.prodAssoc Bool (Fin m) (Fin k))).trans ((Equiv.refl Bool).prodCongr g)).trans e
  refine ⟨_,z,?_⟩
  intro i l j
  change d' (e ((q i).1,g ((q i).2,j))) = d' (e ((q l).1,g ((q l).2,j)))
  rw [split,split,h (q i).2 (q l).2]

end Sites

end BUFM.PositiveBG

end
end


-- Positive.DegreeComparison
section


/-! # Realizing the degree hypotheses for the final space -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel 
open scoped Classical
variable {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (a : LocalParameters U p b h (Rows ι ω) R) (E : Arithmetic.{u})

namespace LocalParameters

theorem positioned : Positioned (a.space E) :=
  ⟨is_over_prime,is_over_old,fun i ↦ (a.prime i).identified⟩

def directions : (a.space E).Directions := fun i ↦ (a.prime i).units

theorem unit (i : (a.space E).t) (g : U.oldGroup i) : digit K p g.val = 1 :=
  (a.prime i).tame g

theorem degrees {m : ℕ} (B : Finset ℕ) (d : T → ℕ)
    (hp : p ∈ B) (hf : ∀ i, rationalBelow U i ∈ B)
    (he : ∀ y ∈ B, ∑ i ∈ Finset.univ.filter (fun j ↦ rationalBelow U j = y), d i =
        Fintype.card U.real.W)
    (hd : ∀ i, B.card * (m * degreeRatio (Fintype.card (Rows ι ω))) ≤ d i)
    (ha : ∀ i, (a.prime i).A.D = d i)
    (hm : required ι ω ≤ m)
    (hL : Sites.Copies m (fun i : overPrime U p ↦ d i)) :
    DegreeArrangement (a.space E) := by
  constructor
  · change (∑ i : overPrime U p, (a.prime i).A.D) = _
    simp_rw [ha]
    rw [sum_along_prime]
    exact he p hp
  obtain ⟨k,e,hs⟩ := hL
  refine ⟨m,k,e,hm,?_,?_⟩
  · intro i l j
    change (a.prime (e (i,j))).A.D = (a.prime (e (l,j))).A.D
    rw [ha,ha]
    exact hs i l j
  rw [← mul_assoc]
  exact size_from_degrees B _ d _ _ (Finset.card_pos.mpr ⟨p,hp⟩) hf he hd

end LocalParameters

end BUFM.PositiveBG

end
end


-- Positive.FinalDegrees
section



/-! # The degree estimate for unions of rational fibres -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel 
open scoped Classical
variable {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (a : LocalParameters U p b h (Rows ι ω) R) (E : Arithmetic.{u})

theorem LocalParameters.final_degrees {m : ℕ} (B : Finset ℕ)
    (hp : p ∈ B) (hb : ∀ y ∈ B, y.Prime)
    (hU : ∀ v : Place K, v ∈ S ↔ Primes.below v ∈ B)
    (hd : ∀ i : T, B.card * (m * degreeRatio (Fintype.card (Rows ι ω))) ≤
      Sites.degree (U.primes i).val)
    (ha : ∀ i, (a.prime i).A.D = Sites.degree (U.primes i).val)
    (hm : required ι ω ≤ m)
    (hL : Sites.Copies m (fun i : overPrime U p ↦ Sites.degree (U.primes i).val)) :
    DegreeArrangement (a.space E) := by
  apply a.degrees E B (fun i ↦ Sites.degree (U.primes i).val) hp
    (fun i ↦ (hU _).mp (U.primes i).property) _ hd ha hm hL
  intro y hy
  haveI : Fact y.Prime := ⟨hb y hy⟩
  exact Sites.sum_by_place U y fun v hv ↦ (hU v).mpr (hv.symm ▸ hy)

end BUFM.PositiveBG

end
end


-- Positive.PrimeLists
section



/-! # Identifying the repeated lists independently of the chosen catalogue -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel RationalSet
open scoped Classical
variable {d : Set ℕ} {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (X : Catalogue (atField K d) T)

def primeDegree (K : Type u) [Field K] [NumberField K] (p : ℕ) (x : atPrime K p) :=
  Sites.degree x.val

def indicesAtP (hp : p ∈ d) : overPrime X p ≃ atPrime K p := by
  let f : overPrime X p → atPrime K p :=
    fun i ↦ ⟨(X.primes i.val).val,is_over_prime i⟩
  refine Equiv.ofBijective f ⟨fun i j he ↦ ?_,?_⟩
  · exact Subtype.ext (X.primes.injective (Subtype.ext (congrArg (fun x : atPrime K p ↦ x.val) he)))
  intro v
  have hv : Primes.below v.val = p := (not_iff_not.mp below_ne).mpr v.property
  have hd : v.val ∈ atField K d := (show Primes.below v.val ∈ d from hv.symm ▸ hp)
  obtain ⟨i,hi⟩ := X.primes.surjective ⟨v.val,hd⟩
  have hmem : i ∈ overPrime X p := by
    rw [overPrime_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [rationalBelow,hi]; exact hv⟩
  exact ⟨⟨i,hmem⟩,Subtype.ext (congrArg (fun x : atField K d ↦ x.val) hi)⟩

theorem catalogue_copies (hp : p ∈ d) {m : ℕ} (a : Sites.Copies m (primeDegree K p)) :
    Sites.Copies m (fun i : overPrime X p ↦ Sites.degree (X.primes i).val) := by
  obtain ⟨k,e,h⟩ := a
  let w := indicesAtP X hp
  refine ⟨k,e.trans w.symm,fun i j l ↦ ?_⟩
  change primeDegree K p (w (w.symm (e (i,l)))) =
    primeDegree K p (w (w.symm (e (j,l))))
  rw [w.apply_symm_apply,w.apply_symm_apply]
  exact h _ _ _

end BUFM.PositiveBG

end
end


-- Positive.FieldThresholds
section


/-! # Bounds fixed before prescribing the p-adic local extensions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel RationalSet
open scoped Classical
variable {d : Set ℕ} {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (X : Catalogue (atField K d) T)

namespace Requirements
variable (ι ω : Type u) [Fintype ι] [Fintype ω]

abbrev exponent := required ι ω + 2
abbrev copies := 2^exponent ι ω
def minDegree (h : d.Finite) :=
  max (roots (Fintype.card (Rows ι ω)) + 2)
    ((active h).card * (copies ι ω * degreeRatio (Fintype.card (Rows ι ω))))

theorem copies_large : required ι ω ≤ copies ι ω :=
  (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le

theorem copies_four : 4 ∣ copies ι ω := by
  rw [copies,exponent,pow_add]
  exact dvd_mul_left _ _

structure Degrees (K : Type u) [Field K] [NumberField K] (p : ℕ)
    (ι ω : Type u) [Fintype ι] [Fintype ω] (h : d.Finite) : Prop where
  low : ∀ v ∈ atField K d, minDegree ι ω h ≤ Sites.degree v
  repeated : Sites.Copies (copies ι ω) (primeDegree K p)

end Requirements

end BUFM.PositiveBG

end
end


-- Positive.DivisibleDegree
section


/-! # Divisibility by four for the degree of the definite unitary base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel RationalSet
open scoped Classical
variable {d : Set ℕ} {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (X : Catalogue (atField K d) T)

open Requirements
variable {hd : d.Finite} (G : Degrees K p ι ω hd)

theorem Sites.Copies.divides {m : ℕ} {f : T → ℕ} (a : Sites.Copies m f) :
    m ∣ ∑ t, f t := by
  obtain ⟨k,e,h⟩ := a
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  cases m with
  | zero => simp
  | succ n =>
    have eq : ∀ i : Fin (n+1), ∑ j : Fin k, f (e (i,j)) = ∑ j : Fin k, f (e (0,j)) :=
      fun i ↦ Finset.sum_congr rfl (fun j _ ↦ h i 0 j)
    rw [Finset.sum_congr rfl (fun i _ ↦ eq i),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    exact dvd_mul_right _ _

omit [DecidableEq ι] [DecidableEq ω] in
include G X in
theorem Requirements.Degrees.four (hp : p ∈ d) : 4 ∣ Module.finrank ℚ K := by
  have h := (catalogue_copies X hp G.repeated).divides
  rw [sum_along_prime X p (fun i ↦ Sites.degree (X.primes i).val)] at h
  have he := Sites.sum_at X p fun v hv ↦ (show Primes.below v ∈ d from hv.symm ▸ hp)
  exact (copies_four ι ω).trans (he ▸ h)

end BUFM.PositiveBG

end
end


-- Positive.ChooseLocalData
section


/-! # Choosing all marked local parameters from the prescribed degrees -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel RationalSet
open scoped Classical
variable {d : Set ℕ} {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (X : Catalogue (atField K d) T)

open Requirements
variable {hd : d.Finite} (G : Degrees K p ι ω hd)

namespace Requirements

structure SitesAtP (X : Catalogue (atField K d) T) (p : ℕ) [Fact p.Prime] where
  place : ∀ i : overPrime X p, PrimePlace X p i
  degree : ∀ i, (place i).A.D = Sites.degree (X.primes i).val

variable (r : RootList p h (Rows ι ω) R) {X}
    (g : SitesAtP X p) (hu : DeepOld X p b h) (o : T → Index (Rows ι ω))

def Degrees.params (G : Degrees K p ι ω hd) (r : RootList p h (Rows ι ω) R)
    (g : SitesAtP X p) (hu : DeepOld X p b h) (o : T → Index (Rows ι ω)) :
    LocalParameters X p b h (Rows ι ω) R where
  prime := g.place
  large i := by
    rw [AtP.large,g.degree]
    exact (le_max_left _ _).trans (G.low _ (X.primes i).property)
  roots := r
  congruence := hu
  idx := o

theorem Degrees.arrange (E : Arithmetic.{u}) (hp : p ∈ active hd) :
    DegreeArrangement ((G.params r g hu o).space E) := by
  refine (G.params r g hu o).final_degrees E (active hd) hp
    (fun _ hy ↦ (mem_active.mp hy).2) (in_active hd) ?_ g.degree
    (copies_large ι ω) (catalogue_copies X (mem_active.mp hp).1 G.repeated)
  exact fun i ↦ (le_max_right _ _).trans (G.low _ (X.primes i).property)

end Requirements

end BUFM.PositiveBG

end
end


-- Positive.LocalPresentation
section





/-! # Separating the local presentation and reciprocity inputs from the ordinary representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

abbrev incl (w : RootIdeal K) := Subgroup.inclusion (inertia_le w)

structure Abelian (w : RootIdeal K) (p : ℕ) where
  T : Type u
  [torsion : CommGroup T]
  E : Type u
  [free : CommGroup E]
  art : Reciprocity p (incl w) T E
  onto : Function.Surjective art.ab
  primary : IsPGroup p T

attribute [instance] Abelian.torsion Abelian.free

structure Presentation (v : Place K) (w : RootIdeal K) (p : ℕ) [Fact p.Prime] where
  model : AtP p (decomp w)
  lift : ∀ y ∈ model.I, ∃ z : inertia w, model.pr (incl w z) = y
  maps : ∀ z : inertia w, model.inInertia (incl w z)
  tor : model.tor ∈ model.I
  q : ∃ m, model.q ∣ p^m
  deg : model.D = Sites.degree v
  units : model.UnitGroup

/-- External local inputs at finite extensions of the p-adic field
containing the p-squared roots. The first is a presentation of the
maximal pro-p quotient, with the unit coordinates of reciprocity.
The second is its abelianization with the torsion subgroup split off. -/
def LocalLaws.{a} :=
  ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : Place K) (w : RootIdeal K), Above w v → (p : OK K) ∈ v.val →
    (∃ z : AlgebraicClosure K, IsPrimitiveRoot z (p^2) ∧ ∀ g ∈ decomp w, actOn g z = z) →
    Nonempty (Presentation v w p) ∧ Nonempty (Abelian w p)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.LocalGrade
section


/-! # Reading the inverse cyclotomic weight on local reciprocity coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D}

def inverseWeight (κ : ℤ_[p] →+* D.D) (w : RootIdeal K) (z : inertia w) :=
  Units.map κ.toMonoidHom (epsilon K p z.val)⁻¹

omit [NumberField K] in
theorem Abelian.weight (a : Abelian w p) (κ : ℤ_[p] →+* D.D)
    (h : ∀ x ∈ decomp w, toZModPow 2 (cyclotomic K p x) = 1) :
    ∃ u : a.E →* D.Dˣ, (∀ z, u (a.art.ab (incl w z)).2 = inverseWeight κ w z) ∧
      ∀ y, residue D.D (u y).val = 1 := by
  let f := (epsilon K p).comp (decomp w).subtype
  have hf : Normalized f := fun x ↦ h _ x.property
  have hc : Continuous f := (epsilon_continuous K).comp continuous_subtype_val
  obtain ⟨b,hb,hn⟩ := free_factor a.art a.onto a.primary (inverse hf) hc.inv
  refine ⟨(Units.map κ.toMonoidHom).comp b,fun z ↦ ?_,fun y ↦ coeff_norm hn κ y⟩
  rw [MonoidHom.comp_apply,hb]
  rfl

theorem unbounded (R : FieldView L K) (hf : SinglePrime.FullInertia L p)
    (hk : Function.Injective κ) (hv : (p : OK K) ∈ v.val) (hw : Above w v) :
    ∃ z, ¬ IsOfFinOrder (inverseWeight κ w z) := by
  obtain ⟨z,hz⟩ := Completions.infinite_inertia R hf hv hw
  refine ⟨z,PrincipalWeight.infinite hk ?_⟩
  exact fun h ↦ hz (by simpa only [inv_inv] using h.inv)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.GeometricWeights
section


/-! # Recovering an ordinary line system from the geometric weights on inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

def Shift (κ : ℤ_[p] →+* D.D) (w : RootIdeal K) (c : inertia w → D.Dˣ) :=
  (∃ m : ℤ, ∀ z, c z = inverseWeight κ w z ^ m) ∨
  (p ≠ 2 ∧ (∀ z, residue D.D (c z).val = 1) ∧
    ∃ m : ℤ, ∀ z, c z ^ 2 = inverseWeight κ w z ^ m)

def Ordered (κ : ℤ_[p] →+* D.D) (r : decomp w →* GL ι D.D) (o : Index ι) :=
  ∃ (S : GL ι (FractionRing D.D)) (c : inertia w → D.Dˣ),
    Shift κ w c ∧ (∀ g, Pattern.On (upper (rankOf o)) (conjugate r S g)) ∧
    ∀ z j, conjugate r S (incl w z) j j =
      inc D (c z * inverseWeight κ w z ^ (o j).val).val

theorem Ordered.lines (hr : Ordered κ r o) (R : FieldView L K)
    (hf : SinglePrime.FullInertia L p) (hk : Function.Injective κ)
    (hv : (p : OK K) ∈ v.val) (hw : Above w v)
    (a : Abelian w p) (m : Presentation v w p)
    (h : ∀ x ∈ decomp w, toZModPow 2 (cyclotomic K p x) = 1) :
    OrdinaryLines m.model r o := by
  obtain ⟨u,hu,hn⟩ := a.weight κ h
  obtain ⟨z,hz⟩ := unbounded R hf hk hv hw
  let e : Coordinates m.model D.D :=
    ⟨_,_,_,incl w,m.maps,a.art,u,z,by rw [hu]; exact hz⟩
  have he (x : inertia w) : e.weight x = inverseWeight κ w x := hu x
  obtain ⟨S,c,hc,hs,hg⟩ := hr
  refine ⟨e,c,⟨S,hs,?_⟩,?_⟩
  · intro x j
    exact (hg x j).trans (by rw [he])
  rcases hc with ⟨k,hk⟩|⟨hp,ht,k,hk⟩
  · exact .power k (fun x ↦ (hk x).trans (by rw [he]))
  exact .half k hp hn ht (fun x ↦ (hk x).trans (by rw [he]))

end AtCoefficient

end BUFM.PositiveBG

end
end
