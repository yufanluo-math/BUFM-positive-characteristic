import CoreBatch00717
import Positive.AfterCM
import CoreBatch00279
import CoreBatch00263
import CoreBatch00111
import CoreBatch00190
import CoreBatch00112
import CoreBatch00271
import CoreBatch00269
import CoreBatch00204
import BUFM.FullCount
import BUFM.UnitWeights
import BUFM.OldSites
import BUFM.AwayPlace
import BUFM.RootPlace
import Mathlib.FieldTheory.Finite.Basic
import Positive.Ground
import BUFM.BaseRoot


-- Positive.ResidualLattice
section






/-! # The positive-characteristic specialization before the choice of any order -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

structure ResidualLattice (U : Catalogue S T) (p : ℕ) [Fact p.Prime]
    (ρ : GK K →* Point d ν) : Prop where
  point : Ground U p ρ
  onto : Function.Surjective (tag ρ)
  swap : d.π (ρ (arch U)).tag = PairedModel.flip
  middle : Nonempty ω ↔ p = 2
  sides : Sides d ν Whole.direction
  labels : ∃ (κ : Type u) (β : ι → κ), Thick β ∧ ∀ i j, P i j ↔ β i = β j
  model : ∃ (η : Z →* Dˣ) (s : GK K →* Point d η) (r : Reps U (Rows ι ω) D),
    (∀ z, residue D (η z).val = (ν z).val) ∧ InfiniteModel p U ρ s (RingHom.id _) r ∧
    ∀ {b : ℕ} {O : Type u} [CommRing O] (X : FullSpace U p b (Rows ι ω) O),
      Positioned X → Nonempty (MobilePlan X (parts P) r)

theorem ResidualLattice.ordered (H : ResidualLattice U p ρ) {χ : Z →* Oˣ}
    (hχ : p = 2 → ∀ z, χ z = 1) : Sides d χ Whole.direction := by
  refine ⟨H.sides.constant,H.sides.action,H.sides.middle,?_⟩
  rintro (i|x|j) h <;> try simp [Whole.direction] at h
  exact hχ (H.middle.mp ⟨x⟩)

end BUFM.PositiveBG

end
end


-- Positive.ReadySpace
section


/-! # Choosing the local charts from arithmetic hypotheses -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 

def Repeated (ι ω : Type u) [Fintype ι] [Fintype ω] (w : T → ℕ) : Prop :=
  ∃ (n k l : ℕ) (e : Fin (n+1) × Fin k ⊕ Fin l ≃ T) (r : Fin k → ℕ),
    required ι ω ≤ n+1 ∧ (∀ j i, w (e (.inl (j,i))) = r i) ∧ 
    (∀ i, w (e (.inr i)) = 0) ∧
    (n+1) * threshold (Fintype.card (Rows ι ω)) (Fintype.card T) ≤ ∑ i, w i

structure ReadySpace (ρ : GK K →* Point d ν) (X : FullSpace U p b (Rows ι ω) O)
    (χ : Z →* Oˣ) (f : ResidueField D →+* ResidueField O) : Prop where
  position : Positioned X
  bound : CyclotomicWitness ρ p b
  odd : p ≠ 2 → ∃ x, cyclotomic K p x = -1 ∧ d.δ (tag ρ x) = 1
  dyadic : p = 2 → ∀ z, χ z = 1
  real : χ (ρ (arch U)).tag = 1
  scalars : ∀ z, f (ν z).val = residue O (χ z).val
  large : 2 * Fintype.card (Rows ι ω) + 1 < Nat.card (ResidueField O)
  degrees : (∑ i, X.deg i) = Fintype.card U.real.W
  copies : Repeated ι ω X.deg

theorem ReadySpace.prepared (R : ReadySpace ρ X χ f) (H : ResidualLattice U p ρ) :
    BeforeFlags ρ X (Pairing.entire d) χ f := by
  refine ⟨H.point,H.onto,Pairing.into_entire d,fun _ _ ↦ trivial,R.bound,R.odd,?_,R.dyadic,
    R.real,R.scalars,R.large,R.degrees⟩
  intro h
  obtain ⟨o⟩ := H.middle.mpr h
  rw [H.swap]
  exact ⟨mid o,rfl⟩

omit [Fintype (Cells (parts (O := ω) P))] [IsNoetherianRing D] in
theorem ReadySpace.at_p (R : ReadySpace ρ X χ f) : Nonempty X.t := by
  classical
  by_contra hh
  have hz (i : T) : X.deg i = 0 := by
    rcases X.cover i with ht|hs
    · exact (hh ⟨⟨i,ht⟩⟩).elim
    exact X.atOld ⟨i,hs⟩
  have he := R.degrees
  haveI : Nonempty U.real.W := ⟨U.real.arch⟩
  simp [hz,ne_of_lt (Fintype.card_pos (α := U.real.W))] at he

end BUFM.PositiveBG

end
end


-- Positive.AssembleLattice
section




/-! # The simultaneous integral specialization over the final CM extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)
open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hb : BadPlaces N p S₀)
    (hu : LocalChoice W B.sign N S₀ S)
variable [TopologicalSpace G] [IsTopologicalGroup G]
    (hj : Topology.IsEmbedding j) (he : IsOpenMap e) (hη : IsLocallyConstant η)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)


set_option maxHeartbeats 5200000
include hm hb hu hj he hη hf hH in
theorem assemble [Subsingleton O] (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)
    (hd : P.Retains T B D) (h₂ : p = 2 → ∃ z : K, IsPrimitiveRoot z (p^2)) :
    ResidualLattice (D := U.D.D) X p (Subtags.actual (Whole.reduced L E B.source)) := by
  have ht := P.kept_point T L E B D hj he hη hf hH hd hm hb hu h₂
  obtain ⟨r,hr,hpos⟩ := P.kept_model T L E B D hm hb hu hj he hη hf hH hd
  refine ⟨ht,Subtags.onto _,?_,ho,P.actual_sides T L E B,
    ⟨_,L.special.label,P.thick T hf L hH hn,L.special.equal⟩,_,hpos.agreement.narrow,
    r,?_,hpos.actual,?_⟩
  · exact (Whole.at_involution L E B.source (c := arch X) B.split.negative B.split.real).2.1
  · exact fun _ ↦ rfl
  intro b R _ Y hY
  exact P.mobile_plan T L E B.split hm hu hr hf hH hI hc hY

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.ChooseBoth
section


/-! # The two chart families on the given CM field -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 


variable [Subsingleton ω] [Nonempty ι] [Finite (ResidueField O)]

theorem ReadySpace.choose (R : ReadySpace ρ X χ f) (H : ResidualLattice U p ρ) :
    ∃ (gap : ℕ) (G : T → Chart (Rows ι ω) (ResidueField O)),
      BeforeMarking ρ (withOrders X (fun i ↦ (G i).idx)) (Pairing.entire d) χ f G gap ∧
      Nonempty (TwoFlags d (withOrders X (fun i ↦ (G i).idx)) χ PairedModel.flip G gap) := by
  classical
  obtain ⟨n,k,l,e,r,hn,hp,hz,hr⟩ := R.copies
  obtain ⟨t,gap,h₁,h₂,h₃⟩ := allocation_of_copies hn e X.deg r hp hz hr
  obtain ⟨κ,β,ht,hb⟩ := H.labels
  exact ⟨gap,paired_flags orderOfNonempty β t (R.prepared H) hb (H.ordered R.dyadic)
    ht h₁ h₂ h₃ H.swap⟩

end BUFM.PositiveBG

end
end


-- Positive.CMRestriction
section



/-! # Matching the CM fields to the launch and to its avoided extension -/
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

abbrev result := Subtags.actual (Whole.reduced Y.dual Y.factor B.source)

structure Compatible (Y : D.LaunchAny P J c η O) (B : CMStep D.j (D.conjugate c) W V' X) where
  priorView : FieldView M K
  disjoint : priorView.subfield.fieldRange ⊓ Y.prior.avoid = ⊥
  tower : ∀ y, J.emb (priorView.emb y) = (W.tower V').emb y
  localChoice : LocalChoice W B.sign Y.prior.N Y.prior.bad S
  four : p = 2 → ∃ z : K, IsPrimitiveRoot z (p^2)

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OrdinarySeed
section



/-! # The initial characteristic-zero point independent of the final row labels -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 


variable [Subsingleton ω] [Nonempty ι] [Finite (ResidueField O)]

open Topology
variable [NumberField K] [Finite Z] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]
    {A : Set ℕ} {C : ClassicalPrimes K p} {hS : S.Finite} {π : O}

structure OrdinarySeed (ρ : GK K →* Point d ν) (X : FullSpace U p b (Rows ι ω) O)
    (χ : Z →* Oˣ) (f : ResidueField D →+* ResidueField O) where
  S₀ : X.Directions
  s : GK K →* Point (Pairing.entire d) χ
  r : Reps U (Rows ι ω) O
  B : X.Frames O
  regular : Dense {x : (paired p (tag ρ)).ker | Discriminant.value (s x.val).mat.val ≠ 0}
  lift : ExactLift ρ S s f
  places : ∀ k (x : U.oldGroup k), r k x = (s x.val).mat
  minor : MinorBound p U s r
  special : X.OrdinaryBasis r B
  weights : X.distinctWeights (prescribed S₀ r B)

def OrdinarySeed.traces (I : OrdinarySeed ρ X χ f) (C : ClassicalPrimes K p)
    (hS : S.Finite) (A : Set ℕ) (π : O) : Prop :=
  ∀ (G : T → Chart (Rows ι ω) (ResidueField O)) (gap : ℕ),
    TraceFamily (X := withOrders X (fun i ↦ (G i).idx)) ρ C hS A (Pairing.entire d) χ f
      π G gap I.S₀ I.s I.r (relabel I.B (fun i ↦ (G i).idx))

end BUFM.PositiveBG

end
end


-- Positive.LaunchLattice
section


/-! # Constructing the unrestricted specialization from the chosen fields -/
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

omit [NumberField M] in
theorem lattice [Subsingleton O] (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2)
    (hI : FullInertia F p) (L : Compatible Y B) :
    ResidualLattice (D := U.D.D) X p (result Y B) := by
  haveI := top_group (K := F)
  have hd := P.covered D.representativesAny B Y.lock Y.prior L.disjoint L.tower
  exact P.assemble D.representativesAny Y.dual Y.factor B Y.lock
    Y.prior.small Y.prior.places L.localChoice D.open_subgroup.isEmbedding
    D.open_map Y.lc D.compose rfl hn ho hI D.contained hd L.four

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ExcludeSeed
section


/-! # From the two arithmetic specializations to the finite-image contradiction -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 


variable [Subsingleton ω] [Nonempty ι] [Finite (ResidueField O)]

open Topology
variable [NumberField K] [Finite Z] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]
    {A : Set ℕ} {C : ClassicalPrimes K p} {hS : S.Finite} {π : O}

variable [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D]
    [CharP D p] [CharP (ResidueField D) p] [IsDomain D] [IsDiscreteValuationRing D]

set_option maxHeartbeats 4100000

theorem OrdinarySeed.exclude (E : ChartLaws.{u} p) (Et : EqualEtale.{u} p)
    (H : ResidualLattice U p ρ) (R : ReadySpace ρ X χ f)
    (hO : Coefficient p O) (hp : Irreducible π) (C : ClassicalPrimes K p)
    (hS : S.Finite) (hs : ContainsP S p) (hA : A.Finite)
    (M : U.FieldDuality p) (hu : M.OnUnits)
    (I : OrdinarySeed ρ X χ f) (traces : I.traces C hS A π) : False := by
  obtain ⟨gap,G,B,⟨F⟩⟩ := R.choose H
  obtain ⟨a⟩ := R.at_p
  let o := fun i ↦ (G i).idx
  obtain ⟨η,s,r,hν,pos,plan⟩ := H.model
  obtain ⟨P⟩ := plan _ (R.position.orders o)
  exact B.exclude_integral E hO hp C hS hs hA M hu a F (traces G gap) I.regular
    I.lift I.places I.minor (relabel_special I.special I.S₀ o).1
    (relabel_distinct I.special I.weights o) H.swap Et pos hν P

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticInputs
section






/-! # External results used in the reduction and the marked-space arguments -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking SingleBlock

structure Arithmetic.{a} : Prop where
  theorems : FieldTheorems.{a}
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], DualityWithUnits K p
  charts : ∀ (p : ℕ) [Fact p.Prime], ChartLaws.{a} p

theorem Arithmetic.inertia (_E : Arithmetic.{u}) : RationalInertia.{u} :=
  Primes.Rational.rational_inertia

theorem Arithmetic.equal (E : Arithmetic.{u}) (p : ℕ) [Fact p.Prime] : EqualEtale.{u} p := by
  intro D F _ _ _ _ _ _ _ _ b
  exact Geometry.EtaleConstruction.unramified (E.charts p).complete b

theorem Arithmetic.fields (E : Arithmetic.{u}) : FieldLaws.{u,u} :=
  E.theorems.derive (E.charts 2).series.pit (E.charts 2).complete (E.charts 2).finite

theorem Arithmetic.primes (E : Arithmetic.{u}) (K : Type u) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] : ClassicalPrimes K p :=
  ⟨E.fields.classBound,E.fields.split K,E.localGen K,E.fields.tame K p hp.out,
    E.fields.conjugate K,DualityWithUnits.forget (E.dual K p)⟩

theorem groups_of_borel (h : BorelLaws.{u}) : LinearGroups.{u} :=
  ⟨h.triangular,h.conjugate,h.cover,h.product⟩

end BUFM.PositiveBG

end
end


-- Positive.SitePartition
section



/-! # Converting the list of p-adic degrees into a weighted partition of all sites -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] {n k : ℕ}

def degreeRatio (N : ℕ) := 20 * N^4 + N^2 + 3

theorem ratio_dominates (N : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    threshold N s ≤ degreeRatio N * s := by
  unfold threshold degreeRatio
  have hm := Nat.mul_le_mul_left (10*N^4+N^2+3) hs
  nlinarith only [hm]

def joinSites (X : FullSpace U p b (Rows ι ω) O) : (X.t ⊕ X.s) ≃ T := by
  classical
  let a : X.s ≃ {i : T // i ∉ X.t} := Equiv.subtypeEquivRight (fun i ↦
    ⟨fun h ht ↦ Finset.disjoint_left.mp X.disjoint ht h,fun h ↦ (X.cover i).resolve_left h⟩)
  exact ((Equiv.refl X.t).sumCongr a).trans (Equiv.sumCompl (fun i : T ↦ i ∈ X.t))

omit [Fintype T] in
theorem joinSites_p (i : X.t) : X.deg (joinSites X (.inl i)) = (X.ord i).D := X.atP i

omit [Fintype T] in
theorem joinSites_old (i : X.s) : X.deg (joinSites X (.inr i)) = 0 := X.atOld i

end BUFM.PositiveBG

end
end


-- Positive.DegreeArrangement
section


/-! # The ratio of the global degree to the number of marked places is enough -/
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
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] {n k : ℕ}

/-- The finite set of p-adic places consists of m identical lists.
All places are counted over the totally real field. -/
structure DegreeArrangement (X : FullSpace U p b (Rows ι ω) O) : Prop where
  total : (∑ i : X.t, (X.ord i).D) = Fintype.card U.real.W
  lists : ∃ m k : ℕ, ∃ e : Fin m × Fin k ≃ X.t,
    required ι ω ≤ m ∧
    (∀ i l j, (X.ord (e (i,j))).D = (X.ord (e (l,j))).D) ∧
    m * (degreeRatio (Fintype.card (Rows ι ω)) * Fintype.card T) ≤ Fintype.card U.real.W

theorem DegreeArrangement.degrees (h : DegreeArrangement X) :
    (∑ i, X.deg i) = Fintype.card U.real.W := X.degree_sum.trans h.total

theorem DegreeArrangement.repeated (h : DegreeArrangement X) : Repeated ι ω X.deg := by
  haveI : Nonempty U.real.W := ⟨U.real.arch⟩
  have hs : 0 < Fintype.card T := by
    by_contra! hn
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    have hp : 0 < ∑ i, X.deg i := h.degrees.symm ▸ Fintype.card_pos
    simp at hp
  obtain ⟨m,k,e,hm,he,hd⟩ := h.lists
  cases m with
  | zero => simp [required] at hm
  | succ n =>
    let j := (Fintype.equivFin X.s).symm
    refine ⟨n,k,_,(e.sumCongr j).trans (joinSites X),
      fun i ↦ (X.ord (e (0,i))).D,hm,fun l i ↦ ?_,fun i ↦ joinSites_old (j i),?_⟩
    · exact (joinSites_p (e (l,i))).trans (he _ _ i)
    rw [h.degrees]
    exact (Nat.mul_le_mul_left _ (ratio_dominates _ hs)).trans hd

end BUFM.PositiveBG

end
end


-- Positive.InitialPowers
section



/-! # Distinct initial weights from one inertia element at each p-adic place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι T F O Λ : Type u} [Field F] {S : Set (Place F)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ] [IsLocalRing Λ]
    {p b : ℕ} [Fact p.Prime] {X : FullSpace U p b ι O}
    {r : Reps U ι Λ} {B : X.Frames Λ}

/-- At the Steinberg point the diagonal characters, read on inertia,
are a common character times the consecutive powers of inverse cyclotomy. -/
def InitialPowers (X : FullSpace U p b ι O) (r : Reps U ι Λ) (B : X.Frames Λ) :=
  ∀ i : X.t, ∃ (x : U.oldGroup i) (c u : Λˣ),
    (X.ord i).inInertia x ∧ ¬ IsOfFinOrder u ∧
      ∀ j, (transport (B i)⁻¹ (r i) x).val j j = (c * u ^ (X.idx i j).val).val

variable [Finite (ResidueField Λ)] [IsNoetherianRing Λ] [CharP (ResidueField Λ) p]

theorem InitialPowers.separated (h : InitialPowers X r B) (a : X.OrdinaryBasis r B)
    (S₀ : X.Directions) : X.distinctWeights (prescribed S₀ r B) := by
  intro i j k he
  obtain ⟨x,c,u,hx,hu,hf⟩ := h i
  have e := (a.at_p i).unit_ext (S₀ i) (a.at_p i)
    (i := (X.idx i).symm j) (j := (X.idx i).symm k) (fun t ↦ congrFun he t) hx
  rw [hf,hf,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e
  exact Fin.ext ((pow_inj_iff_of_orderOf_eq_zero (orderOf_eq_zero_iff.mpr hu)).mp
    (mul_left_cancel (a := c) (Units.ext e)))

end BUFM.PositiveBG

end
end


-- Positive.TameTypes
section






/-! # The old tame types from the norm congruences and a primitive root -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

theorem residue_prime_power {v : Place K} (hv : Primes.norm v ≠ 0) :
    IsPrimePow (Primes.norm v) := by
  classical
  haveI := v.property.1
  haveI : Finite (OK K ⧸ v.val) := Nat.finite_of_card_ne_zero hv
  letI := Fintype.ofFinite (OK K ⧸ v.val)
  letI := Fintype.fieldOfDomain (OK K ⧸ v.val)
  rw [Primes.norm,Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

structure RootList (p h : ℕ) (ι R : Type u) [Fintype ι] [CommRing R] where
  pos : 0 < h
  count : Fintype.card ι ≤ p^h
  root : R
  primitive : IsPrimitiveRoot root (p^h)

namespace RootList
variable (A : RootList p h ι R)

def entry (i : ι) := A.root ^ ((Fintype.equivFin ι i).val)

omit [DecidableEq ι] [Fact p.Prime] in
theorem distinct : Function.Injective A.entry := fun i j e ↦
  (Fintype.equivFin ι).injective (Fin.ext (A.primitive.pow_inj
    ((Fintype.equivFin ι i).isLt.trans_le A.count)
    ((Fintype.equivFin ι j).isLt.trans_le A.count) e))

omit [DecidableEq ι] [Fact p.Prime] in
theorem power (i : ι) : A.entry i ^ p^h = 1 := by
  rw [entry,← pow_mul,mul_comm,pow_mul,A.primitive.pow_eq_one,one_pow]

omit [DecidableEq ι] [Fact p.Prime] in
theorem at_norm {v : Place K} (hv : ∃ m : ℕ, Primes.norm v = 1 + p^(b+h)*m) :
    OldType p (Primes.norm v) h A.entry := by
  obtain ⟨m,hm⟩ := hv
  refine ⟨residue_prime_power (by omega),A.pos,A.count,⟨p^b*m,?_⟩,A.distinct,A.power⟩
  rw [hm,pow_add,mul_comm (p^b),mul_assoc]

end RootList

end BUFM.PositiveBG

end
end


-- Positive.LocalSiteChoice
section




/-! # Selecting the two sets of finite places from their residue characteristics -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open scoped Classical

def overPrime (U : Catalogue S T) (p : ℕ) : Finset T :=
  Finset.univ.filter (fun i ↦ (p : OK K) ∈ (U.primes i).val.val)

def overOld (U : Catalogue S T) (p : ℕ) : Finset T := (overPrime U p)ᶜ

omit [Fact p.Prime] in
theorem is_over_prime (i : overPrime U p) :
    (p : OK K) ∈ (U.primes i).val.val := (Finset.mem_filter.mp i.property).2

omit [Fact p.Prime] in
theorem is_over_old (i : overOld U p) :
    (p : OK K) ∉ (U.primes i).val.val := by
  intro h
  exact Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem old_presentation [NumberField K] (E : Arithmetic.{u}) (i : overOld U p) :
    Nonempty (U.Away i p) :=
  away_exists (E.fields.frobenius K) (E.fields.tame K p Fact.out) (below_ne.mpr (is_over_old i))

/-- A presentation of the maximal pro-p quotient and unit coordinates at p. -/
structure PrimePlace (U : Catalogue S T) (p : ℕ) [Fact p.Prime] (i : T) where
  A : AtP p (U.oldGroup i)
  identified : Identified A (actualInertia U i)
  tor : ∃ a, A.q ∣ p^a
  units : A.UnitGroup
  localRoot : ∃ z : AlgebraicClosure K, IsPrimitiveRoot z (p^1) ∧
    ∀ g : U.oldGroup i, (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g.val) z = z

abbrev DeepOld (U : Catalogue S T) (p b h : ℕ) :=
  ∀ i : overOld U p, ∃ m : ℕ, Primes.norm (U.primes i).val = 1 + p^(b+h)*m

end BUFM.PositiveBG

end
end


-- Positive.InitialLocal
section



/-! # The local representations of an exact polarized lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]
    (G : Primes.Ground U p ρ) (L : ExactLift ρ S t f)

def initialLocal (G : Primes.Ground U p ρ) (L : ExactLift ρ S t f) : Reps U ι O :=
  fun i ↦
    { toFun x := (t x.val).mat
      map_one' := by rw [Subgroup.coe_one,map_one,Point.mat_one]
      map_mul' x y := by
        rw [Subgroup.coe_mul,map_mul,Point.positive _ _ (by rw [L.tags,G.old i,Point.tag_one,map_one])] }

theorem local_trivial (i : T) : Tame.TrivialLift (initialLocal G L i) := by
  refine ⟨fun n ↦ ?_,fun x ↦ ?_⟩
  · exact ((L.cont n).comp Point.mat).comp_continuous continuous_subtype_val
  exact Units.ext (L.integral.residual x.val (G.old i x))

end BUFM.PositiveBG

end
end


-- Positive.PrimeSiteData
section



/-! # The first cyclotomic digit and the full local deformation problem -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

omit [Fintype T] in
theorem PrimePlace.tame [CharZero K] {i : T} (d : PrimePlace U p i) (g : U.oldGroup i) :
    digit K p g.val = 1 := by
  obtain ⟨z,hz,hg⟩ := d.localRoot
  let a := MulSemiringAction.toRingAut (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) g.val
  have h : (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g.val) z =
      z^(PadicInt.toZModPow 1 (epsilon K p g.val).val).val :=
    CyclotomicCharacter.spec p a z (n := 1) hz.pow_eq_one
  have hs : 1 < p^1 := by simpa only [pow_one] using (Fact.out : p.Prime).one_lt
  apply Units.ext
  apply ZMod.val_injective
  change (PadicInt.toZModPow 1 (epsilon K p g.val).val).val = (1 : ZMod (p^1)).val
  rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hs]
  exact hz.pow_inj (ZMod.val_lt _) hs (h.symm.trans ((hg g).trans (pow_one _).symm))

open scoped Classical

structure LocalParameters (U : Catalogue S T) (p b h : ℕ) [Fact p.Prime]
    (ι R : Type u) [Fintype ι] [CommRing R] where
  prime : ∀ i : overPrime U p, PrimePlace U p i
  large : ∀ i : overPrime U p, (prime i).A.large (Fintype.card ι)
  roots : RootList p h ι R
  congruence : DeepOld U p b h
  idx : T → Index ι

variable [NumberField K] (a : LocalParameters U p b h ι R) (E : Arithmetic.{u})

def LocalParameters.space : FullSpace U p b ι R where
  t := overPrime U p
  s := overOld U p
  cover i := (em (i ∈ overPrime U p)).imp_right Finset.mem_compl.mpr
  disjoint := disjoint_compl_right
  ord i := (a.prime i).A
  large := a.large
  idx := a.idx
  away i := (old_presentation E i).some
  V i := ⟨_,_,_,a.roots.at_norm (a.congruence i)⟩
  norm_eq _ := rfl
  deep := a.congruence

end BUFM.PositiveBG

end
end
