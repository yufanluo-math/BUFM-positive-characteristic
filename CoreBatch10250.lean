import CoreBatch10240
import CoreBatch00198
import CoreBatch00733
import CoreBatch00279
import CoreBatch00739
import Positive.AllMarkings
import CoreBatch00743
import CoreBatch00202
import BUFM.IntegralCyclotomy
import Positive.FramedSites


-- Positive.PrescribedFibre
section




/-! # Active rational primes for the choice of completions -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

namespace Prescriptions
variable (a : s.Prescriptions I Q W₀ C)

omit [NumberField M] [NumberField L] [NumberField N] in
theorem finitely : a.d.Finite := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  exact a.support.finite

omit [NumberField M] [NumberField L] [NumberField N] in
theorem contains : p ∈ active a.finitely := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  exact prime_in _ a.support.includes Y.prior.places.prime

abbrev threshold := Requirements.minDegree (D.JAny × Fin n) O a.finitely
abbrev exponent := Requirements.exponent (D.JAny × Fin n) O

end Prescriptions

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.IntegralFlagsOnThePairedPointAtEveryProlongation
section




/-! # The unramified graded pieces of the paired point inside the prescribed blocks -/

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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

omit [NumberField M] [NumberField N] [NumberField K] in
theorem second_flags (hI : FullInertia F p) {v : Place A} (hv : Primes.below v = p)
    {w : RootIdeal A} (hw : Above w v) (o : Index (Rows (D.JAny × Fin n) O)) :
    ∃ B : GL (Rows (D.JAny × Fin n) O) U.D.D,
      On (parts (HalfAction.coarse (D.modelAny P) D.HAny)) B.val ∧
      ∀ g ∈ decomp w, Supports o B (Whole.lattice Y.dual Y.factor e.base.source g).mat.val ∧
        (InertiaAt w g → Inert B (Whole.lattice Y.dual Y.factor e.base.source g).mat.val) := by
  let W := W₀.tower R
  have hx := (FieldView.residue_below (F:=F) v p).mpr ((not_iff_not.mp below_ne).mp hv)
  obtain ⟨B,hb,hf⟩ := P.mobile_basis D.representativesAny e.base.faithful D.compose
    Y.dual rfl e.base.split.conj Y.prior.small hI D.contained (W.above_below hw) hx o
  refine ⟨B,hb,?_⟩
  intro g hg
  have hm : v ∈ atField A a.d := by
    change Primes.below v ∈ a.d
    rw [hv]
    exact (mem_active.mp a.contains).1
  obtain ⟨hp,hn⟩ := e.prior.localChoice.split v hm w hw g hg
  have ht : e.base.split.part g ∈ localSlice D.j Y.prior.N (W.pullPrime w) := by
    rw [localSlice,Subgroup.mem_comap,e.base.split.pos hp]
    exact ⟨W.decomp_down hg,hn⟩
  have hh := hf _ ht
  rw [Whole.lattice_at Y.dual Y.factor e.base.source hp]
  refine ⟨hh.1,fun hi ↦ hh.2 ?_⟩
  rw [inertSlice,Subgroup.mem_comap,e.base.split.pos hp]
  exact W.inert_down hi
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedSites
section




/-! # Constructing the local data without any condition on the inertia of the lift away from p -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))
    (u₀ : LocalParameters X₁ p b l (Rows (D.JAny × Fin n) O) s.R.D)

abbrev restriction := atPositive H ((Y.positive_field e.base).restrict Z s.r)

omit [NumberField M] [NumberField L] in
theorem places (hd : DegreeArrangement (u₀.space E))
    (ho : u₀.ordinary (e.restriction H)) :
    ∃ v : s.Places C b H Z, ∀ i : v.space.t, ∀ x : X₁.oldGroup i, digit A p x.val = 1 := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨B,hB,hq⟩ := u₀.bases E (e.restriction H) ho
  exact ⟨⟨e.agrees,e.disjoint.1,e.close H,e.good,u₀.space E,u₀.positioned E,hd,
    u₀.directions E,B,⟨hB,hq⟩⟩,u₀.unit E⟩

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedLocalData
section





/-! # Local input for the chosen compositum before integral change of basis -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

structure LocalData (e : Selected a R V' Z X₁)
    (H : Primes.Ground X₁ p (result Y e.base)) (b l : ℕ) where
  sizes : Degrees A p (D.JAny × Fin n) O a.finitely
  root : RootList p l (Rows (D.JAny × Fin n) O) s.R.D
  site : SitesAtP X₁ p
  congruence : DeepOld X₁ p b l
  order : T → Index (Rows (D.JAny × Fin n) O)
  ordinary : ∀ i : overPrime X₁ p, OrdinaryLines (site.place i).A (e.restriction H i) (order i)

namespace LocalData
variable {e H} (w : e.LocalData H b l)

abbrev params := w.sizes.params w.root w.site w.congruence w.order

omit [NumberField M] [NumberField L] [NumberField N] [NumberField K] [Algebra M K]
    [IsScalarTower M N K] in
include w in
theorem four : 4 ∣ Module.finrank ℚ A :=
  w.sizes.four X₁ (mem_active.mp a.contains).1

omit [NumberField M] [NumberField L] [NumberField N] [NumberField K] [Algebra M K]
    [IsScalarTower M N K] in
theorem arrangements : DegreeArrangement (w.params.space E) :=
  w.sizes.arrange w.root w.site w.congruence w.order E a.contains

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedOrders
section



/-! # The ordinary flags in the chosen CM compositum -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
theorem orders (ho : ∀ v : atPrime N p, ∀ w, Above w v.val → OrdinaryOn κ s.r w H₀)
    (hu : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup)
    (hd : LocallySplit R U₀ a.d) (i : overPrime X₁ p) :
    ∃ o, AtCoefficient.Ordered (w := X₁.w i) κ (e.restriction H i) o := by
  let g (x : X₁.oldGroup i) := (Y.positive_field e.base).atCM.symm (positivePlaces H i x)
  have he (x : X₁.oldGroup i) : V'.emb (g x) = x.val := (Y.positive_field e.base).inverse _
  obtain ⟨y,hy⟩ := V'.transfer_above (X₁.above i)
  have hp : Reduction.below N y ∈ atPrime N p := by
    apply (FieldView.residue_below (F := N) y p).mpr
    apply (FieldView.residue_below (F := A) y p).mp
    rw [V'.below_eq (X₁.above i) hy]
    exact is_over_prime i
  have h := ho ⟨_,hp⟩ _ (Z.above_below hy)
  refine h.pull (fun x ↦ Z.emb (g x)) (fun x ↦ rfl) ?_ ?_ ?_ ?_
  · intro x
    exact Z.decomp_down (V'.stabilizes.mp (by rw [he]; exact x.property))
  · intro x
    apply hu
    rw [e.commutes,he]
    exact hd _ (X₁.primes i).property _ (X₁.above i) _ x.property
  · intro z
    exact Z.inert_down (V'.inert.mp (by rw [he]; exact z.property))
  · intro z
    rw [Z.cyclotomic,← V'.cyclotomic,he]
    rfl

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.PotentialRestriction
section



/-! # Restriction to number fields preserves the potential ordinary weights -/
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

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open Dwork.Correction Isobaric
variable {χ ψ : GK K →* D.Dˣ} {m k : ℤ}

def belowLevel (R : FieldView L K) (H : OpenNormalSubgroup (GK L)) :
    OpenNormalSubgroup (GK K) :=
  ⟨OpenSubgroup.comap R.emb R.continuous H.toOpenSubgroup,H.isNormal'.comap R.emb⟩

theorem PotentialOrdinary.restrict {r₀ : GK L →* GL ι D.D} (h : PotentialOrdinary κ r₀)
    (R : FieldView L K) : PotentialOrdinary κ (r₀.comp R.emb) := by
  intro v w hw
  have hp := (FieldView.residue_below (F := L) v.val p).mpr v.property
  obtain ⟨H,S,o,m,hs,hg⟩ := h ⟨_,hp⟩ _ (R.above_below hw)
  refine ⟨belowLevel R H,S,o,m,?_,?_⟩
  · intro x hx hk
    exact hs _ (R.decomp_down hx) hk
  intro x hx hk
  have he : weight κ (R.emb x) = weight κ x := by rw [weight,weight,R.cyclotomic]
  obtain ⟨c,hc,hd⟩ := hg _ (R.inert_down hx) hk
  simp only [he] at hc hd
  exact ⟨c,hc,hd⟩

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.TwistingCharacters
section





/-! # Ramification and restrictions on the twisting character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

def RamifiesFinitely (θ : GK K →* Rˣ) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, ∀ w, Above w v → ∀ x, InertiaAt w x → θ x = 1

structure Suitable (κ : ℤ_[p] →+* V.D) (τ : GK K →* V.Dˣ) : Prop where
  adic : IntegralChar τ
  shift : PotentialShift κ τ
  torsion : KernelFinite p τ
  ramified : RamifiesFinitely τ

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem torsion_at (ht : IsLocallyConstant θ) (x : GK K) :
    ∃ m : ℕ, 0 < m ∧ θ (x^m) = 1 := by
  haveI := compact_galois (K := K)
  haveI : Finite θ.range := ht.range_finite.to_subtype
  let y : θ.range := θ.rangeRestrict x
  refine ⟨_,orderOf_pos y,?_⟩
  rw [map_pow]
  exact congrArg Subtype.val (pow_orderOf_eq_one y)

theorem finite_suitable (κ : ℤ_[p] →+* V.D) (h : IsLocallyConstant τ) : Suitable κ τ := by
  refine ⟨integral_of_lc h,finite_shift _ h,fun x _ ↦ torsion_at h x,?_⟩
  exact InertialSupport.support ⟨⟨τ.ker,h.isOpen_fiber 1⟩,τ.normal_ker⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem finite_char (h : ∀ x ∈ (epsilon K p).ker, θ x = 1) : RamifiesFinitely θ := by
  refine ⟨_,atPrime_finite K p,fun v hv w hw x hx ↦ h x ?_⟩
  exact inertia_law hw hv hx

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CyclotomicTwists
section


/-! # The cyclotomic and half-cyclotomic corrections have the required local properties -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

omit [NumberField K] in
theorem cyclic_kernel {x : GK K} (hx : x ∈ (epsilon K p).ker) (m : ℤ) :
    cyclicPower K κ m x = 1 := by
  change weight κ x ^ m = 1
  rw [weight,show epsilon K p x = 1 from hx,inv_one,map_one,one_zpow]

theorem dyadic_suitable (hp : p = 2) (κ : ℤ_[p] →+* V.D) (m : ℤ) :
    Suitable κ (cyclicPower K κ m) :=
  ⟨cyclic_lc κ m,dyadic_shift hp κ m,fun x hx ↦
    ⟨1,one_pos,by rw [pow_one,cyclic_kernel hx]⟩,finite_char (p := p) fun _ hx ↦ cyclic_kernel hx _⟩

theorem odd_suitable {δ : GK K →* V.Dˣ} (hp : p ≠ 2) (hd : IsLocallyConstant δ)
    (h : ∀ x ∈ (epsilon K p).ker, δ x = 1) {m : ℤ}
    (t : Isobaric.PrincipalRoot (δ / cyclicPower K κ m)) : Suitable κ t.r := by
  have ha := half_shift hp hd t
  have he (x : GK K) (hx : x ∈ (epsilon K p).ker) : t.r x = 1 := by
    apply t.kernel (odd_residue_two _ hp)
    rw [MonoidHom.div_apply,h _ hx,cyclic_kernel hx,div_self']
  exact ⟨ha.1,ha.2,fun x hx ↦ ⟨1,one_pos,by rw [pow_one,he _ hx]⟩,finite_char he⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SelectedFrames
section


/-! # The chosen integral frames and CM level at the initial point -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

def frames : (w.params.space E).Frames s.R.D :=
  (w.params.bases E (e.restriction H) w.ordinary).choose

def level : s.Places C b H Z where
  agrees := e.agrees
  disjoint := by
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    exact e.disjoint.1
  close := e.close H
  good := e.good
  space := w.params.space E
  positions := w.params.positioned E
  degrees := w.arrangements E
  S₀ := w.params.directions E
  bases := w.frames E
  flags := by
    have h := (w.params.bases E (e.restriction H) w.ordinary).choose_spec
    exact ⟨h.1,h.2⟩

abbrev system (hc : CharacterBounds N p b) := ((w.level E).choice hc).level

omit [NumberField M] in
theorem finishes (hc : CharacterBounds N p b) (hu : (w.system E hc).AllMarkings E) :
    Constructed E Y := by
  refine (w.level E).complete hc e.prior ?_
  exact (w.system E hc).from_levels hu (w.params.unit E)

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FramedLevel
section



/-! # Carrying the actual inertial lifts and ordered flags into the CM weight space -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D}

abbrev FramesAt (κ : ℤ_[p] →+* s.R.D) :=
  ∀ i : overPrime X₁ p, Framed (w := X₁.w i) (w.site.place i).A κ
    (e.restriction H i) (w.order i)

def atFrames (f : w.FramesAt κ) : s.Places C b H Z where
  agrees := e.agrees
  disjoint := by
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    exact e.disjoint.1
  close := e.close H
  good := e.good
  space := w.params.space E
  positions := w.params.positioned E
  degrees := w.arrangements E
  S₀ := fun i ↦ (f i).units
  bases := fun i ↦ (f i).S
  flags := ⟨fun i ↦ (f i).initial,fun i ↦ (w.site.place i).tor⟩

abbrev atSystem (f : w.FramesAt κ) (hc : CharacterBounds N p b) :=
  ((w.atFrames E f).choice hc).level

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SeedConditions
section


/-! # Galois conditions used in the choice of the first CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

structure SeedConditions (κ : ℤ_[p] →+* V.D) (r₁ : GK K →* GL ι V.D) : Prop where
  model : SteinbergModel p r₁
  finite : CutAt.FiniteRamification r₁
  ord : PotentialOrdinary κ r₁

omit [NumberField K] in
theorem SeedConditions.twist_by (h : SeedConditions κ r₁) (ht : Suitable κ τ) :
    SeedConditions κ (twist r₁ τ) := by
  refine ⟨steinberg_twist h.model ht.adic ht.torsion,?_,h.ord.shift ht.shift⟩
  obtain ⟨S,hS,hs⟩ := h.finite
  obtain ⟨B,hB,hb⟩ := ht.ramified
  refine ⟨S ∪ B,hS.union hB,?_⟩
  intro v hv w hw x hx
  have he := hs v (fun a ↦ hv (.inl a)) w hw x hx
  have hu := hb v (fun a ↦ hv (.inr a)) w hw x hx
  apply Units.ext
  change (τ x).val • (r₁ x).val = _
  rw [he,hu,Units.val_one,one_smul]

omit [NumberField K] in
theorem SeedConditions.frame (h : SeedConditions κ r₁) (P : GL ι V.D) :
    SeedConditions κ (rebasis P r₁) := by
  refine ⟨steinberg_basis h.model P,?_,h.ord.basis P⟩
  obtain ⟨S,hS,hs⟩ := h.finite
  refine ⟨S,hS,?_⟩
  intro v hv w hw x hx
  change P⁻¹ * r₁ x * P = _
  rw [hs _ hv _ hw _ hx,mul_one,inv_mul_cancel]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SelectedConclusion
section


/-! # The construction from ordinary lines and unprojected adelic spaces -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

omit [NumberField M] in
theorem conclude (hc : CharacterBounds N p b)
    (h : ∀ H : Primes.Ground X₁ p (result Y e.base),
      ∃ (l : ℕ) (w : e.LocalData H b l), (w.system E hc).AllMarkings E) :
    Constructed E Y := by
  apply Constructed.over e.base e.prior Z
  intro H
  obtain ⟨l,w,hw⟩ := h H
  exact ⟨(w.level E).choice hc,(w.system E hc).from_levels hw (w.params.unit E)⟩

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SuitableRestriction
section



/-! # The principal shift composed with a field embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

variable {L : Type u} [Field L] [NumberField L] [Algebra L K]

theorem odd_restriction (Q : FieldView L K) {δ : GK L →* V.Dˣ} (hp : p ≠ 2)
    (hd : IsLocallyConstant δ) (h : ∀ x ∈ (epsilon L p).ker, δ x = 1) {m : ℤ}
    (t : Isobaric.PrincipalRoot (δ / cyclicPower L κ m)) :
    Suitable κ (t.r.comp Q.emb) := by
  have hs (x : GK K) :
      t.r (Q.emb x) ^ 2 = (δ.comp Q.emb / cyclicPower K κ m) x := by
    rw [t.square,MonoidHom.div_apply,MonoidHom.div_apply]
    change δ (Q.emb x) / (weight κ (Q.emb x) ^ m) = δ (Q.emb x) / (weight κ x ^ m)
    rw [weight,weight,Q.cyclotomic]
  let u : Isobaric.PrincipalRoot (δ.comp Q.emb / cyclicPower K κ m) :=
    ⟨t.r.comp Q.emb,fun x ↦ t.red (Q.emb x),hs⟩
  suffices Suitable κ u.r from this
  refine odd_suitable (δ := δ.comp Q.emb) hp (hd.comp_continuous Q.continuous) ?_ u
  intro x hx
  exact h _ (show epsilon L p (Q.emb x) = 1 from (Q.cyclotomic _ _).trans hx)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FramedWeights
section


/-! # Reading the coefficient character of a weight from true inertia -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D}

set_option maxHeartbeats 7200000
omit [NumberField M] [NumberField L] in
theorem evaluated (f : w.FramesAt κ) (hc : CharacterBounds N p b)
    (i : overPrime X₁ p) (j : Fin (Fintype.card (Rows (D.JAny × Fin n) O)))
    (k : Fin (w.site.place i).A.D) :
    (w.atSystem E f hc).θ ⟨i,j,k⟩ = (f i).c ((f i).u k) *
      inverseWeight κ (X₁.w i) ((f i).u k) ^ j.val := by
  apply Units.ext
  rw [((w.atFrames E f).choice hc).weights]
  let v := (w.order i).symm j
  change (transport (f i).S⁻¹ (e.restriction H i) ((f i).units.atUnit k)).val v v = _
  rw [← (f i).lift,(f i).read,show w.order i v = j from Equiv.apply_symm_apply _ _]

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedJoin
section



/-! # From a single totally real extension to all the compatible field embeddings -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

variable {A : Type u} [Field A] [NumberField A] [Algebra L A]
    {R : FieldView L A} (a : s.Prescriptions I Q W₀ C)

omit [NumberField M] in
theorem Prescriptions.over_real {φ : F →+* ℂ} (hc : RealLift φ c)
    (ht : ∀ (ψ : A →+* ℂ) (x : A), star (ψ x) = ψ x)
    (ha : R.subfield.fieldRange ⊓ a.B = ⊥) (hb : LocallySplit R a.D₀ a.d) :
    ∃ (_ : Algebra F A) (_ : IsScalarTower F L A)
      (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra A K)
      (_ : Algebra F K) (_ : IsScalarTower F A K)
      (_ : Algebra N K) (_ : Algebra M K) (_ : IsScalarTower M N K)
      (V' : FieldView A K) (Z : FieldView N K)
      (X : Catalogue (atField A a.d) (atField A a.d)), Selected a R V' Z X := by
  letI : Algebra F A := Algebra.compHom A (algebraMap F L)
  letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨X,hX⟩ := (W₀.tower R).preferred hc ht (atField A a.d)
  obtain ⟨K,_,_,_,_,_,_,_,V',Z,hK,hg⟩ := Q.cm_join R a.first.degree
    a.first.nonreal (X.real.lift X.real.arch)
  letI : Algebra F K := Algebra.compHom K (algebraMap F A)
  letI : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : Algebra M K := Algebra.compHom K (algebraMap M N)
  letI : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨inferInstance,inferInstance,K,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V',Z,X,
    ⟨⟨a.first,hg,hK,hX⟩,ha,hb⟩⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
