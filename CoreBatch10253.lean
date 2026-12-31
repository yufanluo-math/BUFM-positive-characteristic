import CoreBatch00561
import CoreBatch10240
import CoreBatch00756
import CoreBatch00569
import BUFM.FrobeniusOrder
import CoreBatch00732
import CoreBatch00204
import CoreBatch00231


-- Positive.PreservationOfBothOrdersOnTheSameCyclotomicKernel
section



/-! # The two original truncated lattices give both prescribed orders over one CM field -/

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

omit [NumberField M] [NumberField N] in
theorem both_orders :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Avoidance.Preserves (fun _ _ : Rows (D.JAny × Fin n) O ↦ True)
      (fun x : (epsilon N p).ker ↦ (s.r x.val).val) C.n
      (fun y : (epsilon K p).ker ↦ (s.r (Z.emb y.val)).val) ∧
    Avoidance.Preserves (parts (coarse (D.modelAny P) D.HAny))
      (subgroupValues (D.modelAny P) (D.conjugate c) η O D.HAny) Y.lock.n
      (fun y : (epsilon K p).ker ↦
        (Whole.lattice Y.dual Y.factor e.base.source (V'.emb y.val)).mat.val) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  refine ⟨Avoidance.Retained.preserves C.retained (C.match_over e.disjoint.1),Avoidance.Retained.preserves Y.lock.reserve ?_⟩
  intro g
  obtain ⟨y,z,hz,hu,hχ⟩ := Y.prior.kept K _ _ e.prior.disjoint e.prior.tower g.val g.property
  obtain ⟨hs,hb⟩ := e.base.value y
  have he : e.base.source.part (V'.emb y) = z := e.base.faithful (hb.trans hz.symm)
  refine ⟨⟨y,hχ⟩,?_⟩
  change (truncate U.D.D Y.lock.n).mapMatrix
    (Whole.lattice Y.dual Y.factor e.base.source (V'.emb y)).mat.val = _
  rw [Whole.lattice_at Y.dual Y.factor e.base.source hs,he]
  exact hu
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheJointImageOfCyclotomyAndBothResidualRepresentations
section


/-! # The full triple of coordinates obtained from the one integral comparison at the origin -/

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

omit [NumberField M] [NumberField L] [NumberField N] [Algebra F K] [IsScalarTower F A K] in
include e in
theorem paired_lift (x : GK N) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∃ y : GK K, epsilon K p y = epsilon N p x ∧
      SingleBlock.modLevel s.r C.n (Z.emb y) = SingleBlock.modLevel s.r C.n x ∧
      (residue s.R.D).mapMatrix (s.r (Z.emb y)).val =
        (residue s.R.D).mapMatrix (s.r x).val ∧
      reductionOf (PairedModel.matrix O (D.modelAny P) (D.conjugate c) η) (s.j (Z.emb y)) =
        reductionOf (PairedModel.matrix O (D.modelAny P) (D.conjugate c) η) (s.j x) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨y,z,hz,h,hχ⟩ := C.kept K Z e.disjoint.1 x
  change z = Z.emb y at hz
  subst z
  have he : (residue s.R.D).mapMatrix (s.r (Z.emb y)).val =
      (residue s.R.D).mapMatrix (s.r x).val := by
    ext i j
    apply Ideal.Quotient.eq.mpr
    apply Ideal.pow_le_self (Nat.ne_of_gt C.pos)
    exact Ideal.Quotient.eq.mp (congrArg (fun m ↦ m i j) h)
  refine ⟨y,hχ,h,he,?_⟩
  rw [s.match_at_origin.pass,s.match_at_origin.pass] at he
  ext i j
  exact s.f.injective (congrArg (fun m ↦ m i j) he)
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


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

omit [NumberField M] [NumberField L] in
theorem joint_image :
    Set.range (fun y : GK K ↦ (epsilon K p y,
      (residue s.R.D).mapMatrix (s.r (Z.emb y)).val,
      (residue U.D.D).mapMatrix
        (Whole.lattice Y.dual Y.factor e.base.source (V'.emb y)).mat.val)) =
    Set.range (fun x : GK N ↦ (epsilon N p x,
      (residue s.R.D).mapMatrix (s.r x).val,
      reductionOf (PairedModel.matrix O (D.modelAny P) (D.conjugate c) η) (s.j x))) := by
  have hl (y : GK K) : (residue U.D.D).mapMatrix
        (Whole.lattice Y.dual Y.factor e.base.source (V'.emb y)).mat.val =
      reductionOf (PairedModel.matrix O (D.modelAny P) (D.conjugate c) η) (s.j (Z.emb y)) := by
    obtain ⟨hs,hb⟩ := e.base.value y
    have ha := e.base.faithful (hb.trans (e.agrees y).symm)
    rw [Whole.lattice_at Y.dual Y.factor e.base.source hs,ha]
    rfl
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨Z.emb y,Prod.ext (Z.cyclotomic p y) (Prod.ext rfl (hl y).symm)⟩
  rintro ⟨x,rfl⟩
  obtain ⟨y,hε,_,h₀,h₁⟩ := e.paired_lift x
  exact ⟨y,Prod.ext hε (Prod.ext h₀ ((hl y).trans h₁))⟩
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.LocalTrivialityAtBothOrdersOverEverySelectedPlace
section


/-! # The CM extension and the two integral congruences at every prolongation -/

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
include e in
theorem unramified_everywhere_finite (v : Place A) {w : RootIdeal A} (hw : Above w v)
    {g : GK A} (hg : InertiaAt w g) : g ∈ V'.emb.range := by
  have ht : g ∈ e.base.sign.ker := e.prior.localChoice.unramified v w hw g hg
  rwa [CMStep.sign,FieldView.quadratic_kernel] at ht

omit [NumberField M] [NumberField N] [NumberField K] in
theorem split_and_both_levels {v : Place A} (hv : v ∈ atField A a.d)
    {w : RootIdeal A} (hw : Above w v) {g : GK A} (hg : g ∈ decomp w) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    (∃ y : GK K, V'.emb y = g ∧ SingleBlock.modLevel s.r C.n (Z.emb y) = 1) ∧
    Whole.level Y.dual Y.factor e.base.source Y.lock.n g = 1 ∧
    Whole.reduced Y.dual Y.factor e.base.source g = 1 := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨hs,hg'⟩ := e.prior.localChoice.split v hv w hw g hg
  have h := P.local_level D.representativesAny Y.dual Y.factor e.base.split
    Y.prior.small Y.lock.pos hs hg'
  refine ⟨?_,h,Whole.residual_of_level Y.dual Y.factor e.base.source Y.lock.pos h⟩
  have ht : g ∈ e.base.sign.ker := hs
  rw [CMStep.sign,FieldView.quadratic_kernel] at ht
  obtain ⟨y,rfl⟩ := ht
  obtain ⟨_,x,hx,he⟩ := a.deep _ (e.small v hv w hw _ hg)
  have hh := Q.injective (he.trans (e.commutes y).symm)
  exact ⟨y,rfl,hh ▸ hx⟩
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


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
theorem second_unramified {v : Place A} (hv : Primes.below v ≠ p) :
    Primes.Unramified (Whole.lattice Y.dual Y.factor e.base.source) v := by
  exact LocalChoice.clear P D.representativesAny Y.dual Y.factor e.base.split
    Y.prior.small Y.prior.places e.prior.localChoice D.compose (below_ne.mp hv)
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SignedCoordinatesAndTheExactImageAtTwo
section





/-! # The chosen complex conjugation and the exact principal image at two -/

noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000

variable {K ι Z T : Type u} [Field K] [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {R : Type u} [Field R] {ν : Z →* Rˣ}
    [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {S : Set (Place K)} {L : Catalogue S T} {ρ : GK K →* Point d ν}
    (B : Primes.Ground L p ρ)
include B in
theorem signed_product [CharZero K] :
    ∃ f : GK K ⧸ (cmGroup ρ ⊓ (epsilon K p).ker) ≃ₜ*
      ((cmGroup ρ).map (epsilon K p)) × ℤˣ,
      f (QuotientGroup.mk (arch L)) = (1,-1) ∧
      ∀ g : cmGroup ρ, f (QuotientGroup.mk g.val) =
        (⟨epsilon K p g.val,g.val,g.prop,rfl⟩,1) := by
  haveI := compact_galois (K:=K)
  let δ := d.δ.comp (tag ρ)
  have hd : δ (arch L) = -1 := B.real L.real.arch
  have he : (epsilon K p (arch L)).val = -1 := (L.real.lift L.real.arch).cyclo p
  have hδ : IsLocallyConstant δ := B.lc.comp (fun w ↦ d.δ w.tag)
  exact ⟨homeomorphism δ (epsilon K p) hd he hδ (epsilon_continuous K),
    conj_coordinate δ (epsilon K p) hd he,
    fun g ↦ cm_coordinate δ (epsilon K p) hd he g.prop⟩
end BUFM.PositiveBG.SignedCyclotomic
end


noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000

variable {K ι Z T : Type u} [Field K] [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {R : Type u} [Field R] {ν : Z →* Rˣ}
    [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {S : Set (Place K)} {L : Catalogue S T} {ρ : GK K →* Point d ν}
    (B : Primes.Ground L p ρ)
include B in
theorem dyadic_image [CharZero K] (C : Chebotarev K) (hp : p = 2) :
    ∃ n ≥ 2, ∀ x : ℤ_[p]ˣ, x ∈ (cmGroup ρ).map (epsilon K p) ↔
      (p : ℤ_[p]) ^ n ∣ x.val - 1 := by
  haveI := compact_galois (K:=K)
  let δ := d.δ.comp (tag ρ)
  let e := epsilon K p
  let u := coordinates δ e (B.real L.real.arch) ((L.real.lift L.real.arch).cyclo p)
  have hd : δ (arch L) = -1 := B.real L.real.arch
  have he : (e (arch L)).val = -1 := (L.real.lift L.real.arch).cyclo p
  have hδ : IsLocallyConstant δ := B.lc.comp (fun w ↦ d.δ w.tag)
  have hu : Continuous u :=
    (quotient_continuous δ e hd he hδ (epsilon_continuous K)).comp
      (QuotientGroup.isQuotientMap_mk _).continuous
  have ha : Continuous (adjusted δ e) :=
    continuous_subtype_val.comp (continuous_fst.comp hu)
  obtain ⟨z,_,hz,_⟩ := C.at_element (1 : GK K →* ULift.{u} Unit) (IsLocallyConstant.const _)
    1 Set.finite_empty (Set.finite_singleton p)
  have h₀ : adjusted δ e z.φ ≠ 1 := by
    intro hx
    have h₁ : Primes.cyclotomic K p z.φ * (δ z.φ : ℤ_[p]) = 1 := congrArg Units.val hx
    have h₂ : (Primes.norm z.v : ℤ_[p])^2 = 1 := by
      rw [← frobenius_law K p z hz]
      have hs := congrArg (fun x : ℤ_[p] ↦ x^2) h₁
      rcases CompactSupport.sign_cases δ z.φ with h|h <;> simpa only [h,Int.cast_neg,Int.cast_one,mul_pow,neg_one_sq,one_pow,mul_one] using hs
    have eq : Primes.norm z.v ^ 2 = 1 := by exact_mod_cast h₂
    exact norm_ne_one _ ((pow_eq_one_iff (by decide : 2 ≠ 0)).mp eq)
  have h₂ : ∀ g, (p : ℤ_[p]) ^ 2 ∣ (adjusted δ e g).val - 1 := by
    intro g
    have ht := B.two hp g
    rw [CompactSupport.sign_apply] at ht
    exact ht
  obtain ⟨n,hn,ht⟩ := principal_image _ ha ⟨_,h₀⟩ h₂
  refine ⟨n,hn,fun x ↦ ?_⟩
  rw [← ht]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,on_kernel δ e hg⟩
  rintro ⟨g,rfl⟩
  exact adjusted_mem δ e hd he g
end BUFM.PositiveBG.SignedCyclotomic

end
end


-- Positive.TheFullCyclotomicImageOverTheFinalCMField
section





/-! # Preservation of the full cyclotomic image and its identification from the rational base -/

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

omit [NumberField M] [NumberField L] in
theorem retained_cyclotomy :
    (cmGroup (Y.result e.base)).map (epsilon A p) = (epsilon N p).range := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  let G := Y.positive_field e.base
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let g := G.atCM.symm ⟨x,hx⟩
    refine ⟨Z.emb g,?_⟩
    rw [Z.cyclotomic,← V'.cyclotomic]
    exact congrArg (epsilon A p) (G.inverse ⟨x,hx⟩)
  rintro ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := preserves_character (Y:=Z) C e.disjoint.1 x
  exact ⟨(G.atCM g).val,(G.atCM g).prop,(V'.cyclotomic p g).trans (Units.ext hg)⟩

omit [NumberField M] [NumberField L] in
theorem full_when_preserved (hF : Function.Surjective (epsilon F p))
    (hN : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x) :
    (cmGroup (Y.result e.base)).map (epsilon A p) = ⊤ := by
  rw [e.retained_cyclotomy]
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := hF z
  exact hN x
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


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

omit [NumberField M] [NumberField L] in
theorem full_from_rational (hf : Module.finrank ℚ F = 1)
    (hN : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x) :
    (cmGroup (Y.result e.base)).map (epsilon A p) = ⊤ := by
  apply e.full_when_preserved _ hN
  intro z
  obtain ⟨v,hv,_⟩ := FieldView.place_over F p
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨x,_,hx⟩ := Primes.Rational.rational_inertia F hf p v hv w hw z
  exact ⟨x,hx⟩
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end
