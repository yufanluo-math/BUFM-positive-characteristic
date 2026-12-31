import CoreBatch10255
import CoreBatch10326
import CoreBatch10323
import CoreBatch10316
import CoreBatch10281
import CoreBatch10282
import CoreBatch00295
import CoreBatch10285
import CoreBatch10321
import CoreBatch00345


-- Positive.TateOnCM
section




/-! # Identifying the original tame character on the CM subgroup -/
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


open AtCoefficient SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}

abbrev downTo (g : cmGroup (result Y e.base)) :=
  Z.emb ((Y.positive_field e.base).atCM.symm g)

abbrev finiteMultiplier (g : cmGroup (result Y e.base)) :=
  tameCharacter s.f (Y.common e.base) ((result Y e.base) g.val).tag

omit [Fintype T] [NumberField M] [NumberField L] [NumberField N] [NumberField K]
    [Algebra M K] [IsScalarTower M N K] in
theorem multiplier (g : cmGroup (result Y e.base)) :
    seedFactor s.f η s.j (e.downTo g) = e.finiteMultiplier g := by
  have a₀ : SourceEmbedding e.base Z s.j s.σ := ⟨s.faithful,s.action,e.agrees⟩
  exact a₀.multiplier Y (θ := seedFactor s.f η s.j) (f := s.f)
    (lift_tame s.f (reducedFactor η s.j)).choose_spec.1
    (fun y ↦ (tameCharacter.scalar s.f (reducedFactor η s.j) y).symm) g

omit [Fintype T] [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
theorem cyclotomic (g : cmGroup (result Y e.base)) :
    epsilon N p (e.downTo g) = epsilon A p g.val := by
  rw [downTo,Z.cyclotomic,← V'.cyclotomic,PositiveField.inverse]

omit [Fintype T] [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] [NumberField N] [NumberField K] in
theorem power_on_cm (h : Y.Standard) (hp : p ≠ 2) (κ : ℤ_[p] →+* s.R.D)
    (g : cmGroup (result Y e.base)) :
    e.finiteMultiplier g = Tate.finitePart A κ (Fintype.card (Rows (D.JAny × Fin n) O)) g.val := by
  rw [← e.multiplier]
  have hh := h.1 hp
  have hm (x : GK K) : D.j (s.j (Z.emb x)) = ((W₀.tower R).tower V').emb x := e.agrees x
  have hv := compare_cyclic κ s.f (Fintype.card (Rows (D.JAny × Fin n) O)) (W₀.tower R) g.val
  have hx : D.j (s.j (e.downTo g)) = (W₀.tower R).emb g.val := by
    rw [downTo,hm,← FieldView.tower_emb,PositiveField.inverse]
  have hr : η (s.j (e.downTo g)) =
      oddChar p (Fintype.card (Rows (D.JAny × Fin n) O)) U.D.D (W₀.tower R).emb g.val := by
    refine (congrArg (fun z : D.A →* U.D.Dˣ ↦ z (s.j (e.downTo g))) hh).trans ?_
    exact congrArg (fun x ↦ oddChar p (Fintype.card (Rows (D.JAny × Fin n) O))
      U.D.D (MonoidHom.id (GK F)) x) hx
  exact Tate.tame_power_at (f := s.f) (j' := s.j) (η := η) (e.downTo g) g.val (by rw [hr,hv])

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CompatibleTwist
section


/-! # A single centring character on the final real field -/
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


open AtCoefficient SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}

variable {r : Centered A₀ b₁} {χ : GK A →* s.R.Dˣ}

omit [Fintype T] [NumberField M] [Algebra M K] [IsScalarTower M N K] in
theorem compatible (h : Y.Standard) (r : Centered A₀ b₁) :
    ∃ χ : GK A →* s.R.Dˣ,
      Tate.Normalization b₁.ring (result Y e.base) (tameCharacter s.f (Y.common e.base)) χ ∧
        ∀ g : cmGroup (result Y e.base), χ g.val = r.ξ (e.downTo g) := by
  refine Tate.transfer r.central e.downTo e.cyclotomic e.multiplier
    (fun hp g ↦ e.power_on_cm h hp b₁.ring g) ?_
  intro hp g
  refine (e.multiplier g).symm.trans ?_
  have hm : seedFactor s.f η s.j = 1 :=
    (congrArg (fun z ↦ seedFactor s.f z s.j) (h.2 hp)).trans (seedFactor.trivial _ _)
  rw [hm]
  rfl

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredAtCM
section


/-! # The initial matrices after undoing the common twist -/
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


open AtCoefficient SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {χ : GK A →* s.R.Dˣ}

omit [NumberField M] in
theorem centeredAt {E' : Type u} [Field E'] [Algebra s.R.D E']
    (f : w.FramesAt b₁.ring) (hc : CharacterBounds N p b)
    (h : ∀ g : cmGroup (result Y e.base), χ g.val = r.ξ (e.downTo g))
    (g : cmGroup (result Y e.base)) :
    (Tate.pass E' χ g.val).inv •
      (algebraMap s.R.D E').mapMatrix ((w.atSystem E f hc).t g.val).mat.val =
    (algebraMap s.R.D E').mapMatrix ((Dwork.Correction.twist s.r r.ξ⁻¹) (e.downTo g)).val := by
  have he : ((w.atSystem E f hc).t g.val).mat = s.r (e.downTo g) :=
    ((w.atFrames E f).choice hc).matching.pos g
  rw [he,Tate.pass,MonoidHom.comp_apply,h]
  ext i j
  change algebraMap s.R.D E' (r.ξ (e.downTo g)).inv *
    algebraMap s.R.D E' ((s.r (e.downTo g)).val i j) =
      algebraMap s.R.D E' ((r.ξ (e.downTo g)).inv * (s.r (e.downTo g)).val i j)
  rw [map_mul]

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CleanInitial
section



/-! # The untwisted matrix and the unramified comparison outside the exact support -/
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


open AtCoefficient SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}

open Primes.Marking.Ambient.Projection
open DescentPrime SinglePlace.WeilSpectrum
variable {r : Centered A₀ b₁} {χ : GK A →* s.R.Dˣ}
    {i : ℕ} {U₀ : OpenNormalSubgroup (GK L)} {H₀ : OpenNormalSubgroup (GK N)}
    {T₀ : WeilInertia N (Fintype.card (Rows (D.JAny × Fin n) O))}
set_option maxHeartbeats 7200000

abbrev linearAt (r : Centered A₀ b₁) (Z : FieldView N K) :=
  fun x : GK K ↦ ((Dwork.Correction.twist s.r r.ξ⁻¹) (Z.emb x)).val

abbrev onSubgroup (r : Centered A₀ b₁) :=
  SplitComponents.atSubgroup (Y.positive_field e.base) (linearAt r Z)

omit [Fintype T] [NumberField M] [Algebra M K] [IsScalarTower M N K]
    [NumberField N] [NumberField L] [Algebra L A] [Algebra F A] [IsScalarTower F L A] in
theorem covers : ContainsP (atField A a.d) p := by
  intro v hv
  rw [in_active a.finitely,(not_iff_not.mp below_ne).mpr hv]
  exact a.contains

omit [Fintype T] [NumberField M] [Algebra M K] [IsScalarTower M N K] in
theorem outside (hn : Tate.Normalization b₁.ring (result Y e.base)
      (tameCharacter s.f (Y.common e.base)) χ)
    (he : ∀ g : cmGroup (result Y e.base), χ g.val = r.ξ (e.downTo g)) :
    ∀ v ∉ atField A a.d, SplitComponents.InertiaTrivial V' (linearAt r Z) v := by
  intro v hv m hm x hx
  let g := (Y.positive_field e.base).atCM x
  have hu := e.good v hv m hm g hx
  have hv' : Primes.below v ≠ p := below_ne.mpr fun h ↦ hv (covers v h)
  have hi : χ g.val = 1 := (hn.outside hv').2 m hm g.val hx
  rw [he] at hi
  have hd : e.downTo g = Z.emb x := congrArg Z.emb
    ((Y.positive_field e.base).atCM.symm_apply_apply x)
  change s.r (e.downTo g) = 1 at hu
  rw [hd] at hi hu
  change (r.ξ (Z.emb x)).inv • (s.r (Z.emb x)).val = 1
  rw [hi,hu]
  exact one_smul s.R.D (1 : Matrix _ _ s.R.D)

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.RegularFermatGrading
section




/-! # Distinctness of the labelled Hodge--Tate weights at every embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

open Primes Dwork.Hecke Dwork.Matching Dwork.Fermat SinglePlace AtCoefficient
variable {K E J : Type u} [Field K] [NumberField K] [Field E] [CharZero E]
    [Fintype J] [LinearOrder J] {p : ℕ} [Fact p.Prime] {i : ℤ_[p] →+* E}
    {r : GK K →* GL J E} {D : Dwork.Numbers} {e : J ≃ Dwork.Index D.r}
    {ζ : K} {ξ : E}

theorem regular (hz : IsPrimitiveRoot ζ D.m) (hx : IsPrimitiveRoot ξ D.m)
    (h : KatzGrading i r e ζ ξ) : Regular i r := by
  obtain ⟨u,hu⟩ := embedding_filtration hz hx
  refine ⟨fermatWeights e u,h.converted u hu,fun φ ↦ ?_⟩
  obtain ⟨a,he⟩ := full_interval (u φ) (sum_labels e) (admissible D e).injective D.odd
  intro x y hxy
  change hodgeAt (u φ) (labels D e) x = hodgeAt (u φ) (labels D e) y at hxy
  rw [he,he,add_right_inj] at hxy
  exact a.injective (Fin.ext (Int.ofNat_injective hxy))

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.RegularCrystalOnCharacter
section



/-! # The regular crystalline condition for the selected character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open Bundle Hodge Ordinary
variable {ζ : K} (J : Path δ pr Q')
    (C : CompletionData (T.scalars.comp T.κ))
    (τ : AlgebraicClosure K →+* Closure T.V.D)

open Crystalline
variable (B : Rings.{u}) (A : Automorphy.{u})

def allCrystalline (J : Path δ pr Q') (B : Rings.{u}) : Prop :=
  AllPlaces B T.κ (fun g ↦ T.s (J.inside g))

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem restrict_crystalline (hb : T.allCrystalline J B) :
    AllPlaces B T.κ (fun g ↦ (((T.lattice h).fibre J) g).val) := by
  intro v w hw
  refine (B.atPlace T.κ v w hw).on_summand (hb v w hw) (T.basisOn h) _ ?_ ?_
  · intro g
    have he := (T.summands h).plus (J.inside g.val)
    rw [if_pos (J.positive g.val)] at he
    exact he
  intro g
  exact (T.summands h).full_action_on_columns (T.basisOn h) _ (J.positive g.val)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem regular_crystal (hz : IsPrimitiveRoot ζ D.m) (ht : T.HodgeComparison J ζ)
    (hb : T.allCrystalline J B) :
    letI := matrixOrder ι
    (theory B A).regularCrystal T.κ (base T.V) ((T.lattice h).fibre J) := by
  letI := matrixOrder ι
  have hf : Function.Injective T.scalars :=
    (base T.V).injective.comp (IsFractionRing.injective _ _)
  have hr : IsPrimitiveRoot T.root.val D.m :=
    (IsPrimitiveRoot.coe_units_iff.mpr T.primitive).map_of_injective hf
  exact ⟨T.restrict_crystalline h J B hb,Crystalline.regular hz hr (T.labelled h J hz ht)⟩

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FullCrystallinePoints
section



/-! # Full crystalline comparison on all arithmetic sections -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient Crystalline
variable {B : Rings.{u}}
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def PeriodPoints (B : Rings.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    (h : (D.m : k) ≠ 0) (h₁ : (D.m : k₁) ≠ 0)
    (C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1), (∀ v : Place H, Primes.below v = ℓ → Small v t 1) →
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      let A := R.lattice h₁
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        FermatReductions ℓ e (A.extended J) ∧ R.allCrystalline J B ∧
        Boundary C.E ℓ (algebraMap H K t) (A.extended J)

omit [NumberField N] in
theorem PeriodPoints.graded (A : Automorphy.{u}) (a : PeriodPoints B hn P e hz T R h h₁ C) :
    GradedPoints (theory B A) hn P e hz T R h h₁ C := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht hm
  obtain ⟨a₁,a₂,b,c,r,f⟩ := a w z Q' hr hd hs t ht hm
  exact ⟨a₁,a₂,b,c,R.regular_crystal h₁ _ B A (hz.map_of_injective (algebraMap N K).injective) b r,f⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FullSpecialFibre
section





/-! # The special-fibre inputs apply independently at every prime of good reduction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open Bundle Hodge Ordinary
variable {ζ : K} (J : Path δ pr Q')
    (C : CompletionData (T.scalars.comp T.κ))
    (τ : AlgebraicClosure K →+* Closure T.V.D)

open Crystalline Specialization GoodPencil

local instance fibreResidue (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val

/-- Full crystalline comparison for any smooth integral model. The
filtered comparison with Fermat lines is needed only when the parameter
reduces to zero. -/
def specialAt (J : Path δ pr Q') (B : Rings.{u}) (h : (D.m : k) ≠ 0) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    letI := matrixOrder ι
    (B.atPlace T.κ v w hw).trivializes (fun g ↦ T.s (J.inside g.val)) ∧
      (r.geometric = 0 → Nonempty (SpecialComparison p e
        (((T.lattice h).extended J).comp (decomp w).subtype)))

omit [NumberField L] [Algebra L H] in
theorem from_common (B : Rings.{u}) {t : H} (hd : D.m ∣ p-1)
    (ht : ∀ v : Place H, Primes.below v = p → Small v t 1)
    (hs : T.specialAt J B h (algebraMap H K t)) :
    letI := matrixOrder ι
    FermatReductions p e ((T.lattice h).extended J) ∧ T.allCrystalline J B := by
  letI := matrixOrder ι
  have hv (v : atPrime K p) (w : RootIdeal K) (hw : Above w v.val) :
      Nonempty (FermatReduction p e (((T.lattice h).extended J).comp (decomp w).subtype)) ∧
      (B.atPlace T.κ v w hw).trivializes (fun g ↦ T.s (J.inside g.val)) := by
    obtain ⟨r,hr⟩ := common_fibre ht hd v
    obtain ⟨hB,hC⟩ := hs v r w hw
    obtain ⟨C⟩ := hC hr
    exact ⟨⟨C.normalized⟩,hB⟩
  exact ⟨fun v w hw ↦ (hv v w hw).1,fun v w hw ↦ (hv v w hw).2⟩

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.AllSmoothSections
section



/-! # Local comparison from good reduction on arbitrary smooth sections -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient Crystalline
variable {B : Rings.{u}}
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def SmoothSections (B : Rings.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    (h : (D.m : k) ≠ 0) (h₁ : (D.m : k₁) ≠ 0)
    (C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      let A := R.lattice h₁
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        R.specialAt J B h₁ (algebraMap H K t) ∧
        Boundary C.E ℓ (algebraMap H K t) (A.extended J)

omit [NumberField N] in
theorem SmoothSections.periods (hd : D.m ∣ ℓ-1) (a : SmoothSections B hn P e hz T R h h₁ C) :
    PeriodPoints B hn P e hz T R h h₁ C := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hK hs t ht hm
  obtain ⟨a₁,a₂,b,c,f⟩ := a w z Q' hr hK hs t ht
  obtain ⟨hC,hR⟩ := R.from_common h₁ _ B hd hm c
  exact ⟨a₁,a₂,b,hC,hR,f⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicPeriodSystems
section



/-! # Cohomological assumptions independent of the automorphy predicate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive PeriodActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (T : PencilSystem Q d hz e P A 2 (unit_at_two D k))
    (R : PencilSystem Q d hz e P A ℓ (unit_at_auxiliary (k := k₁) hd))
    (points : PeriodPoints B hn P e hz T.middle R.middle (unit_at_two D k) (unit_at_auxiliary hd)
      (punctures T.mon R.mon (unit_at_two D k) (unit_at_auxiliary hd)))

def PeriodFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        PeriodActions B Q hn d hz e k ℓ hd k₁

theorem PeriodActions.graded (U₀ : Automorphy.{u}) (h : PeriodActions B Q hn d hz e k ℓ hd k₁) :
    GradedActions (theory B U₀) Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A T R points =>
    exact .sheaves pr cont P classify A T R (PeriodPoints.graded (hz := hz) U₀ points)

theorem PeriodFamilies.graded (U₀ : Automorphy.{u}) (h : PeriodFamilies B) : GradedFamilies (theory B U₀) := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).graded U₀⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicSmoothSystems
section



/-! # Arithmetic consequences of comparison on all smooth sections -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive SmoothActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (T : PencilSystem Q d hz e P A 2 (unit_at_two D k))
    (R : PencilSystem Q d hz e P A ℓ (unit_at_auxiliary (k := k₁) hd))
    (points : SmoothSections B hn P e hz T.middle R.middle (unit_at_two D k) (unit_at_auxiliary hd)
      (punctures T.mon R.mon (unit_at_two D k) (unit_at_auxiliary hd)))

def SmoothFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        SmoothActions B Q hn d hz e k ℓ hd k₁

theorem SmoothActions.periods (h : SmoothActions B Q hn d hz e k ℓ hd k₁) :
    PeriodActions B Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A T R points =>
    exact .sheaves pr cont P classify A T R (SmoothSections.periods (hz := hz) hd points)

theorem SmoothFamilies.periods (h : SmoothFamilies B) : PeriodFamilies B := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).periods⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FibreFrameAfterComparison
section




/-! # Projector image and action in the common coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
open Fermat Coefficient OrderedFlag Integral Integral.Diagonal
open scoped Classical
variable {e : ι ≃ Index D.r} {A : Generators pr} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000
namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)
    (J : Path δ pr Q')
open Crystalline Specialization GoodPencil

abbrev inject : Function.Injective T.scalars :=
  (base T.V).injective.comp (IsFractionRing.injective _ _)

abbrev symmetryAt := overField T.integralAction T.scalars T.inject T.primitive

def overClosure : Integral.Frame (CommonFibre.etalePart (e := e) T.symmetryAt) ι where
  U := (T.basisOn h).U.map T.scalars
  L := (T.basisOn h).L.map T.scalars
  ul := by
    have hp : CommonFibre.etalePart (e := e) T.symmetryAt =
        T.scalars.mapMatrix (T.summands h).P :=
      projector_field T.primitive T.scalars T.inject (T.order_unit h).val_inv_mul
    rw [← Matrix.map_mul,(T.basisOn h).ul,hp,RingHom.mapMatrix_apply]
  lu := by rw [← Matrix.map_mul,(T.basisOn h).lu];exact T.scalars.mapMatrix.map_one

omit [NumberField H] [NumberField L] [NumberField K] [Algebra L H] in
theorem action_in_closure (g : GK K) :
    letI := matrixOrder ι
    T.scalars.mapMatrix (T.s (J.inside g)) * (T.overClosure h).U =
      (T.overClosure h).U * (show Matrix ι ι (Closure T.V.D) from (((T.lattice h).extended J) g).val) := by
  letI := matrixOrder ι
  let M : Matrix ι ι T.V.D := ((T.lattice h).fibre J g).val
  have he : T.s (J.inside g) * (T.basisOn h).U = (T.basisOn h).U * M :=
    (T.summands h).full_action_on_columns _ _ (J.positive g)
  change (T.s (J.inside g)).map T.scalars * (T.basisOn h).U.map T.scalars =
    (T.basisOn h).U.map T.scalars * M.map T.scalars
  rw [← Matrix.map_mul,he,Matrix.map_mul]

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end
