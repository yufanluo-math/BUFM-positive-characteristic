import KMExtract


-- KMValued
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

def Valued (D : P.Valuation) (g : GL (Ix.{u} n) P.F) (α : Ix.{u} n → ℤ) :=
  ∃ (u : GL (Ix.{u} n) P.F) (t : Ix.{u} n → P.Fˣ) (k : P.hyp (Ix.{u} n)),
    UnitUpper u ∧ g = u * P.fullTorus _ t * k.val ∧ ∀ i, D.order (t i) = α i

theorem valued_exists (D : P.Valuation) (g : GL (Ix.{u} n) P.F) : ∃ α, Valued D g α := by
  obtain ⟨b,k,rfl⟩ := iwasawa D _ g
  obtain ⟨u,t,hb,hd,e⟩ := unipotent_split b
  exact ⟨_,u,t,k,⟨hb,hd⟩,congrArg (· * k.val) e,fun _ ↦ rfl⟩

theorem Valued.le (ha : Valued D g α) (hb : Valued D g β) : α ≤ β := by
  obtain ⟨u,s,k,hu,e,h⟩ := ha
  obtain ⟨v,t,r,hv,d,f⟩ := hb
  have he : (P.fullTorus _ s)⁻¹ * (u⁻¹*v) * P.fullTorus _ t = k.val * r.val⁻¹ := by
    have hr : v*P.fullTorus _ t = u*P.fullTorus _ s*k.val*r.val⁻¹ := by
      rw [←e,d,mul_inv_cancel_right]
    rw [mul_assoc,mul_assoc u⁻¹,hr]
    simp only [mul_assoc,inv_mul_cancel_left]
  have hi := (hyp_iff.mp ((P.hyp _).mul_mem k.property ((P.hyp _).inv_mem r.property))).1
  intro i
  have ht := hi i i
  rw [←he,←map_inv,Units.val_mul,Units.val_mul,Panel.Place.torus_matrix,
      Panel.Place.torus_matrix,mul_diagonal,diagonal_mul,(hu.inv.mul hv).diagonal,mul_one,
      Pi.inv_apply,←Units.val_mul,D.integral_iff,D.mul,D.inverse,h,f] at ht
  change α i ≤ β i;omega

theorem Valued.unique (ha : Valued D g α) (hb : Valued D g β) : α = β :=
  le_antisymm (ha.le hb) (hb.le ha)

theorem Valued.lower {u : GL (Ix.{u} n) P.F} (ha : Valued D g α) (hu : UnitUpper u) :
    Valued D (u*g) α := by
  obtain ⟨v,t,k,hv,rfl,h⟩ := ha
  exact ⟨u*v,t,k,hu.mul hv,by simp only [mul_assoc],h⟩

theorem Valued.right {k : GL (Ix.{u} n) P.F} (ha : Valued D g α) (hk : k ∈ P.hyp _) :
    Valued D (g*k) α := by
  obtain ⟨v,t,r,hv,rfl,h⟩ := ha
  exact ⟨v,t,r*⟨k,hk⟩,hv,mul_assoc (v * P.fullTorus _ t) r.val k,h⟩

theorem valued_hyp (D : P.Valuation) (h : g ∈ P.hyp _) : Valued D g 0 :=
  ⟨1,1,⟨g,h⟩,UnitUpper.one,by rw [map_one,one_mul,one_mul],fun _ ↦ D.toDiscrete.one⟩

theorem valued_tor (D : P.Valuation) (l : Grid (Ix.{u} n)) :
    Valued D (tor P l) (fun i ↦ (l i : ℤ)) :=
  ⟨1,_,1,UnitUpper.one,by rw [one_mul,Subgroup.coe_one,mul_one];rfl,fun _ ↦ ord_power _ _⟩

theorem Valued.normal (h : Valued D g α) (l : Grid (Ix.{u} n))
    (hl : ∀ i, α i = (l i : ℤ)) :
    ∃ (u : GL (Ix.{u} n) P.F) (k : P.hyp (Ix.{u} n)), UnitUpper u ∧ g = u * tor P l * k.val := by
  obtain ⟨u,t,k,hu,rfl,he⟩ := h
  let s := fun i ↦ P.uniformizer ^ l i
  let c := s⁻¹ * t
  have hc : P.fullTorus _ c ∈ P.hyp _ := by
    apply tor_hyp D
    intro i
    simp only [c,s,Pi.mul_apply,Pi.inv_apply,D.mul,D.inverse,ord_power,he,hl,neg_add_cancel]
  refine ⟨u,⟨_,hc⟩*k,hu,?_⟩
  change _ = u * P.fullTorus _ s * (P.fullTorus _ (s⁻¹*t)*k.val)
  conv_rhs => rw [←mul_assoc,mul_assoc u,←map_mul,mul_inv_cancel_left]

theorem Valued.last_nonneg (h : Valued D g α) (p : Ix.{u} n)
    (hg : ∀ i, g.val p i ∈ P.O) : 0 ≤ α p := by
  obtain ⟨u,t,k,hu,e,he⟩ := h
  have hi : (g * k.val⁻¹).val p p ∈ P.O := by
    rw [Units.val_mul,Matrix.mul_apply]
    exact P.O.sum_mem fun i _ ↦ P.O.mul_mem (hg i) ((hyp_iff.mp k.property).2 _ _)
  rw [e,mul_inv_cancel_right,Units.val_mul,Panel.Place.torus_matrix,mul_diagonal,
    hu.diagonal,one_mul,D.integral_iff,he] at hi
  exact hi

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

lemma dominant {L : Functional X} {x : X.V} (h : Primitive X v L) (hx : PrimeEval.Fixed X v x)
    {g : LocalGL n v} (hg : Valued (panelVal v) g α) (hn : source X v L x g ≠ 0) :
    Antitone α := by
  obtain ⟨u,c,l,k,hb,hd,rfl⟩ := orbit_split (panelVal v) g
  have hh : UnitUpper u := ⟨hb,hd⟩
  have ha : Antitone l := by
    apply (h.raw hx).active
    intro he
    apply hn
    have hz : L ((functions X).localAt v (tor (panel v) l) x) = 0 :=
      complexLift.{u}.symm.injective (he.trans (map_zero _).symm)
    obtain ⟨om,hω⟩ := ClassicalSpace.central X
    obtain ⟨ψ,_,_,hp⟩ := h.law
    have hχ : (functions X).Scalar (hω.split X.discrete).fin :=
      (hω.finite X.discrete).at_place
    simp only [source,evaluate,map_mul,Module.End.mul_apply,hx k]
    rw [hp u hh,hχ v c,map_smul,hz,smul_zero,map_zero,mul_zero]
  have he : scalarElement (Ix.{u} n) (panel v).F c = (panel v).fullTorus _ (fun _ ↦ c) :=
    Units.ext (by rw [Panel.Place.torus_matrix];rfl)
  have e : α = fun i ↦ (panelVal v).order c + (l i : ℤ) := by
    apply hg.unique
    rw [he,tor,←mul_assoc _ _ k.val,←map_mul,←mul_assoc]
    exact ⟨u,_,k,hh,rfl,by intro i;rw [Pi.mul_apply,(panelVal v).mul,ord_power]⟩
  rw [e]
  exact fun i j hij ↦ add_le_add_left (Int.ofNat_le.mpr (ha hij)) _

variable {S : Set (Place K)} {a b : Ambient K n}

lemma wh_dominant (A : Seed X S) (ha : Tuned S a) (v : Good S)
    (h : Valued (panelVal v.val) (entry v.val n b) α) (hne : wh A.vector (a*b) ≠ 0) :
    Antitone α := by
  apply dominant (part_primitive X ha v b) (A.fixed v) h
  rw [source,atPoint_apply,wh_slot,mul_assoc,part_eq]
  exact hne
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

variable {S : Set (Place K)} {a b : Ambient K n}

lemma integral_often (b : Ambient K n) : ∀ᶠ v : Place K in cofinite, IntegralAt v b := by
  have H (c : Ambient K n) : ∀ᶠ v : Place K in cofinite,
      ∀ i j, (entry v n c).val i j ∈ (panel v).O :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      almost ((Periodic.split K n c).2.val i j)
  filter_upwards [H b,H b⁻¹] with v h h'
  rw [map_inv] at h'
  exact hyp_iff.mpr ⟨h,h'⟩

def Sector (l : Exponents S n) : Set (Ambient K n) :=
  {g | ∀ v : Good S, Valued (panelVal v.val) (entry v.val n g)
    (fun i ↦ ((l v).val i.down : ℤ))}

lemma sector_disjoint (S : Set (Place K)) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (@Sector K _ _ n S)) := by
  intro l m h
  apply Set.disjoint_left.mpr
  intro g hl hm
  apply h
  ext v i
  exact Int.ofNat_injective (congrFun ((hl v).unique (hm v)) ⟨i⟩)

def Road (S : Set (Place K)) (p : Ix.{u} n) (g : Ambient K n) :=
  ∀ v : Good S, ∀ i, (entry v.val n g).val p i ∈ (panel v.val).O

lemma road_wh (A : Seed X S) (ha : Tuned S a)
    {p : Ix.{u} n} (hp : ∀ i, i ≤ p) (hb : Road S p b)
    (hne : wh A.vector (a*b) ≠ 0) : ∃ l : Exponents S n, b ∈ Sector l := by
  choose r hr using fun v : Good S ↦ valued_exists (panelVal v.val) (entry v.val n b)
  have hi (v : Good S) := wh_dominant A ha v (hr v) hne
  have hn (v : Good S) (i : Ix.{u} n) : 0 ≤ r v i :=
    ((hr v).last_nonneg p (hb v)).trans (hi v (hp i))
  let f : Good S → Shape n := fun v ↦ ⟨fun i ↦ (r v ⟨i⟩).toNat,
    fun i j hij ↦ Int.toNat_le_toNat (hi v (show (⟨i⟩ : Ix.{u} n) ≤ ⟨j⟩ from hij))⟩
  have hf : (Function.support f).Finite := by
    apply ((eventually_cofinite.mp (integral_often b)).preimage
      (f:=fun v : Good S ↦ v.val) Subtype.val_injective.injOn).subset
    intro v hv
    change ¬IntegralAt v.val b
    intro h
    have he := (hr v).unique (valued_hyp _ h)
    apply hv
    ext i
    change (r v ⟨i⟩).toNat = _
    rw [he];rfl
  refine ⟨Finsupp.ofSupportFinite f hf,fun v ↦ ?_⟩
  have ht : (fun i : Ix.{u} n ↦ ((f v).val i.down : ℤ)) = r v :=
    funext fun i ↦ Int.toNat_of_nonneg (hn v i)
  exact ht.symm ▸ hr v
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMOrbitSector
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

variable {S : Set (Place K)} {a b : Ambient K n} {l : Exponents S n}

lemma integral_nhds (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∀ᶠ g : Ambient K n in 𝓝 1, ∀ v : Place K, IntegralAt v g := by
  let f : Ambient K n → FiniteGL K n := fun g ↦ (Periodic.split K n g).2
  have h : Continuous f := (Periodic.split K n).continuous.snd
  have ha : f 1 ∈ FiniteLevel.Basics K n := by
    rw [show f 1 = 1 by simp [f]]
    exact Subgroup.one_mem _
  filter_upwards [(basic_open K n).preimage h |>.mem_nhds ha] with g hg v
  exact Subgroup.mem_iInf.mp hg v

lemma standard_at_one (S : Set (Place K)) (n : ℕ) :
    ∀ᶠ g : Ambient K n in 𝓝 1, Standard S g :=
  (integral_nhds K n).mono fun _ h v ↦ h v.val

lemma Standard.open_set (S : Set (Place K)) (n : ℕ) :
    IsOpen {g : Ambient K n | Standard S g} := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have he : Tendsto (fun x ↦ g⁻¹*x) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id : Continuous fun x ↦ g⁻¹*x).tendsto g
  filter_upwards [he.eventually (standard_at_one S n)] with x hx
  simpa only [mul_inv_cancel_left] using Standard.mul hg hx

lemma upper_entry {g : Ambient K n} (h : UnitUpper g) (v : Place K) : UnitUpper (entry v n g) :=
  h.map ((atPlace v).comp (RingHom.snd _ _))

lemma sector_left (hb : b ∈ Sector l) (ha : UnitUpper a) : a*b ∈ Sector l := by
  intro v
  rw [map_mul]
  exact (hb v).lower (upper_entry ha _)

lemma sector_right (hb : b ∈ Sector l) (ha : Standard S a) : b*a ∈ Sector l := by
  intro v
  rw [map_mul]
  exact (hb v).right (ha v)

lemma sector_open (l : Exponents S n) : IsOpen (Sector l) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have he : Tendsto (fun x ↦ g⁻¹*x) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id : Continuous fun x ↦ g⁻¹*x).tendsto g
  filter_upwards [he.eventually (standard_at_one S n)] with x hx
  simpa only [mul_inv_cancel_left] using sector_right hg hx

lemma entry_diag (l : Exponents S n) (v : Good S) :
    entry v.val n (diag n l) = tor (panel v.val) (Minuscule.up (l v).val) := by
  have h : (pad (l v).val : Grid (Fin n)) = (l v).val := by
    funext i;simp [pad,i.isLt]
  rw [diag_here,h];rfl

lemma diag_sector (l : Exponents S n) : diag n l ∈ Sector l := by
  intro v
  rw [entry_diag]
  exact valued_tor _ _
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

variable {S : Set (Place K)} {a b : Ambient K n} {l : Exponents S n}

lemma assemble_upper (n : ℕ) (f : ∀ v : Good S, LocalGL n v.val) (s : Finset (Good S))
    (h : ∀ v ∉ s, f v = 1) (hu : ∀ v, UnitUpper (f v)) :
    ∃ a : Ambient K n, UnitUpper a ∧ ∀ v : Good S, entry v.val n a = f v := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨1,UnitUpper.one,fun v ↦ by rw [map_one,h v (by simp)]⟩
  | @insert v s hv ih =>
    let f' := fun w : Good S ↦ if w = v then (1:LocalGL n w.val) else f w
    have he (w : Good S) (hw : w ∉ s) : f' w = 1 := by
      unfold f';split
      · rfl
      next e => exact h w (by simp [hw,e])
    obtain ⟨r,hr,e⟩ := ih f' he (fun w ↦ by unfold f';split; exact UnitUpper.one; exact hu w)
    refine ⟨placeIn v.val n (f v)*r,(place_upper (hu v)).mul hr,fun w ↦ ?_⟩
    rw [map_mul,e];by_cases hw : w=v
    · subst w;rw [entry_here,he v hv,mul_one]
    rw [entry_away (fun e ↦ hw (Subtype.ext e)),one_mul]
    exact if_neg hw

lemma sector_local (hb : b ∈ Sector l) (v : Good S) :
    ∃ u : LocalGL n v.val, UnitUpper u ∧ (IntegralAt v.val b → u = 1) ∧
      (u * entry v.val n (diag n l))⁻¹ * entry v.val n b ∈ (panel v.val).hyp _ := by
  by_cases h : IntegralAt v.val b
  · refine ⟨1,UnitUpper.one,fun _ ↦ rfl,?_⟩
    have he := (hb v).unique (valued_hyp _ h)
    have he' : Minuscule.up.{u} (l v).val = 0 :=
      funext fun i ↦ Int.ofNat_injective (congrFun he i)
    rw [entry_diag,he',tor_zero,one_mul,inv_one,one_mul]
    exact h
  obtain ⟨u,k,hu,e⟩ := (hb v).normal (Minuscule.up (l v).val) (fun _ ↦ rfl)
  refine ⟨u,hu,fun h' ↦ (h h').elim,?_⟩
  rw [entry_diag,e,inv_mul_cancel_left]
  exact k.property

theorem sector_spec (l : Exponents S n) : b ∈ Sector l ↔
    ∃ u k : Ambient K n, UnitUpper u ∧ Standard S k ∧ b = u * (diag n l * k) := by
  constructor
  · intro hb
    choose f hf h he using sector_local hb
    let s := (eventually_cofinite.mp (integral_often b)).preimage
        (f:=fun v : Good S ↦ v.val) Subtype.val_injective.injOn
    obtain ⟨u,hu,hu'⟩ := assemble_upper n f s.toFinset
      (fun v hv ↦ h v (Classical.byContradiction fun e ↦ hv (s.mem_toFinset.mpr e))) hf
    refine ⟨u,(u * diag n l)⁻¹*b,hu,fun v ↦ ?_,by rw [←mul_assoc,mul_inv_cancel_left]⟩
    rw [IntegralAt,map_mul,map_inv,map_mul,hu']
    exact he v
  rintro ⟨u,k,hu,hk,rfl⟩
  exact sector_left (sector_right (diag_sector l) hk) hu
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMRescale
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

open Scale

def expFac (s : ℝ) := ENNReal.ofReal (Real.exp s)

lemma expFac_pos (s : ℝ) : 0 < expFac s := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma expFac_finite (s : ℝ) : expFac s ≠ ⊤ := ENNReal.ofReal_ne_top

lemma expFac_neg (s : ℝ) : expFac (-s) = (expFac s)⁻¹ := by
  rw [expFac,expFac,Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

lemma expFac_add (s t : ℝ) : expFac (s+t) = expFac s * expFac t := by
  rw [expFac,expFac,expFac,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

@[simp] lemma expFac_zero : expFac 0 = 1 := by simp [expFac]

def Rescale (p : Measure G) (a : G) (s : ℝ) : Prop :=
  ∀ f : G → ℝ≥0∞, Measurable f →
    ∫⁻ u, f (a*u) ∂p = expFac s * ∫⁻ u, f (u*a) ∂p

variable {a b : G} {s t : ℝ}

lemma Rescale.mul (ha : Rescale p a s) (hb : Rescale p b t) : Rescale p (a*b) (s+t) := by
  intro f hf
  have h := hb (fun g ↦ f (a*g)) (by fun_prop)
  have h' := ha (fun g ↦ f (g*b)) (by fun_prop)
  simp only [mul_assoc] at h h' ⊢
  rw [h,h',expFac_add,mul_assoc,mul_left_comm]

lemma Rescale.mix [SFinite p] [SFinite q] (hp : Rescale p a s) (hq : Rescale q a t) :
    Rescale (p ⋆ₘ q) a (s+t) := by
  intro f hf
  rw [mix_int (f:=fun u ↦ f (a*u)) (by fun_prop),mix_int (f:=fun u ↦ f (u*a)) (by fun_prop)]
  have he : Measurable (fun u ↦ ∫⁻ v, f (u*v) ∂q) := Measurable.lintegral_prod_right
    (by fun_prop)
  have hv := hp _ he
  simp only [mul_assoc] at hv ⊢
  rw [hv,expFac_add,mul_assoc,← lintegral_const_mul (expFac t) (by fun_prop)]
  apply congrArg
  apply lintegral_congr
  intro u
  simpa only [mul_assoc] using hq (fun v ↦ f (u*v)) (by fun_prop)

lemma Rescale.dirac [MeasurableSingletonClass G] (a : G) : Rescale (Measure.dirac 1) a 0 := by
  intro f hf;simp

lemma Rescale.one (p : Measure G) : Rescale p 1 0 := by
  intro f hf;simp

end BUFM.PositiveBG.Rankin.Stages
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

namespace Tile
variable {A : Type u} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {T : Type v} [AddCommGroup T] [Countable T] {B : Type w} [Countable B]
    {t : T →+ A} {μ : Measure A} [μ.IsAddLeftInvariant]
    {D : Set A} {s : B → A} {C : A → G} {w : A → ℝ≥0∞}

lemma Weight.rescale (hw : Weight t w)
    {f : A → ℝ≥0∞} (hf : Measurable f) (h : ∀ a x, f (t a+x) = f x)
    {L : A → A} {c : ℝ} (hL : Measurable L) (hs : μ.map L = expFac c • μ)
    (he : ∀ a x, L (t a+x) = t a+L x) :
    (∫⁻ x, w x * f (L x) ∂μ) = expFac c * ∫⁻ x, w x * f x ∂μ := by
  have hz : Weight t (w ∘ L) := by
    refine ⟨hw.meas.comp hL,fun x ↦ ?_⟩
    simp only [Function.comp_apply,he,hw.total]
  refine (hw.change (μ:=μ) hz (hf.comp hL) (by simp [he,h])).trans ?_
  simp only [Function.comp_apply]
  rw [←lintegral_map (f:=fun x ↦ w x * f x) (hw.meas.mul hf) hL,hs,lintegral_smul_measure,smul_eq_mul]

lemma Partial.rescale [SFinite μ] (h : Partial t s D C) (g : G)
    {L : A → A} {c : ℝ} (hL : Measurable L) (hs : μ.map L = expFac c • μ)
    (he : ∀ a x, L (t a+x) = t a+L x)
    (hC : ∀ x, C (L x)*g=g*C x) : Rescale (column s D C μ) g c := by
  intro f hf
  have hc := h.cm
  rw [h.integrate (f:=fun u ↦ f (u*g)) (by fun_prop),
      h.integrate (f:=fun u ↦ f (g*u)) (by fun_prop),
    ←h.weight.rescale (f:=fun x ↦ f (C x*g)) (by fun_prop) (h.periodic (fun u ↦ f (u*g))) hL hs he]
  simp only [hC]

end Tile
end BUFM.PositiveBG.Rankin.Stages
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

def scaleEntries (f : Ix.{u} n → (Adeles K)ˣ) : Row K n ≃ₜ+ Row K n where
  toFun x i := scaleUnit (f i) (x i)
  invFun x i := (scaleUnit (f i)).symm (x i)
  left_inv x := funext fun i ↦ ContinuousAddEquiv.symm_apply_apply _ _
  right_inv x := funext fun i ↦ ContinuousAddEquiv.apply_symm_apply _ _
  map_add' x y := funext fun i ↦ map_add (scaleUnit (f i)) _ _
  continuous_toFun := continuous_pi fun i ↦ (scaleUnit (f i)).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (scaleUnit (f i)).symm.continuous.comp (continuous_apply i)

lemma log_one (K : Type u) [Field K] [NumberField K] :
    logShift (scaleUnit (1 : (Adeles K)ˣ)) = 0 := by
  have h : scaleUnit (1:(Adeles K)ˣ) = ContinuousAddEquiv.refl _ :=
    ContinuousAddEquiv.ext fun y ↦ mul_one _
  rw [h,logShift_refl]

lemma log_div (x y : (Adeles K)ˣ) : logShift (scaleUnit (x*y⁻¹)) =
    logShift (scaleUnit x) - logShift (scaleUnit y) := by
  have h : scaleUnit (x*y⁻¹) = (scaleUnit x).trans (scaleUnit y).symm :=
    ContinuousAddEquiv.ext fun z ↦ (mul_assoc z x.val y.inv).symm
  rw [h,logShift_trans,logShift_symm,sub_eq_add_neg]

def rootShift (t : Ix.{u} n → (Adeles K)ˣ) (j i : Ix.{u} n) :=
  if idx i < idx j then t i * (t j)⁻¹ else 1

def columnLevel (t : Ix.{u} n → (Adeles K)ˣ) (j : Ix.{u} n) :=
  ∑ i : Ix.{u} n, if idx i < idx j then
    logShift (scaleUnit (t i)) - logShift (scaleUnit (t j)) else 0

variable (t : Ix.{u} n → (Adeles K)ˣ) (j : Ix.{u} n)

lemma rootLevel : logShift (scaleEntries (rootShift t j)) = columnLevel t j := by
  rw [coords _ (fun i ↦ scaleUnit (rootShift t j i)) (fun _ _ ↦ rfl)]
  apply Finset.sum_congr rfl
  intro i _
  unfold rootShift
  split
  · exact log_div _ _
  exact log_one _

lemma root_fixed (x : Tail K j) :
    scaleEntries (rootShift t j) (tails K j x) = tails K j x := by
  funext i
  change entire K (x.val i) * (rootShift t j i).val = entire K (x.val i)
  unfold rootShift
  split
  next hi => rw [x.property i hi,map_zero,zero_mul]
  exact mul_one _

lemma root_move {a : Ambient K n} (ha : a.val = Matrix.diagonal (fun i ↦ (t i).val))
    (x : Row K n) :
    C j (scaleEntries (rootShift t j) x) * a = a * C j x := by
  apply Units.ext;apply Matrix.ext
  intro i k
  rw [Units.val_mul,Units.val_mul,ha,mul_diagonal,diagonal_mul,C,C,col_entry,col_entry]
  simp only [and_self,add_mul,mul_add]
  congr 1
  · by_cases he : i=k <;> simp [Matrix.one_apply,he]
  split
  next h =>
    obtain ⟨hi,_,rfl⟩ := h
    change x i * (rootShift t k i).val * (t k).val = _
    rw [rootShift,if_pos hi,Units.val_mul,mul_assoc,mul_assoc,Units.inv_mul,mul_one,mul_comm]
  rw [zero_mul,mul_zero]

lemma Cell.root_rescale (F : Cell K n) {a : Ambient K n}
    (ha : a.val = Matrix.diagonal (fun i ↦ (t i).val)) :
    Rescale (F.unipotent j) a (columnLevel t j) := by
  refine (F.tile j).rescale a (L:=scaleEntries (rootShift t j)) (scaleEntries (rootShift t j)).continuous.measurable ?_
    (fun x y ↦ by rw [map_add,root_fixed]) (root_move t j ha)
  rw [stretch_general,expFac,←rootLevel,exp_shift,ENNReal.ofReal_coe_nnreal]
  rfl
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable (t : Ix.{u} n → (Adeles K)ˣ)
def unipotentLevel (m : ℕ) :=
  ∑ j, if m ≤ idx j then columnLevel t j else 0

lemma unipotentLevel_step (j : Ix.{u} n) :
    unipotentLevel t (idx j) = unipotentLevel t (idx j+1) + columnLevel t j := by
  have he (i : Ix.{u} n) : (if idx j ≤ idx i then columnLevel t i else 0) =
     (if idx j+1 ≤ idx i then columnLevel t i else 0) +
     (if i=j then columnLevel t i else 0) := by
    by_cases h : i=j
    · simp [h]
    have hn : idx i ≠ idx j := fun e ↦ h (ULift.ext _ _ (Fin.ext e))
    have hl : idx j ≤ idx i ↔ idx j+1 ≤ idx i := by omega
    simp only [hl,if_neg h,add_zero]
  simp only [unipotentLevel,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma unipotentLevel_start :
    unipotentLevel t 1 = ∑ j, columnLevel t j := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  next h =>
    have he : idx j = 0 := by omega
    simp only [columnLevel,he,Nat.not_lt_zero,if_false,Finset.sum_const_zero]

theorem Cell.Q_scale (F : Cell K n) {a : Ambient K n}
    (ha : a.val = Matrix.diagonal (fun i ↦ (t i).val)) (m : ℕ) :
    Rescale (F.Q m) a (unipotentLevel t m) := by
  by_cases hm : m < n
  · let j : Ix.{u} n := ULift.up ⟨m,hm⟩
    change Rescale (F.Q (idx j)) a (unipotentLevel t (idx j))
    rw [F.Q_step j,unipotentLevel_step]
    exact (F.Q_scale ha (m+1)).mix (F.root_rescale t j ha)
  have he : unipotentLevel t m = 0 := Finset.sum_eq_zero fun i _ ↦
    if_neg (not_le.mpr (lt_of_lt_of_le i.down.isLt (le_of_not_gt hm)))
  rw [F.Q_end m (le_of_not_gt hm),he]
  exact Rescale.dirac _
termination_by n-m

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMDelta
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages Rankin.Scale BUFM.Fourier

def cost (v : Place K) (l : Grid (Fin n)) : ℝ :=
  -((orderSum (fun i : Ix.{u} n ↦ (l i.down:ℤ))) : ℝ) * Real.log (Primes.norm v : ℝ)

lemma cost_level (v : Place K) (l : Grid (Fin n)) :
    unipotentLevel (fun i : Ix.{u} n ↦ atFinite v ((panel v).uniformizer ^ l i.down)) 1 =
      cost v l := by
  rw [unipotentLevel_start,cost,orderSum,Finset.sum_comm]
  simp only [columnLevel,atFinite_pow,Int.cast_sum,←Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < i
  · simp only [if_pos h,if_pos (show idx j < idx i from h),Int.cast_sub,Int.cast_natCast]
    ring
  simp only [if_neg h,if_neg (show ¬idx j < idx i from h),Int.cast_zero,neg_zero,zero_mul]

lemma cost_local (F : Cell K n) (v : Place K) (l : Grid (Fin n)) :
    Rescale (F.Q 1) (placeIn v n (direction v l)) (cost v l) := by
  rw [←cost_level]
  exact F.Q_scale _ (global_torus v (fun i : Ix.{u} n ↦ (panel v).uniformizer ^ l i.down)) _

lemma cost_exact (v : Place K) (l : Grid (Fin n)) :
    (Real.exp (cost v l) : ℂ) * (Minuscule.scale (sqrtNorm v) (Minuscule.up.{u} l)) ^ 2 = 1 := by
  let q := Primes.norm v
  let a := orderSum (fun i : Ix.{u} n ↦ (l i.down:ℤ))
  have hp : 0 < (q:ℝ) := by
    unfold q;rw [←PlaceRing.size];exact_mod_cast Fintype.card_pos
  have he : Real.exp (cost v l) = (q : ℝ)^(-a) := by
    rw [←Real.exp_log (zpow_pos hp (-a)),Real.log_zpow,Int.cast_neg]
    rfl
  have ht : ((sqrtNorm v).val ^ a)^2 = (q:ℂ)^a := by
    rw [←zpow_natCast,←_root_.zpow_mul,mul_comm,_root_.zpow_mul,zpow_natCast,root_square,PlaceRing.size]
  change (Real.exp (cost v l) : ℂ) * ((sqrtNorm v).val ^ a)^2 = 1
  rw [he,ht,Complex.ofReal_zpow,Complex.ofReal_natCast,_root_.zpow_neg,inv_mul_cancel₀]
  exact zpow_ne_zero _ (by exact_mod_cast (show q ≠ 0 from by exact_mod_cast hp.ne'))

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages Rankin.Scale BUFM.Fourier
variable {S : Set (Place K)} {d : ℕ}

def totalCost (n : ℕ) (l : Exponents S d) : ℝ :=
  ∑ v ∈ l.support, cost v.val (pad (l v).val : Grid (Fin n))

lemma factors_cost (F : Cell K n) (l : Exponents S d) (s : List (Good S)) :
    Rescale (F.Q 1) (factors n l s)
       (s.map (fun v ↦ cost v.val (pad (l v).val : Grid (Fin n)))).sum := by
  induction s with
  | nil => simp only [factors_empty,List.map_nil,List.sum_nil,Rescale.one]
  | cons v s ih =>
    rw [factors_cons,List.map_cons,List.sum_cons]
    exact (cost_local F _ _).mul ih

theorem diag_cost (F : Cell K n) (l : Exponents S d) :
    Rescale (F.Q 1) (diag n l) (totalCost n l) := by
  have h := factors_cost F l l.support.toList
  rw [←List.sum_toFinset _ l.support.nodup_toList,Finset.toList_toFinset] at h
  exact h

theorem delta_balance (n : ℕ) (l : Exponents S d) :
    (Real.exp (totalCost n l) : ℂ) * (delta n l)^2 = 1 := by
  rw [totalCost,Real.exp_sum,Complex.ofReal_prod,delta,←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ cost_exact _ _

lemma delta_conj (n : ℕ) (l : Exponents S d) : conj (delta n l) = delta n l := by
  rw [delta,map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [Minuscule.scale,map_zpow₀,show conj (sqrtNorm v.val).val = _ from Complex.conj_ofReal _]
  rfl
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

namespace Window
variable {a : G} (b : G) {c : ℝ} {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite p]
    (D : Window p) (h : p.inv=p) (ha : Rescale p a c)
include h ha

theorem orbit_lintegral {f : G → ℝ≥0∞} (hf : Measurable f) (hs : Stable p f) :
    (∫⁻ g, f g ∂D.base μ) = expFac c * ∫⁻ g, f (a*g*b) ∂D.base μ := by
  have hm := D.meas
  rw [D.formula μ hf,←lintegral_mul_right_eq_self (μ:=μ) (fun g ↦ D.w g*f g) b,
    ←lintegral_mul_left_eq_self (μ:=μ) (fun g ↦ D.w (g*b)*f (g*b)) a,
    ←D.project h (f:=fun g ↦ D.w (a*g*b)*f (a*g*b)) (by fun_prop),
    ←lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro g
  have he := ha (fun u ↦ D.w (u*(g*b))*f (u*(g*b))) (by fun_prop)
  have hx : (∫⁻ u, D.w (u*(a*g*b))*f (u*(a*g*b)) ∂p) = f (a*g*b) := by
    change act p (fun x ↦ D.w x * f x) (a*g*b) = _
    rw [act_mul hm hs,D.normalized,one_mul]
  unfold act
  simp only [mul_assoc] at he hx ⊢
  rw [he,hx]

theorem orbit_image {f : G → Y} (hf : Measurable f) (hs : Stable p f) :
    (D.base μ).map f = expFac c • (D.base μ).map (fun g ↦ f (a*g*b)) := by
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_smul_measure,lintegral_map hH hf,lintegral_map hH (by fun_prop),smul_eq_mul]
  exact D.orbit_lintegral b h ha (hH.comp hf) (hs.comp H)

theorem orbit_integral {f : G → ℂ} (hf : Measurable f) (hs : Stable p f) :
    (∫ g, f g ∂D.base μ) = (Real.exp c:ℂ) * ∫ g, f (a*g*b) ∂D.base μ := by
  have hm : Measurable (fun g ↦ f (a*g*b)) := by fun_prop
  refine (integral_map (f:=id) hf.aemeasurable measurable_id.aestronglyMeasurable).symm.trans ?_
  rw [D.orbit_image b h ha hf hs,integral_smul_measure,expFac,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

theorem orbit_integrable {f : G → ℂ} (hf : Measurable f) (hs : Stable p f) :
    Integrable f (D.base μ) ↔ Integrable (fun g ↦ f (a*g*b)) (D.base μ) := by
  have hm : Measurable (fun g ↦ f (a*g*b)) := by fun_prop
  apply Iff.trans (integrable_map_measure (g:=id) measurable_id.aestronglyMeasurable hf.aemeasurable).symm
  rw [D.orbit_image b h ha hf hs,integrable_smul_measure (expFac_pos _).ne' (expFac_finite _)]
  exact integrable_map_measure (g:=id) measurable_id.aestronglyMeasurable hm.aemeasurable
end Window
end BUFM.PositiveBG.Rankin.Stages
end



end


-- KMDiagonal
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open AdditiveBox Rankin.Stages BUFM.Fourier
variable {S : Set (Place K)} {d : ℕ} {a b : Ambient K n}

def Flat (a : Ambient K n) :=
  ∃ t : Ix.{u} n → (Adeles K)ˣ, a.val = Matrix.diagonal (fun i ↦ (t i).val)

lemma Flat.one (K : Type u) [Field K] [NumberField K] (n : ℕ) : Flat (1:Ambient K n) :=
  ⟨1, Matrix.diagonal_one.symm⟩

lemma Flat.mul (ha : Flat a) (hb : Flat b) : Flat (a*b) := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨s,hs⟩ := hb
  exact ⟨t*s,by rw [Units.val_mul,ht,hs,Matrix.diagonal_mul_diagonal]; rfl⟩

lemma flat_inv {t : Ix.{u} n → (Adeles K)ˣ} (ha : a.val = Matrix.diagonal (fun i ↦ (t i).val)) :
    (a⁻¹).val = Matrix.diagonal (fun i ↦ ((t i)⁻¹).val) := by
  have he : a.val * Matrix.diagonal (fun i ↦ ((t i)⁻¹).val) = 1 := by
    rw [ha,Matrix.diagonal_mul_diagonal]
    simp only [Units.mul_inv,Matrix.diagonal_one]
  exact left_inv_eq_right_inv a.inv_val he

lemma Flat.inv (ha : Flat a) : Flat a⁻¹ := by
  obtain ⟨t,ht⟩ := ha
  exact ⟨t⁻¹,flat_inv ht⟩

lemma Flat.upper (ha : Flat a) (hb : UnitUpper b) : UnitUpper (a*b*a⁻¹) := by
  obtain ⟨t,ht⟩ := ha
  constructor
  · intro i j hij
    rw [Units.val_mul,Units.val_mul,flat_inv ht,ht,mul_diagonal,diagonal_mul,
      hb.below i j hij,mul_zero,zero_mul]
  intro i
  rw [Units.val_mul,Units.val_mul,flat_inv ht,ht,mul_diagonal,diagonal_mul,
    hb.diagonal,mul_one,Units.mul_inv]

lemma flat_at (v : Place K) (t : Ix.{u} n → (panel v).Fˣ) :
    Flat (placeIn v n ((panel v).fullTorus _ t)) :=
  ⟨_,global_torus v t⟩

lemma flat_factors (n : ℕ) (l : Exponents S d) (s : List (Good S)) : Flat (factors n l s) := by
  induction s with
  | nil => rw [factors_empty]; exact Flat.one _ _
  | cons v s ih => rw [factors_cons]; exact (flat_at _ _).mul ih

lemma flat_diag (n : ℕ) (l : Exponents S d) : Flat (diag n l) := flat_factors _ _ _

lemma diag_zero (S : Set (Place K)) (n d : ℕ) : diag n (0:Exponents S d) = 1 := by
  rw [diag,Finsupp.support_zero,Finset.toList_empty,factors_empty]

lemma Flat.rescale (ha : Flat a) (F : Ascent.Cell K n) :
    ∃ c, Rescale (F.Q 1) a c := by
  obtain ⟨t,ht⟩ := ha
  exact ⟨_,F.Q_scale t ht 1⟩
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

open FormTests
lemma upper_unique {a : Ambient K n} (ha : UnitUpper a) (m : ℕ)
    (he : ∀ i j, idx j < m → a.val i j = (1:Ambient K n).val i j) :
    level a = 0 := by
  by_cases hm : m < n
  · let j : Ix.{u} n := ULift.up ⟨m,hm⟩
    let x : Row K n := fun i ↦ -a.val i j
    have hb : UnitUpper (C j x * a) := (upper_col j (idx j) x).mul ha
    have hg (i k : Ix.{u} n) (hk : idx k < m + 1) :
        (C j x * a).val i k = (1:Ambient K n).val i k := by
      rw [C,col_left]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|h
      · have hl : k < j := h
        rw [he i k h,ha.below _ _ hl,mul_zero,ite_self,add_zero]
      have hk' : k=j := ULift.ext _ _ (Fin.ext h)
      subst k
      rcases lt_trichotomy i j with hi|rfl|hi
      · rw [ha.diagonal,if_pos ⟨hi,hi⟩,mul_one]
        change a.val i j + -a.val i j = (1:Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K)) i j
        rw [add_neg_cancel,Matrix.one_apply_ne hi.ne]
      · rw [if_neg (fun h ↦ lt_irrefl _ h.1),add_zero,ha.diagonal]
        exact (Matrix.one_apply_eq _).symm
      rw [if_neg (fun h ↦ lt_asymm hi h.1),add_zero,ha.below _ _ hi]
      exact (Matrix.one_apply_ne hi.ne').symm
    have hc := upper_unique hb (m+1) hg
    rw [level_add,level_C,zero_add] at hc
    exact hc
  rw [show a = 1 from Units.ext (Matrix.ext (fun i j ↦ he i j
    (lt_of_lt_of_le j.down.isLt (le_of_not_gt hm)))),level_one]
termination_by n-m

lemma level_upper {a : Ambient K n} (ha : UnitUpper a) : level a = 0 :=
  upper_unique ha 0 fun _ _ h ↦ (Nat.not_lt_zero _ h).elim

lemma last_max {p : Ix.{u} n} (hp : idx p+1=n) (i : Ix.{u} n) : i ≤ p := by
  have hi : idx i < n := i.down.isLt
  change idx i ≤ idx p
  omega

lemma upper_row {a : Ambient K n} (ha : UnitUpper a) {p : Ix.{u} n} (hp : idx p+1=n)
    (g : Ambient K n) : (a*g).val p = g.val p := by
  funext k
  apply row_one
  intro i
  rcases (last_max hp i).eq_or_lt with rfl|h
  · rw [ha.diagonal,Matrix.one_apply_eq]
  rw [ha.below _ _ h,Matrix.one_apply_ne h.ne']
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages BUFM.Fourier
variable {S : Set (Place K)} {a b : Ambient K n} {l : Exponents S n}

lemma sector_zero (S : Set (Place K)) : b ∈ Sector (0:Exponents S n) ↔
    ∃ u k : Ambient K n, UnitUpper u ∧ Standard S k ∧ b = u * k := by
  rw [sector_spec,diag_zero]
  simp only [one_mul]

lemma sector_of_standard (hb : Standard S b) : b ∈ Sector (0:Exponents S n) :=
  (sector_zero _).mpr ⟨1,b,UnitUpper.one,hb,(one_mul _).symm⟩

lemma sector_upper (ha : UnitUpper a) : a*b ∈ Sector l ↔ b ∈ Sector l := by
  refine ⟨fun hb ↦ ?_,fun hb ↦ sector_left hb ha⟩
  simpa only [inv_mul_cancel_left] using sector_left hb ha.inv

lemma sector_preimage (l : Exponents S n) :
    (fun g ↦ diag n l*g) ⁻¹' Sector l = Sector (0:Exponents S n) := by
  ext g
  change diag n l*g ∈ Sector l ↔ _
  constructor
  · intro h
    obtain ⟨u,k,hu,hk,e⟩ := (sector_spec l).mp h
    refine (sector_zero _).mpr ⟨_,k,(flat_diag n l).inv.upper hu,hk,?_⟩
    rw [inv_inv,mul_assoc,mul_assoc,←e,inv_mul_cancel_left]
  intro h
  obtain ⟨u,k,hu,hk,rfl⟩ := (sector_zero _).mp h
  refine (sector_spec l).mpr ⟨_,k,(flat_diag n l).upper hu,hk,?_⟩
  rw [mul_assoc (diag n l * u),inv_mul_cancel_left,mul_assoc]

def Invariant (f : Ambient K n → ℂ) :=
  ∀ u : Ambient K n, UnitUpper u → ∀ g, f (u*g) = f g

variable {f : Ambient K n → ℂ}

lemma Invariant.stable (h : Invariant f) (F : Ascent.Cell K n) (hf : Measurable f) :
    Rankin.Stages.Stable (F.Q 1) f :=
  F.stable_Q hf 1 (fun j _ x g ↦ h _ (upper_col j (idx j) x) g)

lemma Invariant.restrict (h : Invariant f) (l : Exponents S n) :
    Invariant ((Sector l).indicator f) := by
  intro u hu g
  by_cases hg : g ∈ Sector l
  · rw [Set.indicator_of_mem (sector_left hg hu),Set.indicator_of_mem hg,h _ hu]
  rw [Set.indicator_of_not_mem (mt (sector_upper hu).mp hg),Set.indicator_of_not_mem hg]

variable (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))

lemma sector_formula (l : Exponents S n) (hf : Measurable f) (h : Invariant f) :
    (∫ g in Sector l, f g ∂U.base (Periodic.haar K n)) =
      (Real.exp (totalCost n l):ℂ) *
        ∫ g in Sector (0:Exponents S n), f (diag n l*g) ∂U.base (Periodic.haar K n) := by
  have hm := (sector_open l).measurableSet
  have hm' := hf.indicator hm
  rw [←integral_indicator hm,U.orbit_integral 1 (F.Q_laws 1).1.symmetric
    (diag_cost F l) hm' ((h.restrict l).stable F hm'),
    ← integral_indicator (sector_open (0:Exponents S n)).measurableSet]
  apply congrArg
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  dsimp only
  rw [mul_one,←sector_preimage l]
  exact (Set.indicator_comp_right (fun x ↦ diag n l * x)).symm

theorem dissect (hf : Measurable f) (hi : Integrable f (U.base (Periodic.haar K n)))
    (h : Invariant f) (hs : ∀ g, f g ≠ 0 → ∃ l : Exponents S n, g ∈ Sector l) :
    (∫ g, f g ∂U.base (Periodic.haar K n)) =
      ∑' l : Exponents S n, (Real.exp (totalCost n l):ℂ) *
        ∫ g in Sector (0:Exponents S n), f (diag n l*g) ∂U.base (Periodic.haar K n) := by
  letI := countable_good S
  have he (g : Ambient K n) (hg : g ∉ ⋃ l : Exponents S n, Sector l) : f g = 0 :=
    Classical.byContradiction fun e ↦ hg (Set.mem_iUnion.mpr (hs g e))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero he, integral_iUnion
    (fun l ↦ (sector_open l).measurableSet) (sector_disjoint S n) hi.integrableOn]
  exact tsum_congr fun l ↦ sector_formula F U l hf h

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
