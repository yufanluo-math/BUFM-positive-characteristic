import CoreBatch10301
import CoreBatch10392
import CoreBatch10387
import CoreBatch10319
import CoreBatch10293
import CoreBatch10364
import CoreBatch10338
import CoreBatch10376
import CoreBatch10375
import CoreBatch10389
import CoreBatch00331
import CoreBatch10393
import CoreBatch10397


-- Positive.PotentialAtGoodPlaces
section




/-! # Potential automorphy for one CM system and a prescribed avoidance field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
variable {B : Form.Catalogue.{u}} {H : Type u} [Field H] [NumberField H] [Algebra H K]
    {Q : FieldView H K} {W : GK K →* GL ι V.D} {d : ℤ}
    {e : Closure V.D ≃+* B.C} {π : ParameterData K ι B.C}
    {a : (K →ₐ[ℚ] B.C) → ι → ℤ} {Φ : Crystalline.Rings.{u}}


open Dwork.Correction

/-- Record the Galois conclusion and disjointness in BLGGT,
Theorem 4.5.1. No local compatibility or Hodge comparison is included. -/
inductive Extension (B : Form.Catalogue.{u}) (Q : FieldView H K)
    (W : GK K →* GL ι V.D) (C : AlgebraicField K) : Prop
  | extend {A L : Type u} [Field A] [NumberField A] [Field L] [NumberField L]
      [Algebra H A] [Algebra K L] [Algebra A L] [IsGalois K L]
      (V₂ : FieldView H A) (Z₂ : FieldView K L) (Q₂ : FieldView A L)
      (hr : RealBase A) (hd : Module.finrank A L = 2)
      (hq : ∀ y, Q.emb (Z₂.emb y) = V₂.emb (Q₂.emb y))
      (hz : Z₂.subfield.fieldRange ⊓ C = ⊥)
      (ha : Traces B (W.comp Z₂.emb))

/-- Crystalline case of BLGGT, Theorem 4.5.1, with the sufficient
rank bound and the criterion in Lemma 1.4.3(1). -/
def GaloisTraceTheorem (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H E : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K] [Field E] [CharZero E] [IsAlgClosed E]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {d : ℤ},
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p → 2*(Fintype.card ι + 1) ≤ p →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ n, IsLocallyConstant (modLevel W n)) → FiniteRamification W →
    AlgebraicAt (j.comp ((inc V).comp κ)) →
    OddTate H κ d → TatePairing Q κ W d →
    Simple (LargeResidual.geometric (LargeResidual.restricted W)).range →
    AllPlaces Φ κ (fun g ↦ (W g).val) →
    Regular (j.comp ((inc V).comp κ)) (scalarExtension j W) → LocalLines j W →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
      Extension B Q W C

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LocalComparisonAfterExtension
section


/-! # Upgrading the good-place conclusion to the required comparison over the original closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
variable {B : Form.Catalogue.{u}} {H : Type u} [Field H] [NumberField H] [Algebra H K]
    {Q : FieldView H K} {W : GK K →* GL ι V.D} {d : ℤ}
    {e : Closure V.D ≃+* B.C} {π : ParameterData K ι B.C}
    {a : (K →ₐ[ℚ] B.C) → ι → ℤ} {Φ : Crystalline.Rings.{u}}


variable {C : AlgebraicField K}

omit [IsAlgClosed E] [CharZero V.D] in
theorem algebraic (h : Regular (b.comp ((inc V).comp κ)) (scalarExtension b W)) :
    AlgebraicAt (b.comp ((inc V).comp κ)) := by
  obtain ⟨_,⟨_,D,_⟩,_⟩ := h
  exact D.algebraic

omit [NumberField H] in
theorem upgrade (A : Arithmetic.{u})
    (c : ∀ L : Type u, ∀ [Field L] [NumberField L], Chebotarev L)
    (a : Attachment B)
    (h : EligibleSystem (theory Φ B.automorphy) Q κ b W d)
    (e : Extension B Q W C) :
    AutomorphicExtension (theory Φ B.automorphy) Q κ b W d C := by
  cases e with
  | extend Y Z R hr hd hq hz ht =>
    have hs := NormalBaseChange.realization A Z (base V) h.simple
    have hu : ∀ m, IsLocallyConstant (modLevel (W.comp Z.emb) m) :=
      fun m ↦ (h.levels m).comp_continuous Z.continuous
    exact .extend Y Z R hr hd hq hz
      (realize (c _) a hs hu (algebraic h.regular.2) ht)

theorem potential (A : Arithmetic.{u})
    (c : ∀ L : Type u, ∀ [Field L] [NumberField L], Chebotarev L)
    (a : Attachment B) (t : GaloisTraceTheorem Φ B) :
    PotentialTheorem (theory Φ B.automorphy) := by
  intro p _ K H E _ _ _ _ _ _ _ _ V _ ι _ _ Q κ j W d h C hf hg
  apply upgrade A c a h
  refine t h.real h.nonreal h.degree h.pos h.oddPrime h.large h.root
    h.levels h.finite (algebraic h.regular.2) h.odd h.pairing ?_
    h.regular.1 h.regular.2 (local_lines h.flag) C hf hg
  intro U hU
  apply h.simple _ (algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))) U
  exact fun g x hx ↦ hU _ ⟨g,rfl⟩ x hx

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LabelledCyclotomicPeriods
section


/-! # Matching the labelled unit formula to the rational cyclotomic character -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
open Coefficient OrderedFlag
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
variable (κ : ℤ_[p] →+* V.D) (T : GK K →* GL ι V.D) (v : PointAt K p)

def closureScalar (κ : ℤ_[p] →+* V.D) : ℚ_[p] →+* Closure V.D :=
  (base V).comp (rationalScalar κ)

def liftToClosure (κ : ℤ_[p] →+* V.D) :
    letI := (rationalScalar κ).toAlgebra
    letI := (closureScalar κ).toAlgebra
    FractionRing V.D →ₐ[ℚ_[p]] Closure V.D :=
  by
    letI := (rationalScalar κ).toAlgebra
    letI := (closureScalar κ).toAlgebra
    exact { base V with commutes' := fun _ ↦ rfl }

theorem labelled (h : CyclotomicNorm A) (g : inertia v.w) (n : ℤ) :
    labels v ((base V).comp ((inc V).comp κ)) ((reciprocity v A).δ g) n =
      ((Units.map (closureScalar κ).toMonoidHom (rationalEpsilon v g)) ^ n).val := by
  rw [product_formula,h v,Units.val_zpow_eq_zpow_val,coeff,IsFractionRing.lift_algebraMap]
  congr 1
  change base V (inc V (κ (epsilon K p g.val).val)) =
    base V (rationalScalar κ (algebraMap ℤ_[p] ℚ_[p] (epsilon K p g.val).val))
  rw [rationalScalar,IsFractionRing.lift_algebraMap]
  rfl

theorem period_matrix (h : rationalComparison B κ (fun g ↦ (T g).val)) :
    letI := (rationalScalar κ).toAlgebra
    ∃ Y : GL ι (FractionRing V.D ⊗[ℚ_[p]] (atInertia B v).R), ∀ g : inertia v.w,
      (algebraMap (FractionRing V.D) _).mapMatrix ((inc V).mapMatrix (T g.val).val) *
        (PeriodMinors.over _ (inertiaAction B v g)).mapMatrix Y.val = Y.val := by
  letI := (rationalScalar κ).toAlgebra
  obtain ⟨Y,hY⟩ := h (placeAt v) v.w v.above
  exact ⟨Y,fun g ↦ hY (AtCoefficient.incl v.w g)⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.CrystallineOrdinaryFromPeriods
section


/-! # From open units to all units for a crystalline ordinary representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
open Coefficient OrderedFlag
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
variable (κ : ℤ_[p] →+* V.D) (T : GK K →* GL ι V.D) (v : PointAt K p)

set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 650000

theorem on_all_units (hB : InertiaPeriods B) (hA : CyclotomicNorm A)
    (h : rationalComparison B κ (fun g ↦ (T g).val))
    (F : Filtered (scalarExtension (base V) T) v) (W : OpenSubgroup (O v.v)ˣ)
    (hw : ∀ l, ∀ x ∈ W, ∀ g : inertia v.w, (reciprocity v A).δ g = x →
      (F.χ l (AtCoefficient.incl v.w g)).val =
        labels v ((base V).comp ((inc V).comp κ)) x (F.exponent l)) :
    ∀ l, ∀ x, ∀ g : inertia v.w, (reciprocity v A).δ g = x →
      (F.χ l (AtCoefficient.incl v.w g)).val =
        labels v ((base V).comp ((inc V).comp κ)) x (F.exponent l) := by
  letI := (rationalScalar κ).toAlgebra
  letI := (closureScalar κ).toAlgebra
  let U := OpenSubgroup.comap (reciprocity v A).δ (reciprocity v A).quotient.continuous W
  let a := Fintype.equivFin ι
  let b := fun (g : inertia v.w) i ↦ (F.χ (a i) (AtCoefficient.incl v.w g)).val
  obtain ⟨Y,hY⟩ := period_matrix κ T v h
  obtain ⟨t,ht⟩ := hB.period v
  obtain ⟨X,hX⟩ := F.coordinates a
  have hh (g : inertia v.w) (hg : g ∈ U) (i : ι) :
      b g i = ((Units.map (closureScalar κ).toMonoidHom (rationalEpsilon v g)) ^
        F.exponent (a i)).val :=
    (hw (a i) _ (OpenSubgroup.mem_comap.mp hg) g rfl).trans (labelled κ v hA g _)
  have hd := PeriodMinors.diagonal (liftToClosure κ) (inertiaAction B v) (U : Set (inertia v.w))
    (hB.same v U) t (rationalEpsilon v) ht (fun g ↦ (inc V).mapMatrix (T g.val).val)
    Y hY a X b (fun g ↦ hX (AtCoefficient.incl v.w g)) (fun i ↦ F.exponent (a i)) hh
  rintro l _ g rfl
  rw [labelled κ v hA]
  obtain ⟨i,rfl⟩ := a.surjective l
  exact hd g i

theorem InertiaPeriods.ordinary (hB : InertiaPeriods B) (hA : CyclotomicNorm A) :
    CrystallineOrdinary B A := by
  intro K ι _ _ _ _ p _ V _ κ T _ h hU v
  obtain ⟨F,W,hw⟩ := hU v
  exact ⟨F,on_all_units κ T v hB hA h F W hw⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.LiftingAFiniteFieldInclusion
section


/-! # Finite extensions and automorphisms induced between two algebraic closures -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.Tower
open IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 980000

variable {F L K D E : Type u} [Field F] [Field L] [Field K] [Field D] [Field E]

theorem extend (j : F →+* L) (hj : j.Finite) :
    ∃ e : AlgebraicClosure F ≃+* AlgebraicClosure L, ∀ x,
      e (algebraMap F (AlgebraicClosure F) x) = algebraMap L (AlgebraicClosure L) (j x) := by
  letI := j.toAlgebra
  haveI : Module.Finite F L := hj
  haveI : IsAlgClosure F (AlgebraicClosure L) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans F L (AlgebraicClosure L)⟩
  let s := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure L)
  exact ⟨s.toRingEquiv,s.commutes⟩

theorem compare (i : AlgebraicClosure K →+* D) (k : AlgebraicClosure K →+* E)
    (a : D →+* E) (h : ∀ x : K, a (i (algebraMap K (AlgebraicClosure K) x)) =
      k (algebraMap K (AlgebraicClosure K) x)) :
    ∃ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ z, a (i z) = k (g z) := by
  letI := i.toAlgebra
  letI := k.toAlgebra
  letI := (i.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI := (k.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) D := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K (AlgebraicClosure K) E := IsScalarTower.of_algebraMap_eq' rfl
  let b : D →ₐ[K] E := {a with commutes' := h}
  exact ⟨b.restrictNormal' (AlgebraicClosure K),fun z ↦ (b.restrictNormal_commutes _ z).symm⟩
end BUFM.PositiveBG.PlaceRing.DirectArtin.Tower

end
end


-- Positive.AttachmentFromFullData
section



/-! # Restrict the full local Galois theorem to the traces and monodromy at arbitrary weight -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

namespace Intrinsic
variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}

theorem Attachments.attachment (h : Y.Attachments P) (E : Arithmetic.{u}) :
    Potential.Attachment Y.data.forms := by
  intro p _ K H ι _ _ _ _ _ _ _ V _ Q κ e c π a _ _ _ hπ
  obtain ⟨hQ,σ,hσ,ha,hd⟩ := (Y.cm_iff Q π a).mp hπ
  let c' : Coefficient.Comparison V.D := { c with j := Y.complex.symm.trans e.symm }
  obtain ⟨t,ht,hg⟩ := h.cm Q σ a hQ hσ ha V c' κ
  refine ⟨t,?_,?_⟩
  · letI := Valued.mk' c'.A.valuation
    have H := system E ht (j:=e) (fun x ↦ rfl) hd
    have hc : AlgebraicComparison (Seed.fieldInc κ) e.toRingHom := .localField V κ c' e
    exact H.automorphic hc hd.traces E
  · have eq : c'.j.symm.trans Y.complex.symm = e := by
      apply RingEquiv.ext
      intro x
      exact Y.complex.symm_apply_apply (e x)
    rwa [eq] at hg

end Intrinsic

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.LocalNormViaReciprocity
section



/-! # Norm comparison from compatibility on local inertia -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

open FiniteUnits
variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C]

variable {G : FieldSymbols.{u}} {R : ReciprocitySystem.{u}} {B : LocalEmbeddings K P}

theorem local_norm (nc : Compatible G R) (R₃ : CyclotomicNorm R) (hn : Nonreal K)
    (hB : Chosen P B) : B.LocalNorm (G K hn) := by
  intro v hv u g hg
  let w : ↥(aboveEll K p) := ⟨v,(above_iff _).mpr ((not_iff_not.mp below_ne).mpr hv)⟩
  obtain ⟨x,rfl⟩ := (onUnits v).surjective u
  obtain ⟨d,hd⟩ := (reciprocity (atPlace w) R).quotient.surjective x
  let f := (reciprocity (atPlace w) R).δ
  have hn' : normOfUnit (atPlace w) x = algebraMap ℤ_[p] ℚ_[p] (epsilon K p g).val := by
    have he := nc hn v (atPlace w).w (atPlace w).above d
    change (G K hn).ρ (single v (onUnits v (f d))) = _ at he
    change f d = x at hd
    rw [hd] at he
    rw [← hd,show f d = (reciprocity (atPlace w) R).δ d from rfl,
      R₃ (atPlace w) d,epsilon_eq (p:=p) (he.symm.trans hg)]
  apply Units.ext
  refine (fibre_product P hB w x).trans ?_
  rw [hn']
  exact IsFractionRing.lift_algebraMap (Coefficient.injective (algebraMap ℤ_[p] C)) _

theorem Compatible.norms {Y : BaseChange.Satake.Cuspidal.Classes.{u}}
    (nc : Compatible G R) (R₃ : CyclotomicNorm R) : Y.NormComparisons G := by
  intro K _ _ p _ _ _ hn P
  obtain ⟨B,hB⟩ := choose_maps (K:=K) P
  exact ⟨B,local_norm P nc R₃ hn hB⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.InvariantQuotientsInACrystallineSubringOfTheDeRhamField
section


/-! # Invariant quotients in a period subring inside the de Rham field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000

variable {K L R G : Type u} [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra K R]

structure Envelope (K L R : Type u) [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra K R] (t : G → R ≃ₐ[K] R) where
  D : Type u
  [field : Field D]
  [over : Algebra K D]
  j : R →ₐ[K] D
  inclusion : Function.Injective j
  i : L →ₐ[K] D
  σ : G → D ≃ₐ[K] D
  equivariant : ∀ g a, σ g (j a) = j (t g a)
  fixed : ∀ x, (∀ g, σ g x = x) → ∃ z : L, i z = x
  separate : Function.Injective (Algebra.TensorProduct.lift j i fun _ _ ↦ Commute.all _ _)

attribute [instance] Envelope.field Envelope.over
variable {t : G → R ≃ₐ[K] R} (B : Envelope K L R t)

theorem Envelope.constants {a b : R} (hb : b ≠ 0) (h : ∀ g, t g a * b = t g b * a) :
    ∃ x : L, B.j a = B.j b * B.i x := by
  have hj : B.j b ≠ 0 := fun e ↦ hb (B.inclusion (e.trans (map_zero B.j).symm))
  have hv (g : G) : B.σ g (B.j a / B.j b) = B.j a / B.j b := by
    rw [map_div₀,div_eq_div_iff ((map_ne_zero (B.σ g)).mpr hj) hj,B.equivariant,B.equivariant,
      mul_comm (B.j a),← map_mul,← map_mul,h]
  obtain ⟨x,hx⟩ := B.fixed _ hv
  exact ⟨x,by rw [hx,mul_div_cancel₀ _ hj]⟩

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.TensorIndependenceForcesTheInvariantQuotientToBeUnramified
section


/-! # Tensor independence recovers the unramified field of an invariant quotient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000

variable {K L R G : Type u} [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra K R]

variable [IsDomain R] {t : G → R ≃ₐ[K] R} (B : Envelope K L R t)

include B in
theorem Envelope.unramified {a b : R} (hb : b ≠ 0) (x : L)
    (h : B.j a = B.j b * B.i x) : ∃ c : K, algebraMap K L c = x := by
  have he : a ⊗ₜ[K] (1:L) = b ⊗ₜ[K] x := by
    apply B.separate
    rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,map_one,mul_one,h]
  let U : Submodule K L := K ∙ (1:L)
  have hm : x ∈ U := by
    apply (base_change_mem (R:=R) U x).mp
    apply extension R U b hb
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,← he]
    exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_span_singleton_self _)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rw [Algebra.smul_def,mul_one] at hc
  exact ⟨c,hc⟩

include B in
theorem Envelope.quotients : ratios t := by
  intro a b hb h
  obtain ⟨x,hx⟩ := B.constants hb h
  obtain ⟨c,rfl⟩ := B.unramified hb x hx
  exact ⟨c,B.inclusion (by rw [map_mul,B.j.commutes,hx,B.i.commutes])⟩

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.ConjugationOverTheFixedUnramifiedFieldOfAPeriodRing
section



/-! # Restriction of the period action to the unramified base -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000


open BUFM.PositiveBG.Crystalline
variable {k : Type v} {K L G : Type u} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Group G]
    (Z : RationalPeriods k G) (ι₀ : K ≃ₐ[k] Z.F)

def overFixed (g : G) :
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    Z.R ≃ₐ[K] Z.R :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  { __ := (Z.σ g).toRingEquiv
    commutes' x := (Z.fixed (Z.j (ι₀ x))).mpr ⟨_,rfl⟩ g }

def embedding (L : Type u) [Field L] [Algebra K L] :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  Envelope K L Z.R (overFixed Z ι₀)

theorem domain (B : embedding Z ι₀ L) : IsDomain Z.R := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  change Envelope K L Z.R (overFixed Z ι₀) at B
  exact B.inclusion.isDomain B.j.toRingHom

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.TheConstantsAndFrobeniusForCrystallineComparisons
section



/-! # Period ring laws for a fixed extension and the comparison on the full rational space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

structure Arithmetic (L : Type u) [Field L] [Algebra K L]
    (t : G → R ≃ₐ[K] R) (σ : K ≃ₐ[k] K) (v : K → ℚ) where
  B : Envelope K L R t
  φ : R →ₐ[k] R
  over : ∀ x, φ (algebraMap K R x) = algebraMap K R (σ x)
  Λ : ℤ → Set B.D
  basic : letI := scalarRing B.j k
          fundamental φ (overGround B.j k) Λ
  theoremCF : criterion φ B.j B.i Λ σ v

variable {σ : K ≃ₐ[k] K} {v : K → ℚ} (P : Arithmetic L t σ v)
    {W : Type u} [AddCommGroup W] [Module k W]

def Arithmetic.geometric (P : Arithmetic L t σ v) (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V))
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) : Prop :=
  letI := scalarRing P.B.j k
  (∀ x, value e (ψ x) = push P.φ (value e x)) ∧
    ∃ d : (P.B.D ⊗[K] V) ≃ₗ[P.B.D] (P.B.D ⊗[k] W),
      (∀ x, d (push P.B.j x) = push (overGround P.B.j k) (e x)) ∧
      ∀ a x, x ∈ periodStep P.B.i P.Λ f a ↔ step P.Λ a (d x)

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TransportingThePeriodFrobeniusByTheGeometricComparison
section


/-! # Frobenius on pure tensors from the comparison on the rational space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

def transfer (φ : R →ₐ[k] R) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (x : R ⊗[K] V) :=
  e.symm (push φ (e x))

theorem transfer_add (φ : R →ₐ[k] R) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (x y : R ⊗[K] V) : transfer φ e (x+y) = transfer φ e x + transfer φ e y := by
  simp only [transfer,push,map_add]

theorem transfer_on_base (φ : R →ₐ[k] R)
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (ψ : V → V)
    (h : ∀ x, value e (ψ x) = push φ (value e x))
    (a : R) (x : V) : transfer φ e (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x := by
  have he (b : R) (y : V) : e (b ⊗ₜ[K] y) = b • value e y := by
    rw [value,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  apply e.injective
  rw [transfer,LinearEquiv.apply_symm_apply,he,he,h]
  exact operate_semi φ LinearMap.id _ _

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheNumericalSubobjectCriterionFromAComparisonOnTheWholeSpace
section


/-! # Deriving subobject rationality from the two comparisons of the entire filtered space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

variable {σ : K ≃ₐ[k] K} {v : K → ℚ} (P : Arithmetic L t σ v)
    {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W] [FiniteDimensional K V]

theorem Arithmetic.matched (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V))
    (inj : Function.Injective ψ) (add : ∀ x y, ψ (x+y) = ψ x + ψ y)
    (semi : ∀ a x, ψ (a • x) = σ a • ψ x) (mono : Antitone f)
    (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} (H : P.geometric ψ f e) (C : Submodule K V) :
    numerical v ψ f C ↔ ∃ U, Matched e C U := by
  letI := scalarRing P.B.j k
  obtain ⟨h,d,hd,hf⟩ := H
  have hc : Compatible P.φ (overGround P.B.j k) P.B.j P.Λ (transfer P.φ e)
      (periodStep P.B.i P.Λ f) e d :=
    ⟨hd,fun x ↦ e.apply_symm_apply _,hf⟩
  exact (P.theoremCF V ψ f inj add semi mono lo hi (transfer P.φ e)
    (transfer_add _ _) (transfer_on_base P.φ e ψ h) C).trans (hc.criterion P.basic C)

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.CuttingTheGlobalWeakAdmissibilityCriterionDownToSubobjects
section



/-! # Period rings equipped with the numerical theorem on whole modules -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral


structure FullTest (L : Type u) [Field L] [Algebra K L]
    (t : G → R ≃ₐ[K] R) (σ : K ≃ₐ[k] K) (v : K → ℚ) where
  B : Envelope K L R t
  φ : R →ₐ[k] R
  over : ∀ x, φ (algebraMap K R x) = algebraMap K R (σ x)
  Λ : ℤ → Set B.D
  basic : letI := scalarRing B.j k
          fundamental φ (overGround B.j k) Λ
  theoremCF : whole φ B.j B.i Λ σ v

def FullTest.comparison [Nontrivial R] {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (P : FullTest L t σ v)
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a) :
    Arithmetic L t σ v where
  B := P.B
  φ := P.φ
  over := P.over
  Λ := P.Λ
  basic := P.basic
  theoremCF := criterion_of_whole hv hi P.theoremCF

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheIntrinsicComparisonBetweenTwoMatchingImages
section


/-! # The intrinsic comparison isomorphism on matched subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Restriction

theorem ranges (H : Matched e C U) :
    LinearMap.range (e.toLinearMap.comp (C.subtype.baseChange R)) =
      LinearMap.range (U.subtype.baseChange R) := by
  rw [LinearMap.range_comp,ComparisonMaps.rangeChange,ComparisonMaps.rangeChange,
    C.range_subtype,U.range_subtype]
  exact H

def inside (H : Matched e C U) : (R ⊗[K] C) ≃ₗ[R] (R ⊗[k] U) :=
  (LinearEquiv.ofInjective (e.toLinearMap.comp (C.subtype.baseChange R))
    (e.injective.comp (Integral.inject R C))).trans
    ((LinearEquiv.ofEq _ _ (ranges H)).trans
      (LinearEquiv.ofInjective (U.subtype.baseChange R) (Integral.inject R U)).symm)

theorem inside_map (H : Matched e C U) (x : R ⊗[K] C) :
    U.subtype.baseChange R (inside H x) = e (C.subtype.baseChange R x) := by
  let y := (LinearEquiv.ofEq _ _ (ranges H))
    (LinearEquiv.ofInjective (e.toLinearMap.comp (C.subtype.baseChange R))
      (e.injective.comp (Integral.inject R C)) x)
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (U.subtype.baseChange R) (Integral.inject R U)).apply_symm_apply y)

theorem inside_value (H : Matched e C U) (x : C) :
    U.subtype.baseChange R (value (inside H) x) = value e x.val := by
  rw [value,inside_map,LinearMap.baseChange_tmul]
  rfl

end Restriction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.MatchingFromIntertwiningTheTwoProjectorsOnColumns
section


/-! # Columns, projector images and the comparison with Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Restriction

theorem of_square (A : V →ₗ[K] V) (B : W →ₗ[k] W) (ha : LinearMap.range A = C)
    (hb : LinearMap.range B = U)
    (h : ∀ x, value e (A x) = B.baseChange R (value e x)) : Matched e C U := by
  have he : e.toLinearMap.comp (A.baseChange R) = (B.baseChange R).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add a b hx hy => rw [map_add,map_add,hx,hy]
    | tmul a y =>
      have h₀ : a ⊗ₜ[K] y = a • ((1:R) ⊗ₜ[K] y) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [h₀,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,
        LinearMap.baseChange_tmul,LinearEquiv.coe_coe]
      exact congrArg (fun x ↦ a • x) (h y)
  have he' := congrArg LinearMap.range he
  rw [LinearMap.range_comp,ComparisonMaps.rangeChange,ha,LinearMap.range_comp,
    LinearEquiv.range,Submodule.map_top,ComparisonMaps.rangeChange,hb] at he'
  exact he'

theorem inside_extension (H : Matched e C U) (H' : Matched d C U)
    (he : ∀ x, d (push i x) = push j (e x)) (x : R ⊗[K] C) :
    inside H' (push i x) = push j (inside H x) := by
  apply Integral.inject D U
  rw [inside_map,← push_base,he,← push_base,inside_map]

theorem inside_frobenius (H : Matched e C U) {ψ : V → V} (ψ' : C → C)
    (hp : ∀ x, (ψ' x).val = ψ x.val) (h : ∀ x, value e (ψ x) = push φ (value e x))
    (x : C) : value (inside H) (ψ' x) = push φ (value (inside H) x) := by
  apply Integral.inject R U
  rw [inside_value,hp,h,← push_base,inside_value]

end Restriction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
