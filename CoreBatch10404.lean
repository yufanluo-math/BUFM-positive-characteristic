import CoreBatch10394
import CoreBatch10395
import CoreBatch00334
import BUFM.ChosenView
import BUFM.InertiaRestriction
import CoreBatch00736
import CoreBatch10360
import CoreBatch00359
import CoreBatch00746
import CoreBatch10272
import BUFM.FiniteSeparation
import CoreBatch10350
import CoreBatch00296
import CoreBatch00198
import CoreBatch00269
import CoreBatch00381
import CoreBatch10364
import CoreBatch00743
import CoreBatch00472
import CoreBatch00474


-- Positive.CanonicalIdeleCharacters
section



/-! # The quadratic and modulus characters on the canonical ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)

open ConjugateArtin IdeleOrder

structure Characters (F : Type u) [Field F] [NumberField F] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) where
  delta : Ideles F →* ℚˣ
  modulus : Ideles F →* ℚˣ
  upstairs : Ideles L →* ℚˣ
  delta_cont : IsLocallyConstant delta
  modulus_cont : IsLocallyConstant modulus
  quadratic : ∀ x, delta (diagonal F x) = normSign (signedNorm F x)
  absolute : ∀ x, modulus (diagonal F x) = (normAbs (signedNorm F x))⁻¹
  norms : ∀ t, ∃ y, base F L y = move J t*t ∧ delta y = 1 ∧ modulus y = upstairs t

def Characters.asInput (Q : Characters F J) (hr : RealPart F J) : QuadraticInput F J where
  base := base F L
  delta := Q.delta
  modulus := Q.modulus
  upstairs := Q.upstairs
  inducing := topology (F:=F) (L:=L)
  delta_cont := Q.delta_cont
  modulus_cont := Q.modulus_cont
  embedded := on_diagonal F L
  fixed := fixed hr
  quadratic := Q.quadratic
  absolute := Q.absolute
  norms := Q.norms

def CharacterLaws.{a} : Prop :=
  ∀ {F L : Type a} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) (_ : RealPart F J),
    ∃ Q : Characters F J,
      (∀ (v : Place L) (a : (integers v)ˣ), Q.upstairs (single v a) = 1) ∧
      ∀ v : Place L, (Q.upstairs (slot v (panel v).uniformizer)).val = (Primes.norm v : ℚ)⁻¹

theorem CharacterLaws.moduli (I : CharacterLaws.{u}) : RealModuli.{u} := by
  intro F L _ _ _ _ _ J h
  obtain ⟨Q,hu,hf⟩ := I J h
  exact ⟨Q.asInput h,hu,hf⟩

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.HilbertFromArtin
section





/-! # Openness of an everywhere unramified abelian quotient kernel -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Symbol
variable (A : Symbol W L) (D : Subgroup (GK L))

include A in
theorem unramified_open (hc : IsClosed (D : Set (GK L)))
    (ha : commutator (GK L) ≤ D)
    (hi : ∀ w : Place L, ∀ l, Above l w → ∀ g, InertiaAt l g → g ∈ D) :
    IsOpen (D : Set (GK L)) := by
  have h : IsOpen (D.map (NormSymbol.projection _) :
      Set (TopologicalAbelianization (GK L))) :=
    Subgroup.isOpen_mono (A.unit_image D hc hi) (A.opened _ (integralUnits_open L).isOpen_range)
  have hπ : (NormSymbol.projection (GK L)).ker ≤ D := by
    rw [NormSymbol.projection,QuotientGroup.ker_mk']
    exact (commutator (GK L)).topologicalClosure_minimal ha hc
  rw [← Subgroup.comap_map_eq_self hπ]
  exact h.preimage (show Continuous (NormSymbol.projection (GK L)) from QuotientGroup.continuous_mk)

end Symbol

variable (G : System W)
include G in
theorem hilbert : Classes.HilbertClass L := by
  intro H D ho le hc ha hi
  obtain ⟨Z⟩ := Reduction.realization ho
  have sub (x : GK Z.E) : Z.view.emb x ∈ H := by
    rw [Z.inclusion]
    exact (Z.f x).property
  have comm : commutator (GK Z.E) ≤ D.comap Z.view.emb := by
    rw [commutator,Subgroup.commutator_le]
    intro x _ y _
    change Z.view.emb ⁅x,y⁆ ∈ D
    have h := ha _ (sub x) _ (sub y)
    rw [_root_.mul_inv_rev,← mul_assoc] at h
    rwa [map_commutatorElement,commutatorElement_def]
  have fixed : IsOpen (D.comap Z.view.emb : Set (GK Z.E)) := by
    apply (G.symbol Z.E).unramified_open _ (hc.preimage Z.view.open_embedding.continuous) comm
    intro v l h g hg
    change Z.view.emb g ∈ D
    rw [Z.inclusion]
    exact hi _ _ (Z.restrict_above h) _ (Z.f g).property (Z.restrict_inertia hg)
  rw [← Subgroup.map_comap_eq_self (show D ≤ Z.view.emb.range by rw [Z.image];exact le)]
  exact Z.view.open_embedding.isOpenMap _ fixed

end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RaySequenceFromIdeles
section


/-! # One exponent for all prime ray sequences of a number field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

open Symbol
namespace PrimeModulus
variable (v : Place L)

def classBound (L : Type u) [Field L] [NumberField L] :=
  Nat.card (Target (integralUnits L).range)

theorem principal_killed (U : Subgroup (Ideles L)) (x : Lˣ) :
    cls U (diagonal L x) = 1 :=
  (kernel_cls U _).mpr ⟨1,U.one_mem,x,one_mul _⟩

theorem uniform_power (g : Target (level v)) :
    g ^ classBound L ∈ (localMap v).range := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (enlarged (level v)) g
  let U := (integralUnits L).range
  have h : cls U (t ^ classBound L) = 1 := by rw [map_pow];exact pow_card_eq_one'
  obtain ⟨_,⟨a,rfl⟩,x,hx⟩ := (kernel_cls U _).mp h
  refine ⟨residues v a,?_⟩
  change localMap v _ = cls (level v) t ^ classBound L
  rw [product,← map_pow,← hx,map_mul,principal_killed,mul_one]

variable (A : Symbol W L)

def exactSequence (A : Symbol W L) : RaySequence v (classBound L) where
  G := Target (level v)
  finite := A.finite _ (opened v)
  ray := A.quotient _ (opened v)
  lc := A.locally _ (opened v)
  away _ h := A.unramified _ _ (elsewhere v h)
  loc := localMap v
  kernel := kernel v
  inert := into_inertia v A
  exponent := uniform_power v

include A in
theorem ray : RayClass L := by
  haveI := A.finite (integralUnits L).range (integralUnits_open L).isOpen_range
  exact ⟨classBound L,Nat.card_pos,fun v ↦ ⟨exactSequence v A⟩⟩

end PrimeModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ClassFieldsFromOneMap
section




/-! # Class field finiteness and the local residue map from one global symbol -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArtinInputs.{a} : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ArithmeticDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

open SinglePlace.Induction

theorem ArtinInputs.duality (E : ArtinInputs.{u}) {R : PlaceRing.ReciprocitySystem.{u}}
    {W : PlaceRing.LocalWeil.Reciprocity R} (G : GlobalArtin.System W) : DualityInputs.{u} :=
  ⟨fun _ _ _ ↦ GlobalArtin.hilbert G, fun F _ _ ↦ GlobalArtin.PrimeModulus.ray (G.symbol F),
    E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,E.series,E.dimension,
    E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.SharedLocalReciprocity
section




/-! # Local invariants at every coefficient prime with one system of Artin symbols -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue Polar CompactSupport CompactSupport.AtReal NormSymbol
open AlgebraicUnits

structure LocalTraces (P : Family.{u}) (K : Type u) [Field K] [NumberField K] where
  finite : ∀ (v : Place K) (w : RootIdeal K), Above w v → Invariant (decomp w).subtype
  finite_inj : ∀ v w hw, Function.Injective (finite v w hw)
  real : ∀ (σ : K →+* ℂ) (c : GK K) (h : RealLift σ c), Invariant h.subgroup.subtype
  real_inj : ∀ σ c h, Function.Injective (real σ c h)
  pairing : ∀ v w hw, ClassPairing (P.atPlace v w hw) (finite v w hw)

variable {P : Family.{u}} {K : Type u} [Field K] [NumberField K]

def LocalTraces.invariants (I : LocalTraces P K) : Invariants K where
  finite := I.finite
  finite_inj := I.finite_inj
  real := I.real
  real_inj := I.real_inj
  reciprocity v w hw := (chart_exists hw).some.arithmetic (P.atPlace v w hw)
  cyclic v w hw := AlgebraicUnits.normalize (I.pairing v w hw) hw

structure Duality (P : Family.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], FiniteEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], GlobalEuler K p
  three : ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  compact : ∃ I : LocalTraces P K, ∀ (p : ℕ) [Fact p.Prime], CompactDuality I.invariants p

theorem Duality.at_prime (H : Duality P K) (p : ℕ) [Fact p.Prime] :
    Primes.Catalogue.ArithmeticDuality K p := by
  obtain ⟨I,hi⟩ := H.compact
  exact ⟨H.finite p,H.global p,H.three p,I.invariants,hi p⟩

end PlaceRing.DirectArtin

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure SharedSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.Duality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem SharedSources.artin {P : PlaceRing.DirectArtin.Family.{u}} (E : SharedSources P) : ArtinInputs.{u} :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ p _ ↦ (E.dual K).at_prime p,E.powers,E.borel,
    E.regular,E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.WeilDenseAtAnyPlace
section





/-! # Approximation in the decomposition group by the local Weil group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z : Frobenius K}

theorem procyclic (E : ArtinInputs.{u}) (f : Frobenius K) :
    UnramifiedMaps (I₀ f.w) ⟨f.φ,frob_decomp f.frob⟩ := by
  have hp : ∃ p : ℕ, p.Prime ∧ Primes.below f.v ≠ p := by
    by_cases h : Primes.below f.v = 2
    · exact ⟨3,Nat.prime_three,by rw [h]; decide⟩
    exact ⟨2,Nat.prime_two,h⟩
  obtain ⟨p,hp,hf⟩ := hp
  obtain ⟨b,⟨U⟩⟩ := (E.tame K p hp).presentation f hf
  intro F _ _ x
  have he : ∀ g : decomp f.w →* F, I₀ f.w ≤ g.ker →
      g U.σ = g ⟨f.φ,frob_decomp f.frob⟩ := by
    intro g h
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    apply h
    change U.σ.val * f.φ⁻¹ ∈ inertia f.w
    rw [U.lift]
    exact b.diff
  have hu := AtCoefficient.Demushkin.Primary.unramified U F x
  obtain ⟨g,⟨hc,hi,hg⟩,uniq⟩ := hu
  refine ⟨g,⟨hc,hi,(he g hi).symm.trans hg⟩,?_⟩
  rintro d ⟨hd,hi',hx⟩
  exact uniq d ⟨hd,hi',(he d hi').trans hx⟩

theorem approximate (E : ArtinInputs.{u}) (f : Frobenius K)
    {V : Set (decomp f.w)} (hV : IsOpen V) (x : decomp f.w) (hx : x ∈ V) :
    ∃ y : decomp f.w, y.val ∈ group f ∧ y ∈ V := by
  haveI := compact_decomp f.w
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨N,hN⟩ := Marked.separates hV hx
  haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
  let q := QuotientGroup.mk' N.toSubgroup
  let J := (I₀ f.w).map q
  haveI : J.Normal := Subgroup.Normal.map inferInstance q
    (QuotientGroup.mk'_surjective N.toSubgroup)
  let d := QuotientGroup.mk' J
  have hi : I₀ f.w ≤ (d.comp q).ker := by
    intro y hy
    exact (QuotientGroup.eq_one_iff (N:=J) (q y)).mpr ⟨y,hy,rfl⟩
  let g : decomp f.w := ⟨f.φ,frob_decomp f.frob⟩
  obtain ⟨t,ht⟩ := (procyclic E f).power (d.comp q)
    ((Marked.lc_quot N.toOpenSubgroup.isOpen').comp d) hi x
  have hx' : q (x * (g^t)⁻¹) ∈ J := by
    apply (QuotientGroup.eq_one_iff (N:=J) _).mp
    change d.comp q (x * (g^t)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,show (d.comp q) g ^ t = (d.comp q) x from ht,mul_inv_cancel]
  obtain ⟨y,hy,he⟩ := hx'
  refine ⟨y*g^t,(group f).mul_mem (contains f hy)
    ((group f).zpow_mem (frob f).prop t),hN _ ?_⟩
  change q (y*g^t) = q x
  rw [map_mul,he,← map_mul,inv_mul_cancel_right]

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.OneComplexWeilParameter
section






/-! # A complex Weil representation and its monodromy at one prolongation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z : Frobenius K}

/-- Frobenius here is arithmetic. Its inverse is used in the Satake polynomial. -/
structure Parameter (z : Frobenius K) (n : ℕ) where
  r : group z →* GL (Fin n) ℂ
  lc : IsLocallyConstant (r.comp (LocalWeil.incl z))
  N : Matrix (Fin n) (Fin n) ℂ
  onInertia : ∀ i, Commute (r (LocalWeil.incl z i)).val N
  covariance : (r (frob z)).val * N * (r (frob z))⁻¹.val = (Primes.norm z.v : ℂ) • N

namespace Parameter
variable (A : Parameter z n)

theorem trace_zero (k : ℕ) (hk : 0 < k) : (A.N ^ k).trace = 0 := by
  have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (X ^ k).trace) A.covariance
  dsimp only at he
  rw [Units.conj_pow,Matrix.trace_units_conj,smul_pow,trace_smul,smul_eq_mul] at he
  have hq : (Primes.norm z.v : ℂ)^k ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (positive_norm z.v) hk.ne').ne'
  exact (mul_eq_zero.mp (show ((Primes.norm z.v : ℂ)^k - 1) * (A.N^k).trace = 0 by
    rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr hq)

theorem nil (hn : 0 < n) : A.N ^ n = 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he : A.N.charpoly = (diagonal (fun _ : Fin n ↦ (0 : ℂ))).charpoly := by
    apply TracePairing.charpoly
    intro k hk
    rw [A.trace_zero k hk,diagonal_zero,zero_pow hk.ne',Matrix.trace_zero]
  rw [LocalBasis.diagonal_poly] at he
  simp only [map_zero,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  have ht := Matrix.aeval_self_charpoly A.N
  rwa [he,Polynomial.aeval_X_pow] at ht

/-- An open inertia kernel, normal under the Weil group, is also normal
under the decomposition group. -/
theorem normal (E : ArtinInputs.{u}) (s : decomp z.w) (x : inertia z.w)
    (hx : A.r (LocalWeil.incl z x) = 1) :
    A.r (LocalWeil.incl z ⟨_,move_inertia (s:=s.val) s.prop x.prop⟩) = 1 := by
  let c : decomp z.w → inertia z.w := fun t ↦
    ⟨_,move_inertia (s:=t.val) t.prop x.prop⟩
  have hC : Continuous c := (continuous_subtype_val.inv.mul
    (continuous_const (y:=x.val)) |>.mul continuous_subtype_val).subtype_mk _
  have ht := A.lc.comp_continuous hC
  obtain ⟨t,ht',he⟩ := approximate E z (ht.isOpen_fiber ((A.r.comp (LocalWeil.incl z)) (c s)))
    s rfl
  let a : group z := ⟨_,ht'⟩
  have hc : LocalWeil.incl z (c t) = a⁻¹ * LocalWeil.incl z x * a := rfl
  change A.r (LocalWeil.incl z (c t)) = A.r (LocalWeil.incl z (c s)) at he
  change A.r (LocalWeil.incl z (c s)) = 1
  rw [← he,hc,map_mul,map_mul,hx,mul_one,map_inv,inv_mul_cancel]

end Parameter

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.WeilChangeOfPrime
section


/-! # Conjugation of the Weil group under a change of prolongation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z : Frobenius K}

/-- The chosen element takes the reference prime l to w. -/
structure Change (l w : RootIdeal K) where
  s : GK K
  prime : ∀ x : AInt K, applyInt s x ∈ w ↔ x ∈ l

namespace Change
variable {d : RootIdeal K}
omit [NumberField K]

def inv (m : Change l w) : Change w l where
  s := m.s⁻¹
  prime x := by rw [← m.prime,← Primes.apply_mul,mul_inv_cancel,Primes.apply_one]

def comp (m : Change l w) (r : Change d l) : Change d w where
  s := m.s * r.s
  prime x := by rw [Primes.apply_mul,m.prime,r.prime]

def onI (m : Change l w) : inertia w →* inertia l :=
  MonoidHom.mk' (fun g ↦ ⟨_,move_inertia m.prime g.prop⟩) (by
    intro x y
    apply Subtype.ext
    change m.s⁻¹ * (x.val * y.val) * m.s =
      m.s⁻¹ * x.val * m.s * (m.s⁻¹ * y.val * m.s)
    group)

theorem continuous (m : Change l w) : Continuous m.onI :=
  ((continuous_const (y:=m.s⁻¹)).mul continuous_subtype_val |>.mul continuous_const).subtype_mk _

theorem frobenius (m : Change l w) (hl : Above l v) (ha : IsFrobenius w v a) :
    IsFrobenius l v (m.s⁻¹ * a * m.s) := by
  refine ⟨hl,fun x ↦ ⟨applyInt (m.s⁻¹ * a * m.s) x - x ^ Primes.norm v,?_,rfl⟩⟩
  have hp : applyInt m.s (x ^ Primes.norm v) = applyInt m.s x ^ Primes.norm v :=
    Subtype.ext (map_pow (actOn m.s) x.val _)
  rw [← m.prime,apply_sub,hp,← Primes.apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    Primes.apply_mul,← Ideal.Quotient.eq,map_pow,frob_red ha]

variable {f : Frobenius K}

def onW (m : Change f.w z.w) (he : z.v = f.v) : group z →* group f :=
  let g := (MulAut.conj m.s).symm.toMonoidHom
  let h : group z ≤ (group f).comap g := by
    apply lifted_iff
    · exact fun x hx ↦ contains f (m.onI ⟨x,hx⟩).prop
    have hφ : IsFrobenius z.w f.v z.φ := he ▸ z.frob
    exact change_lift f (contains f) (m.frobenius f.frob.1 hφ) f.frob (frob f).prop
  (g.comp (group z).subtype).codRestrict (group f) (fun x ↦ h x.prop)

theorem onW_inertia (m : Change f.w z.w) (he : z.v = f.v) (x : inertia z.w) :
    m.onW he (LocalWeil.incl z x) = LocalWeil.incl f (m.onI x) := rfl

theorem onW_lift (m : Change f.w z.w) (he : z.v = f.v) (ha : IsFrobenius z.w z.v a) :
    m.onW he (geometricLift z ha) =
    geometricLift f (m.frobenius f.frob.1 (show IsFrobenius z.w f.v a from he ▸ ha)) := by
  apply Subtype.ext
  change m.s⁻¹ * a⁻¹ * m.s = (m.s⁻¹ * a * m.s)⁻¹
  group

end Change

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.TheInvariantOfTheCompletedLocalField
section




/-! # The Brauer invariant and the reciprocity law entirely over the completion -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport

namespace AtCompletion
abbrev identity (v : Place K) := MonoidHom.id (GK (FractionRing (O v)))

def coeff (v : Place K) : (FractionRing (O v))ˣ →* (Ω v)ˣ :=
  Units.map (algebraMap (FractionRing (O v)) (Ω v)).toMonoidHom

theorem fixed (a : (FractionRing (O v))ˣ) (g : Loc v) :
    actOn (identity v g) (coeff v a).val = (coeff v a).val :=
  g.commutes a.val

/-- Use geometric local reciprocity and the unchanged local invariant. -/
structure LocalTrace (A : CompleteSymbol (O v)) where
  inv : NormSymbol.Invariant (identity v)
  inj : Function.Injective inv
  artin : ∀ (a : (FractionRing (O v))ˣ) (n : ℕ) [NeZero n] (χ : Loc v → ZMod n)
      (hc : IsLocallyConstant χ) (h : ∀ g k, χ (g*k) = χ g + χ k)
      (ψ : TopologicalAbelianization (Loc v) →* Multiplicative (ZMod n)),
      (∀ g, (ψ (NormSymbol.projection _ g)).toAdd = χ g) →
      inv (qTwo _ (cyclic (identity v) (coeff v a) (fixed a) χ hc h)) =
        -fraction n (ψ (A.art a)).toAdd

variable {A : CompleteSymbol (O v)} (I : LocalTrace A) (C : AlgebraicUnits.Chart v w)
    (hw : Above w v)

def induced : NormSymbol.Invariant (decomp w).subtype :=
  I.inv.comp (ScalarMap.extension (l:=(decomp w).subtype) (r:=identity v)
    (e:=C.onto hw) C.i (C.compatibility hw))

theorem induced_injective : Function.Injective (induced I C hw) := by
  letI : CompactSpace (GK (FractionRing (O v))) := inferInstanceAs (CompactSpace (Loc v))
  exact I.inj.comp (ScalarMap.faithful (l:=(decomp w).subtype) (r:=identity v)
    (e:=C.onto hw) C.i (C.compatibility hw) continuous_id)

end AtCompletion

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ComplexInertiaAtAllProlongations
section



/-! # One complex local parameter at each place supplies all inertia actions -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z : Frobenius K}

/-- A single reference prolongation and lift only depend on the place. -/
def root (v : Place K) : RootIdeal K := (prime_above v).choose

omit [NumberField K] in
theorem lies (v : Place K) : Above (root v) v := (prime_above v).choose_spec

def reference (v : Place K) : Frobenius K :=
  ⟨v,root v,(IntegralLevels.frobenius v _ (lies v)).choose,
    (IntegralLevels.frobenius v _ (lies v)).choose_spec⟩

def change (hw : Above w v) : Change (reference v).w w :=
  ⟨(IntegralLevels.transitive v _ w (lies v) hw).choose,
    (IntegralLevels.transitive v _ w (lies v) hw).choose_spec⟩

namespace Parameter
variable (A : Parameter z n)

def atInertia (m : Change z.w w) : inertia w →* GL (Fin n) ℂ :=
  (A.r.comp (LocalWeil.incl z)).comp m.onI

omit [NumberField K] in
theorem locally (m : Change z.w w) : IsLocallyConstant (A.atInertia m) :=
  A.lc.comp_continuous m.continuous

theorem conjugate (E : ArtinInputs.{u}) (r : Change z.w l) (t : Change z.w w)
    (m : Change l w) (x : inertia w) (hx : A.atInertia r (m.onI x) = 1) :
    A.atInertia t x = 1 := by
  let c := (m.comp r).inv.comp t
  let d : decomp z.w := ⟨c.s,c.prime⟩
  let y := r.onI (m.onI x)
  have he : (⟨_,move_inertia (s:=d.val) d.prop y.prop⟩ : inertia z.w) = t.onI x := by
    apply Subtype.ext
    change ((m.s*r.s)⁻¹*t.s)⁻¹ * (r.s⁻¹*(m.s⁻¹*x.val*m.s)*r.s) *
      ((m.s*r.s)⁻¹*t.s) = t.s⁻¹*x.val*t.s
    group
  have hn := A.normal E d y hx
  rw [he] at hn
  exact hn

def unramified : Prop := A.N = 0 ∧ A.r.comp (LocalWeil.incl z) = 1

omit [NumberField K] in
theorem trivial (h : A.unramified) (m : Change z.w w) : A.atInertia m = 1 := by
  rw [atInertia,h.2]
  rfl

end Parameter

structure Family (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  positive : 0 < n
  localAt : ∀ v : Place K, Parameter (reference v) n
  finite : {v | ¬ (localAt v).unramified}.Finite

namespace Family
variable (A : Family K n)

def inertial (E : ArtinInputs.{u}) : WeilInertia K n where
  act v _ hw := (A.localAt v).atInertia (change hw)
  lc v _ hw := (A.localAt v).locally (change hw)
  conjugate v _ _ hl hw s hs g := (A.localAt v).conjugate E (change hl) (change hw) ⟨s,hs⟩ g
  finite := ⟨_,A.finite,fun v hv _ hw ↦ (A.localAt v).trivial (not_not.mp hv) (change hw)⟩

def raw (v : Place K) : GL (Fin n) ℂ :=
  (A.localAt v).r (geometricLift (reference v) (reference v).frob)

end Family

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.TheLocalBrauerFormulaInEveryChart
section


/-! # Transport of the local invariant and of geometric reciprocity -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport

namespace AtCompletion
variable {A : CompleteSymbol (O v)} (I : LocalTrace A) (C : AlgebraicUnits.Chart v w)
    (hw : Above w v)

theorem pairing : ClassPairing (A.symbol C hw) (induced I C hw) := by
  intro C' u hu a ha n hn χ hχ he ψ hψ
  have h : (coeff v a).val = C.i u.val := by
    obtain ⟨t,ht⟩ := C.compare C'
    exact ha.trans ((ht u.val).symm.trans (congrArg C.i (hu t)))
  rw [induced,AddMonoidHom.comp_apply,
    ScalarMap.cyclic_formula _ _ u hu (coeff v a) (fixed a) h χ hχ he]
  exact I.artin a n (χ ∘ (C.onto hw)) (hχ.comp_continuous (C.onto hw).continuous)
    (fun g t ↦ (congrArg χ (map_mul (C.onto hw) g t)).trans (he _ _))
    (ψ.comp (abEquiv (C.onto hw)).toMonoidHom) (fun g ↦ hψ (C.onto hw g))

end AtCompletion

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ConjugatingTheSegmentBase
section



/-! # Changing the prime on a local segment without changing the base image -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 380000

namespace LocalWD
open LocalSegments LocalComparison.Common
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z f : Frobenius K}

namespace Change
omit [NumberField K]

theorem onto_inertia (m : Change l w) : Function.Surjective m.onI := by
  intro x
  refine ⟨m.inv.onI x,Subtype.ext ?_⟩
  change m.s⁻¹ * ((m.s⁻¹)⁻¹ * x.val * m.s⁻¹) * m.s = x.val
  group

theorem onto_weil (m : Change f.w z.w) (he : z.v = f.v) :
    Function.Surjective (m.onW he) := by
  intro x
  refine ⟨m.inv.onW he.symm x,Subtype.ext ?_⟩
  change m.s⁻¹ * ((m.s⁻¹)⁻¹ * x.val * m.s⁻¹) * m.s = x.val
  group

theorem same_image (m : Change f.w z.w) (he : z.v = f.v)
    (r : group f →* GL (Fin n) ℂ) : (r.comp (m.onW he)).range = r.range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨t,rfl⟩ := m.onto_weil he y
    exact ⟨t,rfl⟩

theorem same_inertia_test (m : Change f.w z.w) (he : z.v = f.v)
    (r : group f →* GL (Fin n) ℂ) :
    (∀ g, r (LocalWeil.incl f g) = 1) ↔
      ∀ g, (r.comp (m.onW he)) (LocalWeil.incl z g) = 1 := by
  constructor
  · exact fun h g ↦ h (m.onI g)
  · intro h g
    obtain ⟨x,rfl⟩ := m.onto_inertia g
    exact h x

end Change

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.OneBrauerInvariantPerFiniteCompletion
section


/-! # One local invariant for all the prolongations of each finite place -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport

structure LocalSymbols.Traces (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] where
  finite : ∀ v : Place K, AtCompletion.LocalTrace (P.localMap (O v))
  real : ∀ (σ : K →+* ℂ) (c : GK K) (h : RealLift σ c), NormSymbol.Invariant h.subgroup.subtype
  real_inj : ∀ σ c h, Function.Injective (real σ c h)

def LocalSymbols.Traces.assembled {P : LocalSymbols.{u}} (I : P.Traces K) :
    LocalTraces P.family K where
  finite v _ hw := AtCompletion.induced (I.finite v) (chart_exists hw).some hw
  finite_inj v _ hw := AtCompletion.induced_injective (I.finite v) (chart_exists hw).some hw
  real := I.real
  real_inj := I.real_inj
  pairing v _ hw := AtCompletion.pairing (I.finite v) (chart_exists hw).some hw

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.BrauerInvariantsAtFinitePlacesOnly
section



/-! # Only the finite completions supply external local invariant maps -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport

def LocalSymbols.FiniteTraces (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] :=
  ∀ v : Place K, AtCompletion.LocalTrace (P.localMap (O v))

def LocalSymbols.FiniteTraces.withReal {P : LocalSymbols.{u}} (I : P.FiniteTraces K) :
    P.Traces K where
  finite := I
  real _ _ h := CompactSupport.AtReal.brauer h
  real_inj _ _ h := CompactSupport.AtReal.brauer_injective h

theorem LocalSymbols.Traces.unique {P : LocalSymbols.{u}} (I : P.Traces K)
    (σ : K →+* ℂ) (g : GK K) (h : RealLift σ g) :
    I.real σ g h = CompactSupport.AtReal.brauer h :=
  CompactSupport.AtReal.brauer_unique h _ (I.real_inj σ g h)

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.OneWeilModelForTheSegments
section


/-! # Transporting a single multisegment decomposition to all prolongations -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 380000

namespace LocalWD
open LocalSegments LocalComparison.Common
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z f : Frobenius K}

variable {T : Segments n} {A : Parameter z n}

structure AtOneLift (T : Segments n) (A : Parameter z n) where
  chains : Chains T A.N
  base : ∀ i, group z →* GL (Fin (T.degree i)) ℂ
  simple : ∀ i, SingleBlock.Simple (base i).range
  degree_one : ∀ i, T.degree i = 1 →
    (T.unramified i ↔ ∀ g, base i (LocalWeil.incl z g) = 1)
  commutes : ∀ g, Commute (A.r (LocalWeil.incl z g)).val A.N
  intertwines : ∀ i g x, (A.r (LocalWeil.incl z g)).val *ᵥ chains.top i x =
    chains.top i ((base i (LocalWeil.incl z g)).val *ᵥ x)

omit [NumberField K] in
def AtOneLift.move (h : AtOneLift T A) (m : Change z.w w) (hw : Above w z.v) :
    LocalModel T A.N z.v (A.atInertia m) :=
  let f : Frobenius K := ⟨z.v,w,_,m.inv.frobenius hw z.frob⟩
  let c := m.onW (z:=f) (f:=z) rfl
  { chains := h.chains
    lift := f.φ
    above := f.frob
    base := fun i ↦ (h.base i).comp c
    simple := fun i ↦ by
      rw [Change.same_image]
      exact h.simple i
    degree_one := fun i hi ↦
      (h.degree_one i hi).trans (m.same_inertia_test (z:=f) (f:=z) rfl _)
    commutes := fun g ↦ h.commutes (m.onI g)
    intertwines := fun i g ↦ h.intertwines i (m.onI g) }

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.ReciprocityInputsForTheBrauerInvariantSum
section



/-! # Local invariant inputs in the convention of class formations -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport
open NormSymbol.IntegralBoundary

def AtCompletion.geometric {A : CompleteSymbol (O v)} (I : ClassPair (A.art)⁻¹) :
    AtCompletion.LocalTrace A where
  inv := I.inv
  inj := I.inj
  artin a _ _ χ hc h ψ he := evaluation_geometric I a χ hc h ψ he

def LocalSymbols.ClassTraces (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] :=
  ∀ v : Place K, ClassPair (P.localMap (O v)).art⁻¹

def LocalSymbols.ClassTraces.finite {P : LocalSymbols.{u}} (I : P.ClassTraces K) :
    P.FiniteTraces K :=
  fun v ↦ AtCompletion.geometric (I v)

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end
