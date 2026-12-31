import Lean
import Verify
import PairedPrecisions


-- IndividualLevels
section





/-! # Independent Fermat observations without any loss of precision -/

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 373000
namespace TwistedTrace
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I] {c : I → G →* Fˣ}
    {a : G →* Matrix W W F}

theorem cancel_distinct {a b : G →* Fˣ} (h : b ≠ a) :
    ∑ g : G, Diamond.value a g⁻¹ * Diamond.value b g = 0 := by
  have hn : Diamond.value (a⁻¹*b) ≠ 1 := by
    intro he
    apply h
    have h' : a⁻¹*b = 1 := MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun he g)
    exact (inv_mul_eq_one.mp h').symm
  have eq (g : G) : Diamond.value a g⁻¹ * Diamond.value b g =
      Diamond.value (a⁻¹*b) g := by
    change (↑(a g⁻¹) : F) * ↑(b g) = ↑((a⁻¹*b) g)
    rw [map_inv,MonoidHom.mul_apply,MonoidHom.inv_apply,Units.val_mul]
  simp_rw [eq]
  exact sum_hom_units_eq_zero _ hn

def Resolves {R : Type w} [CommRing R] (A : G → Matrix I I R)
    (X : Matrix I I R) : Prop :=
  (∑ g : G, A g * X * A g⁻¹) = ∑ g : G, (X * A g⁻¹).trace • A g

theorem resolve_characters (hc : Function.Injective c) (X : Matrix I I F) :
    Resolves (fun g ↦ diagonal (fun i ↦ Diamond.value (c i) g)) X := by
  unfold Resolves
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,
    smul_eq_mul,Matrix.trace,Matrix.diag_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.diagonal_apply_eq,Finset.sum_mul]
    rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (g : G) (j : I) ↦
      X j j * Diamond.value (c j) g⁻¹ * Diamond.value (c i) g)]
    rw [Finset.sum_eq_single i]
    · exact sum_congr rfl fun g _ ↦ by ring
    · intro k _ hk
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum,cancel_distinct (hc.ne hk.symm),mul_zero]
    · simp
  · simp only [Matrix.diagonal_apply_ne _ hij,mul_zero,sum_const_zero]
    calc
      _ = X i j * ∑ g, Diamond.value (c j) g⁻¹ * Diamond.value (c i) g := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun g _ ↦ by ring
      _ = 0 := by rw [cancel_distinct (hc.ne hij),mul_zero]
theorem resolve_basis [CharZero F] [IsAlgClosed F]
    (h : Multiplicities (linear a) c) (hc : Function.Injective c) (X : Matrix W W F) :
    Resolves a X := by
  obtain ⟨U,L,hU,hL,e⟩ := h.matrices hc
  let D (g : G) := diagonal (fun i ↦ Diamond.value (c i) g)
  have le (g : G) : L * a g = D g * L := by
    calc
      _ = L * (a g * U) * L := by simp only [Matrix.mul_assoc,hU,Matrix.mul_one]
      _ = _ := by rw [e,← Matrix.mul_assoc,hL,Matrix.one_mul]
  have inv (M : Matrix W W F) : U * (L * M * U) * L = M := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.mul_assoc,hU,Matrix.mul_one]
  have inj : Function.Injective (fun M : Matrix W W F ↦ L * M * U) :=
    Function.LeftInverse.injective (g:=fun Y ↦ U * Y * L) inv
  have trans (g : G) : L * (a g * X * a g⁻¹) * U = D g * (L * X * U) * D g⁻¹ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,le]
    simp only [Matrix.mul_assoc,e,D]
  have tr (g : G) : (X * a g).trace = (L * X * U * D g).trace := by
    dsimp only [D]
    rw [Matrix.mul_assoc,← e,← Matrix.mul_assoc,Matrix.trace_mul_comm _ U,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,hU,Matrix.one_mul]
  unfold Resolves
  apply inj
  dsimp only
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [trans,Matrix.mul_smul,Matrix.smul_mul,le,Matrix.mul_assoc _ L U,hL,
    Matrix.mul_one,tr]
  exact resolve_characters hc (L * X * U)
theorem mapped {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : G → Matrix W W R) (X : Matrix W W R) :
    Resolves (fun t ↦ f.mapMatrix (A t)) (f.mapMatrix X) ↔
    f.mapMatrix (∑ g : G, A g * X * A g⁻¹) =
      f.mapMatrix (∑ g : G, (X * A g⁻¹).trace • A g) := by
  have sm (x : R) (M : Matrix W W R) :
      f.mapMatrix (x • M) = f x • f.mapMatrix M := by
    ext i j
    exact map_mul f x (M i j)
  have tr (M : Matrix W W R) : f M.trace = (f.mapMatrix M).trace := by
    simp only [Matrix.trace,map_sum]; rfl
  simp only [Resolves,map_sum,map_mul,sm,tr]

variable {r : G →* Matrix W W ℤ}

theorem resolve_integral [CharZero F] [IsAlgClosed F]
    (h : Multiplicities (linear (bettiAt F r)) c) (hc : Function.Injective c)
    (X : Matrix W W ℤ) : Resolves r X := by
  let f := Int.castRingHom F
  have hi : Function.Injective (f.mapMatrix (m:=W)) :=
    Matrix.map_injective (Int.cast_injective (α:=F))
  apply hi
  exact (mapped f r X).mp (resolve_basis h hc (f.mapMatrix X))

theorem resolve_mod [CharZero F] [IsAlgClosed F] {n : ℕ} [NeZero n]
    (h : Multiplicities (linear (bettiAt F r)) c) (hc : Function.Injective c)
    (X : Matrix W W (ZMod n)) : Resolves (fun t ↦ (Int.castRingHom (ZMod n)).mapMatrix (r t)) X := by
  let Y := X.map (fun x ↦ (x.val : ℤ))
  let f := Int.castRingHom (ZMod n)
  have e : f.mapMatrix Y = X := by
    ext i j
    change (((X i j).val : ℤ) : ZMod n) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← e]
  exact (mapped f r Y).mpr (congrArg f.mapMatrix (resolve_integral h hc Y))
open PadicInt
variable {p : ℕ} [Fact p.Prime]

theorem exact_precision [CharZero F] [IsAlgClosed F]
    (h : Multiplicities (linear (bettiAt F r)) c) (hc : Function.Injective c)
    (hp : ¬p ∣ Fintype.card G) (n : ℕ) : Precise r p n n := by
  refine ⟨le_rfl,?_⟩
  intro X hx
  let M := truncation p n X
  let A : G →* Matrix W W (ZMod (p^n)) :=
    (Int.castRingHom (ZMod (p^n))).mapMatrix.toMonoidHom.comp r
  have he (g : G) : (toZModPow n).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (r g)) =
      A g := FiniteMonodromy.extend_integer (toZModPow n) _
  have comm (g : G) : M * A g = A g * M := by
    have e := (hx g).1
    dsimp only [truncation] at e
    rw [map_mul,map_mul,he] at e
    exact e
  have tr (g : G) : trace (M * A g) = 0 := by
    have e (Y : Matrix W W ℤ_[p]) :
        toZModPow n Y.trace = ((toZModPow n).mapMatrix Y).trace := by
      simp only [Matrix.trace,map_sum]; rfl
    have hz := (hx g).2
    rw [e,map_mul,he] at hz
    exact hz
  have ev (g : G) : A g * M * A g⁻¹ = M := by
    rw [← comm,Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]
  have hr : Resolves A M := resolve_mod h hc M
  simp only [Resolves,ev,tr,zero_smul,sum_const_zero,sum_const,card_univ] at hr
  have hu : IsUnit (Fintype.card G : ZMod (p^n)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp).symm.pow_right n)
  exact hu.smul_eq_zero.mp (by rwa [Nat.cast_smul_eq_nsmul])
end TwistedTrace
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}
    {T : GK L → Matrix W W ℤ_[p]}

theorem same_precision (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n) (a : ℕ) : Precise r p a a := by
  have hd := label_bijective (α:=α) j hz
  apply exact_precision (hρ.multiplicities hd Dwork.Fermat.Characters.val all_survivors)
    (hd.injective.comp (fun _ _ e ↦ Dwork.Fermat.Characters.ext e))
  rw [Fintype.card_fun,hz.card_rootsOfUnity']
  exact fun e ↦ hp ((Fact.out : p.Prime).dvd_of_dvd_pow e)

/-- One finite cover at a time. Even the section action need not be
specified compatibly at different precisions. -/
def SingleSamples (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ) (p : ℕ) [Fact p.Prime]
    (Q : ∀ a, ∀ R : GK L → Matrix W W ℤ_[p], Sample P c B R a → Prop) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ x : GK L → Matrix W W ℤ_[p],
    ∃ Y : Sample P c B x a, D.fits r a x ∧ Q a x Y

theorem SingleSamples.pair (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n)
    {Q : ∀ a, ∀ R : GK L → Matrix W W ℤ_[p], Sample P c B R a → Prop}
    (h : SingleSamples D r P c B p Q)
    (hm : ∀ {a : ℕ} {x y : GK L → Matrix W W ℤ_[p]}
      (Y : Sample P c B x a) (e : ∀ g, truncation p a (y g) = truncation p a (x g)),
      Q a x Y → Q a y (Y.moveSection e)) :
    PairedSamples D r P c B p Q := by
  intro a b hab hb
  obtain ⟨y,Y,hy,-⟩ := h b hb
  refine ⟨y,⟨Y⟩,hy,?_⟩
  intro ha
  obtain ⟨x,X,hx,ht⟩ := h a ha
  have e := (same_precision hρ hz hp a).determine E ((Y.response hy).lower hab) (X.response hx)
  exact ⟨X.moveSection e,hm X e ht⟩
def SingleFibre (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) (J : Matrix W W ℤ)
    (q : GK L → ℤ_[p]) : Prop :=
  SingleSamples D r P c B p fun a x _ ↦ FibreLaw s J q a (fun g ↦ truncation p a (x g))

theorem SingleFibre.pair (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n)
    {s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop} {J : Matrix W W ℤ}
    {q : GK L → ℤ_[p]} (h : SingleFibre D r P c B s J q) : FibreSamples D r P c B s J q := by
  apply SingleSamples.pair E hρ hz hp h
  intro a x y Y e ht
  exact (congrArg (FibreLaw s J q a) (funext e)).mpr ht

def SingleRead (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (g : P.Γ) (A : Matrix W W ℤ_[p]) : Prop :=
  SingleSamples D r P c B p fun a _ Y ↦ ∀ v,
    P.identify g • Y.j v = Y.j (truncation p a A *ᵥ v)

theorem SingleRead.pair (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n)
    {g : P.Γ} {A : Matrix W W ℤ_[p]} (h : SingleRead D r P c B g A) :
    FiniteRead D r P c B g A :=
  SingleSamples.pair E hρ hz hp h (fun _ _ ht ↦ ht)
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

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
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

def OddOneFibre (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  SingleFibre V O.a C S.circles O.circleMatrix
    (fun g A B ↦ ∃ z b : Slots (labels D e) → rootsOfUnity D.m N,
      (∀ i, actOn g (Q.subfield (z i).val.val) = Q.subfield (b i).val.val) ∧
        O.a z = A ∧ O.a b = B) O.J.val (fun g ↦ ((epsilon L p g) ^ ((2:ℤ)-D.m)).val)

omit [NumberField N] in
theorem OddOneFibre.pair (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : OddOneFibre C S O Q p V) : OddFibre C S O Q p V :=
  SingleFibre.pair E O.ranks (anchor_primitive hz) hp h

def OddOneZero (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m, ∃ A,
    SingleRead V O.a C S.circles O.circleMatrix (C.sections.zero (Q.emb z.φ⁻¹)) A ∧
    O.zeroAt (p:=p) A hv

theorem OddOneZero.pair (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : OddOneZero C S O Q p V) : OddZero C S O Q p V := by
  intro z h₁ h₂
  obtain ⟨A,hA,ha⟩ := h z h₁ h₂
  exact ⟨A,hA.pair E O.ranks (anchor_primitive hz) hp,ha⟩
def OddOneMoving (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O)
    (hn : Nonreal N)
    (d : finrank L N = 2) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∃ A : Matrix O.W O.W ℤ_[p], SingleRead V O.a C S.circles O.circleMatrix (J.inside z.φ⁻¹) A ∧
            O.movingAt ht' r A

omit [NumberField N] in
theorem OddOneMoving.pair (E : Chebotarev L) (hp : ¬p ∣ D.m)
    {hn : Nonreal N} {d : finrank L N = 2}
    (h : OddOneMoving C S O Q p V hn d) : OddMoving C S O Q p V hn d := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro φ hv r
  obtain ⟨A,hd,hf⟩ := h w Q' hH hK hs z hx φ hv r
  exact ⟨A,hd.pair E O.ranks (anchor_primitive hz) hp,hf⟩
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

def EvenOneFibre (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) : Prop :=
  SingleFibre Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val)
    (fun g A H ↦ (A = C.J ∧ H = C.J) ∨ ∃ d b : diagonals m (AlgebraicClosure K),
      Coordinates g d b ∧ C.a d = A ∧ C.a b = H) C.Q.val (fun g ↦ ((epsilon K p g) ^ ((2:ℤ)-m)).val)

theorem EvenOneFibre.pair (E : Chebotarev K) (hω : IsPrimitiveRoot ω m) (hp : ¬p ∣ m)
    (h : EvenOneFibre P U₀ p B₀ Z₀) : EvenFibre P U₀ p B₀ Z₀ :=
  SingleFibre.pair E B₀.ranks (Betti.chosen_primitive hω) hp h
def EvenOneMoving (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∃ D : Matrix C.W C.W ℤ_[p], SingleRead Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val)
              (P.sections.path Y x hx z.φ⁻¹) D ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem EvenOneMoving.pair (E : Chebotarev K) (hp : ¬p ∣ m)
    {hω : IsPrimitiveRoot ω m} (h : EvenOneMoving P U₀ p B₀ Z₀ hω) :
    EvenMoving P U₀ p B₀ Z₀ hω := by
  intro L _ _ _ Y hr x hx z hv a
  obtain ⟨D,hd,hf⟩ := h Y hr x hx z hv a
  exact ⟨D,hd.pair E B₀.ranks (Betti.chosen_primitive hω) hp,hf⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

inductive EvenIndividual (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenOneFibre (s₀.line K m) U p (Y.entire hω) Z ∧
        EvenOneMoving (s₀.line K m) U p (Y.entire hω) Z hω ∧
        EvenPeriods (s₀.line K m) U p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenIndividual.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    (Chebotarev K) → EvenIndividual P s₀ M m K ι ht dim ho he →
    EvenPairs P s₀ M m K ι ht dim ho he := by
  rintro E ⟨Y,U,hω,hd,h,H⟩
  refine .sheaves Y U hω hd h ?_
  intro p fp hp hm
  obtain ⟨Z,hZ,hX,hP⟩ := H p hp hm
  exact ⟨Z,hZ.pair E hω hm,hX.pair E hm,hP⟩

def EvenFromIndividual (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenIndividual Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromIndividual.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromIndividual s₀ M) (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    EvenFromPairs s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenIndividual.restrict _ _ _ _ _ _ _ _ _ _ (E K) hQ.2⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

inductive OddIndividual (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddOneFibre (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddOneZero (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddOneMoving (s₀.line L D.m) R (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddOneFibre (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddOneZero (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddOneMoving (s₀.line L D.m) R (Y.ops hz) Q ℓ Z hn d ∧
        OddPeriods (s₀.line L D.m) R (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddIndividual.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    Chebotarev L → OddIndividual R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddPairs R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro E ⟨R,Y,hb,hp,hi,h₂,H⟩
  refine .sheaves R Y hb hp hi ?_ ?_
  · obtain ⟨Z,hZ,hf,hs⟩ := h₂
    have hu : ¬2 ∣ D.m := fun he ↦ Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr he)
    exact ⟨Z,hZ.pair E hu,hf.pair E hu,hs.pair E hu⟩
  · obtain ⟨C,hC,b,h₁⟩ := H
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ fp hℓ hdim hsplit
    obtain ⟨Z,hZ,hf,hs,hw⟩ := h₁ ℓ hℓ hdim hsplit
    have hu : ¬ℓ ∣ D.m := by
      intro he
      have hl : ℓ ∣ ℓ-1 := he.trans hsplit
      have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) hl
      omega
    exact ⟨Z,hZ.pair E hu,hf.pair E hu,hs.pair E hu,hw⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromIndividual (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddIndividual F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromIndividual.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromIndividual T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromPairs T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddIndividual.restrict _ _ _ _ _ _ _ _ _ _ _ (E L) (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromIndividual (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (e : RealCohomology.IntegralPencil.EvenFromIndividual.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_individual_levels : Boston.Inertial.{u,u} :=
  torsion_from_paired_precisions d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_individual_levels : Boston.FiniteImage.{u,u} :=
  away_from_paired_precisions d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_individual_levels : Boston.FullResults.{u} :=
  statements_from_paired_precisions d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_individual_levels : Deformation.FullWittCorollary.{u} :=
  witt_from_paired_precisions d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

end BUFM.PositiveBG

end



end


-- LabelledFibres
section





/-! # Recovery of each finite comparison from labelled fibres -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}
    {T : GK L → Matrix W W ℤ_[p]}

def FrobTest (D : Observations L (α → rootsOfUnity n K) W) (g : GK L) : Prop :=
  g = D.τ ∨ ∃ z : Frobenius L, z.v ∉ D.exceptional ∧ z.φ⁻¹ ∈ D.U ∧ z.φ⁻¹ = g

omit [Fintype α] [NeZero n] [Fintype W] [DecidableEq W] in
theorem extendTests (E : Chebotarev L) {f : GK L → Prop}
    (closed : IsClosed {g | f g}) (mul : ∀ g h, f g → f h → f (g*h))
    (h : ∀ g, FrobTest D g → f g) (g : GK L) : f g := by
  have hu (y : GK L) (hy : y ∈ D.U) : f y := by
    by_contra hn
    obtain ⟨z,hz,hg,he⟩ := E.geometric D.finite (D.opened.inter closed.isOpen_compl) ⟨y,hy,hn⟩
    exact he (h _ (.inr ⟨z,hz,hg,rfl⟩))
  rcases D.cover g with hg|hg
  · exact hu g hg
  simpa only [mul_inv_cancel_left] using mul D.τ _ (h _ (.inl rfl)) (hu _ hg)

structure Labelled (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (p : ℕ) [Fact p.Prime] (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  j : (W → ZMod (p^a)) ≃ (fibre (chosen L m)).obj (GroundLine.changeBase p (chosen L m) V)
  circle : ∀ i v, P.identify (c i).val • j v =
    j ((Int.castRingHom (ZMod (p^a))).mapMatrix (B i) *ᵥ v)

attribute [instance] Labelled.ring Labelled.alg Labelled.finite Labelled.flat Labelled.etale

abbrev Labelled.perm (Y : Labelled P c B p a) :=
  (permutations P Y.j).comp P.sections.zero

def Labelled.columns (Y : Labelled P c B p a) (g : GK L) :
    Matrix W W (ZMod (p^a)) := Recovered.columns (Y.perm g)

theorem Labelled.lc (Y : Labelled P c B p a) : IsLocallyConstant Y.perm :=
  (permutations_lc Y.j).comp_continuous P.sections.cont

def Labelled.linear (Y : Labelled P c B p a) (g : GK L) : Prop :=
  ∀ v, Y.perm g v = Y.columns g *ᵥ v

omit [Fintype α] [NeZero n] in
theorem Labelled.extend (Y : Labelled P c B p a) (E : Chebotarev L)
    (h : ∀ g, FrobTest D g → Y.linear g) (g : GK L) : Y.linear g := by
  refine extendTests E ?_ ?_ h g
  · have hc := (Y.lc.comp (fun σ ↦ ∀ v, σ v = Recovered.columns σ *ᵥ v)).isClosed_fiber True
    simpa only [eq_iff_iff,iff_true] using hc
  · intro k z hk hz v
    have e (w) : Y.perm (k*z) w = (Y.columns k * Y.columns z) *ᵥ w := by
      rw [map_mul,Equiv.Perm.mul_apply,hz w,hk,mulVec_mulVec]
    rw [Labelled.columns,Recovered.columns_of_matrix e,e]
def Labelled.lifts (Y : Labelled P c B p a) (g : GK L) : Matrix W W ℤ_[p] :=
  (Y.columns g).map (fun x ↦ (x.val : ℤ_[p]))

theorem Labelled.reduce (Y : Labelled P c B p a) (g : GK L) :
    truncation p a (Y.lifts g) = Y.columns g := by
  ext i j
  change toZModPow a ((Y.columns g i j).val : ℤ_[p]) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

def Labelled.asSample (Y : Labelled P c B p a) (h : ∀ g, Y.linear g) :
    Sample P c B Y.lifts a where
  V := Y.V
  j := Y.j
  zero g v := by
    change _ = Y.j (truncation p a (Y.lifts g) *ᵥ v)
    rw [Y.reduce,← h g v]
    exact (permutations_apply Y.j _ _).symm
  circle := Y.circle

/-- Matrix conditions on permutations in the finite fibre. -/
def Labelled.observed (Y : Labelled P c B p a)
    (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ) : Prop :=
  (∀ g, FrobTest D g → Y.linear g) ∧
    Y.columns D.τ = (Int.castRingHom (ZMod (p^a))).mapMatrix D.betti ∧
    ∀ z : Frobenius L, z.v ∉ D.exceptional → z.φ⁻¹ ∈ D.U → ∀ t,
      let A := (Int.castRingHom (ZMod (p^a))).mapMatrix (r t)
      Commute (Y.columns z.φ⁻¹) A ∧ (Y.columns z.φ⁻¹ * A).trace = (D.values z t : ZMod (p^a))

omit [Fintype α] [NeZero n] in
theorem Labelled.fits {Y : Labelled P c B p a} (h : Y.observed D r) : D.fits r a Y.lifts := by
  refine ⟨?_,?_⟩
  · rw [Y.reduce,h.2.1]
    exact (FiniteMonodromy.extend_integer (toZModPow a) _).symm
  intro z hz hg t
  have e (A : Matrix W W ℤ_[p]) :
      toZModPow a A.trace = (truncation p a A).trace := by simp only [Matrix.trace,map_sum]; rfl
  have ei (A : Matrix W W ℤ) : truncation p a ((Int.castRingHom ℤ_[p]).mapMatrix A) =
      (Int.castRingHom (ZMod (p^a))).mapMatrix A := FiniteMonodromy.extend_integer _ _
  dsimp only
  rw [e,map_mul,map_mul,Y.reduce,ei,map_intCast]
  exact h.2.2 z hz hg t
def ObservedRead (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (g : P.Γ) (A : Matrix W W ℤ_[p]) : Prop :=
  ∀ a, 0 < a → ∃ Y : Labelled P c B p a, Y.observed D r ∧
    ∀ v, P.identify g • Y.j v = Y.j (truncation p a A *ᵥ v)

omit [Fintype α] [NeZero n] in
theorem ObservedRead.matrices (E : Chebotarev L)
    {g : P.Γ} {A : Matrix W W ℤ_[p]} (h : ObservedRead D r P c B g A) :
    SingleRead D r P c B g A := by
  intro a ha
  obtain ⟨Y,hy,hY⟩ := h a ha
  exact ⟨Y.lifts,Y.asSample (Y.extend E hy.1),Labelled.fits hy,hY⟩
theorem Labelled.multiply (Y : Labelled P c B p a) (h : ∀ g, Y.linear g) (s t : GK L) :
    Y.columns (s*t) = Y.columns s * Y.columns t := by
  apply Recovered.columns_of_matrix
  intro v
  rw [map_mul,Equiv.Perm.mul_apply,h t v,h s,mulVec_mulVec]

/-- Continuity and composition for the index action. -/
structure Covariant (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) : Prop where
  opened : ∀ A B, IsOpen {g | s g A B}
  comp : ∀ g h A B, s (g*h) A B → ∃ H, s h A H ∧ s g H B

def atElement (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) (J : Matrix W W ℤ)
    (q : GK L → ℤ_[p]) (g : GK L) (X : Matrix W W (ZMod (p^a))) : Prop :=
  (∀ A H, s g A H → X * (Int.castRingHom _).mapMatrix A =
    (Int.castRingHom _).mapMatrix H * X) ∧
  ∀ x y : W → ZMod (p^a), (X *ᵥ x) ⬝ᵥ
    ((Int.castRingHom _).mapMatrix J *ᵥ (X *ᵥ y)) =
      toZModPow a (q g) * (x ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ y))

variable {s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop} {J : Matrix W W ℤ}
    {q : GK L →* ℤ_[p]}

omit [NumberField L] in
theorem atElement.mul (hs : Covariant s) {g h : GK L} {X Y : Matrix W W (ZMod (p^a))}
    (hg : atElement s J q g X) (hh : atElement s J q h Y) :
    atElement s J q (g*h) (X*Y) := by
  constructor
  · intro A B e
    obtain ⟨H,eh,eg⟩ := hs.comp g h A B e
    rw [Matrix.mul_assoc,hh.1 _ _ eh,← Matrix.mul_assoc,hg.1 _ _ eg,Matrix.mul_assoc]
  · intro x y
    rw [← mulVec_mulVec,← mulVec_mulVec,hg.2,hh.2,map_mul,map_mul,mul_assoc]
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}
    {T : GK L → Matrix W W ℤ_[p]}

variable {s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop} {J : Matrix W W ℤ}
    {q : GK L →* ℤ_[p]}

omit [NumberField L] in
theorem atElement.closed (hs : Covariant s) (hq : Continuous q)
    {X : GK L → Matrix W W (ZMod (p^a))} (hX : IsLocallyConstant X) :
    IsClosed {g : GK L | atElement s J q g (X g)} := by
  let t (g : GK L) := toZModPow a (q g)
  have ht : IsLocallyConstant t := (CharacterPair.digits a).comp_continuous hq
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro g hg
  change ¬ atElement s J q g (X g) at hg
  let U := {k | X k = X g} ∩ {k | t k = t g}
  have ho : IsOpen U := (hX.isOpen_fiber _).inter (ht.isOpen_fiber _)
  have hu : g ∈ U := ⟨rfl,rfl⟩
  by_cases h : ∀ A B, s g A B → X g * (Int.castRingHom _).mapMatrix A =
        (Int.castRingHom _).mapMatrix B * X g
  · refine ⟨U,?_,ho,hu⟩
    rintro k ⟨hk,he⟩ H
    refine hg ⟨h,?_⟩
    intro x y
    have eq := H.2 x y
    change X k = X g at hk
    change toZModPow a (q k) = toZModPow a (q g) at he
    rwa [hk,he] at eq
  · push_neg at h
    obtain ⟨A,B,e,hh⟩ := h
    refine ⟨U ∩ {k | s k A B},?_,ho.inter (hs.opened A B),hu,e⟩
    intro k hk H
    apply hh
    rw [← show X k = X g from hk.1.1]
    exact H.1 _ _ hk.2
def ObservedFibre (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) (J : Matrix W W ℤ)
    (q : GK L → ℤ_[p]) : Prop :=
  ∀ a, 0 < a → ∃ Y : Labelled P c B p a, Y.observed D r ∧
    ∀ g, FrobTest D g → atElement s J q g (Y.columns g)

omit [Fintype α] [NeZero n] in
theorem ObservedFibre.matrices (E : Chebotarev L) (hs : Covariant s) (hq : Continuous q)
    (h : ObservedFibre D r P c B s J q) : SingleFibre D r P c B s J q := by
  intro a ha
  obtain ⟨Y,hY,hy⟩ := h a ha
  have hlin := Y.extend E hY.1
  refine ⟨Y.lifts,Y.asSample hlin,Labelled.fits hY,?_⟩
  have hall : ∀ g, atElement s J q g (Y.columns g) :=
    extendTests E (atElement.closed hs hq (Y.lc.comp Recovered.columns))
      (fun g h hg hh ↦ by rw [Y.multiply hlin]; exact atElement.mul hs hg hh) hy
  have he : (fun g ↦ truncation p a (Y.lifts g)) = Y.columns := funext Y.reduce
  change FibreLaw s J q a (fun g ↦ truncation p a (Y.lifts g))
  rw [he]
  exact ⟨fun g ↦ (hall g).1,fun g ↦ (hall g).2⟩
def cupFactor (L : Type u) [Field L] (m p : ℕ) [Fact p.Prime] : GK L →* ℤ_[p] where
  toFun g := ((epsilon L p g) ^ ((2:ℤ)-m)).val
  map_one' := by rw [map_one,_root_.one_zpow]; rfl
  map_mul' g h := by rw [map_mul,mul_zpow]; rfl

omit [NeZero m] [NumberField L] in
theorem cupFactor.continuous : Continuous (cupFactor L m p) :=
  Units.continuous_val.comp ((epsilon_continuous L (p:=p)).zpow ((2:ℤ)-m))

def transports {β : Type u} {ι : Type v} (v : β → ι → AlgebraicClosure L)
    (f : β → Matrix W W ℤ) (g : GK L) (A B : Matrix W W ℤ) : Prop :=
  ∃ z w, (∀ i,actOn g (v z i) = v w i) ∧ f z = A ∧ f w = B

omit [NumberField L] [Fintype W] [DecidableEq W] in
theorem transports.covariant {β : Type u} {ι : Type v} [Fintype ι]
    (v : β → ι → AlgebraicClosure L) (f : β → Matrix W W ℤ)
    (ex : ∀ g : GK L, ∀ z, ∃ w, ∀ i,actOn g (v z i) = v w i) :
    Covariant (transports v f) := by
  constructor
  · intro A H
    apply isOpen_iff_forall_mem_open.mpr
    rintro g ⟨z,w,he,rfl,rfl⟩
    refine ⟨{k | ∀ i,actOn k (v z i) = v w i},fun k hk ↦ ⟨z,w,hk,rfl,rfl⟩,?_,he⟩
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦ (NormSymbol.radical_lc _).isOpen_fiber _
  · rintro g h A H ⟨z,w,e,rfl,rfl⟩
    obtain ⟨k,ek⟩ := ex h z
    refine ⟨f k,⟨z,k,ek,rfl,rfl⟩,⟨k,w,fun i ↦ ?_,rfl,rfl⟩⟩
    rw [← ek i]
    exact e i

omit [NumberField L] [Fintype W] [DecidableEq W] in
theorem Covariant.extra (hs : Covariant s) (J : Matrix W W ℤ) :
    Covariant (fun g A H ↦ (A = J ∧ H = J) ∨ s g A H) := by
  constructor
  · intro A H
    exact (isOpen_const).union (hs.opened A H)
  · rintro g h A H (⟨rfl,rfl⟩|e)
    · exact ⟨_,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨B,hb,bh⟩ := hs.comp g h A H e
    exact ⟨B,.inr hb,.inr bh⟩
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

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
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

def OddObservedFibre (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  ObservedFibre V O.a C S.circles O.circleMatrix
    (fun g A B ↦ ∃ z b : Slots (labels D e) → rootsOfUnity D.m N,
      (∀ i, actOn g (Q.subfield (z i).val.val) = Q.subfield (b i).val.val) ∧
        O.a z = A ∧ O.a b = B) O.J.val (fun g ↦ ((epsilon L p g) ^ ((2:ℤ)-D.m)).val)

omit [NumberField N] in
theorem OddObservedFibre.matrices (E : Chebotarev L)
    (h : OddObservedFibre C S O Q p V) : OddOneFibre C S O Q p V := by
  apply ObservedFibre.matrices E _ (cupFactor.continuous (m:=D.m) (p:=p) (L:=L)) h
  apply transports.covariant
      (fun (z : Slots (labels D e) → rootsOfUnity D.m N) i ↦ Q.subfield (z i).val.val) O.a
  intro g z
  have exists_root (i) : ∃ b : rootsOfUnity D.m N, actOn g (Q.subfield (z i).val.val) =
      Q.subfield b.val.val := by
    have hp : (actOn g (Q.subfield (z i).val.val)) ^ D.m = 1 := by
      rw [← map_pow,← map_pow,← Units.val_pow_eq_pow_val,(z i).property,Units.val_one,map_one,map_one]
    obtain ⟨b,hb⟩ := lift_coordinate hz (f:=Q.subfield.toRingHom) Q.subfield.injective hp
    exact ⟨b,hb.symm⟩
  choose b hb using exists_root
  exact ⟨b,hb⟩

def OddObservedZero (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m, ∃ A,
    ObservedRead V O.a C S.circles O.circleMatrix (C.sections.zero (Q.emb z.φ⁻¹)) A ∧
    O.zeroAt (p:=p) A hv

theorem OddObservedZero.matrices (E : Chebotarev L)
    (h : OddObservedZero C S O Q p V) : OddOneZero C S O Q p V := by
  intro z h₁ h₂
  obtain ⟨A,hA,ha⟩ := h z h₁ h₂
  exact ⟨A,hA.matrices E,ha⟩

def OddObservedMoving (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O)
    (hn : Nonreal N)
    (d : finrank L N = 2) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∃ A : Matrix O.W O.W ℤ_[p], ObservedRead V O.a C S.circles O.circleMatrix (J.inside z.φ⁻¹) A ∧
            O.movingAt ht' r A

omit [NumberField N] in
theorem OddObservedMoving.matrices (E : Chebotarev L)
    {hn : Nonreal N} {d : finrank L N = 2}
    (h : OddObservedMoving C S O Q p V hn d) : OddOneMoving C S O Q p V hn d := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro φ hv r
  obtain ⟨A,hd,hf⟩ := h w Q' hH hK hs z hx φ hv r
  exact ⟨A,hd.matrices E,hf⟩
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

def EvenObservedFibre (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) : Prop :=
  ObservedFibre Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val)
    (fun g A H ↦ (A = C.J ∧ H = C.J) ∨ ∃ d b : diagonals m (AlgebraicClosure K),
      Coordinates g d b ∧ C.a d = A ∧ C.a b = H) C.Q.val (fun g ↦ ((epsilon K p g) ^ ((2:ℤ)-m)).val)

theorem EvenObservedFibre.matrices (E : Chebotarev K) (ht : RootTrace m K)
    (h : EvenObservedFibre P U₀ p B₀ Z₀) : EvenOneFibre P U₀ p B₀ Z₀ := by
  apply ObservedFibre.matrices E _ (cupFactor.continuous (m:=m) (p:=p) (L:=K)) h
  apply Covariant.extra
  apply transports.covariant (fun (d : diagonals m (AlgebraicClosure K)) i ↦ (d.val i).val.val) C.a
  intro g z
  rcases coordinates ht g with he | he
  · exact ⟨z,he z⟩
  exact ⟨z⁻¹,he z⟩
def EvenObservedMoving (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∃ D : Matrix C.W C.W ℤ_[p], ObservedRead Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val)
              (P.sections.path Y x hx z.φ⁻¹) D ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem EvenObservedMoving.matrices (E : Chebotarev K)
    {hω : IsPrimitiveRoot ω m} (h : EvenObservedMoving P U₀ p B₀ Z₀ hω) :
    EvenOneMoving P U₀ p B₀ Z₀ hω := by
  intro L _ _ _ Y hr x hx z hv a
  obtain ⟨D,hd,hf⟩ := h Y hr x hx z hv a
  exact ⟨D,hd.matrices E,hf⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

inductive EvenObserved (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenObservedFibre (s₀.line K m) U p (Y.entire hω) Z ∧
        EvenObservedMoving (s₀.line K m) U p (Y.entire hω) Z hω ∧
        EvenPeriods (s₀.line K m) U p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenObserved.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    (Chebotarev K) → EvenObserved P s₀ M m K ι ht dim ho he →
    EvenIndividual P s₀ M m K ι ht dim ho he := by
  rintro E ⟨Y,U,hω,hd,h,H⟩
  refine .sheaves Y U hω hd h ?_
  intro p fp hp hm
  obtain ⟨Z,hZ,hX,hP⟩ := H p hp hm
  exact ⟨Z,hZ.matrices E ht,hX.matrices E,hP⟩

def EvenFromObserved (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenObserved Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromObserved.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromObserved s₀ M) (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    EvenFromIndividual s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenObserved.restrict _ _ _ _ _ _ _ _ _ _ (E K) hQ.2⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

inductive OddObserved (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddObservedZero (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddObservedMoving (s₀.line L D.m) R (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddObservedZero (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddObservedMoving (s₀.line L D.m) R (Y.ops hz) Q ℓ Z hn d ∧
        OddPeriods (s₀.line L D.m) R (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddObserved.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    Chebotarev L → OddObserved R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddIndividual R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro E ⟨R,Y,hb,hp,hi,h₂,H⟩
  refine .sheaves R Y hb hp hi ?_ ?_
  · obtain ⟨Z,hZ,hf,hs⟩ := h₂
    exact ⟨Z,hZ.matrices E,hf.matrices E,hs.matrices E⟩
  · obtain ⟨C,hC,b,h₁⟩ := H
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ fp hℓ hdim hsplit
    obtain ⟨Z,hZ,hf,hs,hw⟩ := h₁ ℓ hℓ hdim hsplit
    exact ⟨Z,hZ.matrices E,hf.matrices E,hs.matrices E,hw⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromObserved (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddObserved F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromObserved.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromObserved T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromIndividual T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddObserved.restrict _ _ _ _ _ _ _ _ _ _ _ (E L) (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromObserved (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (e : RealCohomology.IntegralPencil.EvenFromObserved.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_labelled_fibres : Boston.Inertial.{u,u} :=
  torsion_from_individual_levels d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_labelled_fibres : Boston.FiniteImage.{u,u} :=
  away_from_individual_levels d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_labelled_fibres : Boston.FullResults.{u} :=
  statements_from_individual_levels d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_labelled_fibres : Deformation.FullWittCorollary.{u} :=
  witt_from_individual_levels d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

end BUFM.PositiveBG

end



end
