import CoreBatch00200
import CoreBatch00201
import BUFM.PairedTranspose
import CoreBatch00190
import BUFM.RealLift
import CoreBatch00101
import CoreBatch00202
import CoreBatch00122
import BUFM.FiniteCharacters
import Mathlib.RingTheory.ClassGroup
import BUFM.IntertwiningFlags
import BUFM.Regular
import BUFM.OrdinaryPlace
import BUFM.RootRectangle


-- Positive.PairedEquation
section




/-! # The exchange form and the outer summands -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PairedModel HalfAction Pattern Dwork.Correction
variable {G C : Type u} [Group G] [Group C]
    {ι ω D R : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [CommRing D] [IsLocalRing D] [Finite (ResidueField D)] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {τ : G ≃* G} {Λ : G →* Matrix ι ι D}
    {η : G →* Dˣ} {f : ResidueField D →+* ResidueField R}
    {j : C →* G} {σ : C → C} {r : C →* GL (Rows ι ω) R} {q : GL (Rows ι ω) R}

variable {H : Subgroup G} [H.Normal] {c : G}

abbrev pairRep (ω : Type u) [Fintype ω] [DecidableEq ω] (Λ : G →* Matrix ι ι D)
    (τ : G ≃* G) (η : G →* Dˣ) : G →* GL (Rows ι ω) D := (matrix ω Λ τ η).toHomUnits

omit [IsLocalRing D] [Finite (ResidueField D)] [H.Normal] in
theorem exchange_equation (Λ : G →* Matrix ι ι D)
    (e : Multiplier H τ η ω) (ha : ∀ g, τ (τ g) = g) :
    Equation τ (pairRep ω Λ τ η) exchangeUnit η := by
  intro g
  let w := matrix ω Λ τ η
  have hp : (perm PairedModel.flip : Matrix (Rows ι ω) (Rows ι ω) D) *
      perm PairedModel.flip = 1 := perm_reverse _
  change w (τ g) * perm PairedModel.flip * (w g)ᵀ = (η g).val • perm PairedModel.flip
  have he : w (τ g) = (η g).val • mirror (w g⁻¹) := pairing ha e.fixed e.middle _
  rw [he,mirror_perm,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ _ (perm _),
    hp,Matrix.mul_one,Matrix.mul_assoc,← transpose_mul,← map_mul,mul_inv_cancel,
    map_one,transpose_one,Matrix.mul_one]

omit [IsLocalRing D] [Finite (ResidueField D)] [H.Normal] in
theorem alternating_equation (Λ : G →* Matrix ι ι D)
    (e : Multiplier H τ η ω) (hc : c*c = 1)
    (ht : ∀ g, τ g = c*g*c⁻¹) (ho : η c = -1) :
    let w := pairRep ω Λ τ η
    let J := w c * exchangeUnit
    Equation id w J η ∧ J.valᵀ = -J.val := by
  have he : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have ha : ∀ g, τ (τ g) = g := by
    intro g
    rw [ht,ht,he,← mul_assoc c,← mul_assoc c,hc,one_mul,mul_assoc,hc,mul_one]
  have h := exchange_equation Λ e ha
  refine ⟨h.switch ?_, h.alternating hc (by rw [ht,hc,he,one_mul]) ho flip_symmetric⟩
  intro g
  rw [ht,he,← mul_assoc,← mul_assoc,hc,one_mul]
  rfl

end BUFM.PositiveBG

end
end


-- Positive.OddTarget
section



/-! # The actual residual target for odd residue characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PairedModel HalfAction Pattern Dwork.Correction
variable {G C : Type u} [Group G] [Group C]
    {ι ω D R : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [CommRing D] [IsLocalRing D] [Finite (ResidueField D)] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {τ : G ≃* G} {Λ : G →* Matrix ι ι D}
    {η : G →* Dˣ} {f : ResidueField D →+* ResidueField R}
    {j : C →* G} {σ : C → C} {r : C →* GL (Rows ι ω) R} {q : GL (Rows ι ω) R}

variable {H : Subgroup G} [H.Normal] {c : G}

abbrev pairedBar (ω : Type u) [Fintype ω] [DecidableEq ω] (Λ : G →* Matrix ι ι D)
    (τ : G ≃* G) (η : G →* Dˣ) : G →* GL (Rows ι ω) (ResidueField D) :=
  (GeneralLinearGroup.map (n := Rows ι ω) (residue D)).comp (pairRep ω Λ τ η)

abbrev alternatingBar (ω : Type u) [Fintype ω] [DecidableEq ω] (Λ : G →* Matrix ι ι D)
    (τ : G ≃* G) (η : G →* Dˣ) (c : G) :=
  pairedBar ω Λ τ η c * exchangeUnit

omit [Finite (ResidueField D)] [H.Normal] in
theorem odd_target (Λ : G →* Matrix ι ι D)
    (e : Multiplier H τ η ω) (hc : c*c = 1)
    (ht : ∀ g, τ g = c*g*c⁻¹) (ho : η c = -1) (h₂ : (2 : ResidueField D) ≠ 0) :
    let w := pairedBar ω Λ τ η
    let J := alternatingBar ω Λ τ η c
    Equation id w J ((Units.map (residue D).toMonoidHom).comp η) ∧
      J.valᵀ = -J.val ∧ ∀ i, J.val i i = 0 := by
  have h := alternating_equation Λ e hc ht ho
  have he : GeneralLinearGroup.map (residue D) (pairRep ω Λ τ η c * exchangeUnit) =
      alternatingBar ω Λ τ η c := by
    rw [map_mul,alternatingBar]
    refine congrArg (pairedBar ω Λ τ η c * ·) ?_
    apply Units.ext
    ext i j
    change residue D (perm PairedModel.flip i j) = perm PairedModel.flip i j
    simp only [perm,Matrix.of_apply,apply_ite (residue D),map_one,map_zero]
  have hh := h.1.extend (residue D)
  have hs := skew_extend h.2 (residue D)
  rw [he] at hh hs
  exact ⟨hh,hs,even_skew h₂ hs⟩

omit [Finite (ResidueField D)] in
theorem pairedBar_mat (x : G) : (pairedBar ω Λ τ η x).val =
    reductionOf (matrix ω Λ τ η) x := rfl

end BUFM.PositiveBG

end
end


-- Positive.OddLattice
section



/-! # An integral symplectic lift gives the required CM lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PairedModel HalfAction Pattern Dwork.Correction
variable {G C : Type u} [Group G] [Group C]
    {ι ω D R : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [CommRing D] [IsLocalRing D] [Finite (ResidueField D)] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {τ : G ≃* G} {Λ : G →* Matrix ι ι D}
    {η : G →* Dˣ} {f : ResidueField D →+* ResidueField R}
    {j : C →* G} {σ : C → C} {r : C →* GL (Rows ι ω) R} {q : GL (Rows ι ω) R}

open Isobaric
variable {T : Type u} [Group T] {a : T →* G} {s : C →* T} {x : T}
    {w : T →* GL (Rows ι ω) R} {A : GL (Rows ι ω) R} {θ : T →* Rˣ}

structure SymplecticLift (Λ : G →* Matrix ι ι D) (τ : G ≃* G) (η : G →* Dˣ)
    (f : ResidueField D →+* ResidueField R) (a : T →* G) (x : T)
    (w : T →* GL (Rows ι ω) R) (A : GL (Rows ι ω) R) (θ : T →* Rˣ) : Prop where
  equation : Equation id w A θ
  alternating : A.valᵀ = -A.val
  odd : θ x = -1
  multiplier : ∀ y, residue R (θ y).val = f (residue D (η (a y)).val)
  rep : ∀ y, (residue R).mapMatrix (w y).val = f.mapMatrix (pairedBar ω Λ τ η (a y)).val
  form : (residue R).mapMatrix A.val = f.mapMatrix (alternatingBar ω Λ τ η (a x)).val

omit [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField D)] in
theorem SymplecticLift.exchange (d : SymplecticLift Λ τ η f a x w A θ) (hx : x*x = 1) :
    (residue R).mapMatrix (w x * A).val = f.mapMatrix (exchangeUnit : GL (Rows ι ω) (ResidueField D)).val := by
  rw [Units.val_mul,map_mul,d.rep,d.form,← map_mul,alternatingBar,← Units.val_mul,
    ← mul_assoc,← map_mul,← map_mul,hx,map_one,map_one,one_mul]

theorem SymplecticLift.lattice (d : SymplecticLift Λ τ η f a x w A θ) (hx : x*x = 1)
    (hs : ∀ y, s (σ y) * x = x * s y)
    (m : PrincipalRoot (seedFactor f η a / θ)) :
    OriginLattice Λ τ η f (a.comp s) σ
      ((Dwork.Correction.twist w m.r).comp s) (w x * A) := by
  have h := d.equation.switch (τ := fun g ↦ x*g*x⁻¹) (c := x) (fun g ↦ by
    rw [mul_assoc,inv_mul_cancel,mul_one]; rfl)
  have he : ∀ g, m.r (x*g*x⁻¹) = m.r g := by
    intro g
    rw [map_mul,map_mul,map_inv,mul_comm (m.r x),mul_assoc,mul_inv_cancel,mul_one]
  have hq := (principal_equation m h he).restrict s
    (σ₀ := σ) (fun g ↦ (eq_mul_inv_iff_mul_eq).mpr (hs g))
  rw [seedFactor_comp] at hq
  refine ⟨hq,d.equation.symmetric hx rfl d.odd d.alternating,d.exchange hx,?_⟩
  intro g
  rw [MonoidHom.comp_apply,principal_mat,d.rep,pairedBar_mat]
  rfl

end BUFM.PositiveBG

end
end


-- Positive.OddRankSign
section




/-! # The real sign and the parity of the doubled rank -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes PairedModel InductionDomain

theorem odd_signed_power {D : Type u} [CommRing D] {n : ℕ} (h : Even n) :
    (-1 : Dˣ) ^ ((1 : ℤ) - n) = -1 := by
  rw [zpow_sub,zpow_one,zpow_natCast,h.neg_one_pow,inv_one,mul_one]

theorem doubled_card (ι ω : Type u) [Fintype ι] [Fintype ω] [IsEmpty ω] :
    Even (Fintype.card (Rows ι ω)) := by
  simp only [Rows,Fintype.card_sum,Fintype.card_of_isEmpty (α := ω),zero_add]
  exact ⟨_,rfl⟩

theorem odd_residue_sign {G F R : Type u} [Group G] [Field F] [NumberField F]
    {p n : ℕ} [Fact p.Prime] [CommRing R] [CharP R p]
    (h : Even n) {j : G →* GK F} {c : G} {φ : F →+* ℂ}
    (hc : RealLift φ (j c)) : oddChar p n R j c = -1 := by
  let f := ZMod.castHom (show p ∣ p^1 by simp) R
  have ht : Units.map f.toMonoidHom (digit F p (j c)) = -1 := by
    apply Units.ext
    change f (PadicInt.toZModPow 1 (epsilon F p (j c)).val) = (-1 : R)
    rw [hc.cyclo p,map_neg,map_one,map_neg,map_one]
  change (Units.map f.toMonoidHom (digit F p (j c))) ^ ((1 : ℤ) - n) = -1
  rw [ht,odd_signed_power h]

theorem odd_residue_two {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hp : p ≠ 2) : (2 : k) ≠ 0 := by
  have h : ¬ p ∣ 2 := fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  simpa only [Nat.cast_ofNat] using mt (CharP.cast_eq_zero_iff k p 2).mp h

end BUFM.PositiveBG

end
end


-- Positive.ContinuousTarget
section




/-! # Continuity of the full residual matrix on the group of induction -/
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

omit [NumberField M] in
include Y in
theorem paired_lc :
    IsLocallyConstant (pairedBar O (D.modelAny P) (D.conjugate c) η) := by
  haveI := top_group (K := F)
  have ht := truncated_lc O 1 (P.model_lc D.representativesAny D.open_map 1) Y.lc (D.cont c)
  have hr := Whole.first_digit ht
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hr g] with y hy
  exact Units.ext hy

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.RationalSymplectic
section



/-! # The symplectic Galois representation over the rational base -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}


variable (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})

def fullMap (V : FieldView F U.K) : GK F →* (InductionDomain.full V p).A :=
  (MonoidHom.id (GK F)).codRestrict (InductionDomain.full V p).A (fun g ↦ Subgroup.mem_top g)

abbrev rationalBar (P : IsolatingPrime U V) (c : GK F) :=
  (pairedBar PEmpty.{u+1} ((InductionDomain.full V p).modelAny P) ((InductionDomain.full V p).conjugate c) (oddFactorAny V)).comp (fullMap V)

abbrev rationalForm (P : IsolatingPrime U V) (c : GK F) :=
  alternatingBar PEmpty.{u+1} ((InductionDomain.full V p).modelAny P) ((InductionDomain.full V p).conjugate c) (oddFactorAny V) (fullMap V c)

include Y in
theorem rational_target (hc : RealLift φ c) (hp : p ≠ 2) :
    IsLocallyConstant (rationalBar P c) ∧
    Dwork.Correction.Equation id (rationalBar P c) (rationalForm P c)
      (reducedFactor (oddFactorAny V) (fullMap V)) ∧
    (rationalForm P c).valᵀ = -(rationalForm P c).val ∧ ∀ i, (rationalForm P c).val i i = 0 := by
  have hi : Continuous (fullMap V) := continuous_id.subtype_mk _
  have hs : fullMap V c * fullMap V c = 1 := by rw [← map_mul,hc.square,map_one]
  have ht : ∀ g, (InductionDomain.full V p).conjugate c g = fullMap V c * g * (fullMap V c)⁻¹ := fun _ ↦ Subtype.ext rfl
  have ho : oddFactorAny V (fullMap V c) = -1 := odd_residue_sign (doubled_card _ _) hc
  have he := odd_target ((InductionDomain.full V p).modelAny P) Y.factor hs ht ho (odd_residue_two _ hp)
  exact ⟨Y.paired_lc.comp_continuous hi,he.1.restrict (fullMap V) (fun _ ↦ rfl),he.2⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicLattice
section



/-! # From projective specialization to the exact integral dyadic lattice -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

variable {G : Type w} [Group G] [TopologicalSpace G] {j : G →* Γ}
    {c : Γ} {D S : System δ ι k} {O : Type u} [CommRing O] {q : O →+* k}

open Correction

theorem Lift.dyadicWithDet [CharP k 2] [Finite k] [IsLocalHom q] [Nonempty ι]
    (d : Lift D S j c) (hn : Odd (Fintype.card ι)) (hq : Function.Surjective q)
    {σ : G → G} (he : ∀ g, δ (j g) = 1) (hc : δ c = -1)
    (hs : ∀ g, c * j g = j (σ g) * c) (hν : ∀ g, S.ν (j g) = 1)
    {W : G →* GL ι O} {J : GL ι O}
    (hW : ∀ g, GeneralLinearGroup.map q (W g) = D.mat (j g))
    (hJ : GeneralLinearGroup.map q J = D.mat c)
    (hJ' : J.valᵀ = J.val) {ν μ θ : G →* Oˣ}
    (h : Equation σ W J ν) (hw : ∀ g, μ (σ g) * μ g * ν g = θ g)
    (hf : (Set.range θ).Finite)
    (hd : (Set.range (GeneralLinearGroup.det.comp (twist W μ))).Finite)
    (hl : ∀ g, q (μ g) * (d.τ g).val = 1) :
    ∃ (P : GL ι O) (χ : G →* Oˣ) (B : GL ι O),
      (∃ b, χ = repair (twist W μ) b) ∧ (Set.range χ).Finite ∧ Equation σ (rebasis P (twist (twist W μ) χ)) B 1 ∧
      B.valᵀ = B.val ∧ q.mapMatrix B.val = (S.mat c).val ∧
      ∀ g, q.mapMatrix (rebasis P (twist (twist W μ) χ) g).val = (S.mat (j g)).val := by
  obtain ⟨P,hm,hp⟩ := d.integral hq hW hJ
  have hd' : (Set.range (GeneralLinearGroup.det.comp (twist (rebasis P W) μ))).Finite := by
    rw [twist_re,re_det]; exact hd
  obtain ⟨χ,u,hb,hχ,h₁,h₂,h₃,h₄⟩ :=
    adjustWithDet (r := fun g ↦ S.mat (j g)) (S := S.mat c)
      (h.change P) hn hq hw hf hd' (congruent_symm P J hJ') hl hm hp
      (S.at_real he hc hs hν)
  rw [twist_re,twist_re] at h₁ h₄
  obtain ⟨b,hb⟩ := hb
  rw [twist_re,repair,re_det] at hb
  exact ⟨P,χ,_,⟨b,hb⟩,hχ,h₁,h₂,h₃,h₄⟩

end BUFM.Dwork.Matching

end
end


-- Positive.DyadicOrigin
section





/-! # A point of the comparison cover gives the dyadic lattice of the launch -/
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
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Dwork.Matching
variable {Γ C : Type u} [Group Γ] [Group C] (t : SignedSource Γ (D.conjugate c))
    {a : C →* Γ} {x : Γ} {j : C →* D.A} {σ : C →* C}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (f : ResidueField U.D.D →+* ResidueField R)

open Dwork.Correction
variable [TopologicalSpace C] [CharP (ResidueField R) 2] [Finite (ResidueField R)]
    {D₀ : System (component t) (Rows (D.JAny × Fin n) O) (ResidueField R)}
    {r₀ : C →* GL (Rows (D.JAny × Fin n) O) R}
    {q : GL (Rows (D.JAny × Fin n) O) R} {ν μ θ : C →* Rˣ}
set_option synthInstance.maxHeartbeats 240000

omit [NumberField M] in
theorem dyadic_origin_with_det [Unique O]
    (d : Lift D₀ (Y.want t f) a x)
    (he : ∀ g, t.sign (a g) = 1) (hc : t.sign x = -1) (hh : t.part x = 1)
    (hp : ∀ g, t.part (a g) = j g)
    (hs : ∀ g, x * a g = a (σ g) * x)
    (hW : ∀ g, GeneralLinearGroup.map (residue R) (r₀ g) = D₀.mat (a g))
    (hJ : GeneralLinearGroup.map (residue R) q = D₀.mat x)
    (hJ' : q.valᵀ = q.val) (h : Equation σ r₀ q ν)
    (hw : ∀ g, μ (σ g) * μ g * ν g = θ g)
    (hf : (Set.range θ).Finite)
    (hd : (Set.range (GeneralLinearGroup.det.comp (Dwork.Correction.twist r₀ μ))).Finite) :
    let μ' := μ / corrector d.τ μ
    ∃ (L : GL (Rows (D.JAny × Fin n) O) R) (χ : C →* Rˣ)
      (B : GL (Rows (D.JAny × Fin n) O) R),
      (∃ b, χ = repair (Dwork.Correction.twist r₀ μ') b) ∧
      (Set.range χ).Finite ∧ OriginLattice (D.modelAny P) (D.conjugate c) 1 f j σ
        (rebasis L (Dwork.Correction.twist (Dwork.Correction.twist r₀ μ') χ)) B := by
  have hn : Odd (Fintype.card (Rows (D.JAny × Fin n) O)) := by
    simp only [Rows,Fintype.card_sum,Fintype.card_unique]
    exact ⟨Fintype.card (D.JAny × Fin n),by omega⟩
  have hsg : ∀ g, component t (a g) = 1 := fun g ↦ congrArg Units.val (he g)
  have hx : component t x = -1 := congrArg Units.val hc
  obtain ⟨θ',hf',hw'⟩ := multiplier_finite d.τ hw hf σ (fun _ ↦ rfl)
  obtain ⟨L,χ,B,hb,hχ,h₁,h₂,h₃,h₄⟩ :=
    d.dyadicWithDet hn residue_surjective hsg hx hs (fun g ↦ Y.want_trivial t f (a g))
      hW hJ hJ' h hw' hf' (det_finite d.τ hd) (corrector_residue d.τ μ)
  refine ⟨L,χ,B,hb,hχ,?_,h₂,h₃.trans (Y.want_arch t f hc hh),?_⟩
  · rwa [seedFactor.trivial]
  intro g
  rw [h₄,Y.want_at t f _ (he g),hp]

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.UnramifiedSquare
section




/-! # Quadratic unramifiedness and splitting on the entire set of old places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace CutAt
variable {F L N A K : Type u} [Field F] [Field L] [Field N] [Field A] [Field K]
    [NumberField F] [NumberField L] [NumberField N] [NumberField A] [NumberField K]
    [Algebra F L] [Algebra L N] [Algebra L A] [Algebra A K] [Algebra N K]
    [Algebra F A] [IsScalarTower F L A]
    {O ι : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype ι] [LinearOrder ι]
    {Q : FieldView L N} {W₀ : FieldView F L} {R : FieldView L A}
    {V : FieldView A K} {Z : FieldView N K} {P : OpenNormalSubgroup (GK F)}
    {r : GK N →* GL ι O} {n : ℕ} {C : OpenNormalSubgroup (GK L)}

open RationalSet
variable {d : Set ℕ} {S : Set (Place F)}

open IsolatingPrime

omit [NumberField N] [NumberField K] in
theorem local_conditions (u : Controls W₀ Q P r n C)
    (h : Prepared C S r d) (b : LocallySplit R C d)
    (q : Module.finrank A K = 2) (t : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g))
    {x : GK A} (hx : R.emb x ∉ Q.emb.range) :
    LocalChoice (W₀.tower R) (V.quadratic q) P S (atField A d) := by
  have hs : ∀ g : GK A, R.emb g ∈ C.toSubgroup → V.quadratic q g = 1 := by
    intro g hg
    obtain ⟨y,_,he⟩ := (u _ hg).2
    apply MonoidHom.mem_ker.mp
    rw [FieldView.quadratic_kernel]
    exact Q.real_preimage Z R V t q hx ⟨y,he⟩
  refine ⟨fun v hv ↦ (down F v).mp (h.includes hv),?_,?_⟩
  · intro v l hl g hg
    apply hs
    by_cases hv : v ∈ atField A d
    · exact b _ hv _ hl _ (inertia_le _ hg)
    exact h.clean _ (mt (down L v).mp hv) _ (R.above_below hl) _ (R.inert_down hg)
  intro v hv l hl g hg
  have hc := b v hv l hl g hg
  exact ⟨hs _ hc,by rw [← W₀.tower_emb]; exact (u _ hc).1⟩

end CutAt

end BUFM.PositiveBG

end
end


-- Positive.RayUnit
section



/-! # Triviality on principal units for an explicit rational ray modulus -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

variable (a : (K →ₐ[ℚ] Ω) → ℤ)

set_option synthInstance.maxHeartbeats 180000

theorem ray_unit (h : ActsAsConjugation c) {w : ℤ}
    (ha : ∀ φ, a φ + a (conjugates c Ω φ) = w)
    {q : ℕ} (hp : q.Prime) (hl : exponent K < q)
    {u : (𝓞 K)ˣ} (hu : (q : 𝓞 K) ∣ u.val - 1) :
    monomial a (asUnit K u) = 1 := by
  obtain ⟨I,hI,hq⟩ := separation_prime Ω hp exponent_pos hl
  have ht : (iu a u).val ^ exponent K = 1 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap]
    rw [map_pow,map_one]
    change (asUnit Ω (iu a u)).val ^ exponent K = 1
    rw [iu_val,← Units.val_pow_eq_pow_val,unit_power c a h ha,Units.val_one]
  have he : iu a u = 1 := Units.ext
    (Primes.root_one (Ideal.Quotient.mk I) hq ht (iu_reduce a hI hu))
  rw [← iu_val,he,map_one]

end BUFM.Dwork.Hecke

end
end


-- Positive.RationalRay
section


/-! # Congruence subgroups in the multiplicative group of a number field -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

def InRay (q : ℕ) (x : Kˣ) : Prop :=
  ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ (q : 𝓞 K) ∣ a-1 ∧ (q : 𝓞 K) ∣ b-1 ∧
    (a : K) = x.val * (b : K)

theorem congr_mul {R : Type*} [CommRing R] {a b i : R} (h : i ∣ a-1) (g : i ∣ b-1) :
    i ∣ a*b-1 := by
  rw [show a*b-1 = (a-1)*b+(b-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) g

theorem InRay.mul (hx : InRay q x) (hy : InRay q y) : InRay q (x*y) := by
  obtain ⟨a,b,ha,hb,h₁,h₂,hx'⟩ := hx
  obtain ⟨c,d,hc,hd,h₃,h₄,hy'⟩ := hy
  refine ⟨a*c,b*d,mul_ne_zero ha hc,mul_ne_zero hb hd,congr_mul h₁ h₃,congr_mul h₂ h₄,?_⟩
  change (a : K) * (c : K) = _ * ((b : K)*(d : K))
  rw [hx',hy',Units.val_mul]
  ring

theorem InRay.inv (h : InRay q x) : InRay q x⁻¹ := by
  obtain ⟨a,b,ha,hb,h₁,h₂,hx⟩ := h
  exact ⟨b,a,hb,ha,h₂,h₁,by rw [hx,← mul_assoc,Units.inv_mul,one_mul]⟩

def ray (K : Type u) [Field K] (q : ℕ) : Subgroup Kˣ where
  carrier := InRay q
  one_mem' := ⟨1,1,one_ne_zero,one_ne_zero,by simp,by simp,by simp⟩
  mul_mem' := InRay.mul
  inv_mem' := InRay.inv

theorem ray_of_unit (u : (𝓞 K)ˣ) (h : InRay q (asUnit K u)) : (q : 𝓞 K) ∣ u.val - 1 := by
  obtain ⟨a,b,_,_,h₁,h₂,he⟩ := h
  have hm : a = u.val * b := RingOfIntegers.ext he
  rw [hm] at h₁
  rw [show u.val - 1 = (u.val*b-1) - u.val*(b-1) by ring]
  exact dvd_sub h₁ (dvd_mul_of_dvd_right h₂ _)

end BUFM.Dwork.Hecke

end
end


-- Positive.PrincipalExtension
section


/-! # Extension of a character from ray principal ideals -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

variable {P : Type u} {I : Type w} [CommGroup P] [CommGroup I]

omit [CharZero Ω] in
theorem extend_algebraic (i : P →* I) (hi : Function.Injective i) (f : P →* Ωˣ) :
    ∃ F : I →* Ωˣ, ∀ x, F (i x) = f x := by
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive i) (show Function.Injective (MonoidHom.toAdditive i) from hi)
    (MonoidHom.toAdditive f)
  refine ⟨MonoidHom.toAdditive.symm g,fun x ↦ ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hg (Additive.ofMul x))

omit [CharZero Ω] in
theorem principal_extension (i : P →* I) (f : P →* Ωˣ) (hf : i.ker ≤ f.ker) :
    ∃ F : I →* Ωˣ, ∀ x, F (i x) = f x := by
  let e := MonoidHom.liftOfSurjective (G₃ := Ωˣ) _ i.rangeRestrict_surjective
  let g := e ⟨f,by rw [MonoidHom.ker_rangeRestrict]; exact hf⟩
  have he : g.comp i.rangeRestrict = f :=
    congrArg Subtype.val (e.symm_apply_apply ⟨f,by rw [MonoidHom.ker_rangeRestrict]; exact hf⟩)
  obtain ⟨F,hF⟩ := extend_algebraic i.range.subtype Subtype.val_injective g
  exact ⟨F,fun x ↦ (hF (i.rangeRestrict x)).trans (DFunLike.congr_fun he x)⟩

end BUFM.Dwork.Hecke

end
end


-- Positive.HeckeExistence
section




/-! # Existence of an ideal character with prescribed infinity type over a CM field -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


abbrev Ideals (K : Type u) [Field K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ
abbrev principal (K : Type u) [Field K] [NumberField K] := toPrincipalIdeal (𝓞 K) K

theorem unit_of_principal (hx : principal K x = 1) : ∃ u : (𝓞 K)ˣ, asUnit K u = x := by
  have he : spanSingleton (𝓞 K)⁰ (1:K) = spanSingleton (𝓞 K)⁰ x.val := by
    rw [spanSingleton_one,← coe_toPrincipalIdeal]
    exact congrArg Units.val hx.symm
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp he
  rw [Units.smul_def,Algebra.smul_def,mul_one] at hu
  exact ⟨u,Units.ext hu⟩

def InfinityType (q : ℕ) (a : (K →ₐ[ℚ] Ω) → ℤ) (ψ : Ideals K →* Ωˣ) : Prop :=
  ∀ x : Kˣ, InRay q x → ψ (principal K x) = monomial a x

theorem hecke_exists (c : K ≃ₐ[ℚ] K) (h : ActsAsConjugation c)
    (a : (K →ₐ[ℚ] Ω) → ℤ) {w : ℤ} (ha : ∀ φ, a φ + a (conjugates c Ω φ) = w)
    (hp : q.Prime) (hl : exponent K < q) :
    ∃ ψ : Ideals K →* Ωˣ, InfinityType q a ψ := by
  let i := (principal K).comp (ray K q).subtype
  let f := (monomial a).comp (ray K q).subtype
  have hk : i.ker ≤ f.ker := by
    rintro ⟨x,hx⟩ hi
    obtain ⟨u,rfl⟩ := unit_of_principal (x := x) hi
    exact ray_unit c a h ha hp hl (ray_of_unit u hx)
  obtain ⟨ψ,hψ⟩ := principal_extension i f hk
  exact ⟨ψ,fun x hx ↦ hψ ⟨x,hx⟩⟩

end BUFM.Dwork.Hecke

end
end


-- Positive.SplitDiagonal
section





/-! # A split separating operator from a flag over an extension field -/
noncomputable section
namespace BUFM.PositiveBG.FlagDescent
open Matrix Module Pattern Ordinary
universe u v w
set_option maxHeartbeats 1200000

variable {F L ι : Type u} [Field F] [Field L] [Fintype ι] [DecidableEq ι]
    {j : F →+* L} {A : Matrix ι ι F} {P : GL ι L} {o : Index ι} {a : ι → F}

theorem triangular_det {T : Matrix ι ι L} (ht : On (upper (rankOf o)) T) (i : ι) :
    (T i i • (1 : Matrix ι ι L) - T).det = 0 := by
  rw [← det_submatrix_equiv_self o.symm,det_of_upperTriangular]
  · apply Finset.prod_eq_zero (Finset.mem_univ (o i))
    simp
  intro u v huv
  have hu : ¬ upper (rankOf o) (o.symm u) (o.symm v) := by
    simp only [upper,rankOf,Equiv.apply_symm_apply]
    exact not_le.mpr huv
  have hn : o.symm u ≠ o.symm v := o.symm.injective.ne (ne_of_gt huv)
  simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
    one_apply_ne hn,smul_zero,ht _ _ hu,sub_zero]

theorem split_det (h : On (upper (rankOf o)) (P.inv * j.mapMatrix A * P.val))
    (he : ∀ i, (P.inv * j.mapMatrix A * P.val) i i = j (a i)) (i : ι) :
    ((a i) • (1 : Matrix ι ι F) - A).det = 0 := by
  have hh : j.mapMatrix (a i • (1 : Matrix ι ι F)) = j (a i) • j.mapMatrix 1 :=
    Matrix.map_smul' j _ _ (map_mul j)
  apply j.injective
  rw [j.map_det,map_sub,hh,map_one,map_zero]
  have hb := triangular_det h i
  rw [he i] at hb
  rw [← hb]
  have hc : j (a i) • (1:Matrix ι ι L) - P.inv * j.mapMatrix A * P.val =
      P.inv * (j (a i) • (1:Matrix ι ι L) - j.mapMatrix A) * P.val := by
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,P.inv_val]
  rw [hc,det_mul_comm,← mul_assoc,P.val_inv,one_mul]

end BUFM.PositiveBG.FlagDescent

end
end


-- Positive.SplitFrame
section


/-! # Descent of an ordered eigenbasis for a single separating element -/
noncomputable section
namespace BUFM.PositiveBG.FlagDescent
open Matrix Module Pattern Ordinary
universe u v w
set_option maxHeartbeats 1200000

variable {F L ι : Type u} [Field F] [Field L] [Fintype ι] [DecidableEq ι]
    {j : F →+* L} {A : Matrix ι ι F} {P : GL ι L} {o : Index ι} {a : ι → F}

theorem split_basis (h : On (upper (rankOf o)) (P.inv * j.mapMatrix A * P.val))
    (he : ∀ i, (P.inv * j.mapMatrix A * P.val) i i = j (a i))
    (ha : Function.Injective a) :
    ∃ Q : GL ι F, A * Q.val = Q.val * diagonal a := by
  have e (i) : ∃ v, Module.End.HasEigenvector (Matrix.toLin' A) (a i) v := by
    obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (split_det h he i)
    refine ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,hv⟩
    rw [Matrix.sub_mulVec,sub_eq_zero] at hz
    rw [Matrix.toLin'_apply,← hz,Matrix.smul_mulVec_assoc,one_mulVec]
  choose v hv using e
  let M := Matrix.of fun i l ↦ v l i
  have hm : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) a ha v hv)
  refine ⟨hm.unit,?_⟩
  change A * M = M * diagonal a
  ext i l
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (hv l).apply_eq_smul i

theorem transition (h : On (upper (rankOf o)) (P.inv * j.mapMatrix A * P.val))
    (he : ∀ i, (P.inv * j.mapMatrix A * P.val) i i = j (a i))
    (ha : Function.Injective a) {Q : GL ι F} (hq : A * Q.val = Q.val * diagonal a) :
    On (upper (rankOf o)) (P.inv * j.mapMatrix Q.val) := by
  let T := P.inv * j.mapMatrix A * P.val
  let S := diagonal (j ∘ a)
  let B := P.inv * j.mapMatrix Q.val
  have hh : On (upper (rankOf o)) S := fun i l hil ↦
    diagonal_apply_ne _ (fun e ↦ hil (e ▸ le_rfl))
  have hm : T * B = B * S := by
    have hs : S = j.mapMatrix (diagonal a) := by
      ext i l
      simp [S,Matrix.diagonal_apply,apply_ite j]
    unfold T B
    rw [hs,← mul_assoc,mul_assoc _ P.val,P.val_inv,mul_one,
      mul_assoc,← map_mul,hq,map_mul,← mul_assoc]
  intro i l hil
  apply triangular_intertwiner (M := B) (rank_injective o) (rank_injective o)
    (fun _ : Unit ↦ h) (fun _ ↦ hh) (fun _ ↦ hm) _ i l (lt_of_not_ge hil)
  intro i l hil
  refine ⟨(),?_⟩
  rw [he]
  change j (a i) ≠ diagonal (j ∘ a) l l
  rw [diagonal_apply_eq]
  exact fun hi ↦ (ne_of_gt hil) (congrArg (rankOf o) (ha (j.injective hi)))

end BUFM.PositiveBG.FlagDescent

end
end


-- Positive.OrderedDescent
section


/-! # Simultaneous descent of the flag without enlarging the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.FlagDescent
open Matrix Module Pattern Ordinary
universe u v w
set_option maxHeartbeats 1200000

variable {F L ι : Type u} [Field F] [Field L] [Fintype ι] [DecidableEq ι]
    {j : F →+* L} {A : Matrix ι ι F} {P : GL ι L} {o : Index ι} {a : ι → F}

theorem compare (Q : GL ι F) (hu : On (upper (rankOf o)) (P.inv * j.mapMatrix Q.val))
    {M : Matrix ι ι F} (h : On (upper (rankOf o)) (P.inv * j.mapMatrix M * P.val)) :
    On (upper (rankOf o)) (Q.inv * M * Q.val) ∧
    ∀ i, j ((Q.inv * M * Q.val) i i) = (P.inv * j.mapMatrix M * P.val) i i := by
  let C := P.inv * j.mapMatrix Q.val
  let B := j.mapMatrix Q.inv * P.val
  let T := P.inv * j.mapMatrix M * P.val
  have hcb : C*B = 1 := by
    unfold C B
    rw [← mul_assoc,mul_assoc P.inv,← map_mul,Q.val_inv,map_one,mul_one,P.inv_val]
  have hb : On (upper (rankOf o)) B := Pattern.inverse (upper_order _) hu hcb
  have hc : On (upper (rankOf o)) C := hu
  have ht : On (upper (rankOf o)) T := h
  have hm : j.mapMatrix (Q.inv * M * Q.val) = B*T*C := by
    unfold B T C
    simp only [map_mul,mul_assoc]
    rw [← mul_assoc P.val,P.val_inv,one_mul,← mul_assoc P.val,P.val_inv,one_mul]
  have hz := Pattern.multiply (upper_order _) hb ht
  constructor
  · intro i l hil
    apply j.injective
    change j.mapMatrix (Q.inv * M * Q.val) i l = _
    rw [hm,map_zero,Pattern.multiply (upper_order _) hz hc i l hil]
  intro i
  change j.mapMatrix (Q.inv * M * Q.val) i i = T i i
  have hi := congrArg (fun U : Matrix ι ι L ↦ U i i) hcb
  dsimp only at hi
  rw [upper_diag (rank_injective o) hc hb,one_apply_eq] at hi
  rw [hm,upper_diag (rank_injective o) hz hc,upper_diag (rank_injective o) hb ht,
    mul_comm _ (C i i),← mul_assoc,hi,one_mul]

theorem descend (h : On (upper (rankOf o)) (P.inv * j.mapMatrix A * P.val))
    (he : ∀ i, (P.inv * j.mapMatrix A * P.val) i i = j (a i))
    (ha : Function.Injective a) :
    ∃ Q : GL ι F, ∀ M : Matrix ι ι F, On (upper (rankOf o)) (P.inv * j.mapMatrix M * P.val) →
      On (upper (rankOf o)) (Q.inv * M * Q.val) ∧
      ∀ i, j ((Q.inv * M * Q.val) i i) = (P.inv * j.mapMatrix M * P.val) i i := by
  obtain ⟨Q,hq⟩ := split_basis h he ha
  exact ⟨Q,fun _ ↦ compare Q (transition h he ha hq)⟩

end BUFM.PositiveBG.FlagDescent

end
end
