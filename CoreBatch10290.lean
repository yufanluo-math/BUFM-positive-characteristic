import CoreBatch10283
import CoreBatch00732
import CoreBatch10269
import BUFM.IntegralCyclotomy
import CoreBatch10270
import BUFM.DiscriminantChange
import CoreBatch00198


-- Positive.QuadraticPacketTransfer
section


/-! # Strong base change carries the associated representation to the CM restriction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

namespace OtherSpectra
variable {Y : OtherSpectra.{u}} {D : Packets.{u}}

theorem into_polarized (h : Y.includes D) : (D.projections (Y.spectra D)).inclusion := by
  intro p _ L N E _ _ _ _ _ _ _ _ _ _ ι _ _ Q i s hs
  obtain ⟨ht,hi,C,P,hP,hc⟩ := hs
  exact ⟨ht,hi,C,P,h Q P hP,hc⟩

theorem to_cm (A : Arithmetic.{u}) (h : Y.quadratic D) :
    (D.projections (Y.spectra D)).cyclic := by
  intro p _ N K E _ _ _ _ _ _ _ _ _ _ ι _ _ Z i s hr hn hd hs hi
  obtain ⟨hι,ht,_,C,P,hP,hc⟩ := hs
  haveI : IsTopologicalRing E := ht
  haveI : Algebra.IsQuadraticExtension N K := ⟨hd⟩
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hι
  obtain ⟨χ,hχ,he⟩ := character Z (by rw [hd]; exact Nat.prime_two)
  obtain ⟨T,hT,b⟩ := h Z P ⟨hr,hn,hd⟩ hι hP
    ⟨χ,he,hc.no_self_twist A hi hχ he⟩
  exact ⟨ht,semisimple_simple hi,C,T,hT,hc.restrict b⟩

end OtherSpectra

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TwistPowerSums
section



/-! # Power sums of unramified parameters twisted by finite order characters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Dwork.Correction
variable {χ : GK N →* ℂˣ}

def Twisted (P T : Packet N n) (χ : GK N →* ℂˣ) : Prop :=
  AtGood fun z : Frobenius N ↦ ∀ m, 0 < m →
    T.powerSum z.v m = (χ (z.φ⁻¹ ^ m)).val * P.powerSum z.v m

/-- Projected effect of twisting a cuspidal representation by the finite
idele class character corresponding to χ. This preserves Steinberg twists,
and the multiplier is twisted by the restriction to the real subfield. -/
def OtherSpectra.twists (Y : OtherSpectra.{u}) : Prop :=
  ∀ {N L : Type u} [Field N] [Field L] [NumberField N] [NumberField L] [Algebra L N]
    {n p : ℕ} [Fact p.Prime] (Q : FieldView L N) (P : Packet N n) (χ : GK N →* ℂˣ),
    Y.polarized Q p P → IsLocallyConstant χ →
    ∃ T : Packet N n, Y.polarized Q p T ∧ Twisted P T χ

theorem Association.twisted [IsTopologicalRing E]
    {U : Packet N (Fintype.card ι)} {η : GK N →* Eˣ} (h : Association C P s)
    (he : IsLocallyConstant η) (hh : ∀ g, C.fromC (χ g).val = (η g).val)
    (ht : Twisted P U χ) : Association C U (twist s η) := by
  refine ⟨(he.comp Units.val).continuous.smul h.continuous,?_⟩
  let H : OpenNormalSubgroup (GK N) := ⟨⟨η.ker,he.isOpen_fiber 1⟩,η.normal_ker⟩
  obtain ⟨S,hS,hu⟩ := InertialSupport.support H
  obtain ⟨R,hR,hr⟩ := h.powers.pair ht
  refine ⟨_,hR.union hS,fun z hz ↦ ?_⟩
  obtain ⟨⟨ha,hb⟩,hw⟩ := hr z (fun h ↦ hz (.inl h))
  constructor
  · intro w h₁ g h₂
    apply Units.ext
    change (η g).val • (s g).val = _
    rw [show η g = 1 from hu z.v (fun h ↦ hz (.inr h)) w h₁ g h₂,
      ha _ h₁ g h₂,Units.val_one,one_smul]
  intro m hm
  change ((η _).val • (s (z.φ⁻¹ ^ m)).val).trace = _
  rw [trace_smul,smul_eq_mul,hb _ hm,hw _ hm,map_mul,hh]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TwistConjugacy
section


/-! # Comparison of finite twists under integral basis changes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Dwork.Correction
variable {χ : GK N →* ℂˣ}

variable {θ : GK N →* V.Dˣ}

omit [NumberField N] [Fact p.Prime] [CharZero V.D] [TopologicalSpace E] in
theorem change_model (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g)
    (θ : GK N →* V.Dˣ) (M : GL ι V.D) :
    ∃ G : GL ι E, ∀ g,
      G * scalarExtension j (rebasis M (twist r θ)) g * G⁻¹ =
        twist s ((Units.map (j.comp (inc V)).toMonoidHom).comp θ) g := by
  let f := j.comp (inc V)
  let F := GeneralLinearGroup.map (n:=ι) f
  refine ⟨B * F M,fun g ↦ ?_⟩
  have h : F (twist r θ g) = scale (Units.map f.toMonoidHom (θ g)) (F (r g)) := by
    apply Units.ext
    ext i j
    exact f.map_mul _ _
  change B * F M * F (M⁻¹ * twist r θ g * M) * (B * F M)⁻¹ = _
  rw [map_mul,map_mul,map_inv,h,_root_.mul_inv_rev]
  simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  change _ = scale _ (s g)
  rw [← hb]
  apply Units.ext
  simp only [Units.val_mul]
  change B.val * ((_ : E) • (F (r g)).val * _) = (_ : E) • _
  rw [Matrix.smul_mul,Matrix.mul_smul,mul_assoc]
  rfl

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PolarizedPacketTwist
section



/-! # The lattice-level twisting law from the twist of a cuspidal representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

namespace OtherSpectra
variable {Y : OtherSpectra.{u}} {D : Packets.{u}}

open Dwork.Correction

theorem finite_twist (h : Y.twists) (D : Packets.{u}) :
    (D.projections (Y.spectra D)).finiteTwist := by
  intro p _ L N _ _ _ _ _ ι _ _ V _ Q κ r t hr ht
  obtain ⟨E,_,_,_,_,_,j,s,⟨hE,h₁,C,P,hP,a⟩,B,hB⟩ := hr
  obtain ⟨M,θ,hθ,rfl⟩ := ht
  let η := (Units.map (j.comp (inc V)).toMonoidHom).comp θ
  let χ := (Units.map C.fromC.symm.toMonoidHom).comp η
  have he : IsLocallyConstant η := hθ.comp (Units.map (j.comp (inc V)).toMonoidHom)
  have hc : IsLocallyConstant χ := he.comp (Units.map C.fromC.symm.toMonoidHom)
  obtain ⟨T,hT,hc'⟩ := h Q P χ hP hc
  have ht' : Association C T (twist s η) :=
    a.twisted he (fun g ↦ C.fromC.apply_symm_apply (η g).val) hc'
  obtain ⟨G,hG⟩ := change_model hB θ M
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,
    twist s η,⟨hE,twisted_semisimple h₁ η,C,T,hT,ht'⟩,G,hG⟩

end OtherSpectra

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DualNormTrace
section



/-! # The normalization of conjugate-dual traces at geometric Frobenii -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Dwork.Correction
variable {σ : GK N →* GK N} {J : GL ι V.D}

omit [CharZero V.D] [Fact p.Prime] [NumberField N] in
theorem dual_trace {μ : GK N →* V.Dˣ} (h : Equation σ r J μ) (g : GK N) :
    (r (σ g)).val.trace = (μ g).val * (r g⁻¹).val.trace := by
  have he := congrArg (fun X ↦ X * (r g⁻¹).valᵀ * J.inv) (h g)
  dsimp only at he
  rw [mul_assoc _ (r g).valᵀ,← Matrix.transpose_mul,← Units.val_mul (r g⁻¹),← map_mul,inv_mul_cancel,
    map_one,Units.val_one,transpose_one,mul_one,mul_assoc,J.val_inv,mul_one,
    Matrix.smul_mul,Matrix.smul_mul] at he
  rw [he,trace_smul,Matrix.trace_mul_cycle,J.inv_val,one_mul,trace_transpose,smul_eq_mul]

omit [CharZero V.D] in
theorem geometric_multiplier (κ : ℤ_[p] →+* V.D) (z : Frobenius N)
    (h : Primes.below z.v ≠ p) (hn : 0 < n) (m : ℕ) :
    (cyclicPower N κ ((n:ℤ)-1) (z.φ⁻¹ ^ m)).val =
      (Primes.norm z.v : V.D) ^ ((n-1)*m) := by
  have hn' : (n:ℤ)-1 = ((n-1 : ℕ) : ℤ) := by omega
  rw [map_pow, Units.val_pow_eq_pow_val,pow_mul,hn']
  change (((Units.map κ.toMonoidHom (epsilon N p z.φ⁻¹)⁻¹) ^ ((n-1 : ℕ) : ℤ)).val) ^ m = _
  rw [map_inv (epsilon N p),inv_inv,zpow_natCast,Units.val_pow_eq_pow_val]
  change (κ (epsilon N p z.φ).val ^ (n-1)) ^ m = _
  rw [frobenius_law N p z h,map_natCast]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FiniteTwistPolynomials
section



/-! # The effect of a finite-order twist on normalized polynomials -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000


open GoodMatrices

/-- Twisting by a finite-order Hecke character via reciprocity. Only the
identity on the good normalized Satake polynomials is used. -/
def OtherSpectra.finiteTwist (Y : OtherSpectra.{u}) : Prop :=
  ∀ {N L : Type u} [Field N] [Field L] [NumberField N] [NumberField L] [Algebra L N]
    {n p : ℕ} [Fact p.Prime] (Q : FieldView L N) (P : Packet N n) (χ : GK N →* ℂˣ),
    Y.polarized Q p P → IsLocallyConstant χ →
    0 < n ∧ ∃ (T : Packet N n) (U V : Place N → GL (Fin n) ℂ), Y.polarized Q p T ∧
      Presents (ι := Fin n) P.powerSum U ∧ Presents (ι := Fin n) T.powerSum V ∧
      AtGood fun z : Frobenius N ↦ (V z.v).val.charpoly =
        ((χ z.φ⁻¹).val • (U z.v).val).charpoly

theorem OtherSpectra.finiteTwist.powers {Y : OtherSpectra.{u}} (h : Y.finiteTwist) :
    Y.twists := by
  intro N L _ _ _ _ _ n p _ Q P χ hP hχ
  obtain ⟨hn,T,U,V,hT,⟨R,hR,hr⟩,⟨S,hS,hs⟩,W,hW,hw⟩ := h Q P χ hP hχ
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨T,hT,_,(hR.union hS).union hW,fun z hz m hm ↦ ?_⟩
  rw [hr z.v (fun e ↦ hz (.inl (.inl e))) m hm, hs z.v (fun e ↦ hz (.inl (.inr e))) m hm,
    TracePairing.powers_of_characteristic (hw z (fun e ↦ hz (.inr e))) m,
    TracePairing.scalar_trace,map_pow,Units.val_pow_eq_pow_val]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ReciprocityOfSimilitudePolynomials
section



/-! # Reciprocity of a characteristic polynomial from the integral pairing -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R]

theorem transpose (M : Matrix ι ι R) : Mᵀ.charpoly = M.charpoly := by
  have he : Mᵀ.charmatrix = M.charmatrixᵀ := by
    rw [Matrix.charmatrix,Matrix.charmatrix,Matrix.transpose_sub,
      Matrix.scalar_apply,Matrix.diagonal_transpose]
    rfl
  rw [Matrix.charpoly,Matrix.charpoly,he,Matrix.det_transpose]

theorem reciprocal {M J : GL ι R} {a : R} (h : M.valᵀ * J.val * M.val = a • J.val) :
    M.val.charpoly = (a • M.inv).charpoly := by
  have he := congrArg (fun X ↦ X * M.inv * J.inv) h
  dsimp only at he
  rw [mul_assoc _ M.val,M.val_inv,mul_one,mul_assoc,J.val_inv,mul_one,
    smul_mul_assoc,smul_mul_assoc,← smul_mul_assoc,← mul_smul_comm] at he
  rw [← transpose,he,Discriminant.poly_conj]

theorem in_complex {M J : GL ι R} {a : R} (h : M.valᵀ * J.val * M.val = a • J.val)
    (j : R →+* ℂ) :
    (M.val.map j).charpoly = (j a • M.inv.map j).charpoly := by
  have eq : (a • M.inv).map j = j a • M.inv.map j := by
    ext i k
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  rw [← eq,Matrix.charpoly_map,Matrix.charpoly_map,reciprocal h]

end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange

end
end


-- Positive.MonodromyIndex
section


/-! # The monodromy index under transport and a change of normalization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake

/-- A change of Weil basis and a nonzero rescaling of the monodromy
operator. The scalar allows either choice of tame parameter. -/
def Transport {ι : Type u} [DecidableEq ι] [Fintype ι]
    (M N : Matrix ι ι ℂ) : Prop :=
  ∃ (a : ℂˣ) (B : GL ι ℂ), N = a.val • (B.val * M * B⁻¹.val)

theorem Transport.vanishes {ι : Type u} [DecidableEq ι] [Fintype ι]
    {M N : Matrix ι ι ℂ} (h : Transport M N) (j : ℕ) : N ^ j = 0 ↔ M ^ j = 0 := by
  obtain ⟨a,B,rfl⟩ := h
  rw [smul_pow,Units.conj_pow,smul_eq_zero,or_iff_right (pow_ne_zero j a.ne_zero)]
  constructor
  · intro he
    have ht := congrArg (fun P ↦ B⁻¹.val * (P * B.val)) he
    dsimp only at ht
    rwa [Units.inv_mul_cancel_right,Units.inv_mul_cancel_left,zero_mul,mul_zero] at ht
  intro he
  rw [he,mul_zero,zero_mul]

theorem Transport.full {ι : Type u} [DecidableEq ι] [Fintype ι]
    {M N : Matrix ι ι ℂ} (h : Transport M N)
    (hf : M ^ n = 0 ∧ ∀ i : ℕ, i < n → M ^ i ≠ 0) :
    N ^ n = 0 ∧ ∀ i : ℕ, i < n → N ^ i ≠ 0 :=
  ⟨(h.vanishes n).mpr hf.1,fun i hi ↦ mt (h.vanishes i).mp (hf.2 i hi)⟩

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TransportCMRoots
section


/-! # Transporting prolongations to the algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open NumberField Dwork.Hecke
namespace Conjugation
variable (c : N ≃+* N) (b : AlgebraicClosure N ≃+* AlgebraicClosure N)
    {x : GK L} {φ : L →+* ℂ} {σ : GK N →* GK N}
    {v : Place N} {w : RootIdeal N}

omit [NumberField N]

theorem move_above (he : ∀ x : N,
    b (algebraMap N (AlgebraicClosure N) x) = algebraMap N _ (c x)) (hw : Above w v) :
    Above (liftMove b w) (moved c v) := by
  let F := RingOfIntegers.mapRingEquiv b
  refine ⟨hw.1.comap _,fun a ↦ ?_⟩
  change (onIntegers c).symm a ∈ v.val ↔ _
  rw [hw.2]
  have hc : b (algebraMap N (AlgebraicClosure N) ((onIntegers c).symm a).val) =
      algebraMap N _ a.val := by
    rw [he]
    change algebraMap N _ (c (c.symm a.val)) = _
    rw [RingEquiv.apply_symm_apply]
  constructor
  · rintro ⟨y,hy,ey⟩
    refine ⟨F y,?_,(congrArg b ey).trans hc⟩
    change F.symm (F y) ∈ w
    rwa [RingEquiv.symm_apply_apply]
  rintro ⟨y,hy,ey⟩
  refine ⟨F.symm y,hy,?_⟩
  apply b.injective
  change b (b.symm y.val) = _
  exact (b.apply_symm_apply _).trans (ey.trans hc.symm)

end Conjugation

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TransportCMFrobenius
section


/-! # Conjugate Frobenii at the transported primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open NumberField Dwork.Hecke
namespace Conjugation
variable (c : N ≃+* N) (b : AlgebraicClosure N ≃+* AlgebraicClosure N)
    {x : GK L} {φ : L →+* ℂ} {σ : GK N →* GK N}
    {v : Place N} {w : RootIdeal N}

omit [NumberField N]

theorem move_frob (he : ∀ t : N, b (algebraMap N (AlgebraicClosure N) t) = algebraMap N _ (c t))
    (ha : ∀ (g : GK N) y, actOn (σ g) (b y) = b (actOn g y)) (z : Frobenius N) :
    IsFrobenius (liftMove b z.w) (moved c z.v) (σ z.φ) := by
  refine ⟨move_above c b he z.frob.1,fun y ↦ ?_⟩
  let F := RingOfIntegers.mapRingEquiv b
  obtain ⟨t,ht,et⟩ := z.frob.2 (F.symm y)
  refine ⟨F t,?_,?_⟩
  · change F.symm (F t) ∈ z.w
    rwa [RingEquiv.symm_apply_apply]
  change t.val = actOn z.φ (b.symm y.val) - (b.symm y.val) ^ Primes.norm z.v at et
  change b t.val = actOn (σ z.φ) y.val - y.val ^ Primes.norm (moved c z.v)
  rw [et,map_sub,map_pow,← ha,RingEquiv.apply_symm_apply,norm_eq]

end Conjugation

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CMRootAction
section


/-! # Complex conjugation on the CM field and on its algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open NumberField Dwork.Hecke
namespace Conjugation
variable (c : N ≃+* N) (b : AlgebraicClosure N ≃+* AlgebraicClosure N)
    {x : GK L} {φ : L →+* ℂ} {σ : GK N →* GK N}
    {v : Place N} {w : RootIdeal N}

variable (Q : FieldView L N) (x : GK L)

def across : AlgebraicClosure N ≃+* AlgebraicClosure N :=
  Q.e.symm.toRingEquiv.trans ((actOn x).toRingEquiv.trans Q.e.toRingEquiv)

omit [NumberField L] [NumberField N] in
theorem across_commutes (hs : ∀ g, Q.emb (σ g) * x = x * Q.emb g) (g : GK N)
    (y : AlgebraicClosure N) :
    actOn (σ g) (across Q x y) = across Q x (actOn g y) := by
  obtain ⟨t,rfl⟩ := Q.e.surjective y
  change actOn (σ g) (Q.e (actOn x (Q.e.symm (Q.e t)))) =
    Q.e (actOn x (Q.e.symm (actOn g (Q.e t))))
  rw [AlgEquiv.symm_apply_apply,← Q.compat,← Q.compat,AlgEquiv.symm_apply_apply]
  exact congrArg (fun y : GK L ↦ Q.e (actOn y t)) (hs g)

omit [NumberField L] in
theorem across_extends (hx : RealLift φ x) {J : N ≃ₐ[ℚ] N} (hJ : ActsAsConjugation J)
    (t : N) : across Q x (algebraMap N (AlgebraicClosure N) t) = algebraMap N _ (J t) := by
  obtain ⟨f,_,hf⟩ := hx.lift
  have he (a : N) : Q.e.symm (algebraMap N (AlgebraicClosure N) a) = Q.subfield a :=
    Q.e.injective (by rw [AlgEquiv.apply_symm_apply,Q.over])
  apply Q.e.symm.injective
  change Q.e.symm (Q.e (actOn x (Q.e.symm _))) = _
  rw [AlgEquiv.symm_apply_apply,he,he]
  apply f.injective
  exact (hf _).trans (hJ (f.comp Q.subfield.toRingHom) t).symm

end Conjugation

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ReciprocalPowerSums
section



/-! # The conjugate-dual criterion on power sums, at all but finitely many pairs of places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Dwork.Correction
variable {σ : GK N →* GK N} {J : GL ι V.D}

open Dwork.Hecke Conjugation

/-- Strong multiplicity one can be tested on these coordinates.
At a good pair of places the second normalized parameter is obtained by
inverting the first and multiplying by the norm to the power n-1. -/
def Reciprocal (P : Packet N n) (c : N ≃ₐ[ℚ] N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Prop :=
  AtGood fun z : Frobenius N ↦ ∃ X : GL ι ℂ, ∀ m, 0 < m →
    P.powerSum z.v m = (X.val ^ m).trace ∧
    P.powerSum (moved c.toRingEquiv z.v) m =
      (Primes.norm z.v : ℂ)^((n-1)*m) * (X⁻¹.val ^ m).trace

def OtherSpectra.uniqueness (Y : OtherSpectra.{u}) (D : Packets.{u}) : Prop :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    (Q : FieldView L N) (P : Packet N (Fintype.card ι)) (c : N ≃ₐ[ℚ] N),
    CM Q → ActsAsConjugation c → Y.polarized Q p P → Reciprocal P c ι → D.cusp Q p P

omit [NumberField N] [TopologicalSpace E] [CharZero V.D] in
theorem conjugate_trace (h : Equation σ r J (cyclicPower N κ ((Fintype.card ι:ℤ)-1)))
    (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g) (g : GK N) :
    (s (σ g)).val.trace =
      j (inc V (cyclicPower N κ ((Fintype.card ι:ℤ)-1) g).val) * (s g⁻¹).val.trace := by
  rw [trace_identity hb,trace_identity hb,dual_trace h,map_mul,map_mul]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.GoodConjugatePowers
section


/-! # Conjugate-dual trace comparison at a good pair of Frobenii -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Dwork.Correction
variable {σ : GK N →* GK N} {J : GL ι V.D}

omit [CharZero V.D] [TopologicalSpace E] in
theorem at_power (h : Equation σ r J (cyclicPower N κ ((Fintype.card ι:ℤ)-1)))
    (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g)
    (z : Frobenius N) (hz : Primes.below z.v ≠ p) (m : ℕ) :
    (s (σ (z.φ⁻¹ ^ m))).val.trace = (Primes.norm z.v : E) ^ ((Fintype.card ι - 1)*m) *
      (s ((z.φ⁻¹ ^ m)⁻¹)).val.trace := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn|hn
  · haveI := Fintype.card_eq_zero_iff.mp hn
    simp [Matrix.trace]
  rw [conjugate_trace h hb,geometric_multiplier κ z hz hn, map_pow,map_pow,map_natCast,map_natCast]

omit [NumberField N] in
theorem inverse_over_C (C : AdicField i) (s : GK N →* GL ι E) (g : GK N) (m : ℕ) :
    let X := GeneralLinearGroup.map C.fromC.symm.toRingHom (s g)
    C.fromC (X.val ^ m).trace = (s (g ^ m)).val.trace ∧
    C.fromC (X⁻¹.val ^ m).trace = (s ((g ^ m)⁻¹)).val.trace := by
  let f := C.fromC.symm.toRingHom
  have he (g : GK N) :
      C.fromC ((GeneralLinearGroup.map f (s g)).val.trace) = (s g).val.trace := by
    change C.fromC (f.mapMatrix (s g).val).trace = _
    have hh := AddMonoidHom.map_trace f (s g).val
    exact (congrArg C.fromC hh.symm).trans (C.fromC.apply_symm_apply _)
  constructor
  · rw [← Units.val_pow_eq_pow_val,← map_pow,← map_pow]
    exact he _
  rw [← Units.val_pow_eq_pow_val,inv_pow,← map_pow,← map_pow,← map_inv,← map_inv]
  exact he _

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ConjugateParameterPair
section



/-! # The conjugate-dual relation on almost every pair of local parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Dwork.Correction
variable {σ : GK N →* GK N} {J : GL ι V.D}

open Dwork.Hecke Conjugation

omit [NumberField L] [CharZero V.D] in
theorem Association.reciprocal {x : GK L} {φ : L →+* ℂ} {c : N ≃ₐ[ℚ] N}
    (a : Association C P s) (hx : RealLift φ x) (hc : ActsAsConjugation c)
    (hs : ∀ g, Q.emb (σ g) * x = x * Q.emb g)
    (h : Equation σ r J (cyclicPower N κ ((Fintype.card ι:ℤ)-1)))
    (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g) : Reciprocal P c ι := by
  obtain ⟨S,hS,hr⟩ := a.powers
  have ht := hS.preimage (moved_injective c.toRingEquiv).injOn
  have hp := RationalSet.finite N (Set.finite_singleton p)
  refine ⟨_,(hS.union ht).union hp,?_⟩
  intro z hz
  have hu : Primes.below z.v ≠ p := fun h ↦ hz (Or.inr h)
  let y : Frobenius N :=
    ⟨_,_,_,move_frob c.toRingEquiv (across Q x) (across_extends Q x hx hc)
      (across_commutes Q x hs) z⟩
  have hv := (hr z (fun h ↦ hz (.inl (.inl h)))).2
  have hw := (hr y (fun h ↦ hz (.inl (.inr h)))).2
  refine ⟨GeneralLinearGroup.map C.fromC.symm.toRingHom (s z.φ⁻¹),?_⟩
  intro m hm
  obtain ⟨h₁,h₂⟩ := inverse_over_C C s z.φ⁻¹ m
  refine ⟨C.fromC.injective ((hv m hm).symm.trans h₁.symm),C.fromC.injective ?_⟩
  change C.fromC (P.powerSum y.v m) = _
  rw [← hw m hm,map_mul C.fromC,map_pow C.fromC,map_natCast,h₂]
  change (s ((σ z.φ)⁻¹ ^ m)).val.trace = _
  rw [← map_inv σ,← map_pow σ]
  exact at_power h hb z hu m

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PolarizedMultiplicity
section


/-! # Conjugate self-duality of the cuspidal realization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

namespace OtherSpectra
variable {Y : OtherSpectra.{u}} {D : Packets.{u}}

open Dwork.Hecke

theorem descend (h : Y.uniqueness D) :
    (D.projections (Y.spectra D)).multiplicityOne := by
  intro p _ L N _ _ _ _ _ ι _ _ V _ Q κ r σ x ψ J hr hn hd hx hs ht hj
  obtain ⟨E,_,_,_,_,_,j,s,⟨hE,hi,C,P,hP,a⟩,B,hB⟩ := ht
  obtain ⟨c,hc⟩ := cm_involution hr hn hd
  have hd' := h Q P c ⟨hr,hn,hd⟩ hc hP (a.reciprocal hx hc hs hj hB)
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,
    s,⟨hE,hi,C,P,hd',a⟩,B,hB⟩

end OtherSpectra

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CMPacketPolynomials
section



/-! # Conjugate self-duality from equality of unramified Satake polynomials -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000


open Dwork.Hecke Conjugation GoodMatrices

/-- Strong multiplicity one for a cuspidal representation and the conjugate
of its dual, stated for the good Satake polynomials. -/
def OtherSpectra.cmCriterion (Y : OtherSpectra.{u}) (D : Packets.{u}) : Prop :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    (Q : FieldView L N) (P : Packet N (Fintype.card ι)) (c : N ≃ₐ[ℚ] N),
    CM Q → ActsAsConjugation c → Y.polarized Q p P →
    Nonempty ι ∧ ∃ U : Place N → GL ι ℂ, Presents P.powerSum U ∧
      (Duality U (moved c.toRingEquiv) → D.cusp Q p P)

theorem OtherSpectra.cmCriterion.unique {Y : OtherSpectra.{u}} {D : Packets.{u}}
    (h : Y.cmCriterion D) : Y.uniqueness D := by
  intro L N ι _ _ _ _ _ _ _ p _ Q P c hQ hc hP hr
  obtain ⟨hi,U,hU,ht⟩ := h Q P c hQ hc hP
  exact ht (duality hU (moved_injective c.toRingEquiv) hr)

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end
