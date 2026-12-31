import CoreBatch10277
import CoreBatch10292
import CoreBatch00345
import CoreBatch10296
import BUFM.IntegralCyclotomy
import CoreBatch10282


-- Positive.RelabelBettiRoots
section


/-! # Extension of the full Fermat diagonal group from a common integral lattice -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

def relabel (s : ι → ZMod m) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) :
    (Slots s → rootsOfUnity m N) ≃* (Slots s → rootsOfUnity m O) :=
  MulEquiv.piCongrRight fun _ ↦ matchRoots hz hx

theorem match_value (e : j ζ = f ξ.val) (x : rootsOfUnity m N) :
    f ((matchRoots hz hx x).val.val) = j x.val.val := by
  change f (ξ.val ^ Orientation.index hz x) = _
  rw [map_pow,← e,← map_pow,Orientation.eval]

omit [DecidableEq ι] in
theorem match_tuple (e : j ζ = f ξ.val) (z : Slots s → rootsOfUnity m N)
    (t : Slots s → ZMod m) :
    tupleChar (eigenvalue f) t (relabel s hz hx z) =
      j (tupleChar (eigenvalue (RingHom.id N)) t z) := by
  unfold tupleChar Fermat.weight
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  change f ((matchRoots hz hx (z i)).val.val ^ (t i).val) = j ((z i).val.val ^ (t i).val)
  rw [map_pow,map_pow,match_value hz hx e]

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.RelabelBettiDeck
section


/-! # Compatibility of the oriented deck transformation with both coefficient maps -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

def anchor (hz : IsPrimitiveRoot ζ m) : Nˣ := Units.mk0 ζ (hz.ne_zero (NeZero.ne _))

theorem anchor_primitive : IsPrimitiveRoot (anchor hz) m :=
  IsPrimitiveRoot.coe_units_iff.mp hz

theorem match_generator (hf : Function.Injective f) (e : j ζ = f ξ.val) :
    matchRoots hz hx ⟨anchor hz,(mem_rootsOfUnity _ _).mpr (anchor_primitive hz).pow_eq_one⟩ =
      ⟨ξ,(mem_rootsOfUnity _ _).mpr hx.pow_eq_one⟩ := by
  apply Subtype.ext
  apply Units.ext
  apply hf
  rw [match_value hz hx e]
  exact e

omit [Fintype ι] in
theorem match_deck (hf : Function.Injective f) (e : j ζ = f ξ.val) (i : ι) :
    relabel s hz hx (deck s i (anchor_primitive hz)) = deck s i hx := by
  funext a
  change matchRoots hz hx (deck s i (anchor_primitive hz) a) = _
  by_cases h : a = Sum.inl i
  · subst a
    rw [deck,deck,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
    exact (map_inv _ _).trans (congrArg Inv.inv (match_generator hz hx hf e))
  rw [deck,deck,Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,map_one]

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.IdentifyMirrorGroups
section



/-! # Reduction of the diagonal automorphisms of the real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal Primes
open scoped Classical
namespace Mirror
variable {F B E : Type u} [Field F] [Field B] [Field E] {m n : ℕ} [NeZero m]
    {ω : B} {ζ : F} {u : Eˣ} (hz : IsPrimitiveRoot ζ m) (hω : IsPrimitiveRoot ω m)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000

def back : diagonals m F ≃* diagonals m B where
  toFun z := ⟨matchRoots hz (anchor_primitive hω) ∘ z.val,by
    change ∏ i, matchRoots hz (anchor_primitive hω) (z.val i) = 1
    rw [← map_prod,show ∏ i, z.val i = 1 from z.property,map_one]⟩
  invFun z := ⟨(matchRoots hz (anchor_primitive hω)).symm ∘ z.val,by
    change ∏ i, (matchRoots hz (anchor_primitive hω)).symm (z.val i) = 1
    rw [← map_prod,show ∏ i, z.val i = 1 from z.property,map_one]⟩
  left_inv z := Subtype.ext (funext fun i ↦
    (matchRoots hz (anchor_primitive hω)).symm_apply_apply (z.val i))
  right_inv z := Subtype.ext (funext fun i ↦
    (matchRoots hz (anchor_primitive hω)).apply_symm_apply (z.val i))
  map_mul' x y := Subtype.ext (funext fun i ↦ map_mul _ _ _)

theorem back_rev (z : diagonals m F) : back hz hω (rev z) = rev (back hz hω z) := rfl

theorem back_weight (z : diagonals m F) :
    weight n (back hz hω z) = matchRoots hz (anchor_primitive hω) (weight n z) := by
  simp only [weight,MonoidHom.coe_mk,OneHom.coe_mk,map_prod]
  refine prod_congr rfl (fun i _ ↦ ?_)
  split
  · rw [map_pow,map_div]
    rfl
  · rw [map_one]

theorem back_power (hu : IsPrimitiveRoot u m) (z : diagonals m F) :
    u ^ power n hz z = u ^ power n hω (back hz hω z) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    Dwork.Fermat.Orientation.match_pow (IsPrimitiveRoot.coe_units_iff.mpr hu) hω]
  unfold power
  rw [Dwork.Fermat.Orientation.eval,← map_inv,back_weight]
  rfl

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.RealPencilCorrespondence
section



/-! # The untwisted full stalk and the real correspondence in characteristic zero -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal Primes
open scoped Classical
namespace Mirror
variable {F B E : Type u} [Field F] [Field B] [Field E] {m n : ℕ} [NeZero m]
    {ω : B} {ζ : F} {u : Eˣ} (hz : IsPrimitiveRoot ζ m) (hω : IsPrimitiveRoot ω m)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
open SinglePlace.Middle Dwork.DualPair.Integral
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [CharZero E]

structure Stalk (m : ℕ) [NeZero m] (B E : Type u) [Field B] [Field E] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  ρ : diagonals m B →* Matrix W W E
  J : Matrix W W E
  flip : ∀ g, ρ g * J = J * ρ (rev g)
  inv : J * J = 1

attribute [instance] Stalk.fin Stalk.dec

def reindex : (Bool × diagonals m F) ≃ (Bool × diagonals m B) :=
  Equiv.prodCongr (Equiv.refl _) (back hz hω).toEquiv

omit [CharZero E] in
theorem same_weight (hu : IsPrimitiveRoot u m) (g : Bool × diagonals m F) :
    realWeight u (power n hz) g = realWeight u (power n hω) (reindex hz hω g) := by
  unfold realWeight symmetric
  rw [back_power hz hω hu,Fintype.card_congr (back hz hω).toEquiv]
  rfl

namespace Stalk
variable (C : Stalk m B E)

def act (g : Bool × diagonals m B) := if g.1 then C.ρ g.2 else C.J * C.ρ g.2

def projector (hω : IsPrimitiveRoot ω m) (u : Eˣ) (n : ℕ) :=
  ∑ g : Bool × diagonals m B, realWeight u (power n hω) g • C.act g

omit [CharZero E] in
theorem reduced (hu : IsPrimitiveRoot u m) :
    (∑ g : Bool × diagonals m F, realWeight u (power n hz) g •
      C.act (reindex hz hω g)) = C.projector hω u n := by
  exact Fintype.sum_equiv (reindex hz hω) _ _ (fun g ↦ by rw [same_weight hz hω hu])

end Stalk

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.MoveRealProjector
section


/-! # Transport of the real correspondence through smooth base change -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal Primes
open scoped Classical
namespace Mirror
variable {F B E : Type u} [Field F] [Field B] [Field E] {m n : ℕ} [NeZero m]
    {ω : B} {ζ : F} {u : Eˣ} (hz : IsPrimitiveRoot ζ m) (hω : IsPrimitiveRoot ω m)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
open SinglePlace.Middle Dwork.DualPair.Integral
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [CharZero E]
namespace Stalk
variable (C : Stalk m B E) (P : Frame (C.projector hω u (Fintype.card ι)) ι)

omit [CharZero E] in
theorem faithful : Function.Injective P.U.mulVec := by
  intro x y he
  have h := congrArg P.L.mulVec he
  simpa only [mulVec_mulVec,P.lu,one_mulVec] using h

omit [CharZero E] in
theorem fixed (x : C.W → E) :
    C.projector hω u (Fintype.card ι) *ᵥ x = x ↔ ∃ y, P.U *ᵥ y = x := by
  constructor
  · exact fun h ↦ ⟨P.L *ᵥ x,by rw [mulVec_mulVec,P.ul,h]⟩
  rintro ⟨y,rfl⟩
  rw [mulVec_mulVec,Parts.fix_left]

def realize (hu : IsPrimitiveRoot u m) (t : F) (q : ℕ)
    (Φ : Matrix C.W C.W E) (S : Matrix ι ι E)
    (he : P.U * S = realTwist E m (Fintype.card ι) q • (Φ * P.U))
    (hl : ∀ g : Bool × diagonals m F, (count t q g : E) =
      ∑ i ∈ Finset.range (m-2+1), (q:E)^i - Matrix.trace (C.act (reindex hz hω g) * Φ)) :
    Realization t hz u q S where
  V := C.W
  ρ := C.ρ.comp (back hz hω).toMonoidHom
  J := C.J
  flip g := C.flip (back hz hω g)
  involution := C.inv
  Φ := Φ
  trace := hl
  j := P.U
  injective := C.faithful hω P
  image x := by
    change (∑ g, realWeight u (power (Fintype.card ι) hz) g •
      C.act (reindex hz hω g)) *ᵥ x = x ↔ _
    rw [C.reduced hz hω hu]
    exact C.fixed hω P x
  twist := he

end Stalk

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.RealFullStalk
section



/-! # The real sheaf as the twisted image of the full middle cohomology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
open Coefficient
variable [CharZero V.D] [CharZero W.D] [NeZero m]
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {v : (world W)ˣ}
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 450000
open Middle Mirror GoodPencil RelativeFrobenius
open Dwork.DualPair.Integral
set_option synthInstance.maxHeartbeats 540000

abbrev toWorld (V : Curves.Valuation p) := (base V).comp (inc V)

/-- The rational realization of the correspondence defining the sheaf
of BLGHT, §4, before specializing to a number field. -/
structure Ambient (S : Sheaf π ι V) (hω : IsPrimitiveRoot ω m) (u : (world V)ˣ) where
  C : Stalk m (AlgebraicClosure K) (world V)
  r : Γ →* Matrix C.W C.W (world V)
  P : Frame (C.projector hω u (Fintype.card ι)) ι
  image : ∀ g, P.U * (toWorld V).mapMatrix (S.t g).val =
    ((Units.map S.embed.toMonoidHom (epsilon K p (π g))).val ^ ((m-1-Fintype.card ι)/2)) •
      (r g * P.U)

variable {S} {hω : IsPrimitiveRoot ω m} (M : S.Ambient hω u)
    (Y : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

omit [CharZero V.D] in
theorem Ambient.section (g : GK L) :
    M.P.U * (toWorld V).mapMatrix (S.specialized Z Y x hx g).val =
      ((Units.map S.embed.toMonoidHom (epsilon L p g)).val ^ ((m-1-Fintype.card ι)/2)) •
        (M.r (Z.path Y x hx g) * M.P.U) := by
  rw [specialized,MonoidHom.comp_apply,M.image,Z.square,Y.cyclotomic]

end Sheaf
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealStalkInertia
section



/-! # Unramifiedness and the Tate normalization at every positive Frobenius power -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
open Coefficient
variable [CharZero V.D] [CharZero W.D] [NeZero m]
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {v : (world W)ˣ}
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 450000
open Middle Mirror GoodPencil RelativeFrobenius
open Dwork.DualPair.Integral
set_option synthInstance.maxHeartbeats 540000
variable {S} {hω : IsPrimitiveRoot ω m} (M : S.Ambient hω u)
    (Y : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

omit [CharZero V.D] in
theorem Ambient.unramified {v : Place L} (hp : v ∉ atPrime L p)
    (h : ∀ w, Above w v → ∀ g, InertiaAt w g → M.r (Z.path Y x hx g) = 1) :
    Primes.Unramified (S.specialized Z Y x hx) v := by
  intro w hw g hg
  have he := M.section Z Y x hx g
  rw [inertia_law hw hp hg,map_one,Units.val_one,one_pow,one_smul,h w hw g hg,
    Matrix.one_mul] at he
  have e := congrArg (M.P.L * ·) he
  dsimp only at e
  rw [← Matrix.mul_assoc,M.P.lu,Matrix.one_mul] at e
  apply Units.ext
  have hi : Function.Injective (toWorld V) :=
    (base V).injective.comp (IsFractionRing.injective _ _)
  have hi' : Function.Injective ((toWorld V).mapMatrix : Matrix ι ι V.D →+* Matrix ι ι (world V)) :=
    Matrix.map_injective hi
  apply hi'
  rw [Units.val_one,map_one,e]

omit [CharZero V.D] in
theorem Ambient.frobenius (z : Frobenius L) (hp : z.v ∉ atPrime L p) (d : ℕ) :
    M.P.U * (toWorld V).mapMatrix (S.specialized Z Y x hx (z.φ⁻¹ ^ d)).val =
      realTwist (world V) m (Fintype.card ι) (Primes.norm z.v ^ d) •
        (M.r (Z.path Y x hx (z.φ⁻¹ ^ d)) * M.P.U) := by
  rw [M.section]
  have he : (Units.map S.embed.toMonoidHom (epsilon L p z.φ)).val =
      (Primes.norm z.v : world V) := by
    change S.embed (epsilon L p z.φ).val = _
    rw [frobenius_law L p z (below_ne.mpr hp),map_natCast]
  rw [map_pow,map_inv,map_pow,map_inv,Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val,he,realTwist,Nat.cast_pow,inv_pow,inv_pow]

end Sheaf
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.WholeRealLefschetz
section


/-! # The real fixed point formula on the full middle degree -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
open Coefficient
variable [CharZero V.D] [CharZero W.D] [NeZero m]
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {v : (world W)ˣ}
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 450000
open Middle Mirror GoodPencil RelativeFrobenius
open Dwork.DualPair.Integral
set_option synthInstance.maxHeartbeats 540000
variable {S} {hω : IsPrimitiveRoot ω m} (M : S.Ambient hω u)
    (Y : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

local instance atPrimeField (z : Frobenius L) : z.v.val.IsMaximal := res_max z.v
local instance residueField (v : Place L) [v.val.IsMaximal] : Field (residueAt v) :=
  Ideal.Quotient.field v.val

def Ambient.good : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        (∀ w, Above w z.v → ∀ g, InertiaAt w g → M.r (Z.path Y x hx g) = 1) ∧
        ∀ h : ReductionAt z.v x m, ∀ d : ℕ, 0 < d → ∀ g : Bool × diagonals m (geometric z),
          (Mirror.count (down z h.value) (Primes.norm z.v ^ d) g : world V) =
            ∑ i ∈ Finset.range (m-2+1), (Primes.norm z.v ^ d : world V)^i -
              Matrix.trace (M.C.act (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective))
                hω g) * M.r (Z.path Y x hx (z.φ⁻¹ ^ d)))

omit [CharZero V.D] in
theorem Ambient.lefschetz (hu : IsPrimitiveRoot u m) (ha : M.good Z) :
    S.Lefschetz Z hω u := by
  intro L _ _ _ Y hr x hx
  obtain ⟨T,hT,ht⟩ := ha Y hr x hx
  refine ⟨T ∪ atPrime L p,hT.union (atPrime_finite L p),fun z hz ↦ ?_⟩
  have hp : z.v ∉ atPrime L p := fun h ↦ hz (.inr h)
  obtain ⟨h1,h2⟩ := ht z (fun h ↦ hz (.inl h))
  refine ⟨M.unramified Z Y x hx hp h1,fun h d hd ↦ ⟨?_⟩⟩
  exact M.C.realize (primitive z h (hω.map_of_injective Y.e.injective)) hω M.P hu _ _ _ _
    (M.frobenius Z Y x hx z hp d) (fun g ↦ by rw [Nat.cast_pow];exact h2 h d hd g)

end Sheaf
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.BettiDiagonalAction
section


/-! # Renormalizing the integral diagonal action at a coefficient prime -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000
variable {a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ}

def bettiAt (R : Type u) [CommRing R] {H : Type u} [Group H]
    (c : H →* Matrix W W ℤ) : H →* Matrix W W R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp c

def integralAt (a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ)
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) :
    (Slots s → rootsOfUnity m O) →* Matrix W W O :=
  (bettiAt O a).comp (relabel s hz hx).symm.toMonoidHom

omit [DecidableEq ι] [IsDomain O] in
theorem cast_square (j : N →+* E) (f : O →+* E) {H : Type u} [Group H]
    (c : H →* Matrix W W ℤ) (g : H) :
    f.mapMatrix (bettiAt O c g) = j.mapMatrix (bettiAt N c g) := by
  ext i k
  change f (↑(c g i k) : O) = j (↑(c g i k) : N)
  rw [map_intCast,map_intCast]

omit [DecidableEq ι] [Fintype ι] in
theorem labelled (z : Slots s → rootsOfUnity m N) :
    integralAt a hz hx (relabel s hz hx z) = bettiAt O a z :=
  congrArg (bettiAt O a) ((relabel s hz hx).symm_apply_apply _)

omit [Fintype ι] in
theorem oriented (hf : Function.Injective f) (e : j ζ = f ξ.val) (i : ι) :
    integralAt a hz hx (deck s i hx) = bettiAt O a (deck s i (anchor_primitive hz)) := by
  rw [← match_deck hz hx hf e,labelled]

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.BettiPairing
section


/-! # Base change of the unimodular integral pairing and the commuting actions -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000
variable {a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ}

variable {J : GL W ℤ} {H : Type u} [Group H] {r : H →* Matrix W W ℤ}
abbrev formAt (R : Type u) [CommRing R] (J : GL W ℤ) :=
  GeneralLinearGroup.map (Int.castRingHom R) J

theorem skewAt (O : Type u) [CommRing O] (h : J.valᵀ = -J.val) :
    (formAt O J).valᵀ = -(formAt O J).val := by
  change (Int.castRingHom O).mapMatrix (J.valᵀ) = - (Int.castRingHom O).mapMatrix J.val
  rw [h,map_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem cupAt (h : ∀ z, (a z)ᵀ * J.val * a z = J.val)
    (z : Slots s → rootsOfUnity m O) :
    (integralAt a hz hx z)ᵀ * (formAt O J).val * integralAt a hz hx z = (formAt O J).val := by
  obtain ⟨z,rfl⟩ := (relabel s hz hx).surjective z
  have e := congrArg (Int.castRingHom O).mapMatrix (h z)
  rw [map_mul,map_mul] at e
  rw [labelled]
  exact e

omit [DecidableEq ι] in
theorem commuteAt (h : ∀ g (z : symmetry s N), r g * a z.val = a z.val * r g)
    (g : H) (z : symmetry s O) :
    bettiAt O r g * integralAt a hz hx z.val =
      integralAt a hz hx z.val * bettiAt O r g := by
  obtain ⟨z,rfl⟩ := (matchGroup s hz hx).surjective z
  have e := congrArg (Int.castRingHom O).mapMatrix (h g z)
  rw [map_mul,map_mul] at e
  change _ * integralAt a hz hx (relabel s hz hx z.val) =
    integralAt a hz hx (relabel s hz hx z.val) * _
  rw [labelled]
  exact e

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.MatchBettiCharacter
section



/-! # Identifying the selected character at either coefficient prime -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000
variable {a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ}

omit [DecidableEq ι] in
theorem character_match (e : j ζ = f ξ.val) :
    scalarWeight (matchGroup s hz hx) f (select s O) =
      scalarWeight (MulEquiv.refl (symmetry s N)) j (select s N) := by
  apply MonoidHom.ext
  intro z
  change Units.map f.toMonoidHom (∏ i, (matchRoots hz hx (z.val i)).val ^ (exponentAt s i).val) =
    Units.map j.toMonoidHom (∏ i, (z.val i).val ^ (exponentAt s i).val)
  rw [map_prod,map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_pow,map_pow]
  exact congrArg (fun t : Eˣ ↦ t ^ (exponentAt s i).val) (Units.ext (match_value hz hx e (z.val i)))

omit [DecidableEq ι] in
theorem action_match (j : N →+* E) (f : O →+* E) :
    scalarAction (matchGroup s hz hx) f ((integralAt a hz hx).comp (symmetry s O).subtype) =
      scalarAction (MulEquiv.refl (symmetry s N)) j ((bettiAt N a).comp (symmetry s N).subtype) := by
  apply MonoidHom.ext
  intro z
  change f.mapMatrix (integralAt a hz hx (relabel s hz hx z.val)) =
    j.mapMatrix (bettiAt N a z.val)
  rw [labelled,cast_square j]


end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.CommonFermatEigenbasis
section


/-! # A single rational Fermat eigenbasis gives the two geometric decompositions -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000
variable {a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ}

def extend_basis
    (B : Decomposition s (RingHom.id N) (bettiAt N a))
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) (e : j ζ = f ξ.val) :
    Decomposition s f (integralAt a hz hx) where
  U := B.U.map j
  L := B.L.map j
  ul := by rw [← Matrix.map_mul,B.ul,Matrix.map_one _ (map_zero j) (map_one j)]
  lu := by rw [← Matrix.map_mul,B.lu,Matrix.map_one _ (map_zero j) (map_one j)]
  eigen z := by
    obtain ⟨z,rfl⟩ := (relabel s hz hx).surjective z
    have he := congrArg (Matrix.map · j) (B.eigen z)
    simp only [Matrix.map_mul,Matrix.diagonal_map (map_zero j)] at he
    rw [labelled,cast_square j f]
    simp only [match_tuple hz hx e]
    exact he

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.MatchBettiProjector
section


/-! # The character projector from a single number field -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000
variable {a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ}

abbrev denominator (s : ι → ZMod m) (N : Type u) [Field N] :=
  (Fintype.card (symmetry s N) : N)⁻¹

theorem denominator_spec (s : ι → ZMod m) (N : Type u) [Field N] [CharZero N] :
    denominator s N * (Fintype.card (symmetry s N) : N) = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def bettiProjector (a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ) :=
  part ((bettiAt N a).comp (symmetry s N).subtype) (select s N) (denominator s N)

theorem projector_match [CharZero N] (e : j ζ = f ξ.val)
    {c : O} (hc : c * (Fintype.card (symmetry s O) : O) = 1) :
    j.mapMatrix (bettiProjector a) =
      f.mapMatrix (part ((integralAt a hz hx).comp (symmetry s O).subtype) (select s O) c) := by
  rw [bettiProjector,
    ← change_projector (MulEquiv.refl (symmetry s N)) j _ (select s N) (denominator_spec s N),
    ← change_projector (matchGroup s hz hx) f _ (select s O) hc,character_match hz hx e,
    action_match hz hx j f]


end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.ComposedRootLabels
section



/-! # Transitivity of diagonal labels through the common Betti fibre -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Fermat Matching
open scoped Classical
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
variable {m : ℕ} [NeZero m] {F N O : Type u} [Field F] [Field N] [CommRing O] [IsDomain O]
    {β : F} {ζ : N} {ξ : Oˣ} (hb : IsPrimitiveRoot β m)
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    {ι W : Type u} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {s : ι → ZMod m}

theorem through_anchor (x : rootsOfUnity m F) :
    matchRoots hz hx (matchRoots hb (anchor_primitive hz) x) = liftRoot hb hx x := by
  apply Subtype.ext
  change ξ ^ Orientation.index hz (matchRoots hb (anchor_primitive hz) x) =
    ξ ^ Orientation.index hb x
  have h₁ : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NeZero.pos m,hz.pow_eq_one⟩
  have h₂ : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NeZero.pos m,hx.pow_eq_one⟩
  rw [h₂.pow_eq_pow_iff_modEq,hx.eq_orderOf.symm.trans hz.eq_orderOf,← h₁.pow_eq_pow_iff_modEq]
  exact Orientation.eval hz _

variable (a : (Slots s → rootsOfUnity m N) →* Matrix W W ℤ)

omit [Fintype ι] [DecidableEq ι] in
theorem via_betti (z : Slots s → rootsOfUnity m F) :
    integralAt a hz hx (liftRoot hb hx ∘ z) =
      bettiAt O a (matchRoots hb (anchor_primitive hz) ∘ z) := by
  have he : liftRoot hb hx ∘ z = relabel s hz hx (matchRoots hb (anchor_primitive hz) ∘ z) :=
    funext fun i ↦ (through_anchor hb hz hx (z i)).symm
  rw [he,labelled]

omit [Fintype ι] [DecidableEq ι] in
theorem rational_square {p : ℕ} [Fact p.Prime] {E : Type u} [Field E]
    (i : ℚ_[p] →+* E) (f : O →+* E) (z : Slots s → rootsOfUnity m F) :
    i.mapMatrix ((Int.castRingHom ℚ_[p]).mapMatrix (a (matchRoots hb (anchor_primitive hz) ∘ z))) =
    f.mapMatrix (integralAt a hz hx (liftRoot hb hx ∘ z)) := by
  rw [via_betti]
  ext j k
  exact (map_intCast i _).trans (map_intCast f _).symm

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.ThePermutationOfFermatCharactersWhenThePrimitiveRootChanges
section



/-! # Permutation of all Fermat characters under a change of primitive root -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}
def scale (w : (ZMod m)ˣ) (t : Characters α m) : Characters α m where
  val i := w.val * t.val i
  prop := by
    constructor
    · intro i he
      exact (t.prop.1 i) ((Units.mul_right_inj w).mp (he.trans (mul_zero w.val).symm))
    · rw [← Finset.mul_sum,t.prop.2,mul_zero]

def permute (w : (ZMod m)ˣ) : Characters α m ≃ Characters α m where
  toFun := scale w⁻¹
  invFun := scale w
  left_inv t := Characters.ext (funext fun i ↦ by
    change w.val * ((w⁻¹).val * t.val i) = _
    rw [← mul_assoc,Units.mul_inv,one_mul])
  right_inv t := Characters.ext (funext fun i ↦ by
    change (w⁻¹).val * (w.val * t.val i) = _
    rw [← mul_assoc,Units.inv_mul,one_mul])

theorem primitive_scaling {a b : E} (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m) :
    ∃ w : (ZMod m)ˣ, a = b ^ w.val.val := by
  obtain ⟨n,hn,he⟩ := hb.eq_pow_of_pow_eq_one ha.pow_eq_one
  have hu : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr
    ((hb.pow_iff_coprime (NeZero.pos m) n).mp (he.symm ▸ ha))
  exact ⟨hu.unit,by rw [hu.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt hn,he]⟩

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.EachDiagonalCoordinateUnderTheChangeOfPrimitiveRoot
section


/-! # The value of a single diagonal coordinate after changing the primitive root -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

include hz hx in
theorem root_value (hη : IsPrimitiveRoot (f ξ.val) m) (e : j ζ = f ξ.val ^ w.val.val)
    (z : rootsOfUnity m N) (a : ZMod m) :
    f ((matchRoots hz hx z).val.val ^ a.val) =
      j (z.val.val ^ ((w⁻¹).val * a).val) := by
  have hm : f (matchRoots hz hx z).val.val = f ξ.val ^ Orientation.index hz z :=
    map_pow f _ _
  rw [map_pow,map_pow,hm,← Orientation.eval hz z,map_pow,pow_right_comm,
    pow_right_comm (j ζ),pullback_exponent hη e]

include hz hx in
omit [DecidableEq ι] in
theorem coordinate_value (hη : IsPrimitiveRoot (f ξ.val) m) (e : j ζ = f ξ.val ^ w.val.val)
    (z : symmetry s N) (t : Characters (Slots s) m) :
    f (coordinate s O t.val (matchGroup s hz hx z)).val =
      j (coordinate s N ((permute w) t).val z).val := by
  rw [eval,eval]
  unfold tupleChar Fermat.weight
  apply prod_congr rfl
  intro a _
  exact root_value hz hx hη e (z.val a) (t.val a)

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end
