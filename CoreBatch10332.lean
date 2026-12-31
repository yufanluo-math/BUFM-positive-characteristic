import CoreBatch10304
import CoreBatch10305
import CoreBatch00345
import CoreBatch00364
import CoreBatch00352
import CoreBatch00756
import CoreBatch00749
import CoreBatch00388
import CoreBatch10013
import CoreBatch00754
import CoreBatch10274
import CoreBatch10277
import CoreBatch00105
import CoreBatch10272
import CoreBatch00303
import CoreBatch00293
import CoreBatch00369
import CoreBatch10317


-- Positive.CommonBettiStalk
section




/-! # One integral Betti stalk with its intersection form and the topological monodromy -/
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

structure Betti (A : Generators pr) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m) where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  J : GL W ℤ
  skew : J.valᵀ = -J.val
  a : (Slots (labels D e) → rootsOfUnity D.m N) →* Matrix W W ℤ
  cup : ∀ z, (a z)ᵀ * J.val * a z = J.val
  fermat : Decomposition (labels D e) (RingHom.id N) (bettiAt N a)
  r : A.Δ →* Matrix W W ℤ
  comm : ∀ g (z : symmetry (labels D e) N), r g * a z.val = a z.val * r g
  origin : ∃ i : ι, r A.b = a (deck (labels D e) i (anchor_primitive hz))

attribute [instance] Betti.fin Betti.dec

structure EtaleStalk (B : Betti A e hz) (δ : GK L →* ℤ)
    (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] where
  V : Curves.Valuation.{u} p
  [zero : CharZero V.D]
  κ : ℤ_[p] →+* V.D
  f : k ≃+* ResidueField V.D
  ξ : V.Dˣ
  primitive : IsPrimitiveRoot ξ D.m
  j : N →+* Closure V.D
  orient : j ζ = algebraMap V.D (Closure V.D) ξ.val
  s : Γ →* Matrix B.W B.W V.D
  sim : ∀ g, (s g)ᵀ * (formAt V.D B.J).val * s g =
    (cyclicPower L κ ((D.m:ℤ)-2) (pr g)).val • (formAt V.D B.J).val
  conjugate : ∀ g (z : symmetry (labels D e) N),
    s g * bettiAt V.D B.a z.val =
      bettiAt V.D B.a (if δ (pr g) = 1 then z.val else z.val⁻¹) * s g
  continuous : ∀ n : ℕ, IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (s g)
  pull : ∀ t : A.w.ker, s (A.j t) = bettiAt V.D B.r t.val

attribute [instance] EtaleStalk.zero

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ComparisonOnBettiStalk
section


/-! # Deriving the full integral middle cohomology and its power-map descent -/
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
variable {B : Betti A e hz} (T : EtaleStalk B δ k p)

namespace EtaleStalk

def middle : Middle δ pr e k p where
  V := T.V
  κ := T.κ
  f := T.f
  ξ := T.ξ
  primitive := T.primitive
  W := B.W
  J := formAt T.V.D B.J
  skew := skewAt T.V.D B.skew
  a := integralAt B.a hz T.primitive
  cup := cupAt hz T.primitive B.cup
  fermat := extend_basis B.fermat hz T.primitive T.orient
  s := T.s
  sim := T.sim
  conjugate := by
    intro g z
    obtain ⟨y,rfl⟩ := (matchGroup (labels D e) hz T.primitive).surjective z
    let u := Diagonal.relabel (labels D e) hz T.primitive
    change T.s g * integralAt B.a hz T.primitive (u y.val) =
      integralAt B.a hz T.primitive (if δ (pr g) = 1 then u y.val else (u y.val)⁻¹) * T.s g
    rw [← map_inv,← apply_ite u]
    exact (congrArg (T.s g * ·) (labelled (a := B.a) hz T.primitive y.val)).trans
      ((T.conjugate g y).trans (congrArg (· * T.s g) (labelled hz T.primitive _).symm))
  continuous := T.continuous

def descent : Middle.Descent A T.middle where
  r := bettiAt T.V.D B.r
  pull := T.pull
  comm := commuteAt hz T.primitive B.comm
  origin := by
    obtain ⟨i,hi⟩ := B.origin
    refine ⟨i,?_⟩
    change (Int.castRingHom T.V.D).mapMatrix (B.r A.b) =
      integralAt B.a hz T.primitive (deck (labels D e) i T.primitive)
    rw [hi,oriented hz T.primitive T.middle.injection T.orient]
    rfl

end EtaleStalk

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.RestrictedBettiMonodromy
section



/-! # The monodromy of the number-field summand of the Betti stalk -/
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

namespace Betti
variable (B : Betti A e hz)

def basis : Frame (bettiProjector B.a) ι := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [rank_eq e];have := D.n_pos;omega)
  have hc := denominator_spec (labels D e) N
  exact Classical.choice (Integral.frame (idem _ _ hc)
    (Diagonal.rank (admissible D e) B.fermat (RingHom.id N).injective (anchor_primitive hz) hc))

omit [NumberField L] [NumberField N] [Algebra L N] in
theorem preserves (g : A.Δ) :
    bettiAt N B.r g * bettiProjector B.a = bettiProjector B.a * bettiAt N B.r g := by
  let s := labels D e
  let a := (bettiAt N B.a).comp (symmetry s N).subtype
  have hs (z : symmetry s N) : bettiAt N B.r g * a z =
      a (if (1 : ℤ) = 1 then z else z⁻¹) * bettiAt N B.r g := by
    rw [if_pos rfl]
    exact ((Int.castRingHom N).mapMatrix.map_mul _ _).symm.trans
      ((congrArg (Int.castRingHom N).mapMatrix (B.comm g z)).trans
        ((Int.castRingHom N).mapMatrix.map_mul _ _))
  exact transport (select s N) (denominator s N) hs

def restriction : A.Δ →* GL ι N :=
  B.basis.cut (bettiAt N B.r) B.preserves

end Betti


end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.CommonMonodromyComparison
section




/-! # Conjugacy of restricted monodromy at all coefficient primes -/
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
variable {B : Betti A e hz} (T : EtaleStalk B δ k p)

omit [NumberField L] [Algebra L N] in
theorem EtaleStalk.conjugacy (h : (D.m : k) ≠ 0) :
    ∃ C : GL ι (Closure T.V.D), ∀ g,
      GeneralLinearGroup.map (algebraMap T.V.D (Closure T.V.D)) (T.descent.restriction h g) =
        C * GeneralLinearGroup.map T.j (B.restriction g) * C⁻¹ := by
  have hp : T.j.mapMatrix (bettiProjector B.a) =
      (algebraMap T.V.D (Closure T.V.D)).mapMatrix (T.middle.summands h).P :=
    projector_match hz T.primitive T.orient (T.middle.order_unit h).val_inv_mul
  exact B.basis.conjugacy (T.middle.basisOn h) T.j _ hp (bettiAt N B.r) T.descent.r
    B.preserves (T.descent.preserves h) (cast_square T.j _ B.r)


end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TransferBettiLocalTypes
section





/-! # Both characteristic-zero local types from one topological computation -/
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
variable {B : Betti A e hz} (T : EtaleStalk B δ k p)

structure Betti.LocalTypes (B : Betti A e hz) : Prop where
  one : Transvection (B.restriction A.b * (B.restriction A.a)⁻¹)
  infinity : Long ((Matrix.toLin' (B.restriction A.a).val) ^ D.m - 1)

omit [NumberField L] [Algebra L N] in
theorem EtaleStalk.localTypes (hb : B.LocalTypes) (h : (D.m : k) ≠ 0) :
    T.descent.LocalTypes h := by
  obtain ⟨C,hC⟩ := T.conjugacy h
  constructor
  · have ht := (hb.one.extend T.j).conjugate C
    have ht' : Transvection
        (GeneralLinearGroup.map (algebraMap T.V.D (Closure T.V.D)) (T.descent.restriction h A.b) *
        (GeneralLinearGroup.map (algebraMap T.V.D (Closure T.V.D)) (T.descent.restriction h A.a))⁻¹) := by
      rw [hC,hC]
      simpa only [map_mul,map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using ht
    exact ht'
  · have hi := extend_single_block T.j C hb.infinity
    rw [← hC] at hi
    exact hi


end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.PrimeAdicBettiComparison
section




/-! # Étale comparison on the full integral stalk before extension of scalars -/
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


/-- Integral cohomology with its ordinary p-adic topology. No field of
residues or cyclotomic embedding enters these comparisons. -/
structure IntegralStalk (B : Betti A e hz) (δ : GK L →* ℤ) (p : ℕ) [Fact p.Prime] where
  s : Γ →* Matrix B.W B.W ℤ_[p]
  continuous : ∀ i j, Continuous fun g ↦ s g i j
  sim : ∀ g, (s g)ᵀ * (Int.castRingHom ℤ_[p]).mapMatrix B.J.val * s g =
    ((epsilon L p (pr g)) ^ ((2:ℤ)-D.m)).val • (Int.castRingHom ℤ_[p]).mapMatrix B.J.val
  conjugate : ∀ g (z : symmetry (labels D e) N),
    s g * (Int.castRingHom ℤ_[p]).mapMatrix (B.a z.val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (B.a (if δ (pr g) = 1 then z.val else z.val⁻¹)) * s g
  pull : ∀ t : A.w.ker, s (A.j t) = (Int.castRingHom ℤ_[p]).mapMatrix (B.r t.val)

namespace IntegralStalk
variable {B : Betti A e hz} (T : IntegralStalk B δ p)
    {V : Curves.Valuation.{u} p} (κ : ℤ_[p] →+* V.D)

theorem integral_matrix {W : Type u} [Fintype W] [DecidableEq W] (b : Matrix W W ℤ) :
    κ.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix b) = (Int.castRingHom V.D).mapMatrix b := by
  ext i j
  change κ ((b i j : ℤ) : ℤ_[p]) = ((b i j : ℤ) : V.D)
  exact map_intCast κ _

omit [NumberField L] in
theorem extended_multiplier (g : GK L) (m : ℕ) :
    κ ((epsilon L p g ^ ((2:ℤ)-m)).val) = (cyclicPower L κ ((m:ℤ)-2) g).val := by
  change (Units.map κ.toMonoidHom (epsilon L p g ^ ((2:ℤ)-m))).val =
    ((Units.map κ.toMonoidHom (epsilon L p g)⁻¹) ^ ((m:ℤ)-2)).val
  rw [map_zpow,map_inv,← neg_sub ((m:ℕ):ℤ) 2,zpow_neg,inv_zpow]

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.BaseChangeOfIntegralStalk
section


/-! # Extension of the common pairing and all the integral comparison maps -/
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


namespace IntegralStalk
variable {B : Betti A e hz} (T : IntegralStalk B δ p)
    {V : Curves.Valuation.{u} p} (κ : ℤ_[p] →+* V.D)

theorem scale_matrix {W : Type u} [Fintype W] [DecidableEq W]
    (x : ℤ_[p]) (b : Matrix W W ℤ_[p]) :
    κ.mapMatrix (x • b) = κ x • κ.mapMatrix b := by
  ext i j
  exact map_mul κ x (b i j)

def extend [CharZero V.D] (f : k ≃+* ResidueField V.D)
    (ξ : V.Dˣ) (hx : IsPrimitiveRoot ξ D.m)
    (j : N →+* Closure V.D) (hj : j ζ = algebraMap V.D (Closure V.D) ξ.val) :
    EtaleStalk B δ k p where
  V := V
  κ := κ
  f := f
  ξ := ξ
  primitive := hx
  j := j
  orient := hj
  s := κ.mapMatrix.toMonoidHom.comp T.s
  sim := by
    intro g
    have h := congrArg κ.mapMatrix (T.sim g)
    rw [map_mul,map_mul,scale_matrix,integral_matrix,extended_multiplier] at h
    exact h
  conjugate := by
    intro g z
    have h := congrArg κ.mapMatrix (T.conjugate g z)
    rw [map_mul,map_mul,integral_matrix,integral_matrix] at h
    exact h
  continuous := finite_precision κ T.s T.continuous
  pull := by
    intro t
    change κ.mapMatrix (T.s (A.j t)) = _
    rw [T.pull,integral_matrix]
    rfl

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.UnramifiedStalkCoefficients
section


/-! # Coefficient choices for a fixed integral stalk -/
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


/-- Coefficients and an embedding with a specified root of unity.
All of these data are constructed before any geometric comparison. -/
structure ScalarChoice {m : ℕ} (hz : IsPrimitiveRoot ζ m)
    (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] where
  V : Curves.Valuation.{u} p
  [zero : CharZero V.D]
  unramified : Nonempty (V.D ≃+* WittVector p k)
  f : k ≃+* ResidueField V.D
  ξ : V.Dˣ
  primitive : IsPrimitiveRoot ξ m
  j : N →+* Closure V.D
  orient : j ζ = algebraMap V.D (Closure V.D) ξ.val

attribute [instance] ScalarChoice.zero

theorem scalar_choice [Finite k] [CharP k p] {m : ℕ} [NeZero m] (hz : IsPrimitiveRoot ζ m)
    (hd : m ∣ Nat.card k - 1) : Nonempty (ScalarChoice hz k p) := by
  obtain ⟨V,h,f,e⟩ := witt_residue p k
  letI := h
  let j := (IsAlgClosed.lift (R := ℚ) (S := N) (M := Closure V.D)).toRingHom
  obtain ⟨x,hx,hj⟩ := realize_root f hd hz j
  exact ⟨⟨V,e,f,x,hx,j,hj⟩⟩

def IntegralStalk.specialize {B : Betti A e hz} (T : IntegralStalk B δ p)
    (C : ScalarChoice hz k p) : EtaleStalk B δ k p :=
  T.extend (V := C.V) (canonical p C.V.D).exists.choose C.f C.ξ C.primitive C.j C.orient
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicAtComplexFermat
section



/-! # The complex Fermat fibre in the dyadic construction -/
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

structure ComplexBetti (A : Generators pr) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m) where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  J : GL W ℤ
  skew : J.valᵀ = -J.val
  a : (Slots (labels D e) → rootsOfUnity D.m N) →* Matrix W W ℤ
  cup : ∀ z, (a z)ᵀ * J.val * a z = J.val
  j : N →+* ℂ
  basis : RealCohomology.Descent.ComplexBasis (bettiAt N a)
    (RealCohomology.Descent.tuple N) j
  r : A.Δ →* Matrix W W ℤ
  comm : ∀ g (z : symmetry (labels D e) N), r g * a z.val = a z.val * r g
  origin : ∃ i : ι, r A.b = a (deck (labels D e) i (anchor_primitive hz))

attribute [instance] ComplexBetti.fin ComplexBetti.dec

def ComplexBetti.lines (X : ComplexBetti A e hz) :
    Decomposition (labels D e) (RingHom.id N) (bettiAt N X.a) :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨U,L,hu,hl,he⟩ := X.basis.descend
      (RealCohomology.Descent.distinct (anchor_primitive hz))
    refine ⟨⟨U,L,hu,hl,fun z ↦ ?_⟩⟩
    exact he z)

def ComplexBetti.betti (X : ComplexBetti A e hz) : Betti A e hz :=
  ⟨X.W,X.J,X.skew,X.a,X.cup,X.lines,X.r,X.comm,X.origin⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.CharacterBoundaryFromCovers
section





/-! # The full Dwork pencil at the puncture before taking character parts -/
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

namespace Middle.Descent
variable {T : Middle δ pr e k p} {A : Generators pr} (R : Descent A T)
    (h : (D.m : k) ≠ 0)

open Specialization Ordinary

def atInfinity (R : Descent A T) (J : Path δ pr Q') (t : K) : Prop :=
  ∀ v : Place K, ¬ Primes.below v ∣ D.m → Primes.below v ≠ p → Small v 1 t →
    ∀ w, Above w v → Nonempty (PuncturedBase t (fun x ↦ T.s (J.inside x)) w T.integralAction
      (R.r (A.a ^ D.m)))

omit [NumberField L] [NumberField H] [Algebra L H] in
theorem boundary (t₀ : R.LocalTypes h) {J : Path δ pr Q'} {t : K} (hb : R.atInfinity J t) :
    letI := matrixOrder ι
    Boundary ((R.monodromy h t₀).geometric h) p t ((T.lattice h).extended J) := by
  letI := matrixOrder ι
  have hi : Function.Injective T.scalars :=
    (base T.V).injective.comp (IsFractionRing.injective _ _)
  refine ⟨T.scalars,hi,fun v hd hp ht w hw ↦ ?_⟩
  obtain ⟨B⟩ := hb v hd hp ht w hw
  refine B.diagram hw ht (T.basisOn h) ((R.restriction h A.a)^D.m) ?_ T.scalars
    ((T.lattice h).extended J) (fun g ↦ ?_)
  · rw [← map_pow]
    rfl
  change T.scalars.mapMatrix ((T.lattice h).pair.top (J.inside g)).val = _
  rw [T.positive_action h _ (J.positive g)]
  rfl

end Middle.Descent

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.SymplecticCohomology
section



/-! # The real point from a pair of projected cohomology representations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}
inductive SymplecticCohomology (p : ℕ) [Fact p.Prime] (A₀ : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (C : AlgebraicField F) : Prop
  | point {L : Type u} [Field L] [NumberField L] [Algebra F L] (W : FieldView F L)
      (hr : RealBase L) (hd : W.subfield.fieldRange ⊓ C = ⊥)
      {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
      (f : k →+* ResidueField R.D) (h : ℕ) (roots : RootList p h ι R.D)
      (large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField R.D))
      (w : GK L →* GL ι R.D) (J : GL ι R.D) (u : GL ι (ResidueField R.D))
      (hw : Equation id w J (cyclicPower L κ ((Fintype.card ι:ℤ)-1)))
      (ha : J.valᵀ = -J.val)
      (hrep : ∀ g, (u⁻¹ * GeneralLinearGroup.map (residue R.D) (w g) * u).val =
        f.mapMatrix (s (W.emb g)).val)
      (hform : u.inv * (residue R.D).mapMatrix J.val * u.invᵀ = f.mapMatrix P.val)
      {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
      (j : FractionRing R.D →+* E) (T : GK L →* GL ι E)
      {Ω : Type u} [Field Ω] (i : E →+* Ω) (π : ParameterData L ι Ω)
      (hj : AdicMap j) (hrd : ∀ n, IsLocallyConstant (modLevel w n))
      (aux : Auxiliary π j i w) (aut : AutomorphicAt π p i T)
      (hT : A₀.real (j.comp ((inc R).comp κ)) T)

variable {C : AlgebraicField F}

omit [NumberField F] [Finite k] [CharP k p] in
theorem SymplecticCohomology.certify (A : Arithmetic.{u}) (hn : 0 < Fintype.card ι)
    (a : SymplecticCohomology p A₀ s P C) : SymplecticPoint p A₀ s P C := by
  letI := Fintype.card_pos_iff.mp hn
  cases a with
  | point W hr hd κ f h roots large w J u hw ha hrep hform j T i π hj hrd aux aut hT =>
    obtain ⟨ht,hs,⟨Z⟩⟩ := aux.untwisted A aut hj hrd
    exact .point W hr hd κ f h roots large w J u hw ha hrep hform j T ht hs Z hT

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SymplecticFamilies
section


/-! # The cohomological input for the symplectic construction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

def SymplecticFamilies (A₀ : Spectra.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F : Type u) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∀ (ι k : Type u) [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k p],
    0 < Fintype.card ι → Even (Fintype.card ι) →
    ∀ (s : GK F →* GL ι k) (P : GL ι k),
    IsLocallyConstant s → Equation id s P (oddChar p (Fintype.card ι) k (MonoidHom.id (GK F))) →
    P.valᵀ = -P.val → (∀ i, P.val i i = 0) →
    ∀ B : AlgebraicField F, FiniteDimensional F B → IsGalois F B → SymplecticCohomology p A₀ s P B

theorem SymplecticFamilies.specialize (A : Arithmetic.{u}) (h : SymplecticFamilies A₀) :
    SymplecticSpecialization A₀ := by
  intro p _ hp F _ _ hF ι k _ _ _ _ _ hn he s P hl hs ha hd B hf hg
  exact (h p hp F hF ι k hn he s P hl hs ha hd B hf hg).certify A hn

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ParameterBeforeTwist
section





/-! # Twisting principal series compatibility on the local Weil group -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L}

open PositiveBG PositiveBG.OrdinaryGroup PositiveBG.PlaceRing Filter Topology
variable {k : J}
set_option maxHeartbeats 3000000

open Primes
variable {F : Type u} [Field F] {Z : MarkedSet p J}
    [Fact p.Prime] {A : ResidueMaps Z P L}
set_option synthInstance.maxHeartbeats 242000

namespace AtResidue
variable {G H W U : Type u} [Group G] [Group H] [Group U] [TopologicalSpace U]
    [AddCommGroup W] [Module F W] [CharZero F] [Nonempty ι]
    {e : localGL L ι k →* U} {a : localGL L ι k →* Module.End F W}
    {ρ : G →* Matrix ι ι F} {π : H →* G} {recip : H →* (L k).Fˣ}
    {η : H →* F} {n : H →* Matrix ι ι F} (D : AtResidue A k F)
set_option maxHeartbeats 4200000

def FromGalois (a : localGL L ι k →* Module.End F W)
    (n : H →* Matrix ι ι F) (recip : H →* (L k).Fˣ) : Prop :=
  letI := D.t.top
  letI := D.t.ring
  ∀ ψ, (D.frame ι).PrincipalEmbedding D.d D.w.ne_zero a ψ →
    Nonempty (Monodromy.Data n (MonoidHom.id H)
      (fun i ↦ (ψ i * D.d.unramified (pow_ne_zero (Fintype.card ι-1) D.w.ne_zero)).comp recip))

variable {D}

omit [Fintype J] [DecidableEq J] [Fact p.Prime] [CharZero F] [Nonempty ι] in
theorem FromGalois.twist (h : D.FromGalois a n recip)
    (he : ∀ g, ρ (π g) = η g • n g) :
    letI := D.t.top
    letI := D.t.ring
    ∀ ψ, (D.frame ι).PrincipalEmbedding D.d D.w.ne_zero a ψ →
      Nonempty (Monodromy.Data ρ π
        (fun i ↦ galoisCharacter D.d D.w.ne_zero recip η (Fintype.card ι) (ψ i))) := by
  letI := D.t.top
  letI := D.t.ring
  intro ψ hp
  obtain ⟨B⟩ := h ψ hp
  exact ⟨B.by_character η he⟩

end AtResidue

end BUFM.Control.Panel

end
end


-- Positive.LocalWeilAssemblies
section


/-! # Reassembling the old and auxiliary comparisons with a specified Weil restriction -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L}

open PositiveBG PositiveBG.OrdinaryGroup PositiveBG.PlaceRing Filter Topology
variable {k : J}
set_option maxHeartbeats 3000000

open Primes
variable {F : Type u} [Field F] {Z : MarkedSet p J}
    [Fact p.Prime] {A : ResidueMaps Z P L}
set_option synthInstance.maxHeartbeats 242000

namespace AtResidue
variable {G H W U : Type u} [Group G] [Group H] [Group U] [TopologicalSpace U]
    [AddCommGroup W] [Module F W] [CharZero F] [Nonempty ι]
    {e : localGL L ι k →* U} {a : localGL L ι k →* Module.End F W}
    {ρ : G →* Matrix ι ι F} {π : H →* G} {recip : H →* (L k).Fˣ}
    {η : H →* F} {n : H →* Matrix ι ι F} (D : AtResidue A k F)
set_option maxHeartbeats 4200000

variable {D}

def FromGalois.old
    (h : D.FromGalois a n recip) (he : ∀ g, ρ (π g) = η g • n g)
    (hc : letI := D.t.top; Continuous e)
    {f u : H} (hf : recip f = (L k).uniformizer⁻¹)
    (hu : recip u = (L k).unitEmbed D.x) (hη : η u = 1)
    : OldWeil A k e a ρ (π u) := by
  letI := D.t.top
  letI := D.t.ring
  exact
    { n := Fintype.card ι
      D := D.frame ι
      choice := D.value
      w₀ := D.w.val
      B := D.model ι
      support := (D.bz ι (D.frame ι)).1
      continuous := hc
      Weil := H
      π := π
      recip := recip
      tw := η
      f := f
      u := u
      inertia := rfl
      uniformizer := hf
      value := hu
      unramified := hη
      comparison := h.twist he }

def FromGalois.auxiliary [Algebra O F]
    (h : D.FromGalois a n recip) (he : ∀ g, ρ (π g) = η g • n g)
    (hc : letI := D.t.top; Continuous e)
    {f u : H} (hf : recip f = (L k).uniformizer⁻¹)
    (hu : recip u = (L k).unitEmbed D.x) (hη : η u = 1)
    (hp : 0 < j) (ht : η f = algebraMap O F (P.twist k).val) :
    WeilOnSimple A k e a ρ (π f) (π u) := by
  letI := D.t.top
  letI := D.t.ring
  exact
    { n := Fintype.card ι
      D := D.frame ι
      unit := D.value
      w := D.w.val
      B := D.model ι
      support := (D.bz ι (D.frame ι)).1
      continuous := hc
      Weil := H
      π := π
      recip := recip
      tw := η
      f := f
      u := u
      depth := hp
      frob := rfl
      twist := ht
      inertia := rfl
      uniformizer := hf
      value := hu
      unramified := hη
      comparison := h.twist he }

end AtResidue

end BUFM.Control.Panel

end
end


-- Positive.InducingFromCuspidal
section




/-! # Reducing principal series compatibility to cuspidal compatibility -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L}
open Primes
variable {F : Type u} [Field F] {Z : MarkedSet p J}
    [Fact p.Prime] {A : ResidueMaps Z P L}
set_option synthInstance.maxHeartbeats 242000


open PositiveBG.PlaceRing Monodromy Monodromy.Expansion Isobaric
variable {k : J} {G H W : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace F]
    [AddCommGroup W] [Module F W] {a : localGL L ι k →* Module.End F W}
    {π : H →* G} {recip : H →* (L k).Fˣ}
    {σ : G →* G} {ε : G →* Fˣ} {C : Ranks ι} {B : C.Choices σ ε}
namespace AtResidue
variable (D : AtResidue A k F)
set_option maxHeartbeats 4000000

/-- The normalized inducing characters of the cuspidal terms, before
either correction for the shift in rank. Their string lengths and the
cuspidal ranks come from the same discrete decomposition. -/
def Inducing (C : Ranks ι) (ψ : ι → (L k).Fˣ →* F)
    (x : ∀ i, Fin (C.a i) → (L k).Fˣ →* F) :=
  ∃ e : Equiv.Perm ι, ∀ i t,
    ψ i t = terms C (fun u v ↦ ⇑(x u v)) (LocalWeil.half D.d D.w) t (e i)

def FromFactors (a : localGL L ι k →* Module.End F W) (B : C.Choices σ ε)
    (π : H →* G) (recip : H →* (L k).Fˣ) : Prop :=
  letI := D.t.top
  letI := D.t.ring
  ∀ ψ, (D.frame ι).PrincipalEmbedding D.d D.w.ne_zero a ψ →
    ∃ x, D.Inducing C ψ x ∧
      Nonempty (Components B π ((LocalWeil.half D.d D.w).comp recip)
        (fun i v g ↦ x i v (recip g)))

variable {D}
omit [Fintype J] [DecidableEq J] [Fact p.Prime] in
theorem FromFactors.galois [Nonempty ι]
    (h : D.FromFactors a B π recip)
    (hc : ∀ g, ε (π g) = ((LocalWeil.half D.d D.w (recip g))^2)⁻¹) :
    D.FromGalois a ((C.packet B 1 1).comp π) recip := by
  letI := D.t.top
  letI := D.t.ring
  intro ψ hψ
  obtain ⟨x,⟨e,he⟩,⟨M⟩⟩ := h ψ hψ
  refine ⟨M.full hc e (fun i g ↦ ?_)⟩
  rw [MonoidHom.comp_apply,MonoidHom.mul_apply,LocalWeil.power,he,mul_comm]
  rfl

end AtResidue

end BUFM.Control.Panel

end
end
