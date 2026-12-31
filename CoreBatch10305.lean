import CoreBatch10297
import CoreBatch10300
import CoreBatch00202
import CoreBatch10294
import CoreBatch00301
import CoreBatch00282
import CoreBatch00345
import CoreBatch10285
import CoreBatch10282
import CoreBatch10278
import CoreBatch00351
import CoreBatch10277


-- Positive.CMInfinityWeights
section




/-! # Regular CM infinity types with complementary weights at every embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke
variable {Y : CMIndices K ι} (hY : V.emb.range = Y.σ.ker)

omit [LinearOrder ι]

def RegularAt (V : FieldView K L) (n : ℕ) (a : (L →ₐ[ℚ] ℂ) → ℕ) : Prop :=
  ∀ j : AlgebraicClosure K →+* ℂ, ∀ r : ℕ, r < n →
    ∃ g : GK K, a (above_embedding V j g) = r

def Labels (V : FieldView K L) (Y : CMIndices K ι) (a : (L →ₐ[ℚ] ℂ) → ℕ) : Prop :=
  ∀ j : AlgebraicClosure K →+* ℂ, ∃ b : ι ≃ Fin (Fintype.card ι),
    ∀ g, a (above_embedding V j g) = (b (Y.σ g Y.o)).val

omit [NumberField K] in
theorem Labels.regular {a : (L →ₐ[ℚ] ℂ) → ℕ} (h : Labels V Y a) :
    RegularAt V (Fintype.card ι) a := by
  intro j i hi
  obtain ⟨b,hb⟩ := h j
  obtain ⟨s,hs⟩ := Y.orbit.transitive (b.symm ⟨i,hi⟩)
  exact ⟨s,by rw [hb,hs,b.apply_symm_apply]⟩

include hY

theorem infinity_weights {J : L ≃ₐ[ℚ] L}
    (hj : ∀ t, V.subfield (J t) = actOn Y.c (V.subfield t)) [LinearOrder ι] :
    ∃ a : (L →ₐ[ℚ] ℂ) → ℕ, Labels V Y a ∧
      ∀ τ, a τ + a (conjugates J ℂ τ) + 1 = Fintype.card ι := by
  obtain ⟨d,hd⟩ := Y.orbit.weights
  choose f hf using above_surjective V
  let a := fun τ ↦ (d (Y.σ (f τ) Y.o)).val
  have ha (j : AlgebraicClosure K →+* ℂ) : ∃ z : GK K, ∀ s,
      a (above_embedding V j s) = (d (Y.σ (z*s) Y.o)).val := by
    obtain ⟨z,hz⟩ := above_reference (V := V) j
    refine ⟨z,fun s ↦ ?_⟩
    exact congrArg (fun e : Equiv.Perm ι ↦ (d (e Y.o)).val)
      (above_unique hY ((hf _).trans (hz s).symm))
  refine ⟨a,?_,?_⟩
  · intro j
    obtain ⟨z,hz⟩ := ha j
    refine ⟨(Y.σ z).trans d,fun g ↦ ?_⟩
    rw [hz,map_mul]
    rfl
  intro τ
  obtain ⟨g,hg⟩ := above_surjective V τ
  let j := reference_embedding K τ
  obtain ⟨z,hz⟩ := ha j
  have he : conjugates J ℂ τ = above_embedding V j (g*Y.c) := by
    rw [show τ = above_embedding V j g from hg.symm]
    refine AlgHom.ext fun x ↦ ?_
    change j (actOn g (V.subfield (J x))) = j (actOn g (actOn Y.c (V.subfield x)))
    rw [hj]
  rw [he,show a τ = _ from (congrArg a hg.symm).trans (hz g),hz,
    ← mul_assoc,map_mul _ (z*g) Y.c,Equiv.Perm.mul_apply,Y.orbit.swap]
  exact hd _

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FermatFibreOfTheFamily
section



/-! # The zero section away from the bad reduction primes -/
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

open Dwork.Fermat OrderedFlag
variable {ζ : N} {e : ι ≃ Index D.r}
    (T : Lattice δ pr D ι k p) {v : Place N} {ξ : FractionRing T.V.D}
    {hz : IsPrimitiveRoot ζ D.m} {hx : IsPrimitiveRoot ξ D.m}

def KatzOrigin (Q : FieldView L N) (P : LinePaths pr D.m) (e : ι ≃ Index D.r)
    (hz : IsPrimitiveRoot ζ D.m) (hx : IsPrimitiveRoot ξ D.m) : Prop :=
  ∃ S : Set (Place N), S.Finite ∧ ∀ z : Frobenius N, z.v ∉ S →
    ∀ hv : z.v ∉ atPrime N D.m, OriginCohomology T e (P.zero (Q.emb z.φ⁻¹)) hz hx hv

variable {T}
omit [NumberField L] in
theorem KatzOrigin.atOrigin (h : KatzOrigin T Q P e hz hx) : AtOrigin T Q P e hz hx := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun z ho hv ↦ (hs z ho hv).trace T⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ProjectedDyadicSystems
section





/-! # Origin and moving fibres from one choice of primitive character -/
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
    {T : Lattice (quadraticSign Q d) pr D ι k 2}
    {R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ}
    {C : Comparison.Punctures D pr T.system R.system}

variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

/-- Both projector roots come from the two monodromy realizations. -/
inductive ProjectedActions (Λ : CoefficientTheory.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (T : Lattice (quadraticSign Q d) pr D ι k 2)
    (R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ)
    (A : Generators pr) (W : Monodromy A T e) (V : Monodromy A R e)
    (zero : KatzOrigin T Q P e hz W.primitive_root)
    (auxzero : KatzOrigin R Q P e hz V.primitive_root)
    (points : GeometricPoints Λ hn P e ζ T R W.characterRoot V.characterRoot
      (punctures W V (unit_at_two D k) (unit_at_auxiliary hd)))

def ProjectedFamilies (Λ : CoefficientTheory.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        ProjectedActions Λ Q hn d hz e k ℓ hd k₁

theorem ProjectedActions.actions (h : ProjectedActions Λ Q hn d hz e k ℓ hd k₁)
    (B : Parameters.{u}) :
    Actions Λ (Hodge.parameters (adicParameters B)) Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify T R A W V zero auxzero points =>
    exact .sheaves pr cont P classify T R A W V zero.atOrigin auxzero.atOrigin
      (points.atPoints W.characterRoot_primitive V.characterRoot_primitive hd B)

theorem ProjectedFamilies.dyadic (h : ProjectedFamilies Λ) (B : Parameters.{u}) :
    Families Λ (Hodge.parameters (adicParameters B)) := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).actions B⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FullMiddleCohomology
section




/-! # Full middle cohomology of the pencil before cutting by characters -/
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

/-- Data on the full integral middle cohomology, based at the
Fermat point. The full diagonal group acts on this point. Only
its product-one subgroup acts on the pencil. -/
structure Middle (δ : GK L →* ℤ) (pr : Γ →* GK L) {D : Numbers}
    (e : ι ≃ Index D.r) (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] where
  V : Curves.Valuation.{u} p
  [zero : CharZero V.D]
  κ : ℤ_[p] →+* V.D
  f : k ≃+* ResidueField V.D
  ξ : V.Dˣ
  primitive : IsPrimitiveRoot ξ D.m
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  J : GL W V.D
  skew : J.valᵀ = -J.val
  a : (Slots (labels D e) → rootsOfUnity D.m V.D) →* Matrix W W V.D
  cup : ∀ z, (a z)ᵀ * J.val * a z = J.val
  fermat : Diagonal.Decomposition (labels D e) (algebraMap V.D (Closure V.D)) a
  s : Γ →* Matrix W W V.D
  sim : ∀ g, (s g)ᵀ * J.val * s g =
    (cyclicPower L κ ((D.m:ℤ)-2) (pr g)).val • J.val
  conjugate : ∀ g (z : Diagonal.symmetry (labels D e) V.D),
    s g * a z.val = a (if δ (pr g) = 1 then z.val else z.val⁻¹) * s g
  continuous : ∀ n : ℕ, IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (s g)

attribute [instance] Middle.zero Middle.fin Middle.dec

namespace Middle
variable (T : Middle δ pr e k p)

omit [NumberField L] [DecidableEq ι] in
theorem injection : Function.Injective (algebraMap T.V.D (Closure T.V.D)) := by
  rw [IsScalarTower.algebraMap_eq T.V.D (FractionRing T.V.D) (Closure T.V.D)]
  exact (base T.V).injective.comp (IsFractionRing.injective _ _)

omit [NumberField L] [DecidableEq ι] in
theorem invert (h : (D.m : k) ≠ 0) : IsUnit (D.m : T.V.D) := by
  rw [← residue_ne_zero_iff_isUnit,map_natCast]
  simpa only [map_natCast,map_zero] using T.f.injective.ne h

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.MiddleLattice
section


/-! # Construction of the polarized integral pair before reduction -/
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
set_option maxHeartbeats 1250000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

abbrev groupAtZero := Diagonal.symmetry (labels D e) T.V.D

abbrev integralAction := T.a.comp T.groupAtZero.subtype

omit [NumberField L] in
theorem order_unit (h : (D.m : k) ≠ 0) :
    IsUnit (Fintype.card T.groupAtZero : T.V.D) :=
  Diagonal.unit_order (labels D e) T.primitive (T.invert h)

def summands (h : (D.m : k) ≠ 0) :
    Parts (δ.comp pr) ((cyclicPower L T.κ ((D.m:ℤ)-2)).comp pr) T.W :=
  parts (a := T.integralAction) T.J T.s T.skew T.sim (fun z ↦ T.cup z.val)
    (fun g z ↦ by
      change T.s g * T.a z.val = T.a (if (δ.comp pr) g = 1 then z else z⁻¹).val * T.s g
      rw [T.conjugate,MonoidHom.comp_apply]
      split <;> rfl)
    (Diagonal.distinct_at_degree D e T.injection T.primitive) (T.order_unit h).val_inv_mul

omit [NumberField L] in
theorem dimension : (T.summands h).P.trace = Fintype.card ι := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [rank_eq e];have := D.n_pos;omega)
  exact Diagonal.rank (admissible D e) T.fermat T.injection T.primitive (T.order_unit h).val_inv_mul

def basisOn (h : (D.m : k) ≠ 0) : Frame (T.summands h).P ι :=
  Classical.choice (Integral.frame (T.summands h).idem (T.dimension h))

def lattice (h : (D.m : k) ≠ 0) : Lattice δ pr D ι k p where
  V := T.V
  κ := T.κ
  f := T.f
  pair := (T.summands h).action (T.basisOn h)
  continuous n := (T.summands h).continuous _ _ (T.continuous n)

omit [NumberField L] in
theorem positive_action (g : Γ) (hg : δ (pr g) = 1) :
    ((T.lattice h).pair.top g).val = (T.basisOn h).L * T.s g * (T.basisOn h).U :=
  (T.summands h).on_part (T.basisOn h) g hg

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.PowerMapOnMiddle
section


/-! # Pullback of the descended action from the punctured line -/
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

/-- Descent to the power-map quotient on the punctured base. The
last equality specifies the inverse loop at zero on the full stalk. -/
structure Descent (A : Generators pr) (T : Middle δ pr e k p) where
  r : A.Δ →* Matrix T.W T.W T.V.D
  pull : ∀ t : A.w.ker, T.s (A.j t) = r t.val
  comm : ∀ g (z : T.groupAtZero), r g * T.a z.val = T.a z.val * r g
  origin : ∃ i : ι, r A.b = T.a (Diagonal.deck (labels D e) i T.primitive)

variable {T : Middle δ pr e k p} {A : Generators pr} (R : Descent A T)

omit [NumberField L] in
theorem Descent.preserves (h : (D.m : k) ≠ 0) (g : A.Δ) :
    R.r g * (T.summands h).P = (T.summands h).P * R.r g := by
  have hs (z : T.groupAtZero) : R.r g * T.integralAction z =
      T.integralAction (if (1 : ℤ) = 1 then z else z⁻¹) * R.r g := by
    rw [if_pos rfl];exact R.comm g z
  exact transport (Diagonal.select (labels D e) T.V.D) (T.order_unit h).unit.inv hs

def Descent.restriction (R : Descent A T) (h : (D.m : k) ≠ 0) : A.Δ →* GL ι T.V.D :=
  (T.basisOn h).cut R.r (R.preserves h)

omit [NumberField L] in
theorem Descent.compatible (h : (D.m : k) ≠ 0) (t : A.w.ker) :
    (T.lattice h).pair.top (A.j t) = R.restriction h t.val := by
  apply Units.ext
  rw [T.positive_action _ _ (by rw [A.trivial,map_one]),R.pull]
  rfl

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OriginMonodromy
section


/-! # Local data on the chosen integral lattice from the full Fermat stalk -/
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

omit [NumberField L] in
theorem at_zero :
    ((algebraMap T.V.D (Closure T.V.D)).mapMatrix (R.restriction h A.b).val).charpoly =
      (diagonal (D.list e
        (Units.map (algebraMap T.V.D (Closure T.V.D)).toMonoidHom T.ξ⁻¹))).charpoly := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [rank_eq e];have := D.n_pos;omega)
  obtain ⟨i,hi⟩ := R.origin
  have he := (T.basisOn h).cut_columns R.r (R.preserves h) A.b
  rw [hi] at he
  exact Diagonal.deck_polynomial T.fermat (T.basisOn h) (admissible D e) T.injection
    T.primitive i _ he

/-- The two local types on the character summand in characteristic zero.
The argument at the Fermat point above supplies the third polynomial. -/
structure LocalTypes (R : Descent A T) (h : (D.m : k) ≠ 0) : Prop where
  one : Transvection (GeneralLinearGroup.map (algebraMap T.V.D (Closure T.V.D))
    (R.restriction h A.b) *
    (GeneralLinearGroup.map (algebraMap T.V.D (Closure T.V.D)) (R.restriction h A.a))⁻¹)
  infinity : Long ((Matrix.toLin' ((algebraMap T.V.D (Closure T.V.D)).mapMatrix
    (R.restriction h A.a).val)) ^ D.m - 1)

def monodromy (t : R.LocalTypes h) : Monodromy A (T.lattice h) e where
  ξ := T.ξ
  primitive := T.primitive
  r := R.restriction h
  transport := R.compatible h
  local_data := ⟨R.at_zero h,t.one,t.infinity⟩

end Middle.Descent

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FullFermatFormula
section



/-! # The unprojected formula at the origin determines the character calculation -/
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

variable {ζ : N} {v : Place N}
local instance fullResidue (w : Place N) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val

def fullFormula (g : Γ) (hz : IsPrimitiveRoot ζ D.m)
    (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  exact Diagonal.fixed_point (PositiveBG.Orientation.tag_primitive hz hv) T.primitive
    (base T.V) (inc T.V) T.a (T.s g) (Fintype.card (residueAt v))

def atOrigin (Q : FieldView L N) (P : LinePaths pr D.m) (hz : IsPrimitiveRoot ζ D.m) : Prop :=
  (∀ y : GK N, ∀ z, T.a z * T.s (P.zero (Q.emb y)) = T.s (P.zero (Q.emb y)) * T.a z) ∧
  ∃ S : Set (Place N), S.Finite ∧ ∀ z : Frobenius N, z.v ∉ S →
    ∀ hv : z.v ∉ atPrime N D.m, T.fullFormula (P.zero (Q.emb z.φ⁻¹)) hz hv

omit [NumberField L] [DecidableEq ι] in
theorem as_composite : algebraMap T.V.D (Closure T.V.D) = (base T.V).comp (inc T.V) :=
  IsScalarTower.algebraMap_eq T.V.D (FractionRing T.V.D) (Closure T.V.D)

omit [NumberField L] [Algebra L N] in
theorem full_to_selected (g : Γ) (hg : δ (pr g) = 1) (hz : IsPrimitiveRoot ζ D.m)
    (hv : v ∉ atPrime N D.m)
    (hc : ∀ z, T.a z * T.s g = T.s g * T.a z)
    (hlef : T.fullFormula g hz hv)
    (hx : IsPrimitiveRoot (inc T.V T.ξ.val) D.m) :
    OriginCohomology (T.lattice h) e g hz hx hv := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  have he := (T.summands h).full_action_on_columns (T.basisOn h) g hg
  have hf := T.fermat
  rw [T.as_composite] at hf
  exact ⟨Diagonal.basis (T.basisOn h) (PositiveBG.Orientation.tag_primitive hz hv)
    T.primitive (base T.V) (IsFractionRing.injective T.V.D (FractionRing T.V.D))
    hf (T.s g) ((T.lattice h).pair.top g).val he hc hlef⟩

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OriginOnTheCMSubgroup
section


/-! # The full trace at zero on the CM subgroup -/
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
variable {ζ : N} {d : finrank L N = 2} {T : Middle (quadraticSign Q d) pr e k p}
    {A : Generators pr} (R : Descent A T)
    {h : (D.m : k) ≠ 0} (t : R.LocalTypes h) {hz : IsPrimitiveRoot ζ D.m}

theorem selected_origin (hs : T.atOrigin Q P hz) :
    KatzOrigin (T.lattice h) Q P e hz (R.monodromy h t).primitive_root := by
  obtain ⟨hc,S,hS,hlef⟩ := hs
  refine ⟨S,hS,?_⟩
  intro z ho hv
  have hg : quadraticSign Q d (pr (P.zero (Q.emb z.φ⁻¹))) = 1 := by
    rw [P.proj,← MonoidHom.mem_ker,quadraticSign_ker]
    exact ⟨_,rfl⟩
  exact T.full_to_selected h _ hg hz hv (hc _) (hlef z ho hv) (R.monodromy h t).primitive_root

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.WholePencilAtOnePrime
section


/-! # Construction of one integral pencil representation on the selected character -/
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

variable {ζ : N} {d : finrank L N = 2}
    {hz : IsPrimitiveRoot ζ D.m} {A : Generators pr} {h : (D.m : k) ≠ 0}

/-- A single coefficient realization, including its full Fermat stalk. -/
structure PencilSystem (Q : FieldView L N) (d : finrank L N = 2)
    (hz : IsPrimitiveRoot ζ D.m) (e : ι ≃ Index D.r) (P : LinePaths pr D.m)
    (A : Generators pr) (p : ℕ) [Fact p.Prime] {k : Type u} [Field k]
    (h : (D.m : k) ≠ 0) where
  middle : Middle (quadraticSign Q d) pr e k p
  descent : Middle.Descent A middle
  origin : middle.atOrigin Q P hz
  localTypes : descent.LocalTypes h

namespace PencilSystem
variable (T : PencilSystem Q d hz e P A p h)

def lattice := T.middle.lattice h
def mon : Monodromy A T.lattice e := T.descent.monodromy h T.localTypes

theorem zero : KatzOrigin T.lattice Q P e hz T.mon.primitive_root :=
  Middle.selected_origin T.descent T.localTypes T.origin

end PencilSystem

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.LefschetzOnPencil
section



/-! # Unprojected smooth proper comparison on one moving fibre -/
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

open GoodPencil
variable {ζ t : K} {v : Place K} (J : Path δ pr Q')
local instance movingResidue (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val


abbrev scalars := (base T.V).comp (inc T.V)

abbrev root := Units.map T.scalars.toMonoidHom T.ξ

/-- A formula in the unprojected middle degree, at a single coefficient prime. -/
def formula (hz : IsPrimitiveRoot ζ D.m) (r : ReductionAt v t D.m) (q : ℕ) (g : GK K) : Prop := by
  haveI := res_max v
  let b := Diagonal.matchGroup (labels D e) (PositiveBG.Orientation.tag_primitive hz r.good) T.primitive
  exact ∀ z, (GoodPencil.count r.geometric q z : Closure T.V.D) =
    ∑ i ∈ Finset.range (D.m-2+1), (q : Closure T.V.D)^i -
      (scalarAction b T.scalars T.integralAction z * T.scalars.mapMatrix (T.s (J.inside g))).trace

def moving (hz : IsPrimitiveRoot ζ D.m) (t : K) : Prop :=
  AtGood fun z : Frobenius K ↦
    (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.s (J.inside g) = 1) ∧
      ∀ r : ReductionAt z.v t D.m, ∀ d : ℕ, 0 < d →
        T.formula J hz r (Primes.norm z.v ^ d) (z.φ⁻¹ ^ d)

omit [NumberField K] [NumberField H] [NumberField L] [Algebra L H] in
theorem restrict_unramified
    (hu : ∀ w, Above w v → ∀ g, InertiaAt w g → T.s (J.inside g) = 1) :
    Primes.Unramified ((T.lattice h).fibre J) v := by
  intro w hw g hg
  apply Units.ext
  change ((T.lattice h).pair.top (J.inside g)).val = 1
  rw [T.positive_action h _ (J.positive g),hu w hw g hg,Matrix.mul_one,(T.basisOn h).lu]

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FullHodgeComparison
section





/-! # Equivariant comparison before passage to any character -/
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

abbrev placeEmbedding := Hodge.label (RingHom.id (Closure T.V.D)) τ

/-- Hodge--Tate comparison on the full middle cohomology. The basis is
adapted to the full equivariant Hodge decomposition of the moving fibre. -/
structure FullHT (J : Path δ pr Q') (ζ : K)
    (C : CompletionData (T.scalars.comp T.κ)) (τ : AlgebraicClosure K →+* Closure T.V.D) where
  variation : Diagonal.Variation (labels D e) T.scalars (T.placeEmbedding τ ζ) T.root.val
  Y : Eigenframe (fun z ↦ (C.i.comp T.scalars).mapMatrix (T.integralAction z))
    (C.i.comp T.scalars) variation.b
  comparison : ∀ (α : C.C ≃+* C.C), Continuous α →
    (∀ z, α (C.i (T.scalars z)) = C.i (T.scalars z)) →
    ∀ g : GK K, (∀ x, α (C.i (τ x)) = C.i (τ (actOn g x))) →
      (C.i.comp T.scalars).mapMatrix (T.s (J.inside g)) * Y.U.map α.toRingHom = Y.U *
        Matrix.diagonal (fun j ↦ C.i ((T.scalars.comp T.κ) (((epsilon K p g)^(-variation.w j)).val)))

def HodgeComparison (J : Path δ pr Q') (ζ : K) : Prop :=
  ∃ C : CompletionData (T.scalars.comp T.κ),
    ∀ τ : AlgebraicClosure K →+* Closure T.V.D, Nonempty (T.FullHT J ζ C τ)

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ProjectedPencilFormula
section



/-! # Extracting a character from the Lefschetz identity -/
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

open GoodPencil
variable {ζ t : K} {v : Place K} (J : Path δ pr Q')
local instance projectionResidue (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val


open SinglePlace.Middle
variable {q : ℕ} {g : GK K}

/-- The projected trace input is obtained by restricting the integral representation
and transporting its idempotent along the chosen primitive root. -/
def single (hz : IsPrimitiveRoot ζ D.m) (r : ReductionAt v t D.m)
    (hf : T.formula J hz r q g) :
    letI := res_max v
    SingleAction (T.scalars.mapMatrix (((T.lattice h).fibre J g).val)) T.root
      (Diagonal.power (labels D e) (PositiveBG.Orientation.tag_primitive hz r.good))
      (GoodPencil.count r.geometric q) D.m q := by
  haveI := res_max v
  let hr := PositiveBG.Orientation.tag_primitive hz r.good
  let b := Diagonal.matchGroup (labels D e) hr T.primitive
  let F := T.basisOn h
  refine {
    V := T.W
    ρ := scalarAction b T.scalars T.integralAction
    χ := scalarWeight b T.scalars (Diagonal.select (labels D e) T.V.D)
    exponent := Diagonal.power_evaluation hr T.primitive _ _
    Φ := T.scalars.mapMatrix (T.s (J.inside g))
    lefschetz := hf
    j := F.U.map T.scalars
    faithful := Diagonal.faithful F T.scalars
    character := image_after_scalars b T.scalars F (T.order_unit h).val_inv_mul
    action := ?_ }
  have he := (T.summands h).full_action_on_columns F _ (J.positive g)
  change F.U.map T.scalars * ((T.lattice h).pair.top (J.inside g)).val.map T.scalars =
    (T.s (J.inside g)).map T.scalars * F.U.map T.scalars
  rw [← Matrix.map_mul,← Matrix.map_mul]
  exact congrArg (fun a ↦ a.map T.scalars) he.symm

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end
