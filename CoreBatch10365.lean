import CoreBatch10363
import CoreBatch10278
import CoreBatch10332
import CoreBatch10356
import CoreBatch10294
import CoreBatch10321


-- Positive.ConstructingRealCyclotomicPlaces
section






/-! # The two completions of the real order constructed independently at each prime -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable [CharZero K] [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

include hω in
theorem local_presentation (arch : K →+* ℂ) (hp : 2 < p) (hc : ¬ p ∣ m)
    (h : TraceField m p (ResidueField V.D)) (hu : maximalIdeal V.D = Ideal.span {(p:V.D)})
    (j : K →+* world V) :
    ∃ Z : AtIdeal (coeff m ω) V.D, ∀ x : coeff m ω, toWorld V (Z.of x) = j x.val := by
  obtain ⟨f,hf⟩ := to_local hω j hp hc h.1
  let u : coeff m ω := ⟨ω + ω⁻¹,generator⟩
  have e : algebraMap V.D (world V) (f u) = j ω + (j ω)⁻¹ :=
    (hf u).trans (by change j (ω + ω⁻¹) = _;rw [map_add,map_inv₀])
  have hn : (m:ResidueField V.D) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff _ p]
  have hr := generates ((residue V.D).comp f) h (hω.map_of_injective j.injective) e hn
    (show residue V.D (f u) ∈ _ from ⟨u,rfl⟩)
  have hq := Nat.one_lt_pow (Nat.totient_pos.mpr (NeZero.pos m)).ne' (Nat.lt_trans (by decide) hp)
  obtain ⟨Z,hZ⟩ := unramified_place f hr hq (periodic_real hω arch hc)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hu
  exact ⟨Z,fun x ↦ by rw [hZ];exact hf x⟩

theorem choose_place {z : AlgebraicClosure K} (hz : IsPrimitiveRoot z m)
    (arch : AlgebraicClosure K →+* ℂ) (hp : 2 < p) (hc : ¬ p ∣ m) :
    ∃ (W : Curves.Valuation.{u} p) (_ : CharZero W.D),
      (maximalIdeal W.D = Ideal.span {(p:W.D)}) ∧
      ∀ j : AlgebraicClosure K →+* world W, Nonempty (Place (V:=W) m z j) := by
  obtain ⟨W,hW,hu,h⟩ := witt_minimal.{u} hc
  refine ⟨W,hW,hu,fun j ↦ ?_⟩
  obtain ⟨Z,hZ⟩ := local_presentation hz arch hp hc h hu j
  exact ⟨⟨Z,hZ⟩⟩

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.SplitRealCoefficientIsRational
section



/-! # The split coefficient field and the canonical scalar at an auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

omit [NeZero m] [CharZero V.D] in
theorem small_residue (h : TraceField m p (ResidueField V.D)) (ha : m ∣ p-1) :
    Nat.card (ResidueField V.D) ≤ p := by
  let F := ULift.{u} (ZMod p)
  have he : Nat.card F = p := (Nat.card_ulift _).trans
    (Nat.card_eq_fintype_card.trans (ZMod.card p))
  exact (h.2 F (split_trace _ ha)).trans_eq he

omit [NeZero m] [CharZero V.D] in
theorem covers_residue {κ : ℤ_[p] →+* V.D} [IsLocalHom κ]
    (hn : Nat.card (ResidueField V.D) ≤ p) :
    Function.Surjective (ResidueField.map κ) := by
  let g := ResidueField.map κ
  letI := Fintype.ofFinite (ResidueField V.D)
  haveI := Finite.of_injective g g.injective
  letI := Fintype.ofFinite (ResidueField ℤ_[p])
  have h : Nat.card (ResidueField ℤ_[p]) = p :=
    (Nat.card_congr (PadicInt.residueField (p:=p)).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card p))
  have hc := le_antisymm (Nat.card_le_card_of_injective g g.injective) (hn.trans_eq h.symm)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  exact ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective,hc⟩).2

omit [NeZero m] in
theorem unramified_bijective (κ : ℤ_[p] →+* V.D)
    (hu : maximalIdeal V.D = Ideal.span {(p:V.D)})
    (hn : Nat.card (ResidueField V.D) ≤ p) : Function.Bijective κ := by
  haveI := Coefficient.local_scalar κ
  letI := κ.toAlgebra
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  let N : Submodule ℤ_[p] V.D := _root_.LinearMap.range (Algebra.linearMap ℤ_[p] V.D)
  have hs : ⊤ ≤ N ⊔ maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] V.D) := by
    intro x _
    obtain ⟨a,ha⟩ := covers_residue (κ:=κ) hn (residue V.D x)
    obtain ⟨b,rfl⟩ := residue_surjective a
    rw [ResidueField.map_residue,eq_comm,← sub_eq_zero,← map_sub,
      residue_eq_zero_iff,hu,Ideal.mem_span_singleton] at ha
    obtain ⟨y,hy⟩ := ha
    refine Submodule.mem_sup.mpr ⟨κ b,⟨b,rfl⟩,(p:ℤ_[p]) • y,
      Submodule.smul_mem_smul ?_ Submodule.mem_top,?_⟩
    · rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Algebra.smul_def,map_natCast,← hy,add_sub_cancel]
  have he : ⊤ ≤ N := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) hs
  exact ⟨Coefficient.injective κ,fun x ↦ he (Submodule.mem_top (x:=x))⟩

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.SplitCharacterScalars
section



/-! # The canonical scalar is an isomorphism at every split auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.ScalarChoice
open Coefficient IsLocalRing
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 340000
variable {m p : ℕ} [Fact p.Prime] {k N : Type u} [Field k] [Field N] [CharP k p]
    {ζ : N} {hz : IsPrimitiveRoot ζ m} (C : ScalarChoice hz k p)

theorem uniformizer : maximalIdeal C.V.D = Ideal.span {(p:C.V.D)} := by
  obtain ⟨j⟩ := C.unramified
  have hi := (WittVector.irreducible (k:=k) p).map j.symm
  rw [map_natCast] at hi
  exact hi.maximalIdeal_eq

theorem bijective (h : Nat.card k = p) : Function.Bijective (canonical p C.V.D).exists.choose :=
  RealCohomology.IntegralPencil.RealOrder.unramified_bijective (V := C.V) _
    C.uniformizer ((Nat.card_congr C.f.toEquiv).symm.trans h).le

def splitIso (h : Nat.card k = p) : ℤ_[p] ≃+* C.V.D :=
  RingEquiv.ofBijective _ (C.bijective h)

end BUFM.PositiveBG.CharacterPair.ScalarChoice

end
end


-- Positive.CharacterPencilOnTheBettiBasis
section




/-! # The two diagonal actions of the Betti symmetries in period comparisons -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def bettiSymmetries (X : Betti A e hz) {E : Type u} [Field E] {ω : E}
    (hω : IsPrimitiveRoot ω D.m) : Diagonal.symmetry (labels D e) E →* Matrix X.W X.W E :=
  (bettiAt E X.a).comp (((Diagonal.symmetry (labels D e) N).subtype).comp
    (matchGroup (labels D e) hω (anchor_primitive hz)).toMonoidHom)

def localMap (V : Curves.Valuation.{u} p) := (Coefficient.base V).comp (inc V)

omit [NumberField L] [NumberField N] [Algebra L N] in
theorem action_specializes :
    bettiSymmetries X (fraction_root (localMap C.V) (T.specialize C).middle.inject C.primitive) =
      (T.specialize C).middle.symmetryAt := by
  let hb := fraction_root (localMap C.V) (T.specialize C).middle.inject C.primitive
  apply MonoidHom.ext
  intro z
  have he := T.moving_sym_image C hb z
  have ha : (coeffMap C).mapMatrix (symAt X p hb z.val) = bettiSymmetries X hb z :=
    Matrix.ext fun i j ↦ map_intCast (coeffMap C)
      (X.a (matchRoots hb (anchor_primitive hz) ∘ z.val) i j)
  exact ha.symm.trans he

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.RationalSmoothSpecialization
section


/-! # Separating the smooth period basis from the comparison at Fermat reduction -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def rationalSmooth (x : K) : Prop :=
  ∀ (v : atPrime K p) (_r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    (Φ.atPlace v w hw).invariantBasis (fun g ↦ T.matrixAt (J.inside g.val))

omit [Fact p.Prime] in
theorem inject_local (V : Curves.Valuation.{u} p) : Function.Injective (localMap V) :=
  (Coefficient.base V).injective.comp (IsFractionRing.injective _ _)

def rationalFermatPeriod (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K), Above w v.val →
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.comparison (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.EigenframeOnRationalLattice
section


/-! # Eigenframes tested on the original Betti symmetry group -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

variable {I E : Type u} [Fintype I] [DecidableEq I] [Field E]
    (f : V.D →+* E) (b : I → Diagonal.symmetry (labels D e) V.D →* V.Dˣ)

def basisOnBetti (X : Betti A e hz) (hx : IsPrimitiveRoot ξ D.m)
    (f : V.D →+* E) (b : I → Diagonal.symmetry (labels D e) V.D →* V.Dˣ) :=
  Eigenframe (fun z : Diagonal.symmetry (labels D e) N ↦
    (Int.castRingHom E).mapMatrix (X.a z.val)) f
    (fun i ↦ (b i).comp (matchGroup (labels D e) hz hx).toMonoidHom)

def basisOnBetti.change (Y : basisOnBetti X hx f b) :
    Eigenframe (fun z : Diagonal.symmetry (labels D e) V.D ↦
      f.mapMatrix (integralAt X.a hz hx z.val)) f b where
  U := Y.U
  L := Y.L
  ul := Y.ul
  lu := Y.lu
  eigen := by
    intro z
    obtain ⟨y,rfl⟩ := (matchGroup (labels D e) hz hx).surjective z
    have he : f.mapMatrix (integralAt X.a hz hx ((matchGroup (labels D e) hz hx) y).val) =
        (Int.castRingHom E).mapMatrix (X.a y.val) := by
      change f.mapMatrix (integralAt X.a hz hx (Diagonal.relabel (labels D e) hz hx y.val)) = _
      rw [labelled]
      exact Matrix.ext fun i j ↦ map_intCast f (X.a y.val i j)
    rw [he]
    exact Y.eigen y

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.RationalHodgeTateComparison
section


/-! # Hodge--Tate comparison in prime-field coordinates on the full stalk -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

structure RationalHT (T : IntegralStalk X δ p) (J : Path δ pr Q') (β : K)
    (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m)
    (Z : CompletionData ((localMap V).comp κ.toRingHom)) (τ : AlgebraicClosure K →+* Closure V.D) where
  variation : Diagonal.Variation (labels D e) (localMap V)
    (Hodge.label (RingHom.id (Closure V.D)) τ β) (localMap V ξ.val)
  Y : basisOnBetti X hx (Z.i.comp (localMap V)) variation.b
  comparison : ∀ (α : Z.C ≃+* Z.C), Continuous α →
    (∀ z : ℤ_[p], α (Z.i (localMap V (κ z))) = Z.i (localMap V (κ z))) →
    ∀ g : GK K, (∀ x, α (Z.i (τ x)) = Z.i (τ (actOn g x))) →
      (Z.i.comp (intoClosure (V:=V) κ.toRingHom)).mapMatrix (T.matrixAt (J.inside g)) *
        Y.U.map α.toRingHom = Y.U * Matrix.diagonal
          (fun j ↦ Z.i (localMap V (κ (((epsilon K p g)^(-variation.w j)).val))))

def rationalHodge (β : K) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) : Prop :=
  ∃ Z : CompletionData ((localMap V).comp κ.toRingHom),
    ∀ τ : AlgebraicClosure K →+* Closure V.D, Nonempty (T.RationalHT J β κ hx Z τ)

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ExtendingSmoothPeriods
section


/-! # The full special-fibre comparison over a split coefficient ring -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem smooth_change [CharP k p] (hk : Nat.card k = p)
    (h : T.rationalSmooth J Φ t)
    (a : T.rationalFermatPeriod J (C.splitIso hk) C.primitive t) :
    (T.specialize C).middle.smoothAt J Φ.rings t := by
  intro v r w hw
  refine ⟨invariant_extension Φ (V:=C.V) (canonical p C.V.D).exists.choose v w hw
    (fun g ↦ T.s (J.inside g.val)) (h v r w hw),?_⟩
  intro h0
  obtain ⟨Y,hy,hY⟩ := a v r w hw h0
  refine ⟨Y,hy,?_⟩
  have he : (fun g : decomp w ↦ (intoClosure (V := C.V) (C.splitIso hk).toRingHom).mapMatrix
      (T.matrixAt (J.inside g.val))) =
      (fun g : decomp w ↦ (T.specialize C).middle.scalars.mapMatrix
        ((T.specialize C).middle.s (J.inside g.val))) := by
    exact funext fun g ↦ T.matrix_image C (J.inside g.val)
  rw [T.action_specializes C,he] at hY
  exact hY

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TransportOfRationalHodgeTate
section


/-! # Transport of the semilinear comparison and its full eigenbasis -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem hodge_change [CharP k p] (hk : Nat.card k = p)
    (h : T.rationalHodge J β (C.splitIso hk) C.primitive) :
    (T.specialize C).middle.HodgeComparison J β := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨Z,fun τ ↦ ?_⟩
  obtain ⟨R⟩ := hZ τ
  refine ⟨⟨R.variation,R.Y.change C.primitive (Z.i.comp (localMap C.V)) R.variation.b,?_⟩⟩
  intro α ha hf g hg
  have he := R.comparison α ha (fun z ↦ hf ((C.splitIso hk) z)) g hg
  have hm : (Z.i.comp (intoClosure (V:=C.V) (C.splitIso hk).toRingHom)).mapMatrix
        (T.matrixAt (J.inside g)) =
      (Z.i.comp (T.specialize C).middle.scalars).mapMatrix
        ((T.specialize C).middle.s (J.inside g)) :=
    congrArg Z.i.mapMatrix (T.matrix_image C (J.inside g))
  rw [hm] at he
  exact he

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.SplitPeriodComparisons
section



/-! # The auxiliary periods before any residue-field or coefficient choices -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def splitPeriods (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.rationalFermatPeriod J κ hx (algebraMap H K t)

omit [NumberField N] in
theorem splitPeriods.periods {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.splitPeriods Φ hn P) : T.Periods Φ.rings hn P := by
  intro k _ _ _ hk C H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht
  letI := matrixOrder ι
  obtain ⟨s,a⟩ := h w z Q' hr hd hs t ht
  obtain ⟨b,c⟩ := a (C.splitIso hk) C.primitive
  exact ⟨T.hodge_change C _ hk b,T.smooth_change C _ Φ hk s c⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheCrystalAtPositiveValuation
section



/-! # Crystalline comparison at points reducing to the Fermat fibre -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def rationalCrystal (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K), Above w v.val →
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.crystalline (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem rationalCrystal.period {x : K} (h : T.rationalCrystal J κ hx x) :
    T.rationalFermatPeriod J κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.comparison⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ComponentAtTheFermatReduction
section



/-! # A single component at a point of positive valuation -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def rationalComponent (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K), Above w v.val →
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.component (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem rationalComponent.crystal {x : K} (h : T.rationalComponent J κ hx x) :
    T.rationalCrystal J κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.crystalline⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.SplitComparisonWithACrystallineBasis
section



/-! # Crystalline data for each family of split specializations -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def splitCrystal (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.rationalCrystal J κ hx (algebraMap H K t)

omit [NumberField N] in
theorem splitCrystal.periods {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.splitCrystal Φ hn P) : T.splitPeriods Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht
  letI := matrixOrder ι
  obtain ⟨s,a⟩ := h w z Q' hr hd hs t ht
  refine ⟨s,?_⟩
  intro V _ κ ξ hx
  obtain ⟨b,c⟩ := a κ hx
  exact ⟨b,c.period⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end
