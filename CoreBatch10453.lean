import CoreBatch10451
import CoreBatch10261
import CoreBatch10269
import CoreBatch00757
import CoreBatch10323
import CoreBatch10240
import CoreBatch10338
import CoreBatch00544
import CoreBatch10329
import CoreBatch00299
import CoreBatch10335
import CoreBatch00741
import CoreBatch00136


-- Positive.ApplyingTheTransverseTraceTheoremToAnExplicitComposite
section


/-! # From the transverse fixed point formula for maps to the two twists -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

variable [Fintype I] [DecidableEq I]

structure Intersection (m q : ℕ) (x : F) (w : G → Twist I F)
    (R : Matrix V V E) (a : G → Matrix V V E) where
  spaces : Pullbacks (m-2) q R a
  lefschetz : Nonsingular I m x → ∀ (l : List (Option G)) (T : Twist I F) (r : ℕ)
    (outer : Bool), T.Projective outer m x r →
    (∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
       applyWord w q φ y l = T.extend r φ y) →
    Finite (T.geometric m x r) →
    (Nat.card (T.geometric m x r) : E) = spaces.alternating l

omit [DecidableEq V] in
theorem Intersection.trace {outer : Bool} (h : Nonempty (Intersection m q x w R a))
    (e : normalized outer w) : Nonempty (TransverseTrace outer m q x w R a) := by
  obtain ⟨C⟩ := h
  refine ⟨⟨C.spaces.groups,?_⟩⟩
  intro hn d _ g hf ht
  rw [← C.spaces.alternating_twist]
  exact C.lefschetz hn _ _ _ _ ht (evaluation e g q d) hf

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheInitialPointBeforeSolubleChangeAndDescent
section


/-! # Recording a common CM point with its polarized representation and all coefficient data -/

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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000

def InitialPoint (A₀ : InitialSource.{u}) (Y : D.LaunchAny P J c η O) : Prop :=
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀),
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    A₀.related Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q
variable {j : GK N →* D.A} {σ : GK N →* GK N}
variable (A₀ : InitialSource.{u})
variable {R : Curves.Valuation.{u} p} [CharZero R.D]
    (a : Fields Y I Q W₀ j σ) (b : CoefficientsAt Y R)
    {r₀ : GK N →* GL (Rows (D.JAny × Fin n) O) R.D}
    {B : GL (Rows (D.JAny × Fin n) O) R.D}
    (hr : OriginLattice (D.modelAny P) (D.conjugate c) η b.f j σ r₀ B)
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ r₀)

include a hr ht in
omit [NumberField M] in
theorem Fields.initial
    (h : letI := matrixOrder (Rows (D.JAny × Fin n) O)
         A₀.related Q b.κ σ (seedFactor b.f η j) r₀ B) : InitialPoint A₀ Y :=
  ⟨N,L,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,a.auxiliary b hr ht,I,Q,W₀,a.input b hr ht,h⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FromTheDyadicTraceComparisonToTheInitialPolarizedPoint
section



/-! # The dyadic corrected lattice and the initial point before all level choices -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
include E₀ in
omit [NumberField M] [NumberField N] in
theorem dyadic_initial [Unique O] (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    {Ω : Type u} [Field Ω] [CharZero Ω] {n₀ m₀ : ℕ} [NeZero n₀]
    {S : Rows (D.JAny × Fin n) O → ZMod n₀}
    {u : (K →ₐ[ℚ] Ω) → (ZMod n₀)ˣ}
    {X : Dwork.Hecke.Frobenius K (GK K) R.D Ω}
    (hz : ∑ i, S i = 0) (hin : Function.Injective S) (ho : Odd n₀)
    (hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*m₀+1)
    (ht : Dwork.Hecke.Label X (GeneralLinearGroup.det.comp r₀)
      (fun φ ↦ ∑ a, Dwork.Fermat.hodgeAt (u φ) S a))
    (hu : Dwork.Hecke.Label X μ (fun φ ↦ Dwork.Fermat.shift (u φ) S))
    (hε : Dwork.Hecke.Label X (cyclicPower K b.κ (-1)) (fun _ ↦ -1))
    (hp : p = 2) (hf : SinglePrime.FullInertia F p) (W : FieldView F K)
    (hm : IntegralChar μ)
    (h₂ : 2 ≤ Fintype.card (Rows (D.JAny × Fin n) O))
    (hgood : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      GoodTraces e (twist r₀ μ) T)
    (hsemi : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Semisimple T.range)
    (Z : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Parameter T (epsilon K p).ker)
    (hT : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      A₀.polarized.attached Q' (e.comp ((inc R).comp b.κ)) T)
    (L₀ : Correspondence A₀) : InitialPoint A₀.polarized.models Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  letI : Nonempty (Rows (D.JAny × Fin n) O) := Fintype.card_pos_iff.mp (by omega)
  have h₀ := shift_lattice (hgood.before (κ := b.κ) E₀ hsemi Z) hp m₀
  let τ := μ * cyclicPower K b.κ (-(m₀:ℤ))
  let δ := τ.comp σ' * τ * ν
  have hδ (g : GK K) : τ (σ' g) * τ g * ν g = δ g := rfl
  have hl := Dwork.Hecke.center_label hu hε m₀
  obtain ⟨hu',hd'⟩ := Dwork.Hecke.centered_finiteness hz hin ho hc ht hl
    (det_precision h₀.model.reductions) h hδ
  obtain ⟨a₀,v,B,h₁,h₂',h₃⟩ := a.signed_lattice a' hx he hx' hw' hi hq hs hd m
    hb hW hJ hJ' h hδ hu' hd' (Dwork.Hecke.corrected_precision hm m₀) h₀
  obtain ⟨ψ',hψ⟩ := w.lifts_real (x := x') (show RealLift ψ (w.emb x') from hx'.symm ▸ hx)
  have hq' := h₁.pairing
  rw [seedFactor.trivial] at hq'
  have ht' := hgood.attach hT E₀ hsemi Z
  obtain ⟨hr,h₄⟩ := ord_after_correction L₀ hp a'.real a'.nonreal a'.degree hψ hs h₂ hc
    ht' h₂' hq' (by rw [twist_pair]; exact h₃) W hf
  apply a₀.initial A₀.polarized.models b h₁ h₄
  rw [seedFactor.trivial]
  exact hr
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny
end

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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
include E₀ in
omit [NumberField M] in
theorem DyadicTraceFibre.initial [Unique O] (hp : p = 2) (hf : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (H₀ : DyadicTraceFibre A₀ Y) : InitialPoint A₀.polarized.models Y := by
  cases H₀ with
  | point a a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht hu hε W hm h₂ hgood hsemi Z hT =>
    exact a.dyadic_initial A₀ E₀ a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht
      hu hε hp hf W hm h₂ hgood hsemi Z hT L₀
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheSameInitialPointWithAnyFiniteAvoidanceCondition
section



/-! # Transport of the initial point back to the original choices and simultaneous linear disjointness -/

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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000

variable {Z : D.LaunchAny P J c η O}

omit [NumberField M] [NumberField N] in
def retarget (s : AuxiliaryCM Z N) (Y : D.LaunchAny P J c η O) : AuxiliaryCM Y N where
  j := s.j
  σ := s.σ
  faithful := s.faithful
  action := s.action
  R := s.R
  f := s.f
  large := s.large
  r := s.r
  q := s.q
  match_at_origin := s.match_at_origin
  steinberg := s.steinberg
  cyclo := s.cyclo

def PotentialCMData.retarget {z : AuxiliaryCM Z N} (b : PotentialCMData z I Q W₀)
    (hle : Y.prior.avoid ≤ Z.prior.avoid) : PotentialCMData (z.retarget Y) I Q W₀ where
  first := ⟨bot_unique ((inf_le_inf_left _ hle).trans b.first.first.le),
    b.first.left,b.first.right,b.first.degree,b.first.nonreal,b.first.four⟩
  real := b.real
  finite := b.finite
  ring := b.ring
  potential := b.potential
  l := b.l
  roots := b.roots
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000

theorem initial_with_avoidance {A₀ : InitialSource.{u}} (Y : D.LaunchAny P J c η O)
    (A : AlgebraicField M) (hA : FiniteDimensional M A)
    (hz : ∀ Z : D.LaunchAny P J c η O, Z.lock = Y.lock → Z.prior.N = Y.prior.N →
        Z.prior.bad = Y.prior.bad → Y.prior.avoid ≤ Z.prior.avoid → InitialPoint A₀ Z) :
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀),
    I.subfield.fieldRange.LinearDisjoint A ∧
    I.subfield.fieldRange.LinearDisjoint (Y.prior.avoid ⊔ A : AlgebraicField M) ∧
    (epsilon N p).range = (epsilon M p).range ∧
    (letI := matrixOrder (Rows (D.JAny × Fin n) O)
     A₀.related Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q) := by
  obtain ⟨Z,h₁,h₂,h₃,hle,hd⟩ := Y.enlarge_for A hA
  have hh : Y.prior.avoid ≤ Z.prior.avoid := le_sup_left.trans hle
  obtain ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,h⟩ := hz Z h₁ h₂ h₃ hh
  obtain ⟨ha,he⟩ := hd N I b.first.first
  exact ⟨N,L,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,s.retarget Y,I,Q,W₀,b.retarget hh,
    ha.of_le_right le_sup_right,ha,he,h⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ACommonCenteredPointPreservingArbitraryDisjointness
section





/-! # The common centered lift and prescriptions before any target has been chosen -/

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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000

theorem centered_with_avoidance (Y : D.LaunchAny P J c η O)
    (A : AlgebraicField M) (hA : FiniteDimensional M A)
    (hz : ∀ Z : D.LaunchAny P J c η O, Z.lock = Y.lock → Z.prior.N = Y.prior.N →
        Z.prior.bad = Y.prior.bad → Y.prior.avoid ≤ Z.prior.avoid →
        InitialPoint A₀.polarized.models Z)
    (hn : 2 ≤ n) {φ : F →+* ℂ} (hc : RealLift φ c) (ha : Correspondence A₀)
    (E : Arithmetic.{u}) :
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀) (_ : Centered A₀ b) (C : s.Control)
    (_ : s.Prescriptions I Q W₀ C) (b₀ : ℕ),
    (∀ b ≥ b₀, CharacterBounds N p b) ∧
    I.subfield.fieldRange.LinearDisjoint A ∧
    I.subfield.fieldRange.LinearDisjoint (Y.prior.avoid ⊔ A : AlgebraicField M) ∧
    (epsilon N p).range = (epsilon M p).range ∧
    (letI := matrixOrder (Rows (D.JAny × Fin n) O)
     A₀.polarized.models.related Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q) := by
  obtain ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,h₁,h₂,he,h⟩ :=
    initial_with_avoidance Y A hA hz
  obtain ⟨r⟩ := b.centered hn hc ha h
  obtain ⟨C,b₀,h₀⟩ := s.precision E hn
  obtain ⟨a⟩ := b.first.prescribe C b.finite
  exact ⟨N,L,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,s,I,Q,W₀,b,r,C,a,b₀,h₀,h₁,h₂,he,h⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FromTheOddSpecializationToTheInitialPolarizedPoint
section



/-! # The odd construction before choosing the level -/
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



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]

variable [CharZero R.D] {E : Type u} [Field E] {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})
theorem odd_initial (hp : p ≠ 2) (hn₀ : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p)
    (hr : RealBase L) (hn : Nonreal N) (hd : Module.finrank L N = 2)
    (ha : (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (ht : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x)
    (b : CoefficientsAt Y R) (m : OddIsometry P c W b.f b.κ w J)
    (h₀ : letI := matrixOrder (doubles V)
          InitialPeriods e b.κ (w.comp Q.emb))
    (hw : letI := matrixOrder (doubles V)
          A₀.realizes Q b.κ (w.comp Q.emb))
    : InitialPoint A₀ Y := by
  letI := matrixOrder (doubles V)
  obtain ⟨σ,B,x,t,hs,a,h₁,h₂⟩ := Y.odd_from_periods hp hn₀ hc hf hr hn hd ha ht b m h₀
  apply a.initial A₀ b h₁ h₂
  have h₃ := odd_centering (n := oddRankAny V) hp hs t
  rw [seedFactor_comp] at h₃
  apply A₀.of_twist hw h₃ _ h₁.pairing
  refine ⟨B,1,IsLocallyConstant.const _,?_⟩
  rw [twist_re]
  change rebasis B (twist (w.comp Q.emb) (t.r.comp Q.emb)) = _
  rw [twist_pair,show t.r.comp Q.emb * 1 = t.r.comp Q.emb by ext g : 1; simp]
end BUFM.Reduction.InductionDomain.LaunchAny
end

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



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]

variable [CharZero R.D] {E : Type u} [Field E] {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})
theorem OddFibre.initial (hp : p ≠ 2) (hn₀ : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p)
    (H : OddFibre A₀ Y) : InitialPoint A₀ Y := by
  cases H with
  | point hr hn hd ha ht b m h₀ hw =>
    exact Y.odd_initial A₀ hp hn₀ hc hf hr hn hd ha ht b m h₀ hw
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheFullMonodromyIndexFromOneElementOfInertia
section



/-! # The monodromy index from an inertia element after removing the finite part -/
set_option autoImplicit false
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

omit [Fact p.Prime] [CharZero V.D] in
theorem transported_nonzero {A : GL ι (Coefficient.Closure V.D)} (ha : Block A)
    (i : ℕ) (hi : i < Fintype.card ι) : (transported c A - 1)^i ≠ 0 := by
  let f := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  change (f (c.j.symm.toRingHom.mapMatrix A.val) - 1)^i ≠ 0
  rw [← map_one f,← map_sub,← map_pow]
  intro h
  have hh := f.injective (h.trans (map_zero f).symm)
  exact (Block.powers_iff.mp ha).2 i hi
    ((Block.injected_power_iff c.j.symm.toRingHom c.j.symm.injective A i).mp hh)
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG
end

set_option autoImplicit false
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

theorem series_power_vanishes {X : Square n} {a : ℂ} {d : ℕ} (h : X^d = 0) :
    (series (a • X) - 1)^d = 0 := by
  let Y := a • X
  have hc : Commute Y (1 + Y * tail Y) :=
    (Commute.one_right _).add_right ((Commute.refl _).mul_right (commutes _))
  rw [series,add_sub_cancel_left,hc.mul_pow]
  change (a • X)^d * _ = _
  rw [smul_pow,h,smul_zero,zero_mul]

theorem intertwine_power {B : GL (Fin n) ℂ} {a X : Square n}
    (h : B.val * a * B.inv = X) (d : ℕ) :
    B.val * (a - 1)^d = (X - 1)^d * B.val := by
  have hc : B.val * (a - 1) = (X - 1) * B.val := by
    rw [← h, mul_sub, sub_mul, mul_one, one_mul, mul_assoc _ B.inv, B.inv_val, mul_one]
  induction d with
  | zero => rw [pow_zero,pow_zero,one_mul,mul_one]
  | succ d ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc, hc,← mul_assoc]
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG
end

set_option autoImplicit false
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

omit [Fact p.Prime] in
theorem InertiaFormula.full_from_block [Nonempty ι]
    {α : inertia w →* GL (Fin (Fintype.card ι)) ℂ} {X : Square (Fintype.card ι)}
    (h : InertiaFormula c t α X) (hl : IsLocallyConstant α)
    (hu : ∃ g : GK N, InertiaAt w g ∧ Block (t g)) :
    X ^ (Fintype.card ι - 1) ≠ 0 := by
  obtain ⟨g,hg,ha⟩ := hu
  haveI := compact_inertia w
  haveI : Finite α.range := hl.range_finite.to_subtype
  let u : inertia w := ⟨g,hg⟩
  let b := α.rangeRestrict u
  let m := orderOf b
  have hm : 0 < m := orderOf_pos _
  have he : α (u^m) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val (pow_orderOf_eq_one b)
  have h₁ := h.comparison (u^m)
  rw [he,Units.val_one,one_mul] at h₁
  intro hz
  have hx := intertwine_power h₁ (Fintype.card ι - 1)
  rw [series_power_vanishes hz,zero_mul] at hx
  have hy := congrArg (h.basis.inv * ·) hx
  simp only [← mul_assoc,h.basis.inv_val,one_mul,mul_zero] at hy
  have h₂ : Block (t (u^m).val) := by
    change Block (t (g^m))
    rw [map_pow]
    exact ha.power hm
  exact transported_nonzero h₂ _ (Nat.sub_lt Fintype.card_pos Nat.one_pos) hy
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AllMonodromyIndicesOnOneAndTheSameAttachedRepresentation
section






/-! # A single trace comparison recovers the full monodromy index at every prolongation -/
set_option autoImplicit false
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}


open Specialization
variable {B : Operators P} {q : ℕ}
    {E : Type u} [Field E] {j : FractionRing V.D →+* E}
set_option maxHeartbeats 7500000
omit [Fact p.Prime] in
theorem Operators.Galois.full_from_lattice [Nonempty ι]
    (a : B.Galois c t) (hm : Matches c P r) (A₀ : Arithmetic.{u})
    (hs : Simple (scalarExtension (base V) r).range)
    (hq : q ≠ p) (hb : BlocksOver q (scalarExtension j r)) :
    ∀ y : Place N, Primes.below y = q → B.full y := by
  have he := hm.all a.attached (A₀.fields.split N)
  obtain ⟨C,hC⟩ := TraceCriterion.conjugate a.semi hs.completely_reducible
    (fun g ↦ (he g).symm)
  have hi : Function.Injective (inc V) := IsFractionRing.injective _ _
  intro y hy w hw
  obtain ⟨h⟩ := a.inertial y (hy ▸ hq) w hw
  apply h.full_from_block (P.finitePart.lc _ _ _)
  obtain ⟨g,hg,hg'⟩ := hb y hy w hw
  refine ⟨g,hg,block_transfer ?_ (hC g)⟩
  exact Block.change_embedding (A := r g) (i := j.comp (inc V))
    (j := (base V).comp (inc V)) (j.injective.comp hi) ((base V).injective.comp hi) hg'
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FromTheSelectedWeilOperatorsToTheOriginalLocalParameter
section


/-! # Returning to the chosen complex parameter without changing the coefficient prime -/
set_option autoImplicit false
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

omit [NumberField N] [LinearOrder ι] in
theorem full_of_indices {q : ℕ} [Fact q.Prime] (W : Weil R)
    (h : ∀ y : Place N, Primes.below y = q → (ops W).full y) :
    R.full q := by
  intro v hv
  obtain ⟨w,hw⟩ := prime_above v
  have h₀ : (R.monodromy v)^(Fintype.card ι - 1) ≠ 0 :=
    h v ((not_iff_not.mp below_ne).mpr hv) w hw
  refine ⟨W.nil v,?_⟩
  intro i hi he
  apply h₀
  rw [← Nat.sub_add_cancel (show i ≤ Fintype.card ι - 1 by omega),pow_add,he,mul_zero]
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
