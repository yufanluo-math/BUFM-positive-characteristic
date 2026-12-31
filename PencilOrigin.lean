import CoreBatch19250
import CoreBatch18159
import PencilCoordinates
import PencilModel
import CoreBatch16135







/-! The graded Fermat family and the complete comparison at the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open BUFM.Singular.Central.Fourier
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open BUFM.Dwork.Fermat
open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open ProjectiveBetti
open scoped TensorProduct
open Matrix Module Finset

variable {J N ι : Type u} [Field N] [Fintype J] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]

def grade (h₂ : 2 ≤ m) (hc : Fintype.card J = m) (t : Characters J m) : Fin (m-1) :=
  ⟨(Ground.index t).toNat, by
    obtain ⟨q,hq,_,e⟩ := hodge_degree t hc
    omega⟩

theorem grade_index (h₂ : 2 ≤ m) (hc : Fintype.card J = m) (t : Characters J m) :
    ((grade h₂ hc t).val:ℤ) = Ground.index t := by
  obtain ⟨q,hq,_,e⟩ := hodge_degree t hc
  change ((Ground.index t).toNat:ℤ) = _
  omega

def spectrum (N : Type u) [Field N] (t : Characters J m) :
    (J → rootsOfUnity m N) →* Line N m :=
  (Ground.base N m).toMonoidHom.comp (Diamond.value (label (RingHom.id N) t.val))

theorem spectrum_zero (N : Type u) [Field N] (t : Characters J m)
    (z : J → rootsOfUnity m N) :
    atZero N m (spectrum N t z) = Diamond.value (label (RingHom.id N) t.val) z :=
  DFunLike.congr_fun (at_base (RingHom.id N)
    (show (0:N)^m ≠ 1 by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one)) _

variable {s : ι → ZMod m} (h₂ : 2 ≤ m) (hc : Fintype.card (Slots s) = m)

def gradedTerms (N : Type u) [Field N] : Fin (m-1) → Piece (Line N m) (symmetry s N) :=
  terms (grade h₂ hc) (spectrum N) (symmetry s N).subtype

theorem gradedSequence (N : Type u) [Field N] :
    Piece.sequence (gradedTerms h₂ hc N) := by
  letI := lineDomain N m
  letI := pid N m
  letI : Module.Free (Line N m) (Piece.total (gradedTerms h₂ hc N)) :=
    Module.Free.of_equiv (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype).symm
  exact sequence_of_free

abbrev family (N : Type u) [Field N] :=
  Piece.graded (gradedTerms h₂ hc N) (gradedSequence h₂ hc N)

def action (N : Type u) [Field N] : Full (family h₂ hc N) :=
  letI := (atZero N m).toAlgebra
  specialize (grade h₂ hc) (spectrum N) (symmetry s N).subtype N

section
variable (E : Type u) [Field E] [Algebra N E]

local notation "r₀" => action h₂ hc N

def compare (N E : Type u) [Field N] [Field E] [Algebra N E] :
    letI := (atZero N m).toAlgebra
    (E ⊗[N] (N ⊗[Line N m] (family h₂ hc N).V)) ≃ₗ[E] (Characters (Slots s) m → E) :=
  letI := (atZero N m).toAlgebra
  extend E (extend N (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype))

theorem compare_action :
    letI := (atZero N m).toAlgebra
    ∀ z v t, compare h₂ hc N E (FermatRank.ScalarChange.change r₀ E z v) t =
      Diamond.value (label (algebraMap N E) t.val) z * compare h₂ hc N E v t := by
  letI := (atZero N m).toAlgebra
  intro z v t
  let U := coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype
  let a := Diamond.value (label (RingHom.id N) t.val) z
  have h₁ (x) : extend N U (r₀ z x) t = a * extend N U x t := by
    have e := extend_line N U (full (grade h₂ hc) (spectrum N) (symmetry s N).subtype z)
      t (spectrum N t z) (fun y ↦ full_coordinates _ _ _ z y t) x
    rw [show algebraMap (Line N m) N (spectrum N t z) = a from spectrum_zero N t z] at e
    exact e
  exact extend_line E (extend N U) (r₀ z) t a h₁ v

theorem compare_degree :
    letI := (atZero N m).toAlgebra
    ∀ i v t, compare h₂ hc N E ((((family h₂ hc N).d i).baseChange N).baseChange E v) t =
      if i = Ground.index t then compare h₂ hc N E v t else 0 := by
  letI := (atZero N m).toAlgebra
  intro i v t
  let U := coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype
  have h₁ (y) : U ((family h₂ hc N).d i y) t = if i = Ground.index t then U y t else 0 := by
    have e := projection_coordinates (grade h₂ hc) (spectrum N)
      (symmetry s N).subtype i y t
    rw [grade_index] at e
    exact e
  exact extend_projection E (extend N U) (((family h₂ hc N).d i).baseChange N) t _ 
    (extend_projection N U ((family h₂ hc N).d i) t _ h₁) v

end


theorem basis_origin {ζ : N} (hz : IsPrimitiveRoot ζ m) {J V : Type u}
    [Fintype J] [AddCommGroup V] [Module Cplx.{u} V] (Y : Lattice N J m)
    (hc : Fintype.card J = m)
    (r : (J → rootsOfUnity m N) →* Module.End Cplx.{u} V)
    (d : ℤ → Module.End Cplx.{u} V)
    (U : V ≃ₗ[Cplx.{u}] (Characters J m → Cplx.{u}))
    (hr : ∀ z v t, U (r z v) t =
      Diamond.value (label (std.symm.toRingHom.comp Y.j) t.val) z * U v t)
    (hd : ∀ i v t, U (d i v) t = if i = Ground.index t then U v t else 0) :
    (∃ T : V ≃ₗ[Cplx.{u}] (Y.W → Cplx.{u}), ∀ z v, T (r z v) =
      BUFM.PositiveBG.SinglePlace.Middle.linear (bettiAt Cplx.{u} (pull Y.action)) z (T v)) ∧
    Residue.PoleReduction (std.symm.toRingHom.comp Y.j) r d :=
  ⟨betti_of_diagonal Y hz r U hr,
    pole_of_diagonal hc (std.symm.toRingHom.comp Y.j) r d U hr hd⟩

set_option maxHeartbeats 4800000 in
theorem origin {ζ : N} (hz : IsPrimitiveRoot ζ m) (Y : Lattice N (Slots s) m) :
    AtPole Y (family h₂ hc N) (action h₂ hc N) := by
  letI : Algebra N Cplx.{u} := (std.symm.toRingHom.comp Y.j).toAlgebra
  letI := (atZero N m).toAlgebra
  refine ⟨fun _ ↦ rfl,basis_origin (V:=Cplx.{u} ⊗[N] (N ⊗[Line N m] (family h₂ hc N).V))
    hz Y hc (FermatRank.ScalarChange.change (action h₂ hc N) Cplx.{u})
    (fun d ↦ (((family h₂ hc N).d d).baseChange N).baseChange Cplx.{u})
    (compare h₂ hc N Cplx.{u}) ?_ ?_⟩
  · intro z v t
    have hmap : std.symm.toRingHom.comp Y.j = algebraMap N Cplx.{u} := rfl
    exact (compare_action (N:=N) h₂ hc Cplx.{u} z v t).trans
      (congrArg (fun j ↦ Diamond.value (label j t.val) z * compare h₂ hc N Cplx.{u} v t) hmap.symm)
  · exact compare_degree (N:=N) h₂ hc Cplx.{u}

end BUFM.PoleProof
end

