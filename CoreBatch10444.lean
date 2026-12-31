import CoreBatch10304
import CoreBatch10435


-- Positive.TheFirstHodgeDegreeUnderRelabellingOfFermatCharacters
section


/-! # Hodge degrees for the relabelled characters from the geometric Fermat degrees -/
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

def index (t : Characters α m) : ℤ :=
  (m:ℤ) - 2 - ((∑ j, ((t.val j).val:ℤ)) / m - 1)

omit [DecidableEq ι] in
theorem degree {ω η : E} (hη : IsPrimitiveRoot η m) (e : ω = η ^ w.val.val)
    (t : Characters (Slots s) m) : first_degree ω η t (index (permute w t)) :=
  ⟨_,fun a ↦ pullback_exponent hη e (t.val a),rfl⟩

omit [DecidableEq ι] in
theorem geometric_degree {α : E} (t : Characters (Slots s) m) :
    first_degree α α t (index t) := ⟨_,fun _ ↦ rfl,rfl⟩

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheSpecializedGradingWithItsRelabelledAction
section



/-! # Changing the field of a graded representation and translating the group action -/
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

open Bundle
variable {H H' A I : Type u} [CommGroup H] [CommGroup H'] [CommRing A]
    [Fintype I] [DecidableEq I] (B : HodgeAction H W A) (g : A →+* K)
    (τ : K →+* E) (h : H' →* H)
set_option maxHeartbeats 5500000

def graded : HodgeAction H' W E where
  a := (τ.comp g).mapMatrix.toMonoidHom.comp (B.a.comp h)
  d j := (τ.comp g).mapMatrix (B.d j)
  square j := by rw [← map_mul,B.square]
  comm j z := by
    change (τ.comp g).mapMatrix (B.d j) * (τ.comp g).mapMatrix (B.a (h z)) = _
    rw [← map_mul,B.comm,map_mul]
    rfl

theorem separate (hs : Specialization.separate B) : Specialization.separate (graded B g τ h) := by
  intro a b he
  change (τ.comp g).mapMatrix (B.d a) * (τ.comp g).mapMatrix (B.d b) = _
  rw [← map_mul,hs a b he,map_zero]

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.BothInversesOfThePermutedFermatFrame
section


/-! # The two inverse matrices after change of labels and extension of scalars -/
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

open Bundle
variable {H H' A I : Type u} [CommGroup H] [CommGroup H'] [CommRing A]
    [Fintype I] [DecidableEq I] (B : HodgeAction H W A) (g : A →+* K)
    (τ : K →+* E) (h : H' →* H)
set_option maxHeartbeats 5500000

variable (r : I ≃ I) (U : Matrix W I K) (L : Matrix I W K)

def columns := (U.map τ).submatrix id r
def rows := (L.map τ).submatrix r id

omit [DecidableEq I] [Fintype W] in
theorem columns_rows (hu : U * L = 1) : columns τ r U * rows τ r L = 1 := by
  unfold columns rows
  rw [← Matrix.submatrix_mul _ _ id r id r.bijective,← Matrix.map_mul,hu,
    Matrix.map_one _ (map_zero τ) (map_one τ),submatrix_id_id]

omit [DecidableEq W] [Fintype I] in
theorem rows_columns (hl : L * U = 1) : rows τ r L * columns τ r U = 1 := by
  unfold columns rows
  rw [← Matrix.submatrix_mul _ _ r id r Function.bijective_id,← Matrix.map_mul,hl,
    Matrix.map_one _ (map_zero τ) (map_one τ),submatrix_one_equiv]

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheSimultaneousEigenrelationsInTheNewLabelling
section


/-! # The character and degree identities after the same change of frame -/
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

open Bundle
variable {H H' A I : Type u} [CommGroup H] [CommGroup H'] [CommRing A]
    [Fintype I] [DecidableEq I] (B : HodgeAction H W A) (g : A →+* K)
    (τ : K →+* E) (h : H' →* H)
set_option maxHeartbeats 5500000

variable (r : I ≃ I) (U : Matrix W I K) (L : Matrix I W K)

omit [DecidableEq W] in
theorem eigen_columns (M : Matrix W W K) (d : I → K) (he : M * U = U * diagonal d) :
    M.map τ * columns τ r U = columns τ r U * diagonal (fun i ↦ τ (d (r i))) := by
  have e := congrArg (fun P : Matrix W I K ↦ (P.map τ).submatrix id r) he
  dsimp only at e
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero τ),
    Matrix.submatrix_mul _ _ id id r Function.bijective_id,Matrix.submatrix_mul _ _ id r r r.bijective,
    Matrix.submatrix_id_id,Matrix.submatrix_diagonal_equiv] at e
  exact e

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.ScalarExtensionOfTheGeometricFermatSplitting
section


/-! # Transport of the simultaneous splitting to the coefficient labels -/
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

open Bundle
variable {H H' A I : Type u} [CommGroup H] [CommGroup H'] [CommRing A]
    [Fintype I] [DecidableEq I] (B : HodgeAction H W A) (g : A →+* K)
    (τ : K →+* E) (h : H' →* H)
set_option maxHeartbeats 5500000

variable (B₀ : HodgeAction (symmetry s N) W A)
    {ρ : N →+* K} {ω : K}
    {i₀ : O →+* E}

def transport (hη : IsPrimitiveRoot (f ξ.val) m) (e : τ (ρ ζ) = f ξ.val ^ w.val.val)
    (P : Split B₀ g ρ (fun t : Characters (Slots s) m ↦ coordinate s N t.val) index) :
    Split (graded B₀ g τ (matchGroup s hz hx).symm.toMonoidHom)
      (RingHom.id E) f (fun t : Characters (Slots s) m ↦ coordinate s O t.val)
      (fun t ↦ index (permute w t)) where
  U := columns τ (permute w) P.U
  L := rows τ (permute w) P.L
  ul := columns_rows τ _ _ _ P.ul
  lu := rows_columns τ _ _ _ P.lu
  eigen := by
    intro z
    obtain ⟨a,rfl⟩ := (matchGroup s hz hx).surjective z
    have e' := eigen_columns τ (permute w) P.U _ _ (P.eigen a)
    have hc (t : Characters (Slots s) m) :
        τ (ρ (coordinate s N (permute w t).val a).val) =
        f (coordinate s O t.val (matchGroup s hz hx a)).val :=
      (coordinate_value hz hx (j:=τ.comp ρ) hη e a t).symm
    simp only [graded,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    simp only [hc] at e'
    exact e'
  degrees := by
    intro k
    have e' := eigen_columns τ (permute w) P.U _ _ (P.degrees k)
    simp only [apply_ite τ,map_zero,map_one] at e'
    exact e'

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheActualGroundRingOfTheFermatVariation
section


/-! # Evaluation on the open line over the field of definition of the diagonal group -/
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

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}

abbrev Line (N : Type u) [Field N] (m : ℕ) := Localization.Away (X ^ m - 1 : N[X])

def base (N : Type u) [Field N] (m : ℕ) : N →+* Line N m :=
  (algebraMap N[X] (Line N m)).comp Polynomial.C

theorem lineDomain (N : Type u) [Field N] (m : ℕ) [NeZero m] : IsDomain (Line N m) := by
  have hn : (X ^ m - 1 : N[X]) ≠ 0 := by
    simpa only [map_one] using (X_pow_sub_C_ne_zero (NeZero.pos m) (1:N))
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors hn)

omit [NeZero m] in
theorem unit (h : t ^ m ≠ 1) :
    IsUnit ((eval₂RingHom ρ t) (X ^ m - 1 : N[X])) := by
  rw [map_sub,map_pow,map_one,coe_eval₂RingHom,eval₂_X]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)

def atSection (h : t ^ m ≠ 1) : Line N m →+* K :=
  IsLocalization.Away.lift _ (unit ρ h)

omit [NeZero m] in
theorem at_base (h : t ^ m ≠ 1) : (atSection ρ h).comp (base N m) = ρ := by
  ext a
  rw [RingHom.comp_apply,base,RingHom.comp_apply,atSection,IsLocalization.Away.lift_eq,
    coe_eval₂RingHom,eval₂_C]

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.OneGradedFamilyOverTheCyclotomicGroundField
section


/-! # One family for all sections and all embeddings at all split primes -/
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

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}

abbrev atZero (N : Type u) [Field N] (m : ℕ) [NeZero m] :=
  atSection (RingHom.id N) (show (0:N)^m ≠ 1 by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one)

structure Family (s : ι → ZMod m) (N : Type u) [Field N] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  B : HodgeAction (symmetry s N) W (Line N m)
  fermat : Split B (atZero N m) (RingHom.id N)
    (fun t : Characters (Slots s) m ↦ coordinate s N t.val) index
  separate : Specialization.separate B

attribute [instance] Family.fin Family.dec

namespace Family
variable (Y : Family s N)

def reference : Split Y.B (ρ.comp (atZero N m)) ρ
    (fun t : Characters (Slots s) m ↦ coordinate s N t.val) index where
  U := Y.fermat.U.map ρ
  L := Y.fermat.L.map ρ
  ul := by rw [← Matrix.map_mul,Y.fermat.ul,Matrix.map_one _ (map_zero ρ) (map_one ρ)]
  lu := by rw [← Matrix.map_mul,Y.fermat.lu,Matrix.map_one _ (map_zero ρ) (map_one ρ)]
  eigen z := by
    have e := congrArg (fun M ↦ M.map ρ) (Y.fermat.eigen z)
    dsimp only at e
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero ρ)] at e
    exact e
  degrees j := by
    have e := congrArg (fun M ↦ M.map ρ) (Y.fermat.degrees j)
    dsimp only at e
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero ρ)] at e
    simp only [apply_ite ρ,map_zero,map_one] at e
    exact e

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.AllThePossibleDegreesReadAtTheFermatPoint
section


/-! # The finite set of degrees in the Fermat splitting -/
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

open Bundle
namespace Family
variable (Y : Family s N)

def indices (s : ι → ZMod m) : Finset ℤ :=
  univ.image (fun a : Characters (Slots s) m ↦ index a)

omit [DecidableEq ι] in
theorem all_indices (s : ι → ZMod m) :
    (∑ d ∈ indices s, diagonal fun a : Characters (Slots s) m ↦
      if index a = d then (1:N) else 0) = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst b
    have ha : index a ∈ indices s := mem_image.mpr ⟨a,mem_univ _,rfl⟩
    simp [ha]
  · simp [diagonal_apply_ne _ h,h]

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.AllTheHodgeProjectorsSumToOneAtZero
section


/-! # The sum of the projectors after specialization at the origin -/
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

open Bundle
namespace Family
variable (Y : Family s N)

def total := ∑ j ∈ indices s, Y.B.d j

omit [DecidableEq ι] in
theorem total_zero : (atZero N m).mapMatrix Y.total = 1 := by
  have h : (atZero N m).mapMatrix Y.total * Y.fermat.U = Y.fermat.U := by
    unfold total
    rw [map_sum,Matrix.sum_mul]
    simp_rw [Y.fermat.degrees]
    rw [← Matrix.mul_sum,all_indices,Matrix.mul_one]
  have q := congrArg (fun M ↦ M * Y.fermat.L) h
  dsimp only at q
  rwa [Matrix.mul_assoc,Y.fermat.ul,Matrix.mul_one] at q

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheFermatLabellingOverTheFieldOfAnySection
section


/-! # Specialization over the field of the section before adjoining any local coefficients -/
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

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}

namespace Family
variable (Y : Family s N) (ht : t ^ m ≠ 1) [CharZero K]
    (τ : K →+* E)

def fibre : Split Y.B (atSection ρ ht) ρ
    (fun t : Characters (Slots s) m ↦ coordinate s N t.val) index := by
  letI := lineDomain N m
  have h₀ : (ρ.comp (atZero N m)).comp (base N m) = ρ := by
    rw [RingHom.comp_assoc]
    unfold atZero
    rw [at_base]
    rfl
  haveI : CharZero N := ⟨by
    intro a b h
    have h' := congrArg ρ h
    rw [map_natCast,map_natCast] at h'
    exact Nat.cast_injective (R:=K) h'⟩
  have hu : IsUnit (Fintype.card (symmetry s N) : N) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  exact (Specialization.split (Y.reference ρ) h₀ (at_base ρ ht) hu.val_inv_mul
    ρ.injective Y.separate).some

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheGradedModelObtainedFromOneFermatFamily
section


/-! # Constructing the graded comparison model in every coefficient labelling -/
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

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}

namespace Family
variable (Y : Family s N) (ht : t ^ m ≠ 1) [CharZero K]
    (τ : K →+* E)

def shifted (hf : Function.Injective f) :
    Reference s f (τ (ρ ζ)) (f ξ.val) := by
  have hw := (hz.map_of_injective ρ.injective).map_of_injective τ.injective
  have hη := (IsPrimitiveRoot.coe_units_iff.mpr hx).map_of_injective hf
  let w := (primitive_scaling hw hη).choose
  have e : τ (ρ ζ) = f ξ.val ^ w.val.val := (primitive_scaling hw hη).choose_spec
  exact
    { A := E
      i := f
      zero := RingHom.id E
      point := RingHom.id E
      over_zero := rfl
      over_point := rfl
      V := Y.W
      B := graded Y.B (atSection ρ ht) τ (matchGroup s hz hx).symm.toMonoidHom
      origin := fun t ↦ index (permute w t)
      degree := degree hη e
      fermat := transport hz hx (atSection ρ ht) τ Y.B hη e (Y.fibre ρ ht)
      separate := Ground.separate _ _ _ _ Y.separate }

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheIdempotentOnTheLineGivenByTheFermatDegrees
section


/-! # The degree sum is idempotent over the ground ring -/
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

open Bundle
namespace Family
variable (Y : Family s N)

omit [DecidableEq ι]

theorem picked {i : ℤ} (h : i ∈ indices s) : Y.total * Y.B.d i = Y.B.d i := by
  unfold total
  rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem i h,Y.B.square]
  intro j _ hj
  exact Y.separate j i hj

theorem total_square : Y.total * Y.total = Y.total := by
  change Y.total * (∑ i ∈ indices s, Y.B.d i) = ∑ i ∈ indices s, Y.B.d i
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun _ h ↦ Y.picked h

theorem ground_domain (N : Type u) [Field N] (m : ℕ) [NeZero m] :
    IsDomain (Line N m) := by
  have hn : (Polynomial.X ^ m - 1 : Polynomial N) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (NeZero.pos m) (1:N)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Polynomial N)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheEntriesOfEveryOperatorLieInTheFieldOfTheSection
section


/-! # Field of definition of the action and degree projectors in each coefficient labelling -/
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

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}

namespace Family
variable (Y : Family s N) (ht : t ^ m ≠ 1) [CharZero K]
    (τ : K →+* E)

def operator (z : symmetry s N) := (atSection ρ ht).mapMatrix (Y.B.a z)

def projector (j : ℤ) := (atSection ρ ht).mapMatrix (Y.B.d j)

variable (hf : Function.Injective f)
theorem acts (z : symmetry s N) :
    (Y.shifted hz hx ρ ht τ hf).B.a (matchGroup s hz hx z) =
      τ.mapMatrix (Y.operator ρ ht z) := by
  change (τ.comp (atSection ρ ht)).mapMatrix
    (Y.B.a ((matchGroup s hz hx).symm (matchGroup s hz hx z))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem projects (j : ℤ) :
    (Y.shifted hz hx ρ ht τ hf).B.d j = τ.mapMatrix (Y.projector ρ ht j) := rfl

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheGlobalIdentityFromTheDiagonalizationAtTheOrigin
section


/-! # The sum of the Fermat degrees is the identity on the entire line -/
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

open Bundle
namespace Family
variable (Y : Family s N)

omit [DecidableEq ι]

theorem total_one : Y.total = 1 := by
  letI := ground_domain N m
  have hn : Y.total.det ≠ 0 := by
    intro h
    have hz := congrArg (atZero N m) h
    rw [RingHom.map_det,Y.total_zero,det_one,map_zero] at hz
    exact one_ne_zero hz
  have hu : Y.total.det = 1 := by
    apply mul_left_cancel₀ hn
    rw [← Matrix.det_mul,Y.total_square,mul_one]
  have hi : IsUnit Y.total.det := hu.symm ▸ isUnit_one
  have hm := congrArg (fun M ↦ Y.total⁻¹ * M) Y.total_square
  dsimp only at hm
  rwa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hi,Matrix.one_mul] at hm

theorem off_degrees {j : ℤ} (hj : j ∉ indices s) : Y.B.d j = 0 := by
  rw [← Matrix.one_mul (Y.B.d j),← Y.total_one]
  unfold total
  rw [Matrix.sum_mul]
  exact sum_eq_zero fun i hi ↦ Y.separate i j (fun e ↦ hj (e ▸ hi))

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheTwistOperatorOnEverySpecialization
section



/-! # The diagonal twist attached to the specialized projectors -/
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

open Bundle
namespace Family
variable (Y : Family s N)

omit [DecidableEq ι]

variable (ρ : N →+* K) {t : K} (ht : t^m ≠ 1) (τ : K →+* E)

def part (j : ℤ) := τ.mapMatrix (Y.projector ρ ht j)

def twist (w : ℤ → E) := ∑ i ∈ indices s, w i • Y.part ρ ht τ i

theorem part_diag (i : ℤ) :
    Y.part ρ ht τ i * Y.part ρ ht τ i = Y.part ρ ht τ i := by
  unfold part projector
  rw [← map_mul,← map_mul,Y.B.square]

theorem part_zero {i j : ℤ} (h : i ≠ j) :
    Y.part ρ ht τ i * Y.part ρ ht τ j = 0 := by
  unfold part projector
  rw [← map_mul,← map_mul,Y.separate i j h,map_zero,map_zero]

theorem part_off {i : ℤ} (h : i ∉ indices s) : Y.part ρ ht τ i = 0 := by
  unfold part projector
  rw [Y.off_degrees h,map_zero,map_zero]

theorem twist_trivial : Y.twist ρ ht τ (fun _ ↦ 1) = 1 := by
  unfold twist part projector
  simp only [one_smul,← map_sum]
  change τ.mapMatrix ((atSection ρ ht).mapMatrix Y.total) = 1
  rw [Y.total_one,map_one,map_one]

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheProductAndRestrictionLawsForTheTwistOperator
section


/-! # Product and restriction to an arbitrary homogeneous subspace -/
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

open Bundle
namespace Family
variable (Y : Family s N)

omit [DecidableEq ι]

variable (ρ : N →+* K) {t : K} (ht : t^m ≠ 1) (τ : K →+* E)

theorem twist_part (u : ℤ → E) (j : ℤ) :
    Y.twist ρ ht τ u * Y.part ρ ht τ j = u j • Y.part ρ ht τ j := by
  by_cases hj : j ∈ indices s
  · unfold twist
    rw [Matrix.sum_mul,sum_eq_single_of_mem j hj,smul_mul_assoc,Y.part_diag]
    intro i _ hi
    rw [smul_mul_assoc,Y.part_zero ρ ht τ hi,smul_zero]
  rw [Y.part_off ρ ht τ hj,mul_zero,smul_zero]

theorem twist_mul (u v : ℤ → E) :
    Y.twist ρ ht τ u * Y.twist ρ ht τ v = Y.twist ρ ht τ (fun j ↦ u j * v j) := by
  change Y.twist ρ ht τ u * (∑ j ∈ indices s, v j • Y.part ρ ht τ j) = _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,Y.twist_part,smul_smul,mul_comm]

theorem homogeneous (u : ℤ → E) (j : ℤ) (v : Y.W → E)
    (hv : Y.part ρ ht τ j *ᵥ v = v) :
    Y.twist ρ ht τ u *ᵥ v = u j • v := by
  calc
    _ = Y.twist ρ ht τ u *ᵥ Y.part ρ ht τ j *ᵥ v := by rw [hv]
    _ = _ := by rw [mulVec_mulVec,Y.twist_part,smul_mulVec_assoc,hv]

end Family

end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal

end
end
