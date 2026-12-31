import CoreBatch00136
import CoreBatch00116
import CoreBatch00264
import CoreBatch00127
import BUFM.SelectedUnits
import Positive.Ground


-- BUFM.InitialAfterCM
section



set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Polar Primes Primes.Marking Reduction Reduction.Avoidance IsLocalRing
open Matrix Catalogue Catalogue.FullSpace
universe u
variable {F K T : Type u} [Field F] [Field K] [Field T]
    [NumberField F] [NumberField K] [NumberField T] [Algebra F K] [Algebra T K]
    {V : FieldView F K} {Y : FieldView T K} {p : ℕ} [Fact p.Prime]
    {ι Z J : Type u} [Group Z] [Fintype ι] [LinearOrder ι]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {X : Catalogue S J}
    {R : Type u} [Field R] {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {s : GK T →* GL ι O}
set_option maxHeartbeats 1100000

variable [Fintype (Cells Q)] {f : R →+* ResidueField O}
    (a : FinePoint X p ρ) (h : Positive V ρ) (l : ExactLift ρ S t f)
    (he : ∀ y, (t (V.emb y)).mat = s (Y.emb y))

omit [NumberField T] in
include a h l he in
theorem Control.minor (C : Control p Q s)
    (hd : Y.subfield.fieldRange ⊓ C.avoid = ⊥)
    {r : Reps X ι O}
    (hu : ∀ (i : J) (x : X.oldGroup i) b c, ((r i x).val - 1) b c ∈ maximalIdeal O ^ C.n) :
    MinorBound p X t r := by
  obtain ⟨w,hw,hm⟩ := C.retained _ (C.match_over hd)
  let z (b : Cells Q) := V.emb (w b).val
  apply MinorBound.of_deep _ hu
  refine ⟨z,fun b ↦ ?_,?_,?_⟩
  · have ht : Point.tags.comp t = tag ρ := MonoidHom.ext l.tags
    rw [ht]
    exact h.over a (w b).property
  · simp only [z,he]
    exact hw
  simp only [z,he]
  exact hm

end BUFM.SingleBlock

end
end


-- BUFM.RegularCalibration
section



set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Polar Primes Primes.Marking Reduction Reduction.Avoidance IsLocalRing
open Matrix Catalogue Catalogue.FullSpace
universe u
variable {F K T : Type u} [Field F] [Field K] [Field T]
    [NumberField F] [NumberField K] [NumberField T] [Algebra F K] [Algebra T K]
    {V : FieldView F K} {Y : FieldView T K} {p : ℕ} [Fact p.Prime]
    {ι Z J : Type u} [Group Z] [Fintype ι] [LinearOrder ι]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {X : Catalogue S J}
    {R : Type u} [Field R] {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {s : GK T →* GL ι O}
set_option maxHeartbeats 1100000

variable [Fintype (Cells Q)] {f : R →+* ResidueField O}
    (a : FinePoint X p ρ) (h : Positive V ρ) (l : ExactLift ρ S t f)
    (he : ∀ y, (t (V.emb y)).mat = s (Y.emb y))

open Ordinary TameGeometry Series Curves Induction CompactSupport Relative Marked PrimeBase
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Nonempty ι]
    [Fintype J] {A : Set ℕ} {τ : ι → ℤ}
    {j : O →+* k} {r₀ : GK T →* GL ι k}
    (L : LinearGroups.{u}) (E : EndDensity.{u,u,u})
    (Z₀ : Parameter r₀ (epsilon T p).ker) (H : Semisimple r₀.range)
    (tr : ∀ g, ((GeneralLinearGroup.map j (s g)).val).trace = (r₀ g).val.trace)

include a h he L E Z₀ H tr
omit [Fintype (Cells Q)] [Fintype J] in
theorem dense_lift :
    Dense {x : (paired p (tag ρ)).ker | Discriminant.value (t x.val).mat.val ≠ 0} := by
  let r := (GeneralLinearGroup.map j).comp s
  obtain ⟨hs,⟨B⟩⟩ := Z₀.same E H (s := r) tr
  have hm : IsLocallyConstant (tag ρ) := a.lc.comp Point.tags
  exact B.dense L E hs V Y hm h.contains (ρ := fun x ↦ (t x).mat.val) (f := j)
    (fun y ↦ congrArg (fun A : GL ι O ↦ j.mapMatrix A.val) (he y))

omit [Fintype (Cells Q)] in
theorem regular_calibration [Finite Z] [Finite R] [CharP R p] [Fintype (Cells P)]
    (hs : Sides d ν τ) (ht : Function.Surjective (tag ρ))
    (C : ClassicalPrimes F p) (D : DualityWithUnits F p) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (hS : S.Finite) (hp : ContainsP S p) (hA : A.Finite)
    (hk : Nat.card ι ≤ Nat.card R) (b : ℕ) :
    ∃ N : Marking X p ρ C hS A, N.G.dual.OnUnits ∧ b ≤ Nat.card N.J ∧
      (∀ i : N.J, ∃ x : (paired p (tag ρ)).ker,
        Discriminant.value (t x.val).mat.val ≠ 0 ∧ N.M.π x.val = N.y i) ∧
      ∀ m, N.data.Separates N.G N.run m :=
  a.calibrated hs ht C D CA norm hS hp hA hk (dense_lift a h he L E Z₀ H tr) b

end BUFM.SingleBlock

end
end


-- Positive.GroundMinor
section


set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Polar Primes Primes.Marking Reduction Reduction.Avoidance IsLocalRing
open Matrix Catalogue Catalogue.FullSpace
universe u
variable {F K T : Type u} [Field F] [Field K] [Field T]
    [NumberField F] [NumberField K] [NumberField T] [Algebra F K] [Algebra T K]
    {V : FieldView F K} {Y : FieldView T K} {p : ℕ} [Fact p.Prime]
    {ι Z J : Type u} [Group Z] [Fintype ι] [LinearOrder ι]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {X : Catalogue S J}
    {R : Type u} [Field R] {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {s : GK T →* GL ι O}
set_option maxHeartbeats 1100000

variable [Fintype (Cells Q)] {f : R →+* ResidueField O}
    (a : Primes.Ground X p ρ) (h : Positive V ρ) (l : ExactLift ρ S t f)
    (he : ∀ y, (t (V.emb y)).mat = s (Y.emb y))

theorem Positive.ground_over (h : Positive V ρ) (a : Primes.Ground X p ρ)
    {x : GK K} (hx : epsilon K p x = 1) : paired p (tag ρ) (V.emb x) = 1 := by
  have he : epsilon F p (V.emb x) = 1 := (V.cyclotomic p x).trans hx
  have hs : d.δ (tag ρ (V.emb x)) = 1 := (h _).mpr ⟨x,rfl⟩
  refine Prod.ext he ?_
  have hh : tag ρ (V.emb x) = tag ρ 1 :=
    a.joint _ 1 (by rw [map_one];exact congrArg Units.val he)
      (by rw [map_one];exact hs)
  exact hh.trans (map_one _)

omit [NumberField T] in
include a h l he in
theorem Control.ground_minor (C : Control p Q s)
    (hd : Y.subfield.fieldRange ⊓ C.avoid = ⊥)
    {r : Reps X ι O}
    (hu : ∀ (i : J) (x : X.oldGroup i) b c, ((r i x).val - 1) b c ∈ maximalIdeal O ^ C.n) :
    MinorBound p X t r := by
  obtain ⟨w,hw,hm⟩ := C.retained _ (C.match_over hd)
  let z (b : Cells Q) := V.emb (w b).val
  apply MinorBound.of_deep _ hu
  refine ⟨z,fun b ↦ ?_,?_,?_⟩
  · have ht : Point.tags.comp t = tag ρ := MonoidHom.ext l.tags
    rw [ht]
    exact h.ground_over a (w b).property
  · simp only [z,he]
    exact hw
  simp only [z,he]
  exact hm

open Ordinary TameGeometry Series Curves Induction CompactSupport Relative Marked PrimeBase
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Nonempty ι]
    [Fintype J] {A : Set ℕ} {τ : ι → ℤ}
    {j : O →+* k} {r₀ : GK T →* GL ι k}
    (L : LinearGroups.{u}) (E : EndDensity.{u,u,u})
    (Z₀ : Parameter r₀ (epsilon T p).ker) (H : Semisimple r₀.range)
    (tr : ∀ g, ((GeneralLinearGroup.map j (s g)).val).trace = (r₀ g).val.trace)

include a h he L E Z₀ H tr
omit [Fintype (Cells Q)] [Fintype J] in
theorem dense_ground :
    Dense {x : (paired p (tag ρ)).ker | Discriminant.value (t x.val).mat.val ≠ 0} := by
  let r := (GeneralLinearGroup.map j).comp s
  obtain ⟨hs,⟨B⟩⟩ := Z₀.same E H (s := r) tr
  have hm : IsLocallyConstant (tag ρ) := a.lc.comp Point.tags
  exact B.dense L E hs V Y hm h.contains (ρ := fun x ↦ (t x).mat.val) (f := j)
    (fun y ↦ congrArg (fun A : GL ι O ↦ j.mapMatrix A.val) (he y))


end BUFM.SingleBlock

end
end
