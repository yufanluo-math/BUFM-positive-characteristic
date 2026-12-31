import CoreBatch00599
import CoreBatch00600
import CoreBatch00582


-- UnipotentPair
section




/-! # The two adelic factors of a unipotent matrix -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
open MeasureTheory Topology
open BUFM.PositiveBG.FormTests.SplitPhase
namespace Paired
variable {K : Type u} [CommRing K] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S]

def parts (R S : Type u) [CommRing R] [CommRing S] (n : ℕ) :
    Mat (R × S) n →* Mat R n × Mat S n :=
  (GeneralLinearGroup.map (RingHom.fst R S)).prod (GeneralLinearGroup.map (RingHom.snd R S))

theorem map_cont (f : R →+* S) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map f (n:=Index.{u} n)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_matrix
    intro i j
    exact hf.comp (Units.continuous_val.matrix_elem i j)
  apply continuous_matrix
  intro i j
  exact hf.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j)

theorem parts_cont (n : ℕ) : Continuous (parts R S n) :=
  (map_cont _ continuous_fst).prodMk (map_cont _ continuous_snd)

variable (p : SplitPhase K R S)

def cut (g : Data.Upper (R × S) n) : (p.unipotent n).U :=
  ⟨parts R S n g.val,g.prop.map _,g.prop.map _⟩

def assemble (u : (p.unipotent n).U) : Data.Upper (R × S) n :=
  ⟨fill (vec u.val), upper_fill _⟩

theorem component {T : Type u} [CommRing T] (f : R × S →+* T)
    (x : Cells.{u} n → R × S) (g : Mat T n)
    (h : UnitUpper g) (e : ∀ i j, f (x (i,j)) = g.val i j) :
    GeneralLinearGroup.map f (fill x) = g := by
  let y := fun c ↦ f (x c)
  refine (fill_eq y ((upper_fill x).map f) ?_).symm.trans (fill_eq y h (fun i j _ ↦ e i j))
  intro i j hij
  change f (x (i,j)) = f (upper x i j)
  rw [upper,of_apply,if_pos hij]

def split (n : ℕ) : Data.Upper (R × S) n ≃ₜ (p.unipotent n).U where
  toFun := cut p
  invFun := assemble p
  left_inv g := Subtype.ext (fill_eq (vec (parts R S n g.val)) g.prop (fun _ _ _ ↦ rfl))
  right_inv u := Subtype.ext (Prod.ext
    (component (RingHom.fst R S) (vec u.val) _ u.prop.1 (fun _ _ ↦ rfl))
    (component (RingHom.snd R S) (vec u.val) _ u.prop.2 (fun _ _ ↦ rfl)))
  continuous_toFun := ((parts_cont n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_fill.comp
    apply continuous_pi
    intro c
    have h : Continuous (fun x : (p.unipotent n).U ↦ x.val) := continuous_subtype_val
    exact ((Units.continuous_val.comp h.fst).matrix_elem c.1 c.2).prodMk
      ((Units.continuous_val.comp h.snd).matrix_elem c.1 c.2)

theorem character (g : Mat (R × S) n) :
    (p.unipotent n).χ (parts R S n g) = p.phase (simpleSum g) := by
  change p.ρ (simpleSum (GeneralLinearGroup.map (RingHom.fst R S) g)) *
    p.ψ (simpleSum (GeneralLinearGroup.map (RingHom.snd R S) g)) = _
  rw [simpleSum_map,simpleSum_map]
  rfl

end Paired
end BUFM.Fourier
end

end


-- MatchedWhittaker
section


/-! # The specified period integral for paired matrices -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
open MeasureTheory Topology
open BUFM.PositiveBG.FormTests.SplitPhase
namespace Paired
variable {K : Type u} [CommRing K] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S]

variable (p : SplitPhase K R S)
    [CompactSpace (p.unipotent n).Domain] {μ : Measure (p.unipotent n).Domain}
    [IsProbabilityMeasure μ] (hμ : (p.unipotent n).Invariant μ)

def model (hμ : (p.unipotent n).Invariant μ) : Data.Orbit (R × S) n μ where
  π g := (p.unipotent n).proj (split p n g)
  quotient := isQuotientMap_quot_mk.comp (split p n).isQuotientMap
  shift u := (p.unipotent n).shift (cut p u).val (cut p u).prop
  move g u := congrArg (p.unipotent n).proj (Subtype.ext (map_mul (parts R S n) _ _).symm)
  invariant := by
    intro u H hH
    have he := integral_map (μ:=μ)
      ((p.unipotent n).shift_continuous _ (cut p u).prop).aemeasurable
      hH.aestronglyMeasurable
    rw [hμ.right _ (cut p u).prop] at he
    exact he.symm

end Paired

namespace Paired
variable {K : Type u} [Field K] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S]
    {p : SplitPhase K R S} [CompactSpace (p.unipotent n).Domain]
    {μ : Measure (p.unipotent n).Domain} [IsProbabilityMeasure μ] {D : Data K (R × S)}
    {V : Submodule BUFM.PositiveBG.FormTests.C.{u} (Fn (Mat R n) (Mat S n))}

def translate (x : V) (g : Mat R n × Mat S n) (a : Mat (R × S) n) : ℂ :=
  eval x.val (parts R S n a * g)

theorem compare_rat (h : D.ι = p.left.prod p.right) (r : Mat K n) :
    parts R S n (D.rational r) = p.diagonal r := by
  rw [Data.rational,h]
  exact Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl))
    (Units.ext (Matrix.ext fun _ _ ↦ rfl))

theorem read_period (h : D.ι = p.left.prod p.right) (he : D.χ = p.phase)
    (hμ : (p.unipotent n).Invariant μ) (B : (p.unipotent n).Forms V)
    (x : V) (g : Mat R n × Mat S n) (r : Mat K n)
    (hz : (∫ z, B.descend x (p.diagonal r * g) z ∂μ) = 0) :
    D.Vanishes (model p hμ) (translate x g) (D.rational r) := by
  refine ⟨_,B.continuous_descend x _,hz,fun y ↦ ?_⟩
  change ((p.unipotent n).χ (parts R S n y.val))⁻¹ *
    eval x.val (parts R S n y.val * (p.diagonal r * g)) =
    (D.χ (simpleSum y.val))⁻¹ * eval x.val (parts R S n (y.val * D.rational r) * g)
  rw [character,map_mul,compare_rat h,he,mul_assoc]

end Paired
end BUFM.Fourier
end

end


-- SplitRectangles
section


/-! # Full rectangles on the two local factors -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
open MeasureTheory Topology
open BUFM.PositiveBG.FormTests.SplitPhase
namespace Paired
variable {K : Type u} [CommRing K] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S]

theorem rect_equiv {g : Mat R n} {s : ℕ} : Off s g ↔ ∃ z, rect s n z = g := by
  constructor
  · intro hg
    refine rect_read g fun a b he ↦ ⟨?_,?_,b.down.isLt⟩
    · exact lt_of_not_ge fun h ↦ he (hg _ _ (.inl h))
    · exact le_of_not_gt fun h ↦ he (hg _ _ (.inr h))
  · rintro ⟨z,rfl⟩
    exact off_sheet _ _ _

theorem rect_image (s : ℕ) (z : Cells.{u} n → R × S) :
    parts R S n (rect s n z) =
      (rect s n (fun p ↦ (z p).1),rect s n (fun p ↦ (z p).2)) := by
  apply Prod.ext
  · exact sheet_map (RingHom.fst R S) _ (fun a ↦ idx a < n) z
  · exact sheet_map (RingHom.snd R S) _ (fun a ↦ idx a < n) z

theorem rect_iff (s : ℕ) (u : Mat R n × Mat S n) :
    (Off s u.1 ∧ Off s u.2) ↔ ∃ z, parts R S n (rect s n z) = u := by
  rw [rect_equiv,rect_equiv]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨fun p ↦ (a p,b p),(rect_image _ _).trans (Prod.ext ha hb)⟩
  · rintro ⟨z,rfl⟩
    rw [rect_image]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

end Paired
end BUFM.Fourier
end

end
