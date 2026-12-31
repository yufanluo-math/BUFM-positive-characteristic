import ConstantDegree
import IntegralTransport
import CoreBatch00664
import StripComparison
import CoreBatch00683
import CoreBatch00668
import CoreBatch00682
import CoreBatch10895
import CoreBatch00728
import CoreBatch00719


-- AnalyticAt
section



/-! # The two analytic comparison assertions are theorems for the chosen base -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints.Compass
open BUFM.OpenLine
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]

theorem all_roots (m : ℕ) [NeZero m] (z : ℂ) :
    z ∈ (Set.range (ray.{u} m))ᶜ ↔ divisor m z ≠ 0 := by
  change z ∉ Set.range (ray.{u} m) ↔ z ^ m - 1 ≠ 0
  rw [sub_ne_zero]
  constructor
  · intro h hz
    obtain ⟨i,hi,he⟩ := (primitive m).eq_pow_of_pow_eq_one hz
    exact h ⟨⟨i⟩,by rw [ray,ZMod.val_natCast,Nat.mod_eq_of_lt hi,he]⟩
  · rintro h ⟨i,rfl⟩
    exact h (roots _ _)

theorem analytic_on {U : Base K m} (b : K →+* ℂ) (B : CoverOn U) :
    IsCoveringMap (Point.project (B:=B) (b:=b) (roots m)) ∧ Algebraizes b B := by
  letI := b.toAlgebra
  haveI : IsAlgClosed (ULift.{u} ℂ) :=
    BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.copyClosed
  let f : Point b B ≃ (B.A →ₐ[K] ℂ) :=
    ⟨Point.asHom,fun x ↦ ⟨x.toRingHom,x.commutes⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let p := Point.project (B:=B) (b:=b) (roots m)
  have he : IsEmbedding (fun y ↦ (f y : B.A → ℂ)) :=
    ⟨⟨rfl⟩,fun _ _ h ↦ Point.ext fun a ↦ congrFun h a⟩
  exact BUFM.OpenLine.Param.complex_points (m:=m) (R:=U.R) f p (fun _ ↦ rfl)
    (all_roots.{u} m) he

theorem analytic (b : AlgebraicClosure K →+* ℂ) (m : ℕ) [NeZero m] : AnalyticAt b m :=
  ⟨fun B ↦ (analytic_on (baseMap b) B).1,fun B ↦ (analytic_on (baseMap b) B).2⟩

end ComplexPoints.Compass
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- PencilCharts
section





/-! # Trivializations over the star-shaped cuts of the punctured line -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped Classical
open Analytic Analytic.Radial BUFM.Singular Matrix Set
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace ComplexPoints.Compass
namespace PencilCharts
variable {m : ℕ} [NeZero m] {J W : Type u} [Fintype J]

abbrev baseSet (m : ℕ) := (Set.range (ray.{u} m))ᶜ

abbrev partition (m : ℕ) [NeZero m] : Cuts (baseSet.{u} m) (RootIndex.{u} m) :=
  (separated m).cuts

def localPaths (m : ℕ) [NeZero m] : LocPathConnectedSpace (Plane.{u} m) :=
  (partition.{u} m).opened.locPathConnectedSpace

attribute [local instance] localPaths

abbrev t (m : ℕ) : Plane.{u} m → ℂ := Subtype.val

def start (m : ℕ) [NeZero m] : Plane.{u} m :=
  ⟨0,(partition.{u} m).main.inside (partition.{u} m).base⟩

theorem zero (m : ℕ) [NeZero m] : t.{u} m (start.{u} m) = 0 := rfl

abbrev mapTo (m : ℕ) (J : Type u) [Fintype J] := Pencil.parameter (t.{u} m) m J

abbrev Chart (m : ℕ) (J : Type u) [Fintype J] :=
  Trivialization (BUFM.Singular.Fermat.Fibre m J) (mapTo m J)

/-- Local products for the actual Dwork equation on each open star. -/
def Charts (m : ℕ) [NeZero m] (J : Type u) [Fintype J] : Prop :=
  ∀ A : Set ℂ, Patch (baseSet.{u} m) A →
    ∃ e : Chart m J, ∀ x : Plane.{u} m, x.val ∈ A → x ∈ e.baseSet

theorem regularValues (m : ℕ) [NeZero m] (z : ℂ) (hz : z ∈ baseSet.{u} m) :
    z ^ m ≠ 1 :=
  sub_ne_zero.mp ((all_roots.{u} m z).mp hz)

theorem commonFibre (hc : Fintype.card J = m) {A : Set ℂ} (h : Patch (baseSet.{u} m) A)
    {x y : Plane.{u} m} (hx : x.val ∈ A) (hy : y.val ∈ A) :
    Nonempty (LocalSystem.Over (mapTo m J) x ≃ₜ LocalSystem.Over (mapTo m J) y) :=
  Pencil.Stars.compare hc (regularValues.{u} m) h.inside h.star hx hy

theorem allFibres (hc : Fintype.card J = m) (x : Plane.{u} m) :
    Nonempty (LocalSystem.Over (mapTo m J) x ≃ₜ BUFM.Singular.Fermat.Fibre m J) := by
  let D := partition.{u} m
  let central : LocalSystem.Over (mapTo m J) (start.{u} m) ≃ₜ BUFM.Singular.Fermat.Fibre m J :=
    (Pencil.centralFibre (zero.{u} m)).symm
  rcases D.cover _ x.prop with hx|⟨i,hi⟩
  · obtain ⟨e⟩ := commonFibre hc D.main (x:=x) (y:=start.{u} m) hx D.base
    exact ⟨e.trans central⟩
  obtain ⟨z,hz⟩ := (D.below i).nonempty
  have hz' := D.lower_subset i hz
  let y : Plane.{u} m := ⟨z,D.main.inside hz'.1⟩
  obtain ⟨e⟩ := commonFibre hc (D.side i) (x:=x) (y:=y) hi hz'.2
  obtain ⟨f⟩ := commonFibre hc D.main (x:=y) (y:=start.{u} m) hz'.1 D.base
  exact ⟨(e.trans f).trans central⟩

theorem starCharts (hc : Fintype.card J = m) : Charts m J := by
  intro A h
  exact Pencil.Stars.chart hc (regularValues.{u} m) h.inside (partition.{u} m).opened
    h.opened h.star (allFibres hc)

theorem Charts.localize (h : Charts m J) : Pencil.LocallyTrivial (t.{u} m) m J := by
  intro x
  rcases (partition.{u} m).cover _ x.prop with hv|⟨i,hi⟩
  · obtain ⟨a,ha⟩ := h _ (partition.{u} m).main
    exact ⟨a,ha _ hv⟩
  obtain ⟨d,hd⟩ := h _ ((partition.{u} m).side i)
  exact ⟨d,hd _ hi⟩

structure Frame (m : ℕ) [NeZero m] (J W : Type u) [Fintype J] where
  card : Fintype.card J = m
  basis : (W → ℤ) ≃+ H (BUFM.Singular.Fermat.Fibre m J) (m-3)

namespace Frame
variable (D : Frame m J W)

theorem charts (D : Frame m J W) : Charts m J := starCharts D.card

def lattice : Pencil.Lattice (t.{u} m) m J W := ⟨D.charts.localize,D.basis⟩

abbrev carrier := D.lattice.Carrier (zero.{u} m)
abbrev proj : D.carrier → Plane.{u} m := D.lattice.proj (zero.{u} m)
abbrev atlas := D.lattice.centered (zero.{u} m)

def initial : LocalSystem.Over D.proj (start.{u} m) ≃ Cuts.Fibre D.proj 0 where
  toFun x := ⟨x.val,congrArg Subtype.val (show D.proj x.val = start.{u} m from x.prop)⟩
  invFun x := ⟨x.val,show D.proj x.val = start.{u} m from Subtype.ext x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def integral : Integral m W where
  Y := D.carrier
  p := D.proj
  cover := D.lattice.covering (zero.{u} m)
  base := (D.lattice.identify (zero.{u} m)).trans D.initial

def patch {A : Set ℂ} (h : Patch (baseSet.{u} m) A) := (D.charts A h).choose

theorem patch_contains {A : Set ℂ} (h : Patch (baseSet.{u} m) A) (x : Plane.{u} m)
    (hx : x.val ∈ A) : x ∈ (D.patch h).baseSet := (D.charts A h).choose_spec x hx

def sheet {A : Set ℂ} (h : Patch (baseSet.{u} m) A)
    (v : LocalSystem.Sheet (BUFM.Singular.Fermat.Fibre m J) (m-3)) :
    Analytic.Sheet D.proj A where
  f := ⟨fun x ↦ D.atlas.plane (D.patch h) v ⟨x.val,h.inside x.prop⟩, by
    let z : A → Plane.{u} m := Set.inclusion h.inside
    have hc : Continuous z := continuous_subtype_val.subtype_mk _
    exact (D.atlas.plane_continuous (D.patch h) v).comp_continuous hc
      (fun x ↦ D.patch_contains h (z x) x.prop)⟩
  over _ := rfl

end Frame

end PencilCharts
end ComplexPoints.Compass
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- PencilCircuit
section


/-! # The meridian at one is the integral matrix of the return homeomorphism -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped Classical
open Analytic Analytic.Radial BUFM.Singular Matrix Set
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace ComplexPoints.Compass
namespace PencilCharts
variable {m : ℕ} [NeZero m] {J W : Type u} [Fintype J]

attribute [local instance] localPaths

def first (m : ℕ) [NeZero m] : RootIndex.{u} m := ⟨0⟩

def lower (m : ℕ) [NeZero m] : ↥((partition.{u} m).lower (first.{u} m)) :=
  ⟨_,((partition.{u} m).below (first.{u} m)).nonempty.choose_spec⟩

def upper (m : ℕ) [NeZero m] : ↥((partition.{u} m).upper (first.{u} m)) :=
  ⟨_,((partition.{u} m).above (first.{u} m)).nonempty.choose_spec⟩

theorem low (m : ℕ) [NeZero m] :
    (lower.{u} m).val ∈ (partition.{u} m).central ∩ (partition.{u} m).outer (first.{u} m) :=
  (partition.{u} m).lower_subset _ (lower.{u} m).prop

theorem high (m : ℕ) [NeZero m] :
    (upper.{u} m).val ∈ (partition.{u} m).central ∩ (partition.{u} m).outer (first.{u} m) :=
  (partition.{u} m).upper_subset _ (upper.{u} m).prop

def below (m : ℕ) [NeZero m] : Plane.{u} m :=
  ⟨(lower.{u} m).val,(partition.{u} m).main.inside (low.{u} m).1⟩
def above (m : ℕ) [NeZero m] : Plane.{u} m :=
  ⟨(upper.{u} m).val,(partition.{u} m).main.inside (high.{u} m).1⟩

namespace Frame
variable (D : Frame m J W)

def circuit : LocalSystem.Circuit (mapTo m J) (BUFM.Singular.Fermat.Fibre m J)
    (start.{u} m) (below.{u} m) (above.{u} m) where
  main := D.patch (partition.{u} m).main
  side := D.patch ((partition.{u} m).side (first.{u} m))
  atBase := D.patch_contains _ _ (partition.{u} m).base
  lower := ⟨D.patch_contains _ _ (low.{u} m).1,D.patch_contains _ _ (low.{u} m).2⟩
  upper := ⟨D.patch_contains _ _ (high.{u} m).1,D.patch_contains _ _ (high.{u} m).2⟩

abbrev returning := D.circuit.returnMap D.atlas

theorem main_sheet (x : LocalSystem.Sheet (BUFM.Singular.Fermat.Fibre m J) (m-3))
    (v : W → ℤ)
    (hx : D.atlas.plane D.circuit.main x (start.{u} m) = (D.lattice.identify (zero.{u} m) v).val) :
    (partition.{u} m).mark D.integral.cover D.integral.base v = D.sheet (partition.{u} m).main x := by
  apply Analytic.Sheet.unique D.integral.cover (partition.{u} m).main
    (a:=⟨0,(partition.{u} m).base⟩) (b:=⟨0,(partition.{u} m).base⟩)
  rw [Cuts.at_origin]
  exact hx.symm

variable [Fintype W] [DecidableEq W]

abbrev matrix : GL W ℤ := D.lattice.circuitMatrix (zero.{u} m) D.circuit

theorem meridian (v : W → ℤ) : D.integral.turn 0 v = D.matrix.val *ᵥ v := by
  obtain ⟨x,y,z,hx,hl,hu,hz⟩ := D.lattice.continue_across (zero.{u} m) D.circuit v
  apply ((partition.{u} m).meridian_iff D.integral.cover D.integral.base (first.{u} m) _ _).mpr
  rw [D.main_sheet x v hx,D.main_sheet z _ hz]
  refine ⟨D.sheet ((partition.{u} m).side (first.{u} m)) y,?_,?_⟩
  · exact ⟨⟨_,(low.{u} m).1⟩,⟨_,(low.{u} m).2⟩,(lower.{u} m).prop,hl⟩
  exact ⟨⟨_,(high.{u} m).1⟩,⟨_,(high.{u} m).2⟩,(upper.{u} m).prop,hu⟩

end Frame

end PencilCharts
end ComplexPoints.Compass
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- PencilMoves
section


/-! # Rotation of the pencil and the other integral meridians -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped Classical
open Analytic Analytic.Radial BUFM.Singular Matrix Set
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace ComplexPoints.Compass
namespace PencilCharts
variable {m : ℕ} [NeZero m] {J W : Type u} [Fintype J]

attribute [local instance] localPaths

theorem rotate_mem (x : Plane.{u} m) : unit m * x.val ∈ baseSet.{u} m := by
  rintro ⟨i,hi⟩
  have h₁ : ray.{u} m ⟨1⟩ = unit m := by
    simpa only [zero_add,ray,ZMod.val_zero,pow_zero,div_one] using next.{u} m 0
  obtain ⟨j,rfl⟩ := (rotate 1).surjective i
  apply x.prop
  refine ⟨j,?_⟩
  have he : ray m (rotate 1 j) = ray.{u} m ⟨1⟩ * ray m j := compose 1 j.down
  rw [he,h₁] at hi
  exact mul_left_cancel₀ ((primitive m).ne_zero (NeZero.ne _)) hi

def spin (m : ℕ) [NeZero m] : C(Plane.{u} m,Plane.{u} m) :=
  ⟨fun x ↦ ⟨_,rotate_mem x⟩,(continuous_const.mul continuous_subtype_val).subtype_mk _⟩

namespace Frame
variable (D : Frame m J W) [Fintype W] [DecidableEq W]

theorem rotates (o : J) (A : Matrix W W ℤ)
    (e : D.lattice.matrixAt o (primitive m).pow_eq_one A.mulVec) : D.integral.Rotates A := by
  have h : spin.{u} m (start.{u} m) = start.{u} m := Subtype.ext (mul_zero _)
  obtain ⟨f,hf,q,a⟩ := D.lattice.lifts (zero.{u} m) (primitive m).pow_eq_one o
    (spin.{u} m) (fun _ ↦ rfl) h e
  exact ⟨f,hf,fun y ↦ congrArg Subtype.val (q y),a⟩

theorem conjugates (G : GL W ℤ) (h : D.integral.Rotates G.val)
    (hg : G.val ^ m = 1) :
    ∃ b : ZMod m → GL W ℤ, D.integral.Acts (fun i ↦ (b i).val) ∧ b 0 = D.matrix := by
  refine ⟨fun i ↦ G ^ i.val * D.matrix * G ^ (-i).val,?_,?_⟩
  · intro i v
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using h.all hg D.meridian i v
  simp

end Frame

end PencilCharts
end ComplexPoints.Compass
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- PencilTrip
section



/-! # Comparison with a geometric return on the central fibre -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped Classical
open Analytic Analytic.Radial BUFM.Singular Matrix Set
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace ComplexPoints.Compass
namespace PencilCharts
variable {m : ℕ} [NeZero m] {J W : Type u} [Fintype J]

attribute [local instance] localPaths


open LocalSystem
local notation "X₀" => BUFM.Singular.Fermat.Fibre m J

/-- The path and the three families of points are specified on the actual
pencil, independently of its homology marking and the choice of charts. -/
abbrev Tour (f : C(X₀,X₀)) :=
  Trip (mapTo m J) (Pencil.centralFibre (zero.{u} m))
    (t.{u} m ⁻¹' (partition.{u} m).central) (t.{u} m ⁻¹' (partition.{u} m).outer (first.{u} m))
    (t.{u} m ⁻¹' (partition.{u} m).lower (first.{u} m)) (t.{u} m ⁻¹' (partition.{u} m).upper (first.{u} m)) f

theorem convexLower (m : ℕ) [NeZero m] :
    Convex ℝ ((partition.{u} m).lower (first.{u} m)) :=
  (cone_convex (ray.{u} m) (first.{u} m)).inter
    (convex_halfSpace_lt (linear_im (ray.{u} m (first.{u} m))) 0)

theorem convexUpper (m : ℕ) [NeZero m] :
    Convex ℝ ((partition.{u} m).upper (first.{u} m)) :=
  (cone_convex (ray.{u} m) (first.{u} m)).inter
    (convex_halfSpace_gt (linear_im (ray.{u} m (first.{u} m))) 0)

namespace Frame
variable (D : Frame m J W)

theorem alongTour {f : C(X₀,X₀)} (T : Tour f) : (asMap D.returning).Homotopic f := by
  have hu : (t.{u} m ⁻¹' (partition.{u} m).central) ⊆ D.circuit.main.baseSet :=
    fun x hx ↦ D.patch_contains (partition.{u} m).main x hx
  have hv : (t.{u} m ⁻¹' (partition.{u} m).outer (first.{u} m)) ⊆ D.circuit.side.baseSet :=
    fun x hx ↦ D.patch_contains ((partition.{u} m).side (first.{u} m)) x hx
  refine T.comparison D.circuit D.atlas (D.lattice.atlas.normalized _) hu hv ?_ ?_
  · refine strip (convexLower.{u} m) (fun _ hz ↦ (partition.{u} m).main.inside ((partition.{u} m).lower_subset (first.{u} m) hz).1)
      ?_ (lower.{u} m).prop T.inLow
    intro x hx
    exact ⟨hu ((partition.{u} m).lower_subset (first.{u} m) hx).1,hv ((partition.{u} m).lower_subset (first.{u} m) hx).2⟩
  · refine strip (convexUpper.{u} m) (fun _ hz ↦ (partition.{u} m).main.inside ((partition.{u} m).upper_subset (first.{u} m) hz).1)
      ?_ (upper.{u} m).prop T.inHigh
    intro x hx
    exact ⟨hv ((partition.{u} m).upper_subset (first.{u} m) hx).2,hu ((partition.{u} m).upper_subset (first.{u} m) hx).1⟩

end Frame
end PencilCharts
end ComplexPoints.Compass
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end
end


-- PencilCircle
section





/-! # Deriving the distinguished meridian from data over a disk -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped Classical
open Analytic Analytic.Radial BUFM.Singular Matrix Set
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace ComplexPoints.Compass
namespace PencilCharts
variable {m : ℕ} [NeZero m] {J W : Type u} [Fintype J]

open LocalSystem
open BUFM.Singular.Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped unitInterval
attribute [local instance] localPaths

theorem first_one (m : ℕ) [NeZero m] : ray.{u} m (first.{u} m) = 1 := by
  simp [ray,first]

abbrev SmallCircle (m : ℕ) [NeZero m] := NearSlit (ray.{u} m) (first.{u} m)

open Filter Topology in
theorem sufficiently_small (m : ℕ) [NeZero m] :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ e : SmallCircle.{u} m, e.radius = r := by
  have h : ∀ j, first.{u} m ≠ j → (1 / ray.{u} m j).re < 1 := by
    intro j e
    simpa only [first_one] using (separated.{u} m).strict e
  exact (clearance_small h).mono fun r hr ↦
    ⟨⟨r,hr,first_one m,(separated.{u} m).2⟩,rfl⟩

namespace SmallCircle
variable (e : SmallCircle.{u} m)

theorem smooth (s : I) : e.z s ∈ baseSet.{u} m := by
  rcases le_total s early with h|h
  · exact (partition.{u} m).main.inside (e.main s (.inl h))
  rcases le_total s late with u|u
  · exact ((partition.{u} m).side (first.{u} m)).inside (e.side s h u)
  exact (partition.{u} m).main.inside (e.main s (.inr u))

def parameterLoop : C(I,Plane.{u} m) :=
  ⟨fun s ↦ ⟨e.z s,e.smooth s⟩,e.continuous_z.subtype_mk _⟩

theorem entry : (e.parameterLoop 0).val ∈ (partition.{u} m).central :=
  e.main 0 (.inl early.prop.1)

local notation "X₀" => BUFM.Singular.Fermat.Fibre m J

def reference (hc : Fintype.card J = m) : X₀ ≃ₜ Over (mapTo m J) (e.parameterLoop 0) :=
  Pencil.Stars.atRadius hc (regularValues.{u} m) (partition.{u} m).main.inside
    (zero.{u} m) (slit_star _) e.entry (Pencil.centralFibre (zero.{u} m))

def access (hc : Fintype.card J = m) :
    Passage (mapTo m J) (t.{u} m ⁻¹' (partition.{u} m).central)
      (locate (Pencil.centralFibre (zero.{u} m))) (locate (e.reference hc)) :=
  Pencil.Stars.alongRadius hc (regularValues.{u} m) (partition.{u} m).main.inside
    (zero.{u} m) (slit_star _) e.entry (Pencil.centralFibre (zero.{u} m))

variable {T : Type u} {d : T → BUFM.Singular.Fermat.Fibre m J ≃ₜ BUFM.Singular.Fermat.Fibre m J}
    {A : BUFM.Singular.Pieces d}

abbrev DiskData (hc : Fintype.card J = m)
    (P : BUFM.Singular.Charts (EuclideanSpace ℝ (Fin (m-1))) A (m-3)) :=
  Collar (Pencil.parameter id m J) P (diskAtOne e.radius)
    (Collar.inFamily (baseSet.{u} m) m J (locate (e.reference hc)))

def tour [Finite T] (hc : Fintype.card J = m)
    (P : BUFM.Singular.Charts (EuclideanSpace ℝ (Fin (m-1))) A (m-3)) (D : e.DiskData hc P) :
    Tour (m:=m) (J:=J) ⟨A.assemble P.localTurn P.locks,(A.assemble _ P.locks).continuous⟩ :=
  D.trip (α:=e.parameterLoop)
    (U:=t.{u} m ⁻¹' (partition.{u} m).central) (V:=t.{u} m ⁻¹' (partition.{u} m).outer (first.{u} m))
    (L:=t.{u} m ⁻¹' (partition.{u} m).lower (first.{u} m)) (R:=t.{u} m ⁻¹' (partition.{u} m).upper (first.{u} m)) (partition.{u} m).opened (fun _ ↦ rfl) rfl (e.access hc)
    early late increasing ⟨e.side _ le_rfl increasing,e.low⟩ ⟨e.side _ increasing le_rfl,e.high⟩
    (fun s h ↦ e.main s (.inl h.2)) (fun s h ↦ e.side s h.1 h.2) (fun s h ↦ e.main s (.inr h.1))

end SmallCircle

end PencilCharts
end ComplexPoints.Compass
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- HomologyMarked
section




/-! # Projective Betti data induced by marked homology -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
variable {J α : Type u} [Fintype J] [Fintype α] {m : ℕ} [NeZero m]
    {K : Type u} [Field K] {e : J ≃ α}

structure Marking (K : Type u) [Field K] (m : ℕ) [NeZero m] (e : J ≃ α) where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  U : PencilCharts.Frame m J W
  j : K →+* ℂ
  P : Intersection (Fibre m J) (m-3)
  preserves : ∀ (a : Root m J) (s : Equiv.Perm J), P.Preserved (transform a s)
  ranks : ProjectiveBetti.dimensions (projectiveAction U.basis j e) (std.symm.toRingHom.comp j)

attribute [instance] Marking.fin Marking.dec

namespace Marking
variable (D : Marking K m e)

theorem monomial (a : Root m J) (s : Equiv.Perm J) :
    let A := matrix D.U.basis (transform a s)
    Aᵀ * (D.P.unitGram D.U.basis).val * A = (D.P.unitGram D.U.basis).val :=
  D.P.gram_preserved D.U.basis _ (D.preserves a s)

theorem cup (z : ProjectiveBetti.GroupModScalars α m K) :
    let A := projectiveAction D.U.basis D.j e z
    Aᵀ * (D.P.unitGram D.U.basis).val * A = (D.P.unitGram D.U.basis).val := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (ProjectiveBetti.constant α m K).range z
  exact D.monomial (Pencil.Lattice.diagonal D.j (t ∘ e)) (Equiv.refl J)

abbrev projective : ProjectiveBetti.Lattice K α m where
  W := D.W
  Q := D.P.unitGram D.U.basis
  skew := D.P.gram_skew D.U.basis
  action := projectiveAction D.U.basis D.j e
  cup := D.cup
  j := D.j
  ranks := D.ranks

theorem agrees (D : Marking K m (Equiv.refl J)) :
    D.U.lattice.Matches D.projective.j (ProjectiveBetti.pull D.projective.action) := by
  intro z v
  exact matrix_apply D.U.basis (geometric D.j z) v

end Marking

end BUFM.Singular.Central
end

end


-- EulerComplex
section



/-! # Comparison of complex and arithmetic eigenvalues -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
    {K : Type u} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ m) (j : K →+* ℂ)

def eigenRoot (x : rootsOfUnity m K) : rootsOfUnity m ℂ :=
  (rootsOfUnity.mkOfPowEq (j x.val.val)
    (by rw [←map_pow,(mem_rootsOfUnity' _ _).mp x.property,map_one] : (j x.val.val)^m = 1))⁻¹

theorem eigenRoot_val (x : rootsOfUnity m K) : (eigenRoot j x).val.val = (j x.val.val)⁻¹ := by
  rw [eigenRoot,Subgroup.coe_inv,Units.val_inv_eq_inv_val,rootsOfUnity.coe_mkOfPowEq]

theorem eigenRoot_injective : Function.Injective (eigenRoot (m:=m) j) := by
  intro a b h
  have he := congrArg (fun x : rootsOfUnity m ℂ ↦ x.val.val) h
  dsimp only at he
  rw [eigenRoot_val,eigenRoot_val] at he
  exact Subtype.ext (Units.ext (j.injective (inv_injective he)))

def colours : rootsOfUnity m K ≃ rootsOfUnity m ℂ :=
  Equiv.ofBijective (eigenRoot j) (by
    rw [Fintype.bijective_iff_injective_and_card,hz.card_rootsOfUnity,
      (hz.map_of_injective j.injective).card_rootsOfUnity]
    exact ⟨eigenRoot_injective _,rfl⟩)

def diagonalMap (c : J → rootsOfUnity m ℂ) : Module.End ℂ (J → ℂ) where
  toFun x i := (c i).val.val * x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' a x := by
    funext i
    exact mul_left_comm _ _ _

omit [Fintype J] [NeZero m] in
theorem eigenspace_iff (c : J → rootsOfUnity m ℂ) (a : rootsOfUnity m ℂ) (x : J → ℂ) :
    x ∈ Module.End.eigenspace (diagonalMap c) a.val.val ↔
      ∀ i, c i ≠ a → x i = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro h i hi
    have e : (c i).val.val * x i = a.val.val * x i := congrFun h i
    by_contra hn
    exact hi (Subtype.ext (Units.ext (mul_right_cancel₀ hn e)))
  · intro h
    funext i
    change (c i).val.val * x i = a.val.val * x i
    by_cases hi : c i = a
    · rw [hi]
    · rw [h i hi,mul_zero,mul_zero]

end BUFM.Singular.Central.Fourier
end

end


-- EulerEigenspaces
section


/-! # Multiplicity of a complex eigenvalue before projectivization -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
    {K : Type u} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ m) (j : K →+* ℂ)

variable {α : Type u} [Fintype α]

def restrict (c : J → rootsOfUnity m ℂ) (a : rootsOfUnity m ℂ) :
    Module.End.eigenspace (diagonalMap c) a.val.val →ₗ[ℂ] ({i // c i = a} → ℂ) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] [NeZero m] in
theorem restriction (c : J → rootsOfUnity m ℂ) (a : rootsOfUnity m ℂ) :
    Function.Bijective (restrict c a) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : c i = a
    · exact congrFun h ⟨i,hi⟩
    exact ((eigenspace_iff _ _ _).mp x.prop i hi).trans
        ((eigenspace_iff _ _ _).mp y.prop i hi).symm
  · intro f
    let x := fun i ↦ if h : c i = a then f ⟨i,h⟩ else (0:ℂ)
    have hx : x ∈ Module.End.eigenspace (diagonalMap c) a.val.val :=
      (eigenspace_iff _ _ _).mpr fun i h ↦ dif_neg h
    refine ⟨⟨x,hx⟩,?_⟩
    funext i
    exact dif_pos i.property

include hz in
theorem multiplicity (e : J ≃ α) (z : α → rootsOfUnity m K) (a : rootsOfUnity m K) :
    finrank ℂ (Module.End.eigenspace (diagonalMap (colours hz j ∘ z ∘ e))
      (colours hz j a).val.val) = blockSize z a := by
  rw [(LinearEquiv.ofBijective _ (restriction _ _)).finrank_eq,finrank_pi]
  let r : {i // (colours hz j ∘ z ∘ e) i = colours hz j a} ≃ {i // z i = a} :=
    e.subtypeEquiv (by intro i; simp)
  rw [Fintype.card_congr r,Fintype.card_subtype]
  rfl

end BUFM.Singular.Central.Fourier
end

end


-- EulerSmooth
section


/-! # The finite order, invariant equation and smoothness conditions -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
    {K : Type u} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ m) (j : K →+* ℂ)

open Fermat

def representation (c : J → rootsOfUnity m ℂ) : Root m J :=
  ⟨fun i ↦ (c i).val.val,fun i ↦ (mem_rootsOfUnity' _ _).mp (c i).prop⟩

omit [Fintype J] [NeZero m] in
theorem iterate (c : J → rootsOfUnity m ℂ) (n : ℕ) (v : J → ℂ) (i : J) :
    ((diagonalMap c ^ n) v) i = (c i).val.val ^ n * v i := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    change (c i).val.val * ((diagonalMap c ^ n) v) i = _
    rw [ih]

omit [Fintype J] [NeZero m] in
theorem order (c : J → rootsOfUnity m ℂ) : diagonalMap c ^ m = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [iterate,(mem_rootsOfUnity' _ _).mp (c i).prop,one_mul,Module.End.one_apply]

omit [NeZero m] in
theorem invariant (c : J → rootsOfUnity m ℂ) (x : J → ℂ) :
    (∑ i, (diagonalMap c x i)^m) = ∑ i, x i ^ m := by
  apply sum_congr rfl
  intro i _
  change ((c i).val.val * x i)^m = _
  rw [mul_pow,(mem_rootsOfUnity' _ _).mp (c i).prop,one_mul]

theorem smooth (x : J → ℂ) (hx : x ≠ 0) :
    ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨i,mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) (pow_ne_zero _ hi)⟩

/-- Chênevert, Proc. Amer. Math. Soc. 141 (2013), Corollary 2.5, for the odd
middle dimension of the complex Fermat hypersurface. -/
def Chenevert : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m →
    ∀ {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
    ∀ (B : (W → ℤ) ≃+ H (Fibre m J) (m-3)) (c : J → rootsOfUnity m ℂ),
      diagonalMap c ^ m = 1 →
      (∀ x, (∑ i, (diagonalMap c x i)^m) = ∑ i, x i ^ m) →
      (m:ℤ) * (matrix B (transform (representation c) (Equiv.refl _))).trace =
      (-1:ℤ)^(m-2) * ∑ a : rootsOfUnity m ℂ,
        (1-(m:ℤ)) ^ finrank ℂ (Module.End.eigenspace (diagonalMap c) a.val.val)

end BUFM.Singular.Central.Fourier
end

end


-- EulerRanks
section


/-! # The homology ranks under arbitrary relabelling -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
    {K : Type u} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ m) (j : K →+* ℂ)

open Fermat ProjectiveBetti
variable {α : Type u} [Fintype α] (e : J ≃ α)
    (B : (W → ℤ) ≃+ H (Fibre m J) (m-3)) (h : Chenevert.{u})

include hz in
theorem transport_diag (z : α → rootsOfUnity m K) :
    transform (representation (colours hz j ∘ z ∘ e)) (Equiv.refl _) =
      geometric j (z ∘ e) := by
  unfold geometric
  apply congrArg (fun a ↦ transform a (Equiv.refl J))
  apply Subtype.ext
  funext i
  exact eigenRoot_val j (z (e i))

include hz h in
theorem geometric_trace (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    Lefschetz (projectiveAction B j e) := by
  intro z
  have he : Fintype.card α = m := (Fintype.card_congr e).symm.trans hc
  have hd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have ht := h hm ho hc (fun x hx _ ↦ smooth x hx) B (colours hz j ∘ z ∘ e)
    (order _) (invariant _)
  rw [transport_diag,hd.neg_one_pow,neg_one_mul,←Equiv.sum_comp (colours hz j)] at ht
  simp only [multiplicity hz j e z] at ht
  rw [projectiveAction_apply]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℤ) ≠ 0)
  rw [total (anchor_primitive hz) he]
  exact ht

include hz h in
theorem homology_dimensions (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
    (E : Type u) [Field E] [CharZero E] (s : K →+* E) :
    dimensions (projectiveAction B j e) s :=
  dimensions_of_fixed s (anchor_primitive hz) _ ((Fintype.card_congr e).symm.trans hc)
    ho (geometric_trace hz j e B h hm ho hc)

end BUFM.Singular.Central.Fourier
end

end


-- BettiCoordinates
section



/-! # Betti coordinates at every finite precision -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {W : Type v} [Fintype W]
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints
namespace WithValues
open Matrix
local notation "coords" => Compass.Integral.red


variable (N : ℕ)

variable [NeZero N]

omit [Fintype W] [NeZero N] in
theorem coordinates_iff (x y : W → ℤ) :
    coords N x = coords N y ↔ ∃ w : W → ℤ, (N : ℤ) • w = x-y := by
  have e (i : W) : (coords N x i = coords N y i) ↔ (N : ℤ) ∣ (x-y) i := by
    change (x i : ZMod N) = y i ↔ (N : ℤ) ∣ x i - y i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  constructor
  · intro h
    choose w hw using fun i ↦ (e i).mp (congrFun h i)
    refine ⟨w,funext (fun i ↦ ?_)⟩
    exact (hw i).symm
  · rintro ⟨w,hw⟩
    exact funext fun i ↦ (e i).mpr ⟨w i,(congrFun hw i).symm⟩

variable (B : (W → ℤ) ≃+ H X n) (P : Poincare X n)

def integralFrame : (W → ℤ) ≃+ Integral.Coh X n := B.trans P.dual.symm

omit [Fintype W] in
theorem reduce_frame (x y : W → ℤ) :
    red N n (integralFrame B P x) = red N n (integralFrame B P y) ↔
      coords N x = coords N y := by
  rw [← sub_eq_zero,← map_sub,← map_sub,red_kernel N P.lower,coordinates_iff]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := (integralFrame B P).surjective w
    rw [← map_zsmul] at hw
    exact ⟨v,(integralFrame B P).injective hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨integralFrame B P w,by rw [← map_zsmul,hw]⟩

def liftVec (x : W → ZMod N) : W → ℤ := fun i ↦ (x i).val

omit [Fintype W] in
theorem red_lift (x : W → ZMod N) : coords N (liftVec N x) = x := by
  ext
  simp [Compass.Integral.red,liftVec,ZMod.natCast_zmod_val]

def marked (x : W → ZMod N) := red N n (integralFrame B P (liftVec N x))

omit [Fintype W] in
theorem marked_red (x : W → ℤ) :
    marked N B P (coords N x) = red N n (integralFrame B P x) :=
  (reduce_frame N B P _ _).mpr (red_lift _ _)

def marking (ho : Odd (n+1)) : (W → ZMod N) ≃ Coh (ZMod N) X n where
  toFun := marked N B P
  invFun a := coords N ((integralFrame B P).symm
    ((red_onto N P.lower (P.lattice ho).free a).choose))
  left_inv x := by
    let u := (red_onto N P.lower (P.lattice ho).free (marked N B P x))
    refine Eq.trans ?_ (red_lift N x)
    rw [← reduce_frame N B P,AddEquiv.apply_symm_apply]
    exact u.choose_spec
  right_inv a := by
    rw [marked_red,AddEquiv.apply_symm_apply]
    exact (red_onto N P.lower (P.lattice ho).free a).choose_spec

end WithValues
end BUFM.Singular.Integral
end

end


-- FiniteCup
section


/-! # The Alexander–Whitney product at finite precision -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

namespace WithValues
open FreeAbelianGroup
variable {p q r N : ℕ}



def aw (h : p+q=r) (a : Chain X p →+ ZMod N) (b : Chain X q →+ ZMod N) :
    Chain X r →+ ZMod N :=
  FreeAbelianGroup.lift fun s ↦ a (of (s.comp (front h))) * b (of (s.comp (back h)))

theorem aw_of (h : p+q=r) (a : Chain X p →+ ZMod N) (b : Chain X q →+ ZMod N)
    (s : C(Simplex r,X)) :
    aw h a b (of s) = a (of (s.comp (front h))) * b (of (s.comp (back h))) :=
  FreeAbelianGroup.lift.of _ _

/-- The first cochain can be lifted without imposing a condition on its coboundary. -/
theorem cochain_lift (a : Chain X p →+ ZMod N) :
    ∃ b : Chain X p →+ ℤ, (modN N).comp b = a := by
  have e (s : C(Simplex p,X)) : ∃ k : ℤ, modN N k = a (of s) :=
    ZMod.intCast_surjective _
  choose f hf using e
  refine ⟨FreeAbelianGroup.lift f,?_⟩
  apply FreeAbelianGroup.lift.ext
  intro s
  rw [AddMonoidHom.comp_apply,FreeAbelianGroup.lift.of,hf]

theorem aw_cap (h : p+q=r) (a : Chain X p →+ ℤ) (b : Chain X q →+ ZMod N) :
    aw h ((modN N).comp a) b = b.comp (capChain h a) := by
  apply FreeAbelianGroup.lift.ext
  intro s
  rw [aw_of,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,cap_of,map_zsmul,zsmul_eq_mul]
  rfl

theorem leibniz (h : p+q=r) (a : Chain X p →+ ZMod N) (b : Chain X q →+ ZMod N)
    (c : Chain X (r+1)) :
    aw h a b (boundary r c) =
      aw (firstStep h) (a.comp (boundary p)) b c +
      sign p • aw (lastStep h) a (b.comp (boundary q)) c := by
  obtain ⟨x,rfl⟩ := cochain_lift a
  rw [aw_cap,AddMonoidHom.comp_apply,cap_boundary,map_add,map_zsmul,aw_cap (lastStep h)]
  rw [show ((modN N).comp x).comp (boundary p) =
    (modN N).comp (x.comp (boundary p)) from rfl,aw_cap]
  rfl

theorem aw_zero_left (h : p+q=r) (b : Chain X q →+ ZMod N) :
    aw h 0 b = 0 := by
  apply FreeAbelianGroup.lift.ext
  intro s
  rw [aw_of,AddMonoidHom.zero_apply,zero_mul,AddMonoidHom.zero_apply]

theorem aw_zero_right (h : p+q=r) (a : Chain X p →+ ZMod N) :
    aw h a 0 = 0 := by
  apply FreeAbelianGroup.lift.ext
  intro s
  rw [aw_of,AddMonoidHom.zero_apply,mul_zero,AddMonoidHom.zero_apply]

theorem closed_vanishes (a : closed (ZMod N) X p) : a.val.comp (boundary (p+1)) = 0 :=
  AddMonoidHom.ext fun c ↦ a.prop c

def cup (h : p+1+(q+1)=r+1) (a : closed (ZMod N) X p) (b : closed (ZMod N) X q) :
    closed (ZMod N) X r :=
  ⟨aw h a.val b.val,fun c ↦ by
    rw [leibniz,closed_vanishes,closed_vanishes,aw_zero_left,aw_zero_right,
      AddMonoidHom.zero_apply,smul_zero,zero_add]⟩

end WithValues
end BUFM.Singular.Integral
end

end


-- CupEvaluation
section


/-! # Evaluation of cup products on integral cycles at finite precision -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

namespace WithValues
open FreeAbelianGroup
variable {p q r N : ℕ}



theorem aw_sub_left (h : p+q=r) (a c : Chain X p →+ ZMod N) (b : Chain X q →+ ZMod N) :
    aw h (a - c) b = aw h a b - aw h c b := by
  apply FreeAbelianGroup.lift.ext
  intro s
  simp only [aw_of,AddMonoidHom.sub_apply,sub_mul]

theorem aw_sub_right (h : p+q=r) (a : Chain X p →+ ZMod N) (b d : Chain X q →+ ZMod N) :
    aw h a (b - d) = aw h a b - aw h a d := by
  apply FreeAbelianGroup.lift.ext
  intro s
  simp only [aw_of,AddMonoidHom.sub_apply,mul_sub]

theorem aw_left (h : p+1+(q+1)=r+1) (z : cycles X r)
    {a c : closed (ZMod N) X p} (b : closed (ZMod N) X q) (e : cls p a = cls p c) :
    aw h a.val b.val z.val = aw h c.val b.val z.val := by
  rw [← sub_eq_zero,← map_sub] at e
  obtain ⟨l,hl⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  have hd : l.comp (boundary p) = a.val - c.val := congrArg Subtype.val hl
  have hh := leibniz (show p+(q+1)=r by omega) l b.val z.val
  rw [show boundary r z.val = 0 from z.prop,map_zero,closed_vanishes,
    aw_zero_right,AddMonoidHom.zero_apply,smul_zero,add_zero,hd,aw_sub_left,
    AddMonoidHom.sub_apply] at hh
  exact sub_eq_zero.mp hh.symm

theorem aw_right (h : p+1+(q+1)=r+1) (z : cycles X r)
    (a : closed (ZMod N) X p) {b d : closed (ZMod N) X q} (e : cls q b = cls q d) :
    aw h a.val b.val z.val = aw h a.val d.val z.val := by
  rw [← sub_eq_zero,← map_sub] at e
  obtain ⟨l,hl⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  have hd : l.comp (boundary q) = b.val - d.val := congrArg Subtype.val hl
  have hh := leibniz (show p+1+q=r by omega) a.val l z.val
  rw [show boundary r z.val = 0 from z.prop,map_zero,closed_vanishes,aw_zero_left,
    AddMonoidHom.zero_apply,zero_add,hd,aw_sub_right,AddMonoidHom.sub_apply] at hh
  have e' := congrArg (fun v ↦ sign (p+1) • v) hh
  simp only [smul_zero,smul_smul,sign_sq,one_smul] at e'
  exact sub_eq_zero.mp e'.symm

theorem cup_eq (h : p+1+(q+1)=r+1) (z : H X r)
    {a c : closed (ZMod N) X p} {b d : closed (ZMod N) X q}
    (e : cls p a = cls p c) (f : cls q b = cls q d) :
    evaluateOne (cup h a b) z = evaluateOne (cup h c d) z := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X r) z
  exact (aw_left h w b e).trans (aw_right h w c f)

def representative (a : Coh (ZMod N) X p) : closed (ZMod N) X p :=
  (QuotientAddGroup.mk'_surjective (coboundary (X:=X) (R:=ZMod N) p).range a).choose

theorem representative_class (a : Coh (ZMod N) X p) :
    cls p (representative a) = a :=
  (QuotientAddGroup.mk'_surjective (coboundary (X:=X) (R:=ZMod N) p).range a).choose_spec

def cupEval (h : p+1+(q+1)=r+1) (z : H X r)
    (a : Coh (ZMod N) X p) (b : Coh (ZMod N) X q) : ZMod N :=
  evaluateOne (cup h (representative a) (representative b)) z

theorem cupEval_classes (h : p+1+(q+1)=r+1) (z : H X r)
    (a : closed (ZMod N) X p) (b : closed (ZMod N) X q) :
    cupEval h z (cls p a) (cls q b) = evaluateOne (cup h a b) z :=
  cup_eq h z (representative_class _) (representative_class _)

theorem cupEval_red (h : p+1+(q+1)=r+1) (z : H X r)
    (a : Integral.Coh X p) (b : Integral.Coh X q) :
    cupEval h z (red N p a) (red N q b) =
      (Integral.kronecker q b (cap h z a) : ZMod N) := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (Integral.coboundary (X:=X) p).range a
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (Integral.coboundary (X:=X) q).range b
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X r) z
  change cupEval h (cl r w) (cls p (ofIntegral (modN N) u)) (cls q (ofIntegral (modN N) v)) = _
  rw [cupEval_classes]
  change aw h ((modN N).comp u.val) ((modN N).comp v.val) w.val = _
  rw [aw_cap]
  rfl

end WithValues
end BUFM.Singular.Integral
end

end


-- CohomologyMatrices
section


/-! # Compatibility of the marked pairing and the pullback maps -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {W : Type v} [Fintype W]
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints
namespace WithValues
open Matrix
local notation "coords" => Compass.Integral.red


variable (N : ℕ)

variable [NeZero N] [DecidableEq W] (B : (W → ℤ) ≃+ H X n) (P : Poincare X n)
    (ho : Odd (n+1))

omit [Fintype W] [DecidableEq W] in
theorem marking_red (x : W → ℤ) :
    marking N B P ho (coords N x) = red N n (integralFrame B P x) :=
  marked_red N B P x

/-- In cap coordinates the first matrix argument is evaluated on the second cycle. -/
theorem cup_gram (x y : W → ZMod N) :
    cupEval (degree n) P.fundamental (marking N B P ho y) (marking N B P ho x) =
    x ⬝ᵥ ((Int.castRingHom (ZMod N)).mapMatrix
      ((P.lattice ho).intersection.gram B) *ᵥ y) := by
  obtain ⟨u,rfl⟩ := Compass.Integral.red_onto x
  obtain ⟨v,rfl⟩ := Compass.Integral.red_onto y
  rw [marking_red,marking_red,cupEval_red,← Compass.Integral.red_matrix]
  change (Integral.kronecker n (P.dual.symm (B u)) (P.dual (P.dual.symm (B v))) : ZMod N) = _
  rw [P.dual.apply_symm_apply]
  have h := (P.lattice ho).intersection.gram_pair B u v
  rw [Matrix.toBilin'_apply'] at h
  change (((P.lattice ho).intersection.pair (B u) (B v) : ℤ) : ZMod N) = _
  rw [← h]
  simp [dotProduct,Compass.Integral.red]

/-- Pullback without an orientability assumption on f. -/
def cohomologyMatrix (f : C(X,X)) : Matrix W W ℤ :=
  LinearMap.toMatrix'
    (((integralFrame B P).symm.toAddMonoidHom.comp
      ((Integral.pullCoh n f).comp (integralFrame B P).toAddMonoidHom)).toIntLinearMap)

theorem matrix_on_basis (f : C(X,X)) (x : W → ℤ) :
    Integral.pullCoh n f (integralFrame B P x) =
    integralFrame B P (cohomologyMatrix B P f *ᵥ x) := by
  rw [cohomologyMatrix,← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact ((integralFrame B P).apply_symm_apply _).symm

theorem pull_marking (f : C(X,X)) (v : W → ZMod N) :
    pullCoh n f (marking N B P ho v) =
    marking N B P ho ((Int.castRingHom (ZMod N)).mapMatrix (cohomologyMatrix B P f) *ᵥ v) := by
  obtain ⟨x,rfl⟩ := Compass.Integral.red_onto v
  rw [marking_red,← Compass.Integral.red_matrix,marking_red,red,pull_change,matrix_on_basis]

end WithValues
end BUFM.Singular.Integral
end

end


-- FiniteDualitySheet
section



/-! Integral Poincaré duality identifies the reduced homology sheet
with the finite coefficient cohomology of the central fibre. -/
noncomputable section
namespace BUFM.Singular.LocalSystem
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w w'

variable {X : Type u} [TopologicalSpace X] {n : ℕ}
    (N : ℕ) [NeZero N] (P : Poincare X n)

theorem dual_red_iff (x y : Sheet X n) :
    red N n (P.dual.symm x.val) = red N n (P.dual.symm y.val) ↔
      reduce N x = reduce N y := by
  rw [← sub_eq_zero,← map_sub,← map_sub,red_kernel N P.lower,reduce_iff]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := P.dual.symm.surjective w
    rw [← map_zsmul] at hw
    exact ⟨v,P.dual.symm.injective hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨P.dual.symm w,by rw [← map_zsmul,hw]⟩

def dualRed (v : ModSheet N X n) : WithValues.Coh (ZMod N) X n :=
  Quotient.lift (fun x ↦ red N n (P.dual.symm x)) (by
    intro x y h
    exact (dual_red_iff N P ⟨x⟩ ⟨y⟩).mpr ((reduce_iff N _ _).mpr h)) v.val

theorem dualRed_reduce (x : Sheet X n) :
    dualRed N P (reduce N x) = red N n (P.dual.symm x.val) := rfl

theorem dualRed_bijective (ho : Odd (n+1)) : Function.Bijective (dualRed N P) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := reduce_surjective N x
    obtain ⟨b,rfl⟩ := reduce_surjective N y
    exact (dual_red_iff N P a b).mp h
  · intro v
    obtain ⟨x,hx⟩ := red_onto N P.lower (P.lattice ho).free v
    refine ⟨reduce N ⟨P.dual x⟩,?_⟩
    rw [dualRed_reduce]
    exact (congrArg _ (P.dual.symm_apply_apply x)).trans hx

def dualSheet (ho : Odd (n+1)) : ModSheet N X n ≃ WithValues.Coh (ZMod N) X n :=
  Equiv.ofBijective _ (dualRed_bijective N P ho)

theorem dualSheet_central (ho : Odd (n+1)) {W : Type v} [Fintype W]
    (B : (W → ℤ) ≃+ H X n) (v : W → ℤ) :
    (dualSheet N P ho).symm (red N n (integralFrame B P v)) = reduce N ⟨B v⟩ := by
  apply (dualSheet N P ho).injective
  rw [Equiv.apply_symm_apply]
  exact (dualRed_reduce N P ⟨B v⟩).symm

include P in
theorem finite_modSheet (ho : Odd (n+1)) {W : Type v} [Fintype W]
    (B : (W → ℤ) ≃+ H X n) : Finite (ModSheet N X n) :=
  Finite.of_equiv (W → ZMod N) ((marking N B P ho).trans (dualSheet N P ho).symm)

include P in
theorem finite_sheets (ho : Odd (n+1)) {W : Type v} [Fintype W]
    (B : (W → ℤ) ≃+ H X n) {S : Type w} {E : Type w'} [TopologicalSpace S] [TopologicalSpace E]
    {p : E → S} [LocPathConnectedSpace S] (D : Atlas p X) (s : S) :
    Finite (Over (D.modπ N n) s) := by
  letI := finite_modSheet N P ho B
  exact Finite.of_equiv _ (D.modLabel N n s)

end BUFM.Singular.LocalSystem
end

end
