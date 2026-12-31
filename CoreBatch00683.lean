import OpenFamily
import CutPassages
import CoreBatch00660
import CoreBatch00650
import CoreBatch00667
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import CoreBatch00619


-- OpenCircuit
section




/-! # Restricting the disk motion to the smooth pencil and reading off a based trip -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
open Set
open Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {A : Pieces d}
open LocalSystem BUFM.Dwork.DualPair.Integral.NodalOrbit
namespace Collar
variable {m : ℕ} {J : Type*} [Fintype J] {S : Set ℂ} {D : Charts E A n}
    {δ : C(↥disc,ℂ)} {α : C(↥unitInterval,S)} {b a : S}
local notation "pS" => Pencil.parameter (Subtype.val : S → ℂ) m J
variable {f : C(X,Over (Pencil.parameter (Subtype.val : S → ℂ) m J) a)} [Finite I]

def inFamily (S : Set ℂ) (m : ℕ) (J : Type*) [Fintype J] {a : S}
    (f : C(X,Over (Pencil.parameter (Subtype.val : S → ℂ) m J) a)) :
    C(X,Pencil.Variety id m J) :=
  ⟨fun x ↦ Pencil.extend S m J (f x).val,Pencil.continuous_extend.comp f.continuous.subtype_val⟩

variable (C : Collar (Pencil.parameter id m J) D δ (inFamily S m J f))
    (ho : IsOpen S) (ha : ∀ s, (α s).val = δ (circlePoint s))

def regularLift (C : Collar (Pencil.parameter id m J) D δ (inFamily S m J f))
    (ho : IsOpen S) (ha : ∀ s, (α s).val = δ (circlePoint s)) :
    C(↥unitInterval × X,Pencil.subfamily S m J) := by
  have g : ∀ z : ↥unitInterval × X, Pencil.parameter id m J (C.lift z) ∈ S := by
    rintro ⟨s,x⟩
    rw [C.lift_over,←ha s]
    exact (α s).prop
  exact ⟨fun z ↦ Pencil.shrink (S:=S) ⟨C.lift z,g z⟩,
    (Pencil.shrink_continuous ho).comp (C.lift.continuous.subtype_mk g)⟩

theorem projects (s : ↥unitInterval) (x : X) : pS (C.regularLift ho ha (s,x)) = α s := by
  apply Subtype.ext
  exact (Pencil.parameter_shrink _).trans ((C.lift_over s x).trans (ha s).symm)

theorem agree (s : ↥unitInterval) (x y : X) (e : C.lift (s,x) = inFamily S m J f y) :
    C.regularLift ho ha (s,x) = (f y).val := by
  have h : Pencil.parameter id m J (Pencil.extend S m J (f y).val) ∈ S := by
    rw [show Pencil.extend S m J (f y).val = C.lift (s,x) from e.symm,C.lift_over,←ha]
    exact (α s).prop
  refine Eq.trans ?_ (Pencil.shrink_extend (f y).val h)
  exact congrArg Pencil.shrink (Subtype.ext e)

def trip {U V L R : Set S} {θ : X ≃ₜ Over pS b}
    (C : Collar (Pencil.parameter id m J) D δ (inFamily S m J f))
    (ho : IsOpen S) (ha : ∀ s, (α s).val = δ (circlePoint s))
    (a₀ : α 0 = a) (u : Passage pS U (locate θ) f)
    (i k : ↥unitInterval) (e : i ≤ k) (hl : α i ∈ L) (hr : α k ∈ R)
    (h₁ : ∀ s ∈ Icc 0 i, α s ∈ U) (h₂ : ∀ s ∈ Icc i k, α s ∈ V)
    (h₃ : ∀ s ∈ Icc k 1, α s ∈ U) :
    Trip pS θ U V L R ⟨A.assemble D.localTurn D.locks,(A.assemble _ D.locks).continuous⟩ := by
  have h : α 1 = α 0 := Subtype.ext (by rw [ha,ha,circle_closed])
  exact Passage.circuit α _ (C.projects ho ha) i k e u a₀ (h.trans a₀)
    (fun x ↦ C.agree ho ha _ _ _ (C.lift_start x))
    (fun x ↦ C.agree ho ha _ _ _ (C.lift_end x)) hl hr h₁ h₂ h₃

end Collar

end BUFM.Singular
end
end


-- MorseBall
section



/-! # The reference slice of a single embedded quadratic block -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}

def atOne {R : ℝ} (f : C(Block E R,Y)) (h : ∀ z, p (f z) = δ (pointAt z))
    (z : Fibre E R) : Over p (δ (circlePoint 0)) :=
  ⟨f (unitVector z),show p _ = δ (circlePoint 0) by rw [h,unit_over]⟩

structure MorseBall (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → ℂ) (δ : C(↥disc,ℂ)) where
  radius : ℝ
  pos : 0 < radius
  chart : C(Block E radius,Y)
  over : ∀ z, p (chart z) = δ (pointAt z)
  closed : IsClosedEmbedding (atOne chart over)
  openPart : ∀ z, atOne chart over z ∈ interior (range (atOne chart over)) ↔
    ‖z.val.2‖ < radius

namespace MorseBall
variable (M : MorseBall E p δ) (ρ : X ≃ₜ Over p (δ (circlePoint 0)))

def site := atOne M.chart M.over
def region := ρ ⁻¹' (range M.site)

theorem closed_region : IsClosed (M.region ρ) := M.closed.isClosed_range.preimage ρ.continuous

def toRegion : Fibre E M.radius ≃ₜ M.region ρ :=
  M.closed.isEmbedding.toHomeomorph.trans
    (ρ.subtype (p:=fun x ↦ x ∈ M.region ρ) (q:=fun y ↦ y ∈ range M.site) (fun _ ↦ Iff.rfl)).symm

theorem at_site (z : Fibre E M.radius) : ρ (M.toRegion ρ z).val = M.site z :=
  ρ.apply_symm_apply _

theorem inside (z : Fibre E M.radius) :
    (M.toRegion ρ z).val ∈ interior (M.region ρ) ↔ ‖z.val.2‖ < M.radius := by
  have h : ∀ x : X, x ∈ interior (M.region ρ) ↔ ρ x ∈ interior (range M.site) := by
    intro x
    change x ∈ interior (ρ ⁻¹' range M.site) ↔ _
    rw [←ρ.preimage_interior]
    rfl
  rw [h,at_site]
  exact M.openPart z

def normal (H : HemisphereIn E n) : NormalChart E (M.region ρ) n where
  radius := M.radius
  pos := M.pos
  chart := M.toRegion ρ
  edge z e := fun h ↦ ((M.inside ρ z).mp h).ne e
  sign := -1
  unit := by norm_num
  pole := H.1
  patch := H.2

theorem edge (x : M.region ρ) (h : x.val ∉ interior (M.region ρ)) :
    ‖((M.toRegion ρ).symm x).val.2‖ = M.radius := by
  refine le_antisymm ((M.toRegion ρ).symm x).prop.2.2 (le_of_not_gt fun e ↦ h ?_)
  have u := (M.inside ρ _).mpr e
  rw [Homeomorph.apply_symm_apply] at u
  exact u

end MorseBall


end BUFM.Singular
end
end


-- TranslatedBall
section


/-! # Closed translates and the exterior in the reference fibre -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
namespace MorseBall
variable (M : MorseBall E p δ) (ρ : X ≃ₜ Over p (δ (circlePoint 0)))

def apart (g : I → C(Y,Y)) :=
  ∀ i j, i ≠ j → ∀ z z', g i (M.site z).val ≠ g j (M.site z').val

def exterior (g : I → C(Y,Y)) : Set Y :=
  {y | p y = δ (circlePoint 0) ∧ ∀ i (z : Fibre E M.radius), ‖z.val.2‖ < M.radius → y ≠ g i (M.site z).val}

variable {ρ} {g : I → C(Y,Y)}
    (e : ∀ i x, g i (ρ x).val = (ρ (d i x)).val) (sep : M.apart g)

include e in
theorem conjugate (i : I) (z : Fibre E M.radius) :
    g i (M.site z).val = (ρ (d i (M.toRegion ρ z).val)).val := by
  rw [←e,M.at_site]

include e sep in
theorem disjoint (i j : I) (h : i ≠ j) :
    Disjoint (d i '' M.region ρ) (d j '' M.region ρ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,u,rfl⟩ ⟨y,v,hy⟩
  obtain ⟨z,hz⟩ := u
  obtain ⟨w,hw⟩ := v
  exact sep i j h z w (by rw [hz,hw,e,e,hy])

def pieces (e : ∀ i x, g i (ρ x).val = (ρ (d i x)).val) (sep : M.apart g) : Pieces d :=
  ⟨M.region ρ,M.closed_region ρ,M.disjoint e sep⟩

def charts (e : ∀ i x, g i (ρ x).val = (ρ (d i x)).val) (sep : M.apart g)
    (H : HemisphereIn E n) : Charts E (M.pieces e sep) n :=
  ⟨M.normal ρ H,M.edge ρ,rfl⟩

theorem avoids (x : (M.pieces e sep).rest) : (ρ x.val).val ∈ M.exterior g := by
  refine ⟨(ρ x.val).prop,?_⟩
  intro i z hz u
  rw [M.conjugate e] at u
  have t := ρ.injective (Subtype.ext u)
  apply x.prop i
  rw [Pieces.region,←(d i).image_interior]
  exact ⟨_,(M.inside ρ z).mpr hz,t.symm⟩

def remaining (M : MorseBall E p δ) (e : ∀ i x, g i (ρ x).val = (ρ (d i x)).val)
    (sep : M.apart g) : C((M.pieces e sep).rest, M.exterior g) :=
  ⟨fun x ↦ ⟨(ρ x.val).val,M.avoids e sep x⟩,
    (ρ.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _⟩

end MorseBall


end BUFM.Singular
end
end


-- WideChart
section



/-! # A quadratic chart enlarged beyond the cutting sphere -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}

def chamber (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) :=
  {z : E × E | size z < 3 * cutoff R}

theorem chamber_open : IsOpen (chamber E R) := isOpen_lt size_cont continuous_const

structure Wide (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → ℂ) (ε R : ℝ) where
  base : 0 < ε
  radius : 0 < R
  f : E × E → Y
  inj : InjOn f (chamber E R)
  continuous : ContinuousOn f (chamber E R)
  opened : ∀ U, IsOpen U → U ⊆ chamber E R → IsOpen (f '' U)
  over : ∀ z ∈ chamber E R, p (f z) = 1 - (ε : ℂ) * quad z

namespace Wide
variable (W : Wide E p ε R)

theorem fits {z : E × E} (hs : size z ≤ cutoff R) : z ∈ chamber E R :=
  hs.trans_lt (by linarith [cutoff_pos R])

theorem fits_twice {z : E × E} (hs : size z ≤ 2 * cutoff R) : z ∈ chamber E R :=
  hs.trans_lt (by linarith [cutoff_pos R])

def block : C(Block E R,Y) where
  toFun z := W.f z.val
  continuous_toFun := W.continuous.comp_continuous continuous_subtype_val
    (fun z ↦ fits z.prop.1)

theorem block_over (z : Block E R) : p (W.block z) = diskAtOne ε (pointAt z) :=
  W.over z.val (fits z.prop.1)

def place := atOne W.block W.block_over

theorem place_val (z : Fibre E R) : (W.place z).val = W.f z.val := rfl

theorem is_closed [FiniteDimensional ℝ E] [T2Space Y] : IsClosedEmbedding W.place := by
  letI : CompactSpace (Fibre E R) := fibre_compact
  have hc : Continuous W.place :=
    (W.continuous.comp_continuous continuous_subtype_val
      (fun z ↦ fits (fibre_size z))).subtype_mk _
  exact hc.isClosedEmbedding (fun z u e ↦ Subtype.ext
    (W.inj (fits (fibre_size z)) (fits (fibre_size u)) (congrArg Subtype.val e)))

theorem reference {z : E × E} (hz : z ∈ chamber E R) :
    p (W.f z) = diskAtOne ε (circlePoint 0) ↔ quad z = 1 := by
  rw [W.over z hz,disk_base,sub_right_inj]
  have hn : (ε:ℂ) ≠ 0 := by exact_mod_cast W.base.ne'
  rw [mul_eq_left₀ hn]

theorem inside (z : Fibre E R) (h : ‖z.val.2‖ < R) :
    W.place z ∈ interior (range W.place) := by
  let U := {u : E × E | size u < cutoff R}
  have ho : IsOpen U := isOpen_lt size_cont continuous_const
  have hU : U ⊆ chamber E R := fun u hu ↦ fits (le_of_lt hu)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (((W.opened U ho hU).preimage continuous_subtype_val).mem_nhds
    (x:=W.place z) ⟨_,(fibre_inside z).mpr h,rfl⟩) ?_
  rintro y ⟨u,hu,e⟩
  have q := (W.reference (hU hu)).mp (e.symm ▸ (show p y.val = _ from y.prop))
  obtain ⟨x,rfl⟩ := as_fibre W.radius q (le_of_lt hu)
  exact ⟨x,Subtype.ext e⟩


end Wide
end BUFM.Singular
end

end


-- OneBallProduct
section


/-! # Gluing the translated copies of one Morse chart to the exterior -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}

namespace MorseBall
variable (M : MorseBall E p δ)

/-- Relative trivialization of the exterior over the full disk, in the
coordinates of the quadratic boundary. No action on the base fibre occurs. -/
structure Product (M : MorseBall E p δ) (g : I → C(Y,Y)) where
  extend : C((↥disc) × M.exterior g,Y)
  over : ∀ w x, p (extend (w,x)) = δ w
  initial : ∀ x, extend (circlePoint 0,x) = x.val
  face : ∀ i (w : ↥disc) (z : Fibre E M.radius) (hz : ‖z.val.2‖ = M.radius)
      (x : M.exterior g), x.val = g i (M.site z).val →
      extend (w,x) = g i (M.chart (faceAt M.pos w z hz))

variable {g : I → C(Y,Y)} {ρ : X ≃ₜ Over p (δ (circlePoint 0))}
    (e : ∀ i x, g i (ρ x).val = (ρ (d i x)).val) (sep : M.apart g)

def pointMap (ρ : X ≃ₜ Over p (δ (circlePoint 0))) : C(X,Y) :=
  ⟨fun x ↦ (ρ x).val,ρ.continuous.subtype_val⟩

def collar (M : MorseBall E p δ) (e : ∀ i x, g i (ρ x).val = (ρ (d i x)).val)
    (over : ∀ i y, p (g i y) = p y) (sep : M.apart g)
    (H : HemisphereIn E n) (B : M.Product g) :
    Collar p (M.charts e sep H) δ (pointMap ρ) where
  chart i := (g i).comp M.chart
  over i z := (over _ _).trans (M.over z)
  reference := M.conjugate e
  outside := ⟨fun z ↦ B.extend (z.1,M.remaining e sep z.2),
    B.extend.continuous.comp (continuous_fst.prodMk ((M.remaining e sep).continuous.comp continuous_snd))⟩
  base w x := B.over _ _
  initial x := B.initial _
  overlap i w x hx hb := by
    let z := (M.toRegion ρ).symm x
    have u : (M.remaining e sep ⟨d i x.val,hx⟩).val = g i (M.site z).val := by
      rw [M.conjugate e,show M.toRegion ρ z = x from (M.toRegion ρ).apply_symm_apply _]
      rfl
    exact (B.face i w z (M.edge ρ x hb) _ u).symm

theorem region_invariant (a : X ≃ₜ X) (f : C(Y,Y))
    (ha : ∀ x, f (ρ x).val = (ρ (a x)).val)
    (hf : ∀ y : Over p (δ (circlePoint 0)), y ∈ range M.site ↔
      f y.val ∈ range (fun z ↦ (M.site z).val)) (x : X) :
    x ∈ M.region ρ ↔ a x ∈ M.region ρ := by
  change ρ x ∈ range M.site ↔ ρ (a x) ∈ range M.site
  rw [hf,ha]
  exact ⟨fun ⟨z,hz⟩ ↦ ⟨z,Subtype.ext hz⟩,fun ⟨z,hz⟩ ↦ ⟨z,congrArg Subtype.val hz⟩⟩

end MorseBall


end BUFM.Singular
end
end


-- WideInterior
section


/-! # The interior and boundary of the reference slice -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}

namespace Wide
variable (W : Wide E p ε R)

theorem interior_iff (z : Fibre E R) :
    W.place z ∈ interior (range W.place) ↔ ‖z.val.2‖ < R := by
  refine ⟨fun h ↦ ?_,W.inside z⟩
  by_contra! he
  have hz := le_antisymm z.prop.2.2 he
  obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp (isOpen_interior (s:=range W.place))
  rw [← e] at h
  have hc := fits (fibre_size z)
  have hv : W.f z.val ∈ V := h
  have ht : Tendsto (radial z) (𝓝[>] (1:ℝ)) (𝓝 z.val) := by
    simpa only [radial_at] using
      ((radial_cont z).continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1))
  have h₁ := ht.eventually (chamber_open.eventually_mem hc)
  have h₂ := ((W.continuous.continuousAt (chamber_open.mem_nhds hc)).tendsto.comp ht).eventually
    (hV.eventually_mem hv)
  obtain ⟨r,hr,hu,hf⟩ := ((radial_outward W.radius z hz).and (h₁.and h₂)).exists
  let y : Over p (diskAtOne ε (circlePoint 0)) :=
    ⟨W.f (radial z r),(W.reference hu).mpr (radial_quad z r)⟩
  have hi : y ∈ interior (range W.place) := by rw [← e];exact hf
  obtain ⟨u,hx⟩ := interior_subset hi
  have h' : u.val = radial z r := W.inj (fits (fibre_size u)) hu (congrArg Subtype.val hx)
  exact (not_le_of_gt hr) (h' ▸ fibre_size u)

def ball [FiniteDimensional ℝ E] [T2Space Y] : MorseBall E p (diskAtOne ε) where
  radius := R
  pos := W.radius
  chart := W.block
  over := W.block_over
  closed := W.is_closed
  openPart := W.interior_iff


end Wide
end BUFM.Singular
end

end


-- TranslatedAnnuli
section




/-! # Disjoint translates of the enlarged quadratic chart -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}

structure Blocks (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → ℂ) (g : I → C(Y,Y)) (ε R : ℝ) where
  chart : Wide E p ε R
  open_map : ∀ i, IsOpenMap (g i)
  same : ∀ i y, p (g i y) = p y
  unique : ∀ i j u v, u ∈ chamber E R → v ∈ chamber E R →
    g i (chart.f u) = g j (chart.f v) → i = j ∧ u = v

namespace Blocks
variable {g : I → C(Y,Y)} (A : Blocks E p g ε R)

def copy (i : I) : Wide E p ε R where
  base := A.chart.base
  radius := A.chart.radius
  f z := g i (A.chart.f z)
  inj _ hz _ hu e := (A.unique i i _ _ hz hu e).2
  continuous := (g i).continuous.comp_continuousOn A.chart.continuous
  opened U ho hj := by
    simpa only [image_image,Function.comp_def] using A.open_map i _ (A.chart.opened _ ho hj)
  over z hz := (A.same i _).trans (A.chart.over z hz)

def holes : Set Y := ⋃ i, (A.copy i).f '' {z | size z < cutoff R}

theorem holes_open : IsOpen A.holes :=
  isOpen_iUnion (fun i ↦ (A.copy i).opened _ (isOpen_lt size_cont continuous_const)
    (fun _ hz ↦ Wide.fits (le_of_lt hz)))

theorem away (i : I) {z : E × E} (hz : z ∈ chamber E R) (h : cutoff R ≤ size z) :
    (A.copy i).f z ∉ A.holes := by
  intro ha
  obtain ⟨j,u,hu,e⟩ := mem_iUnion.mp ha
  have he := (A.unique j i _ _ (Wide.fits (le_of_lt hu)) hz e).2
  exact (not_lt_of_ge h) (he ▸ (show size u < cutoff R from hu))

variable [FiniteDimensional ℝ E] [T2Space Y]

theorem apart : A.chart.ball.apart g := by
  intro i j h z t e
  exact h (A.unique i j z.val t.val (Wide.fits (fibre_size z))
    (Wide.fits (fibre_size t)) e).1

theorem remains (x : A.chart.ball.exterior g) : x.val ∉ A.holes := by
  intro h
  obtain ⟨i,u,hu,e⟩ := mem_iUnion.mp h
  have q := ((A.copy i).reference (Wide.fits (le_of_lt hu))).mp
    ((congrArg p e).trans x.prop.1)
  obtain ⟨z,rfl⟩ := as_fibre A.chart.radius q (le_of_lt hu)
  exact x.prop.2 i z ((fibre_inside z).mp hu) e.symm

end Blocks
end BUFM.Singular
end

end


-- QuadraticPatch
section


/-! # Local quadratic normal form and the choice of radial scale -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}

structure QuadraticPatch (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → ℂ) where
  f : E × E → Y
  U : Set (E × E)
  domain : IsOpen U
  origin : (0:E × E) ∈ U
  inj : InjOn f U
  cont : ContinuousOn f U
  opened : ∀ V, IsOpen V → V ⊆ U → IsOpen (f '' V)
  over : ∀ z ∈ U, p (f z) = 1 - quad z

namespace QuadraticPatch
variable (P : QuadraticPatch E p) {b : ℝ}

structure Scale (b ε : ℝ) where
  a : ℝ
  R : ℝ
  positive : 0 < a
  radius : 0 < R
  square : a ^ 2 = ε
  bound : ε * cutoff R = b

def Scale.choose (h : 0 < ε) (hb : ε < b) : Scale b ε where
  a := Real.sqrt ε
  R := Real.sqrt ((b/ε - 1)/2)
  positive := Real.sqrt_pos.mpr h
  radius := Real.sqrt_pos.mpr (half_pos (sub_pos.mpr ((one_lt_div h).mpr hb)))
  square := Real.sq_sqrt h.le
  bound := by
    have hv := half_pos (sub_pos.mpr ((one_lt_div h).mpr hb))
    rw [cutoff,Real.sq_sqrt hv.le,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel,
      mul_div_cancel₀ _ h.ne']

namespace Scale
variable (s : Scale b ε)

include s in
theorem pos : 0 < ε := s.square ▸ sq_pos_of_pos s.positive

theorem room {z : E × E} (hz : z ∈ chamber E s.R) :
    size (s.a • z) < 3 * b := by
  rw [size_smul,s.square,← s.bound,mul_left_comm (3:ℝ)]
  exact mul_lt_mul_of_pos_left hz s.pos

theorem cut (z : E × E) : size (s.a • z) < b ↔ size z < cutoff s.R := by
  rw [size_smul,s.square]
  conv_lhs => rhs; rw [← s.bound]
  exact mul_lt_mul_left s.pos

end Scale

def normalized (s : Scale b ε) (hU : ∀ z, size z < 3*b → z ∈ P.U) : Wide E p ε s.R where
  base := s.pos
  radius := s.radius
  f z := P.f (s.a • z)
  inj _ hz _ hu e := smul_right_injective _ s.positive.ne'
    (P.inj (hU _ (s.room hz)) (hU _ (s.room hu)) e)
  continuous := P.cont.comp (continuous_const.smul continuous_id).continuousOn
    (fun _ hz ↦ hU _ (s.room hz))
  opened V ho hj := by
    have he := P.opened _ (isOpenMap_smul₀ s.positive.ne' V ho) (by
      rintro _ ⟨z,hz,rfl⟩
      exact hU _ (s.room (hj hz)))
    simpa only [image_image,Function.comp_def] using he
  over z hz := by rw [P.over _ (hU _ (s.room hz)),quad_smul,s.square]

end QuadraticPatch
end BUFM.Singular
end

end


-- DisjointPatches
section



/-! # Separating the finitely many translates of one chart -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace QuadraticPatch
variable (P : QuadraticPatch E p) {b : ℝ}

variable (g : I → C(Y,Y))
structure Room (P : QuadraticPatch E p) (g : I → C(Y,Y)) (b : ℝ) : Prop where
  pos : 0 < b
  small : ∀ z, size z < 3 * b → z ∈ P.U
  separate : ∀ i j u v, size u < 3 * b → size v < 3 * b →
    g i (P.f u) = g j (P.f v) → i = j

theorem nearby [Finite I] [T2Space Y] (hn : Function.Injective (fun i ↦ g i (P.f 0))) :
    ∀ᶠ z in 𝓝 ((0,0) : (E × E) × (E × E)),
      ∀ i j, g i (P.f z.1) = g j (P.f z.2) → i = j := by
  have hf := P.cont.continuousAt (P.domain.mem_nhds P.origin)
  refine eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦ ?_))
  by_cases he : i = j
  · exact Eventually.of_forall (fun _ _ ↦ he)
  have h₁ : ContinuousAt (fun z : (E × E) × (E × E) ↦ g i (P.f z.1)) (0,0) :=
    (g i).continuous.continuousAt.comp (hf.comp (x:=((0,0):(E × E) × (E × E))) (f:=Prod.fst) continuousAt_fst)
  have h₂ : ContinuousAt (fun z : (E × E) × (E × E) ↦ g j (P.f z.2)) (0,0) :=
    (g j).continuous.continuousAt.comp (hf.comp (x:=((0,0):(E × E) × (E × E))) (f:=Prod.snd) continuousAt_snd)
  have h := (h₁.prodMk h₂).tendsto
  have hv := h.eventually (isClosed_diagonal.isOpen_compl.eventually_mem
    (show (g i (P.f 0),g j (P.f 0)) ∉ diagonal Y from hn.ne he))
  exact hv.mono (fun _ hh eq ↦ (hh eq).elim)

theorem exists_room [Finite I] [T2Space Y] (hn : Function.Injective (fun i ↦ g i (P.f 0))) :
    ∃ b, P.Room g b := by
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (P.nearby g hn)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (P.domain.mem_nhds P.origin) (inter_mem hV hW))
  let b := r^2 / 3
  have H (z : E × E) (hz : size z < 3*b) : z ∈ P.U ∩ (V ∩ W) := by
    have he : Real.sqrt (3*b) = r := by
      rw [show 3*b = r^2 by unfold b;ring,Real.sqrt_sq hr.le]
    exact hr' (he ▸ bounded_size hz.le)
  refine ⟨b,by unfold b;positivity,fun z hz ↦ (H z hz).1,?_⟩
  intro i j u v hu hv e
  exact hVW (show (u,v) ∈ V ×ˢ W from ⟨(H u hu).2.1,(H v hv).2.2⟩) i j e

end QuadraticPatch
end BUFM.Singular
end

end


-- PatchFamily
section


/-! # Fixed deleted neighbourhoods independent of the loop radius -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace QuadraticPatch
variable (P : QuadraticPatch E p) {b : ℝ}
variable {g : I → C(Y,Y)} (hb : P.Room g b) (s : Scale b ε)
    (hi : ∀ i, Function.Injective (g i)) (ho : ∀ i, IsOpenMap (g i))
    (hp : ∀ i y, p (g i y) = p y)

def deleted (g : I → C(Y,Y)) (b : ℝ) : Set Y :=
  ⋃ i, g i '' (P.f '' {z | size z < b})

include hb ho in
theorem deleted_open : IsOpen (P.deleted g b) := by
  apply isOpen_iUnion
  intro i
  refine ho i _ (P.opened _ (isOpen_lt size_cont continuous_const) ?_)
  intro z hz
  exact hb.small z ((show size z < b from hz).trans (by linarith [hb.pos]))

def family (hb : P.Room g b) (s : Scale b ε)
    (hi : ∀ i, Function.Injective (g i)) (ho : ∀ i, IsOpenMap (g i))
    (hp : ∀ i y, p (g i y) = p y) : Blocks E p g ε s.R where
  chart := P.normalized s hb.small
  open_map := ho
  same := hp
  unique := by
    intro i j u v hu hv e
    have h := hb.separate i j _ _ (s.room hu) (s.room hv) e
    subst j
    exact ⟨rfl,(P.normalized s hb.small).inj hu hv (hi _ e)⟩

theorem family_holes : (P.family hb s hi ho hp).holes = P.deleted g b := by
  ext x
  simp only [Blocks.holes, deleted, mem_iUnion,mem_image,mem_setOf_eq]
  constructor
  · rintro ⟨i,u,hu,e⟩
    exact ⟨i,_,⟨s.a • u,(s.cut u).mpr hu,rfl⟩,e⟩
  rintro ⟨i,_,⟨u,hu,rfl⟩,e⟩
  let v := s.a⁻¹ • u
  have eq : s.a • v = u := smul_inv_smul₀ s.positive.ne' u
  refine ⟨i,v,(s.cut v).mp (by rw [eq];exact hu),?_⟩
  change g i (P.f (s.a • v)) = x
  rw [eq,e]

end QuadraticPatch
end BUFM.Singular
end

end


-- SymmetricPatch
section


/-! # Coordinate symmetries preserve the chosen reference slice -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace QuadraticPatch
variable (P : QuadraticPatch E p) {b : ℝ}
variable {g : I → C(Y,Y)} (hb : P.Room g b) (s : Scale b ε)
    (hi : ∀ i, Function.Injective (g i)) (ho : ∀ i, IsOpenMap (g i))
    (hp : ∀ i y, p (g i y) = p y)

/-- A local symmetry preserves the squared radius in both directions. -/
def Preserves (f : Y → Y) : Prop :=
  ∀ u ∈ P.U, ∃ v ∈ P.U, size v = size u ∧ f (P.f u) = P.f v

theorem slice_range (y : Over p (diskAtOne ε (circlePoint 0))) :
    y ∈ range (P.normalized s hb.small).place ↔ y.val ∈ P.f '' {z | size z ≤ b} := by
  constructor
  · rintro ⟨z,rfl⟩
    have hs : size (s.a • z.val) ≤ b := by
      rw [size_smul,s.square]
      exact (mul_le_mul_of_nonneg_left (fibre_size z) s.pos.le).trans s.bound.le
    exact ⟨_,hs,rfl⟩
  rintro ⟨u,hu,e⟩
  let v := s.a⁻¹ • u
  have eq : s.a • v = u := smul_inv_smul₀ s.positive.ne' u
  have hs : size v ≤ cutoff s.R := by
    apply (mul_le_mul_left s.pos).mp
    rw [s.bound]
    have t : ε * size v = size u := by rw [←s.square,←size_smul,eq]
    rw [t]
    exact hu
  let W := P.normalized s hb.small
  have hv : W.f v = y.val := (congrArg P.f eq).trans e
  have hq := (W.reference (Wide.fits hs)).mp ((congrArg p hv).trans y.prop)
  obtain ⟨z,hz⟩ := as_fibre s.radius hq hs
  exact ⟨z,Subtype.ext ((congrArg W.f hz).trans hv)⟩

include hb in
theorem kept {f : Y → Y} (hf : P.Preserves f) {y : Y}
    (hy : y ∈ P.f '' {z | size z ≤ b}) : f y ∈ P.f '' {z | size z ≤ b} := by
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨v,_,hs,e⟩ := hf _ (hb.small u ((show size u ≤ b from hu).trans_lt (by linarith [hb.pos])))
  exact ⟨v,hs.le.trans hu,e.symm⟩

theorem stable {f : Y → Y} (hf : P.Preserves f) (hf' : Function.Involutive f)
    (hover : ∀ y, p (f y) = p y) (y : Over p (diskAtOne ε (circlePoint 0))) :
    y ∈ range (P.normalized s hb.small).place ↔
      f y.val ∈ range (fun z ↦ ((P.normalized s hb.small).place z).val) := by
  let t : Over p (diskAtOne ε (circlePoint 0)) := ⟨f y.val,(hover y.val).trans y.prop⟩
  have e : y.val ∈ P.f '' {z | size z ≤ b} ↔ t.val ∈ P.f '' {z | size z ≤ b} := by
    refine ⟨P.kept hb hf,fun h ↦ ?_⟩
    have h' : f (f y.val) ∈ P.f '' {z | size z ≤ b} := P.kept hb hf h
    rwa [hf'] at h'
  rw [P.slice_range hb s,e,← P.slice_range hb s]
  exact ⟨fun ⟨z,hz⟩ ↦ ⟨z,congrArg Subtype.val hz⟩,fun ⟨z,hz⟩ ↦ ⟨z,Subtype.ext hz⟩⟩

end QuadraticPatch
end BUFM.Singular
end

end


-- FermatSlice
section




/-! # A transverse coordinate line on a Fermat hypersurface -/
noncomputable section
namespace BUFM.Singular.Fermat.Slice
open Finset Polynomial
open scoped Classical
universe u
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {a b : J}

def coords (a b : J) (s t : ℂ) (i : J) : ℂ := if i = a then s else if i = b then t else 0

def equation (m : ℕ) (a b : J) (s t : ℂ) := ∑ i, coords a b s t i ^ m

structure Transverse (m : ℕ) (a b : J) (T : Finset ℂ) : Prop where
  different : a ≠ b
  infinity : equation m a b 1 0 ≠ 0
  points : ∀ z : ℂ, z ∈ T ↔ equation m a b z 1 = 0
  simple : ∀ z ∈ T, ∃ w : ℂ, w ≠ 0 ∧ HasDerivAt (fun s ↦ equation m a b s 1) w z

theorem restrict (hab : a ≠ b) (s t : ℂ) : equation m a b s t = s^m + t^m := by
  unfold equation
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset J))]
  · rw [Finset.sum_pair hab]
    simp [coords,hab.symm]
  intro i _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  rw [coords,if_neg h.1,if_neg h.2,zero_pow (NeZero.ne m)]

theorem transverse (m : ℕ) [NeZero m] (hab : a ≠ b) :
    Transverse m a b (nthRootsFinset m (-1 : ℂ)) := by
  refine ⟨hab,?_,?_,?_⟩
  · rw [restrict hab,one_pow,zero_pow (NeZero.ne m),add_zero]
    exact one_ne_zero
  · intro z
    rw [mem_nthRootsFinset (NeZero.pos m),restrict hab,one_pow,eq_neg_iff_add_eq_zero]
  intro z hz
  have hn : z ≠ 0 := ne_zero_of_mem_nthRootsFinset (neg_ne_zero.mpr one_ne_zero) hz
  refine ⟨(m:ℂ) * z^(m-1), mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) (pow_ne_zero _ hn),?_⟩
  have eq : (fun s ↦ equation m a b s 1) = fun s : ℂ ↦ s^m + 1 := by
    funext s
    rw [restrict hab,one_pow]
  rw [eq]
  exact (hasDerivAt_pow m z).add_const _

theorem count (ho : Odd m) : (nthRootsFinset m (-1 : ℂ)).card = m := by
  have hp := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup
    (hp.nthRoots_nodup (neg_ne_zero.mpr one_ne_zero)),hp.card_nthRoots,if_pos ⟨-1,ho.neg_one_pow⟩]

theorem intersection (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    ∃ (a b : J) (T : Finset ℂ), Transverse m a b T ∧ T.card = m := by
  haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (hc.symm ▸ (by omega : 1 < m))
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  exact ⟨a,b,_,transverse m hab,count ho⟩

end BUFM.Singular.Fermat.Slice
end

end


-- PDRecursion
section


/-! # Algebraic tails for p-adic summation -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {R : Type u} [CommRing R]


def Tails (p : ℕ) (R : Type u) [CommRing R] : Prop :=
  ∀ a : ℕ → R, ∃ b : ℕ → R, ∀ i, b i = a i + (p:R) * b (i+1)

def Separated (p : ℕ) (R : Type u) [CommRing R] : Prop :=
  ∀ x : R, (∀ d : ℕ, (p:R)^d ∣ x) → x = 0

theorem tails_of_series (hs : Separated p R)
    (ha : ∀ a : ℕ → R, ∃ b : R, ∀ n : ℕ, (p:R)^n ∣ (∑ i ∈ range n, (p:R)^i*a i) - b) :
    Tails p R := by
  intro a
  choose b hb using fun i ↦ ha (fun j ↦ a (i+j))
  refine ⟨b,fun i ↦ sub_eq_zero.mp (hs _ fun n ↦ ?_)⟩
  have hu := hb i (n+1)
  rw [sum_range_succ',pow_zero,one_mul,Nat.add_zero] at hu
  simp only [pow_succ',Nat.add_succ,←Nat.succ_add, mul_assoc,←mul_sum] at hu
  rw [← pow_succ'] at hu
  have hv := dvd_mul_of_dvd_right (hb (i+1) n) (p:R)
  have hr := dvd_sub hv (dvd_trans (pow_dvd_pow (p:R) (Nat.le_succ n)) hu)
  convert hr using 1
  simp only [Nat.succ_eq_add_one,Nat.add_zero]
  ring

theorem tails_sum {a b : ℕ → R} (h : ∀ i, b i = a i + (p:R) * b (i+1))
    (n : ℕ) : b 0 = ∑ i ∈ range n, (p:R)^i * a i + (p:R)^n*b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,pow_succ,mul_assoc,← mul_add,← h n]
    exact ih

theorem Null.tails {a b : ℕ → ℕ → W} (h : ∀ i, Null p (a i))
    (e : ∀ i j, b i j = a i j + (p:W) * b (i+1) j) (i : ℕ) : Null p (b i) := by
  intro d
  induction d generalizing i with
  | zero => exact ⟨0,fun _ _ ↦ by rw [pow_zero]; exact one_dvd _⟩
  | succ d ih =>
    obtain ⟨n,hn⟩ := h i (d+1)
    obtain ⟨m,hm⟩ := ih (i+1)
    refine ⟨max m n,fun j hj ↦ ?_⟩
    rw [e]
    refine dvd_add (hn _ (le_of_max_le_right hj)) ?_
    rw [pow_succ']
    exact mul_dvd_mul_left _ (hm _ (le_of_max_le_left hj))


end BUFM.Periods.SeriesRing

end
end


-- AdicSums
section


/-! # Convergent sums over rings with p-adic tail recurrences -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {R : Type u} [CommRing R]


def Converges (p : ℕ) (a : ℕ → R) (x : R) : Prop :=
  ∀ d : ℕ, ∃ N, ∀ n ≥ N, (p:R)^d ∣ x - ∑ i ∈ range n, a i

variable {a b : ℕ → R} {u v : R}

theorem prefix_diff {d m n : ℕ} (h : ∀ i ≥ m, (p:R)^d ∣ a i) (h' : m ≤ n) :
    (p:R)^d ∣ (∑ i ∈ range n, a i) - ∑ i ∈ range m, a i := by
  induction n,h' using Nat.le_induction with
  | base => rw [sub_self]; exact dvd_zero _
  | succ n hn ih =>
    rw [sum_range_succ,add_sub_right_comm]
    exact dvd_add ih (h n hn)

theorem shared_tail {d m n : ℕ} (h : ∀ i ≥ m, (p:R)^d ∣ a i)
    (h' : ∀ i ≥ n, (p:R)^d ∣ a i) :
    (p:R)^d ∣ (∑ i ∈ range n, a i) - ∑ i ∈ range m, a i := by
  rcases le_total m n with e|e
  · exact prefix_diff h e
  rw [← dvd_neg,neg_sub]
  exact prefix_diff h' e

theorem Converges.unique (hs : Separated p R) (hu : Converges p a u) (hv : Converges p a v) :
    u = v := by
  apply sub_eq_zero.mp
  apply hs
  intro d
  obtain ⟨m,hm⟩ := hu d
  obtain ⟨n,hn⟩ := hv d
  have h := dvd_sub (hm _ (le_max_left m n)) (hn _ (le_max_right m n))
  rwa [sub_sub_sub_cancel_right] at h

theorem cauchy (ht : Tails p R) (ha : ∀ d, (p:R)^d ∣ a (d+1) - a d) :
    ∃ x : R, ∀ d : ℕ, (p:R)^d ∣ x - a d := by
  choose v hv using ha
  obtain ⟨b,hb⟩ := ht v
  refine ⟨a 0 + b 0,fun d ↦ ⟨b d,?_⟩⟩
  induction d with
  | zero => rw [add_sub_cancel_left,pow_zero,one_mul]
  | succ d ih =>
    rw [show a (d+1) = a d + (p:R)^d * v d by rw [add_comm (a d)]; exact sub_eq_iff_eq_add.mp (hv d),
      ←sub_sub,ih,hb d,mul_add,add_sub_cancel_left,pow_succ,mul_assoc]

theorem Null.summable (ht : Tails p R) (ha : Null p a) :
    ∃ u : R, Converges p a u := by
  choose N hN using ha
  let s (d : ℕ) := ∑ i ∈ range (N d), a i
  have hs (d : ℕ) : (p:R)^d ∣ s (d+1) - s d :=
    shared_tail (hN d) (fun i hi ↦ dvd_trans (pow_dvd_pow _ (Nat.le_succ d)) (hN (d+1) i hi))
  obtain ⟨x,hx⟩ := cauchy ht hs
  refine ⟨x,fun d ↦ ⟨N d,fun n hn ↦ ?_⟩⟩
  have he := dvd_sub (hx d) (show (p:R)^d ∣ (∑ i ∈ range n, a i) - s d from
    prefix_diff (hN d) hn)
  rwa [sub_sub_sub_cancel_right] at he


end BUFM.Periods.SeriesRing

end
end


-- AdicProducts
section


/-! # Products of convergent series by triangular summation -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {R : Type u} [CommRing R]


variable {a b c : ℕ → R} {u v : R}

theorem Converges.add (hu : Converges p a u) (hv : Converges p b v) :
    Converges p (fun i ↦ a i + b i) (u+v) := by
  intro d
  obtain ⟨n,hn⟩ := hu d
  obtain ⟨m,hm⟩ := hv d
  refine ⟨max n m,fun k hk ↦ ?_⟩
  rw [sum_add_distrib,add_sub_add_comm]
  exact dvd_add (hn _ (le_of_max_le_left hk)) (hm _ (le_of_max_le_right hk))

theorem Converges.neg (hu : Converges p a u) : Converges p (fun i ↦ -a i) (-u) := by
  intro d
  obtain ⟨n,hn⟩ := hu d
  refine ⟨n,fun k hk ↦ ?_⟩
  rw [sum_neg_distrib,←neg_sub']
  exact dvd_neg.mpr (hn _ hk)

theorem Converges.mul (ha : Null p a) (hu : Converges p a u) (hv : Converges p b v)
    (he : ∀ n, (∑ i ∈ range n, c i) =
      ∑ i ∈ range n, a i * ∑ j ∈ range (n-i), b j) : Converges p c (u*v) := by
  intro d
  obtain ⟨r,hr⟩ := ha d
  obtain ⟨s,hs⟩ := hu d
  obtain ⟨t,ht⟩ := hv d
  refine ⟨max s (r+t),fun n hn ↦ ?_⟩
  rw [he,← sub_add_sub_cancel (u*v) ((∑ i ∈ range n, a i) * v),← sub_mul,sum_mul,
      ← sum_sub_distrib]
  refine dvd_add (dvd_mul_of_dvd_left (hs n (le_of_max_le_left hn)) _) ?_
  apply Finset.dvd_sum
  intro i hi
  rw [←mul_sub]
  by_cases h : r ≤ i
  · exact dvd_mul_of_dvd_left (hr i h) _
  exact dvd_mul_of_dvd_right (ht _ (by omega)) _


end BUFM.Periods.SeriesRing

end
end


-- PDTarget
section


/-! # Evaluating a divided-power series in a p-adically complete target -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {A : Subring E}

structure Admits (A : Subring E) (k : W →+* E) (q : W) : Prop where
  coef : ∀ a, k a ∈ A
  gamma : ∀ n : ℕ, (k q)^n / (n.factorial:E) ∈ A

namespace Admits
variable (J : Admits A k q)

def terms (f : ℕ → W) (i : ℕ) : A := ⟨term k q f i,mul_mem (J.coef _) (J.gamma _)⟩

theorem terms_converge (hf : Null p f) : Null p (J.terms f) := by
  intro d
  obtain ⟨n,hn⟩ := hf d
  refine ⟨n,fun i hi ↦ ?_⟩
  obtain ⟨w,hw⟩ := hn i hi
  refine ⟨⟨k w*(k q ^ i / (i.factorial:E)),mul_mem (J.coef _) (J.gamma _)⟩,Subtype.ext ?_⟩
  simp [terms,term,hw,mul_assoc]

theorem series (ht : Tails p A) (hf : Null p f) :
    ∃ u : A, Converges p (J.terms f) u := (J.terms_converge hf).summable ht

variable {u v : A}

theorem add (hu : Converges p (J.terms f) u) (hv : Converges p (J.terms g) v) :
    Converges p (J.terms (fun i ↦ f i + g i)) (u+v) := by
  have h : J.terms (fun i ↦ f i + g i) = (fun i ↦ J.terms f i + J.terms g i) := by
    funext i
    apply Subtype.ext
    change term k q (fun i ↦ f i + g i) i = term k q f i + term k q g i
    simp only [term,map_add,add_mul]
  rw [h]
  exact hu.add hv

theorem neg (hu : Converges p (J.terms f) u) :
    Converges p (J.terms (fun i ↦ -f i)) (-u) := by
  have h : J.terms (fun i ↦ -f i) = (fun i ↦ -J.terms f i) := by
    funext i
    apply Subtype.ext
    change term k q (fun i ↦ -f i) i = -term k q f i
    simp only [term,map_neg,neg_mul]
  rw [h]
  exact hu.neg

variable [CharZero E]

theorem mul (hf : Null p f) (hu : Converges p (J.terms f) u)
    (hv : Converges p (J.terms g) v) : Converges p (J.terms (conv f g)) (u*v) := by
  refine hu.mul (J.terms_converge hf) hv (fun n ↦ ?_)
  apply Subtype.ext
  change A.subtype _ = A.subtype _
  simp only [map_sum,map_mul]
  exact term_conv k q f g n

end Admits

end BUFM.Periods.SeriesRing

end
end
