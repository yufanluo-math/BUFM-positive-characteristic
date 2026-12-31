import CoreBatch16125
import CoreBatch16144


-- RedIDReindex
section


/-! # Closing a dense infinitesimal realization in bounded functions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false



open scoped BoundedContinuousFunction
variable {G H V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]  
    [AddCommGroup V] [Module C.{u} V]

variable {i : V →ₗ[C.{u}] BSpace G}

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set G} {ψ : G → ℂ}

def reindex (p : H →* G) (hp : Continuous p) :
    BSpace G →L[C.{u}] BSpace H := by
  let u : BSpace G →ₗ[C.{u}] BSpace H :=
    { toFun x := x.compContinuous ⟨p,hp⟩
      map_add' := fun _ _ ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl) }
  refine u.mkContinuous 1 fun x ↦ ?_
  rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg _)]
  exact fun a ↦ x.norm_coe_le_norm (p a)

theorem reindex_injective {p : H →* G} (hp : Continuous p) (hs : Function.Surjective p) :
    Function.Injective (reindex p hp) := by
  intro a b h
  apply BoundedContinuousFunction.ext
  intro x
  obtain ⟨y,rfl⟩ := hs x
  exact congrArg (fun v : BSpace H ↦ v y) h

theorem reindex_shift (p : H →* G) (hp : Continuous p) (x : BSpace G) (b : H) :
    reindex p hp (shift G (p b) x) = shift H b (reindex p hp x) := by
  apply BoundedContinuousFunction.ext
  intro y
  change x (p y * p b) = x (p (y*b))
  rw [map_mul p]

def Extension.pull {p : H →* G} {hp : Continuous p}
    (e : Extension ((reindex p hp).toLinearMap.comp i))
    (q : G →* H) (hq : Continuous q) (eq : ∀ g, p (q g) = g) : Extension i := by
  letI := e.topology
  letI := e.additive
  letI := e.module
  refine
    { E := e.E
      core := e.core
      dense := e.dense
      evaluation := (reindex q hq).toLinearMap.comp e.evaluation
      continuous := (reindex q hq).continuous.comp e.continuous
      agree := ?_
      orbit := e.orbit.comp q
      strong := fun x ↦ (e.strong x).comp hq
      equivariant := ?_ }
  · intro x
    apply BoundedContinuousFunction.ext
    intro g
    change e.evaluation (e.core x) (q g) = _
    rw [e.agree]
    change i x (p (q g)) = _
    rw [eq]
  intro g x
  change reindex q hq (e.evaluation (e.orbit (q g) x)) = _
  rw [e.equivariant,reindex_shift]
  rfl

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedFRegions
section


/-! # Two invariant open sets and the free scalar fibres -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

def outer (m : ℕ) (J : Type u) [Fintype J] : Set (Projective J) :=
  {p | ∀ x : Vectors J, Ambient.project x = p → total m x.val ≠ 0}

def inner (m : ℕ) (J : Type u) [Fintype J] : Set (Projective J) :=
  {p | ∀ x : Vectors J, Ambient.project x = p → ‖total m x.val‖ < size m x.val}

theorem outer_iff (x : Vectors J) : Ambient.project x ∈ outer m J ↔ total m x.val ≠ 0 := by
  refine ⟨fun h ↦ h x rfl,fun h y e ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := Project.eq_iff.mp e.symm
  rw [he,total_scale]
  exact mul_ne_zero (pow_ne_zero _ ha) h

theorem inner_iff (x : Vectors J) :
    Ambient.project x ∈ inner m J ↔ ‖total m x.val‖ < size m x.val := by
  refine ⟨fun h ↦ h x rfl,fun h y e ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := Project.eq_iff.mp e.symm
  rw [he,total_scale,size_scale,norm_mul]
  exact mul_lt_mul_of_pos_left h (norm_pos_iff.mpr (pow_ne_zero _ ha))

theorem outer_open : IsOpen (outer m J) := by
  rw [← Project.quotient.isOpen_preimage,show Ambient.project ⁻¹' outer m J =
    {x : Vectors J | total m x.val ≠ 0} from Set.ext outer_iff]
  exact isOpen_ne_fun ((total_cont _).comp continuous_subtype_val) continuous_const

theorem inner_open : IsOpen (inner m J) := by
  rw [← Project.quotient.isOpen_preimage,show Ambient.project ⁻¹' inner m J =
    {x : Vectors J | ‖total m x.val‖ < size m x.val} from Set.ext inner_iff]
  exact isOpen_lt ((total_cont _).comp continuous_subtype_val).norm
    ((size_cont _).comp continuous_subtype_val)

theorem cover (p : Projective J) : p ∈ inner m J ∨ p ∈ outer m J := by
  obtain ⟨x,rfl⟩ := Project.quotient.surjective p
  rw [inner_iff,outer_iff]
  by_cases h : total m x.val = 0
  · left
    rw [h,norm_zero]
    exact size_pos x.prop
  exact Or.inr h

def project : C(Level m J,outer m J) :=
  ⟨fun x ↦ ⟨Ambient.project (vec x),(outer_iff _).mpr (x.prop.trans_ne one_ne_zero)⟩,
    (Ambient.project.continuous.comp vec.continuous).subtype_mk _⟩

theorem deck (a : Mu m) (x : Level m J) : project (rotate (shift J a) x) = project x :=
  Subtype.ext (Project.eq_iff.mpr ⟨val a,unit_ne a,rfl⟩).symm

theorem runs (x y : Level m J) (e : project x = project y) :
    ∃ a : Mu m, rotate (shift J a) x = y := by
  obtain ⟨a,_,ha⟩ := Project.eq_iff.mp
    (show Ambient.project (vec x) = Ambient.project (vec y) from congrArg Subtype.val e)
  change y.val = a • x.val at ha
  have h := y.prop
  rw [ha,total_scale,x.prop,mul_one] at h
  exact ⟨fromUnit a h,Subtype.ext ha.symm⟩

theorem free (x : Level m J) : Function.Injective (fun a : Mu m ↦ rotate (shift J a) x) := by
  intro a b e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (notzero x)
  exact Subtype.ext (Units.ext (mul_right_cancel₀ (show x.val i ≠ 0 from hi)
    (congrFun (congrArg Subtype.val e) i)))

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFRoot
section


/-! # Principal normalization over the right half-plane -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

def root (m : ℕ) (z : ℂ) := z ^ ((m : ℂ)⁻¹)

theorem root_pow (z : ℂ) : (root m z)^m = z := Complex.cpow_nat_inv_pow _ (NeZero.ne _)

theorem root_one (m : ℕ) : root m 1 = 1 := Complex.one_cpow _

theorem root_ne {z : ℂ} (h : z ≠ 0) : root m z ≠ 0 := by
  intro e
  exact h ((root_pow z (m:=m)).symm.trans (by rw [e,zero_pow (NeZero.ne m)]))

theorem root_pos {x : ℝ} (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧ root m (x:ℂ) = (r:ℂ) := by
  refine ⟨x ^ ((m:ℝ)⁻¹),Real.rpow_pos_of_pos hx _,?_⟩
  rw [Complex.ofReal_cpow hx.le,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

theorem root_cont {z : ℂ} (hz : 0 < z.re) : ContinuousAt (root m) z :=
  continuousAt_cpow_const (Or.inl hz)

theorem normalize_total (x : J → ℂ) (hx : total m x ≠ 0) :
    total m ((root m (total m x))⁻¹ • x) = 1 := by
  rw [total_scale,inv_pow,root_pow,inv_mul_cancel₀ hx]

def normalize (x : Vectors J) (hx : total m x.val ≠ 0) : Level m J :=
  ⟨_,normalize_total x.val hx⟩

theorem normalize_projects (x : Vectors J) (hx : total m x.val ≠ 0) :
    (project (normalize x hx)).val = Ambient.project x :=
  (Project.eq_iff.mpr ⟨_,inv_ne_zero (root_ne (m:=m) hx),rfl⟩).symm

theorem onto : Function.Surjective (project (m:=m) (J:=J)) := by
  intro y
  obtain ⟨x,rfl⟩ := Project.onto (outer m J) y
  have hx := (outer_iff (m:=m) x.val).mp x.prop
  exact ⟨normalize x.val hx,Subtype.ext (normalize_projects x.val hx)⟩

def plus (m : ℕ) (J : Type u) [Fintype J] : Set (Vectors J) :=
  {x | 0 < (total m x.val).re}

theorem plus_open : IsOpen (plus m J) := isOpen_lt continuous_const
  (Complex.continuous_re.comp ((total_cont m).comp continuous_subtype_val))

theorem plus_ne (x : plus m J) : total m x.val.val ≠ 0 := by
  intro e
  have h : 0 < (total m x.val.val).re := x.prop
  rw [e,Complex.zero_re] at h
  exact (lt_irrefl _ h)

def choose : C(plus m J,Level m J) :=
  ⟨fun x ↦ normalize x.val (plus_ne x),by
    have c : Continuous (fun x : plus m J ↦ x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have t : Continuous (fun x : plus m J ↦ root m (total m x.val.val)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (root_cont (m:=m) (z:=total m x.val.val) x.prop).comp (f:=fun y : plus m J ↦ total m y.val.val) ((total_cont m).comp c).continuousAt
    exact ((t.inv₀ (fun x ↦ root_ne (plus_ne x))).smul c).subtype_mk _⟩

theorem vec_plus (x : Level m J) : vec x ∈ plus m J :=
  show 0 < (total m x.val).re by rw [x.prop,Complex.one_re]; exact zero_lt_one

theorem choose_vec (x : Level m J) : choose ⟨vec x,vec_plus x⟩ = x := by
  apply Subtype.ext
  change (root m (total m x.val))⁻¹ • x.val = _
  rw [x.prop,root_one,inv_one,one_smul]

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFOpen
section


/-! # Projection of the Milnor fibre is open, closed and locally injective -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

open Topology Filter BUFM.OpenLine

theorem proj_open : IsOpenMap (project (m:=m) (J:=J)) := by
  intro S hS
  let q := (Subtype.val : plus m J → Vectors J)
  let T := Ambient.project '' (q '' (choose ⁻¹' S))
  have ht : IsOpen T := Project.open_map _ (plus_open.isOpenMap_subtype_val _
    (hS.preimage choose.continuous))
  have e : project '' S = Subtype.val ⁻¹' T := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨vec x,⟨⟨vec x,vec_plus x⟩,show choose ⟨vec x,_⟩ ∈ S from
        by rwa [choose_vec],rfl⟩,rfl⟩
    rintro ⟨_,⟨z,hz,rfl⟩,h⟩
    exact ⟨choose z,hz,Subtype.ext ((normalize_projects z.val (plus_ne z)).trans h)⟩
  rw [e]
  exact ht.preimage continuous_subtype_val

theorem proj_closed : IsClosedMap (project (m:=m) (J:=J)) := by
  intro S hS
  rw [← (proj_open.isQuotientMap project.continuous onto).isClosed_preimage]
  have e : project ⁻¹' (project '' S) = ⋃ a : Mu m, rotate (shift J a) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,rfl⟩ := runs x y h.symm
      exact Set.mem_iUnion.mpr ⟨a,hy⟩
    intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨_,ha,deck a x⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun _ ↦ hS.preimage (rotate _).continuous

theorem locally_simple (x : Level m J) :
    ∃ U ∈ 𝓝 x, Set.InjOn project U := by
  let D : Set (Level m J × Level m J) :=
    ⋂ a : {a : Mu m // a ≠ 1}, {p | rotate (shift J a.val) p.1 ≠ p.2}
  have ho : IsOpen D := isOpen_iInter_of_finite fun a ↦
    isOpen_ne_fun ((rotate (shift J a.val)).continuous.comp continuous_fst) continuous_snd
  have h : (x,x) ∈ D := by
    apply Set.mem_iInter.mpr
    intro a e
    exact a.prop (free x (e.trans (rotate_one x).symm))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds h)
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro y hy z hz hyz
  obtain ⟨a,ha⟩ := runs y z hyz
  by_cases h1 : a = 1
  · subst a
    exact (rotate_one y).symm.trans ha
  have h' : (y,z) ∈ D := hUV ⟨hy.1,hz.2⟩
  exact False.elim ((Set.mem_iInter.mp h' ⟨a,h1⟩) ha)

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFCover
section


/-! # The finite cover of the projective complement by the Milnor fibre -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

open BUFM.OpenLine
theorem over (y : outer m J) : Nonempty (Mu m ≃ Over project y) := by
  obtain ⟨x,rfl⟩ := onto y
  let f : Mu m → Over project (project x) := fun a ↦ ⟨_,deck a x⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b e ↦ free x (congrArg Subtype.val e),?_⟩⟩
  intro z
  obtain ⟨a,ha⟩ := runs x z.val (show project z.val = project x from z.prop).symm
  exact ⟨a,Subtype.ext ha⟩

theorem proper : ProperSheets (project (m:=m) (J:=J)) where
  continuous := project.continuous
  closed := proj_closed
  injective := locally_simple
  finite b := Finite.of_equiv (Mu m) (over b).some
  cardinal a b := Nat.card_congr ((over a).some.symm.trans (over b).some)

theorem sheets : Sheets (project (m:=m) (J:=J)) (fun a ↦ rotate (shift J a)) where
  cover := proper.cover
  onto := onto
  multiply a b := rotate_mul (shift J a) (shift J b)
  deck := deck
  runs := runs

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFSection
section


/-! # Lifting an affine projective chart to a single open sheet -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

namespace Section
open Topology
variable (C : Project.Chart J)

def W (C : Project.Chart J) (m : ℕ) : Set C.E :=
  {w | 0 < (total m (C.representative w)).re}

theorem W_open : IsOpen (W C m) := isOpen_lt continuous_const
  (Complex.continuous_re.comp ((total_cont m).comp
    (continuous_subtype_val.add continuous_const)))

def raw (w : W C m) : plus m J := ⟨C.raw w.val, w.prop⟩

def lift : C(W C m, Level m J) :=
  choose.comp ⟨raw C,Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const) _) _⟩

theorem projects (w : W C m) : (project (lift C w)).val = (C.homeo w.val).val :=
  normalize_projects (raw C w).val (plus_ne _)

theorem opened : IsOpenEmbedding (lift (m:=m) C) := by
  have h := (outer_open (J:=J) (m:=m)).isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    sheets.cover.isLocalHomeomorph
  apply h.isOpenEmbedding_of_comp _ (lift C).continuous
  have e : (Subtype.val ∘ project) ∘ (lift (m:=m) C) =
      Subtype.val ∘ C.homeo ∘ Subtype.val := funext (projects C)
  rw [e]
  exact C.opened.isOpenEmbedding_subtypeVal.comp
    (C.homeo.isOpenEmbedding.comp (W_open C).isOpenEmbedding_subtypeVal)

abbrev image (C : Project.Chart J) (m : ℕ) [NeZero m] := Set.range (lift (m:=m) C)

def chart : W C m ≃ₜ image C m := (opened C).isEmbedding.toHomeomorph

theorem atPoint {d : ℕ} (hd : 2 * (Fintype.card J - 1) = d+1)
    (w : W C m) : Rel.At (lift C w) d := by
  have h := Local.point (C.dimension.trans hd) w.val
  exact Rel.At.chart (x:=w) h (W_open C) (opened C).isOpen_range
    (chart C) (y:=chart C w) rfl

end Section
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFRays
section


/-! # Ray labels and the equality case of the triangle inequality -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

def ray (a : Mu m) (t : ℂ) : Prop := t = val a * (‖t‖ : ℂ)

theorem ray_zero (a : Mu m) : ray a 0 := by simp [ray]

theorem ray_mul (a : Mu m) {r : ℝ} (hr : 0 ≤ r) : ray a (val a * (r : ℂ)) := by
  rw [ray,norm_mul,unit_norm,Complex.norm_real,Real.norm_of_nonneg hr,one_mul]

theorem ray_ratio {a : Mu m} {t : ℂ} (h : ray a t) : t / val a = (‖t‖ : ℂ) :=
  (div_eq_iff (unit_ne a)).mpr (h.trans (mul_comm _ _))

theorem ray_shift {a b : Mu m} {t : ℂ} : ray (b*a) (val b*t) ↔ ray a t := by
  rw [ray,ray,val_mul,norm_mul,unit_norm,one_mul,mul_assoc,mul_right_inj' (unit_ne b)]

theorem ray_inj {a b : Mu m} {t : ℂ} (h : ray a t) (k : ray b t) (e : a ≠ b) :
    t = 0 := by
  by_contra ht
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)
  exact e (Subtype.ext (Units.ext (mul_right_cancel₀ hn (h.symm.trans k))))

def pure (m : ℕ) (t : ℂ) := t^m = (‖t^m‖ : ℂ)

theorem ray_pure {a : Mu m} {t : ℂ} (h : ray a t) : pure m t := by
  rw [pure,norm_pow,Complex.ofReal_pow]
  exact (congrArg (· ^ m) h).trans (by rw [mul_pow,unit,one_mul])

theorem pure_ray {t : ℂ} (h : pure m t) : ∃ a : Mu m, ray a t := by
  by_cases ht : t = 0
  · exact ⟨1,ht.symm ▸ ray_zero _⟩
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)
  have e : (t / (‖t‖ : ℂ))^m = 1 := by
    unfold pure at h
    rw [div_pow,h, norm_pow,Complex.ofReal_pow,div_self (pow_ne_zero _ hn)]
  exact ⟨fromUnit _ e,(div_mul_cancel₀ _ hn).symm⟩

theorem pure_of_re {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  apply Complex.ext
  · exact h
  have s := Complex.sq_norm z
  rw [Complex.normSq_apply,← h] at s
  change z.im = 0
  nlinarith

theorem invariant_rays (x : Level m J) :
    (∀ i, pure m (x.val i)) ↔ ¬ 1 < size m x.val := by
  have hr : ∑ i, (x.val i ^ m).re = 1 := by
    rw [←Complex.re_sum]
    exact (congrArg Complex.re x.prop).trans Complex.one_re
  constructor
  · intro h
    have g (i : J) : (x.val i ^ m).re = ‖x.val i ^ m‖ :=
      congrArg Complex.re (h i)
    simp only [g] at hr
    exact not_lt_of_ge hr.le
  intro h i
  apply pure_of_re
  by_contra he
  have lt := (Complex.re_le_norm (x.val i ^ m)).lt_of_ne he
  exact h (hr.symm.trans_lt (sum_lt_sum (fun j _ ↦ Complex.re_le_norm _)
    ⟨i,mem_univ i,lt⟩))

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFPlaced
section


/-! # Closed support conditions for partial joins in the Milnor fibre -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

structure Placed (S D : Finset J) (z : J → Mu m) (x : Level m J) : Prop where
  powered : ∀ j, pure m (x.val j)
  off : ∀ j, j ∉ S → x.val j = 0
  fixed : ∀ j, j ∉ D → ray (z j) (x.val j)

def space (S D : Finset J) (z : J → Mu m) : Set (Level m J) :=
  {x | ¬ Placed S D z x}

theorem isClosed_setOf_forall {A : Sort v} {P : A → Level m J → Prop}
    (h : ∀ a, IsClosed {x | P a x}) : IsClosed {x | ∀ a, P a x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem opened (S D : Finset J) (z : J → Mu m) : IsOpen (space S D z) := by
  have t (j : J) : Continuous (fun x : Level m J ↦ x.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have e : {x : Level m J | Placed S D z x} =
      {x | ∀ j, pure m (x.val j)} ∩ {x | ∀ j, j ∉ S → x.val j = 0} ∩
      {x | ∀ j, j ∉ D → ray (z j) (x.val j)} := by
    ext x
    exact ⟨fun h ↦ ⟨⟨h.powered,h.off⟩,h.fixed⟩,fun h ↦ ⟨h.1.1,h.1.2,h.2⟩⟩
  change IsOpen ({x : Level m J | Placed S D z x}ᶜ)
  rw [e]
  rw [isOpen_compl_iff]
  apply IsClosed.inter
  · apply IsClosed.inter
    · exact isClosed_setOf_forall fun j ↦ isClosed_eq ((t j).pow m)
        (Complex.continuous_ofReal.comp ((t j).pow m).norm)
    exact isClosed_setOf_forall fun j ↦ isClosed_setOf_forall fun _ ↦
      isClosed_eq (t j) continuous_const
  exact isClosed_setOf_forall fun j ↦ isClosed_setOf_forall fun _ ↦
    isClosed_eq (t j) (continuous_const.mul (Complex.continuous_ofReal.comp (t j).norm))

namespace Placed
theorem change (p : Placed S D z x) (h : ∀ j ∈ S, j ∉ D → z j = c j) : Placed S D c x := by
  refine ⟨p.powered,p.off,fun j hj ↦ ?_⟩
  by_cases e : j ∈ S
  · rw [← h j e hj]
    exact p.fixed _ hj
  rw [p.off j e]
  exact ray_zero _

theorem point (p : Placed {i} ∅ z x) (hi : i ∈ S) : Placed S D z x :=
  ⟨p.powered,fun j hj ↦ p.off _ (fun e ↦ hj (mem_singleton.mp e ▸ hi)),
    fun _ _ ↦ p.fixed _ (not_mem_empty _)⟩

theorem unshift (p : Placed S D (c*z) (rotate c x)) : Placed S D z x := by
  refine ⟨fun j ↦ ?_,fun j h ↦ ?_,fun j h ↦ ray_shift.mp (p.fixed j h)⟩
  · have t := p.powered j
    change pure m (twist c x.val j) at t
    simpa only [pure,twist_power] using t
  exact (mul_eq_zero.mp (p.off j h)).resolve_left (unit_ne (c j))

end Placed
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFSystem
section


/-! # The support arrangement and its orbit on the projective complement -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

theorem notMem_insert : j ∉ insert i S ↔ j ≠ i ∧ j ∉ S := by
  rw [mem_insert,not_or]

theorem label (hi : i ∉ S) (hD : D ⊆ S) :
    Placed (insert i S) D (fixLabel i a z) x ↔
    Placed (insert i S) (insert i D) z x ∧ ray a (x.val i) := by
  have e : i ∉ D := fun t ↦ hi (hD t)
  constructor
  · intro p
    refine ⟨⟨p.powered,p.off,fun j hj ↦ ?_⟩,?_⟩
    · obtain ⟨hne,hj'⟩ := notMem_insert.mp hj
      simpa only [fixLabel,Function.update_of_ne hne] using p.fixed j hj'
    · simpa only [fixLabel,Function.update_self] using p.fixed i e
  rintro ⟨p,h⟩
  refine ⟨p.powered,p.off,fun j hj ↦ ?_⟩
  by_cases ej : j = i
  · rw [ej,fixLabel,Function.update_self]
    exact h
  rw [fixLabel,Function.update_of_ne ej]
  exact p.fixed j (notMem_insert.mpr ⟨ej,hj⟩)

theorem zero_slot (hi : i ∉ S) :
    Placed S D z x ↔ Placed (insert i S) (insert i D) z x ∧ x.val i = 0 := by
  constructor
  · intro p
    exact ⟨⟨p.powered,fun j hj ↦ p.off j (notMem_insert.mp hj).2,
      fun j hj ↦ p.fixed j (notMem_insert.mp hj).2⟩,p.off i hi⟩
  rintro ⟨p,h⟩
  refine ⟨p.powered,fun j hj ↦ ?_,fun j hj ↦ ?_⟩
  · by_cases ej : j = i
    · exact ej.symm ▸ h
    exact p.off j (notMem_insert.mpr ⟨ej,hj⟩)
  by_cases ej : j = i
  · rw [ej,h]
    exact ray_zero _
  exact p.fixed j (notMem_insert.mpr ⟨ej,hj⟩)

theorem branches (hi : i ∉ S) (hD : D ⊆ S) (z : J → Mu m) :
    Rel.Fan (space (insert i S) (insert i D) z)
      (fun a ↦ space (insert i S) D (fixLabel i a z)) (space S D z) where
  opened _ := opened _ _ _
  incl a _ h p := h ((label hi hD).mp p).1
  common a x h p := by
    obtain ⟨g,e⟩ := (zero_slot hi).mp p
    exact h ((label hi hD).mpr ⟨g,by rw [e];exact ray_zero _⟩)
  covers x h p := by
    obtain ⟨a,e⟩ := pure_ray (p.powered i)
    exact h a ((label hi hD).mpr ⟨p,e⟩)
  pair a b e x hx := by
    by_cases p : Placed (insert i S) D (fixLabel i a z) x
    · right
      intro q
      obtain ⟨g,ha⟩ := (label hi hD).mp p
      exact hx ((zero_slot hi).mpr ⟨g,ray_inj ha ((label hi hD).mp q).2 e⟩)
    exact Or.inl p

def system (m : ℕ) [NeZero m] (J : Type u) [Fintype J] : Family m J (Level m J) where
  space := space
  shiftMap := rotate
  action_one := rotate_one
  action_mul := rotate_mul
  away _ x p := notzero x (funext fun j ↦ p.off j (not_mem_empty _))
  respects S D z c e := by
    ext x
    exact not_congr ⟨fun p ↦ p.change e,fun p ↦ p.change fun j hj hk ↦ (e j hj hk).symm⟩
  fan := branches
  point _ hi _ _ _ h p := h (p.point hi)
  acts _ _ _ _ _ h p := h p.unshift

theorem projects_to (x : Level m J) : (project x).val ∈ inner m J ↔ x ∈ (system m J).full univ := by
  rw [show (project x).val = Ambient.project (vec x) from rfl,inner_iff]
  change ‖total m x.val‖ < size m x.val ↔ ¬Placed univ univ 1 x
  rw [x.prop,norm_one]
  refine ⟨fun h p ↦ (invariant_rays x).mp p.powered h,?_⟩
  intro h
  by_contra he
  exact h ⟨(invariant_rays x).mpr he,fun j hj ↦ False.elim (hj (mem_univ _)),
    fun j hj ↦ False.elim (hj (mem_univ _))⟩

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFSolid
section


/-! # Labeled convex cones and the normalizing affine charts -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

def form (z : J → Mu m) : (J → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ j, t j / val (z j)
  map_add' x y := by simp [add_div,Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_div_assoc,Finset.mul_sum]

def pole (i : J) (a : Mu m) : J → ℂ := Pi.single i (val a)

theorem pole_at (i : J) (a : Mu m) : pole i a i = val a := Pi.single_eq_same _ _

theorem pole_off (h : j ≠ i) (a : Mu m) : pole i a j = 0 := Pi.single_eq_of_ne h _

def simplex (i : J) (z : J → Mu m) : Project.Chart J where
  u := form z
  v := pole i (z i)
  unit := by
    change (∑ j, pole i (z i) j / val (z j)) = 1
    rw [Fintype.sum_eq_single i (fun j hj ↦ by rw [pole_off hj,zero_div]),pole_at,div_self
      (unit_ne _)]

structure Solid (S : Finset J) (z : J → Mu m) (y : J → ℂ) : Prop where
  off : ∀ j, j ∉ S → y j = 0
  tag : ∀ j, ray (z j) (y j)

theorem solid_iff (x : Level m J) :
    Solid S z x.val ↔ Placed S ∅ z x :=
  ⟨fun h ↦ ⟨fun j ↦ ray_pure (h.tag j),h.off,fun j _ ↦ h.tag j⟩,
    fun h ↦ ⟨h.off,fun j ↦ h.fixed j (not_mem_empty j)⟩⟩

namespace Solid
variable {y t : J → ℂ}

theorem sum (h : Solid S z y) : form z y = ((∑ j, ‖y j‖ : ℝ) : ℂ) := by
  change (∑ j, y j / val (z j)) = _
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun j _ ↦ ray_ratio (h.tag j)

theorem value (h : Solid S z y) : total m y = (size m y : ℂ) := by
  rw [total,size,Complex.ofReal_sum]
  exact sum_congr rfl fun j _ ↦ ray_pure (h.tag j)

theorem scale (h : Solid S z y) {r : ℝ} (hr : 0 ≤ r) : Solid S z ((r:ℂ) • y) := by
  refine ⟨fun j hj ↦ by rw [Pi.smul_apply,h.off j hj,smul_zero],fun j ↦ ?_⟩
  have e : ((r:ℂ) • y) j = val (z j) * ((r * ‖y j‖ : ℝ) : ℂ) := by
    rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_left_comm]
    exact congrArg ((r:ℂ) * ·) (h.tag j)
  rw [e]
  exact ray_mul _ (mul_nonneg hr (norm_nonneg _))

theorem add (h : Solid S z y) (k : Solid S z t) : Solid S z (y+t) := by
  refine ⟨fun j hj ↦ by rw [Pi.add_apply,h.off j hj,k.off j hj,zero_add],fun j ↦ ?_⟩
  have e : (y+t) j = val (z j) * ((‖y j‖ + ‖t j‖ : ℝ) : ℂ) := by
    rw [Pi.add_apply,Complex.ofReal_add,mul_add]
    exact congrArg₂ (· + ·) (h.tag j) (k.tag j)
  rw [e]
  exact ray_mul _ (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem pole_mem (hi : i ∈ S) (z : J → Mu m) : Solid S z (pole i (z i)) := by
  refine ⟨fun j hj ↦ pole_off (fun e : j = i ↦ hj (e.symm ▸ hi)) _,fun j ↦ ?_⟩
  by_cases h : j = i
  · rw [h,pole_at,ray,unit_norm,Complex.ofReal_one,mul_one]
  rw [pole_off h]
  exact ray_zero _

end Solid
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFFace
section


/-! # Compact convex coordinates for each fully labeled face -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Face
abbrev C (i : J) (z : J → Mu m) := simplex i z

def region (i : J) (z : J → Mu m) (S : Finset J) : Set (C i z).E :=
  {t | Solid S z ((C i z).representative t)}

theorem closed (i : J) (z : J → Mu m) (S : Finset J) : IsClosed (region i z S) := by
  have t (j : J) : Continuous (fun w : (C i z).E ↦ (C i z).representative w j) :=
    (continuous_apply _).comp (continuous_subtype_val.add continuous_const)
  have e : region i z S =
      {w : (C i z).E | ∀ j, j ∉ S → (C i z).representative w j = 0} ∩
      {w | ∀ j, ray (z j) ((C i z).representative w j)} := by
    ext w
    exact ⟨fun h ↦ ⟨h.off,h.tag⟩,fun h ↦ ⟨h.1,h.2⟩⟩
  rw [e]
  apply IsClosed.inter
  · rw [Set.setOf_forall]
    apply isClosed_iInter
    intro j
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (t j) continuous_const
  rw [Set.setOf_forall]
  exact isClosed_iInter fun j ↦ isClosed_eq (t j)
    (continuous_const.mul (Complex.continuous_ofReal.comp (t j).norm))

theorem bound {w : (C i z).E} (hw : w ∈ region i z S) :
    ‖(C i z).representative w‖ ≤ 1 := by
  have h := Solid.sum hw
  have e : (∑ j, ‖(C i z).representative w j‖) = 1 := Complex.ofReal_injective
    (h.symm.trans (((C i z).unitary w).trans Complex.ofReal_one.symm))
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j ↦ (single_le_sum (f:=fun k ↦ ‖(C i z).representative w k‖)
    (fun _ _ ↦ norm_nonneg _) (mem_univ j)).trans_eq e

theorem compact (i : J) (z : J → Mu m) (S : Finset J) : IsCompact (region i z S) := by
  refine (isCompact_closedBall (0 : (C i z).E) (1 + ‖(C i z).v‖)).of_isClosed_subset
    (closed i z S) ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have t := (norm_sub_le ((C i z).representative w) (C i z).v).trans
    (add_le_add_right (bound hw) _)
  rw [Project.Chart.representative,add_sub_cancel_right] at t
  exact t

theorem convex (i : J) (z : J → Mu m) (S : Finset J) : Convex ℝ (region i z S) := by
  intro w hw t ht a b ha hb h
  have e : (C i z).representative (a • w + b • t) =
      (a : ℂ) • (C i z).representative w + (b : ℂ) • (C i z).representative t := by
    have r (s : ℝ) (x : J → ℂ) : (s:ℂ) • x = s • x :=
      funext fun j ↦ Complex.real_smul.symm
    rw [r,r,Project.Chart.representative,Project.Chart.representative,
      Project.Chart.representative,smul_add,smul_add,add_add_add_comm,←add_smul,h,one_smul]
    rfl
  unfold region
  change Solid _ _ _
  rw [e]
  exact (Solid.scale hw ha).add (Solid.scale ht hb)

theorem included : region i z S ⊆ Section.W (C i z) m := by
  intro w hw
  change 0 < (total m ((C i z).representative w)).re
  rw [Solid.value hw,Complex.ofReal_re]
  exact size_pos ((C i z).raw w).prop

end Face
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFFixed
section


/-! # The chosen sheet of the cover contains the entire face -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Face

theorem root_real {t : ℝ} (ht : 0 < t) : root m ((t:ℂ)^m) = (t:ℂ) := by
  rw [←Complex.ofReal_pow]
  obtain ⟨u,hu,e⟩ := root_pos (m:=m) (pow_pos ht m)
  have h := root_pow ((t^m : ℝ):ℂ) (m:=m)
  rw [e,←Complex.ofReal_pow] at h
  have q := (pow_left_inj₀ hu.le ht.le (NeZero.ne m)).mp (Complex.ofReal_injective h)
  rw [e,q]

theorem lift_pos (w : Section.W (C i z) m) (hw : w.val ∈ region i z S) :
    Solid S z (Section.lift (C i z) w).val := by
  obtain ⟨r,hr,e⟩ := root_pos (m:=m) (size_pos ((C i z).raw w.val).prop (m:=m))
  change Solid S z ((root m (total m ((C i z).representative w.val)))⁻¹ •
    (C i z).representative w.val)
  change root m (size m ((C i z).representative w.val) : ℂ) = _ at e
  rw [Solid.value hw,e,←Complex.ofReal_inv]
  exact Solid.scale hw (inv_pos.mpr hr).le

theorem positive_form (h : Solid S z x.val) : ∃ r : ℝ, 0 < r ∧ form z x.val = (r:ℂ) := by
  refine ⟨_,?_,h.sum⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (notzero x)
  exact sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨j,mem_univ j,norm_pos_iff.mpr hj⟩

theorem lift_iff (w : Section.W (C i z) m) :
    w.val ∈ region i z S ↔ Placed S ∅ z (Section.lift (C i z) w) := by
  rw [←solid_iff]
  refine ⟨lift_pos w,fun h ↦ ?_⟩
  obtain ⟨r,hr,he⟩ := positive_form h
  let y := (C i z).representative w.val
  let a := (root m (total m y))⁻¹
  change form z (a • y) = (r:ℂ) at he
  rw [map_smul,show form z y = 1 from (C i z).unitary _,smul_eq_mul,mul_one] at he
  change Solid S z (a • y) at h
  rw [he] at h
  have t := h.scale (inv_pos.mpr hr).le
  rw [Complex.ofReal_inv,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')] at t
  exact t

theorem to_image (h : Placed S ∅ z x) (i : J) : x ∈ Section.image (C i z) m := by
  have hs := (solid_iff x).mpr h
  obtain ⟨r,hr,he⟩ := positive_form hs
  let y := ((r⁻¹:ℝ) : ℂ) • x.val
  have hy : (C i z).u y = 1 := by
    change form z (((r⁻¹:ℝ) : ℂ) • x.val) = 1
    rw [map_smul,smul_eq_mul,he,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  let w : (C i z).E := ⟨y - (C i z).v,by
    rw [LinearMap.mem_ker,map_sub,hy,(C i z).unit,sub_self]⟩
  have ew : (C i z).representative w = y := sub_add_cancel y _
  have hw : w ∈ region i z S := by
    change Solid S z ((C i z).representative w)
    rw [ew]
    exact hs.scale (inv_pos.mpr hr).le
  refine ⟨⟨w,included hw⟩,?_⟩
  apply Subtype.ext
  change (root m (total m ((C i z).representative w)))⁻¹ • (C i z).representative w = _
  rw [ew]
  unfold y
  rw [total_scale,x.prop,mul_one,root_real (inv_pos.mpr hr),
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hr).ne')]

end Face
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFEndpoint
section


/-! # The singleton supports and their integral orientations -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Face

theorem pole_total (i : J) (a : Mu m) : total m (pole i a) = 1 := by
  rw [total,Fintype.sum_eq_single i (fun j hj ↦ by rw [pole_off hj,zero_pow (NeZero.ne m)]),
    pole_at,unit]

def vertex (i : J) (a : Mu m) : Level m J := ⟨_,pole_total i a⟩

theorem one_slot (x : Level m J) (i : J) (z : J → Mu m) :
    Placed {i} ∅ z x ↔ x = vertex i (z i) := by
  rw [←solid_iff]
  refine ⟨fun h ↦ ?_,fun h ↦ h.symm ▸ Solid.pole_mem (mem_singleton_self i) z⟩
  have off (j : J) (hj : j ≠ i) : x.val j = 0 :=
    h.off j (fun e ↦ hj (mem_singleton.mp e))
  have e := x.prop
  rw [total,Fintype.sum_eq_single i (fun j hj ↦ by rw [off j hj,zero_pow (NeZero.ne m)])] at e
  have n : ‖x.val i‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne m)).mp
    rw [←norm_pow,e,norm_one,one_pow]
  apply Subtype.ext
  funext j
  change x.val j = pole i (z i) j
  by_cases hj : j = i
  · rw [hj,pole_at]
    exact (h.tag i).trans (by rw [n,Complex.ofReal_one,mul_one])
  rw [off j hj,pole_off hj]

theorem zero_mem (hi : i ∈ S) (z : J → Mu m) : (0 : (C i z).E) ∈ region i z S := by
  change Solid S z ((0 : J → ℂ) + pole i (z i))
  rw [zero_add]
  exact Solid.pole_mem hi _

theorem vertex_zero (z : J → Mu m) (i : J) (h : (0 : (C i z).E) ∈ Section.W (C i z) m) :
    Section.lift (C i z) ⟨0,h⟩ = vertex i (z i) :=
  (one_slot _ i z).mp ((lift_iff _).mp (zero_mem (mem_singleton_self i) z))

theorem vertex_of (z : J → Mu m) (i : J) :
    space {i} ∅ z = ({vertex i (z i)}ᶜ : Set (Level m J)) :=
  Set.ext fun x ↦ not_congr (one_slot x i z)

theorem vertex_eq (i : J) (a : Mu m) :
    (system m J).vertex i a = ({vertex i a}ᶜ : Set (Level m J)) := by
  change space {i} ∅ (turn i a) = _
  rw [vertex_of,turn,Pi.mulSingle_eq_same]

theorem local_at {d : ℕ} (hd : 2 * (Fintype.card J - 1) = d+1) (i : J) (a : Mu m) :
    Rel.Concentrated ((system m J).vertex i a) d := by
  let z := turn i a
  have h := included (zero_mem (mem_singleton_self i) z)
  have g := Section.atPoint (C i z) hd ⟨0,h⟩
  rw [vertex_zero z i,show z i = a from Pi.mulSingle_eq_same _ _] at g
  rw [vertex_eq]
  exact g

end Face
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFCells
section


/-! # The actual Milnor-fibre support calculation -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Face

theorem regular (hi : i ∈ S) (z : J → Mu m) : Rel.Regular (space S ∅ z) (space {i} ∅ z) := by
  have h := Local.via (opened S ∅ z) (Section.opened (C i z)).isOpen_range
    (Section.W_open (C i z)) (Section.chart (C i z))
    (zero_mem hi z) (compact i z S) (convex i z S) included
    (fun x ↦ or_iff_not_imp_left.mpr fun e ↦ to_image (not_not.mp e) i)
    (fun w ↦ not_congr (lift_iff w))
  change Rel.Regular (space S ∅ z)
    ({Section.lift (C i z) ⟨0,included (zero_mem hi z)⟩}ᶜ : Set (Level m J)) at h
  rw [vertex_zero] at h
  rw [vertex_of]
  exact h

end Face

theorem cells {d : ℕ} (hd : 2 * (Fintype.card J - 1) = d+1) :
    Cells (system m J) d where
  orientation i a := (Face.local_at hd i a).top
  vanish i a n _ hn := (Face.local_at hd i a).off n hn
  contract hi z n _ := (Face.regular hi z).bij n

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFMove
section


/-! # Projective transformations and their ambient isotopy -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

def moveVec (c : J → Mu m) : C(Vectors J,Vectors J) :=
  ⟨fun x ↦ ⟨twist c x.val,fun h ↦ x.prop (funext fun i ↦
    (mul_eq_zero.mp (congrFun h i)).resolve_left (unit_ne (c i)))⟩,
    ((twist_cont c).comp continuous_subtype_val).subtype_mk _⟩

def move (c : J → Mu m) : C(Projective J,Projective J) where
  toFun := Quot.lift (fun x ↦ Ambient.project (moveVec c x)) (by
    rintro x y ⟨a,ha,h⟩
    apply Project.eq_iff.mpr
    refine ⟨a,ha,funext fun i ↦ ?_⟩
    change val (c i) * y.val i = a * (val (c i)*x.val i)
    rw [h,Pi.smul_apply,smul_eq_mul,mul_left_comm])
  continuous_toFun := by
    apply continuous_quot_lift
    exact Ambient.project.continuous.comp (moveVec c).continuous

theorem moves (c : J → Mu m) (x : Level m J) :
    (project (rotate c x)).val = move c (project x).val := rfl

theorem preserves (c : J → Mu m) : Set.MapsTo (move c) (inner m J) (inner m J) := by
  intro p hp
  obtain ⟨x,rfl⟩ := Project.quotient.surjective p
  apply (inner_iff (moveVec c x)).mpr
  change ‖total m (twist c x.val)‖ < size m (twist c x.val)
  rw [twist_total,twist_size]
  exact (inner_iff x).mp hp

def phase (t : Time) (b : Mu m) : ℂ :=
  Complex.exp (((1:ℂ) - t.val) * Complex.log (val b))

def phases (c : J → Mu m) (t : Time) (x : Vectors J) : Vectors J :=
  ⟨fun i ↦ phase t (c i) * x.val i,fun h ↦ x.prop (funext fun i ↦
    (mul_eq_zero.mp (congrFun h i)).resolve_left (Complex.exp_ne_zero _))⟩

def arc (c : J → Mu m) : C(Time × Vectors J,Projective J) :=
  Ambient.project.comp ⟨fun x ↦ phases c x.1 x.2,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (Complex.continuous_exp.comp ((continuous_const.sub
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul
      continuous_const)).mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))⟩

theorem homotopy (c : J → Mu m) : (move c).Homotopic (ContinuousMap.id _) := by
  apply descendHomotopy Project.quotient.surjective Project.open_map (arc c)
  · intro t x y e
    obtain ⟨a,ha,h⟩ := Project.eq_iff.mp e
    change Ambient.project (phases c t x) = Ambient.project (phases c t y)
    apply Project.eq_iff.mpr
    refine ⟨a,ha,funext fun i ↦ ?_⟩
    change phase t (c i) * y.val i = a * (phase t (c i) * x.val i)
    rw [h,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  · intro x
    change Ambient.project (phases c 0 x) = Ambient.project (moveVec c x)
    apply congrArg Ambient.project
    apply Subtype.ext
    funext i
    change phase 0 (c i) * x.val i = val (c i) * x.val i
    simp [phase,Complex.exp_log (unit_ne _)]
  intro x
  change Ambient.project (phases c 1 x) = Ambient.project x
  apply congrArg Ambient.project
  exact Subtype.ext (funext fun i ↦ by simp [phases,phase])

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFFlow
section


/-! # An equivariant deformation off the labeled join -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

namespace Flow
variable {x : J → ℂ}

/-- The proportion removed is independent of all arguments of the coordinates. -/
def coefficient (m : ℕ) (t : Time) (x : J → ℂ) : ℂ :=
  (t.val:ℂ) * total m x / (size m x : ℂ)

def part (m : ℕ) (t : Time) (x : J → ℂ) (i : J) : ℂ :=
  coefficient m t x * (‖x i ^ m‖ : ℂ)

def multiplier (m : ℕ) (t : Time) (x : J → ℂ) (i : J) : ℂ :=
  1 - part m t x i / x i ^ m

def flow (m : ℕ) (t : Time) (x : J → ℂ) (i : J) : ℂ :=
  root m (multiplier m t x i) * x i

theorem coefficient_norm (t : Time) (hx : x ≠ 0) :
    ‖coefficient m t x‖ = t.val * ‖total m x‖ / size m x := by
  rw [coefficient,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.prop.1,
    Complex.norm_real,Real.norm_of_nonneg (size_pos hx).le]

theorem part_sum (t : Time) (hx : x ≠ 0) :
    (∑ i, part m t x i) = (t.val : ℂ) * total m x := by
  simp only [part,← Finset.mul_sum,← Complex.ofReal_sum]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (size_pos hx (m:=m)).ne')

theorem norm_sum (t : Time) (hx : x ≠ 0) :
    (∑ i, ‖part m t x i‖) = t.val * ‖total m x‖ := by
  simp only [part,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),← Finset.mul_sum]
  rw [coefficient_norm t hx]
  exact div_mul_cancel₀ _ (size_pos hx (m:=m)).ne'

theorem power (t : Time) (x : J → ℂ) (i : J) :
    flow m t x i ^ m = x i ^ m - part m t x i := by
  rw [flow,mul_pow,root_pow,multiplier,sub_mul,one_mul]
  by_cases e : x i ^ m = 0
  · simp [e,part]
  rw [div_mul_cancel₀ _ e]

theorem total_flow (t : Time) (hx : x ≠ 0) :
    total m (flow m t x) = (1 - (t.val:ℂ)) * total m x := by
  rw [total]
  simp only [power,sum_sub_distrib,part_sum t hx,sub_mul,one_mul]
  rfl

theorem size_flow (t : Time) (hx : x ≠ 0) :
    size m x - t.val * ‖total m x‖ ≤ size m (flow m t x) := by
  rw [←norm_sum t hx,size,size,←Finset.sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [power]
  exact norm_sub_norm_le _ _

theorem inside (t : Time) (hx : x ≠ 0) (h : ‖total m x‖ < size m x) :
    ‖total m (flow m t x)‖ < size m (flow m t x) := by
  rw [total_flow t hx,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr t.prop.2)]
  apply lt_of_lt_of_le _ (size_flow t hx)
  linarith

theorem nonzero (t : Time) (hx : x ≠ 0) (h : ‖total m x‖ < size m x) :
    flow m t x ≠ 0 := by
  intro e
  have g := inside t hx h
  rw [e,total_zero,norm_zero] at g
  simpa [size,zero_pow (NeZero.ne m)] using g

end Flow
end Milnor

end BUFM.Singular.Central.Join
end


end
