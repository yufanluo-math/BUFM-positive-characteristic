import CoreBatch00268
import CoreBatch00270
import Positive.IntegralEigenvalue
import Positive.AdelicTranslations
import CoreBatch00278
import CoreBatch00250
import CoreBatch00236
import CoreBatch00253
import CoreBatch00274


-- Positive.OldFactor
section



/-! # Old factors before extracting any simultaneous type -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

open Levels
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F V}
    {R : ProductGroup L ι →* Module.End F W}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V} {w : W}

variable {G : Type u} [Group G] {ρ : G →* Matrix ι ι F} {τ : G}
    {Z₀ : MarkedSet p J} {A : ResidueMaps Z₀ P L}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000
structure OldFactor (A : ResidueMaps Z₀ P L) (k : J)
    (R : ProductGroup L ι →* Module.End F W)
    (ρ : G →* Matrix ι ι F) (τ : G) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  [ut : TopologicalSpace (L k).Fˣ]
  [ug : IsTopologicalGroup (L k).Fˣ]
  n : ℕ
  D : Frame (L k) ι n
  choice : (L k).residueUnits D.unit = A.unit k
  w₀ : F
  B : BorelModel (A.chars.levels ι) k D w₀
  support : D.PrincipalCriterion B.ord B.ne
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  r : localGL L ι k →* Module.End F V
  irr : Frame.IrreducibleSmooth (P := L k) r
  adm : Module.Finite F (FixSpace (r.comp ((A.chars.levels ι).localLevel k).subtype))
  test : SeparatingFactors k R r
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  recip : Weil →* (L k).Fˣ
  tw : Weil →* F
  f : Weil
  u : Weil
  inertia : π u = τ
  uniformizer : recip f = (L k).uniformizer⁻¹
  value : recip u = (L k).unitEmbed D.unit
  unramified : tw u = 1
  comparison : ∀ ψ, D.PrincipalEmbedding B.ord B.ne r ψ →
    Nonempty (Monodromy.Data ρ π (fun i ↦ galoisCharacter B.ord B.ne recip tw n (ψ i)))


attribute [instance] OldFactor.add OldFactor.mod OldFactor.gw

theorem OldFactor.local (C : OldFactor A k R ρ τ)
    (hj : 0 < j) (he : OldEigen (A.chars.levels ι) R w z) (hw : w ≠ 0) :
    OldRealization ρ τ (fun i ↦ z (generator (p^j) (k,i))) := by
  obtain ⟨y,hy,h⟩ := he.local hw C.test
  let B : OldCompatibility (A.chars.levels ι) k ρ τ (fun i ↦ z (generator (p^j) (k,i))) :=
    { zero := C.zero
      top := C.top
      group := C.group
      ut := C.ut
      ug := C.ug
      depth := hj
      n := C.n
      D := C.D
      w := C.w₀
      B := C.B
      support := C.support
      V := C.V
      r := C.r
      irr := C.irr
      adm := C.adm
      v := y
      nonzero := hy
      fixed := h.fixed
      eigen := h.eigen (of_reciprocity A C.choice)
      Weil := C.Weil
      π := C.π
      recip := C.recip
      tw := C.tw
      f := C.f
      u := C.u
      inertia := C.inertia
      uniformizer := C.uniformizer
      value := C.value
      unramified := C.unramified
      comparison := C.comparison }
  exact .localFactor (S := A.chars.levels ι) (k := k) inferInstance
    (show Nonempty (OldCompatibility (A.chars.levels ι) k ρ τ _) from ⟨B⟩)

end BUFM.Control.Panel

end
end


-- Positive.FiniteScalar
section



/-! # A central eigenvalue on a nonzero finite-level form -/
noncomputable section
namespace BUFM.Control.Adeles
open Module
universe u v w
set_option maxHeartbeats 1200000

variable {G M Y F V W Δ J : Type u} [Group G] [Field F]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    {P : Level M Y} [CommGroup Δ] [MulAction Δ Y]
    {R : G →* Module.End F W} {r : G →* Module.End F V}
    {τ : G → M → M} {y : Y → F} {v : W} {T : Translates M} {a : F}

/-- The function descends to a finite quotient. No assertion that the
translation itself descends to that quotient is needed. -/
theorem periodic_scalar [Finite Y] (τ : M → M) (hy : y ≠ 0) (ha : a ≠ 0)
    (he : ∀ m, y (P.π (τ m)) = a * y (P.π m)) :
    ∃ n : ℕ, 0 < n ∧ a^n = 1 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hy
  obtain ⟨m,rfl⟩ := P.onto z
  change y (P.π m) ≠ 0 at hz
  have hf (n : ℕ) : y (P.π (τ^[n] m)) = a^n * y (P.π m) := by
    induction n with
    | zero => rw [Function.iterate_zero_apply,pow_zero,one_mul]
    | succ n ih => rw [Function.iterate_succ_apply',he,ih,pow_succ',mul_assoc]
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ P.π (τ^[n] m))
  have prod : a^i * y (P.π m) = a^j * y (P.π m) :=
    (hf i).symm.trans ((congrArg y h).trans (hf j))
  have hp := mul_right_cancel₀ hz prod
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact ⟨j-i,by omega,by rw [pow_sub₀ _ ha hi.le,hp,mul_inv_cancel₀ (pow_ne_zero _ ha)]⟩
  exact ⟨i-j,by omega,by rw [pow_sub₀ _ ha hi.le,hp,mul_inv_cancel₀ (pow_ne_zero _ ha)]⟩

theorem integral_of_period (O : Type u) [CommRing O] [Algebra O F]
    {d : ℕ} (hd : 0 < d) (ha : a^d = 1) : IntegralUnit O a := by
  have h : IsIntegral O (1 : F) := by simpa using (show IsIntegral O (algebraMap O F 1) from isIntegral_algebraMap)
  refine ⟨?_,IsIntegral.of_pow hd (ha.symm ▸ h),IsIntegral.of_pow hd ?_⟩
  · rintro rfl
    rw [zero_pow hd.ne'] at ha
    exact zero_ne_one ha
  rw [inv_pow,ha,inv_one]
  exact h

end BUFM.Control.Adeles

end
end


-- Positive.SteinbergSummand
section




/-! # The open flag vector in a global Steinberg summand -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

/-- The induction model at the Iwahori level. The fixed part is defined
before twisting by the unramified determinant character. -/
def sectionAt (W : C.Shape) (f : C.GroupAt → F) : Prop :=
  (∀ b ∈ C.Borel, ∀ g, f (b*g) = f g) ∧
    ∀ k ∈ allFactors W.K, ∀ g, f (g*k) = f g

omit [Fintype C.V] in
theorem Shape.standard_section (W : C.Shape) : sectionAt W (C.standard F) := by
  constructor
  · intro b hb g
    rw [standard,flag,flag,Steinberg.left hb]
  intro k hk g
  rw [standard,flag,flag,Steinberg.invariant W.step.2.left W.contained hk]

/-- Restrict an equivariant map from the twisted induced representation
onto an embedded copy of its Steinberg quotient to the invariant space.
The linear map can be extended off the smooth space by linear algebra.
The kernel bound is only required for the invariant vectors. -/
structure SteinbergSummand (W : C.Shape) (P : Level M Y) (S : Set (Y → F)) where
  η : C.UnitsAtAll →* F
  ϕ : (C.GroupAt → F) →ₗ[F] (M → F)
  descends : ∀ f, sectionAt W f → ∃ y ∈ S, ∀ m, ϕ f m = y (P.π m)
  kernel : ∀ f, sectionAt W f → ϕ f = 0 → f ∈ relations F C.reps C.sign
  equiv : ∀ f, sectionAt W f → ∀ g m,
    ϕ (lineAction η g f) m = ϕ f (g⁻¹ • m)

namespace SteinbergSummand
variable (D : SteinbergSummand W P S)

theorem realization [CharZero F] :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ m, D.ϕ (C.standard F) m = y (P.π m) := by
  obtain ⟨y,hy,h⟩ := D.descends (C.standard F) W.standard_section
  refine ⟨y,hy,?_,h⟩
  rintro rfl
  exact W.nonzero_flag (F := F) (D.kernel _ W.standard_section (funext h))

theorem ordinary (ht : Lists (allFactors C.N) C.s T)
    (h : ∀ m, D.ϕ (C.standard F) m = y (P.π m)) :
    Eigen P T y (D.η (C.determinant C.s)) := by
  obtain ⟨I,_,R,rfl⟩ := ht
  intro m
  have he := congrArg D.ϕ (W.positive D.η R)
  rw [map_sum,map_smul] at he
  have hx := congrFun he m
  rw [Finset.sum_apply,Pi.smul_apply,h,smul_eq_mul] at hx
  rw [← hx]
  exact sum_congr rfl fun i _ ↦ by
    rw [D.equiv _ W.standard_section,h]; rfl

end SteinbergSummand

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SteinbergPeriod
section



/-! # The Steinberg eigenvalue is a unit by periodicity of the central action -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

namespace SteinbergSummand
variable (D : SteinbergSummand W P S)

theorem central_value (h : ∀ m, D.ϕ (C.standard F) m = y (P.π m)) (g : C.GroupAt) (m : M) :
    y (P.π ((C.scalarPoint g)⁻¹ • m)) =
      D.η (C.determinant g) ^ Fintype.card C.ι * y (P.π m) := by
  rw [← h,← D.equiv _ W.standard_section,central_power,map_smul,Pi.smul_apply,h,smul_eq_mul]

theorem unit [Finite Y] [Nonempty C.ι] (O : Type u) [CommRing O] [Algebra O F]
    (hy : y ≠ 0) (h : ∀ m, D.ϕ (C.standard F) m = y (P.π m)) (g : C.GroupAt) :
    IntegralUnit O (D.η (C.determinant g)) := by
  have hg := ((Group.isUnit (C.determinant g)).map D.η).ne_zero
  obtain ⟨n,hn,he⟩ := periodic_scalar (P := P) (fun m ↦ (C.scalarPoint g)⁻¹ • m) hy
    (pow_ne_zero _ hg) (D.central_value h g)
  rw [← pow_mul] at he
  exact integral_of_period O (Nat.mul_pos Fintype.card_pos hn) he

variable {E I : Type u} [DecidableEq E] {Z : E → Type u} {R : Representatives M I}
    {α : I → E → ℕ → F} {B : FiniteSpectrum Y E Z F} {i : E}

theorem eigen [CharZero F] [Finite Y] [Nonempty C.ι] (O : Type u) [CommRing O] [Algebra O F]
    (L : SteinbergSummand W P (Set.range (B.inc i))) (hs : B.Good P R α)
    (ht : Lists (allFactors C.N) C.s R.positive) :
    ∃ (y : Y → F) (d : F), y ≠ 0 ∧ IntegralUnit O d ∧ Eigen P R.positive y d ∧
      ∀ j k, Eigen P (R.good j k) y (α j i k) := by
  obtain ⟨y,⟨v,rfl⟩,hn,hy⟩ := L.realization
  exact ⟨_,_,hn,L.unit O hn hy _,L.ordinary ht hy,fun j k ↦ hs j i k v⟩
end SteinbergSummand

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SteinbergQuotient
section



/-! # The smooth Steinberg quotient for the product of the local groups -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

open Jacquet.Series
variable [TopologicalSpace C.GroupAt] {f : C.GroupAt → F}

def reflection (C : Grid.{u}) (v : C.V) (i j : C.ι) : C.Weyl :=
  fun t ↦ if t = v then Equiv.swap i j else 1

omit [TopologicalSpace C.GroupAt] in
theorem reflection_sign (v : C.V) {i j : C.ι} (hi : i < j) :
    C.sign (C.reflection v i j) = -1 := by
  change ∏ t, Equiv.Perm.sign (C.reflection v i j t) = _
  rw [prod_eq_single_of_mem v (mem_univ _)]
  · simp [reflection,Equiv.Perm.sign_swap hi.ne]
  intro a _ ha
  simp [reflection,ha]

/-- The parabolic obtained by forgetting a single step of the flag. -/
def forgetStep (C : Grid.{u}) (v : C.V) (i j : C.ι) :=
  Subgroup.closure (insert (C.reps (C.reflection v i j)) (C.Borel : Set C.GroupAt))

abbrev flags (C : Grid.{u}) [TopologicalSpace C.GroupAt] (F : Type u) [Field F] :=
  induced (1 : C.Borel →* F)

def pullbacks (C : Grid.{u}) [TopologicalSpace C.GroupAt] (F : Type u) [Field F] :
    Submodule F (C.flags F) :=
  Submodule.span F {f | ∃ (v : C.V) (i j : C.ι), i ⋖ j ∧
    ∀ a ∈ C.forgetStep v i j, ∀ g, f.val (a*g) = f.val g}

abbrev special (C : Grid.{u}) [TopologicalSpace C.GroupAt] (F : Type u) [Field F] :=
  C.flags F ⧸ C.pullbacks F

theorem in_relations {x : C.flags F} (h : x ∈ C.pullbacks F) :
    x.val ∈ relations F C.reps C.sign := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,i,j,hij,hb⟩ := hy
    exact Submodule.subset_span ⟨C.reflection v i j,reflection_sign v hij.1,
      hb _ (Subgroup.subset_closure (Set.mem_insert _ _))⟩
  | zero => exact (relations F C.reps C.sign).zero_mem
  | add _ _ _ _ ha hb => exact (relations F C.reps C.sign).add_mem ha hb
  | smul c _ _ ha => exact (relations F C.reps C.sign).smul_mem c ha

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SteinbergAction
section


/-! # Right translations on the smooth flag quotient -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

open Jacquet.Series
variable [TopologicalSpace C.GroupAt] {f : C.GroupAt → F}

variable [IsTopologicalGroup C.GroupAt]

omit [Fintype C.V]

def onFlags (η : C.UnitsAtAll →* F) : C.GroupAt →* Module.End F (C.flags F) where
  toFun g := η (C.determinant g) • action (1 : C.Borel →* F) g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem onFlags_value (η : C.UnitsAtAll →* F) (g : C.GroupAt) (x : C.flags F) :
    (onFlags η g x).val = lineAction η g x.val := rfl

theorem stable_pullbacks (η : C.UnitsAtAll →* F) (g : C.GroupAt) :
    C.pullbacks F ≤ (C.pullbacks F).comap (onFlags η g) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨v,i,j,h,ha⟩
  apply Submodule.mem_comap.mpr
  refine Submodule.subset_span ⟨v,i,j,h,fun a hb t ↦ ?_⟩
  change η (C.determinant g) * x.val (a*t*g) = η (C.determinant g) * x.val (t*g)
  rw [mul_assoc,ha _ hb]

def onSpecial (η : C.UnitsAtAll →* F) : C.GroupAt →* Module.End F (C.special F) where
  toFun g := (C.pullbacks F).mapQ (C.pullbacks F) (onFlags η g) (stable_pullbacks η g)
  map_one' := by
    apply LinearMap.ext
    rintro x
    obtain ⟨t,rfl⟩ := (C.pullbacks F).mkQ_surjective x
    change (C.pullbacks F).mkQ (onFlags η 1 t) = _
    rw [map_one,Module.End.one_apply]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨t,rfl⟩ := (C.pullbacks F).mkQ_surjective x
    change (C.pullbacks F).mkQ (onFlags η (g*h) t) = _
    rw [map_mul,Module.End.mul_apply]
    rfl

theorem special_mk (η : C.UnitsAtAll →* F) (g : C.GroupAt) (x : C.flags F) :
    onSpecial η g ((C.pullbacks F).mkQ x) = (C.pullbacks F).mkQ (onFlags η g x) := rfl

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SteinbergEmbedding
section




/-! # A copy of the Steinberg quotient in the automorphic representation -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

open Jacquet.Series
variable [TopologicalSpace C.GroupAt] {f : C.GroupAt → F}

variable [IsTopologicalGroup C.GroupAt]

variable {H : Type u} [Group H] [MulAction H M] {U : Subgroup H}
open Topology Filter

omit [Fintype C.V]

structure Copy (F : Type u) [Field F] (W : C.Shape) (M : Type u) [MulAction C.GroupAt M]
    [MulAction H M] (U : Subgroup H) where
  η : C.UnitsAtAll →* F
  trivial : ∀ k ∈ allFactors W.K, η (C.determinant k) = 1
  opn : IsOpen (allFactors W.K : Set C.GroupAt)
  model : ActionModel (fun g (m : M) ↦ g⁻¹ • m) (onSpecial η)
  away : ∀ (u : U) x m, model.f x (u.val • m) = model.f x m

namespace Copy
variable (D : Copy F W M U)

def space (P : Level M Y) : Set (Y → F) := {y | ∃ x, D.model.Over P x y}

include D in
theorem smooth (hf : sectionAt W f) : f ∈ C.flags F := by
  refine ⟨fun b g ↦ ?_,?_⟩
  · rw [hf.1 _ b.prop,MonoidHom.one_apply,one_mul]
  exact Filter.eventually_of_mem (D.opn.mem_nhds (allFactors W.K).one_mem) (fun g hg ↦ hf.2 g hg)

theorem fixed (x : C.flags F) (h : sectionAt W x.val) (g : allFactors W.K) :
    onSpecial D.η g.val ((C.pullbacks F).mkQ x) = (C.pullbacks F).mkQ x := by
  rw [special_mk]
  apply congrArg
  apply Subtype.ext
  funext t
  change D.η (C.determinant g.val) * x.val (t*g.val) = _
  rw [D.trivial _ g.prop,one_mul,h.2 _ g.prop]

theorem descends (a : ProductCosets P (allFactors W.K) U) (x : C.flags F)
    (h : sectionAt W x.val) :
    ∃ y, D.model.Over P ((C.pullbacks F).mkQ x) y := by
  refine ⟨fun y ↦ D.model.f ((C.pullbacks F).mkQ x) (P.sectionAt y),fun m ↦ ?_⟩
  obtain ⟨g,u,e⟩ := (a.equal m (P.sectionAt (P.π m))).mp (P.at_point _).symm
  dsimp only
  rw [← e,D.away,← D.model.translate g.val,D.fixed _ h]
end Copy

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SteinbergAtLevel
section


/-! # From a global copy to the open flag at a finite level -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

open Jacquet.Series
variable [TopologicalSpace C.GroupAt] {f : C.GroupAt → F}

variable [IsTopologicalGroup C.GroupAt]

variable {H : Type u} [Group H] [MulAction H M] {U : Subgroup H}
open Topology Filter

namespace Copy
variable (D : Copy F W M U)

omit [Fintype C.V] in
theorem extension :
    ∃ ϕ : (C.GroupAt → F) →ₗ[F] (M → F), ∀ x : C.flags F,
      ϕ x.val = D.model.f ((C.pullbacks F).mkQ x) := by
  obtain ⟨q,hq⟩ := LinearMap.exists_extend (p := C.flags F)
    (D.model.f.comp (C.pullbacks F).mkQ)
  exact ⟨q,fun x ↦ LinearMap.congr_fun hq x⟩

theorem at_level (a : ProductCosets P (allFactors W.K) U) :
    Nonempty (SteinbergSummand W P (D.space P)) := by
  obtain ⟨q,hq⟩ := D.extension
  refine ⟨D.η,q,fun f hf ↦ ?_,fun f hf h ↦ ?_,fun f hf g m ↦ ?_⟩
  · let x : C.flags F := ⟨f,D.smooth hf⟩
    obtain ⟨y,hy⟩ := D.descends a x hf
    refine ⟨y,⟨_,hy⟩,fun m ↦ ?_⟩
    exact (congrFun (hq x) m).trans (hy m)
  · let x : C.flags F := ⟨f,D.smooth hf⟩
    have he : (C.pullbacks F).mkQ x = 0 := by
      apply D.model.faithful
      rw [map_zero,← hq]
      exact h
    exact in_relations (x:=x) ((Submodule.Quotient.mk_eq_zero _).mp he)
  let x : C.flags F := ⟨f,D.smooth hf⟩
  change q (onFlags D.η g x).val m = q x.val (g⁻¹ • m)
  rw [hq,hq,← special_mk,D.model.translate]

theorem packet [Finite Y] [CharZero F] [Nonempty C.ι] (O : Type u) [CommRing O] [Algebra O F]
    (a : ProductCosets P (allFactors W.K) U) (h : Lists (allFactors C.N) C.s T) :
    ∃ (y : Y → F) (d : F), y ∈ D.space P ∧ y ≠ 0 ∧ IntegralUnit O d ∧ Eigen P T y d := by
  obtain ⟨v⟩ := D.at_level a
  obtain ⟨y,hy,hn,he⟩ := v.realization
  exact ⟨y,_,hy,hn,v.unit O hn he C.s,v.ordinary h he⟩

end Copy

end BUFM.Control.Adeles.Grid

end
end


-- Positive.TheOrdinarySteinbergVectorAtAllRefiningLevels
section


/-! # The ordinary Steinberg vector and the trivial action of the initial level on its pullbacks -/

noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F] [CharZero F]
    {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    [Fintype C.V] [Finite Y] [Nonempty C.ι]
    [TopologicalSpace C.GroupAt] [IsTopologicalGroup C.GroupAt]
    {H : Type u} [Group H] [MulAction H M] {U : Subgroup H}
/-- One eigenvector with one integral unit eigenvalue at every refining level.
The pullback is fixed under the full old subgroup, including the unit
diamonds even when the finer level does not contain them. -/
theorem Copy.ordinary_pullbacks (D : Copy F W M U)
    (O : Type u) [CommRing O] [Algebra O F]
    (a : ProductCosets P (allFactors W.K) U) :
    ∃ (y : Y → F) (d : F), y ∈ D.space P ∧ y ≠ 0 ∧ IntegralUnit O d ∧
      ∀ {Y' : Type u} (Q : Level M Y') (f : Y' → Y), P.Compatible Q f →
        (y ∘ f) ≠ 0 ∧
        (∀ t ∈ allFactors W.K, ∀ m : M, (y ∘ f) (Q.π (t⁻¹ • m)) = (y ∘ f) (Q.π m)) ∧
        ∀ T, Lists (allFactors C.N) C.s T → Eigen Q T (y ∘ f) d := by
  obtain ⟨v⟩ := D.at_level a
  obtain ⟨y,hy,hn,he⟩ := v.realization
  refine ⟨y,_,hy,hn,v.unit O hn he C.s,?_⟩
  intro Y' Q f hf
  refine ⟨?_,?_,?_⟩
  · intro h
    apply hn
    ext i
    obtain ⟨m,rfl⟩ := P.onto i
    rw [← hf]
    exact congrFun h (Q.π m)
  · intro t ht m
    rw [Function.comp_apply,Function.comp_apply,hf,hf]
    exact congrArg y (a.fixed m ⟨t,ht⟩)
  · intro T hT m
    unfold Level.Compatible at hf
    simp only [Function.comp_apply,hf]
    exact v.ordinary hT he m

end BUFM.Control.Adeles.Grid

end
end


-- Positive.OrdinaryFromColumns
section


/-! # Extending the finite weight character on a simultaneous ordinary summand -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}


variable {J₀ : Type u}
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {B : ∀ i, J₀ → Module.End K (T i → K)}

omit [Fact p.Prime] [Fintype J]
    [DecidableEq ιw] [Fintype Ω] [Fintype ιw] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] [Fintype Y]
    [DecidableEq Y]

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem matrix_of_end {i : E} {u : Module.End O (Y → O)}
    (h : ∃ M : Module.End K (T i → K), ∀ x, V₀ i (u x) = M (V₀ i x)) :
    ∃ M : Matrix (T i) (T i) K, ∀ x, V₀ i (u x) = M *ᵥ V₀ i x := by
  obtain ⟨M,hM⟩ := h
  refine ⟨LinearMap.toMatrix' M,?_⟩
  intro x
  rw [hM,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']

theorem FamilyOfColumns.summand (h : FamilyOfColumns D φ C t₀ V₀ α P₁ At B)
    (hl : ∀ z r u, P₁ z r u → (∀ k, IntegralUnit O (u k)) →
      P (Patch.Coefficients.extend (algebraMap O K) z) r)
    (i : E) (v : T i → K) (hv : v ∈ Submodule.span K (Set.range (V₀ i))) (hn : v ≠ 0)
    (he : ∀ k, ∃ c : K, B i k v = c • v ∧ IntegralUnit O c) :
    Nonempty (OrdinarySummand D φ C t₀ V₀ α P At i) := by
  choose u hu hk using he
  obtain ⟨L⟩ := h i v hv hn u hu hk
  refine ⟨{ w := Patch.Coefficients.extend (algebraMap O K) L.z
            r := L.r
            scalar := fun x ↦ extend_inc _ _ x
            weight := ?_
            monomial := fun g ↦ matrix_of_end (L.monomial g)
            units := fun g ↦ matrix_of_end (L.units g)
            satake := L.satake
            row := hl _ _ _ L.row hk
            localAt := L.localAt }⟩
  intro g f
  rw [L.weight]
  exact congrArg (fun c : K ↦ c • V₀ i f) (extend_of (algebraMap O K) L.z g).symm

end Cover
end BUFM.Control

end
end


-- Positive.QuotientTower
section


/-! # Finite quotients before the ordinary or residual projections -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}

inductive QuotientTower (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀) (D : GoodLabels I O) (φ : I → G)
    {J₀ : Type u} (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) : Prop
  | levels {A₁ L₀ L X Y Z W E : Type u} [CommGroup A₁] [Group W]
      [MulAction A₁ L₀] [MulAction A₁ L]
      [MulAction (Factors ιw Ω p a) L] [MulAction (Factors ιw Ω p a) X]
      [MulAction (Factors ιw Ω p a) Y] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
      [Fintype L₀] [DecidableEq L₀] [Fintype L] [DecidableEq L]
      [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
      {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
      {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}
      {l : Length W} {C : Coweights p j l (J × ι) O}
      {t₀ : W → Module.End O (Y → O)} {r₁ : WeylGroup J ι →* W}
      {QY : Level M₀ Y} {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀}
      {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)} {α : I → E → ℕ → K}
      (A₀ : AuxiliaryQuotient R₀ QY C t₀ r₁ Q L Z)
      (R : Cover A₁ (Factors ιw Ω p a) L₀ L)
      (hY : Effective R₀ QY)
      (qx : QX.Compatible QY Q.π) (ql : QL.Compatible QX A₀.level.forget)
      (q₀ : QL₀.Compatible QL R.π)
      (ex : Effective R₀ QX) (el : Effective R₀ QL) (e₀ : Effective R₀ QL₀)
      (ep : R₀.Normalized QY (Factors ιw Ω p a))
      (d : Lowering R₀ base QL₀)
      (hd : ∀ x, (∀ i, V₀ i x = 0) → x = 0)
      (ht : ∀ z i k x, V₀ i ((R₀.good z k).op QY x) = α z i k • V₀ i x)
      {U₀ : J₀ → Translates M₀}
      (hu : PositiveFamily QY R₀.positive U₀) {B : ∀ i, J₀ → Module.End K (T i → K)}
      (hb : ∀ i k x, B i k (V₀ i x) = V₀ i ((U₀ k).op QY x))
      (ho : FamilyOfColumns D φ C t₀ V₀ α P₁ At B)

end Cover
end BUFM.Control

end
end


-- Positive.ProjectQuotients
section


/-! # From uncut quotient spectra to the projected tower -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}


variable {J₀ : Type u}
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}

theorem QuotientTower.tower [IsAlgClosed K]
    (h : QuotientTower p j a ιw Ω R₀ base D φ P₁ At)
    (hg : R₀.Disjoint) (first : Formulas R₀ base H₄)
    (hl : ∀ z r u, P₁ z r u → (∀ k, IntegralUnit O (u k)) →
      P (Patch.Coefficients.extend (algebraMap O K) z) r) :
    Tower p j a ιw Ω H₄ D φ P At := by
  cases h with
  | levels A₀ R hY qx ql q₀ ex el e₀ ep d hd ht hu hb ho =>
    exact Tower.from_quotients A₀ R first hY hg qx ql q₀ ex el e₀ ep d hd ht hu hb
      (ho.summand hl)

end Cover
end BUFM.Control

end
end
