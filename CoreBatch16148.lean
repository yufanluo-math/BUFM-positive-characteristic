import CoreBatch16125
import CoreBatch10029
import CoreBatch16144
import Mathlib.Topology.MetricSpace.Contracting


-- RedICRealization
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
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [AddCommGroup V] [Module C.{u} V]

variable {i : V →ₗ[C.{u}] BSpace G}

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set G} {ψ : G → ℂ}

open MeasureTheory
open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity
variable {a : H →* G} {ρ : H →* Module.End C.{u} V}
    {I : Type u} {b : I → ℝ → G} {d : I → Module.End C.{u} V}

theorem finite_translate (hf : ∀ x, ∃ D : Submodule C.{u} V, FiniteDimensional C.{u} D ∧
    ∀ k, ρ k x ∈ D) (x : V) :
    FiniteDimensional C.{u} ↥(translates ρ (Submodule.span C.{u} {x})) := by
  obtain ⟨D,hD,hd⟩ := hf x
  have h : translates ρ (Submodule.span C.{u} {x}) ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul]
    exact D.smul_mem _ (hd _)
  exact Submodule.finiteDimensional_of_le h

theorem realization (A : FunctionalUniqueness a U ψ)
    (hc : Continuous a) (h : Integrated i) (hi : Function.Injective i)
    (hk : ∀ k x, i (ρ k x) = shift G (a k) (i x))
    (hf : ∀ x, ∃ D : Submodule C.{u} V, FiniteDimensional C.{u} D ∧ ∀ k, ρ k x ∈ D)
    (ha : ∀ D : Submodule C.{u} V, ∀ hD : SimplePart ρ D,
      FiniteDimensional C.{u} D → finiteMultiplicity hD.2.1 ⊤)
    (hb : ∀ j x, HasDerivAt (fun t ↦ shift G (b j t) (i x)) (i (d j x)) 0)
    (hj : ∀ M, Preserved ρ M → (∀ j, ∀ x ∈ M, d j x ∈ M) → M = ⊥ ∨ M = ⊤)
    (hu : pairTranslation U ψ i) (hn : ∃ x g, (i x g).2 ≠ 0) :
    ∃ c : ℂ, ∀ x g, (i x g).1 = c * (i x g).2 := by
  have he : Core (E:=completion i) (h.action.comp a) ρ (embed i) :=
    { strong := fun x ↦ (h.motion.strong x).comp hc
      isometry := fun g x ↦ h.motion.isometry (a g) x
      injective := fun _ _ e ↦ hi (congrArg (fun y : completion i ↦ y.val) e)
      dense := dense_embed i
      equivariant := fun k x ↦ Subtype.ext (hk k x)
      finite := finite_translate hf
      types := ha }
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hs := from_derivatives (E:=completion i) (π:=h.action) a he b d
    (fun j x ↦ h.derivative _ _ _ (hb j x)) hj
  exact functional_pair A h hs he.admissible hu hn

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedIDPull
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

variable {G' H' : Type u} [Group G'] [Group H'] [TopologicalSpace G']
    [IsTopologicalGroup G'] 

open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity

theorem precomp_preserved {ρ : H' →* Module.End C.{u} E}
    (q : H →* H') (hq : Function.Surjective q) (M : Submodule C.{u} E) :
    Preserved (ρ.comp q) M ↔ Preserved ρ M := by
  constructor
  · intro h k
    obtain ⟨g,rfl⟩ := hq k
    exact h g
  exact fun h g ↦ h _

theorem precomp_compact {ρ : H' →* Module.End C.{u} E}
    (q : H →* H') (hq : Function.Surjective q) (h : CompactAdmissible ρ) :
    CompactAdmissible (ρ.comp q) := by
  intro D hD hf
  have hs : SimplePart ρ D :=
    ⟨hD.1,(precomp_preserved q hq _).mp hD.2.1,fun U hu hp ↦
      hD.2.2 _ hu ((precomp_preserved q hq _).mpr hp)⟩
  haveI : FiniteDimensional C.{u} (homs hs.2.1 ⊤) := h D hs hf
  have hle : homs hD.2.1 ⊤ ≤ homs hs.2.1 ⊤ := by
    intro f hf'
    refine ⟨fun k z ↦ ?_,hf'.2⟩
    obtain ⟨a,rfl⟩ := hq k
    exact hf'.1 a z
  exact Submodule.finiteDimensional_of_le hle

theorem FunctionalUniqueness.pull {a : H →* G} {a' : H' →* G'} {U' : Set G'} {ψ' : G' → ℂ}
    (A : FunctionalUniqueness a U ψ) (p : G →* G') (q : H →* H')
    (hp : Function.Surjective p) (hq : Function.Surjective q) (hc : Continuous p)
    (he : p.comp a = a'.comp q)
    (hu : ∀ b ∈ U, p b ∈ U') (hψ : ∀ b ∈ U, ψ' (p b) = ψ b) :
    FunctionalUniqueness a' U' ψ' := by
  intro F _ _ _ π hm hir had f g hf hg hn
  have hm' : Motion (π.comp p) :=
    ⟨fun x ↦ (hm.strong x).comp hc,fun x ↦ hm.isometry _⟩
  have hir' : Irreducible (π.comp p) := by
    intro M hM
    apply hir M
    intro k
    obtain ⟨u,rfl⟩ := hp k
    exact hM u
  have had' : CompactAdmissible ((π.comp p).comp a) := by
    have e : (π.comp p).comp a = (π.comp a').comp q :=
      congrArg (fun t : H →* G' ↦ π.comp t) he
    rw [e]
    exact precomp_compact q hq had
  refine A _ hm' hir' had' f g ?_ ?_ hn
  · intro b hb x
    rw [MonoidHom.comp_apply,hf _ (hu b hb),hψ b hb]
  intro b hb x
  rw [MonoidHom.comp_apply,hg _ (hu b hb),hψ b hb]

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedIEExtend
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm Set TopologicalSpace Energy
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

open scoped BoundedContinuousFunction
variable {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module C.{u} V]
    {i : V →ₗ[C.{u}] BSpace G}

abbrev Shifts (i : V →ₗ[C.{u}] BSpace G) (S : Set G) :=
  Tame (fun g => shift G g) (range i) S

lemma Integrated.of_tame [BaireSpace G] (S : Set G) (hS : Shifts i S)
    (hg : Submonoid.closure S = ⊤) : Integrated i := by
  have mul (g k : G) (x : BSpace G) : shift G (g*k) x = shift G g (shift G k x) := by
    rw [map_mul];rfl
  have H : Shifts i univ := hS.generate (fun x => by rw [map_one];rfl)
    mul (fun g => (shift_isometry g).continuous) hg
  constructor
  · intro g x
    exact (H _ (mem_range_self x)).1 ⟨g,mem_univ _,rfl⟩
  intro x
  have hs := (H _ (mem_range_self x)).2
  rw [image_univ] at hs
  apply Energy.strong (π := fun g => shift G g) mul shift_isometry hs
  intro z r hr
  have eq : {g | dist (shift G g (i x)) z ≤ r} =
      ⋂ y : G, {g | ‖(i x) (y*g) - z y‖ ≤ r} := by
    ext g
    rw [mem_setOf_eq, dist_eq_norm, BoundedContinuousFunction.norm_le hr.le,
      mem_iInter]
    rfl
  rw [eq]
  exact isClosed_iInter fun y => isClosed_le
    (((i x).continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
    continuous_const

def Integrated.extend (h : Integrated i) : Extension i where
  E := completion i
  topology := inferInstance
  additive := inferInstance
  module := inferInstance
  core := embed i
  dense := dense_embed i
  evaluation := { toFun := Subtype.val
                  map_add' := by intros;rfl
                  map_smul' := by intros;rfl }
  continuous := continuous_subtype_val
  agree := fun _ => rfl
  orbit := h.action
  strong := h.motion.strong
  equivariant := fun _ _ => rfl

def translate (g : G) : BSpace G →L[ℝ] BSpace G :=
  ((shift G g).restrictScalars ℝ).mkContinuous 1 fun y => by
    change ‖shift G g y‖ ≤ _
    rw [shift_norm,one_mul]

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end


end


-- RedIEMotions
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm Set TopologicalSpace Energy
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

open scoped BoundedContinuousFunction
variable {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module C.{u} V]
    {i : V →ₗ[C.{u}] BSpace G}

variable {I : Type*} [Fintype I]
    [Module ℝ V] [IsScalarTower ℝ C.{u} V]

lemma model_of_generator (p : I → ℝ → G) (D : I → End ℝ V)
    (ho : ∀ j, p j 0 = 1) (hm : ∀ j t s, p j (t+s) = p j t * p j s)
    (hd : ∀ j x, HasDerivAt (fun t => shift G (p j t) (i x)) (i (D j x)) 0) :
    Energy.Model D (i.restrictScalars ℝ) (fun j t => translate (p j t)) := by
  constructor
  · intro j y
    change shift G (p j 0) y = y
    rw [ho, map_one];rfl
  · intro j t y
    exact shift_norm (p j t) y
  · intro j x t
    have h := (translate (p j t)).hasFDerivAt.comp_hasDerivAt 0 (hd j x)
    have h' := h.scomp_of_eq t ((hasDerivAt_id t).add_const (-t))
      (show 0 = id t + -t from (add_neg_cancel t).symm)
    rw [one_smul] at h'
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards with s
    change shift G (p j s) (i x) =
      shift G (p j t) (shift G (p j (s + -t)) (i x))
    rw [← Module.End.mul_apply, ← map_mul, ← hm, show t + (s + -t) = s by ring]

theorem shifts_of_seed (p : I → ℝ → G) (D : I → End ℝ V)
    (ho : ∀ j, p j 0 = 1) (hm : ∀ j t s, p j (t+s) = p j t * p j s)
    (hd : ∀ j x, HasDerivAt (fun t => shift G (p j t) (i x)) (i (D j x)) 0)
    (hs : ∀ x, Seed D x) :
    Shifts i (⋃ j, range (p j)) := by
  have H := model_of_generator p D ho hm hd
  apply Tame.iUnion
  intro j y hy
  obtain ⟨x,rfl⟩ := hy
  rw [← range_comp]
  constructor
  · rintro _ ⟨t,rfl⟩
    exact H.integrate x (hs x) j t
  apply isSeparable_range
  exact continuous_iff_continuousAt.mpr fun t => (H.generator j x t).continuousAt

theorem shifts_of_finite (S : Set G)
    (h : ∀ x, ∃ F : Submodule C.{u} V, FiniteDimensional C.{u} F ∧
      ∀ g ∈ S, ∃ y ∈ F, i y = shift G g (i x)) : Shifts i S := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨F,hF,hg⟩ := h x
  let T := (F.map i).restrictScalars ℂ
  haveI : FiniteDimensional ℂ T := FiniteDimensional.trans ℂ C.{u} (F.map i)
  letI := FiniteDimensional.proper_rclike ℂ T
  have he : (fun g => shift G g (i x)) '' S ⊆ T := by
    rintro _ ⟨g,hg',rfl⟩
    exact hg g hg'
  refine ⟨he.trans ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact subset_closure (mem_range_self z)
  have hS := isSeparable_range (continuous_subtype_val (p := fun z => z ∈ T))
  exact hS.mono (fun z hz => ⟨⟨z,he hz⟩,rfl⟩)

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end


end


-- RedDOffPole
section


/-! # The complement of a coordinate point in projective space -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

theorem rest_count (i : J) : Fintype.card (Rest i) + 1 = Fintype.card J := by
  have h := Fintype.card_subtype_compl (fun j : J ↦ j = i)
  have e : Fintype.card {j : J // j = i} = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨i,rfl⟩,fun t ↦ Subtype.ext t.prop⟩
  rw [e] at h
  have hi := fewer i
  exact h ▸ (by omega)

theorem maps (i : J) (x : Vectors (Rest i)) : Ambient.project (pad i x) ∈ off i := by
  intro hx
  have h := (pole_eq i _).mp hx
  apply x.prop
  funext j
  simpa only [pad,dif_pos j.prop,Pi.zero_apply] using h j

def liftRest (i : J) : C(Projective (Rest i),off i) := by
  have h : ∀ p, includeRest i p ∈ off i := by
    intro p
    obtain ⟨x,rfl⟩ := quotient.surjective p
    exact maps i x
  exact ⟨fun p ↦ ⟨_,h p⟩,(includeRest i).continuous.subtype_mk h⟩

theorem left (i : J) : (forget i).comp (liftRest i) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨x,rfl⟩ := quotient.surjective p
  let w : Domain (off i) := ⟨pad i x,maps i x⟩
  change forget i (restrict _ w) = Ambient.project x
  rw [forget_apply]
  apply congrArg Ambient.project
  apply Subtype.ext
  funext j
  change (pad i x).val j.val = x.val j
  simp only [pad,dif_pos j.prop]

theorem slide_away (i : J) (t : Time) (x : Domain (off i)) :
    sliding i (t,x) ∈ off i := by
  intro h
  have e := (pole_eq i (slide i t x)).mp h
  apply x.prop
  apply (pole_eq i _).mpr
  intro j
  simpa only [slide,if_neg j.prop] using e j

def around (i : J) : C(Time × Domain (off i),off i) :=
  ⟨fun p ↦ ⟨_,slide_away i p.1 p.2⟩,(sliding i).continuous.subtype_mk _⟩

theorem right (i : J) : (ContinuousMap.id (off i)).Homotopic ((liftRest i).comp (forget i)) := by
  apply descendHomotopy (onto (off i)) (open_map.restrictPreimage _) (around i)
  · intro t x y e
    obtain ⟨a,ha,h⟩ := eq_iff.mp (show Ambient.project x.val = Ambient.project y.val from
      congrArg Subtype.val e)
    apply Subtype.ext
    change Ambient.project (slide i t x) = Ambient.project (slide i t y)
    apply eq_iff.mpr
    refine ⟨a,ha,funext fun j ↦ ?_⟩
    simp only [slide,h,Pi.smul_apply,smul_eq_mul]
    split
    · ring
    rfl
  · intro x
    apply Subtype.ext
    change Ambient.project (slide i 0 x) = Ambient.project x.val
    apply congrArg Ambient.project
    exact Subtype.ext (funext fun j ↦ by simp [slide])
  intro x
  rw [ContinuousMap.comp_apply,forget_apply]
  apply Subtype.ext
  change Ambient.project (slide i 1 x) = Ambient.project (pad i (drop i x))
  apply congrArg Ambient.project
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · simp [slide,pad,hj]
  · simp [slide,pad,hj,drop]

def smaller (i : J) (n : ℕ) : H (off i) n ≃+ H (Projective (Rest i)) n where
  toFun := push n (forget i)
  invFun := push n (liftRest i)
  left_inv x := by rw [←push_comp,←push_homotopic (right i),push_id]
  right_inv x := by rw [←push_comp,left,push_id]
  map_add' := map_add _

end Project

end BUFM.Singular.Central.Join
end


end


-- RedDHigh
section


/-! # High-degree vanishing and the top local orientation -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Rel
variable {X : Type u} [TopologicalSpace X] {A B C : Set X} {n r d : ℕ}

theorem restrict_kernel (x : H X n) (hx : Pair.restrict A n x = 0) :
    ∃ a, push n (inclusion A) a = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  have g : z.val ∈ nulls A (n+1) :=
    (Compares.proj_zero (incl A n z)).mp hx
  obtain ⟨_,⟨b,rfl⟩,_,⟨a,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp g
  have ht : chains (n+1) (inclusion A) a = z.val - boundary (n+1) b := by
    rw [←e,add_sub_cancel_left]
  have ha : boundary n a = 0 := by
    apply in_injective A n
    rw [←natural,ht,map_sub,square,show boundary n z.val = 0 from z.prop,_root_.sub_zero,map_zero]
  let c : cycles A n := ⟨a,ha⟩
  refine ⟨cl _ c,?_⟩
  have hc : pushCycle n (inclusion A) c = z - fill n b := Subtype.ext ht
  rw [push_mk,hc,map_sub,(show cl n (fill n b) = 0 from
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨b,rfl⟩),_root_.sub_zero]
  rfl

theorem restrict_bij (h : ∀ y : H A n, y = 0) (k : ∀ y : H A (n+1), y = 0) :
    Function.Bijective (Pair.restrict A (n+1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := restrict_kernel x hx
    rw [k z,map_zero]
  · exact fun x ↦ delta_kernel x (h _)

end Rel
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

theorem local_at (i : J) (h : 1 < Fintype.card J) :
    Concentrated (off i) (2*(Fintype.card J - 1) - 1) :=
  (axis i).at_point (by omega) ((axis i).send 0)

theorem upper {k t : ℕ} (ht : Fintype.card J ≤ t) (hk : 2 * (Fintype.card J-1) ≤ k)
    (x : H (Projective J) k) : x = 0 := by
  induction t generalizing J with
  | zero =>
    haveI : Subsingleton J :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    haveI : Subsingleton (Projective J) := by
      constructor
      intro u v
      obtain ⟨a,rfl⟩ := quotient.surjective u
      obtain ⟨b,rfl⟩ := quotient.surjective v
      apply factor.mpr
      intro i j
      rw [Subsingleton.elim i j,mul_comm]
    exact one_zero x
  | succ t ih =>
    by_cases hc : 1 < Fintype.card J
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
      obtain ⟨z,rfl⟩ := supported_onto ((local_at i hc).off k (by omega)) x
      rw [push_homotopic (reduce i),push_comp]
      have h := fewer i
      rw [ih (J:=Rest i) (by omega) (by omega) (push k (forget i) z),map_zero]
    haveI : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (le_of_not_gt hc)
    haveI : Subsingleton (Projective J) := by
      constructor
      intro u v
      obtain ⟨a,rfl⟩ := quotient.surjective u
      obtain ⟨b,rfl⟩ := quotient.surjective v
      apply factor.mpr
      intro i j
      rw [Subsingleton.elim i j,mul_comm]
    exact one_zero x

theorem top_bij {n : ℕ} (i : J) (hn : n+2 = 2 * (Fintype.card J-1)) :
    Function.Bijective (Pair.restrict (off i) (n+1)) := by
  have h := rest_count i
  apply restrict_bij
  · intro y
    apply (smaller i n).injective
    exact (upper le_rfl (by omega) _).trans (map_zero _).symm
  · intro y
    apply (smaller i (n+1)).injective
    exact (upper le_rfl (by omega) _).trans (map_zero _).symm

end Project

end BUFM.Singular.Central.Join
end


end


-- RedKSweep
section


/-! # A relative homology operator supported away from one member of a cover -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open Rel
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A B D : Set X} {U : Set Y} {n : ℕ}

theorem homotopy {f g : C(Y,X)} (h : Set.MapsTo f U D) (k : Set.MapsTo g U D)
    (hom : f.Homotopy g) (s : ∀ t x, x ∈ U → hom (t,x) ∈ D) (c : Relative U n) :
    Rel.map k n c = Rel.map h n c := by
  obtain ⟨a,e,rfl⟩ := Rel.rep c
  rw [Rel.map_box,Rel.map_box,Rel.same,← prism_identity hom]
  exact (nulls D _).add_mem (trivial_bdy _ _) (trivial_support (cylinder_support s e))

/-- On one open set the map moves by a homotopy that carries the overlap into
an enlarged complement. Thus its difference from the identity is carried by
that complement, in all positive homological degrees. -/
theorem sweep (g : C(X,X)) (ha : IsOpen A) (hb : IsOpen B)
    (i : A ⊆ D) (k : Set.MapsTo g A D)
    (hom : (inclusion B).Homotopy (g.comp (inclusion B)))
    (s : ∀ t (x : B), x.val ∈ A → hom (t,x) ∈ D)
    (f : C(Y,X)) (w : ∀ y, f y ∈ A ∨ f y ∈ B) (x : H Y n) :
    ∃ y : H D n, push n (inclusion D) y = push n g (push n f x) - push n f x := by
  let V := f ⁻¹' B
  let W := f ⁻¹' A
  let j := inclusion V
  let p : C(V,B) := ⟨fun z ↦ ⟨f z.val,z.prop⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have esc : Window W j :=
    ⟨V,Homeomorph.refl _,fun _ ↦ rfl,ha.preimage f.continuous,fun z ↦ by
      rw [(hb.preimage f.continuous).interior_eq]
      exact w z⟩
  have t : Set.MapsTo j (j ⁻¹' W) W := fun _ h ↦ h
  obtain ⟨c,hc⟩ := (Rel.equip t (esc.excise n)).2 (Pair.restrict W n x)
  have a : Set.MapsTo f W D := fun _ h ↦ i h
  have b : Set.MapsTo (g.comp f) W D := fun _ h ↦ k h
  have ap := a.comp t
  have bp := b.comp t
  let q : (f.comp j).Homotopy ((g.comp f).comp j) :=
    ⟨⟨fun z ↦ hom (z.1,p z.2),hom.continuous.comp (continuous_fst.prodMk
      (p.continuous.comp continuous_snd))⟩,fun z ↦ hom.map_zero_left (p z),
      fun z ↦ hom.map_one_left (p z)⟩
  apply restrict_kernel
  rw [map_sub,sub_eq_zero,←push_comp,←into_pair a,←into_pair b,←hc,
    Rel.map_comp t b bp rfl,Rel.map_comp t a ap rfl]
  exact homotopy ap bp q (fun r z hz ↦ s r (p z) hz) c

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKCover
section


/-! # Successive variation operators for a finite cover -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {J : Type v} {K : Type w}
  {A B D : Set X} {g : J → C(X,X)}

def applyWord (g : J → C(X,X)) (n : ℕ) : List J → H X n → H X n
  | [], x => x
  | j::l, x => applyWord g n l (push n (g j) x - x)

def Trapped (g : J → C(X,X)) (A : Set X) : Prop :=
  ∃ l : List J, ∀ n (x : H A n), applyWord g n l (push n (inclusion A) x) = 0

theorem trapped_empty (g : J → C(X,X)) (A : Set X) (e : ∀ x, x ∉ A) : Trapped g A := by
  refine ⟨[],fun n x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries A n) x
  have t (c : Chain A (n+1)) : c = 0 := by
    induction c using FreeAbelianGroup.induction_on with
    | C0 => rfl
    | C1 s => exact False.elim (e _ (s ⟨_,single_mem_stdSimplex ℝ 0⟩).prop)
    | Cn s hs => rw [hs,neg_zero]
    | Cp a b ha hb => rw [ha,hb,zero_add]
  have u : z = 0 := Subtype.ext (t z.val)
  rw [u,map_zero,map_zero,applyWord]

theorem Trapped.extend (h : Trapped g D) (j : J) (ha : IsOpen A) (hb : IsOpen B)
    (i : A ⊆ D) (k : Set.MapsTo (g j) A D)
    (hom : (inclusion B).Homotopy ((g j).comp (inclusion B)))
    (s : ∀ t (x : B), x.val ∈ A → hom (t,x) ∈ D)
    (U : Set X) (cover : ∀ y ∈ U, y ∈ A ∨ y ∈ B) : Trapped g U := by
  obtain ⟨l,hl⟩ := h
  refine ⟨j::l,fun n x ↦ ?_⟩
  obtain ⟨y,hy⟩ := sweep (g j) ha hb i k hom s (inclusion U) (fun z ↦ cover _ z.prop) x
  rw [applyWord,←hy]
  exact hl n y

theorem Trapped.full (h : Trapped g D) (j : J) (ha : IsOpen A) (hb : IsOpen B)
    (i : A ⊆ D) (k : Set.MapsTo (g j) A D)
    (hom : (inclusion B).Homotopy ((g j).comp (inclusion B)))
    (s : ∀ t (x : B), x.val ∈ A → hom (t,x) ∈ D)
    (cover : ∀ y, y ∈ A ∨ y ∈ B) :
    ∃ l : List J, ∀ n x, applyWord g n l x = 0 := by
  obtain ⟨l,hl⟩ := h
  refine ⟨j::l,fun n x ↦ ?_⟩
  obtain ⟨y,hy⟩ := sweep (g j) ha hb i k hom s (ContinuousMap.id X) cover x
  rw [push_id] at hy
  rw [applyWord,←hy]
  exact hl n y

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKFamily
section


/-! # A homological elimination criterion with pairwise overlap control -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {J : Type v} {K : Type w}
  {A B D : Set X} {g : J → C(X,X)}

def band (f : K → ℕ → Set X) (S : Finset K) (r : ℕ) : Set X :=
  {x | ∃ k ∈ S, x ∈ f k r}

theorem band_open {f : K → ℕ → Set X} (o : ∀ k r, IsOpen (f k r))
    (S : Finset K) (r : ℕ) : IsOpen (band f S r) := by
  rw [show band f S r = ⋃ k ∈ S, f k r by ext x; simp [band]]
  exact isOpen_biUnion fun _ _ ↦ o _ _

/-- One operator for each open set, with one step of enlargement allowed
at each elimination. No commutativity of the operators is required here. -/
theorem eliminate (g : J → C(X,X)) (f : K → ℕ → Set X)
    (o : ∀ k r, IsOpen (f k r))
    (s : ∀ k r, f k (r+1) ⊆ f k r)
    (p : ∀ j k r, Set.MapsTo (g j) (f k r) (f k r))
    (h : ∀ k r, ∃ (j : J) (F : (inclusion (f k (r+1))).Homotopy
      ((g j).comp (inclusion (f k (r+1))))),
        ∀ (l : K) t x, x.val ∈ f l (r+1) → F (t,x) ∈ f l r)
    (S : Finset K) : Trapped g (band f S S.card) := by
  induction S using Finset.induction_on with
  | empty => exact trapped_empty g _ (by simp [band])
  | @insert k S hk ih =>
    rw [Finset.card_insert_of_not_mem hk]
    obtain ⟨j,F,he⟩ := h k S.card
    refine ih.extend j (band_open o S (S.card+1)) (o _ _) ?_ ?_ F ?_ _ ?_
    · rintro x ⟨l,hl,e⟩
      exact ⟨l,hl,s _ _ e⟩
    · rintro x ⟨l,hl,e⟩
      exact ⟨l,hl,p _ _ _ (s _ _ e)⟩
    · rintro t x ⟨l,hl,e⟩
      exact ⟨l,hl,he l t x e⟩
    rintro y ⟨l,hl,e⟩
    rcases Finset.mem_insert.mp hl with rfl|i
    · exact Or.inr e
    exact Or.inl ⟨l,i,e⟩

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKRoot
section



/-! # The distinguished root of a small binomial equation -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Branch
open Metric Filter Topology
variable {m : ℕ} {a b x y : ℂ}

def Small (m : ℕ) (a b : ℂ) : Prop :=
  ‖a‖ + ‖b‖ ≤ 1 ∧ m * ‖b‖ ≤ 1/2

theorem pow_diff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ k * ‖x-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show x ^ k*x-y ^ k*y = (x ^ k-y ^ k)*x+y ^ k*(x-y) by ring]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

theorem lip (h : Small m a b) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(a+b*x^m) - (a+b*y^m)‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
  rw [add_sub_add_left_eq_sub,←mul_sub,norm_mul]
  calc
    _ ≤ ‖b‖*(m*‖x-y‖) := mul_le_mul_of_nonneg_left (pow_diff hx hy m) (norm_nonneg _)
    _ = m * ‖b‖ * ‖x-y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)

theorem small_root (h : Small m a b) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ z = a+b*z^m := by
  let W := closedBall (0:ℂ) 1
  letI : Nonempty W := ⟨0,mem_closedBall_self zero_le_one⟩
  letI : CompleteSpace W := isClosed_closedBall.completeSpace_coe
  have ok (z : W) : ‖z.val‖ ≤ 1 := by simpa only [W,mem_closedBall,dist_zero_right] using z.prop
  have inW (z : W) : a + b*z.val^m ∈ W := by
    rw [mem_closedBall,dist_zero_right]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_pow]
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right
      (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ok z)))) h.1
  let F : W → W := fun z ↦ ⟨_,inW z⟩
  have c : ContractingWith ⟨1/2,by norm_num⟩ F := by
    refine ⟨by change (1/2:ℝ) < 1;norm_num,LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (a+b*u.val^m) (a+b*v.val^m) ≤ (1/2:ℝ) * dist u.val v.val
    rw [dist_eq_norm,dist_eq_norm]
    exact lip h (ok u) (ok v)
  exact ⟨_,ok (ContractingWith.fixedPoint F c),
    congrArg Subtype.val c.fixedPoint_isFixedPt.symm⟩

def solve (m : ℕ) (a b : ℂ) : ℂ :=
  if h : Small m a b then (small_root h).choose else 0

theorem bound (h : Small m a b) : ‖solve m a b‖ ≤ 1 := by
  rw [solve,dif_pos h]
  exact (small_root h).choose_spec.1

theorem solves (h : Small m a b) : solve m a b = a+b*(solve m a b)^m := by
  rw [solve,dif_pos h]
  exact (small_root h).choose_spec.2

end Branch

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKParameter
section


/-! # Dependence of the distinguished root on the coefficients -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Branch
open Metric Filter Topology
variable {m : ℕ} {a b x y : ℂ}

theorem close (h : Small m a b) (hx : ‖x‖ ≤ 1) :
    ‖solve m a b - x‖ ≤ 2 * ‖a + b*x^m - x‖ := by
  have v := dist_triangle (solve m a b) (a + b*x^m) x
  simp only [dist_eq_norm] at v
  have t := lip h (bound h) hx
  rw [←solves h] at t
  linarith

theorem unique (h : Small m a b) (hx : ‖x‖ ≤ 1) (e : x = a+b*x^m) :
    solve m a b = x := by
  have v := close h hx
  rw [←e,sub_self,norm_zero,mul_zero] at v
  exact sub_eq_zero.mp (norm_le_zero_iff.mp v)

theorem cont {Y : Type u} [TopologicalSpace Y] {a b : Y → ℂ} (c : Continuous a)
    (d : Continuous b) (h : ∀ y, Small m (a y) (b y)) :
    Continuous (fun y ↦ solve m (a y) (b y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let w := solve m (a y) (b y)
  have r : Continuous fun t ↦ 2 * ‖a t + b t*w^m - w‖ := continuous_const.mul
    ((c.add (d.mul continuous_const)).sub continuous_const).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ close (h t) (bound (h y))) ?_
  rw [show (0:ℝ) = 2 * ‖a y + b y*w^m - w‖ by
    rw [show a y + b y*w^m = w from (solves (h y)).symm,sub_self,norm_zero,mul_zero]]
  exact r.continuousAt

end Branch

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKPivot
section


/-! # Correcting two coordinates while preserving their sum of powers -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Pivot
open Branch
variable {m : ℕ} {q z : ℂ}

def a (q : ℂ) := (1/2:ℂ) / (1+q)
def b (q z : ℂ) := (2*q*z) / (1+q)
def scale (q z : ℂ) := 2 * solve 2 (a q) (b q z)

theorem lower (h : ‖q‖ ≤ 1/16) : 15/16 ≤ ‖1+q‖ := by
  have e := norm_sub_le (1+q) q
  rw [add_sub_cancel_right,norm_one] at e
  linarith

theorem ne (h : ‖q‖ ≤ 1/16) : 1+q ≠ (0:ℂ) :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (lower h))

theorem small (h : ‖q‖ ≤ 1/16) (t : ‖z‖ = 1) : Small 2 (a q) (b q z) := by
  have v := lower h
  have p := norm_pos_iff.mpr (ne h)
  constructor
  · rw [a,b,norm_div,norm_div,norm_div,←add_div,div_le_iff₀ p,
      norm_one,norm_mul,norm_mul,t,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    linarith
  rw [b,norm_div,← mul_div_assoc,div_le_iff₀ p,norm_mul,norm_mul,t,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  norm_num
  linarith

theorem Scale (h : ‖q‖ ≤ 1/16) (t : ‖z‖ = 1) :
    scale q z * (1+q) = 1 + q*z*(scale q z)^2 := by
  let y := solve 2 (a q) (b q z)
  have e : y = (1/2:ℂ) / (1+q) + (2*q*z)/(1+q) * y^2 := solves (small h t)
  have u := ne h
  field_simp at e
  change 2*y * (1+q) = 1 + q*z*(2*y)^2
  apply mul_right_cancel₀ u
  linear_combination e

theorem one (h : ‖q‖ ≤ 1/16) : scale q 1 = 1 := by
  have v : solve 2 (a q) (b q 1) = (1/2:ℂ) := by
    apply unique (small h (norm_one : ‖(1:ℂ)‖ = 1))
    · norm_num
    rw [a,b]
    have u := ne h
    field_simp
    ring
  rw [scale,v]
  norm_num

theorem scale_le (h : ‖q‖ ≤ 1/16) (t : ‖z‖ = 1) : ‖scale q z‖ ≤ 2 := by
  rw [scale,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  exact mul_le_of_le_one_right (by norm_num) (bound (small h t))

theorem scale_close (h : ‖q‖ ≤ 1/16) (t : ‖z‖ = 1) : ‖scale q z - 1‖ ≤ 1/2 := by
  have v := scale_le h t
  rw [show scale q z - 1 = q*(z*(scale q z)^2 - scale q z) by
      linear_combination Scale h t,norm_mul]
  have u : ‖z*(scale q z)^2 - scale q z‖ ≤ 6 := by
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul,t,norm_pow]
    nlinarith [norm_nonneg (scale q z)]
  exact (mul_le_mul h u (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Pivot

end BUFM.Singular.Central.Join.Fraction
end


end
