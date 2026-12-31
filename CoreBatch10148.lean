import CoreBatch10130
import CoreBatch10105
import CoreBatch00604
import VOne
import CoreBatch10118
import InertiaCriterion
import CoreBatch10093
import CoreBatch10079
import CoreBatch10127
import CoreBatch00259
import CoreBatch10099
import CoreBatch00615
import CoreBatch00504


-- RRich
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

open Mackey
variable {I : Type u} [Fintype I]

open Matrix Jacquet Jacquet.Factors Twisted
variable [LinearOrder I] {i p : I} {h : GL I P.F} {x : Col I P}

variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {R : GL I P.F →* End K V} {S : GL I P.F →* End K W}
  {r : Col I P →* End K V} {s : Col I P →* End K W}

def Covariant (r : Col I P →* End K V) (R : GL I P.F →* End K V) :=
  ∀ h g x, R h (r g x) = r (linear h g) (R h x)

theorem shift_factor (ha : Covariant r R) (h : GL I P.F) (g : Col I P)
    (t : Kˣ) (ht : observe ψ p (linear h g) = t * observe ψ p g) (x : V) :
    R h (twist r (observe ψ p) g x) =
      t.val • twist r (observe ψ p) (linear h g) (R h x) := by
  change R h ((observe ψ p g)⁻¹.val • r g x) =
    t.val • (observe ψ p (linear h g))⁻¹.val • r (linear h g) (R h x)
  rw [map_smul,ha,ht,_root_.mul_inv_rev,smul_smul,Units.val_mul,mul_left_comm,Units.mul_inv,mul_one]

include d l in
theorem rich [CharZero K] (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1) (p : I)
    (ha : Covariant r R) : letI := T.top
    Rich (twist r (observe ψ p)) R (P.hyp I) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI : T2Space (Col I P) := inferInstanceAs (T2Space (I → P.F))
  intro J
  obtain ⟨c,hc,h⟩ := adjust T d l hψ hn (near_moves T p J)
  refine ⟨lattice I P c,lattice_ball T hc,fun g hg ↦ ?_⟩
  change ¬∀ i, g.toAdd i/c ∈ P.O at hg
  obtain ⟨i,hi⟩ := not_forall.mp hg
  obtain ⟨z,hz,h'J,hc',hn',hψ'⟩ := h (g.toAdd i) hi
  obtain ⟨a,ha',he⟩ := move p i hz
  obtain ht := h'J i a ha' he
  refine ⟨a,ha',ht,⟨?_,?_⟩⟩
  · intro x y hxy
    refine hxy.map (R a) (linear a) (fun _ ↦ linear_hyp ha') ?_ ?_
    · exact fun g hg ↦ ⟨_,linear_hyp ((P.hyp I).inv_mem ha') hg,
        (linear a).apply_symm_apply _⟩
    intro u hu x
    have hh := observe_shift (ψ:=ψ) he u
    rw [hψ' _ (hu i)] at hh
    exact (shift_factor ha a u 1 hh x).trans (one_smul _ _)
  intro y hy hfix
  let q := twist r (observe ψ p)
  have hm : g⁻¹ * linear a g ∈ lattice I P c := by
    intro k
    change (-g.toAdd k + (linear a g).toAdd k)/c ∈ _
    rw [linear_shift he,neg_add_cancel_left]
    split
    · exact hc'
    rw [zero_div]
    exact P.O.zero_mem
  have hh := congrArg (q g) (hy _ hm)
  change q g (q _ y) = q g y at hh
  rw [← End.mul_apply,← map_mul,mul_inv_cancel_left] at hh
  refine ⟨_,(fun he ↦ hn' (Units.ext he)),?_⟩
  rw [shift_factor ha a g _ (observe_shift he _),hfix,hh]

#print axioms rich

end Orbit
end BUFM.LLC
end

end


-- VExtract
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Spectral
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation)
  {ψ χ : Multiplicative P.F →* Kˣ}


open Jacquet Jacquet.Factors
variable {G V : Type u} [Group G] [AddCommGroup V] [Module K V]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G →* End K V} {B : Submodule K V} {x : V} {q : Multiplicative P.F →* G}

theorem restrict_period (hr : LocallyFixed r)
    (hq : letI := T.top; Continuous (fun y ↦ q (ofAdd y))) :
    Periodic (r.comp q) := by
  letI := T.top
  letI := T.ring
  letI : CompactSpace P.O := isCompact_iff_compactSpace.mp T.cp
  intro g v
  let f (a : P.O) := r (q (ofAdd (a.val * g.toAdd))) v
  have hf : IsLocallyConstant f := (hr.constant v).comp_continuous
    (hq.comp (continuous_subtype_val.mul continuous_const))
  letI := hf.range_finite.to_subtype
  let z : ℕ → Set.range f := fun n ↦ Set.rangeFactorization f (n:P.O)
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ z i = z j := by
    obtain ⟨i,j,h,h'⟩ := Finite.exists_ne_map_eq_of_infinite z
    exact (lt_or_gt_of_ne h).elim (fun h ↦ ⟨_,_,h,h'⟩) (fun h ↦ ⟨_,_,h,h'.symm⟩)
  have hz (n : ℕ) : (z n).val = r (q (g^n)) v := by
    change r (q (ofAdd (((n:P.O).val)*g.toAdd))) v = _
    rw [Subring.coe_natCast,← nsmul_eq_mul,ofAdd_nsmul]
    rfl
  have hh := congrArg Subtype.val he.symm
  rw [hz,hz] at hh
  rw [show j=i+(j-i) by omega,pow_add,map_mul,map_mul,End.mul_apply] at hh
  have hi (a : G) : Function.Injective (r a) := by
    apply Function.LeftInverse.injective (g:=r a⁻¹)
    intro w
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  exact ⟨j-i,Nat.sub_pos_of_lt hij,hi _ hh⟩

variable [CharZero K] [IsAlgClosed K]

include d in
theorem extract (hψ : smooth T ψ) (hn : ψ ≠ 1) (hr : LocallyFixed r)
    (hq : letI := T.top; Continuous (fun y ↦ q (ofAdd y)))
    (hb : Factors.Stable (r.comp q) B) (hx : x ∉ B) :
    ∃ (t : P.F) (f : Dual K V), f x ≠ 0 ∧ B ≤ LinearMap.ker f ∧
      ∀ (a : P.F) v, f (r (q (ofAdd a)) v) = (ψ (ofAdd (t*a))).val * f v := by
  obtain ⟨χ,f,hf,hf',he⟩ := character (restrict_period T hr hq) hb hx
  have hχ : smooth T χ.toHomUnits := by
    letI := T.top
    have ht : Tendsto (fun y ↦ q (ofAdd y)) (𝓝 0) (𝓝 1) := by
      simpa using hq.tendsto 0
    filter_upwards [ht.eventually (hr x)] with a ha
    apply Units.ext
    change χ (ofAdd a) = (1:K)
    apply mul_right_cancel₀ hf
    rw [← he,one_mul]
    exact congrArg f ha
  obtain ⟨t,ht⟩ := self_dual T d hψ hn hχ
  refine ⟨t,f,hf,hf',fun a v ↦ ?_⟩
  rw [← ht]
  exact he _ _

end Spectral
end BUFM.LLC
end

end


-- VIterate
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Multiplicative Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
namespace Root
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [CharZero K] [IsAlgClosed K]
  (T : PanelTopology P) (d : P.Valuation)
  {r : GL ι P.F →* End K V} {f : Dual K V} {ψ : Multiplicative P.F →* Kˣ}
  {i j : ι} {x : V}

include d in
theorem add_cell (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    {S : Finset ι} (hS : ∀ a ∈ S, a < j) {c : ι → P.F}
    (h : High r ψ f j) (hf : f x ≠ 0) (hs : ∀ a ∈ S, One r ψ f a j (c a))
    (hi : i < j) :
    ∃ (t : P.F) (p : Dual K V), p x ≠ 0 ∧ High r ψ p j ∧
      (∀ a ∈ S, One r ψ p a j (c a)) ∧ One r ψ p i j t := by
  letI := T.top
  letI := T.ring
  let A (p : Dual K V) := High r ψ p j ∧ (∀ a ∈ S, One r ψ p a j (c a))
  let B : Submodule K V :=
    { carrier := {y | ∀ p, A p → p y = 0}
      zero_mem' := fun p _ ↦ map_zero p
      add_mem' := fun {y z} hy hz p hp ↦ by rw [map_add,hy p hp,hz p hp,add_zero]
      smul_mem' := fun t y hy p hp ↦ by rw [map_smul,hy p hp,smul_zero] }
  have hb : Factors.Stable (r.comp (root hi.ne)) B := by
    intro g y hy p hp
    exact hy (p.comp (r (X hi.ne g.toAdd))) ⟨hp.1.shear hi le_rfl hi.ne _,
      fun a ha ↦ (hp.2 a ha).off hi.ne (hS a ha).ne' hi.ne' _⟩
  have hx : x ∉ B := fun he ↦ hf (he f ⟨h,hs⟩)
  obtain ⟨t,p,hp,hp',ht⟩ := Spectral.extract T d hψ hn hr (root_cont hi.ne) hb hx
  have hh (a b : ι) (z : P.F) (hz : ∀ p, A p → One r ψ p a b z) :
      One r ψ p a b z := by
    intro e y v
    have hm : r (X e y) v - (ψ (ofAdd (z*y))).val • v ∈ B := by
      intro p hA
      rw [map_sub,map_smul,smul_eq_mul,hz p hA,sub_self]
    have he := LinearMap.mem_ker.mp (hp' hm)
    rw [map_sub,map_smul,smul_eq_mul] at he
    exact sub_eq_zero.mp he
  exact ⟨t,p,hp,fun a b h₁ h₂ ↦ hh a b _ (fun _ ha ↦ ha.1 a b h₁ h₂),
    fun a ha ↦ hh a j _ (fun _ hb ↦ hb.2 a ha),fun _ ↦ ht⟩

include d in
theorem column (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (h : High r ψ f j) (hf : f x ≠ 0) :
    ∃ (c : ι → P.F) (p : Dual K V), p x ≠ 0 ∧ High r ψ p j ∧
      (∀ a, a < j → One r ψ p a j (c a)) := by
  have aux (S : Finset ι) (hS : ∀ a ∈ S, a < j) :
      ∃ (c : ι → P.F) (p : Dual K V), p x ≠ 0 ∧ High r ψ p j ∧
        (∀ a ∈ S, One r ψ p a j (c a)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,f,hf,h,by simp⟩
    | @insert i S hi ih =>
      have hs : ∀ a ∈ S, a < j := fun _ ha ↦ hS _ (Finset.mem_insert_of_mem ha)
      obtain ⟨c,p,hp,hp',hp''⟩ := ih hs
      obtain ⟨t,q,hq,hq',hq'',ht⟩ := add_cell T d hψ hn hr hs hp' hp hp''
        (hS i (Finset.mem_insert_self _ _))
      refine ⟨Function.update c i t,q,hq,hq',fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl|ha
      · rwa [Function.update_self]
      have he : a ≠ i := fun h ↦ hi (h ▸ ha)
      rw [Function.update_of_ne he]
      exact hq'' _ ha
  obtain ⟨c,p,hp,hp',hp''⟩ := aux (Finset.univ.filter (· < j)) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
  exact ⟨c,p,hp,hp',fun a ha ↦ hp'' a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)⟩

end Root
end BUFM.LLC
end

end


-- PTensor
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open scoped TensorProduct
open PiTensorProduct Jacquet Jacquet.Factors
namespace Pairings
variable {K G V W I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype I]
    {X Y : I → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    (A : ∀ i : I, X i →ₗ[K] Y i →ₗ[K] K)

def product : (⨂[K] i, X i) →ₗ[K] (⨂[K] i, Y i) →ₗ[K] K :=
  (LinearMap.llcomp K _ _ K (lift (MultilinearMap.mkPiAlgebra K I K))).comp (map₂ A)

theorem product_pure (x : ∀ i, X i) (y : ∀ i, Y i) :
    product A (tprod K x) (tprod K y) = ∏ i, A i (x i) (y i) := by
  change lift (MultilinearMap.mkPiAlgebra K I K) (map₂ A (tprod K x) (tprod K y)) = _
  rw [map₂_tprod_tprod,lift.tprod]
  rfl

theorem product_map (r : ∀ i, End K (X i)) (s : ∀ i, End K (Y i))
    (h : ∀ i x y, A i (r i x) (s i y) = A i x y)
    (x : ⨂[K] i, X i) (y : ⨂[K] i, Y i) :
    product A (PiTensorProduct.map r x) (PiTensorProduct.map s y) = product A x y := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul_tprod a x =>
    induction y using PiTensorProduct.induction_on with
    | add v w hv hw =>
      rw [map_add,map_add,hv,hw,map_add]
    | smul_tprod b y =>
      simp only [map_smul,map_tprod,LinearMap.smul_apply,product_pure,h]

theorem product_nonzero (h : ∀ i, ∃ x y, A i x y ≠ 0) :
    ∃ v w, product A v w ≠ 0 := by
  choose x y hxy using h
  refine ⟨tprod K x,tprod K y,?_⟩
  rw [product_pure]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy j

theorem detects {r : G →* End K V} {s : G →* End K W} {χ : G →* K}
    (B : V →ₗ[K] W →ₗ[K] K) (hB : ∀ g v w, B (r g v) (s g w) = χ g * B v w)
    (hn : ∃ v w, B v w ≠ 0) (hr : Jacquet.Factors.Simple r) :
    ∀ v : V, v ≠ 0 → ∃ w, B v w ≠ 0 := by
  have hs : Preserved r (LinearMap.ker B) := by
    intro g x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    have he := hB g x (s g⁻¹ y)
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,
      LinearMap.mem_ker.mp hx,LinearMap.zero_apply,mul_zero] at he
    exact he
  rcases hr _ hs with h|h
  · intro x hx
    by_contra! hm
    have he : x ∈ LinearMap.ker B := LinearMap.mem_ker.mpr (LinearMap.ext hm)
    rw [h,Submodule.mem_bot] at he
    exact hx he
  obtain ⟨x,y,hxy⟩ := hn
  have he := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker B by rw [h]; trivial)
  exact (hxy (LinearMap.congr_fun he y)).elim

end Pairings

end BUFM.LLC
end

end


-- WCoordinates
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

open Matrix
variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}


def from_matrix (r : G →* GL (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ) : Pair G :=
  ⟨⟨Std n,(linearize n).comp r⟩,toLin' N⟩

theorem to_linear (a : End ℂ (Std n)) :
    toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' a) = a :=
  toLinAlgEquiv'.apply_symm_apply _

def framed (A : Pair G) (h : A.dim = n) : A.E ≃ₗ[ℂ] Std n :=
  LinearEquiv.ofFinrankEq _ _ (h.trans (by simp [Std]))

def matrix_action {A : Pair G} (e : A.E ≃ₗ[ℂ] Std n) : G →* GL (Fin n) ℂ :=
  asMatrices (e.conjRingEquiv.toMonoidHom.comp A.r)

def matrix_mon {A : Pair G} (e : A.E ≃ₗ[ℂ] Std n) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrixAlgEquiv' (e.conj A.N)

def frame_iso (A : Pair G) (e : A.E ≃ₗ[ℂ] Std n) :
    Pair.Iso A (from_matrix (matrix_action (A:=A) e) (matrix_mon (A:=A) e)) where
  e := e
  law := by
    intro g x
    change e (A.r g x) = toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (e.conj (A.r g))) (e x)
    rw [to_linear,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  mon := by
    intro x
    change e (A.N x) = toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (e.conj A.N)) (e x)
    rw [to_linear,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem matrix_lc {A : Pair G} (e : A.E ≃ₗ[ℂ] Std n) (h : Good i f A.toRep) :
    IsLocallyConstant ((matrix_action (A:=A) e).comp i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h.lc x] with y hy
  apply Units.ext
  exact congrArg (fun a ↦ LinearMap.toMatrixAlgEquiv' (e.conj a)) hy

theorem matrix_cov {A : Pair G} (e : A.E ≃ₗ[ℂ] Std n) (h : covariance A.r A.N q)
    (g : G) : (matrix_action (A:=A) e g).val * matrix_mon (A:=A) e =
      (q g).val ^ 2 • (matrix_mon (A:=A) e * (matrix_action (A:=A) e g).val) := by
  apply Matrix.toLinAlgEquiv'.injective
  change toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (e.conj (A.r g)) *
      LinearMap.toMatrixAlgEquiv' (e.conj A.N)) =
    toLinAlgEquiv' ((q g).val ^ 2 • (LinearMap.toMatrixAlgEquiv' (e.conj A.N) *
      LinearMap.toMatrixAlgEquiv' (e.conj (A.r g))))
  rw [map_mul,map_smul,map_mul,to_linear,to_linear]
  apply LinearMap.ext
  intro x
  simp only [End.mul_apply,LinearMap.smul_apply,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply,h g,map_smul]

def matrixOf (e : Std n ≃ₗ[ℂ] Std n) : GL (Fin n) ℂ where
  val := LinearMap.toMatrixAlgEquiv' e.toLinearMap
  inv := LinearMap.toMatrixAlgEquiv' e.symm.toLinearMap
  val_inv := by
    rw [← map_mul]
    exact (congrArg LinearMap.toMatrixAlgEquiv'
      (show e.toLinearMap * e.symm.toLinearMap = 1 from LinearMap.ext e.apply_symm_apply)).trans (map_one _)
  inv_val := by
    rw [← map_mul]
    exact (congrArg LinearMap.toMatrixAlgEquiv'
      (show e.symm.toLinearMap * e.toLinearMap = 1 from LinearMap.ext e.symm_apply_apply)).trans (map_one _)

def equivOf (S : GL (Fin n) ℂ) : Std n ≃ₗ[ℂ] Std n where
  toFun := toLinAlgEquiv' S.val
  invFun := toLinAlgEquiv' S.inv
  left_inv x := by
    change (toLinAlgEquiv' S.inv * toLinAlgEquiv' S.val) x = _
    rw [← map_mul,S.inv_val,map_one,End.one_apply]
  right_inv x := by
    change (toLinAlgEquiv' S.val * toLinAlgEquiv' S.inv) x = _
    rw [← map_mul,S.val_inv,map_one,End.one_apply]
  map_add' := map_add _
  map_smul' := map_smul _

variable {r s : G →* GL (Fin n) ℂ} {X Y : Matrix (Fin n) (Fin n) ℂ}

theorem iso_matrix {X Y : Matrix (Fin n) (Fin n) ℂ} {e : Std n ≃ₗ[ℂ] Std n}
    (h : ∀ x, e (toLin' X x) = toLin' Y (e x)) :
    Y * (matrixOf e).val = (matrixOf e).val * X := by
  apply toLinAlgEquiv'.injective
  rw [map_mul,map_mul,show toLinAlgEquiv' (matrixOf e).val = e.toLinearMap from to_linear _]
  exact LinearMap.ext fun x ↦ (h x).symm

theorem matrix_iso {X Y : Matrix (Fin n) (Fin n) ℂ} {S : GL (Fin n) ℂ}
    (h : Y * S.val = S.val * X) (x : Std n) :
    equivOf S (toLin' X x) = toLin' Y (equivOf S x) := by
  exact (LinearMap.congr_fun (show toLinAlgEquiv' S.val * toLinAlgEquiv' X =
    toLinAlgEquiv' Y * toLinAlgEquiv' S.val by rw [← map_mul,← map_mul,h]) x)

theorem same_matrix : (from_matrix r X).code = (from_matrix s Y).code ↔
    ∃ S : GL (Fin n) ℂ, (∀ g, r g * S = S * s g) ∧ X * S.val = S.val * Y := by
  rw [eq_comm,Pair.code_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨matrixOf e.e,fun g ↦ Units.ext (iso_matrix (e:=e.e) (e.law g)),
      iso_matrix (e:=e.e) e.mon⟩
  rintro ⟨S,h,h'⟩
  exact ⟨⟨⟨equivOf S,fun g ↦ matrix_iso (X:=(s g).val) (Y:=(r g).val) (S:=S)
    (congrArg Units.val (h g))⟩,matrix_iso (S:=S) h'⟩⟩

end WD

end BUFM.LLC
end

end


-- LSwap
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

theorem weyl_entry (σ : Equiv.Perm ι) (i j : ι) :
    (weyl ι F σ).val i j = (1 : Matrix ι ι F) i (σ j) := by
  rw [Matrix.one_apply]
  rfl

theorem block_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm ↥S) (υ : Equiv.Perm ↥Sᶜ)
    (hl : ∀ i : ↥S, σ i = (τ i).val) (hr : ∀ i : ↥Sᶜ, σ i = (υ i).val) :
    block S F (weyl ↥S F τ,weyl ↥Sᶜ F υ) = weyl ι F σ := by
  apply Units.ext
  apply Matrix.ext
  refine split_index (S:=S) ?_ ?_
  · intro i
    refine split_index (S:=S) ?_ ?_
    · intro j
      rw [valLL,weyl_entry σ,hl j,unit_LL i (τ j)]
      exact weyl_entry τ i j
    intro j
    rw [valLR,weyl_entry σ,hr j,unit_LR i (υ j)]
  intro i
  refine split_index (S:=S) ?_ ?_
  · intro j
    rw [valRL,weyl_entry σ,hl j,unit_RL i (τ j)]
  intro j
  rw [valRR,weyl_entry σ,hr j,unit_LL (S:=Sᶜ) i (υ j)]
  exact weyl_entry υ i j

theorem swap_sub (i j x : ↥S) :
    Equiv.swap i.val j.val x.val = (Equiv.swap i j x).val := by
  by_cases hi : x = i
  · simp [hi]
  by_cases hj : x = j
  · simp [hj]
  rw [Equiv.swap_apply_of_ne_of_ne (mt Subtype.ext hi) (mt Subtype.ext hj),
    Equiv.swap_apply_of_ne_of_ne hi hj]

theorem step_left (hs : ProperCut S) {g : GL ↥S F} (hg : g ∈ Rect.steps ↥S F) :
    block S F (g,1) ∈ Rect.steps ι F := by
  obtain ⟨i,j,hij,rfl⟩ := hg
  refine ⟨i,j,⟨hij.lt,?_⟩,?_⟩
  · intro k hik hkj
    exact hij.2 (c:=⟨k,hs.2 hkj.le j.prop⟩) hik hkj
  have e := block_perm (S:=S) (F:=F) (Equiv.swap i.val j.val) (Equiv.swap i j) 1
    (swap_sub i j) (fun x ↦ Equiv.swap_apply_of_ne_of_ne
      (hs.before i.prop x.prop).ne' (hs.before j.prop x.prop).ne')
  rwa [map_one] at e

theorem step_right (hs : ProperCut S) {g : GL ↥Sᶜ F} (hg : g ∈ Rect.steps ↥Sᶜ F) :
    block S F (1,g) ∈ Rect.steps ι F := by
  obtain ⟨i,j,hij,rfl⟩ := hg
  refine ⟨i,j,⟨hij.lt,?_⟩,?_⟩
  · intro k hik hkj
    exact hij.2 (c:=⟨k,fun hk ↦ i.prop (hs.2 hik.le hk)⟩) hik hkj
  have e := block_perm (S:=S) (F:=F) (Equiv.swap i.val j.val) 1 (Equiv.swap i j)
    (fun x ↦ Equiv.swap_apply_of_ne_of_ne
      (hs.before x.prop i.prop).ne (hs.before x.prop j.prop).ne) (swap_sub i j)
  rwa [map_one] at e

end BUFM.LLC
end

end


-- LLift
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

theorem shift_chart (hs : ProperCut S) (g : Grp S F) {x : GL ι F} (hx : x ∈ lower ι F) :
    ∃ b ∈ lower ι F, ∃ d ∈ DB S F, block S F g * x = b * block S F (g*d) := by
  obtain ⟨d,hd,v,hv,rfl⟩ := lower_split hs hx
  refine ⟨_,neg_lower hs (neg_normal g v hv),d,hd,?_⟩
  rw [map_mul]
  group

theorem shift_patch (hs : ProperCut S) (g : Grp S F) {A : Set (GL ι F)} {x : GL ι F}
    (h : x ∈ Patch (lower ι F) (block S F) A) :
    block S F g * x ∈ Patch (lower ι F) (block S F) A := by
  obtain ⟨b,hb,m,u,hu,rfl⟩ := h
  obtain ⟨b',hb',d,_,he⟩ := shift_chart hs g hb
  exact ⟨_,hb',g*d*m,_,hu,by rw [← mul_assoc,← mul_assoc,he,mul_assoc b',← map_mul]⟩

variable {K : Type u} [Field K] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    {J : Subgroup (GL ι F)} (hs : ProperCut S)
    (T : Profile (lower ι F) (radical S F) (DB S F) (block S F))
    (hj : Level (radical S F) J)

include hs in
theorem shift_lift {g : Grp S F} (a : Rect.flags (DB S F) K)
    (h : ∀ y, a.val (g*y) = a.val y) (x : GL ι F) :
    (T.tile hj K a).val (block S F g * x) = (T.tile hj K a).val x := by
  by_cases hx : x ∈ Patch (lower ι F) (block S F) J
  · obtain ⟨b,hb,m,u,hu,rfl⟩ := hx
    obtain ⟨b',hb',d,hd,he⟩ := shift_chart hs g hb
    rw [← mul_assoc,← mul_assoc,he,mul_assoc b',← map_mul,
      T.tile_eval hj _ hb' _ (hj.inside hu),T.tile_eval hj _ hb m (hj.inside hu),
      mul_assoc,h,flag_left a hd]
  have hy : block S F g * x ∉ Patch (lower ι F) (block S F) J :=
    fun h ↦ hx (by simpa using shift_patch hs g⁻¹ h)
  rw [T.tile_other hj a hx,T.tile_other hj a hy]

include hs in
theorem left_kills (b : Fl ↥Sᶜ F K) :
    Drop ↥S F K ≤ (Drop ι F K).comap ((T.tile hj K).comp (prodLeft (lower ↥S F) b)) := by
  refine Submodule.span_le.mpr ?_
  rintro a ⟨g,hg,h⟩
  refine Submodule.subset_span ⟨_,step_left hs hg,?_⟩
  exact shift_lift hs T hj (prodFlag a b) (g:=(g,1))
    (fun y ↦ by
      change a.val (g*y.1) * b.val (1*y.2) = a.val y.1 * b.val y.2
      rw [h,one_mul])

include hs in
theorem right_kills (a : Fl ↥S F K) :
    Drop ↥Sᶜ F K ≤ (Drop ι F K).comap ((T.tile hj K).comp (prodRight (lower ↥Sᶜ F) a)) := by
  refine Submodule.span_le.mpr ?_
  rintro b ⟨g,hg,h⟩
  refine Submodule.subset_span ⟨_,step_right hs hg,?_⟩
  exact shift_lift hs T hj (prodFlag a b) (g:=(1,g))
    (fun y ↦ by
      change a.val (1*y.1) * b.val (g*y.2) = a.val y.1 * b.val y.2
      rw [h,one_mul])

end BUFM.LLC
end

end


-- LSlice
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Filter Topology
variable {G H K : Type u} [Group G] [Group H] [Field K] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {A : Subgroup G} {B : Subgroup H}

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    {C U J : Subgroup M} {s : G × H →* M}
    (T : Profile C U (A.prod B) s) (ha : Ample U) (hJ : Level U J)
    (Q : Submodule K (Rect.flags C K)) (hQ : Stable (rightAction C K) Q)
variable [CharZero K]

include T hQ in
theorem Profile.stable_restrict {X : Type u} [Group X] (p : X →* G × H) :
    Stable ((rightAction C K).comp (s.comp p)) (Q ⊔ Delta (rightAction C K) U) :=
  Stable.sup (fun x ↦ hQ (s (p x))) (fun x _ h ↦ delta_norm (T.normal (p x)) h)

include ha in
theorem Profile.slice_left {V : Subgroup G} {E : Submodule K (Rect.flags A K)}
    (hv : ∀ g ∈ V, Raises U (s (g,1)))
    (b : Rect.flags B K) (hk : E ≤ Q.comap ((T.tile hJ K).comp (prodLeft A b))) :
    ScaleMap ((rightAction C K).comp (s.comp (MonoidHom.inl G H)))
      (rightAction A K) V (Q ⊔ Delta (rightAction C K) U) E
      ((T.tile hJ K).comp (prodLeft A b)) := by
  refine ⟨fun _ h ↦ Submodule.mem_sup_left (hk h),?_,?_⟩
  · intro g
    obtain ⟨c,hc,h⟩ := T.tile_scale (K:=K) ha hJ (g,1)
    refine ⟨c,hc,fun a ↦ Submodule.mem_sup_right ?_⟩
    simpa only [prodLeft_translate] using h (prodFlag a b)
  intro g hg a
  apply Submodule.mem_sup_right
  simpa only [prodLeft_translate] using T.tile_unipotent hJ (l:=(g,1)) (hv g hg) (prodFlag a b)

include ha in
theorem Profile.slice_right {V : Subgroup H} {E : Submodule K (Rect.flags B K)}
    (hv : ∀ g ∈ V, Raises U (s (1,g)))
    (a : Rect.flags A K) (hk : E ≤ Q.comap ((T.tile hJ K).comp (prodRight B a))) :
    ScaleMap ((rightAction C K).comp (s.comp (MonoidHom.inr G H)))
      (rightAction B K) V (Q ⊔ Delta (rightAction C K) U) E
      ((T.tile hJ K).comp (prodRight B a)) := by
  refine ⟨fun _ h ↦ Submodule.mem_sup_left (hk h),?_,?_⟩
  · intro g
    obtain ⟨c,hc,h⟩ := T.tile_scale (K:=K) ha hJ (1,g)
    refine ⟨c,hc,fun b ↦ Submodule.mem_sup_right ?_⟩
    simpa only [prodRight_translate] using h (prodFlag a b)
  intro g hg b
  apply Submodule.mem_sup_right
  simpa only [prodRight_translate] using T.tile_unipotent hJ (l:=(1,g)) (hv g hg) (prodFlag a b)

include ha hQ in
theorem Profile.survive_factors {V : Subgroup G} {W : Subgroup H}
    {E : Submodule K (Rect.flags A K)} {F : Submodule K (Rect.flags B K)}
    (hA : Rect.CompactMod A)
    (h : (⊤ : Submodule K (Rect.flags C K)) ≤ Q ⊔ Delta (rightAction C K) U ⊔
      LinearMap.range (T.tile hJ K))
    (hv : ∀ p ∈ V.prod W, Raises U (s p))
    (ev : Elliptic V) (ew : Elliptic W)
    (kl : ∀ b : Rect.flags B K, E ≤ Q.comap ((T.tile hJ K).comp (prodLeft A b)))
    (kr : ∀ a : Rect.flags A K, F ≤ Q.comap ((T.tile hJ K).comp (prodRight B a)))
    (sl : Survive (rightAction A K) V E) (sr : Survive (rightAction B K) W F) :
    Survive ((rightAction C K).comp (s.comp (MonoidHom.inl G H))) V
      (Q ⊔ Delta (rightAction C K) U) ∧
    Survive ((rightAction C K).comp (s.comp (MonoidHom.inr G H))) W
      (Q ⊔ Delta (rightAction C K) U) := by
  have hg := h.trans (sup_le_sup le_rfl (products_span hA (T.tile hJ K)))
  constructor
  · have hd := T.stable_restrict Q hQ (MonoidHom.inl G H)
    have hc := right_smooth (B:=C) (K:=K) |>.pull (s.comp (MonoidHom.inl G H))
      (T.cont.comp (continuous_id.prodMk continuous_const))
    refine absorb_span hd hg ?_
    rintro _ ⟨a,b,rfl⟩
    have hf := T.slice_left ha hJ Q (V:=V) (fun g hg ↦ hv (g,1) ⟨hg,W.one_mem⟩) b (kl b)
    exact ⟨_,hf.absorbs ev hc hd sl,Submodule.mem_sup_right ⟨a,rfl⟩⟩
  have hd := T.stable_restrict Q hQ (MonoidHom.inr G H)
  have hc := right_smooth (B:=C) (K:=K) |>.pull (s.comp (MonoidHom.inr G H))
    (T.cont.comp (continuous_const.prodMk continuous_id))
  refine absorb_span hd hg ?_
  rintro _ ⟨a,b,rfl⟩
  have hf := T.slice_right ha hJ Q (V:=W) (fun g hg ↦ hv (1,g) ⟨V.one_mem,hg⟩) a (kr a)
  exact ⟨_,hf.absorbs ew hc hd sr,Submodule.mem_sup_right ⟨b,rfl⟩⟩

end BUFM.LLC
end

end


-- LTransfer
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet.Factors
variable {G H M K X : Type u} [Group G] [Group H] [Group M] [Field K] [AddCommGroup X]
    [Module K X] {A C D : Submodule K X} {V : Subgroup G} {W : Subgroup H}
    {U N : Subgroup M}

theorem Stable.restrict {r : M →* End K X} (h : Stable r A) (s : G →* M) :
    Stable (r.comp s) A := fun g ↦ h (s g)

theorem delta_split (r : M →* End K X) (s : G →* M) (t : H →* M)
    (h : ∀ n ∈ N, ∃ v ∈ V, ∃ w ∈ W, n = s v * t w) :
    Delta r N ≤ Delta (r.comp s) V ⊔ Delta (r.comp t) W := by
  refine delta_le ?_
  intro n hn x
  obtain ⟨v,hv,w,hw,rfl⟩ := h _ hn
  refine Submodule.mem_sup.mpr ⟨_,diff (r.comp s) hv (r (t w) x),_,diff (r.comp t) hw x,?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,sub_add_sub_cancel,map_mul,End.mul_apply]

theorem Survive.product (r : G × H →* End K X)
    (hl : Survive (r.comp (MonoidHom.inl G H)) V D)
    (hr : Survive (r.comp (MonoidHom.inr G H)) W D) :
    Survive r (V.prod W) D := by
  let s := MonoidHom.inl G H
  let t := MonoidHom.inr G H
  let L := Delta (r.comp s) V
  have hL : Stable (r.comp t) L := by
    rw [show L = Delta r (V.map s) from delta_comp r s V]
    intro y x hx
    refine delta_norm (g:=t y) ?_ hx
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha,by symm; change ((1:G),y) * (a,(1:H)) * ((1:G),y)⁻¹ = (a,1); simp⟩
  have hΔ : Delta r (V.prod W) ≤ L ⊔ Delta (r.comp t) W := by
    apply delta_split
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨x,hx,y,hy,by change (x,y) = (x,(1:H))*((1:G),y);simp⟩
  intro A C ha hc hd hac he
  apply hl _ _ (ha.restrict s) (hc.restrict s) hd hac
  apply le_trans le_sup_left
  apply hr (A ⊔ L) (C ⊔ L) ((ha.restrict t).sup hL) ((hc.restrict t).sup hL)
    (hd.trans le_sup_left) (sup_le_sup hac le_rfl)
  rw [sup_assoc]
  exact sup_le (he.trans (sup_le_sup le_rfl hΔ)) (le_sup_left.trans le_sup_right)

theorem Survive.radical {r : M →* End K X} {s : G →* M}
    (h : Survive (r.comp s) V (D ⊔ Delta r U))
    (hn : ∀ g, ∀ u ∈ U, s g*u*(s g)⁻¹ ∈ U)
    (hs : ∀ n ∈ N, ∃ v ∈ V, ∃ u ∈ U, n = s v*u)
    (ha : Stable r A) (hc : Stable r C) (hd : D ≤ A) (hac : A ≤ C)
    (he : C ≤ A ⊔ Delta r N) : C ≤ A ⊔ Delta r U := by
  have hU : Stable (r.comp s) (Delta r U) := fun g _ hx ↦ delta_norm (hn g) hx
  have hΔ : Delta r N ≤ Delta (r.comp s) V ⊔ Delta r U :=
    delta_split r s (MonoidHom.id M) hs
  apply le_trans le_sup_left
  apply h (A ⊔ Delta r U) (C ⊔ Delta r U) ((ha.restrict s).sup hU) ((hc.restrict s).sup hU)
    (sup_le_sup hd le_rfl) (sup_le_sup hac le_rfl)
  rw [sup_assoc,sup_comm (Delta r U)]
  exact sup_le (he.trans (sup_le_sup le_rfl hΔ)) (le_sup_right.trans le_sup_right)

end BUFM.LLC
end

end


-- LInduct
section





set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology
variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P) {S : Set ι}

section
variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

theorem block_norm (g : Grp S F) : block S F g ∈ (radical S F).normalizer := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨block_normal g x,fun h ↦ ?_⟩
  simpa [mul_assoc] using block_normal g⁻¹ _ h

abbrev faithfulFlags (ι F K : Type u) [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    [TopologicalSpace F] [IsTopologicalRing F] :=
  Survive (tr ι F K) (Nplus ι F) (Drop ι F K)

theorem small_rank [Subsingleton ι] : faithfulFlags ι F K := by
  have h : Delta (tr ι F K) (Nplus ι F) ≤ ⊥ := by
    refine delta_le ?_
    intro g hg v
    have he : g = 1 := opposite_disjoint (lower_iff.mpr
      (fun i j h ↦ (h.ne (Subsingleton.elim i j)).elim)) hg
    rw [he,map_one,End.one_apply,sub_self]
    exact Submodule.zero_mem _
  intro A C _ _ _ _ he
  exact he.trans (sup_le le_rfl (h.trans bot_le))
end

variable [CharZero K]

include l in
theorem two_factors (hs : ProperCut S) :
    letI := T.top
    letI := T.ring
    faithfulFlags ↥S P.F K → faithfulFlags ↥Sᶜ P.F K →
    Survive ((tr ι P.F K).comp (block S P.F)) (DU S P.F)
      (Drop ι P.F K ⊔ Delta (tr ι P.F K) (radical S P.F)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  intro sl sr
  let C := block_profile T l hs
  have ha := ample_radical T l hs.2
  have hr := radical_upper (F:=P.F) hs.2
  have hc := closed_radical T S
  have hj := (upper_level T l 0).cut hr hc
  have hg := C.generates ha hj _ (block_reps (K:=K) T l hs)
  have h : ∀ g ∈ DU S P.F, Raises (radical S P.F) (block S P.F g) :=
    fun g h ↦ (ample_upper T l).raises hr hc (block_upper h) (block_norm g)
  have hv := C.survive_factors ha hj _ drop_stable (Rect.lower_compact T (Local.order l) _)
    hg h (elliptic_nplus T l) (elliptic_nplus T l)
    (left_kills hs C hj) (right_kills hs C hj) sl sr
  exact Survive.product _ hv.1 hv.2

include l in
theorem all_ranks (e : K ≃+* ℂ) :
    letI := T.top
    letI := T.ring
    faithfulFlags ι P.F K := by
  letI := T.top
  letI := T.ring
  suffices ∀ n : ℕ, Fintype.card ι = n → faithfulFlags ι P.F K from this _ rfl
  intro n hn
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases subsingleton_or_nontrivial ι with
    | inl h => exact small_rank
    | inr h =>
      intro A C ha hc hd hac he
      by_contra hca
      obtain ⟨S,hs,hn'⟩ := proper_jacquet T (Local.order l) e A C ha hc ⟨hac,hca⟩
      obtain ⟨⟨a,ha'⟩,⟨b,hb'⟩⟩ := hs.1
      have hl : Fintype.card ↥S < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p:=fun i ↦ i ∈ S) (x:=b) hb'
      have hr : Fintype.card ↥Sᶜ < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p:=fun i ↦ i ∈ Sᶜ) (x:=a) (fun h ↦ h ha')
      have hv := two_factors T l hs (ih _ hl (ι:=↥S) rfl) (ih _ hr (ι:=↥Sᶜ) rfl)
      apply hn'
      apply hv.radical block_normal _ ha hc hd hac he
      intro x hx
      let u : Nplus ι P.F := ⟨x,hx⟩
      exact ⟨_,project_mem hs u,_,residual_mem hs u,(project_mul hs u).symm⟩

end BUFM.LLC
end

end


-- LSteinberg
section





set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology
variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P) {S : Set ι}

include l in
/-- Irreducibility of the full Steinberg flag quotient in every rank. -/
theorem steinberg [CharZero K] (e : K ≃+* ℂ) :
    letI := T.top
    letI := T.ring
    Panel.Frame.IrreducibleSmooth (P:=P) (Rect.twisted (lower ι P.F) (Rect.steps ι P.F)
      (1 : GL ι P.F →* K)) := by
  letI := T.top
  letI := T.ring
  let Q := Drop ι P.F K
  have hz (v : Fl ι P.F K) : Q.mkQ v = 0 ↔ v ∈ Q := Submodule.Quotient.mk_eq_zero Q
  constructor
  · have h : ¬ ⊤ ≤ Q := fun h ↦ drop_proper T l (top_unique h)
    obtain ⟨v,_,hv⟩ := SetLike.not_le_iff_exists.mp h
    exact ⟨Q.mkQ v,0,mt (hz v).mp hv⟩
  · intro v
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective v
    obtain ⟨U,hU⟩ := tr_smooth.open_fix x
    exact ⟨U,fun g hg ↦ congrArg Q.mkQ (hU g hg)⟩
  intro V hv
  have hs : Stable (tr ι P.F K) (V.comap Q.mkQ) := fun g v h ↦ hv g (Q.mkQ v) h
  have hq : Q ≤ V.comap Q.mkQ := fun v h ↦ by
    change Q.mkQ v ∈ V
    rw [(hz v).mpr h]
    exact V.zero_mem
  rcases simple_mod T l (all_ranks T l e) (V.comap Q.mkQ) hs hq with h|h
  · left
    apply bot_unique
    intro x hx
    obtain ⟨v,rfl⟩ := Q.mkQ_surjective x
    exact (hz v).mpr (h.le (show v ∈ V.comap Q.mkQ from hx))
  right
  apply top_unique
  intro x _
  obtain ⟨v,rfl⟩ := Q.mkQ_surjective x
  exact (show v ∈ V.comap Q.mkQ from h.ge Submodule.mem_top)

#print axioms steinberg

end BUFM.LLC
end

end


-- YFibre
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

variable {U : Subgroup G}

theorem restricted_witness (hU : LocallyBounded U) [U.Normal]
    (D : Set G) (hc : IsCompact D) (f : smoothVectors t)
    (he : ∀ y, f.val y ∈ Delta t (U.subgroupOf B)) :
    ∃ L : Subgroup G, L ≤ U ∧ IsCompact (L : Set G) ∧
      ∀ x ∈ D, f.val x ∈ Delta t (slice B L x) := by
  haveI := isCompact_iff_compactSpace.mp hc
  let A := Set.range (fun x : D ↦ f.val x)
  have ha : A.Finite := ((induction_lc f).comp_continuous
    (continuous_subtype_val (p:=fun x ↦ x ∈ D))).range_finite
  have hu (a) (ha : a ∈ A) : a ∈ Delta t (U.subgroupOf B) := by
    obtain ⟨x,rfl⟩ := ha
    exact he x
  choose F hF hE using fun x hx ↦ finite_differences (hu x hx)
  let E := ⋃ a : A, (F a.val a.prop : Set B)
  haveI := ha.fintype
  have hf : E.Finite := Set.finite_iUnion fun _ ↦ Finset.finite_toSet _
  let ϕ (z : G × B) := z.1⁻¹ * z.2.val * z.1
  have hϕ : Continuous ϕ := (continuous_fst.inv.mul
    (continuous_subtype_val.comp continuous_snd)).mul continuous_fst
  have hm : ϕ '' (D ×ˢ E) ⊆ U := by
    rintro _ ⟨⟨x,u⟩,⟨_,hu⟩,rfl⟩
    obtain ⟨⟨a,hA⟩,ha⟩ := Set.mem_iUnion.mp hu
    have hk : u.val ∈ U := hF a hA _ ha
    simpa [ϕ] using Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hk x⁻¹
  obtain ⟨L,hl,hl',hL⟩ := hU _ ((hc.prod hf.isCompact).image hϕ) hm
  refine ⟨L,hl,hl',fun x hx ↦ hE _ ⟨⟨x,hx⟩,rfl⟩ _ ?_⟩
  intro y hy
  exact slice_iff.mpr (hL ⟨(x,y),⟨hx,Set.mem_iUnion.mpr
    ⟨⟨f.val x,⟨⟨x,hx⟩,rfl⟩⟩,hy⟩⟩,rfl⟩)

open Jacquet.Factors
variable [CharZero K] [U.Normal]

theorem vanish_values (hU : LocallyBounded U) (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (x : smoothVectors t) (hx : Bounded B x.val)
    (he : ∀ g, x.val g ∈ Delta t (U.subgroupOf B)) :
    x ∈ Delta (translate t) U := by
  obtain ⟨D,hD,hd⟩ := hx
  obtain ⟨L,hL,hc,he⟩ := restricted_witness hU D hD x he
  exact delta_mono _ hL (pointwise_zero ht hB hc x (fun g _ ↦ slice_all _ hd he g))

theorem stable_delta : Stable t (Delta t (U.subgroupOf B)) := by
  intro b _ hx
  exact delta_norm (fun _ hy ↦ Subgroup.Normal.conj_mem
    (inferInstance : (U.subgroupOf B).Normal) _ hy _) hx

def fibre (t : B →* End K V) (U : Subgroup G) [U.Normal] :
    B →* End K (V ⧸ Delta t (U.subgroupOf B)) := quotient stable_delta

theorem fibre_equiv (b : B) (v : V) :
    (Delta t (U.subgroupOf B)).mkQ (t b v) =
      fibre t U b ((Delta t (U.subgroupOf B)).mkQ v) := rfl

theorem fibre_rad (b : B) (hb : b ∈ U.subgroupOf B) : fibre t U b = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (Delta t (U.subgroupOf B)).mkQ_surjective x
  rw [← fibre_equiv,End.one_apply]
  apply sub_eq_zero.mp
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact diff t hb v

end Mackey
end BUFM.LLC
end

end


-- YTransport
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

variable [T2Space G] [CharZero K] [U.Normal]
    {τ : G →* End K W} {L₀ : Subgroup G}

theorem broad_transport (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (hU : LocallyBounded U) (hL : Chunk U L₀)
    (p : Projection B U) (h : ∀ g : G, ∃ b ∈ B, ∃ u ∈ U, g = b*u)
    (hτ : ∀ u ∈ U, τ u = 1)
    (M : Member (translate t) τ (fun x ↦ Bounded B x.val)) :
    Nonempty (Member (weighted (transfer hB hL) t) (τ.comp B.subtype)) := by
  let D := Delta t (U.subgroupOf B)
  let f := injectSections D.mkQ (fibre_equiv (U:=U) (t:=t))
  have hd (x) (hx : x ∈ M.A) (hh : f x = 0) : M.p x = 0 := by
    apply member_vanish (loc_elliptic hU) (induction_fixed _) hτ M x hx
    apply vanish_values hU ht hB x (M.prop _ hx)
    intro g
    exact (Submodule.Quotient.mk_eq_zero D).mp
      (show D.mkQ (x.val g) = 0 from congrArg (fun z : smoothVectors (fibre t U) ↦ z.val g) hh)
  have hb (x) (hx : x ∈ M.A) : Bounded B (f x).val := by
    obtain ⟨C,hC,hc⟩ := M.prop x hx
    exact ⟨C,hC,fun g hn ↦ hc g (fun hh ↦ hn (by change D.mkQ (x.val g) = 0; rw [hh,map_zero]))⟩
  let N : Member (translate (fibre t U)) τ (fun x ↦ Bounded B x.val) :=
    M.pass f (fun _ _ _ ↦ rfl) hb hd
  let F : Geometry (fibre t U) U L₀ := ⟨hB,hU,hL,fibre_rad⟩
  let A := transport F p h hτ N
  let ρ := weighted (transfer (K:=K) hB hL) t
  let σ := weighted (transfer (K:=K) hB hL) (fibre t U)
  have he (g) (x) : D.mkQ (ρ g x) = σ g (D.mkQ x) :=
    map_smul D.mkQ _ (t g x)
  refine ⟨⟨A.A.comap D.mkQ,?_,A.p.comp D.mkQ,?_,?_,fun _ _ ↦ trivial⟩⟩
  · intro g x hx
    change D.mkQ (ρ g x) ∈ A.A
    rw [he]
    exact A.stable _ _ hx
  · intro g x hx
    change A.p (D.mkQ (ρ g x)) = _
    rw [he]
    exact A.law g _ hx
  obtain ⟨y,hy,hh⟩ := A.ne
  obtain ⟨x,rfl⟩ := D.mkQ_surjective y
  exact ⟨x,hy,hh⟩

#print axioms broad_transport
end Mackey
end BUFM.LLC
end

end
