import BlockTopology
import CoreBatch00638
import CoreBatch00639
import CoreBatch00650
import CoreBatch00621
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


-- TranslatedCharts
section




/-! # The local twist in every translated Morse coordinate chart -/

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

structure Charts (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Pieces d) (n : ℕ) where
  patch : NormalChart E A.U n
  boundary : ∀ z : A.U, z.val ∉ interior A.U →
    ‖(patch.chart.symm z).val.2‖ = patch.radius
  sign : patch.sign = -1

namespace Charts
variable (D : Charts E A n)

def localTurn : A.U ≃ₜ A.U :=
  (D.patch.chart.symm.trans (twist E D.patch.pos)).trans D.patch.chart

theorem locks : A.locks D.localTurn := by
  intro z hz
  change D.patch.chart (twist E D.patch.pos (D.patch.chart.symm z)) = z
  rw [rim_fixed _ _ (D.boundary z hz),Homeomorph.apply_symm_apply]

theorem local_projection (e : ∃ i, ∀ x, d i x = x) [Finite I] :
    D.patch.radial ⟨A.assemble _ D.locks,(A.assemble _ D.locks).continuous⟩ := by
  intro z
  refine ⟨D.localTurn (D.patch.chart z),(A.at_basic D.localTurn e _).symm,?_⟩
  change (axis (D.patch.chart.symm (D.patch.chart
    (twist E D.patch.pos (D.patch.chart.symm (D.patch.chart z)))))).val = _
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,projection,D.sign]

end Charts

end BUFM.Singular
end
end


-- ExteriorTransport
section


/-! # Trivializing the exterior with a prescribed boundary frame -/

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
variable {Y B : Type*} [TopologicalSpace B] [TopologicalSpace Y] {p : Y → B}
    {D : Charts E A n} {δ : C(↥disc,B)} {ρ : C(X,Y)}

/-- Data over the disk, with no choice of a loop or return map. -/
structure Collar (p : Y → B) (D : Charts E A n) (δ : C(↥disc,B)) (ρ : C(X,Y)) where
  chart : I → C(Block E D.patch.radius,Y)
  over : ∀ i z, p (chart i z) = δ (pointAt z)
  reference : ∀ i z, chart i (unitVector z) = ρ (d i (D.patch.chart z).val)
  outside : C((↥disc) × A.rest,Y)
  base : ∀ t x, p (outside (t,x)) = δ t
  initial : ∀ x : A.rest, outside (circlePoint 0,x) = ρ x.val
  overlap : ∀ i (t : ↥disc) (x : A.U) (hx : d i x.val ∈ A.rest) (hb : x.val ∉ interior A.U),
    chart i (faceAt D.patch.pos t (D.patch.chart.symm x) (D.boundary x hb)) =
      outside (t,⟨d i x.val,hx⟩)
namespace Collar
variable (C : Collar p D δ ρ)

def inside (i : I) : C((↥unitInterval) × A.U,Y) where
  toFun x := C.chart i (travel D.patch.pos x.1 (D.patch.chart.symm x.2))
  continuous_toFun := (C.chart i).continuous.comp ((travel_continuous D.patch.pos).comp
    (continuous_fst.prodMk (D.patch.chart.symm.continuous.comp continuous_snd)))

def remaining : C((↥unitInterval) × A.rest,Y) where
  toFun x := C.outside (circlePoint x.1,x.2)
  continuous_toFun := C.outside.continuous.comp
    ((circle_continuous.comp continuous_fst).prodMk continuous_snd)

theorem join : A.joins C.inside C.remaining := by
  intro i t x hx
  have hb : x.val ∉ interior A.U := by
    intro u
    apply hx i
    rw [Pieces.region, ← (d i).image_interior]
    exact ⟨_,u,rfl⟩
  change C.chart i (travel D.patch.pos t (D.patch.chart.symm x)) = _
  rw [at_rim _ _ _ (D.boundary x hb)]
  exact C.overlap i _ x hx hb

variable [Finite I]

def lift : C((↥unitInterval) × X,Y) :=
  ⟨A.blend C.inside C.remaining,A.continuous _ _ C.join⟩

theorem lift_on (i : I) (s : ↥unitInterval) (x : A.U) :
    C.lift (s,d i x.val) = C.chart i (travel D.patch.pos s (D.patch.chart.symm x)) :=
  A.applied _ _ i s x

theorem lift_off (s : ↥unitInterval) (x : A.rest) :
    C.lift (s,x.val) = C.outside (circlePoint s,x) := A.outside_eq _ _ C.join s x
end Collar

end BUFM.Singular
end
end


-- CircuitLift
section


/-! # Computing the geometric return around all the nodes -/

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
variable {Y B : Type*} [TopologicalSpace B] [TopologicalSpace Y] {p : Y → B}
    {D : Charts E A n} {δ : C(↥disc,B)} {ρ : C(X,Y)}
namespace Collar
variable (C : Collar p D δ ρ)
variable [Finite I]

theorem lift_over (s : ↥unitInterval) (x : X) :
    p (C.lift (s,x)) = δ (circlePoint s) := by
  rcases A.alternative x with ⟨i,z,hz,rfl⟩|hx
  · rw [C.lift_on i s ⟨z,hz⟩,C.over,travel_over]
  rw [C.lift_off s ⟨x,hx⟩,C.base]

theorem lift_start (x : X) : C.lift (0,x) = ρ x := by
  rcases A.alternative x with ⟨i,z,hz,rfl⟩|hx
  · rw [C.lift_on i 0 ⟨z,hz⟩,at_start,C.reference,Homeomorph.apply_symm_apply]
  rw [C.lift_off 0 ⟨x,hx⟩,C.initial]

theorem lift_end (x : X) : C.lift (1,x) = ρ (A.assemble D.localTurn D.locks x) := by
  change _ = ρ (A.apply D.localTurn x)
  rcases A.alternative x with ⟨i,z,hz,rfl⟩|hx
  · rw [C.lift_on i 1 ⟨z,hz⟩,at_end,C.reference,A.at_piece D.localTurn i ⟨z,hz⟩]
    rfl
  rw [C.lift_off 1 ⟨x,hx⟩,←circle_closed,C.initial,A.at_rest D.localTurn D.locks x hx]
end Collar

end BUFM.Singular
end
end


-- VertexSubdivision
section


/-! # Subdivision as a chain operation for chosen centres -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {V : Type u} {W : Type v} {T : Type w}

abbrev Mark (V : Type u) := ∀ n, Corners V n → V

variable (p : Mark V) (q : Mark W)

def subdiv : ∀ n : ℕ, Poly V n →+ Poly V n
  | 0 => AddMonoidHom.id _
  | n+1 => FreeAbelianGroup.lift fun a ↦ cone n (p (n+1) a) (subdiv n (bd n (of a)))

theorem subdiv_zero (c : Poly V 0) : subdiv p 0 c = c := rfl

theorem subdiv_of (a : Corners V (n+1)) :
    subdiv p (n+1) (of a) = cone n (p (n+1) a) (subdiv p n (bd n (of a))) := by
  rw [subdiv,FreeAbelianGroup.lift.of]

theorem bd_subdiv (c : Poly V (n+1)) :
    bd n (subdiv p (n+1) c) = subdiv p n (bd n c) := by
  induction n with
  | zero =>
    have h : (bd 0).comp (subdiv p 1) = (subdiv p 0).comp (bd 0) := by
      apply FreeAbelianGroup.lift.ext
      intro a
      simp only [AddMonoidHom.comp_apply,subdiv_of,subdiv_zero,bd_cone_zero,aug_bd,
        zero_smul,sub_zero]
    exact DFunLike.congr_fun h c
  | succ n ih =>
    have h : (bd (n+1)).comp (subdiv p (n+2)) = (subdiv p (n+1)).comp (bd (n+1)) := by
      apply FreeAbelianGroup.lift.ext
      intro a
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,subdiv_of,bd_cone,ih,
        bd_sq,map_zero,map_zero,sub_zero]
    exact DFunLike.congr_fun h c

def Compatible (f : V → W) := ∀ n (a : Corners V n), f (p n a) = q n (f ∘ a)

theorem subdiv_send (f : V → W) (hf : Compatible p q f) (c : Poly V n) :
    subdiv q n (send n f c) = send n f (subdiv p n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (subdiv q (n+1)).comp (send (n+1) f) =
        (send (n+1) f).comp (subdiv p (n+1)) := by
      apply FreeAbelianGroup.lift.ext
      intro a
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,subdiv_of,send_cone,
        hf,← ih,← bd_send,send_of,subdiv_of]
    exact DFunLike.congr_fun h c

def iterate : ∀ (k n : ℕ), Poly V n →+ Poly V n
  | 0, _ => AddMonoidHom.id _
  | k+1, n => (subdiv p n).comp (iterate k n)

theorem iterate_succ (k : ℕ) (c : Poly V n) :
    iterate p (k+1) n c = subdiv p n (iterate p k n c) := rfl

theorem iterate_zero (k : ℕ) (c : Poly V 0) : iterate p k 0 c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ,subdiv_zero,ih]

theorem bd_iterate (k : ℕ) (c : Poly V (n+1)) :
    bd n (iterate p k (n+1) c) = iterate p k n (bd n c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ,bd_subdiv,ih,iterate_succ]

theorem iterate_send (f : V → W) (hf : Compatible p q f) (k : ℕ) (c : Poly V n) :
    iterate q k n (send n f c) = send n f (iterate p k n c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ,ih,subdiv_send p q f hf,iterate_succ]

end Cell
end BUFM.Singular

end
end


-- GeneratedChains
section


/-! # Linear propagation of support conditions on finite chains -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {V : Type u} {W : Type v} {T : Type w}

variable {P : V → Prop} {Q : W → Prop} {G : Type w} [AddCommGroup G]

def built (P : V → Prop) (c : FreeAbelianGroup V) : Prop :=
  ∀ A : AddSubgroup (FreeAbelianGroup V), (∀ a, P a → of a ∈ A) → c ∈ A

theorem seed {a : V} (h : P a) : built P (of a) := fun _ ha ↦ ha a h

theorem built.map {c : FreeAbelianGroup V} (hc : built P c)
    (f : FreeAbelianGroup V →+ FreeAbelianGroup W)
    (h : ∀ a, P a → built Q (f (of a))) : built Q (f c) := by
  intro A ha
  exact hc (A.comap f) fun a hp ↦ h a hp A ha

theorem built.inside {c : FreeAbelianGroup V} (hc : built P c)
    (f : FreeAbelianGroup V →+ G) (B : AddSubgroup G)
    (h : ∀ a, P a → f (of a) ∈ B) : f c ∈ B :=
  hc (B.comap f) h

theorem buildSum {I : Type*} [Fintype I] (a : I → FreeAbelianGroup V)
    (w : I → ℤ) (g : ∀ i, built P (a i)) : built P (∑ i, w i • a i) :=
  fun B h ↦ B.sum_mem fun i _ ↦ B.zsmul_mem (g i B h) (w i)

theorem buildAny (P : V → Prop) (h : ∀ a, P a) (c : FreeAbelianGroup V) : built P c := by
  intro A ha
  induction c using FreeAbelianGroup.induction_on with
  | C0 => exact A.zero_mem
  | C1 a => exact ha a (h a)
  | Cn a e => exact A.neg_mem e
  | Cp a b e f => exact A.add_mem e f

end Cell
end BUFM.Singular

end
end


-- AffineCorners
section


/-! # Affine realization of ordered simplex chains -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}

def point (n : ℕ) (i : Fin (n+1)) : Simplex n :=
  ⟨_,single_mem_stdSimplex ℝ i⟩

def centre (n : ℕ) : Simplex n :=
  ⟨fun _ ↦ ((n:ℝ)+1)⁻¹,fun _ ↦ by positivity,by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)⟩

def span (a : Corners (Simplex m) n) : C(Simplex n,Simplex m) where
  toFun x := ⟨fun j ↦ ∑ i, x.val i * (a i).val j, fun j ↦
    sum_nonneg fun i _ ↦ mul_nonneg (x.prop.1 i) ((a i).prop.1 j), by
      rw [sum_comm]
      simp only [← Finset.mul_sum, fun i ↦ (a i).prop.2, mul_one, x.prop.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact continuous_finset_sum _ fun i _ ↦
      ((continuous_apply _).comp continuous_subtype_val).mul continuous_const

theorem span_at (a : Corners (Simplex m) n) (x : Simplex n) (j : Fin (m+1)) :
    (span a x).val j = ∑ i, x.val i * (a i).val j := rfl

theorem span_corners (n : ℕ) : span (point n) = ContinuousMap.id _ := by
  ext x j
  simp [span_at,point,Pi.single_apply]

theorem span_reindex (a : Corners (Simplex m) n) (f : Fin (d+1) → Fin (n+1)) :
    (span a).comp (affine f) = span (a ∘ f) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  exact integrate f x (fun i ↦ (a i).val j)

theorem reindex_span (f : Fin (m+1) → Fin (d+1)) (a : Corners (Simplex m) n) :
    (affine f).comp (span a) = span (affine f ∘ a) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  change bary f (span a x) j = ∑ i, x.val i * bary f (a i) j
  simp only [bary,span_at,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by split <;> simp_all

theorem reindex_point (f : Fin (n+1) → Fin (m+1)) :
    affine f ∘ point n = point m ∘ f := by
  funext i
  apply Subtype.ext
  funext j
  change bary f (point n i) j = (point m (f i)).val j
  rw [bary,Finset.sum_eq_single i]
  · simp [point,Pi.single_apply,eq_comm]
  · intro k _ hk
    simp [point,Pi.single_apply,hk]
  simp

def mid (m : ℕ) : Mark (Simplex m) := fun n a ↦ span a (centre n)

theorem mid_natural (f : Fin (m+1) → Fin (d+1)) :
    Compatible (mid m) (mid d) (affine f) :=
  fun n a ↦ DFunLike.congr_fun (reindex_span f a) (centre n)

end Cell
end BUFM.Singular

end
end


-- SpatialSupport
section



/-! # Support of a chain and comparison on a subspace -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair

variable {A B : Set X} {D : Set Y}
theorem support_of {s : C(Simplex n,X)} (h : ∀ x, s x ∈ A) :
    of s ∈ supported A n := by
  let r : C(Simplex n,A) := ⟨fun x ↦ ⟨s x,h x⟩,s.continuous.subtype_mk h⟩
  exact ⟨of r, chains_simplex (inclusion A) r⟩

theorem support_test {G : Type w} [AddCommGroup G] (f : Chain X n →+ G)
    (E : AddSubgroup G) (h : ∀ s : C(Simplex n,X), (∀ x, s x ∈ A) → f (of s) ∈ E)
    {c : Chain X n} (hc : c ∈ supported A n) : f c ∈ E := by
  obtain ⟨b,rfl⟩ := hc
  refine (buildAny (fun _ ↦ True) (fun _ ↦ trivial) b).inside
    (f.comp (chains n (inclusion A))) E ?_
  intro s _
  rw [AddMonoidHom.comp_apply,chains_simplex]
  exact h _ fun x ↦ (s x).prop

theorem support_image {c : Chain X n} (hc : c ∈ supported A n) (f : C(X,Y))
    (h : Set.MapsTo f A D) : chains n f c ∈ supported D n :=
  support_test (chains n f) _ (fun s hs ↦ by
    rw [chains_simplex]
    exact support_of fun x ↦ h (hs x)) hc

theorem support_mono (h : A ⊆ B) (n : ℕ) : supported A n ≤ supported B n := by
  intro c hc
  exact support_test (AddMonoidHom.id _) _ (fun s hs ↦ support_of (fun x ↦ h (hs x))) hc

theorem support_edge {c : Chain X (n+1)} (hc : c ∈ supported A (n+1)) :
    boundary n c ∈ supported A n := by
  obtain ⟨b,rfl⟩ := hc
  exact ⟨boundary n b,(natural _ _).symm⟩

def small (A B : Set X) (n : ℕ) := supported A n ⊔ supported B n

end Cell
end BUFM.Singular

end
end


-- RelativeGenerator
section


/-! # A relative generator tested directly on integral chains -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}

def nulls (A : Set X) (n : ℕ) : AddSubgroup (Chain X n) :=
  (boundary (X:=X) n).range ⊔ supported A n

def Generates (A : Set X) (a : Chain X (n+1)) : Prop :=
  boundary n a ∈ supported A n ∧
    ∀ c : Chain X (n+1), boundary n c ∈ supported A n →
      ∃! k : ℤ, c - k • a ∈ nulls A (n+1)

theorem trivial_bdy (A : Set X) (c : Chain X (n+1)) :
    boundary n c ∈ nulls A n :=
  AddSubgroup.mem_sup_left ⟨c,rfl⟩

theorem trivial_support {c : Chain X n} (h : c ∈ supported A n) : c ∈ nulls A n :=
  AddSubgroup.mem_sup_right h

theorem nulls_maps {f : C(X,Y)} (h : Set.MapsTo f A D) {c : Chain X n}
    (hc : c ∈ nulls A n) : chains n f c ∈ nulls D n := by
  obtain ⟨_,⟨b,rfl⟩,a,ha,rfl⟩ := AddSubgroup.mem_sup.mp hc
  rw [map_add,← natural]
  exact (nulls D n).add_mem (trivial_bdy _ _) (trivial_support (support_image ha f h))

theorem valid_maps {f : C(X,Y)} (h : Set.MapsTo f A D) {c : Chain X (n+1)}
    (hc : boundary n c ∈ supported A n) : boundary n (chains (n+1) f c) ∈ supported D n := by
  rw [natural]
  exact support_image hc f h

theorem valid_sub {a b : Chain X (n+1)}
    (ha : boundary n a ∈ supported A n) (hb : boundary n b ∈ supported A n) (k : ℤ) :
    boundary n (a - k • b) ∈ supported A n := by
  rw [map_sub,map_zsmul]
  exact (supported A n).sub_mem ha ((supported A n).zsmul_mem hb _)

theorem relative_eq {a b : Chain X n} (h : a-b ∈ nulls A n) {z : Chain X n} :
    a-z ∈ nulls A n ↔ b-z ∈ nulls A n := by
  constructor
  · intro e
    simpa only [sub_sub_sub_cancel_left] using (nulls A n).sub_mem e h
  intro e
  simpa only [sub_add_sub_cancel] using (nulls A n).add_mem h e

theorem cylinder_support {f g : C(X,Y)} {H : f.Homotopy g}
    (h : ∀ t x, x ∈ A → H (t,x) ∈ D) {c : Chain X n} (hc : c ∈ supported A n) :
    cylinder H n c ∈ supported D (n+1) := by
  refine support_test (cylinder H n) _ ?_ hc
  intro s hs
  rw [cylinder_simplex]
  refine (supported D (n+1)).sum_mem fun i _ ↦
    (supported D (n+1)).zsmul_mem (support_of ?_) _
  intro x
  exact h _ _ (hs _)

theorem homotopy_rel {f : C(X,X)} (H : (ContinuousMap.id X).Homotopy f)
    (h : ∀ t x, x ∈ A → H (t,x) ∈ A) {c : Chain X (n+1)}
    (hc : boundary n c ∈ supported A n) : chains (n+1) f c - c ∈ nulls A (n+1) := by
  have e := prism_identity H c
  rw [chains_id] at e
  rw [← e]
  exact (nulls A (n+1)).add_mem (trivial_bdy _ _) (trivial_support (cylinder_support h hc))

end Cell
end BUFM.Singular

end
end


-- AffineRealization
section


/-! # Evaluating vertex chains under singular simplices -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def realize (n : ℕ) (s : C(Simplex m,X)) : Poly (Simplex m) n →+ Chain X n :=
  FreeAbelianGroup.map (fun a ↦ s.comp (span a))

theorem realize_of (s : C(Simplex m,X)) (a : Corners (Simplex m) n) :
    realize n s (of a) = of (s.comp (span a)) := rfl

theorem realize_id (s : C(Simplex m,X)) : realize m s (of (point m)) = of s := by
  rw [realize_of,span_corners]
  rfl

theorem realize_send (s : C(Simplex m,X)) (f : Fin (d+1) → Fin (m+1))
    (c : Poly (Simplex d) n) :
    realize n s (send n (affine f) c) = realize n (s.comp (affine f)) c := by
  have h : (realize n s).comp (send n (affine f)) = realize n (s.comp (affine f)) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    rw [AddMonoidHom.comp_apply,send_of,realize_of,realize_of,ContinuousMap.comp_assoc,
      reindex_span]
  exact DFunLike.congr_fun h c

theorem chains_realize (f : C(X,Y)) (s : C(Simplex m,X)) (c : Poly (Simplex m) n) :
    chains n f (realize n s c) = realize n (f.comp s) c := by
  have h : (chains n f).comp (realize n s) = realize n (f.comp s) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    rw [AddMonoidHom.comp_apply,realize_of,chains_simplex,realize_of,ContinuousMap.comp_assoc]
  exact DFunLike.congr_fun h c

theorem boundary_realize (s : C(Simplex m,X)) (c : Poly (Simplex m) (n+1)) :
    boundary n (realize (n+1) s c) = realize n s (bd n c) := by
  have h : (boundary n).comp (realize (n+1) s) = (realize n s).comp (bd n) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp only [AddMonoidHom.comp_apply,realize_of,bd_of,boundary_simplex,map_sum,
      map_zsmul,face,ContinuousMap.comp_assoc,span_reindex]
  exact DFunLike.congr_fun h c

theorem bd_point (n : ℕ) : bd n (of (point (n+1))) =
    ∑ i : Fin (n+2),sign i.val • send n (face i) (of (point n)) := by
  simp only [bd_of,face,send_of,reindex_point]

end Cell
end BUFM.Singular

end
end


-- VertexHomotopy
section


/-! # Chain homotopy from iterated subdivision to the identity -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {V : Type u} {W : Type v} {T : Type w}
variable (p : Mark V) (q : Mark W)
variable (k : ℕ)

def prismMap : ∀ n, Poly V n →+ Poly V (n+1)
  | 0 => 0
  | n+1 => FreeAbelianGroup.lift fun a ↦ cone (n+1) (a 0)
      (iterate p k (n+1) (of a) - of a - prismMap n (bd n (of a)))

theorem prismMap_of (a : Corners V (n+1)) :
    prismMap p k (n+1) (of a) = cone (n+1) (a 0)
      (iterate p k (n+1) (of a) - of a - prismMap p k n (bd n (of a))) := by
  rw [prismMap,FreeAbelianGroup.lift.of]

theorem prismMap_send (f : V → W) (hf : Compatible p q f) (c : Poly V n) :
    prismMap q k n (send n f c) = send (n+1) f (prismMap p k n c) := by
  induction n with
  | zero => simp [prismMap]
  | succ n ih =>
    have h : (prismMap q k (n+1)).comp (send (n+1) f) =
        (send (n+2) f).comp (prismMap p k (n+1)) := by
      apply FreeAbelianGroup.lift.ext
      intro a
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,prismMap_of,send_cone,
        map_sub (send (n+1) f),map_sub (send (n+1) f),← ih,← bd_send,← iterate_send p q f hf,send_of,prismMap_of]
      rfl
    exact DFunLike.congr_fun h c

theorem prismMap_closed (c : Poly V (n+1))
    (h : ∀ a : Poly V (n+1), bd n
      (iterate p k (n+1) a - a - prismMap p k n (bd n a)) = 0) :
    bd (n+1) (prismMap p k (n+1) c) =
      iterate p k (n+1) c - c - prismMap p k n (bd n c) := by
  have e : (bd (n+1)).comp (prismMap p k (n+1)) =
      iterate p k (n+1) - AddMonoidHom.id _ - (prismMap p k n).comp (bd n) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply]
    rw [prismMap_of,bd_cone,h,map_zero,sub_zero]
  exact DFunLike.congr_fun e c

theorem prismMap_eq (c : Poly V (n+1)) :
    bd (n+1) (prismMap p k (n+1) c) =
      iterate p k (n+1) c - c - prismMap p k n (bd n c) := by
  induction n with
  | zero =>
    apply prismMap_closed
    intro a
    rw [map_sub,map_sub,bd_iterate,iterate_zero]
    simp [prismMap]
  | succ n ih =>
    apply prismMap_closed
    intro a
    rw [map_sub,map_sub,bd_iterate,ih,bd_sq,map_zero,sub_zero,sub_self]

end Cell
end BUFM.Singular

end
end


-- VertexMesh
section





/-! # Diameter control for barycentres of a finite array -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}

def mesh (a : Corners (Simplex m) n) (r : ℝ) : Prop :=
  ∀ i j l, (a i).val l - (a j).val l ≤ r

def enclosed (a : Corners (Simplex m) n) (b : Corners (Simplex m) d) : Prop :=
  ∀ l (s t : ℝ), (∀ i, (a i).val l ∈ Set.Icc s t) → ∀ j, (b j).val l ∈ Set.Icc s t

def factor (n : ℕ) : ℝ := n / ((n:ℝ)+1)

theorem factor_pos (n : ℕ) : 0 ≤ factor n := by unfold factor; positivity

theorem factor_lt (n : ℕ) : factor n < 1 := by
  unfold factor
  exact (div_lt_one (by positivity)).mpr (lt_add_one _)

theorem factor_mono (n : ℕ) : factor n ≤ factor (n+1) := by
  unfold factor
  rw [Nat.cast_add,Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem mesh_point (n : ℕ) : mesh (point n) 1 := by
  intro i j l
  simp only [point,Pi.single_apply]
  split_ifs <;> norm_num

theorem affine_interval (a : Corners (Simplex m) n) (x : Simplex n) (l : Fin (m+1))
    (s t : ℝ) (h : ∀ i, (a i).val l ∈ Set.Icc s t) : (span a x).val l ∈ Set.Icc s t := by
  rw [span_at]
  constructor
  · calc
      s = ∑ i, x.val i * s := by rw [← Finset.sum_mul,x.prop.2,one_mul]
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i).1 (x.prop.1 i)
  calc
    _ ≤ ∑ i, x.val i * t := sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (h i).2 (x.prop.1 i)
    _ = t := by rw [← Finset.sum_mul,x.prop.2,one_mul]

theorem erase_bound (f : Fin (n+1) → ℝ) (i : Fin (n+1)) {r : ℝ}
    (h : ∀ j, f j ≤ r) (e : f i = 0) : (∑ j, f j) ≤ n*r := by
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i),e,add_zero]
  calc
    _ ≤ ∑ _j ∈ (univ.erase i), r := sum_le_sum fun j _ ↦ h j
    _ = _ := by simp [Finset.card_erase_of_mem]

theorem to_mark {a : Corners (Simplex m) n} {r : ℝ} (h : mesh a r)
    (l : Fin (m+1)) (i : Fin (n+1)) :
    (a i).val l ∈ Set.Icc ((mid m n a).val l - factor n * r)
        ((mid m n a).val l + factor n * r) := by
  let v := fun j ↦ (a j).val l
  have g : (mid m n a).val l = ((n:ℝ)+1)⁻¹ * ∑ j, v j := by
    simp only [mid,span_at,centre,← Finset.mul_sum,v]
  have h₁ := erase_bound (fun j ↦ v j - v i) i (fun j ↦ h j i l) (sub_self _)
  have h₂ := erase_bound (fun j ↦ v i - v j) i (fun j ↦ h i j l) (sub_self _)
  simp only [Finset.sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at h₁ h₂
  rw [g,factor,Set.mem_Icc]
  change _ ≤ v i ∧ v i ≤ _
  have hp : 0 < (n:ℝ)+1 := by positivity
  constructor
  · field_simp
    rw [div_le_iff₀ hp]
    linarith
  field_simp
  rw [le_div_iff₀ hp]
  linarith

end Cell
end BUFM.Singular

end
end


-- CollapsedPairs
section


/-! # A controlled neighborhood of a subspace and the inverse off it -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}
variable {f : C(X,Y)}

structure Squeeze (A U : Set X) where
  r : C(X,X)
  path : (ContinuousMap.id X).Homotopy r
  stays : ∀ t x, x ∈ A → path (t,x) ∈ A
  compress : Set.MapsTo r U A

/-- The comparison may identify points of the distinguished subspaces.
    Their complements must be identified pointwise. -/
structure Reduction (A : Set X) (D : Set Y) (f : C(X,Y)) where
  closed : IsClosed D
  fibre : ∀ x, f x ∈ D ↔ x ∈ A
  away : C(↥(Dᶜ : Set Y),X)
  section_eq : ∀ y, f (away y) = y.val
  inverse_eq : ∀ x (h : f x ∉ D), away ⟨f x,h⟩ = x
  V : Set Y
  opened : IsOpen V
  inside : D ⊆ V
  L : Squeeze A (f ⁻¹' V)
  R : Squeeze D V
  comm : ∀ x, R.r (f x) = f (L.r x)

namespace Reduction
variable (G : Reduction A D f)
include G in
theorem respects : Set.MapsTo f A D := fun x hx ↦ (G.fibre x).mpr hx

include G in
theorem pre_closed : IsClosed A := by
  rw [show A = f ⁻¹' D from Set.ext (fun x ↦ (G.fibre x).symm)]
  exact G.closed.preimage f.continuous

def ret {s : C(Simplex n,Y)} (h : ∀ x, s x ∉ D) : C(Simplex n,X) :=
  G.L.r.comp (G.away.comp ⟨fun x ↦ ⟨s x,h x⟩,s.continuous.subtype_mk h⟩)

def back (n : ℕ) : Chain Y n →+ Chain X n :=
  FreeAbelianGroup.lift fun s ↦ if h : ∀ x, s x ∉ D then of (G.ret h) else 0

theorem back_ok {s : C(Simplex n,Y)} (h : ∀ x, s x ∉ D) :
    G.back n (of s) = of (G.ret h) := by rw [back,FreeAbelianGroup.lift.of,dif_pos h]

theorem back_zero {s : C(Simplex n,Y)} (h : ¬ ∀ x, s x ∉ D) :
    G.back n (of s) = 0 := by rw [back,FreeAbelianGroup.lift.of,dif_neg h]

theorem ret_on {s : C(Simplex n,Y)} (h : ∀ x, s x ∉ D) (x : Simplex n) :
    f (G.ret h x) = G.R.r (s x) := by
  change f (G.L.r (G.away ⟨s x,h x⟩)) = _
  rw [← G.comm,G.section_eq]

theorem back_close {c : Chain Y n} (hc : c ∈ supported G.V n) :
    G.back n c ∈ supported A n := by
  refine support_test (G.back n) _ ?_ hc
  intro s hs
  by_cases h : ∀ x, s x ∉ D
  · rw [G.back_ok h]
    apply support_of
    intro x
    change G.L.r (G.away ⟨s x,h x⟩) ∈ A
    apply G.L.compress
    change f (G.away ⟨s x,h x⟩) ∈ G.V
    rw [G.section_eq]
    exact hs x
  rw [G.back_zero h]
  exact AddSubgroup.zero_mem _

end Reduction

end Cell
end BUFM.Singular

end
end


-- SingularSubdivision
section



/-! # Subdivision and its homotopy on the integral singular chains -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (k : ℕ)

def cut (n : ℕ) : Chain X n →+ Chain X n :=
  FreeAbelianGroup.lift fun s ↦ realize n s (iterate (mid n) k n (of (point n)))

def fillIn (n : ℕ) : Chain X n →+ Chain X (n+1) :=
  FreeAbelianGroup.lift fun s ↦ realize (n+1) s (prismMap (mid n) k n (of (point n)))

theorem cut_of (s : C(Simplex n,X)) :
    cut k n (of s) = realize n s (iterate (mid n) k n (of (point n))) :=
  FreeAbelianGroup.lift.of _ _

theorem fillIn_of (s : C(Simplex n,X)) :
    fillIn k n (of s) = realize (n+1) s (prismMap (mid n) k n (of (point n))) :=
  FreeAbelianGroup.lift.of _ _

theorem cut_chain (f : C(X,Y)) (c : Chain X n) :
    cut k n (chains n f c) = chains n f (cut k n c) := by
  have h : (cut k n).comp (chains n f) = (chains n f).comp (cut k n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,chains_simplex,cut_of,cut_of,
      chains_realize]
  exact DFunLike.congr_fun h c

theorem fillIn_chain (f : C(X,Y)) (c : Chain X n) :
    fillIn k n (chains n f c) = chains (n+1) f (fillIn k n c) := by
  have h : (fillIn k n).comp (chains n f) = (chains (n+1) f).comp (fillIn k n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,chains_simplex,fillIn_of,fillIn_of,
      chains_realize]
  exact DFunLike.congr_fun h c

theorem cut_boundary (c : Chain X (n+1)) :
    boundary n (cut k (n+1) c) = cut k n (boundary n c) := by
  have h : (boundary n).comp (cut (X:=X) k (n+1)) = (cut k n).comp (boundary n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.comp_apply,cut_of,boundary_realize,bd_iterate,bd_point,
      boundary_simplex,map_sum,map_zsmul,face,iterate_send _ _ _ (mid_natural _),realize_send]
  exact DFunLike.congr_fun h c

theorem deformation (c : Chain X (n+1)) :
    boundary (n+1) (fillIn k (n+1) c) = cut k (n+1) c - c - fillIn k n (boundary n c) := by
  have h : (boundary (n+1)).comp (fillIn (X:=X) k (n+1)) =
      cut k (n+1) - AddMonoidHom.id _ - (fillIn k n).comp (boundary n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
      fillIn_of,boundary_realize,prismMap_eq,map_sub,realize_id,bd_point,cut_of,
      boundary_simplex,map_sum,map_zsmul,face,prismMap_send _ _ _ _ (mid_natural _),realize_send]
  exact DFunLike.congr_fun h c

end Cell
end BUFM.Singular

end
end


-- SubdivisionMesh
section



/-! # Geometric decay of the mesh under repeated subdivision -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}

variable {r : ℝ} {a : Corners (Simplex m) (n+1)} {b : Corners (Simplex m) n}

theorem enclosed_face (i : Fin (n+2)) (h : enclosed (a ∘ skipIndex i) b) : enclosed a b :=
  fun l s t ha ↦ h l s t (fun j ↦ ha (skipIndex i j))

theorem enclosed_join (h : enclosed a b) :
    enclosed a (join (mid m (n+1) a) b) := by
  intro l s t hs j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [join_zero]
    exact affine_interval a _ l s t hs
  rw [join_next]
  exact h l s t hs k

theorem mesh_join (hr : 0 ≤ r) (ha : mesh a r) (hb : enclosed a b)
    (h : mesh b (factor n * r)) :
    mesh (join (mid m (n+1) a) b) (factor (n+1) * r) := by
  intro i j l
  have h' := hb l _ _ (to_mark ha l)
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [join_zero]
    refine Fin.cases ?_ (fun u ↦ ?_) j
    · rw [join_zero,sub_self]
      exact mul_nonneg (factor_pos _) hr
    rw [join_next]
    exact sub_le_comm.mp (h' u).1
  rw [join_next]
  refine Fin.cases ?_ (fun u ↦ ?_) j
  · rw [join_zero]
    exact sub_le_iff_le_add.mpr ((h' k).2.trans_eq (add_comm _ _))
  rw [join_next]
  exact (h k u l).trans (mul_le_mul_of_nonneg_right (factor_mono n) hr)

theorem subdiv_inside {a : Corners (Simplex m) n} (hr : 0 ≤ r) (ha : mesh a r) :
    built (fun b ↦ enclosed a b ∧ mesh b (factor n*r)) (subdiv (mid m) n (of a)) := by
  induction n with
  | zero =>
    rw [subdiv_zero]
    apply seed
    refine ⟨fun _ _ _ h ↦ h,?_⟩
    intro i j l
    rw [show i = j by omega,sub_self]
    exact mul_nonneg (factor_pos _) hr
  | succ n ih =>
    rw [subdiv_of,bd_of,map_sum,map_sum]
    simp only [map_zsmul]
    apply buildSum
    intro i
    have e : mesh (a ∘ skipIndex i) r :=
      fun j k l ↦ ha (skipIndex i j) (skipIndex i k) l
    refine (ih e).map (cone n (mid m (n+1) a)) ?_
    intro b hb
    rw [cone_of]
    exact seed ⟨enclosed_join (enclosed_face i hb.1),
      mesh_join hr ha (enclosed_face i hb.1) hb.2⟩

theorem iterated_mesh (n k : ℕ) :
    built (fun b ↦ mesh b (factor n ^ k)) (iterate (mid n) k n (of (point n))) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact seed (mesh_point n)
  | succ k ih =>
    rw [iterate_succ,pow_succ']
    refine ih.map _ ?_
    intro a h
    exact fun B hh ↦ subdiv_inside (pow_nonneg (factor_pos _) _) h B (fun b hb ↦ hh b hb.2)

end Cell
end BUFM.Singular

end
end


-- RelativeComparison
section



/-! # Transfer of generators and subdivision of relative cycles -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}

variable {f : C(X,Y)}

theorem cut_valid (k : ℕ) {c : Chain X (n+1)} (hc : boundary n c ∈ supported A n) :
    boundary n (cut k (n+1) c) ∈ supported A n := by
  rw [cut_boundary]
  obtain ⟨b,e⟩ := hc
  exact ⟨cut k n b,by rw [← e,cut_chain]⟩

theorem cut_rel (k : ℕ) {c : Chain X (n+1)} (hc : boundary n c ∈ supported A n) :
    cut k (n+1) c - c ∈ nulls A (n+1) := by
  have e : fillIn k n (boundary n c) ∈ supported A (n+1) := by
    obtain ⟨b,hb⟩ := hc
    exact ⟨fillIn k n b,by rw [← hb,fillIn_chain]⟩
  rw [← sub_add_cancel (cut k (n+1) c - c) (fillIn k n (boundary n c)),← deformation]
  exact (nulls A _).add_mem (trivial_bdy _ _) (trivial_support e)

structure Compares (A : Set X) (D : Set Y) (f : C(X,Y)) (n : ℕ) : Prop where
  respects : Set.MapsTo f A D
  onto : ∀ b : Chain Y (n+1), boundary n b ∈ supported D n →
    ∃ c : Chain X (n+1), boundary n c ∈ supported A n ∧
      chains (n+1) f c - b ∈ nulls D (n+1)
  cancels : ∀ c : Chain X (n+1), boundary n c ∈ supported A n →
    chains (n+1) f c ∈ nulls D (n+1) → c ∈ nulls A (n+1)

theorem Compares.transfer (h : Compares A D f n) {a : Chain X (n+1)} (ha : Generates A a) :
    Generates D (chains (n+1) f a) := by
  refine ⟨valid_maps h.respects ha.1,?_⟩
  intro b hb
  obtain ⟨c,hc,e⟩ := h.onto b hb
  have iff (z : ℤ) :
      c - z • a ∈ nulls A (n+1) ↔ b - z • chains (n+1) f a ∈ nulls D (n+1) := by
    rw [← relative_eq e,← map_zsmul,← map_sub]
    exact ⟨nulls_maps h.respects, h.cancels _ (valid_sub hc ha.1 z)⟩
  obtain ⟨k,hk,hk'⟩ := ha.2 c hc
  exact ⟨k,(iff k).mp hk,fun j hj ↦ hk' j ((iff j).mpr hj)⟩

end Cell
end BUFM.Singular

end
end


-- InclusionChains
section


/-! # Chains on a subspace and the connecting comparison for three spaces -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}

theorem chains_injective (f : C(X,Y)) (h : Function.Injective f) (n : ℕ) :
    Function.Injective (chains n f) := by
  let g := fun a : C(Simplex n,X) ↦ f.comp a
  have hg : Function.Injective g := fun _ _ e ↦
    ContinuousMap.ext fun x ↦ h (DFunLike.congr_fun e x)
  let t := FreeAbelianGroup.lift (Function.extend g of (fun _ ↦ (0 : Chain X n)))
  have ht : t.comp (chains n f) = AddMonoidHom.id _ := by
    apply FreeAbelianGroup.lift.ext
    intro a
    rw [AddMonoidHom.comp_apply,chains_simplex]
    unfold t
    rw [FreeAbelianGroup.lift.of]
    exact hg.extend_apply _ _ _
  exact Function.LeftInverse.injective (g:=t) (fun a ↦ DFunLike.congr_fun ht a)

theorem in_injective (A : Set X) (n : ℕ) : Function.Injective (chains n (inclusion A)) :=
  chains_injective _ Subtype.val_injective n

theorem support_reflect (h : A ⊆ B) {c : Chain B n}
    (hc : chains n (inclusion B) c ∈ supported A n) :
    c ∈ supported (inclusion B ⁻¹' A) n := by
  obtain ⟨b,hb⟩ := hc
  let j : C(A,B) := ⟨fun x ↦ ⟨x.val,h x.prop⟩,continuous_subtype_val.subtype_mk _⟩
  have e : chains n j b = c := by
    apply in_injective B n
    rw [← chains_comp]
    exact hb
  rw [← e]
  refine (buildAny (fun _ ↦ True) (fun _ ↦ trivial) b).inside _ _ ?_
  intro s _
  rw [chains_simplex]
  exact support_of fun x ↦ (s x).prop

theorem support_into {c : Chain B n} (hc : c ∈ supported (inclusion B ⁻¹' A) n) :
    chains n (inclusion B) c ∈ supported A n :=
  support_image hc _ fun _ h ↦ h

theorem support_bdy {c : Chain B (n+1)} {a : Chain X (n+2)}
    (h : chains (n+1) (inclusion B) c = boundary (n+1) a) :
    boundary n c = 0 := by
  apply in_injective B n
  rw [← natural,h,square,map_zero]

/-- If every relative cycle of the outer pair is null, the connecting map
    detects zero classes for the intermediate pair. -/
theorem connecting (h : A ⊆ B)
    (exactness : ∀ c : Chain X (n+1), boundary n c ∈ supported A n → c ∈ nulls A (n+1))
    {c : Chain X (n+1)} {b : Chain B n}
    (e : boundary n c - chains n (inclusion B) b ∈ supported A n) :
    c ∈ nulls B (n+1) ↔ b ∈ nulls (inclusion B ⁻¹' A) n := by
  constructor
  · intro hc
    obtain ⟨_,⟨z,rfl⟩,_,⟨w,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hc
    rw [map_add,square,zero_add,natural,← map_sub] at e
    have g := (nulls (inclusion B ⁻¹' A) n).sub_mem (trivial_bdy _ w)
      (trivial_support (support_reflect h e))
    rwa [sub_sub_cancel] at g
  intro hb
  obtain ⟨_,⟨w,rfl⟩,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hb
  have u : boundary n (c - chains _ (inclusion B) w) ∈ supported A n := by
    rw [map_sub,natural]
    rw [map_add,← sub_sub] at e
    simpa only [sub_add_cancel] using (supported A n).add_mem e (support_into hz)
  have v := exactness _ u
  have w' : nulls A (n+1) ≤ nulls B (n+1) := sup_le_sup_left (support_mono h _) _
  have g := (nulls B _).add_mem (w' v) (trivial_support
    (show chains (n+1) (inclusion B) w ∈ supported B _ from ⟨w,rfl⟩))
  rwa [sub_add_cancel] at g

end Cell
end BUFM.Singular

end
end
