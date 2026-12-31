import CoreBatch16124
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import RedEReverse
import CoreBatch18129
import Mathlib.Topology.TietzeExtension
import CoreBatch18115
import CoreBatch10601
import CoreBatch16141
import CoreBatch10680


-- RedKShift
section



/-! # A single Jordan chain from eigenvectors (adapted from the project’s JrTopJordan) -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG Module
namespace Shift
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

theorem nil_power [FiniteDimensional K V] [IsAlgClosed K] (T : Module.End K V)
    (he : ∀ (a : K) (x : V), x ≠ 0 → T x = a • x → a = 1) :
    (T-1)^finrank K V = 0 := by
  have ht : (⊤ : Submodule K V) ≤ T.genEigenspace 1 (finrank K V) := by
    rw [← T.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro a
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
    by_cases ha : T.genEigenspace a (finrank K V) = ⊥
    · rw [ha]; exact bot_le
    have hev : T.HasEigenvalue a := Module.End.hasEigenvalue_of_hasGenEigenvalue
      (k:=finrank K V) ha
    obtain ⟨x,hx⟩ := hev.exists_hasEigenvector
    rw [he a x hx.2 hx.apply_eq_smul]
  apply LinearMap.ext
  intro x
  have hx := Module.End.mem_genEigenspace_nat.mp (ht (Submodule.mem_top (x:=x)))
  rw [one_smul,LinearMap.mem_ker] at hx
  exact hx

def rows (A : Module.End K V) (l : V →ₗ[K] K) (d : ℕ) : V →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun i ↦ l.comp (A^i.val)

theorem rows_injective (A : Module.End K V) {d : ℕ} (hn : A^d = 0)
    (l : V →ₗ[K] K) (hl : ∀ x, A x = 0 → l x = 0 → x = 0) :
    Function.Injective (rows A l d) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h (k : ℕ) (hk : k ≤ d) (h0 : (A^k) x = 0) : x = 0 := by
    induction k with
    | zero => rwa [pow_zero,Module.End.one_apply] at h0
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply] at h0
      exact ih (by omega) (hl _ h0 (congrFun hx ⟨k,hk⟩))
  exact h d le_rfl (by rw [hn,LinearMap.zero_apply])

theorem chain [FiniteDimensional K V] [Nontrivial V]
    (A : Module.End K V) (hn : A^finrank K V = 0) (l : V →ₗ[K] K)
    (hl : ∀ x, A x = 0 → l x = 0 → x = 0) : JordanChain A := by
  obtain ⟨n,hd⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R:=K) (M:=V)).ne'
  rw [hd] at hn
  have he : finrank K V = finrank K (Fin (n+1) → K) := by
    rw [finrank_pi,Fintype.card_fin,hd]
  let e := LinearMap.linearEquivOfInjective _ (rows_injective A hn l hl) he
  refine ⟨n,e,fun x i ↦ ?_⟩
  change l ((A^i.val) (A x)) = _
  rw [← Module.End.mul_apply,← pow_succ]
  split
  · rfl
  · rw [show i.val+1 = n+1 by omega,hn,LinearMap.zero_apply,map_zero]

theorem from_eigenline [FiniteDimensional K V] [Nontrivial V] [IsAlgClosed K]
    (T : Module.End K V) (he : ∀ (a : K) (x : V), x ≠ 0 → T x = a • x → a = 1)
    (hline : ∀ x y : V, x ≠ 0 → y ≠ 0 → T x = x → T y = y → ∃ b : K, y = b • x) :
    JordanChain (T-1) := by
  obtain ⟨a,ha⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  have ht : T x = x := by rw [hx.apply_eq_smul,he a x hx.2 hx.apply_eq_smul,one_smul]
  let L := (Module.finBasis K V).equivFun
  have hL : L x ≠ 0 := fun h ↦ hx.2 (L.injective (h.trans L.map_zero.symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hL
  let l : V →ₗ[K] K := (LinearMap.proj i).comp L.toLinearMap
  have hli : l x ≠ 0 := hi
  apply chain _ (nil_power T he) l
  intro y hy hly
  by_contra hne
  rw [LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at hy
  obtain ⟨b,rfl⟩ := hline x y hx.2 hne ht hy
  rw [map_smul,smul_eq_mul] at hly
  exact hne (by rw [(mul_eq_zero.mp hly).resolve_right hli,zero_smul])

end Shift

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedERankOne
section



/-! # Lifting rank-one variation and nilpotence across reversal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Decompose
open Matrix Module SinglePlace SinglePlace.Middle Control.Adeles.Pieces
variable {E V α : Type u} [Field E] [Fintype V] [DecidableEq V] [CommGroup α]
  [Fintype α] {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
  {B C D : Matrix V V E} {x : V → E} {n : ℕ}

variable (R : Middle.Reversal ρ χ)

omit [Fintype α] in
theorem expand (hJ : Commute C R.J) (x : V → E) :
    C *ᵥ (x + R.J *ᵥ x) = C *ᵥ x + R.J *ᵥ (C *ᵥ x) := by
  rw [mulVec_add,mulVec_mulVec x C R.J,hJ.eq,← mulVec_mulVec x R.J C]

theorem minors (hJ : Commute C R.J)
    (hv : ∃ v : V → E, ∀ y ∈ Diamond.weight (linear ρ) χ, ∃ a : E,
      C *ᵥ y - y = a • v) : Slice.Minors ((C-1)*R.idempotent) := by
  obtain ⟨v,hv⟩ := hv
  have h (i : V) : ∃ a : E, ∀ r, ((C-1)*R.idempotent) r i = a * (v + R.J *ᵥ v) r := by
    obtain ⟨y,hy,e⟩ := R.image (Pi.single i 1)
    obtain ⟨a,ha⟩ := hv y hy
    have he : ((C-1)*R.idempotent) *ᵥ (Pi.single i 1) = a • (v + R.J *ᵥ v) := by
      rw [← mulVec_mulVec,e,expand R (show Commute (C-1) R.J from
        hJ.sub_left (Commute.one_left _)),sub_mulVec,one_mulVec,ha,mulVec_smul,smul_add]
    rw [mulVec_single_one] at he
    exact ⟨a,fun r ↦ congrFun he r⟩
  intro i j a b
  obtain ⟨s,hs⟩ := h a
  obtain ⟨t,ht⟩ := h b
  rw [hs,hs,ht,ht]
  ring

theorem restriction [IsAlgClosed E] (hb : ∀ g, Commute B (ρ g))
    (hd : finrank E (Diamond.weight (linear ρ) χ) = n)
    (he : ∀ a : E, ∀ x ∈ Diamond.weight (linear ρ) χ, x ≠ 0 → B *ᵥ x = a • x → a = 1) :
    ∀ x ∈ Diamond.weight (linear ρ) χ, (B-1)^n *ᵥ x = 0 := by
  let S := Diamond.weight (linear ρ) χ
  let T : Module.End E S := B.toLin'.restrict (p:=S) (fun {x} hx ↦ acts hb hx)
  have h : (T-1)^n = 0 := by
    rw [← hd]
    exact BUFM.Singular.Central.Join.Fraction.Shift.nil_power T fun a x hx ht ↦
      he a x.val x.prop (fun h ↦ hx (Subtype.ext h)) (congrArg Subtype.val ht)
  intro x hx
  let y : S := ⟨x,hx⟩
  have hh (i : ℕ) : (((T-1)^i) y).val = (B-1)^i *ᵥ x := by
    induction i with
    | zero => rw [pow_zero,pow_zero,one_mulVec]; rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,LinearMap.sub_apply,Submodule.coe_sub,
        Module.End.one_apply]
      change B *ᵥ (((T-1)^i) y).val - (((T-1)^i) y).val = _
      rw [ih,← mulVec_mulVec,sub_mulVec,one_mulVec]
  rw [← hh,h]
  rfl

theorem unipotent [IsAlgClosed E] (hJ : Commute B R.J) (hb : ∀ g, Commute B (ρ g))
    (hd : finrank E (Diamond.weight (linear ρ) χ) = n)
    (he : ∀ a : E, ∀ x ∈ Diamond.weight (linear ρ) χ, x ≠ 0 → B *ᵥ x = a • x → a = 1) :
    (B-1)^n * R.idempotent = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨y,hy,e⟩ := R.image (Pi.single i 1)
  rw [← mulVec_mulVec,e,expand R ((hJ.sub_left (Commute.one_left _)).pow_left n),
    restriction hb hd he y hy,mulVec_zero,zero_add,zero_mulVec]

end Decompose

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedDCompare
section


/-! # Closed support comparison for neighborhood retracts -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {z : cycles X d} {h : p+1+q=d}
    {x y : GroupAt K q} {b c : Coh K p} {hk : IsClosed K}

theorem comparison (R : Retracts K) (D : Duality z K) (h : p+1+q=d) :
    ∃ e : Coh K p ≃+ GroupAt K q,
      ∀ b : Coh X p, e (pullCoh p (inclusion K) b) =
        value K q (cap (lastStep h) (cl d z) b) := by
  choose f e using Graph.domain R z h D.closed
  have i : Function.Injective f := by
    intro x y t
    exact Graph.monic D (e x) (t.symm ▸ e y)
  have s : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := Graph.range D h y
    exact ⟨x,(e x).functional R hx⟩
  let t : Coh K p ≃+ GroupAt K q :=
    { toEquiv := Equiv.ofBijective f ⟨i,s⟩
      map_add' x y := (e _).functional R ((e x).add (e y)) }
  refine ⟨t,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) p).range b
  exact (e _).functional R ⟨inverseCochain p (inclusion K) a,a.val,
    closed_of K (show diff a.val = 0 from Integral.vanishes a),rfl,rfl,
    actual z h D.closed a⟩

theorem local_comparisons [T2Space X] [NormalSpace X]
    (h : LocallyEuclidean X (top n + 1)) {w : H X (top n)} (o : Fundamental w)
    (r : ∀ K : Set X, IsCompact K → Nonempty (Y ≃ₜ K) → Retracts K) :
    LocalComparisons X n Y := by
  intro K hk hs
  have R : Retracts K := by
    rcases hs with e|⟨e,_⟩
    · subst K
      exact retract_full X
    exact r K hk e
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X (top n)) w
  exact ⟨cl _ z,o.generates,comparison R (duality h o hk) (show n+1+n=top n from rfl)⟩


end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDTietze
section



/-! # Neighborhood retractions of embedded spheres -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

open Metric

structure Back (K : Set X) where
  dom : Set X
  opened : IsOpen dom
  contains : K ⊆ dom
  retract : C(dom,K)
  fixes : ∀ x : K, retract (inclMap contains x) = x

theorem extend_euclidean [NormalSpace X] (hk : IsClosed K)
    (a : C(K,EuclideanSpace ℝ (Fin n))) :
    ∃ b : C(X,EuclideanSpace ℝ (Fin n)), ∀ x : K, b x.val = a x := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let f := (asMap e.toHomeomorph).comp a
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hk
  refine ⟨(asMap e.symm.toHomeomorph).comp g,?_⟩
  intro x
  change e.symm (g x.val) = a x
  rw [show g x.val = e (a x) from DFunLike.congr_fun hg x,e.symm_apply_apply]

theorem retract_sphere [NormalSpace X] (hk : IsClosed K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ K) : Nonempty (Back K) := by
  let E := EuclideanSpace ℝ (Fin n)
  let f : C(K,E) := ⟨fun x ↦ (e.symm x).val,continuous_subtype_val.comp e.symm.continuous⟩
  obtain ⟨b,hb⟩ := extend_euclidean hk f
  have one (x : K) : ‖b x.val‖ = 1 := by
    rw [hb]
    exact (mem_sphere_zero_iff_norm).mp (e.symm x).prop
  let U := {x : X | ‖b x‖ ≠ 0}
  have i : K ⊆ U := fun x hx ↦ (one ⟨x,hx⟩).trans_ne one_ne_zero
  let g : C(U, E) :=
    ⟨fun x ↦ ‖b x.val‖⁻¹ • b x.val,
      ((b.continuous.norm.comp continuous_subtype_val).inv₀
        (fun x ↦ x.prop)).smul (b.continuous.comp continuous_subtype_val)⟩
  have t (x : U) : g x ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖b x.val‖⁻¹ • b x.val‖ = _
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ x.prop]
  let r := (asMap e).comp (⟨fun x ↦ ⟨g x,t x⟩,g.continuous.subtype_mk _⟩ : C(U,sphere (0:E) 1))
  refine ⟨⟨U,isOpen_ne_fun b.continuous.norm continuous_const,i,r,?_⟩⟩
  intro x
  apply e.apply_eq_iff_eq_symm_apply.mpr
  
  apply Subtype.ext
  change ‖b x.val‖⁻¹ • b x.val = (e.symm x).val
  rw [one,inv_one,one_smul,hb]
  rfl

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDPaths
section


/-! # Short paths and homotopy retractions -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

open unitInterval

/-- A continuous choice of paths for pairs near the diagonal. -/
structure Paths (X : Type u) [TopologicalSpace X] where
  dom : Set (I × X × X)
  opened : IsOpen dom
  along : ∀ (p : X) (t : I), (t,p,p) ∈ dom
  run : C(dom,X)
  point : ∀ p t, run ⟨_,along p t⟩ = p
  starts : ∀ p q, ∀ e : (0,p,q) ∈ dom, run ⟨_,e⟩ = p
  ends : ∀ p q, ∀ e : (1,p,q) ∈ dom, run ⟨_,e⟩ = q

namespace Paths
variable (P : Paths X)

def window (U : Set X) := Subtype.val '' (P.run ⁻¹' U)
theorem window_open (o : IsOpen U) : IsOpen (P.window U) :=
  P.opened.isOpenMap_subtype_val _ (o.preimage P.run.continuous)
theorem window_in (U : Set X) : P.window U ⊆ P.dom := by
  rintro _ ⟨t,_,rfl⟩
  exact t.prop
theorem window_mem (u : I × X × X) (h : u ∈ P.window U) :
    P.run ⟨u,P.window_in U h⟩ ∈ U := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ht

include P
theorem retraction (R : Back K) (hc : IsCompact K) : Retracts K := by
  refine ⟨⟨R.dom,R.opened,R.contains,R.retract,ContinuousMap.ext R.fixes⟩,?_⟩
  intro U o i
  let f : C(I × R.dom,I × X × X) :=
    ⟨fun z ↦ (z.1,z.2.val,(R.retract z.2).val), continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (R.retract.continuous.comp continuous_snd)))⟩
  have cr : IsCompact (Set.range (inclMap R.contains)) := by
    letI := isCompact_iff_compactSpace.mp hc
    exact isCompact_range (inclMap R.contains).continuous
  have sub : (Set.univ : Set I) ×ˢ Set.range (inclMap R.contains) ⊆
      f ⁻¹' P.window U := by
    rintro ⟨t,a⟩ ⟨_,x,hx⟩
    dsimp at hx
    subst a
    change (t,x.val,(R.retract (inclMap R.contains x)).val) ∈ P.window U
    rw [R.fixes]
    exact ⟨⟨_,P.along x.val t⟩,show P.run _ ∈ U from (P.point _ _).symm ▸ i x.prop,rfl⟩
  obtain ⟨T,S,_,hs,ht,hk,he⟩ := generalized_tube_lemma isCompact_univ cr
    ((P.window_open o).preimage f.continuous) sub
  let V := Subtype.val '' S ∩ U
  have k : V ⊆ R.dom := by rintro _ ⟨⟨a,_,rfl⟩,_⟩; exact a.prop
  have sv : V ⊆ U := Set.inter_subset_right
  have g (x : V) : inclMap k x ∈ S := by
    obtain ⟨a,ha,e⟩ := x.prop.1
    rw [show inclMap k x = a from Subtype.ext e.symm]
    exact ha
  let F := f.comp (⟨fun z ↦ (z.1,inclMap k z.2),
    continuous_fst.prodMk ((inclMap k).continuous.comp continuous_snd)⟩ : C(I × V,I × R.dom))
  have w (z : I × V) : F z ∈ P.window U := he ⟨ht (Set.mem_univ _),g z.2⟩
  let H : C(I × V,U) :=
    ⟨fun z ↦ ⟨_,P.window_mem _ (w z)⟩,(P.run.continuous.comp
      (F.continuous.subtype_mk _)).subtype_mk _⟩
  exact ⟨V,(R.opened.isOpenMap_subtype_val _ hs).inter o,
    fun p hp ↦ ⟨⟨inclMap R.contains ⟨p,hp⟩,hk ⟨_,rfl⟩,rfl⟩,i hp⟩,
    sv,R.retract.comp (inclMap k),⟨⟨H,
      fun x ↦ Subtype.ext (P.starts _ _ _),fun x ↦ Subtype.ext (P.ends _ _ _)⟩⟩⟩

end Paths
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDBranches
section


/-! # Gluing branches of a continuous map -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {Z : Type w} [TopologicalSpace Z] {W : Set Y} {J : Type z}

structure Branches (f : J → C(X,Y)) (v : C(W,Z)) : Prop where
  opened : IsOpen W
  agree : ∀ j k x, ∀ g : f j x ∈ W, ∀ h : f k x ∈ W, v ⟨_,g⟩ = v ⟨_,h⟩

namespace Branches
variable {f : J → C(X,Y)} {v : C(W,Z)} (B : Branches f v)

def site (f : J → C(X,Y)) (W : Set Y) : Set X := {x | ∃ j, f j x ∈ W}

include B

theorem site_open : IsOpen (site f W) := by
  rw [show site f W = ⋃ j, f j ⁻¹' W by ext x; simp [site]]
  exact isOpen_iUnion fun j ↦ B.opened.preimage (f j).continuous

def result (x : site f W) := v ⟨_,x.prop.choose_spec⟩

theorem value (x : site f W) (j : J) (h : f j x.val ∈ W) :
    result (v:=v) x = v ⟨_,h⟩ := B.agree _ _ _ _ _

theorem continuous : Continuous (result (f:=f) (v:=v)) := by
  apply continuous_def.mpr
  intro U hu
  have e : result (f:=f) (v:=v) ⁻¹' U =
      ⋃ j, (fun x : site f W ↦ f j x.val) ⁻¹' (Subtype.val '' (v ⁻¹' U)) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨x.prop.choose,⟨_,x.prop.choose_spec⟩,hx,rfl⟩
    intro hx
    obtain ⟨j,y,hy,t⟩ := Set.mem_iUnion.mp hx
    have h : f j x.val ∈ W := (show y.val = f j x.val from t) ▸ y.prop
    change result (v:=v) x ∈ U
    rw [B.value x j h,show (⟨_,h⟩ : W) = y from Subtype.ext t.symm]
    exact hy
  rw [e]
  exact isOpen_iUnion fun j ↦ (B.opened.isOpenMap_subtype_val _
    (hu.preimage v.continuous)).preimage ((f j).continuous.comp continuous_subtype_val)

def assemble (B : Branches f v) : C(site f W,Z) := ⟨result (v:=v),B.continuous⟩

end Branches
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDMatrix
section


/-! # The rank-one interpolation in homogeneous coordinates -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Milnor.Near
open Fermat Ambient Germ FermatChart
open scoped ComplexConjugate
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

abbrev Triple (m : ℕ) (J : Type u) [Fintype J] := I × Fibre m J × Fibre m J

def tr (y : Fibre m J) := ∑ i, Lines.matrix y i i

def applyM (y : Fibre m J) (v : J → ℂ) (i : J) := ∑ j, Lines.matrix y i j * v j

theorem tr_ne (y : Fibre m J) : tr y ≠ 0 := by
  induction y using Quot.inductionOn with
  | _ y =>
    change (∑ i, coord y i * conj (coord y i) / Lines.scale y) ≠ 0
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,← sum_div]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp y.prop.1
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt
      (sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,mem_univ i,pow_pos (norm_pos_iff.mpr hi) _⟩))) (Lines.nz _)

theorem span (v : J → ℂ) (y : Cone m J) :
    ∃ c : ℂ, applyM (line y) v = c • y.val := by
  refine ⟨∑ j, (conj (coord y j) / Lines.scale y) * v j,funext fun i ↦ ?_⟩
  rw [applyM,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  change y.val i * conj (coord y j) / Lines.scale y * v j = _
  ring

theorem fixed (x : Cone m J) : applyM (line x) x.val = tr (line x) • x.val := by
  funext i
  rw [applyM,Pi.smul_apply,smul_eq_mul,tr,Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  change x.val i * conj (coord x j) / Lines.scale x * x.val j =
    x.val j * conj (coord x j) / Lines.scale x * x.val i
  ring

def path (t : I) (y : Fibre m J) (v : J → ℂ) :=
  ((1-(t.val : ℂ)) * tr y) • v + (t.val : ℂ) • applyM y v

theorem mul (t : I) (y : Fibre m J) (v : J → ℂ) (a : ℂ) :
    path t y (a • v) = a • path t y v := by
  have e : applyM y (a • v) = a • applyM y v := by
    funext i
    simp only [applyM,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [path,path,e,smul_add,smul_comm _ a,smul_comm (t.val : ℂ) a]

theorem diagonal (t : I) (x : Cone m J) :
    path t (line x) x.val = tr (line x) • x.val := by
  rw [path,fixed,←mul_smul,←add_smul]
  ring_nf

theorem first (v : J → ℂ) (y : Fibre m J) : path 0 y v = tr y • v := by simp [path]
theorem last (v : J → ℂ) (y : Fibre m J) : path 1 y v = applyM y v := by simp [path]

end Milnor.Near

end BUFM.Singular.Central.Join
end


end


-- RedDReturn
section


/-! # Returning a nonzero coordinate vector to the hypersurface -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Milnor.Near
open Fermat Ambient Germ FermatChart
open scoped ComplexConjugate
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]


def domain (m : ℕ) (J : Type u) [Fintype J] : Set (J → ℂ) :=
  {x | ‖total m x‖ < size m x}

theorem domain_open : IsOpen (domain m J) :=
  isOpen_lt (total_cont _).norm (size_cont _)

theorem domain_nonzero {v : J → ℂ} (h : v ∈ domain m J) : v ≠ 0 := by
  rintro rfl
  change ‖total m (0 : J → ℂ)‖ < size m (0 : J → ℂ) at h
  simp [total_zero,size,zero_pow (NeZero.ne m)] at h

def vec (x : domain m J) : Vectors J := ⟨x.val,domain_nonzero x.prop⟩

def toInner : C(domain m J,inner m J) :=
  ⟨fun x ↦ ⟨Ambient.project (vec x),(inner_iff _).mpr x.prop⟩,
    (Ambient.project.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

def land : C(domain m J,Fibre m J) := Flow.retract.comp toInner

theorem scalar_ne {x y : J → ℂ} {c : ℂ} (h : y ∈ domain m J) (e : y = c • x) :
    c ≠ 0 := fun t ↦ domain_nonzero h (e.trans (by rw [t,zero_smul]))

theorem land_same {v w : J → ℂ} (h : v ∈ domain m J) (k : w ∈ domain m J)
    (x : J → ℂ) (a b : ℂ) (e : v = a • x) (f : w = b • x) :
    land ⟨v,h⟩ = land ⟨w,k⟩ := by
  apply congrArg Flow.retract
  apply Subtype.ext
  apply Project.eq_iff.mpr
  refine ⟨b*a⁻¹,mul_ne_zero (scalar_ne k f) (inv_ne_zero (scalar_ne h e)),?_⟩
  change w = (b*a⁻¹) • v
  rw [e,f,mul_smul,inv_smul_smul₀ (scalar_ne h e)]

theorem in_domain (x : Cone m J) (a : ℂ) (ha : a ≠ 0) : a • x.val ∈ domain m J := by
  change ‖total m _‖ < size m _
  rw [total_scale,show total m x.val = 0 from x.prop.2,mul_zero,norm_zero]
  exact size_pos (smul_ne_zero ha x.prop.1)

theorem land_line {v : J → ℂ} (h : v ∈ domain m J) (x : Cone m J)
    {a : ℂ} (e : v = a • x.val) : land ⟨v,h⟩ = line x := by
  refine Eq.trans (congrArg Flow.retract ?_) (Flow.left (line x))
  apply Subtype.ext
  symm
  exact Project.eq_iff.mpr ⟨a,scalar_ne h e,e⟩

end Milnor.Near

end BUFM.Singular.Central.Join
end


end


-- RedDShort
section


/-! # Interpolation in a neighborhood of the diagonal -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Milnor.Near
open Fermat Ambient Germ FermatChart
open scoped ComplexConjugate
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]


theorem tr_cont : Continuous (tr (m:=m) (J:=J)) := by
  exact continuous_finset_sum _ fun i _ ↦ (continuous_apply i).comp
    ((continuous_apply i).comp Lines.continuous_matrix)

def branch (j : J) : C(Triple m J,J → ℂ) where
  toFun z := path z.1 z.2.2 (column j z.2.1)
  continuous_toFun := by
    have t : Continuous (fun z : Triple m J ↦ (z.1.val : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have w : Continuous (fun z : Triple m J ↦ column j z.2.1) :=
      (column _).continuous.comp (continuous_fst.comp continuous_snd)
    refine (((continuous_const.sub t).mul
      (tr_cont.comp (continuous_snd.comp continuous_snd))).smul w).add (t.smul ?_)
    apply continuous_pi
    intro i
    exact continuous_finset_sum _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp
        (Lines.continuous_matrix.comp (continuous_snd.comp continuous_snd)))).mul
        ((continuous_apply k).comp w)

theorem branch_line (j : J) (t : I) (x : Cone m J) (y : Fibre m J) :
    branch j (t,line x,y) = scalar x j • path t y x.val := by
  have e : column j (line x) = scalar x j • x.val := funext (column_apply x j)
  change path t y (column j (line x)) = _
  rw [e,mul]

theorem compatible : Branches (branch (m:=m) (J:=J)) (land (m:=m) (J:=J)) where
  opened := domain_open
  agree := by
    rintro j k ⟨t,x,y⟩
    induction x using Quot.inductionOn with
    | _ x =>
      exact fun h g ↦ land_same h g _ _ _ (branch_line j t x y) (branch_line k t x y)

abbrev site (m : ℕ) [NeZero m] (J : Type u) [Fintype J] :=
  Branches.site (branch (m:=m) (J:=J)) (domain m J)

def run : C(site m J,Fibre m J) := (compatible (m:=m) (J:=J)).assemble

theorem run_at (j : J) (z : site m J) (h : branch j z.val ∈ domain m J) :
    run z = land ⟨_,h⟩ := (compatible (m:=m) (J:=J)).value z j h

theorem branch_diag (j : J) (t : I) (x : Cone m J) :
    branch j (t,line x,line x) = (scalar x j * tr (line x)) • x.val := by
  rw [branch_line,diagonal,mul_smul]

theorem along (x : Fibre m J) (t : I) : (t,x,x) ∈ site m J := by
  induction x using Quot.inductionOn with
  | _ x =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp x.prop.1
    have u : scalar x j ≠ 0 :=
      div_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hj) (Lines.nz x)
    refine ⟨j,?_⟩
    change branch j (t,line x,line x) ∈ domain m J
    rw [branch_diag]
    exact in_domain x _ (mul_ne_zero u (tr_ne _))

end Milnor.Near

end BUFM.Singular.Central.Join
end


end


-- RedDPathing
section


/-! # Locally continuous short paths in projective Fermat hypersurfaces -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Milnor.Near
open Fermat Ambient Germ FermatChart
open scoped ComplexConjugate
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]


theorem center (x : Fibre m J) (t : I) (e : (t,x,x) ∈ site m J) :
    run ⟨_,e⟩ = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    obtain ⟨j,hj⟩ := e
    exact (run_at j ⟨(t,line x,line x),⟨j,hj⟩⟩ hj).trans (land_line hj x (branch_diag j t x))

theorem start (x y : Fibre m J) (e : (0,x,y) ∈ site m J) :
    run ⟨_,e⟩ = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    obtain ⟨j,hj⟩ := e
    refine (run_at j ⟨(0,line x,y),⟨j,hj⟩⟩ hj).trans
      (land_line hj x (a:=scalar x j * tr y) ?_)
    change branch j (0,line x,y) = _
    rw [branch_line,first,mul_smul]

theorem finish (x y : Fibre m J) (e : (1,x,y) ∈ site m J) :
    run ⟨_,e⟩ = y := by
  induction y using Quot.inductionOn with
  | _ y =>
    obtain ⟨j,hj⟩ := e
    obtain ⟨c,f⟩ := span (column j x) y
    refine (run_at j ⟨(1,x,line y),⟨j,hj⟩⟩ hj).trans (land_line hj y (a:=c) ?_)
    exact (last (column j x) (line y)).trans f

def paths (m : ℕ) [NeZero m] (J : Type u) [Fintype J] : Germ.Paths (Fibre m J) where
  dom := site m J
  opened := (compatible (m:=m) (J:=J)).site_open
  along := along
  run := run
  point p t := center p t _
  starts := start
  ends := finish

end Milnor.Near

end BUFM.Singular.Central.Join
end


end


-- RedDFull
section



/-! # Local topology of the Fermat fibre -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open Integral Fermat Ambient
open BUFM.Dwork.DualPair.Integral.NodalOrbit

/-- Integral cap-product comparison on the full fibre and every embedded sphere. -/
theorem compact_duality : CompactDuality.{u} := by
  intro m _ hm ho J _ hc hs
  haveI : T2Space (Fibre m J) := Lines.hausdorff
  haveI : CompactSpace (Fibre m J) := ⟨Lines.compact⟩
  obtain ⟨w,hw⟩ := Milnor.fundamental hm ho hc
  refine Germ.local_comparisons (FermatChart.real_charts (by omega)) hw ?_
  rintro K hK ⟨e⟩
  obtain ⟨b⟩ := Germ.retract_sphere hK.isClosed e
  exact (Milnor.Near.paths m J).retraction b hK

/-- The four local-topology conclusions hold unconditionally. -/
theorem fermat_topology : LocalTopology.{u} :=
  CompactDuality.localTopology compact_duality




end BUFM.Singular.Central.Join
end


end


-- RedEPaths
section


/-! # Simultaneous lifting of a meridian across two simply connected charts -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open Analytic Analytic.Radial ComplexPoints.Compass Matrix
open scoped MatrixGroups
namespace Lifting
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
  {X : Type v} {I : Type w}

/-- Tuples of points of a covering that lie over the same base point. -/
abbrev Together (p : Y → S) (X : Type v) :=
  {q : S × (X → Y) // ∀ i, p (q.2 i) = q.1}

def family (h : Patch S A) (s : X → Sheet p A) (z : A) : Together p X :=
  ⟨(Set.inclusion h.inside z, fun i ↦ (s i).f z),fun i ↦ Subtype.ext ((s i).over z)⟩

theorem path (h : Patch S A) (s : X → Sheet p A) (z w : A) :
    Joined (family h s z) (family h s w) := by
  haveI := h.simply
  have hf : Continuous (family h s) :=
    ((continuous_inclusion _).prodMk (continuous_pi (fun i ↦ (s i).f.continuous))).subtype_mk _
  exact ⟨(PathConnectedSpace.somePath z w).map hf⟩

def atBase (D : Cuts S I) (b : X ≃ Cuts.Fibre p 0) (a : X → X) : Together p X :=
  ⟨(⟨0,D.main.inside D.base⟩,fun x ↦ (b (a x)).val),
    fun x ↦ Subtype.ext (b (a x)).prop⟩

theorem atBase_eq (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Cuts.Fibre p 0)
    (a : X → X) : atBase D b a = family D.main (D.mark hp b ∘ a) ⟨0,D.base⟩ :=
  Subtype.ext (Prod.ext rfl (funext (fun x ↦ (D.at_origin hp b (a x)).symm)))

theorem turn (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Cuts.Fibre p 0)
    (j : I) (a : X → X) : Joined (atBase D b a)
      (atBase D b (D.meridian hp b j ∘ a)) := by
  choose t ht hu using (fun x : X ↦ (D.meridian_iff hp b j (a x) _).mp rfl)
  let l : D.lower j := ⟨_,(D.below j).nonempty.choose_spec⟩
  let r : D.upper j := ⟨_,(D.above j).nonempty.choose_spec⟩
  let L := D.lower_subset j l.prop
  let R := D.upper_subset j r.prop
  have hl : family D.main (D.mark hp b ∘ a) ⟨l.val,L.1⟩ =
      family (D.side j) t ⟨l.val,L.2⟩ :=
    Subtype.ext (Prod.ext rfl (funext (fun x ↦
      (ht x).everywhere hp (D.below j).isPreconnected (D.lower_subset j) l)))
  have hr : family D.main (D.mark hp b ∘ (D.meridian hp b j ∘ a)) ⟨r.val,R.1⟩ =
      family (D.side j) t ⟨r.val,R.2⟩ :=
    Subtype.ext (Prod.ext rfl (funext (fun x ↦
      (hu x).everywhere hp (D.above j).isPreconnected (D.upper_subset j) r)))
  rw [atBase_eq D hp,atBase_eq D hp]
  apply (path D.main _ _ ⟨l.val,L.1⟩).trans
  apply Joined.trans _ (path D.main _ ⟨r.val,R.1⟩ _)
  rw [hl,hr]
  exact path (D.side j) t _ _

end Lifting

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedELift
section


/-! # Integral words lift simultaneously along one based loop -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open Analytic Analytic.Radial ComplexPoints.Compass Matrix
open scoped MatrixGroups
namespace Lifting

variable {m : ℕ} [NeZero m] {W : Type u} [Fintype W] [DecidableEq W]
  {T : Integral m W} {A B C : GL W ℤ}

def Carries (T : Integral m W) (A : GL W ℤ) : Prop :=
  ∀ a : (W → ℤ) → W → ℤ, Joined (atBase (separated m).cuts T.base a)
    (atBase (separated m).cuts T.base (fun x ↦ A.val *ᵥ a x))

theorem Carries.one (T : Integral m W) : Carries T 1 := by
  intro a
  simp only [Units.val_one,one_mulVec]
  exact Joined.refl _

theorem Carries.mul (h : Carries T A) (g : Carries T B) : Carries T (A*B) := by
  intro a
  apply (g a).trans
  simp only [Units.val_mul,← mulVec_mulVec]
  exact h _

theorem Carries.inv (h : Carries T A) : Carries T A⁻¹ := by
  intro a
  have he := h (fun x ↦ A⁻¹.val *ᵥ a x)
  simp only [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,one_mulVec] at he
  exact he.symm

theorem Carries.conjugate (hr : T.Rotates B.val)
    (hc : ∀ x, T.turn 0 x = C.val *ᵥ x) (j : ℕ) : Carries T (B^j*C*(B^j)⁻¹) := by
  intro a
  have he (x : W → ℤ) : T.turn j x = (B^j*C*(B^j)⁻¹).val *ᵥ x := by
    have hh := hr.iterate j ((B^j)⁻¹.val *ᵥ x)
    rw [mulVec_mulVec,← Units.val_pow_eq_pow_val,← Units.val_mul,mul_inv_cancel,
      Units.val_one,one_mulVec,hc,mulVec_mulVec,mulVec_mulVec] at hh
    exact hh
  have ht := turn (separated m).cuts T.cover T.base ⟨j⟩ a
  change Joined _ (atBase _ T.base (fun x ↦ T.turn j (a x))) at ht
  simp only [he] at ht
  exact ht

theorem Carries.travel (h : Carries T A) :
    ∃ (γ : C(unitInterval,Plane.{u} m)) (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0),
       ∀ x, T.returnTo γ h₀ h₁ x = A.val *ᵥ x := by
  obtain ⟨q⟩ := h id
  let γ : C(unitInterval,Plane.{u} m) :=
    ⟨fun t ↦ (q t).val.1, (continuous_subtype_val.comp q.continuous).fst⟩
  have h₀ : (γ 0).val = 0 := by change (q 0).val.1.val = 0; rw [q.source]; rfl
  have h₁ : (γ 1).val = 0 := by change (q 1).val.1.val = 0; rw [q.target]; rfl
  refine ⟨γ,h₀,h₁,fun x ↦ T.base.injective (Subtype.ext ?_)⟩
  let f := fun t ↦ (q t).val.2 x
  have hf : Continuous f :=
    (continuous_apply x).comp (continuous_subtype_val.comp q.continuous).snd
  have he : ⇑(T.travel γ h₀ x) = f := by
    refine T.cover.eq_of_comp_eq (T.travel γ h₀ x).continuous hf (funext fun t ↦ ?_) 0 ?_
    · exact (T.travel_over γ h₀ x t).trans ((q t).prop x).symm
    · rw [T.depart]
      dsimp only [f]
      rw [q.source]; rfl
  rw [← T.arrive,he]
  dsimp only [f]
  rw [q.target]; rfl

end Lifting

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEWord
section



/-! # Lifting every word of meridians on the projected space -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open Analytic Analytic.Radial ComplexPoints.Compass Matrix
open scoped MatrixGroups
namespace Lifting

variable {m : ℕ} [NeZero m] {W : Type u} [Fintype W] [DecidableEq W]
  {T : Integral m W} {A B C : GL W ℤ}

open Slice
variable {k : Type v} [Field k] {P : Matrix W W k}
  {b c f : Space P ≃ₗ[k] Space P}

abbrev integral (k : Type v) [Field k] (A : GL W ℤ) : Matrix W W k :=
  (Int.castRingHom k).mapMatrix A.val

theorem reduction_inv (h : Action P (integral k A) f) : Action P (integral k A⁻¹) f⁻¹ :=
  h.inv (by unfold integral; rw [← map_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,map_one])

theorem reduction_mul (h : Action P (integral k A) f)
    (q : Action P (integral k B) b) : Action P (integral k (A*B)) (f*b) := by
  unfold integral
  rw [Units.val_mul,map_mul]
  exact h.mul q

theorem word (hr : T.Rotates B.val) (hc : ∀ x, T.turn 0 x = C.val *ᵥ x)
    (eb : Action P (integral k B) b) (ec : Action P (integral k C) c)
    (hf : f ∈ meridians b c) :
    ∃ A : GL W ℤ, Carries T A ∧ Action P (integral k A) f := by
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨j,rfl⟩ := hf
    have h : Action P (integral k (B^j)) (b^j) := by
      unfold integral
      rw [Units.val_pow_eq_pow_val,map_pow]
      exact eb.pow j
    exact ⟨_,Carries.conjugate hr hc j,reduction_mul (reduction_mul h ec) (reduction_inv h)⟩
  | one =>
    refine ⟨_,Carries.one T,?_⟩
    unfold integral
    rw [Units.val_one,map_one]
    exact Action.one P
  | mul a b _ _ ha hb =>
    obtain ⟨_,hi,hi'⟩ := ha
    obtain ⟨_,hj,hj'⟩ := hb
    exact ⟨_,hi.mul hj,reduction_mul hi' hj'⟩
  | inv a _ ha =>
    obtain ⟨_,hi,hi'⟩ := ha
    exact ⟨_,hi.inv,reduction_inv hi'⟩

end Lifting

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedETransport
section



/-! # From the deck and the first meridian to actual surjective transport -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open Analytic Analytic.Radial ComplexPoints.Compass Matrix
open scoped MatrixGroups
namespace Lifting

variable {m : ℕ} [NeZero m] {W : Type u} [Fintype W] [DecidableEq W]
  {T : Integral m W} {A B C : GL W ℤ}

open Slice IntegralPencil Dwork.DualPair.Integral.Diagonal
variable {k : Type u} [Field k] {P : Matrix W W k}
  {Q : GL W ℤ} {n a : ℕ} [Fact m.Prime]
  [Fintype k] [NeZero (2:k)] {p : ℕ} [Fact p.Prime] [CharP k p]
  {E : Type w} [Field E] [CharP E p] {z : E} {i : k →+* E}

theorem surjective (hr : T.Rotates B.val) (hc : ∀ x, T.turn 0 x = C.val *ᵥ x)
    (d : Data (integral k Q) P (integral k B) (integral k C) (integral k C⁻¹) m n)
    (hp : ¬ p ∣ m) (hz : IsPrimitiveRoot z m)
    (ha : 2*a+n = m+1) (hn : 1 < n) (hd : n+2 < m)
    (ht : ∀ j : ℕ, i ((integral k B)^j * P).trace = ∑ x : Fin n, (z^(a+x.val))^j)
    (gen : ∀ r : ℕ, z^(p^r) + (z^(p^r))⁻¹ = z+z⁻¹ → ∀ x : k, x^(p^r) = x) :
    Circles.Reduction.surjectiveTransport T Q P := by
  intro f hf
  have hu : IsUnit (integral k Q) := (formAt k Q).isUnit
  obtain ⟨b,c,hb,hc',hw⟩ := d.generate hu hp hz ha hn hd ht gen f hf
  obtain ⟨A,hA,he⟩ := word hr hc hb hc' hw
  obtain ⟨γ,h₀,h₁,hγ⟩ := hA.travel
  exact ⟨γ,h₀,h₁,fun x ↦ (T.extends_return γ h₀ h₁ hγ x.val).trans (he x).symm⟩


end Lifting

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedECharZero
section



/-! # Residual symplectic monodromy from characteristic-zero equations -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open Analytic Analytic.Radial ComplexPoints.Compass Matrix
open scoped MatrixGroups
namespace Lifting

variable {m : ℕ} [NeZero m] {W : Type u} [Fintype W] [DecidableEq W]
  {T : Integral m W} {A B C : GL W ℤ}

open Slice IntegralPencil Specialize
variable {K : Type u} [Field K] [CharZero K] {R : Subring K}
  {P : Matrix W W R} {z ω : K}
  {Q : GL W ℤ} {n a : ℕ} [Fact m.Prime]

theorem from_charZero (hr : T.Rotates B.val) (hc : ∀ x, T.turn 0 x = C.val *ᵥ x)
    (d : Data (integral K Q) (R.subtype.mapMatrix P) (integral K B)
      (integral K C) (integral K C⁻¹) m n)
    (h : R = Subring.closure {ω+ω⁻¹,(2*(m:K))⁻¹}) (hw : ω^m = 1)
    (hz : IsPrimitiveRoot z m)
    (ha : 2*a+n = m+1) (hn : 1 < n) (hd : n+2 < m)
    (ht : ∀ j : ℕ, ((integral K B)^j * R.subtype.mapMatrix P).trace =
        ∑ x : Fin n, (z^(a+x.val))^j)
    (J : Ideal R) (hj : J.IsMaximal) (hk : Finite (R ⧸ J))
    (p : ℕ) (hp : p.Prime) (hp₂ : 2 < p) (hpm : ¬ p ∣ m) (hcp : CharP (R ⧸ J) p) :
    Circles.Reduction.surjectiveTransport T Q ((Ideal.Quotient.mk J).mapMatrix P) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := Ideal.Quotient.field J
  let k := R ⧸ J
  letI : Fintype k := Fintype.ofFinite k
  letI : NeZero (2:k) := ⟨by
    rw [← Nat.cast_ofNat (R:=k) (n:=2), Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp₂⟩
  let E := AlgebraicClosure k
  let i := algebraMap k E
  have hm : (m:E) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff E p]; exact hpm
  obtain ⟨f,hf⟩ := extend J
  exact surjective (k:=k) hr hc
    (map_data R.subtype Subtype.val_injective d (Ideal.Quotient.mk J))
    hpm (primitive f hm hz) ha hn hd (trace_sum (Ideal.Quotient.mk J) i f hf hz ht)
    (real_generator (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective i f hf h hz hm hw)


end Lifting

end BUFM.PositiveBG.RealCohomology.Transvection
end

end
