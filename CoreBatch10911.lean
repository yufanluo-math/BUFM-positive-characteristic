import ZTensor
import CoreBatch10015
import CoreBatch10899
import ABTensor
import CoreBatch10127
import CoreBatch10144
import CoreBatch10887


-- ZProduct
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


open Jacquet Jacquet.Factors Filter Topology Pairings
open scoped TensorProduct

namespace Layers
variable {K I : Type u} [Field K] [Fintype I] {X H : I → Type u}
    [∀ i, Group (H i)] [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    {t : ∀ i, H i →* End K (X i)} {θ : ∀ i, H i ≃* H i}
    {A : ∀ i, X i →ₗ[K] X i →ₗ[K] K}

section
variable {G : Type u} [Group G] [TopologicalSpace G] {P : Set G} {f g : G → K}

theorem BoundedOn.add (hf : BoundedOn P f) (hg : BoundedOn P g) :
    BoundedOn P (fun x ↦ f x + g x) := by
  obtain ⟨D,hD,hd⟩ := hf
  obtain ⟨E,hE,he⟩ := hg
  refine ⟨D ∪ E,hD.union hE,fun x hx ↦ ?_⟩
  by_cases h : f x = 0
  · obtain ⟨y,hy,hh⟩ := he x (by simpa [h] using hx)
    exact ⟨y,Or.inr hy,hh⟩
  obtain ⟨y,hy,hh⟩ := hd x h
  exact ⟨y,Or.inl hy,hh⟩

theorem BoundedOn.smul (c : K) (hf : BoundedOn P f) :
    BoundedOn P (fun x ↦ c • f x) := by
  obtain ⟨D,hD,hd⟩ := hf
  exact ⟨D,hD,fun g hg ↦ hd g (fun h ↦ hg (by simp [h]))⟩

end

variable [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    {P : ∀ i, Set (H i)}

theorem prod_chunk [∀ i, T2Space (H i)] {L : ∀ i, Subgroup (H i)} (hL : ∀ i, Mackey.Chunk ⊤ (L i)) :
    ∃ J : Subgroup (∀ i, H i), Mackey.Chunk ⊤ J := by
  let J := Subgroup.pi Set.univ L
  have ho : IsOpen (J : Set (∀ i, H i)) := isOpen_set_pi (s:=fun i ↦ (L i : Set (H i)))
    Set.finite_univ (fun i _ ↦ Mackey.Patches.global_open (hL i))
  exact ⟨J,le_top,isCompact_univ_pi (s:=fun i ↦ (L i : Set (H i))) (fun i ↦ (hL i).compact),
    ho.preimage continuous_subtype_val⟩

theorem prod_bound {f : ∀ i, H i → K} (h : ∀ i, BoundedOn (P i) (f i)) :
    BoundedOn (Set.pi Set.univ P) (fun g ↦ ∏ i, f i (g i)) := by
  choose D hD hd using h
  refine ⟨_,isCompact_univ_pi hD,fun g hg ↦ ?_⟩
  choose y hy z hz he using fun i ↦ hd i (g i) (Finset.prod_ne_zero_iff.mp hg i (Finset.mem_univ _))
  exact ⟨y,fun i _ ↦ hy i,z,fun i _ ↦ hz i,funext he⟩

theorem prod_coeff (h : ∀ i x y, BoundedOn (P i) (fun g ↦ A i x (t i g y)))
    (x y : ⨂[K] i, X i) :
    BoundedOn (Set.pi Set.univ P) (fun g ↦ product A x (prodAct t g y)) := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply]
    exact ha.add hb
  | smul_tprod a x =>
    simp only [map_smul,LinearMap.smul_apply]
    apply BoundedOn.smul
    induction y using PiTensorProduct.induction_on with
    | add u v hu hv =>
      simp only [map_add]
      exact hu.add hv
    | smul_tprod c y =>
      simp only [map_smul]
      apply BoundedOn.smul
      simp only [prodAct,MonoidHom.coe_mk,OneHom.coe_mk,PiTensorProduct.map_tprod,product_pure]
      exact prod_bound fun i ↦ h i (x i) (y i)

end Layers
end BUFM.LLC
end

end


-- ZLattice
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


open Jacquet Jacquet.Factors Filter Topology Pairings
open scoped TensorProduct

namespace Layers
variable {K I : Type u} [Field K] [Fintype I] {X H : I → Type u}
    [∀ i, Group (H i)] [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    {t : ∀ i, H i →* End K (X i)} {θ : ∀ i, H i ≃* H i}
    {A : ∀ i, X i →ₗ[K] X i →ₗ[K] K}

variable [DecidableEq I] (z : ∀ i, H i)
def axis (i : I) : ∀ j, H j := Pi.mulSingle i (z i)

def lattice : Set (∀ i, H i) :=
  Set.pi Set.univ (fun i ↦ (Subgroup.zpowers (z i) : Set (H i)))

theorem axis_mem (i : I) : axis z i ∈ lattice z := by
  intro j _
  by_cases h : j = i
  · subst j
    rw [axis,Pi.mulSingle_eq_same]
    exact Subgroup.mem_zpowers _
  rw [axis,Pi.mulSingle_eq_of_ne h]
  exact (Subgroup.zpowers _).one_mem

theorem lattice_closure : lattice z ⊆ Subgroup.closure (Set.range (axis z)) := by
  intro a ha
  let B := Subgroup.closure (Set.range (axis z))
  have h (S : Finset I) (x : ∀ i, H i)
      (hx : x ∈ lattice z) (hs : ∀ i ∉ S, x i = 1) : x ∈ B := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      have he : x = 1 := funext fun i ↦ hs i (by simp)
      rw [he]
      exact B.one_mem
    | @insert i S hi ih =>
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hx i trivial)
      have hm : axis z i ∈ B := Subgroup.subset_closure ⟨i,rfl⟩
      let y := (axis z i ^ n)⁻¹ * x
      have hy (j : I) (hj : j ≠ i) : y j = x j := by
        simp [y,axis,Pi.mulSingle_eq_of_ne hj]
      have hy' : y i = 1 := by simp [y,axis,hn]
      have hm' : y ∈ B := by
        refine ih _ ?_ ?_
        · intro j _
          by_cases hj : j = i
          · subst j
            rw [hy']
            exact (Subgroup.zpowers _).one_mem
          rw [hy _ hj]
          exact hx j trivial
        intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hy'
        exact (hy j he).trans (hs j (by simp [he,hj]))
      simpa only [y,mul_inv_cancel_left] using B.mul_mem (B.zpow_mem hm n) hm'
  exact h Finset.univ a ha (by simp)

theorem lattice_central (h : ∀ i g, Commute (z i) g) (a) (ha : a ∈ lattice z) (g) :
    Commute a g := by
  apply funext
  intro i
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (ha i trivial)
  simpa only [hn] using ((h i (g i)).zpow_left n).eq

theorem lattice_flip (h : ∀ i, θ i (z i) = (z i)⁻¹) (a) (ha : a ∈ lattice z) :
    prodFlip θ a = a⁻¹ := by
  apply funext
  intro i
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (ha i trivial)
  change θ i (a i) = (a i)⁻¹
  rw [← hn,map_zpow,h,inv_zpow]

end Layers
end BUFM.LLC
end

end


-- ZCharacter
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


open Jacquet Jacquet.Factors Filter Topology Pairings
open scoped TensorProduct

namespace Layers
variable {K I : Type u} [Field K] [Fintype I] {X H : I → Type u}
    [∀ i, Group (H i)] [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    {t : ∀ i, H i →* End K (X i)} {θ : ∀ i, H i ≃* H i}
    {A : ∀ i, X i →ₗ[K] X i →ₗ[K] K}

variable (d : ∀ i, H i →* Kˣ)
def prodCharacter : (∀ i, H i) →* Kˣ where
  toFun g := ∏ i, d i (g i)
  map_one' := by simp
  map_mul' g h := by simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

theorem prodCharacter_flip (he : ∀ i g, d i (θ i g) = (d i g)⁻¹) (g) :
    prodCharacter d (prodFlip θ g) = (prodCharacter d g)⁻¹ := by
  change (∏ i, d i (θ i (g i))) = (∏ i, d i (g i))⁻¹
  simp only [he,Finset.prod_inv_distrib]

theorem prodCharacter_smooth [∀ i, TopologicalSpace (H i)]
    (hd : ∀ i, ∀ᶠ g in 𝓝 (1:H i), d i g = 1) :
    ∀ᶠ g in 𝓝 (1:∀ i, H i), prodCharacter d g = 1 := by
  have h (i : I) : ∀ᶠ g in 𝓝 (1:∀ i, H i), d i (g i) = 1 :=
    ((continuous_apply i).tendsto (1:∀ i, H i)).eventually (hd i)
  filter_upwards [Filter.eventually_all.mpr h] with g hg
  exact Finset.prod_eq_one fun i _ ↦ hg i

theorem prodCharacter_axis [DecidableEq I] {z : ∀ i, H i}
    (ha : ∀ i y, (d i (z i) : K) • t i (z i) y = y) (i : I) (y : ⨂[K] i, X i) :
    (prodCharacter d (axis z i) : K) • prodAct t (axis z i) y = y := by
  let g := axis z i
  let a (j : I) : K := d j (g j)
  let r (j : I) := t j (g j)
  have he : (fun j ↦ a j • r j) = fun j ↦ (1 : End K (X j)) := by
    funext j
    apply LinearMap.ext
    intro x
    unfold a r g axis
    by_cases hj : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact ha i x
    rw [Pi.mulSingle_eq_of_ne hj,map_one,map_one,Units.val_one,one_smul]
  have h : (prodCharacter d g : K) = ∏ j, a j := map_prod (Units.coeHom K) _ _
  change (prodCharacter d g : K) • PiTensorProduct.map r y = y
  rw [h,← Jacquet.Parabolic.Blocks.scalar_maps,he,PiTensorProduct.map_one,End.one_apply]

end Layers
end BUFM.LLC
end

end


-- ZToric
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


open Jacquet Jacquet.Factors Filter Topology Pairings
open scoped TensorProduct

namespace Layers
variable {K I : Type u} [Field K] [Fintype I] {X H : I → Type u}
    [∀ i, Group (H i)] [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    {t : ∀ i, H i →* End K (X i)} {θ : ∀ i, H i ≃* H i}
    {A : ∀ i, X i →ₗ[K] X i →ₗ[K] K}

variable [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)] [CharZero K]
    {V : Type u} [AddCommGroup V] [Module K V]
    {r : (∀ i, H i) →* End K V}
    {d : ∀ i, H i →* Kˣ} {z : ∀ i, H i} {L : ∀ i, Subgroup (H i)}

theorem toric_quotient (e : K ≃+* ℂ)
    (hr : LocallyFixed r) (hL : ∀ i, Mackey.Chunk ⊤ (L i))
    (hi : ∀ i, Function.Involutive (θ i)) (hc : ∀ i, Continuous (θ i))
    (hz : ∀ i g, Commute (z i) g)
    (hp : ∀ i, θ i (z i) = (z i)⁻¹)
    (h : ∀ i g v w, A i (t i g v) (t i (θ i g) w) = A i v w)
    (hn : ∀ i, ∃ v w, A i v w ≠ 0)
    (hm : ∀ i x y, BoundedOn (Subgroup.zpowers (z i) : Set (H i)) (fun g ↦ A i x (t i g y)))
    (hd : ∀ i, ∀ᶠ g in 𝓝 (1:H i), d i g = 1) (he : ∀ i g, d i (θ i g) = (d i g)⁻¹)
    (ha : ∀ i y, (d i (z i) : K) • t i (z i) y = y)
    (ht : Simple (prodAct t)) (hs : LocallyFixed (prodAct t))
    (hf : Admissible (prodAct t)) (M : Measured r (prodAct t)) :
    ∃ p : V →ₗ[K] (⨂[K] i, X i), (∀ g x, p (r g x) = prodAct t g (p x)) ∧ ∃ x, p x ≠ 0 := by
  obtain ⟨J,hJ⟩ := prod_chunk hL
  obtain ⟨D,hD⟩ := product_form h hn hi ht
  have hc' : Continuous (prodFlip θ).symm := by
    have hh : (prodFlip θ).symm = prodFlip θ := by
      apply MulEquiv.ext
      intro g
      apply (prodFlip θ).injective
      rw [MulEquiv.apply_symm_apply,prod_involution hi]
    rw [hh]
    exact continuous_prod hc
  apply M.surjection e hr hJ (lattice_central z hz) (axis_mem z) (lattice_closure z)
    (prod_involution hi) (continuous_prod hc) (lattice_flip z hp)
    ht (transpose D hc' hJ hs hf) _ (prodCharacter_smooth d hd) (prodCharacter_flip d he)
    (prodCharacter_axis d ha)
  intro f hF y
  obtain ⟨x,rfl⟩ := represent D hc' hJ hs hf f hF
  rw [hD]
  exact prod_coeff hm x y

#print axioms toric_quotient

end Layers
end BUFM.LLC
end

end


-- ABSplit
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


open Jacquet Jacquet.Factors Layers TensorProduct
open scoped TensorProduct
namespace Factor
variable {K : Type u} [Field K] {X H : Side.{u} → Type u}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, Group (H i)]

theorem split_pure (K : Type u) [Field K] (x : ∀ i, X i)
    [∀ i, Module K (X i)] :
    split K X (PiTensorProduct.tprod K x) = x a₀ ⊗ₜ[K] x a₁ := by
  unfold split
  rw [PiTensorProduct.lift.tprod]
  rfl

theorem glue_pure (x : X a₀) (y : X a₁) :
    glue K X (x ⊗ₜ[K] y) = PiTensorProduct.tprod K (pairData x y) := by
  unfold glue
  rw [TensorProduct.lift.tmul]
  rfl

def dist (K : Type u) [Field K] (X : Side.{u} → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] :
    (⨂[K] i, X i) ≃ₗ[K] (X a₀ ⊗[K] X a₁) :=
  LinearEquiv.ofLinear (split K X) (glue K X) (by
    ext x y
    change split K X (glue K X (x ⊗ₜ[K] y)) = x ⊗ₜ[K] y
    rw [glue_pure,split_pure]
    rfl) (by
    apply LinearMap.ext
    intro x
    induction x using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | smul_tprod k x =>
      have he : pairData (x a₀) (x a₁) = x := by
        funext i
        rcases i with ⟨_|_⟩ <;> rfl
      rw [map_smul,map_smul,LinearMap.comp_apply,split_pure,glue_pure,he]
      rfl)

theorem dist_prod (r : ∀ i, H i →* End K (X i)) (g : ∀ i, H i)
    (x : ⨂[K] i, X i) :
    dist K X (prodAct r g x) = cross (r a₀) (r a₁) (g a₀,g a₁) (dist K X x) := by
  change split K X ((PiTensorProduct.map fun i ↦ r i (g i)) x) =
    cross (r a₀) (r a₁) (g a₀,g a₁) (split K X x)
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul_tprod k x =>
    simp only [map_smul,PiTensorProduct.map_tprod,split_pure,cross_pure]

end Factor
end BUFM.LLC
end

end


-- ABPass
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

open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {H : Type u} [Group H]
    {s : H →* End K W} {t : H →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Factor
open Layers
variable {χ : G →* Kˣ} {d : G →* H} {p : V →ₗ[K] W}

theorem mass (g : G) (x : W) :
    weight χ (s.comp d) g x = (χ g : K) • s (d g) x := rfl

theorem range_stable (hp : ∀ g x, p (r g x) = weight χ (s.comp d) g (p x))
    (hd : Function.Surjective d) : Stable s (LinearMap.range p) := by
  rintro h _ ⟨x,rfl⟩
  obtain ⟨g,rfl⟩ := hd h
  refine ⟨(↑(χ g)⁻¹ : K) • r g x,?_⟩
  rw [map_smul,hp,mass,← mul_smul,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem onto_edge (hp : ∀ g x, p (r g x) = weight χ (s.comp d) g (p x))
    (he : Edge True s (LinearMap.range p) t ⊤) (hu : (⊤ : Submodule K Z) ≠ ⊥) :
    ∃ q : V →ₗ[K] Z, (∀ g x, q (r g x) = weight χ (t.comp d) g (q x)) ∧
      ∃ x, q x ≠ 0 := by
  obtain ⟨f,hf,ha⟩ := he.1 trivial
  refine ⟨f.comp p,fun g x ↦ ?_,?_⟩
  · rw [LinearMap.comp_apply,hp,mass,map_smul,
      hf _ _ (LinearMap.mem_range_self p x),mass]
    rfl
  obtain ⟨z,hz,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  rw [← ha] at hz
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
  exact ⟨x,h⟩

theorem into_edge (hp : ∀ g x, p (r g x) = weight χ (s.comp d) g (p x))
    (he : Edge False s (LinearMap.range p) t ⊤) (hu : (⊤ : Submodule K Z) ≠ ⊥) :
    Nonempty (Member r (weight χ (t.comp d))) ∧
    ∃ f : Z →ₗ[K] W, (∀ g x, f (t g x) = s g (f x)) ∧ f ≠ 0 := by
  obtain ⟨f,hf,ha,hi⟩ := he.2 id
  obtain ⟨z,_,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  have hf' (g) (x) : f (weight χ (t.comp d) g x) = weight χ (s.comp d) g (f x) := by
    rw [mass,map_smul,hf _ _ trivial,mass]
  obtain ⟨q,hq⟩ := through_map f LinearMap.id ⊤ hi
  refine ⟨⟨⟨(LinearMap.range f).comap p,?_,q.comp p,?_,?_,fun _ _ ↦ trivial⟩⟩,
    f,fun g x ↦ hf _ _ trivial,fun h ↦ hz (hi _ trivial (by rw [h]; rfl))⟩
  · intro g x hx
    obtain ⟨y,hy⟩ : p x ∈ LinearMap.range f := hx
    exact ⟨_,(hf' g y).trans ((congrArg _ hy).trans (hp _ _).symm)⟩
  · intro g x hx
    obtain ⟨y,hy⟩ : p x ∈ LinearMap.range f := hx
    rw [LinearMap.comp_apply,hp,← hy,← hf',hq _ trivial,LinearMap.comp_apply,← hy,hq _ trivial]
    rfl
  obtain ⟨x,hx⟩ := ha z trivial
  exact ⟨x,⟨z,hx.symm⟩,by rw [LinearMap.comp_apply,hx,hq _ trivial]; exact hz⟩

end Factor
end BUFM.LLC
end

end


-- WClass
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
open Matrix Reduction Primes PositiveBG PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁)

theorem strings_dimension (q : G →* ℂˣ) (A : Fin n → Rep G) :
    (strings q A).dim = ∑ i, (i.val+1) * (A i).dim := by
  change finrank ℂ (Col A) = _
  unfold Col
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]

theorem wd_dimension (D : Parameter z n) : (wd D).dim = n := by
  change finrank ℂ (Fin n → ℂ) = n
  rw [finrank_pi,Fintype.card_fin]

abbrev NormalClass (z : Frobenius F) (n : ℕ) :=
  {c : Parameter.LocalClass z n // ∃ D : Parameter z n, D.label = c ∧ D.FrobeniusSemisimple}

abbrev WeilClass (z : Frobenius F) := {c : Rep.Code (group z) //
  ∃ A : Rep (group z), A.code = c ∧ Ordinary z A}

abbrev RowClass (z : Frobenius F) (n : ℕ) :=
  {c : Fin n → WeilClass z // (∑ j, (j.val+1) * Rep.degree (c j).val) = n}

def coeff (A : WeilClass z) := A.prop.choose
theorem coeff_code (A : WeilClass z) : (coeff A).code = A.val := A.prop.choose_spec.1
theorem coeff_good (A : WeilClass z) : Ordinary z (coeff A) := A.prop.choose_spec.2

def assemble (c : RowClass z n) : Pair (group z) :=
  strings (root R₀ z) (fun j ↦ coeff (c.val j))

theorem assemble_iff {c d : RowClass z n} :
    (assemble R₀ c).code = (assemble R₀ d).code ↔ c = d := by
  rw [assemble,assemble,strings_exact]
  simp only [coeff_code]
  exact ⟨fun h ↦ Subtype.ext (funext fun j ↦ Subtype.ext (h j)),by intro h; rw [h];simp⟩

theorem realize_rows (c : RowClass z n) :
    ∃ D : Parameter z n, D.FrobeniusSemisimple ∧ (assemble R₀ c).code = (wd D).code := by
  refine wd_realize R₀ (assemble R₀ c) ?_ (Good.chains (fun j ↦ coeff_good (c.val j))
    (root_i R₀)) (action_cov _ _)
  rw [assemble,strings_dimension]
  refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ congrArg ((j.val+1)*·) ?_)) c.prop
  exact congrArg Rep.degree (coeff_code _)

theorem decode_rows (hn : 0 < n) {D : Parameter z n} (h : D.FrobeniusSemisimple) :
    ∃ c : RowClass z n, (assemble R₀ c).code = (wd D).code := by
  let P := fun j ↦ (primitive_exists (wd_cov R₀ D) (wd_split h) j).some
  let A := seq (A:=wd D) P n
  let e : Pair.Iso (strings (root R₀ z) A) (wd D) :=
    recover_pair (A:=wd D) P (wd_nil D hn) (wd_cov R₀ D)
  let c : Fin n → WeilClass z := fun j ↦
    ⟨(A j).code,A j,rfl,(wd_good h).sub (P j.val).inv⟩
  have hc : (∑ j, (j.val+1) * Rep.degree (c j).val) = n := by
    change (∑ j, (j.val+1) * (A j).dim) = n
    rw [← strings_dimension (root R₀ z)]
    exact e.e.finrank_eq.trans (wd_dimension D)
  refine ⟨⟨c,hc⟩,?_⟩
  apply Eq.trans _ (Pair.code_iff.mpr ⟨e⟩)
  exact (strings_exact _).mpr fun j ↦ coeff_code (c j)

def row_label (c : RowClass z n) : NormalClass z n :=
  let D := (realize_rows R₀ c).choose
  ⟨D.label,D,rfl,(realize_rows R₀ c).choose_spec.1⟩

theorem row_label_iff {c : RowClass z n} {D : Parameter z n} :
    (row_label R₀ c).val = D.label ↔ (assemble R₀ c).code = (wd D).code := by
  rw [(realize_rows R₀ c).choose_spec.2]
  exact wd_label.symm

def row_equiv (z : Frobenius F) (n : ℕ) (hn : 0 < n) : RowClass z n ≃ NormalClass z n :=
  Equiv.ofBijective (row_label R₀) (by
    constructor
    · intro c d h
      exact (assemble_iff R₀).mp (((realize_rows R₀ c).choose_spec.2.trans
        (wd_label.mpr (congrArg Subtype.val h))).trans (realize_rows R₀ d).choose_spec.2.symm)
    intro c
    obtain ⟨D,hD,h⟩ := c.prop
    obtain ⟨d,hd⟩ := decode_rows R₀ hn h
    exact ⟨d,Subtype.ext (((row_label_iff R₀).mpr hd).trans hD)⟩)

#print axioms row_equiv

end WD

end BUFM.LLC
end

end


-- WParam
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
open Matrix Reduction Primes PositiveBG PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁)

abbrev Irrep (z : Frobenius F) := Rep.Atom (LocalWeil.incl z) (frob z)⁻¹

def countDimension (s : Multiset (Irrep z)) : ℕ := (s.map fun a ↦ Rep.degree a.val).sum

theorem dim_formal (s : Multiset (Irrep z)) :
    Rep.degree (Rep.formal s) = countDimension s := by
  induction s using Multiset.induction_on with
  | empty => simp [countDimension]
  | cons a t ih =>
    rw [Rep.formal_cons,Rep.degree_add,ih]
    simp [countDimension]

abbrev Multisegment (z : Frobenius F) (n : ℕ) :=
  {c : Fin n → Multiset (Irrep z) // (∑ j, (j.val+1)*countDimension (c j)) = n}

def describe (c : Multisegment z n) : RowClass z n :=
  ⟨fun j ↦ Rep.toClass (c.val j),by
    change (∑ j, (j.val+1)*Rep.degree (Rep.formal (c.val j))) = n
    simp_rw [dim_formal]
    exact c.prop⟩

def assemble_segments (z : Frobenius F) (n : ℕ) : Multisegment z n ≃ RowClass z n :=
  Equiv.ofBijective describe (by
    constructor
    · intro a b h
      apply Subtype.ext
      funext j
      exact Rep.formal_inj (congrArg (fun c : RowClass z n ↦ (c.val j).val) h)
    intro a
    let t : Multiset (Irrep z) ≃ WeilClass z := Rep.classes ord_split
    let b (j : Fin n) := t.symm (a.val j)
    have h (j : Fin n) : (Rep.formal (b j)) = (a.val j).val :=
      congrArg Subtype.val (t.apply_symm_apply (a.val j))
    have hb : (∑ j, (j.val+1)*countDimension (b j)) = n := by
      simp_rw [← dim_formal,h]
      exact a.prop
    exact ⟨⟨b,hb⟩,Subtype.ext (funext fun j ↦ Subtype.ext (h j))⟩)

def classify (z : Frobenius F) (n : ℕ) (hn : 0 < n) :
    Multisegment z n ≃ NormalClass z n :=
  (assemble_segments z n).trans (row_equiv R₀ z n hn)

theorem classify_iff {c : Multisegment z n} {D : Parameter z n} (hn : 0 < n) :
    (classify R₀ z n hn c).val = D.label ↔ (assemble R₀ (describe c)).code = (wd D).code :=
  row_label_iff R₀

#print axioms classify

end WD

end BUFM.LLC
end

end


-- WTransport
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
open Matrix Reduction Primes PositiveBG PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁)


def wd_dual (D : Parameter z n) : Pair.Iso (wd (SplitPair.dual D)) (wd D).dual where
  e := dotIso n
  law := by
    intro g x
    change dotIso n (toLin' (D.r g)⁻¹.valᵀ x) =
      (toLin' (D.r g⁻¹).val).dualMap (dotIso n x)
    rw [map_inv,dotTranspose]
  mon := dotNegative D.N

theorem wd_twisted {χ : group z →* ℂˣ} {D E : Parameter z n} :
    ((wd D).twist χ).code = (wd E).code ↔
      ∃ S : GL (Fin n) ℂ,
        (∀ g, (E.r g).val * S.val = S.val * ((χ g).val • (D.r g).val)) ∧
        E.N * S.val = S.val * D.N := by
  rw [Pair.code_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨matrixOf e.e,fun g ↦ iso_matrix (e:=e.e) (fun x ↦ ?_),iso_matrix (e:=e.e) e.mon⟩
    rw [map_smul]
    exact e.law g x
  rintro ⟨S,h,h'⟩
  refine ⟨⟨⟨equivOf S,fun g x ↦ ?_⟩,matrix_iso (S:=S) h'⟩⟩
  have he := matrix_iso (S:=S) (h g) x
  rw [map_smul] at he
  exact he

abbrev Regular (χ : group z →* ℂˣ) := IsLocallyConstant (fun x ↦ χ (LocalWeil.incl z x))

theorem root_reg (j : ℕ) : Regular (z:=z) (((root R₀ z)^(2*j))⁻¹) := by
  apply IsLocallyConstant.of_constant
  intro x y
  simp only [MonoidHom.inv_apply,MonoidHom.pow_apply,root_i]

def twist {χ : group z →* ℂˣ} (hχ : Regular (z:=z) χ)
    (c : Multisegment z n) : Multisegment z n :=
  ⟨fun j ↦ (c.val j).map (Rep.twistAtom hχ),by
    simp_rw [← dim_formal,Rep.formal_twist,Rep.degree_twist,dim_formal]
    exact c.prop⟩

def oppositeAtom (j : ℕ) (a : Irrep z) : Irrep z :=
  Rep.twistAtom (root_reg R₀ j) (Rep.dualAtom a)

theorem opposite_formal (j : ℕ) (s : Multiset (Irrep z)) :
    Rep.formal (s.map (oppositeAtom R₀ j)) =
      Rep.twistCode (((root R₀ z)^(2*j))⁻¹) (Rep.dualCode (Rep.formal s)) := by
  rw [← Rep.formal_dual,← Rep.formal_twist (root_reg R₀ j),Multiset.map_map]
  rfl

def dual (c : Multisegment z n) : Multisegment z n :=
  ⟨fun j ↦ (c.val j).map (oppositeAtom R₀ j.val),by
    simp_rw [← dim_formal,opposite_formal,Rep.degree_twist,Rep.degree_dual,dim_formal]
    exact c.prop⟩

theorem twice (c : Multisegment z n) : dual R₀ (dual R₀ c) = c := by
  apply Subtype.ext
  funext j
  apply Rep.formal_inj
  simp only [dual,opposite_formal,Rep.dual_twist,Rep.dual_twice,Rep.twist_twice]
  let χ := ((root R₀ z)^(2*j.val))⁻¹
  have he : χ * χ⁻¹ = 1 := by
    exact MonoidHom.ext fun g ↦ mul_inv_cancel (χ g)
  exact (congrArg (fun ψ ↦ Rep.twistCode ψ (Rep.formal (c.val j))) he).trans (Rep.twist_one _)

theorem row_coefficient (c : Multisegment z n) (j : Fin n) :
    (coeff ((describe c).val j)).code = Rep.formal (c.val j) := coeff_code _

theorem assemble_twist {χ : group z →* ℂˣ} (hχ : Regular (z:=z) χ) (c : Multisegment z n) :
    (assemble R₀ (describe (twist hχ c))).code = ((assemble R₀ (describe c)).twist χ).code := by
  rw [assemble,assemble,Pair.code_iff.mpr ⟨twisted_strings χ _⟩,strings_exact]
  intro j
  rw [Rep.twist_code,row_coefficient,row_coefficient]
  exact Rep.formal_twist _ _

theorem assemble_dual (c : Multisegment z n) :
    (assemble R₀ (describe (dual R₀ c))).code = (assemble R₀ (describe c)).dual.code := by
  rw [assemble,assemble,Pair.code_iff.mpr ⟨dual_strings _ _⟩,strings_exact]
  intro j
  rw [reverseRow,Rep.twist_code,Rep.dual_code,row_coefficient,row_coefficient]
  exact opposite_formal _ _ _

theorem classify_twist {χ : group z →* ℂˣ} (hχ : Regular (z:=z) χ)
    {D E : Parameter z n} (hn : 0 < n) {c : Multisegment z n}
    (h : (classify R₀ z n hn c).val = D.label) :
    (classify R₀ z n hn (twist hχ c)).val = E.label ↔
      ∃ S : GL (Fin n) ℂ,
        (∀ g, (E.r g).val * S.val = S.val * ((χ g).val • (D.r g).val)) ∧
        E.N * S.val = S.val * D.N := by
  obtain ⟨e⟩ := Pair.code_iff.mp ((classify_iff R₀ hn).mp h)
  rw [classify_iff,assemble_twist,Pair.code_iff.mpr ⟨e.twist χ⟩,wd_twisted]

theorem classify_dual {D : Parameter z n} (hn : 0 < n) {c : Multisegment z n}
    (h : (classify R₀ z n hn c).val = D.label) :
    (classify R₀ z n hn (dual R₀ c)).val = (SplitPair.dual D).label := by
  obtain ⟨e⟩ := Pair.code_iff.mp ((classify_iff R₀ hn).mp h)
  rw [classify_iff,assemble_dual]
  exact Pair.code_iff.mpr ⟨e.dual.trans (wd_dual D).symm⟩

#print axioms classify_twist
#print axioms classify_dual

end WD

end BUFM.LLC
end

end


-- WTest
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
open Matrix Reduction Primes PositiveBG PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁)

open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace

def support (c : Multisegment z n) : Rep.Code (group z) :=
  ∑ i : Fin n, ∑ j : Fin (i.val+1), Rep.twistCode (root R₀ z ^ (2*j.val))
    (Rep.formal (c.val i))

theorem support_eq {D : Parameter z n} (hn : 0 < n) {c : Multisegment z n}
    (h : (classify R₀ z n hn c).val = D.label) :
    (wd D).toRep.code = support R₀ c := by
  obtain ⟨e⟩ := Pair.code_iff.mp ((classify_iff R₀ hn).mp h)
  rw [← Rep.code_iff.mpr ⟨e.toIso⟩,assemble,underlying]
  simp_rw [row_coefficient,support]

theorem support_blocks {c : ℕ} {d : Fin c → ℕ} {D : Parameter z n}
    (E : ∀ i, Parameter z (d i))
    (h : (wd D).toRep.code = ∑ i, (wd (E i)).toRep.code) :
    ∃ e, Identifies D.r (fun i ↦ (E i).r) e := by
  rw [← Rep.code_direct (fun i ↦ (wd (E i)).toRep)] at h
  obtain ⟨e⟩ := Rep.code_iff.mp h
  let f : (Fin n → ℂ) ≃ₗ[ℂ] ((Σ i, Fin (d i)) → ℂ) := e.e.trans (LinearEquiv.piCurry ℂ (κ:=fun i ↦ Fin (d i)) fun _ _ ↦ ℂ).symm
  refine ⟨f,fun g ↦ ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply]
  funext ⟨i,j⟩
  change e.e ((wd D).r g x) i j = (blockDiagonal' (fun k ↦ ((E k).r g).val) *ᵥ f x) ⟨i,j⟩
  rw [e.law]
  simp [mulVec,dotProduct,Fintype.sum_sigma,blockDiagonal'_apply]
  rfl

theorem simple_of_support {D : Parameter z n} {a : Irrep z}
    (h : (wd D).toRep.code = a.val) : Irreducible D.r := by
  obtain ⟨e⟩ := Rep.code_iff.mp ((Rep.rep_code a).trans h.symm)
  exact ((Rep.rep_simple a).iso e).all

def Spherical (c : Multisegment z n) : Prop :=
  (∀ i, 0 < i.val → c.val i = 0) ∧
    ∀ x i, ∀ a ∈ c.val i, Rep.trivialAt (LocalWeil.incl z x) a.val

theorem unramified_iff {D : Parameter z n} (hn : 0 < n) {c : Multisegment z n}
    (h : (classify R₀ z n hn c).val = D.label) :
    Parameter.LocalClass.spherical D.label ↔ Spherical c := by
  obtain ⟨e⟩ := Pair.code_iff.mp ((classify_iff R₀ hn).mp h)
  have hN : D.N = 0 ↔ (assemble R₀ (describe c)).N = 0 := by
    have hu : D.N = 0 ↔ (wd D).N = 0 := by
      change D.N = 0 ↔ toLin' D.N = 0
      exact ⟨by intro ht; rw [ht,map_zero], fun ht ↦ toLin'.injective (ht.trans (map_zero _).symm)⟩
    rw [hu]
    constructor
    · intro he
      apply LinearMap.ext
      intro x
      apply e.e.injective
      rw [e.mon,he,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    · intro he
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := e.e.surjective x
      rw [← e.mon,he,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  have hI : D.r.comp (LocalWeil.incl z) = 1 ↔
      ∀ x, Rep.trivialAt (LocalWeil.incl z x) (wd D).toRep.code := by
    constructor
    · intro ht x y
      have hx : D.r (LocalWeil.incl z x) = 1 := DFunLike.congr_fun ht x
      change toLin' (D.r (LocalWeil.incl z x)).val y = y
      rw [hx,Units.val_one,toLin'_one]
      rfl
    intro ht
    apply MonoidHom.ext
    intro x
    apply Units.ext
    apply toLin'.injective
    change toLin' (D.r (LocalWeil.incl z x)).val = toLin' 1
    rw [toLin'_one]
    exact LinearMap.ext (ht x)
  change D.N = 0 ∧ D.r.comp (LocalWeil.incl z) = 1 ↔ _
  rw [hN,hI,← Rep.code_iff.mpr ⟨e.toIso⟩]
  change shift _ = 0 ∧ _ ↔ _
  simp_rw [shift_zero,assemble,trivial_action (root_i R₀ _),row_coefficient,
    Rep.formal_empty_iff,Rep.trivialAt_formal]
  rfl

def Segment (c : Multisegment z n) : Prop :=
  ∃ (i : Fin n) (a : Irrep z), c.val i = {a} ∧ ∀ j, j ≠ i → c.val j = 0

theorem no_summand {D : Parameter z n} (hn : 0 < n) {c : Multisegment z n}
    (h : (classify R₀ z n hn c).val = D.label) (hs : Segment c) :
    noSummand D := by
  obtain ⟨e⟩ := Pair.code_iff.mp ((classify_iff R₀ hn).mp h)
  obtain ⟨i,a,hi,hj⟩ := hs
  have ht : (assemble R₀ (describe c)).Indecomposable := by
    apply one_row _ i
    · intro j he
      rw [row_coefficient,hj j he,Rep.formal_empty]
    obtain ⟨f⟩ := Rep.code_iff.mp
      (show (Rep.rep a).code = (coeff ((describe c).val i)).code by
        rw [row_coefficient,hi,Rep.rep_code]; simp [Rep.formal])
    exact (Rep.rep_simple a).iso f
  exact ht.iso e

#print axioms support_blocks
#print axioms unramified_iff
#print axioms no_summand

end WD

end BUFM.LLC
end

end
