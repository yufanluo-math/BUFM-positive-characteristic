import PPull
import CoreBatch10144
import CoreBatch10131
import CoreBatch10015


-- POrthogonal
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

variable (D : Perfect θ r s) {A C : Submodule K W}

def ann (A : Submodule K W) : Submodule K V where
  carrier := {v | ∀ w ∈ A, D.f v w = 0}
  zero_mem' := fun w _ ↦ by rw [map_zero,LinearMap.zero_apply]
  add_mem' := fun {v v'} h h' w hw ↦ by rw [map_add,LinearMap.add_apply,h _ hw,h' _ hw,zero_add]
  smul_mem' := fun a v h w hw ↦ by rw [map_smul,LinearMap.smul_apply,h _ hw,smul_zero]

theorem shift (g : G) (v : V) (w : W) :
    D.f (r g v) w = D.f v (s (θ g)⁻¹ w) := by
  simpa only [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] using
    D.law g v (s (θ g)⁻¹ w)

theorem ann_stable (hA : Preserved s A) : Preserved r (ann D A) := by
  intro g v hv w hw
  rw [shift]
  exact hv _ (hA _ _ hw)

theorem ann_anti (h : A ≤ C) : ann D C ≤ ann D A :=
  fun _ hv w hw ↦ hv w (h hw)

theorem ann_top : ann D ⊤ = ⊥ := by
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hh
  obtain ⟨w,hw⟩ := D.left v hh
  exact hw (hv w trivial)

theorem ann_bot : ann D ⊥ = ⊤ := by
  apply top_unique
  intro v _ w hw
  rw [(Submodule.mem_bot _).mp hw,map_zero]

theorem test_surj (A : Submodule K W) [FiniteDimensional K A] (f : A →ₗ[K] K) :
    ∃ v : V, ∀ w : A, D.f v w.val = f w := by
  let q := D.f.flip.comp A.subtype
  have h : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hh
    obtain ⟨v,hv⟩ := D.right w.val (fun h ↦ hh (Subtype.ext h))
    exact hv (LinearMap.congr_fun (LinearMap.mem_ker.mp hw) v)
  obtain ⟨v,hv⟩ := LinearMap.flip_surjective_iff₁.mpr h f
  exact ⟨v,fun w ↦ LinearMap.congr_fun hv w⟩

theorem differences_zero {q : G →* End K Z} {z : Z} (f : Z →ₗ[K] K)
    (h : ∀ g v, f (q g v) = f v) (hz : z ∈ differences q) : f z = 0 := by
  have he : differences q ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,v,rfl⟩
    change f (q g v - v) = 0
    rw [map_sub,h,sub_self]
  exact he hz

end Pairings

end BUFM.LLC
end

end


-- PInduce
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

open Mackey Patches
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [NonarchimedeanGroup G]
    [CharZero K] {p : C →* End K W} {q : B →* End K V}
    {L : Subgroup G} {χ : B →* K}
    (d : B →* C) (hd : ∀ b, (d b).val = θ b.val) (ho : Function.Surjective d)
    (hc : Continuous θ) (hc' : Continuous θ.symm)
    (hL : Chunk ⊤ L) (hb : IsClosed (B : Set G)) (h : Jacquet.Series.FactorsThrough B L)
    (hχ : transfer (K:=K) hb hL * χ = 1)
include hd ho hc hc' h hχ

theorem induce (hq : LocallyFixed q) (hp : LocallyFixed p)
    (h₁ : Factors.Simple q) (h₂ : Factors.Simple p)
    (A : V →ₗ[K] W →ₗ[K] K) (he : ∀ b v w, A (q b v) (p (d b) w) = χ b * A v w)
    (hn : ∃ v w, A v w ≠ 0) :
    Nonempty (Perfect θ (translate q) (translate p)) := by
  obtain ⟨e,hE⟩ := pull (p:=p) d hd ho hc hc'
  have hh : LocallyFixed (p.comp d) := by
    have ht : Continuous d := by
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      exact (show (Subtype.val ∘ d) = θ ∘ Subtype.val from funext hd).symm ▸
        hc.comp continuous_subtype_val
    intro w
    have h := ht.tendsto 1
    rw [map_one] at h
    exact h.eventually (hp w)
  have hs : Factors.Simple (p.comp d) := by
    intro U hU
    apply h₂
    intro c
    obtain ⟨b,rfl⟩ := ho c
    exact hU b
  have he' : ∀ b v w, A (q b v) ((p.comp d) b w) = χ b * A v w := he
  have hA := detects A he' hn h₁
  have hB := detects A.flip (r:=p.comp d) (s:=q) (χ:=χ)
    (fun b w v ↦ he' b v w) (by obtain ⟨v,w,h⟩ := hn; exact ⟨w,v,h⟩) hs
  let D : Perfect (MulEquiv.refl G) (translate q) (translate (p.comp d)) :=
    ⟨form A he' hL,detect_left A he' hL hb h hχ hh hA,detect_right A he' hL hb h hχ hq hB,
      invariant A he' hL hb h hχ⟩
  exact D.transport e hE

end Pairings

end BUFM.LLC
end

end


-- PAssembly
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


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey


open PositiveBG.Hermitian Census Isobaric.Chamber
namespace Moduli

open Pairings

theorem rev_onto (P : Panel.Place.{u}) : Function.Surjective (rev_map c P) := by
  intro z
  let w : GL ι P.F := PositiveBG.Hermitian.dual z.val
  have h : PositiveBG.Hermitian.dual w = z.val := flip_twice _
  exact ⟨⟨w,(rev_mem c w).mp (by rw [h]; exact z.prop)⟩,Subtype.ext h⟩

variable (A : ∀ i, (L i).space →ₗ[K] (L i).space →ₗ[K] K)
    (hA : ∀ i g v w, A i (s i g v) (s i (PositiveBG.Hermitian.dual g) w) = A i v w)

abbrev backwards :
    (rev b).group P →* End K (⨂[K] i, (L i).space) :=
  (rev b).tensor L s ((rev b).normalize P d 0) μ

include hA in
theorem product_equivariant (x : b.group P) (v w : ⨂[K] i, (L i).space) :
    product A (b.tensor L s (b.normalize P d 0) μ x v)
      (backwards b L s d μ (rev_map b P x) w) =
      (normChar b μ P d 0 ^ 2) x * product A v w := by
  let c₀ := (μ (b.normalize P d 0 x)).val
  let a := fun i ↦ s i (b.project P i x)
  let a' := fun i ↦ s i ((rev b).project P (OrderDual.toDual i) (rev_map b P x))
  change product A (c₀ • PiTensorProduct.map a v)
      ((μ ((rev b).normalize P d 0 (rev_map b P x))).val • PiTensorProduct.map a' w) =
      c₀ ^ 2 * product A v w
  have h (i) (v w : (L i).space) : A i (a i v) (a' i w) = A i v w := by
    dsimp only [a,a']
    rw [rev_proj,hA]
  rw [rev_degree,map_smul,map_smul,LinearMap.smul_apply,product_map A a a' h,smul_eq_mul,
    smul_eq_mul,← mul_assoc,pow_two]

variable [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
include hA l in
theorem induced_perfect
    (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K))
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (h₁ : Factors.Simple (b.tensor L s (b.normalize P d 0) μ))
    (h₂ : Factors.Simple (backwards b L s d μ))
    (hn : ∀ i, ∃ v w, A i v w ≠ 0) :
    letI := T.top
    letI := T.ring
    Nonempty (Perfect PositiveBG.Hermitian.dual
      (translate (b.tensor L s (b.normalize P d 0) μ)) (translate (backwards b L s d μ))) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := T.nonarch_gl ι
  have h : Jacquet.Series.FactorsThrough (b.group P) (P.hyp ι) := by
    intro g
    obtain ⟨k,u,hg⟩ := Isobaric.Chamber.iwasawa d ι g
    exact ⟨⟨k.val,b.upper P k.prop⟩,u,hg⟩
  exact Pairings.induce (rev_map b P) (fun _ ↦ rfl) (rev_onto b P)
    PositiveBG.Hermitian.dual_continuous PositiveBG.Hermitian.dual_continuous
    (maximal_chunk T) (block_closed T b) h (modulus d μ b T l hμ)
    (tensor_fixed b L s d 0 μ T hs) (tensor_fixed (rev b) L s d 0 μ T hs)
    h₁ h₂ (product A) (product_equivariant b L s d μ A hA) (product_nonzero A hn)

#print axioms induced_perfect

end Moduli

end BUFM.LLC
end

end


-- AAMove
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
namespace Words
variable {K G H V W : Type u} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H] {B : Subgroup G} {C : Subgroup H}
    {r : B →* End K V} {s : C →* End K W}

theorem move (a : H ≃* G) (d : C →* B)
    (hd : ∀ c, (d c).val = a c.val) (ho : Function.Surjective d)
    (hc : Continuous a) (hc' : Continuous a.symm)
    (f : V →ₗ[K] W) (hf : Function.Injective f)
    (he : ∀ c x, f (r (d c) x) = s c (f x)) :
    ∃ p : smoothVectors r →ₗ[K] smoothVectors s, Function.Injective p ∧
      (∀ g z, p (translate r g z) = translate s (a.symm g) (p z)) ∧
      (∀ z g, (p z).val g = f (z.val (a g))) ∧
      (Function.Surjective f → Function.Surjective p) := by
  have h₁ (z : smoothVectors r) : (fun g ↦ f (z.val (a g))) ∈ smoothVectors s := by
    constructor
    · intro c g
      dsimp only
      rw [map_mul,← hd,z.prop.1,he]
    have ht := hc.tendsto 1
    rw [map_one] at ht
    filter_upwards [ht.eventually z.prop.2] with u hu
    exact fun g ↦ by rw [map_mul,hu]
  let p : smoothVectors r →ₗ[K] smoothVectors s := {
    toFun z := ⟨_,h₁ z⟩
    map_add' x y := Subtype.ext (funext fun _ ↦ map_add f _ _)
    map_smul' c x := Subtype.ext (funext fun _ ↦ map_smul f c _) }
  refine ⟨p,?_,?_,fun _ _ ↦ rfl,?_⟩
  · intro x y h
    apply Subtype.ext
    funext g
    obtain ⟨z,rfl⟩ := a.surjective g
    exact hf (congrFun (congrArg Subtype.val h) z)
  · intro g z
    apply Subtype.ext
    funext x
    change f (z.val (a x*g)) = f (z.val (a (x*a.symm g)))
    rw [map_mul,a.apply_symm_apply]
  intro hs z
  let e := LinearEquiv.ofBijective f ⟨hf,hs⟩
  have h₂ : (fun g ↦ e.symm (z.val (a.symm g))) ∈ smoothVectors r := by
    constructor
    · intro b g
      obtain ⟨c,rfl⟩ := ho b
      dsimp only
      apply e.injective
      rw [e.apply_symm_apply,map_mul,hd,a.symm_apply_apply,z.prop.1]
      change _ = f (r (d c) _)
      rw [he]
      exact congrArg (s c) (e.apply_symm_apply _).symm
    have ht := hc'.tendsto 1
    rw [map_one] at ht
    filter_upwards [ht.eventually z.prop.2] with u hu
    exact fun g ↦ by rw [map_mul,hu]
  refine ⟨⟨_,h₂⟩,Subtype.ext (funext fun g ↦ ?_)⟩
  change e (e.symm (z.val (a.symm (a g)))) = z.val g
  rw [e.apply_symm_apply,a.symm_apply_apply]

end Words
end BUFM.LLC
end

end


-- AARetag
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


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {κ : Type u} [Fintype κ] [LinearOrder κ]
    (c : Blocks κ E) (p : J ≃o I) (u : ∀ j, E j ≃ D (p j))
open Mackey

open PositiveBG.ChangeBasis
namespace Words

def retag : κ ≃ ι :=
  c.e.trans ((Equiv.sigmaCongr p.toEquiv u).trans b.e.symm)

theorem retag_row (j : J) (x : E j) :
    retag b c p u (c.row j x) = b.row (p j) (u j x) := by
  change b.e.symm ((Equiv.sigmaCongr p.toEquiv u) (c.e (c.e.symm ⟨j,x⟩))) = _
  rw [c.e.apply_symm_apply]
  rfl

theorem retag_slot (x : κ) : b.tag (retag b c p u x) = p (c.tag x) := by
  obtain ⟨⟨j,y⟩,rfl⟩ := c.e.symm.surjective x
  change b.tag (retag b c p u (c.row j y)) = p (c.tag (c.row j y))
  rw [retag_row,tag_row,tag_row]

theorem retag_block (g : GL κ P.F) :
    gl (retag b c p u) P.F g ∈ b.group P ↔ g ∈ c.group P := by
  let a := retag b c p u
  constructor
  · intro h x y hx
    have hh := h (i:=a x) (j:=a y) (by
      rw [retag_slot,retag_slot]
      exact p.strictMono hx)
    rwa [PositiveBG.ChangeBasis.entry,a.symm_apply_apply,a.symm_apply_apply] at hh
  intro h x y hx
  obtain ⟨x,rfl⟩ := a.surjective x
  obtain ⟨y,rfl⟩ := a.surjective y
  rw [retag_slot,retag_slot] at hx
  rw [PositiveBG.ChangeBasis.entry,a.symm_apply_apply,a.symm_apply_apply]
  exact h (p.lt_iff_lt.mp hx)

def retag_map (P : Panel.Place.{u}) : c.group P →* b.group P :=
  ((gl (retag b c p u) P.F).toMonoidHom.comp (c.group P).subtype).codRestrict _
    (fun g ↦ (retag_block b c p u g.val).mpr g.prop)

theorem retag_surj (P : Panel.Place.{u}) : Function.Surjective (retag_map b c p u P) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := (gl (retag b c p u) P.F).surjective x
  exact ⟨⟨y,(retag_block _ _ _ _ _).mp hx⟩,rfl⟩

theorem retag_proj (g : c.group P) (j : J) :
    b.project P (p j) (retag_map b c p u P g) = gl (u j) P.F (c.project P j g) := by
  apply Units.ext
  ext x y
  obtain ⟨x,rfl⟩ := (u j).surjective x
  obtain ⟨y,rfl⟩ := (u j).surjective y
  change (gl (retag b c p u) P.F g.val).val (b.row (p j) (u j x)) (b.row (p j) (u j y)) = _
  rw [← retag_row b c p u,← retag_row b c p u,PositiveBG.ChangeBasis.entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    PositiveBG.ChangeBasis.entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem retag_norm (g : c.group P) :
    b.normalize P d 0 (retag_map b c p u P g) = c.normalize P d 0 g := by
  have he (j : J) : b.valDet P d (retag_map b c p u P g) (p j) = c.valDet P d g j := by
    have hd : GeneralLinearGroup.det (b.project P (p j) (retag_map b c p u P g)) =
        GeneralLinearGroup.det (c.project P j g) := by
      rw [retag_proj]
      exact Units.ext (Matrix.det_reindex_self (u j) (c.project P j g).val)
    rw [valDet,valDet,hd]
  simp only [Blocks.normalize,MonoidHom.coe_mk,OneHom.coe_mk,normalizedDegree,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,add_zero,modulusDegree]
  congr 1
  rw [← Equiv.sum_comp p.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp p.toEquiv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [show (⇑p.toEquiv) = ⇑p from rfl,he,p.lt_iff_lt,← Fintype.card_congr (u j),← Fintype.card_congr (u k)]

end Words
end BUFM.LLC
end

end


-- AAMaps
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


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {κ : Type u} [Fintype κ] [LinearOrder κ]
    (c : Blocks κ E) (p : J ≃o I) (u : ∀ j, E j ≃ D (p j))
open Mackey

open PositiveBG.ChangeBasis
namespace Words

theorem surj_tensor {M N : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)] (f : ∀ j, M j →ₗ[K] N j)
    (hf : ∀ j, Function.Surjective (f j)) : Function.Surjective (PiTensorProduct.map f) := by
  choose g hg using fun j ↦ LinearMap.exists_rightInverse_of_surjective (f j)
    (LinearMap.range_eq_top.mpr (hf j))
  have he : (PiTensorProduct.map f).comp (PiTensorProduct.map g) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    have ha : (fun i ↦ (f i).comp (g i)) = fun i ↦ (LinearMap.id : End K (N i)) :=
      funext hg
    rw [ha,PiTensorProduct.map_id]
  exact Function.RightInverse.surjective (g:=PiTensorProduct.map g) fun x ↦ LinearMap.congr_fun he x

variable (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)
    (f : ∀ j, (L (p j)).space →ₗ[K] (A j).space)
    (hf : ∀ j g x, f j (s (p j) (gl (u j) P.F g) x) = t j g (f j x))

include hf in
theorem tensors (hi : ∀ j, Function.Injective (f j)) :
    let r := b.tensor L s (b.normalize P d 0) μ
    let v := c.tensor A t (c.normalize P d 0) μ
    ∃ h : (⨂[K] i, (L i).space) →ₗ[K] (⨂[K] j, (A j).space), Function.Injective h ∧
      (∀ j x, h (r (retag_map b c p u P j) x) = v j (h x)) ∧
      ((∀ j, Function.Surjective (f j)) → Function.Surjective h) := by
  intro r v
  let e := PiTensorProduct.reindex K (fun i ↦ (L i).space) p.toEquiv.symm
  refine ⟨(PiTensorProduct.map f).comp e.toLinearMap,(injective_tensor f hi).comp e.injective,
    ?_,fun hs ↦ (surj_tensor f hs).comp e.surjective⟩
  intro g x
  let a := fun i ↦ s i (b.project P i (retag_map b c p u P g))
  let z := fun j ↦ t j (c.project P j g)
  have hh : e (PiTensorProduct.map a x) =
      PiTensorProduct.map (fun j ↦ a (p j)) (e x) :=
    (PiTensorProduct.map_reindex (s:=fun i ↦ (L i).space) (t:=fun i ↦ (L i).space)
      a p.toEquiv.symm x).symm
  let c' := (μ (c.normalize P d 0 g)).val
  change PiTensorProduct.map f
    (e ((μ (b.normalize P d 0 (retag_map b c p u P g))).val • PiTensorProduct.map a x)) =
    c' • PiTensorProduct.map z (PiTensorProduct.map f (e x))
  rw [retag_norm,map_smul,map_smul,hh]
  refine congrArg (c' • ·) (tensor_intertwining f _ _ ?_ _)
  intro j y
  dsimp only [a,z]
  rw [retag_proj,hf]

include hf in
theorem moved (hi : ∀ j, Function.Injective (f j)) (T : PanelTopology P) :
    letI := T.top
    letI := T.ring
    let r := b.tensor L s (b.normalize P d 0) μ
    let v := c.tensor A t (c.normalize P d 0) μ
    ∃ h : smoothVectors r →ₗ[K] smoothVectors v, Function.Injective h ∧
      (∀ g x, h (translate r g x) = translate v (gl (retag b c p u).symm P.F g) (h x)) ∧
      ((∀ j, Function.Surjective (f j)) → Function.Surjective h) := by
  letI := T.top
  letI := T.ring
  obtain ⟨q,hq,he,ho⟩ := tensors b L s d μ c p u A t f hf hi
  obtain ⟨h,hh,hl,_,hs⟩ := move (gl (retag b c p u) P.F)
    (retag_map b c p u P) (fun _ ↦ rfl) (retag_surj b c p u P)
    (continuous_gl _) (continuous_gl (retag b c p u).symm) q hq he
  exact ⟨h,hh,hl,fun h' ↦ hs (ho h')⟩

end Words
end BUFM.LLC
end

end


-- AAOne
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
namespace Words
variable {K G H V W : Type u} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H] {B : Subgroup G} {C : Subgroup H}
    {r : B →* End K V} {s : C →* End K W}

theorem whole {t : H →* End K W} (h : ∀ g, g ∈ B)
    (a : G ≃* H) (ha : Continuous a) (ht : Jacquet.Factors.LocallyFixed t)
    (e : V ≃ₗ[K] W) (he : ∀ g x, e (r ⟨g,h g⟩ x) = t (a g) (e x)) :
    ∃ f : smoothVectors r ≃ₗ[K] W,
      ∀ g x, f (translate r g x) = t (a g) (f x) := by
  let p : smoothVectors r →ₗ[K] W := e.toLinearMap.comp
    ((LinearMap.proj 1).comp (smoothVectors r).subtype)
  have hp (g) (x : smoothVectors r) : e (x.val g) = t (a g) (p x) := by
    have hh : x.val (g*1) = r ⟨g,h g⟩ (x.val 1) := x.prop.1 ⟨g,h g⟩ 1
    rw [mul_one] at hh
    rw [hh,he]
    rfl
  have hi : Function.Injective p := by
    intro x y hxy
    apply Subtype.ext
    funext g
    exact e.injective (by rw [hp,hxy,hp])
  have hs : Function.Surjective p := by
    intro y
    let z (g : G) := e.symm (t (a g) y)
    have hz : z ∈ smoothVectors r := by
      constructor
      · intro b g
        apply e.injective
        change e (z (b.val*g)) = e (r ⟨b.val,h b.val⟩ (z g))
        rw [he]
        simp only [z,e.apply_symm_apply,map_mul,End.mul_apply]
      filter_upwards [(ht.pull a.toMonoidHom ha) y] with k hk g
      dsimp only [z]
      rw [map_mul,map_mul,End.mul_apply,show t (a k) y = y from hk]
    refine ⟨⟨z,hz⟩,?_⟩
    change e (e.symm (t (a 1) y)) = y
    rw [e.apply_symm_apply,map_one,map_one,End.one_apply]
  refine ⟨LinearEquiv.ofBijective p ⟨hi,hs⟩,fun g x ↦ ?_⟩
  change e (x.val (1*g)) = t (a g) (p x)
  rw [one_mul,hp]

end Words
end BUFM.LLC
end

end
