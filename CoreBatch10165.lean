import CoreBatch10148
import RMass
import CoreBatch10093
import CoreBatch10154
import CoreBatch10131
import SPush
import CoreBatch10105


-- RColumn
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

def Steady (p : I) (h : GL I P.F) := ∀ a, h.val p a = (1:Matrix I I P.F) p a

theorem observe_steady (p : I) (h : GL I P.F) (he : Steady p h) (g : Col I P) :
    observe ψ p (linear h g) = observe ψ p g := by
  have hh : h.val.mulVec g.toAdd p = (1:Matrix I I P.F).mulVec g.toAdd p := by
    unfold Steady at he
    simp only [mulVec,dotProduct,he]
  rw [one_mulVec] at hh
  exact congrArg (fun t ↦ ψ (ofAdd t)) hh

variable [CharZero K] {B : V →ₗ[K] W →ₗ[K] K}
    {A : Submodule K V} {C : Submodule K W}

include l in
theorem propagate (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1) (p : I)
    (ha : Covariant r R)
    (hr : letI := T.top; LocallyFixed r)
    (hs : letI := T.top; LocallyFixed s)
    (hR : letI := T.top; LocallyFixed R)
    (hS : letI := T.top; LocallyFixed S)
    (hp : LeftPerfect A C B) (n : ℕ)
    (hB : ∀ c x w, B (R c x) (S c w) = (modulus K d c)^n * B x w)
    (h : ∀ g x w, B (r g x) (s g w) = B x w) :
    ∃ F : V →ₗ[K] W →ₗ[K] K, LeftPerfect (A ⊔ rel r (observe ψ p))
      (C ⊔ rel s (observe ψ⁻¹ p)) F ∧
      ∀ c, Steady p c → ∀ x w, F (R c x) (S c w) = (modulus K d c)^(n+1) * F x w := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI : T2Space (Col I P) := inferInstanceAs (T2Space (I → P.F))
  have hi : Spectral.smooth T ψ⁻¹ := by
    filter_upwards [hψ] with x hx
    rw [MonoidHom.inv_apply,hx,inv_one]
  have hh (g x w) : B (twist r (observe ψ p) g x) (twist s (observe ψ⁻¹ p) g w) = B x w := by
    change B ((observe ψ p g)⁻¹.val • r g x) ((observe ψ p g)⁻¹⁻¹.val • s g w) = _
    rw [inv_inv,map_smul B,LinearMap.smul_apply,map_smul,smul_smul,Units.inv_mul,one_smul,h]
  have hk (c) (hc : c ∈ P.hyp I) (x w) : B (R c x) (S c w) = B x w := by
    rw [hB,mod_hyp K d hc,one_pow,one_mul]
  have h₀ : Ball (lattice I P 1) := lattice_ball T one_ne_zero
  have hU : LocallyBounded (⊤:Subgroup (Col I P)) := col_bounded T l
  obtain ⟨F,hf,hf'⟩ := advance (Twisted.fixed hr (observe_fixed T hψ p))
    (Twisted.fixed hs (observe_fixed T hi p)) hR hS (T.compact_gl I) hk
    (rich T d l hψ hn p ha) hh hp h₀ hU
  refine ⟨F,hf,fun c hc x w ↦ ?_⟩
  have he (g x) : R c (twist r (observe ψ p) g x) =
      twist r (observe ψ p) (linear c g) (R c x) := by
    change R c ((observe ψ p g)⁻¹.val • r g x) =
      (observe ψ p (linear c g))⁻¹.val • r (linear c g) (R c x)
    rw [map_smul,ha,observe_steady p c hc]
  have hz := sent hU h₀ hf' (e:=linear c) (linear_cont T c) (linear_cont T c⁻¹)
      (R c) (S c) _ he (hB c) x w
  rw [mod_linear K T d] at hz
  rwa [pow_succ']

#print axioms propagate

end Orbit
end BUFM.LLC
end

end


-- RHead
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

def initial (j : ι) : Set ι := {a | a < j}

abbrev Before (j : ι) := ↥(initial j)

def Head (j : ι) (g : GL ι F) : Prop :=
  ∀ a b, j ≤ a ∨ j < b → g.val a b = (1:Matrix ι ι F) a b

def frame (j : ι) (F : Type u) [Field F] : GL (Before j) F →* GL ι F :=
  (block (initial j) F).comp (MonoidHom.inl _ _)

theorem frame_val (g : GL (Before j) F) :
    frame j F g = block (initial j) F (g,1) := rfl

theorem frame_cont [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (frame j F) :=
  (block_cont (S:=initial j) (F:=F)).comp (continuous_id.prodMk continuous_const)

theorem frame_det (g : GL (Before j) F) :
    GeneralLinearGroup.det (frame j F g) = GeneralLinearGroup.det g := by
  apply Units.ext
  change (frame j F g).val.det = g.val.det
  have hh : (cut (initial j) (frame j F g).val).det = (frame j F g).val.det :=
    Matrix.det_submatrix_equiv_self _ _
  rw [← hh,frame_val,cut_block,Matrix.det_fromBlocks_zero₂₁,Units.val_one,
    Matrix.det_one,mul_one]

theorem frame_mod [CharZero K] (d : P.Valuation) (g : GL (Before j) P.F) :
    modulus K d (frame j P.F g) = modulus K d g := by
  simp only [modulus,MonoidHom.coe_mk,OneHom.coe_mk,height,MonoidHom.comp_apply,frame_det]

theorem frame_head (g : GL (Before j) F) : Head j (frame j F g) := by
  rw [frame_val]
  refine split_index (S:=initial j) ?_ ?_
  · intro a
    refine split_index (S:=initial j) ?_ ?_
    · intro b h
      exact False.elim (h.elim (not_le.mpr a.prop) (not_lt.mpr (le_of_lt b.prop)))
    intro b _
    rw [valLR,Matrix.one_apply_ne (show a.val ≠ b.val from fun h ↦ b.prop (h ▸ a.prop))]
  intro a
  refine split_index (S:=initial j) ?_ ?_
  · intro b _
    rw [valRL,Matrix.one_apply_ne (show a.val ≠ b.val from fun h ↦ a.prop (h.symm ▸ b.prop))]
  intro b _
  simp only [valRR,Units.val_one,Matrix.one_apply,Subtype.ext_iff]

theorem next_frame (hp : p ⋖ j) {g : GL ι P.F} (hg : Head p g) :
    ∃ h : GL (Before j) P.F, Steady (⟨p,hp.lt⟩ : Before j) h ∧ g = frame j P.F h := by
  let m := g.val.submatrix (Subtype.val : Before j → ι) (Subtype.val : Before j → ι)
  have hh : cut (initial j) g.val = Matrix.fromBlocks m 0 0 1 := by
    apply Matrix.ext
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr b =>
        have hb : j ≤ b.val := le_of_not_gt b.prop
        exact (hg _ _ (.inr (hp.lt.trans_le hb))).trans
          (Matrix.one_apply_ne ((show a.val < j from a.prop).trans_le hb).ne)
    | inr a =>
      have ha : j ≤ a.val := le_of_not_gt a.prop
      cases b with
      | inl b =>
        exact (hg _ _ (.inl (hp.lt.le.trans ha))).trans
          (Matrix.one_apply_ne ((show b.val < j from b.prop).trans_le ha).ne')
      | inr b =>
        change g.val a b = (1:Matrix _ _ P.F) a b
        simp only [hg _ _ (.inl (hp.lt.le.trans ha)),Matrix.one_apply,Matrix.one_apply,Subtype.ext_iff]
  have hn : m.det ≠ 0 := by
    have he := congrArg Matrix.det hh
    rw [cut,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one] at he
    rw [← he]
    exact (GeneralLinearGroup.det g).ne_zero
  let h := GeneralLinearGroup.mkOfDetNeZero m hn
  refine ⟨h,fun a ↦ ?_,Units.ext (cut_inj (S:=initial j) ?_)⟩
  · change g.val p a = _
    simp only [hg _ _ (.inl le_rfl),Matrix.one_apply,Matrix.one_apply,Subtype.ext_iff]
  rw [frame_val,cut_block,hh]
  rfl

end Orbit
end BUFM.LLC
end

end


-- RWing
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

variable {x y : Col (Before j) P}

def strip (x : Col (Before j) P) : Matrix ι ι P.F :=
  Matrix.of fun a b ↦ if h : a < j then if b=j then x.toAdd ⟨a,h⟩ else 0 else 0

theorem strip_out (h : j ≤ a ∨ b ≠ j) : strip x a b = 0 := by
  simp only [strip,Matrix.of_apply]
  split
  · rename_i ht
    rw [if_neg (h.resolve_left (not_le.mpr ht))]
  rfl

theorem strip_zero (x y : Col (Before j) P) : strip x * strip y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases h : z=j
  · rw [strip_out (x:=y) (.inl h.ge),mul_zero]
  rw [strip_out (x:=x) (.inr h),zero_mul]

theorem shed (x y : Col (Before j) P) :
    (1+strip x)*(1+strip y) = 1+strip (x*y) := by
  have he : strip (x*y) = strip x + strip y := by
    ext a b
    by_cases h : a < j <;> by_cases h' : b=j <;> simp [strip,h,h']
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,strip_zero,add_zero,he]
  abel

theorem strip_one : strip (1 : Col (Before j) P) = 0 := by
  ext a b
  by_cases h : a < j <;> simp [strip,h]

def wing (j : ι) (P : Panel.Place.{u}) : Col (Before j) P →* GL ι P.F where
  toFun x := ⟨1+strip x, 1+strip x⁻¹, by rw [shed,mul_inv_cancel,strip_one,add_zero],
      by rw [shed,inv_mul_cancel,strip_one,add_zero]⟩
  map_one' := Units.ext (by change 1+strip (1:Col (Before j) P) = 1; rw [strip_one,add_zero])
  map_mul' x y := Units.ext (shed x y).symm

theorem wing_val (a b : ι) :
    (wing j P x).val a b = (1:Matrix ι ι P.F) a b + strip x a b := rfl

theorem wing_head (x : Col (Before j) P) : Head j (wing j P x) := by
  intro a b h
  rw [wing_val,strip_out (h.imp_right LT.lt.ne'),add_zero]

theorem wing_cont (T : PanelTopology P) :
    letI := T.top
    Continuous (wing j P) := by
  letI := T.top
  letI := T.ring
  have h : Continuous (Units.val ∘ wing j P) := by
    apply continuous_matrix
    intro a b
    simp only [Function.comp_apply,wing_val]
    apply continuous_const.add
    by_cases he : a < j
    · by_cases hb : b = j
      · simp only [strip,Matrix.of_apply,dif_pos he,if_pos hb]
        exact (continuous_apply _).comp continuous_toAdd
      simp only [strip,Matrix.of_apply,dif_pos he,if_neg hb]
      exact continuous_const
    simp only [strip,Matrix.of_apply,dif_neg he]
    exact continuous_const
  exact Units.continuous_iff.mpr ⟨h,by simpa [Function.comp_def] using h.comp continuous_inv⟩

end Orbit
end BUFM.LLC
end

end


-- RVector
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

variable {x y : Col (Before j) P}

def stripRight (x : Col (Before j) P) : Matrix (Before j) ↥(initial j)ᶜ P.F :=
  Matrix.of fun a b ↦ if b.val=j then x.toAdd a else 0

theorem cut_wing (x : Col (Before j) P) :
    cut (initial j) (wing j P x).val = Matrix.fromBlocks 1 (stripRight x) 0 1 := by
  have h₀ : cut (initial j) (strip x) = Matrix.fromBlocks 0 (stripRight x) 0 0 := by
    apply Matrix.ext
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact strip_out (.inr (show b.val < j from b.prop).ne)
      | inr b =>
        change strip x a b = _
        simp [strip,show a.val < j from a.prop,stripRight]
    | inr a =>
      have ha : j ≤ a.val := le_of_not_gt a.prop
      cases b <;> exact strip_out (.inl ha)
  change cut _ (1+strip x) = _
  have he (a b : Matrix ι ι P.F) :
      cut (initial j) (a+b) = cut (initial j) a + cut (initial j) b := rfl
  rw [he,cut_one,h₀,← Matrix.fromBlocks_one,Matrix.fromBlocks_add]
  simp

theorem wing_mod [CharZero K] (d : P.Valuation) (x : Col (Before j) P) :
    modulus K d (wing j P x) = 1 := by
  have hh : GeneralLinearGroup.det (wing j P x) = 1 := by
    apply Units.ext
    change (wing j P x).val.det = 1
    have he := congrArg Matrix.det (cut_wing x)
    simpa only [cut,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,one_mul] using he
  simp [modulus,height,hh]

theorem frame_wing (h : GL (Before j) P.F) (x : Col (Before j) P) :
    frame j P.F h * wing j P x = wing j P (linear h x) * frame j P.F h := by
  have he : h.val * stripRight x = stripRight (linear h x) := by
    ext a b
    by_cases hb : b.val=j
    · simp only [Matrix.mul_apply,stripRight,Matrix.of_apply,if_pos hb]
      rfl
    simp [Matrix.mul_apply,stripRight,hb]
  apply Units.ext
  apply cut_inj (S:=initial j)
  simp only [Units.val_mul,cut_mul,frame_val,cut_block,Units.val_one,cut_wing,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.mul_one,Matrix.one_mul,he]

theorem covariant {V : Type u} [AddCommGroup V] [Module K V] (r : GL ι P.F →* End K V) :
    Covariant (r.comp (wing j P)) (r.comp (frame j P.F)) := by
  intro h x v
  simp only [MonoidHom.comp_apply,← End.mul_apply,← map_mul,frame_wing]

end Orbit
end BUFM.LLC
end

end


-- RGradient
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Root Twisted
variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : GL ι P.F →* End K V} {s : GL ι P.F →* End K W}
    {ψ : Multiplicative P.F →* Kˣ} {f : Dual K V}

theorem pivot_weight (hp : p ⋖ j) (ha : a < j) :
    Root.weight F a j = if a=p then 1 else 0 := by
  by_cases h : a=p
  · subst a
    exact (if_pos hp).trans (if_pos rfl).symm
  have h' : a < p := lt_of_le_of_ne (le_of_not_gt (fun h ↦ hp.2 h ha)) h
  rw [weight_skip h' hp.lt,if_neg h]

theorem axis (ha : a < j) (t : P.F) :
    wing j P (ofAdd (fun k : Before j ↦ if a=k.val then t else 0)) = X ha.ne t := by
  apply Units.ext
  ext u v
  rw [wing_val]
  change _ + _ = transvection a j t u v
  by_cases hu : u < j
  · by_cases hv : j=v
    · subst v; simp [strip,transvection,stdBasisMatrix,hu]
    simp [strip,transvection,stdBasisMatrix,hu,hv,Ne.symm hv]
  have hh : a ≠ u := fun h ↦ hu (h ▸ ha)
  simp [strip,transvection,stdBasisMatrix,hu,hh]

theorem wing_eigen (hp : p ⋖ j) :
    rel (r.comp (wing j P)) (observe ψ (⟨p,hp.lt⟩ : Before j)) ≤ LinearMap.ker f ↔
      ∀ a, a < j → Root.One r ψ f a j (Root.weight P.F a j) := by
  rw [Twisted.dual_iff]
  constructor
  · intro h a ha e t x
    have hh := h (ofAdd (fun k : Before j ↦ if a=k.val then t else 0)) x
    rw [MonoidHom.comp_apply,axis ha] at hh
    rw [pivot_weight hp ha,ite_mul,one_mul,zero_mul]
    exact hh
  intro h x v
  let z (a b : ι) : P.F := if b=j then if a=p then 1 else 0 else 0
  have hz (a : ι) : z a a = 0 := by
    by_cases ha : a=j
    · subst a; simp [z,hp.lt.ne']
    simp [z,ha]
  have he : form z (wing j P x).val = x.toAdd ⟨p,hp.lt⟩ := by
    simp only [form,z,ite_mul,zero_mul,one_mul]
    simp [wing_val,strip,hp.lt,hp.lt.ne]
  have hh : ∀ a b, (a,b) ∈ positions (wing j P x) →
      a < b ∧ Root.One r ψ f a b (z a b) := by
    intro a b hab
    have ht : ¬(j ≤ a ∨ b ≠ j) := by
      intro ht
      exact mem_pos.mp hab (by rw [wing_val,strip_out ht,add_zero])
    push_neg at ht
    obtain ⟨ha,rfl⟩ := ht
    exact ⟨ha,by simpa only [z,if_pos rfl,pivot_weight hp ha] using h a ha⟩
  have hv := generated hz hh v
  rw [he] at hv
  exact hv

theorem tail_step (hp : p ⋖ j) :
    tails r ψ p = tails r ψ j ⊔
      rel (r.comp (wing j P)) (observe ψ (⟨p,hp.lt⟩ : Before j)) := by
  apply equal_dual
  intro f
  rw [sup_le_iff,tails_dual,tails_dual,wing_eigen hp]
  refine ⟨fun h ↦ ⟨fun a b hb ↦ h a b (hp.lt.trans hb),fun a ↦ h a j hp.lt⟩,?_⟩
  rintro ⟨h,h'⟩ a b hb ha
  rcases (le_of_not_gt (fun e ↦ hp.2 hb e) : j ≤ b).eq_or_lt with rfl|he
  · exact h' a ha
  exact h _ _ he ha

end Orbit
end BUFM.LLC
end

end


-- RSuccessor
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Root Twisted
variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : GL ι P.F →* End K V} {s : GL ι P.F →* End K W}
    {ψ : Multiplicative P.F →* Kˣ} {f : Dual K V}

variable [CharZero K] {B : V →ₗ[K] W →ₗ[K] K}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
  (hr : letI := T.top; letI := T.ring; LocallyFixed r)
  (hs : letI := T.top; letI := T.ring; LocallyFixed s)

def above (j : ι) : ℕ := (Finset.univ.filter (j < ·)).card

theorem above_succ (hp : p ⋖ j) : above p = above j + 1 := by
  have he : Finset.univ.filter (p < ·) = insert j (Finset.univ.filter (j < ·)) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    refine ⟨fun h ↦ (le_of_not_gt (fun e ↦ hp.2 h e) : j ≤ b).eq_or_lt.imp_left Eq.symm,?_⟩
    rintro (rfl|h)
    · exact hp.lt
    exact hp.lt.trans h
  rw [above,above,he,Finset.card_insert_of_not_mem (by simp)]

def Paired (d : P.Valuation) (r : GL ι P.F →* End K V) (s : GL ι P.F →* End K W)
    (ψ : Multiplicative P.F →* Kˣ) (j : ι) (B : V →ₗ[K] W →ₗ[K] K) : Prop :=
  LeftPerfect (tails r ψ j) (tails s ψ⁻¹ j) B ∧
  ∀ g, Head j g → ∀ x w, B (r g x) (s g w) = (modulus K d g)^(above j) * B x w

include l hψ hn hr hs in
theorem descend (hp : p ⋖ j) (hB : Paired d r s ψ j B) :
    ∃ F, Paired d r s ψ p F := by
  letI := T.top
  letI := T.ring
  have hh (c : GL (Before j) P.F) (x w) :
      B (r (frame j P.F c) x) (s (frame j P.F c) w) =
        (modulus K d c)^(above j) * B x w := by
    rw [hB.2 _ (frame_head c),frame_mod]
  have hg (g : Col (Before j) P) (x w) :
      B (r (wing j P g) x) (s (wing j P g) w) = B x w := by
    rw [hB.2 _ (wing_head g),wing_mod,one_pow,one_mul]
  obtain ⟨F,hf,h⟩ := propagate T d l hψ hn (⟨p,hp.lt⟩ : Before j) (covariant r)
    (hr.pull (wing j P) (wing_cont T)) (hs.pull (wing j P) (wing_cont T))
    (hr.pull (frame j P.F) frame_cont) (hs.pull (frame j P.F) frame_cont)
    hB.1 (above j) hh hg
  refine ⟨F,?_,fun g h' x w ↦ ?_⟩
  · rwa [tail_step hp,tail_step hp]
  obtain ⟨c,hc,rfl⟩ := next_frame hp h'
  rw [frame_mod,above_succ hp]
  exact h c hc x w

theorem next_exists (h : p < i) : ∃ j, p ⋖ j := by
  let S := Finset.univ.filter (p < ·)
  have hs (a) : a ∈ S ↔ p < a := by simp [S]
  let k := S.min' ⟨i,(hs i).mpr h⟩
  exact ⟨k,(hs k).mp (Finset.min'_mem _ _),fun {_} hl hu ↦
    not_le.mpr hu (Finset.min'_le _ _ ((hs _).mpr hl))⟩

include l hψ hn hr hs in
theorem pair_all (hi : ∀ g x w, B (r g x) (s g w) = B x w)
    (hB : ∀ x ≠ 0, ∃ w, B x w ≠ 0) (j : ι) : ∃ F, Paired d r s ψ j F := by
  induction j using WellFounded.induction (measure (above (ι:=ι))).wf with
  | h j ih =>
    by_cases h : ∀ b, b ≤ j
    · have h₀ : above j = 0 := by
        simp only [above,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
        exact fun b _ ↦ not_lt.mpr (h b)
      refine ⟨B,?_,fun g _ x w ↦ by rw [h₀,pow_zero,one_mul,hi]⟩
      rw [tails_at_top h,tails_at_top h]
      refine ⟨?_,?_,hB⟩
      · rintro x (rfl : x=0) w; simp
      rintro w (rfl : w=0) x; simp
    push_neg at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨a,ha⟩ := next_exists hk
    obtain ⟨F,hf⟩ := ih a (show above a < above j by rw [above_succ ha]; exact Nat.lt_succ_self _)
    exact descend T d l hψ hn hr hs ha hf

#print axioms pair_all

end Orbit
end BUFM.LLC
end

end


-- RHighest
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Root Twisted
variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : GL ι P.F →* End K V} {s : GL ι P.F →* End K W}
    {ψ : Multiplicative P.F →* Kˣ} {f : Dual K V}

variable [CharZero K] {B : V →ₗ[K] W →ₗ[K] K}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
  (hr : letI := T.top; letI := T.ring; LocallyFixed r)
  (hs : letI := T.top; letI := T.ring; LocallyFixed s)

theorem mirror_radical [IsAlgClosed K] (hF : Paired d r s ψ j B)
    (hl : Delta r (radical (initial j) P.F) ≤ tails r ψ j) (x : V) :
    Delta s (radical (initial j) P.F) ≤ LinearMap.ker (B x) := by
  have hh : High s ψ⁻¹ (B x) j := tails_dual.mp (fun w hw ↦ hF.1.right _ hw x)
  refine zero_radical (ψ:=ψ⁻¹) (j:=j) (fun a b ha hb ↦ ?_)
  rcases hb.eq_or_lt with rfl|hb
  · intro e t w
    rw [zero_mul,ofAdd_zero,map_one,Units.val_one,one_mul]
    let g := X e t
    have he : Head j g := by
      rw [show g = X e t from rfl,← axis ha]
      exact wing_head _
    have hm : modulus K d g = 1 := by
      rw [show g = X e t from rfl,← axis ha]
      exact wing_mod _ _
    have hu : g ∈ radical (initial j) P.F := by
      apply radical_iff.mpr
      intro i k h
      change transvection a j t i k = _
      have hn' : ¬(a=i ∧ j=k) := by
        rintro ⟨rfl,rfl⟩
        exact h.elim (fun h ↦ h ha) (lt_irrefl _)
      rw [transvection,Matrix.add_apply,StdBasisMatrix.apply_of_ne _ _ _ _ _ hn',add_zero]
    have hz := hF.1.left _ (hl (diff r hu x)) (s g w)
    rw [map_sub,LinearMap.sub_apply,hF.2 _ he,hm,one_pow,one_mul,sub_eq_zero] at hz
    exact hz.symm
  have h := hh a b hb (ha.trans hb)
  rwa [weight_skip ha hb] at h

include hψ hn hr hs l in
theorem highest [IsAlgClosed K] (hj : Last r ψ j)
    (hi : ∀ g x w, B (r g x) (s g w) = B x w)
    (hB : ∀ x ≠ 0, ∃ w, B x w ≠ 0) :
    ∃ F : V →ₗ[K] W →ₗ[K] K, F ≠ 0 ∧
      (∀ w, Delta r (radical (initial j) P.F) ≤ LinearMap.ker (F.flip w)) ∧
      (∀ x, Delta s (radical (initial j) P.F) ≤ LinearMap.ker (F x)) ∧
      (∀ g : GL (Before j) P.F, ∀ x w, F (r (frame j P.F g) x) (s (frame j P.F g) w) =
        (modulus K d g)^(above j) * F x w) := by
  obtain ⟨F,hF⟩ := pair_all T d l hψ hn hr hs hi hB j
  have hl := tails_radical T d hψ hn hr hj
  refine ⟨F,?_,fun w x hx ↦ hF.1.left _ (hl hx) w,mirror_radical d hF hl,?_⟩
  · obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (show tails r ψ j < ⊤ from lt_of_le_of_ne le_top (tails_not_top hj))
    obtain ⟨w,hw⟩ := hF.1.detects x hx
    exact fun h ↦ hw (by rw [h]; rfl)
  intro g x w
  rw [hF.2 _ (frame_head g),frame_mod]

#print axioms highest

end Orbit
end BUFM.LLC
end

end


-- XEquiv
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
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

theorem Depth.push (h : Depth r s A n) (f : W →ₗ[K] Z)
    (hi : Function.Injective f) (he : ∀ g x, f (s g x) = t g (f x)) : Depth r t A n := by
  induction h with
  | zero => exact .zero _
  | next M hm _ ih =>
    refine .next (M.push f hi he) hm (ih.mono ?_)
    intro x hx
    refine ⟨hx.1,?_⟩
    change f (M.p x) = 0
    rw [show M.p x = 0 from hx.2,map_zero]

theorem exact_target (f : W ≃ₗ[K] Z) (he : ∀ g x, f (s g x) = t g (f x)) :
    Exactly r s A n ↔ Exactly r t A n := by
  have h (g) (x) : f.symm (t g x) = s g (f.symm x) := by
    apply f.injective
    rw [he,f.apply_symm_apply,f.apply_symm_apply]
  exact ⟨fun ⟨hm,hn⟩ ↦ ⟨hm.push f.toLinearMap f.injective he,
      fun h' ↦ hn (h'.push f.symm.toLinearMap f.symm.injective h)⟩,
    fun ⟨hm,hn⟩ ↦ ⟨hm.push f.symm.toLinearMap f.symm.injective h,
      fun h' ↦ hn (h'.push f.toLinearMap f.injective he)⟩⟩

variable {H : Type u} [Group H] (q : H →* G)
theorem Depth.pull (h : Depth r s A n) : Depth (r.comp q) (s.comp q) A n := by
  induction h with
  | zero => exact .zero _
  | next M hm _ ih => exact .next (M.restrict q) hm ih

theorem Depth.back (hq : Function.Surjective q) (h : Depth (r.comp q) (s.comp q) A n) :
    Depth r s A n := by
  induction h with
  | zero => exact .zero _
  | next M hm _ ih =>
    refine .next ⟨M.A,?_,M.p,?_,M.ne,M.prop⟩ hm ih
    · intro g
      obtain ⟨a,rfl⟩ := hq g
      exact M.stable a
    intro g
    obtain ⟨a,rfl⟩ := hq g
    exact M.law a

theorem exact_pull (hq : Function.Surjective q) :
    Exactly (r.comp q) (s.comp q) A n ↔ Exactly r s A n :=
  ⟨fun ⟨h,hn⟩ ↦ ⟨h.back q hq,fun h' ↦ hn (h'.pull q)⟩,
   fun ⟨h,hn⟩ ↦ ⟨h.pull q,fun h' ↦ hn (h'.back q hq)⟩⟩

end Layers
end BUFM.LLC
end

end


-- YCompare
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

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

open Homogeneous
variable (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)

abbrev sectionAction :=
  (s i).comp ((gl m.spin P.F).toMonoidHom.comp (m.part.group P).subtype)

abbrev targetPart :=
  m.part.tensor (fun j ↦ A j.val) (fun j ↦ t j.val) (m.part.normalize P d 0) μ

abbrev barePart :=
  m.part.tensor (fun j ↦ A j.val) (fun j ↦ t j.val) 1 1

theorem generated_source :
    Generated (m.sectionAction L s) ((b.tensor L s 1 1).comp (m.inner P)) := by
  have hh : (gl m.spin P.F).toMonoidHom.comp (m.part.group P).subtype =
      (b.project P i).comp (m.inner P) := by
    apply MonoidHom.ext
    intro g
    exact (b.at_insert P i (gl m.spin P.F g.val)).symm
  unfold sectionAction
  rw [hh]
  exact tensor_generated b L s (m.inner P) i fun j hj g ↦ b.off_insert _ _ _ _ hj

theorem generated_target :
    Generated (m.barePart A t) ((c.tensor A t 1 1).comp (m.mid P)) := by
  refine insert_generated (A:=fun j ↦ (A j).space) (fun j ↦ φ j = i) _ _
    (fun j g ↦ t j (c.project P j (m.mid P g))) ?_ ?_ ?_
  · intro j hj g
    dsimp only
    rw [m.mid_off _ _ hj,map_one]
  · intro g
    simp only [barePart,Blocks.tensor,MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.one_apply,
      Units.val_one,one_smul,m.mid_at]
  intro g
  simp only [MonoidHom.comp_apply,Blocks.tensor,MonoidHom.coe_mk,OneHom.coe_mk,
    MonoidHom.one_apply,Units.val_one,one_smul]

theorem generated_normal :
    Generated (m.targetPart d μ A t)
      (weighted (normChar m.part μ P d 0) ((c.tensor A t 1 1).comp (m.mid P))) := by
  intro B hB
  apply m.generated_target A t
  intro f hf
  apply hB
  intro g x
  rw [targetPart,tensor_bare,LinearMap.smul_apply,map_smul]
  exact congrArg (_ • ·) (hf g x)

end Frame
end Shuffle
end BUFM.LLC
end

end


-- YAnalyze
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

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

open Homogeneous
variable (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)

variable [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
    (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K))
    (h : ∀ v, b.tag (σ v) = φ (c.tag v))
include l hμ h

theorem factor_member (hs : Factors.Simple (m.targetPart d μ A t))
    (M : Member (weighted (ratio b c σ K T)
      ((b.tensor L s (b.normalize P d 0) μ).comp (twistCross b c σ P)))
      ((c.tensor A t (c.normalize P d 0) μ).comp (overlap b c σ P).subtype)) :
    Nonempty (Member (m.sectionAction L s) (m.targetPart d μ A t)) := by
  let χ := (ratio b c σ K T).comp (m.factor P) * (normChar b μ P d 0).comp (m.inner P)
  let q := weighted (normChar m.part μ P d 0) ((c.tensor A t 1 1).comp (m.mid P))
  have hn (g) : χ g ≠ 0 := Units.ne_zero (χ.toHomUnits g)
  obtain ⟨N⟩ := (M.restrict (m.factor P)).untwist
    (r':=(b.tensor L s 1 1).comp (m.inner P)) (s':=q) χ hn (by
      intro g
      change ratio b c σ K T (m.factor P g) •
        b.tensor L s (b.normalize P d 0) μ (twistCross b c σ P (m.factor P g)) = _
      rw [m.factor_inner,tensor_bare,← MulAction.mul_smul]
      rfl) (by
      intro g
      change c.tensor A t (c.normalize P d 0) μ (m.mid P g) =
        χ g • ((μ (m.part.normalize P d 0 g)).val • c.tensor A t 1 1 (m.mid P g))
      have he : χ g * (μ (m.part.normalize P d 0 g)).val =
          (μ (c.normalize P d 0 (m.mid P g))).val :=
        DFunLike.congr_fun (m.norm_eq d μ T l hμ h) g
      rw [tensor_bare,← MulAction.mul_smul,he])
  obtain ⟨Q⟩ := take_source N (m.generated_source L s)
  exact take_target Q hs (m.generated_normal d μ A t)

end Frame
end Shuffle
end BUFM.LLC
end

end


-- YRead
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

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

theorem clipping_cover (h : ∀ x, b.tag (σ x) = φ (c.tag x))
    (g : c.group P) : ∃ y ∈ overlap b c σ P, ∃ u ∈ radicalIn c P, g = y*u := by
  let y := clipping c P g
  refine ⟨y,?_,y⁻¹*g,?_,(mul_inv_cancel_left _ _).symm⟩
  · change Cells.weyl σ * (clipping c P g).val * (Cells.weyl σ)⁻¹ ∈ b.group P
    intro x z h'
    obtain ⟨x,rfl⟩ := σ.surjective x
    obtain ⟨z,rfl⟩ := σ.surjective z
    have he : c.tag x ≠ c.tag z := by
      intro he
      rw [h,h,he] at h'
      exact lt_irrefl _ h'
    rw [Cells.weyl_conjugate,clipping_val,if_neg he]
  apply (c.mem_unipotentPart (P:=P) _).mpr
  refine ⟨(y⁻¹*g).prop,fun j ↦ ?_⟩
  change c.project P j (y⁻¹*g) = 1
  rw [map_mul,map_inv,show c.project P j y = _ from clipping_corner c g j,inv_mul_cancel]

variable (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)
    [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
    (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K))
    (e : K ≃+* ℂ)

include l hμ e in
theorem inspect [∀ j, Nonempty (E j)] [∀ i, Nonempty (D i)]
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (ht : letI := T.top; letI := T.ring; ∀ j, LocallyFixed (t j))
    (hu : ∀ j, Factors.Cuspidal P (t j)) :
    letI := T.top
    letI := T.ring
    let q := b.tensor L s (b.normalize P d 0) μ
    let v := c.tensor A t (c.normalize P d 0) μ
    Member (translate (q.comp (twistCross b c σ P))) v
      (fun x ↦ Bounded (overlap b c σ P) x.val) →
    ∃ φ : J → I, Function.Surjective φ ∧ (∀ v, b.tag (σ v) = φ (c.tag v)) ∧
    ∀ i, ∃ m : Frame b c σ φ i, Factors.Simple (m.targetPart d μ A t) →
      Nonempty (Member ((s i).comp (m.part.group P).subtype) (m.targetPart d μ A t)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := normal_unipotent (P:=P) c
  intro q v M
  have hv : LocallyFixed v := tensor_fixed c A t d 0 μ T ht
  have hr : ∀ x ∈ radicalIn b P, q x = 1 :=
    fun g hg ↦ tensor_on_radical b L s d 0 μ ⟨g.val,hg⟩
  have hv' : ∀ x ∈ radicalIn c P, v x = 1 :=
    fun g hg ↦ tensor_on_radical c A t d 0 μ ⟨g.val,hg⟩
  have hd : ∀ j : J, ∀ S : Set (E j), ProperSet S →
      Delta (v.comp (c.insert P j)) (radical S P.F) = ⊤ := by
    intro j S hS
    rw [delta_comp]
    exact split_blocks c A t d 0 μ _ hS (hu j) (fun x hx ↦ ⟨x,hx,rfl⟩)
  have ha := aligned_second b d c σ e T l hv hv' hd hr M
  obtain ⟨φ,hφ,h⟩ := induces c b σ ha
  obtain ⟨N⟩ := broad_transport
    (move_fixed _ _ (tensor_fixed b L s d 0 μ T hs))
    (cross_closed (block_closed T b) _ _)
    (inside_bound (unipotent_bounded c T l) (c.contained P))
    (integral_chunk c T) (clippingProj b c σ P) (clipping_cover b c σ φ h) hv' M
  refine ⟨φ,hφ,h,fun i ↦ ?_⟩
  obtain ⟨m⟩ := framed b c σ φ i h
  refine ⟨m,fun ht' ↦ ?_⟩
  obtain ⟨Y⟩ := m.factor_member L s d μ A t T l hμ h ht' N
  let w : GL (D i) P.F := Cells.weyl m.spin
  have he (g : m.part.group P) :
      w⁻¹ * gl m.spin P.F g.val = g.val * w⁻¹ := by
    have hm : gl m.spin P.F g.val = w*g.val*w⁻¹ := by
      apply Units.ext
      ext x y
      obtain ⟨x,rfl⟩ := m.spin.surjective x
      obtain ⟨y,rfl⟩ := m.spin.surjective y
      rw [PositiveBG.ChangeBasis.entry,m.spin.symm_apply_apply,m.spin.symm_apply_apply,
        Cells.weyl_conjugate]
    rw [hm]
    group
  refine ⟨Y.pass (s i w⁻¹) ?_ (fun _ _ ↦ trivial) ?_⟩
  · intro g x _
    change s i w⁻¹ (s i (gl m.spin P.F g.val) x) = s i g.val (s i w⁻¹ x)
    rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,he]
  intro x hx hz
  have hh := congrArg (s i w) hz
  rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,map_zero] at hh
  rw [hh,map_zero]

end Shuffle
end BUFM.LLC
end

end
