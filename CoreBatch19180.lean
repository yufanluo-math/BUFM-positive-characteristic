import CoreBatch18210
import CoreBatch10663
import CoreBatch10684
import CoreBatch18213
import TCoordinates


-- CFTranslate
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

def Twisted (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D)
    (l : L →ₐ[K] D) (t : D) (H : Subring D) (G : Set (D →+* D)) : Prop :=
  ∀ g∈G, ∃ (m : Motion δ φ i l t H g) (c : k), c ≠ 0 ∧ m.u t = i (algebraMap k R c) * t

theorem lattice_move {z : D ⊗[K] V} (hz : z ∈ lattice l t H f)
    (c : k) {g : D →+* D} (m : Motion δ φ i l t H g)
    (h : Compatible δ φ σ) :
    i (algebraMap k R c) • move m.u z ∈ lattice l t H f := by
  rw [←h.ground,i.commutes,IsScalarTower.algebraMap_smul D]
  exact Submodule.smul_mem _ _ (move_filter m.u m.fixes m.step hz)

theorem transformed {g : D →+* D} (m : Motion δ φ i l t H g)
    {c : k} (hc : c≠0) (ht : m.u t = i (algebraMap k R c) * t)
    (r : ℕ) (v : V) :
    i (algebraMap k R (c^r)) • move m.u ((t^r)⁻¹ ⊗ₜ[K] v) = (t^r)⁻¹ ⊗ₜ[K] v := by
  have hn : (i (algebraMap k R c))^r ≠ 0 :=
    pow_ne_zero r ((isUnit_iff_ne_zero.mpr hc).map (i.toRingHom.comp (algebraMap k R))).ne_zero
  rw [map_pow,map_pow,move_pure,map_inv₀,map_pow,ht,mul_pow,smul_tmul',smul_eq_mul,
    mul_inv,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem difference {g : D →+* D} (m : Motion δ φ i l t H g)
    {c : k} (hc : c≠0) (ht : m.u t = i (algebraMap k R c) * t)
    {x : R ⊗[K] V} (hf : frob h ψ x=x) (hn : mono h A x=0) {r : ℕ} {v : V}
    (hx : FilteredDescent.push i x - (t^r)⁻¹ ⊗ₜ[K] v ∈ lattice l t H f) :
    algebraMap k R (c^r) • move m.τ x - x ∈ space h ψ A i l (steps t H) f := by
  refine ⟨?_,?_,(filtered_iff _).mpr ?_⟩
  · rw [map_sub,show frob h ψ (algebraMap k R (c^r) • move m.τ x) =
       algebraMap k R (c^r) • frob h ψ (move m.τ x) from frob_scalar h ψ (c^r) _,
       move_frob h ψ m.τ m.frobenius,hf]
  · rw [map_sub,show mono h A (algebraMap k R (c^r) • move m.τ x) =
       algebraMap k R (c^r) • mono h A (move m.τ x) from mono_scalar h A (c^r) _,
       move_mono h A m.τ m.nil,hn,map_zero,smul_zero,sub_self]
  have hv := (lattice l t H f).sub_mem (lattice_move hx (c^r) m h) hx
  rw [map_sub,smul_sub,transformed m hc ht,sub_sub_sub_cancel_right] at hv
  rw [show ∀ a b, Trivialization.push i (a-b) = Trivialization.push i a - Trivialization.push i b from fun a b ↦ map_sub (FilteredDescent.push i (V:=V)) a b,Canonical.push_smul,move_push m.τ m.u m.lift]
  exact hv


end BUFM.Periods.FilteredDescent
end

end


-- CFReadout
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.DivisionTower
variable {G : Set (D →+* D)} {w : R}

theorem eval_fixed (hg : Twisted δ φ i l t H G)
    {q : V →ₗ[K] K} (hs : ∀ x ∈ space h ψ A i l (steps t H) f, evaluate R q x = 0)
    {x : R ⊗[K] V} (hf : frob h ψ x=x) (hn : mono h A x=0) {r : ℕ} {v : V}
    (hx : FilteredDescent.push i x - (t^r)⁻¹ ⊗ₜ[K] v ∈ lattice l t H f) :
    ∀ g∈G, g (t^r * i (evaluate R q x)) = t^r * i (evaluate R q x) := by
  intro g gh
  obtain ⟨m,c,hc,hc'⟩ := hg g gh
  have he := hs _ (difference m hc hc' hf hn hx)
  rw [map_sub,sub_eq_zero,eval_scalar,eval_auto] at he
  have he' : m.u (t^r * i (evaluate R q x)) = t^r * i (evaluate R q x) := by
    rw [map_mul,map_pow,hc',mul_pow,←m.lift,mul_comm _ (t^r),mul_assoc,
      ←map_pow,←map_pow,←map_mul,he]
  exact (congrArg g he'.symm).trans (m.inverse _)

theorem eval_exact (hg : Twisted δ φ i l t H G)
    (hi : Function.Injective i) (ht : t≠0) (hp : t∈H) (hu : ¬Clean H t)
    (hw : i w = t) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Antitone f) {r : ℕ} (hr : f (r:ℤ) = ⊥)
    {x : R ⊗[K] V} (hx₁ : frob h ψ x=x) (hx₂ : mono h A x=0) {v : V}
    (hx : FilteredDescent.push i x - (t^r)⁻¹ ⊗ₜ[K] v ∈ lattice l t H f)
    (q : V →ₗ[K] K) (hs : ∀ x ∈ space h ψ A i l (steps t H) f, evaluate R q x = 0) :
    w^r * evaluate R q x = algebraMap K R (q v) := by
  have he (q : V →ₗ[K] K) : i (w^r * evaluate R q x) = t^r * i (evaluate R q x) := by
    rw [map_mul,map_pow,hw]
  obtain ⟨c,hc⟩ := hrat _ (w^r * evaluate R q x) 1 (by rw [map_one];exact one_ne_zero)
    (by rw [map_one,mul_one];exact (he q).symm) (eval_fixed hg hs hx₁ hx₂ hx)
  change i (algebraMap K R c) = t^r * i (evaluate R q x) at hc
  obtain ⟨u,h₀,h₁⟩ := eval_depth q hl hf ht hp hr hx
  rw [←hc,i.commutes] at h₁
  have hk (a : K) : algebraMap K D a ∈ H := by rw [←l.commutes];exact hl _
  have h := residue_unique hk hp hu h₀ h₁
  apply hi
  rw [he,←hc,h]


end BUFM.Periods.FilteredDescent
end

end


-- CFSubspace
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V Y : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] {f : V →ₗ[K] Y}
    {U : Submodule K V} {W : Submodule K Y}
open TensorProduct

open BUFM.Periods.Weil.RationalDescent.Trivialization
variable [FiniteDimensional K V] [FiniteDimensional K Y]
    {σ : K ≃+* K} {v : K → ℚ} {ψ : V →ₛₗ[σ.toRingHom] V} {η : Y →ₛₗ[σ.toRingHom] Y}

def subSemilinear (ψ : V →ₛₗ[σ.toRingHom] V) (U : Submodule K V)
    (h : preserved ψ U) : U →ₛₗ[σ.toRingHom] U :=
  (ψ.domRestrict U).codRestrict U (fun x ↦ h _ x.property)

theorem subSemilinear.inj (hψ : Function.Injective ψ)
    (h : preserved ψ U) : Function.Injective (subSemilinear ψ U h) :=
  fun _ _ e ↦ Subtype.ext (hψ (congrArg Subtype.val e))

theorem preserves_image {ψ : V → V} {η : Y → Y} (e : ∀ x, f (ψ x) = η (f x))
    (h : preserved ψ U) : preserved η (U.map f) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h _ hx,e x⟩

theorem preserves_preimage {ψ : V → V} {η : Y → Y} (e : ∀ x, f (ψ x) = η (f x))
    (h : preserved η W) : preserved ψ (W.comap f) := by
  intro y hy
  rw [Submodule.mem_comap,e]
  exact h _ hy

theorem newton_image (hv : InvariantOrder v σ) (hη : Function.Injective η)
    (hi : Function.Injective f) (e : ∀ x, f (ψ x) = η (f x)) (h : preserved ψ U) :
    BUFM.Periods.Weil.RationalDescent.Trivialization.newton v η (U.map f) (preserves_image e h) =
      BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ U h := by
  let b := finBasis K U
  let c := finBasis K (U.map f)
  let a := Submodule.equivMapOfInjective f hi U
  let η' := subSemilinear η (U.map f) (preserves_image e h)
  let ψ' := subSemilinear ψ U h
  have he (x) : η' (a x) = a (ψ' x) := Subtype.ext (e _).symm
  have hη' : Function.Injective η' := subSemilinear.inj hη _
  change v (c.det (η' ∘ c)) = v (b.det (ψ' ∘ b))
  rw [order_basis hv c (b.map a) hη',Basis.det_map]
  congr 2
  ext1 j
  simp only [Function.comp_apply,Basis.map_apply,he,LinearEquiv.symm_apply_apply]

theorem newton_preimage (hv : InvariantOrder v σ) (hψ : Function.Injective ψ)
    (hs : Function.Surjective f) (e : ∀ x, f (ψ x) = η (f x)) (h : preserved η W)
    (h₀ : preserved ψ (LinearMap.ker f)) :
    BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ (W.comap f) (preserves_preimage e h) =
      BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ (LinearMap.ker f) h₀ + BUFM.Periods.Weil.RationalDescent.Trivialization.newton v η W h := by
  let T := W.comap f
  have hT : LinearMap.ker f ≤ T := by
    intro x hx
    rw [show T = W.comap f from rfl,Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  let j := Submodule.inclusion hT
  let q := (f.domRestrict T).codRestrict W (fun x ↦ x.property)
  have hq : Function.Surjective q := by
    intro w
    obtain ⟨x,he⟩ := hs w.val
    exact ⟨⟨x,Submodule.mem_comap.mpr (he.symm ▸ w.property)⟩,Subtype.ext he⟩
  have he (x) : q x = 0 ↔ ∃ u, j u=x :=
    ⟨fun hx ↦ ⟨⟨x.val,congrArg Subtype.val hx⟩,rfl⟩,by
      rintro ⟨u,rfl⟩; exact Subtype.ext u.property⟩
  exact order_exact hv (finBasis K _) (finBasis K _) (finBasis K _)
    (Submodule.inclusion_injective hT) hq he (α:=subSemilinear ψ _ h₀)
    (β:=subSemilinear η W h) (subSemilinear.inj hψ (preserves_preimage e h))
    (fun _ ↦ rfl) (fun x ↦ Subtype.ext (e x.val))


end BUFM.Periods.FilteredDescent
end

end


-- CFObject
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V Y : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] {f : V →ₗ[K] Y}
    {U : Submodule K V} {W : Submodule K Y}
open TensorProduct

open BUFM.Periods.Weil.RationalDescent.Trivialization
variable [FiniteDimensional K V] [FiniteDimensional K Y]
    {σ : K ≃+* K} {v : K → ℚ} {ψ : V →ₛₗ[σ.toRingHom] V} {η : Y →ₛₗ[σ.toRingHom] Y}

variable {A : V →ₗ[K] V} {B : Y →ₗ[K] Y} {c : K}

structure Object (ψ : V →ₛₗ[σ.toRingHom] V) (A : V →ₗ[K] V) (c : K) : Prop where
  bij : Function.Bijective ψ
  rel : ∀ x, A (ψ x) = c • ψ (A x)
  nil : IsNilpotent (A : Module.End K V)

theorem semilinear_surj (hi : Function.Injective ψ) : Function.Surjective ψ := by
  let b := finBasis K V
  have hs := ((is_basis_iff_det b).mpr (isUnit_iff_ne_zero.mpr (semilin_ne b hi))).2
  letI : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←hs]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)

theorem nil_commuting (h : ∀ x, f (A x) = B (f x)) (x : V) (n : ℕ) :
    f ((A^n) x) = (B^n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

theorem Object.sub (o : Object ψ A c) (h : preserved ψ U) (h' : preserved A U) :
    Object (subSemilinear ψ U h) (A.restrict h') c := by
  have hi := subSemilinear.inj o.bij.1 h
  refine ⟨⟨hi,semilinear_surj hi⟩,fun x ↦ Subtype.ext (o.rel x.val),?_⟩
  obtain ⟨n,hn⟩ := o.nil
  refine ⟨n,LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have hh := nil_commuting (A:=A.restrict h') (B:=A) (f:=U.subtype) (fun _ ↦ rfl) x n
  rw [hn] at hh
  exact hh

def quoSemilinear (ψ : V →ₛₗ[σ.toRingHom] V) (U : Submodule K V) (h : preserved ψ U) :=
  U.mapQ U ψ (fun _ hx ↦ h _ hx)

theorem Object.quot (o : Object ψ A c) (h : preserved ψ U) (h' : preserved A U) :
    Object (quoSemilinear ψ U h) (U.mapQ U A (show U ≤ U.comap A from h')) c := by
  let α := quoSemilinear ψ U h
  let β := U.mapQ U A (show U ≤ U.comap A from h')
  have hα (x) : U.mkQ (ψ x) = α (U.mkQ x) := rfl
  have hβ (x) : U.mkQ (A x) = β (U.mkQ x) := rfl
  have hsurj := semilinear_surj (subSemilinear.inj o.bij.1 h)
  have hi : Function.Injective α := by
    intro x y e
    obtain ⟨v,rfl⟩ := U.mkQ_surjective x
    obtain ⟨w,rfl⟩ := U.mkQ_surjective y
    have he : ψ (v-w) ∈ U := (Submodule.Quotient.mk_eq_zero U).mp
      (show U.mkQ (ψ (v-w))=0 by rw [map_sub,map_sub,hα,hα,e,sub_self])
    obtain ⟨u,hu⟩ := hsurj ⟨_,he⟩
    have hd : u.val = v-w := o.bij.1 (congrArg Subtype.val hu)
    exact sub_eq_zero.mp <| (map_sub U.mkQ _ _).symm.trans
      ((Submodule.Quotient.mk_eq_zero U).mpr (hd ▸ u.property))
  refine ⟨⟨hi,semilinear_surj hi⟩,?_,?_⟩
  · intro x
    obtain ⟨v,rfl⟩ := U.mkQ_surjective x
    exact (congrArg U.mkQ (o.rel v)).trans (map_smul U.mkQ _ _)
  obtain ⟨n,hn⟩ := o.nil
  refine ⟨n,LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := U.mkQ_surjective x
  have hh := nil_commuting hβ v n
  rw [hn,LinearMap.zero_apply,map_zero] at hh
  exact hh.symm


end BUFM.Periods.FilteredDescent
end

end


-- CFBalanced
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V Y : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] {f : V →ₗ[K] Y}
    {U : Submodule K V} {W : Submodule K Y}
open TensorProduct

open BUFM.Periods.Weil.RationalDescent.Trivialization
variable [FiniteDimensional K V] [FiniteDimensional K Y]
    {σ : K ≃+* K} {v : K → ℚ} {ψ : V →ₛₗ[σ.toRingHom] V} {η : Y →ₛₗ[σ.toRingHom] Y}

open BUFM.Periods.Weil.RationalDescent
variable {L : Type u} [Field L] [Algebra K L]
    {F : ℤ → Submodule L (L ⊗[K] V)} {G : ℤ → Submodule L (L ⊗[K] Y)}
    {A : V →ₗ[K] V} {B : Y →ₗ[K] Y}

def pull (f : V →ₗ[K] Y) (G : ℤ → Submodule L (L ⊗[K] Y)) :=
  fun n ↦ (G n).comap (f.baseChange L)

def imageFil (f : V →ₗ[K] Y) (F : ℤ → Submodule L (L ⊗[K] V)) :=
  fun n ↦ (F n).map (f.baseChange L)

theorem hodge_image (hi : Function.Injective f) (hg : Good G) (U : Submodule K V) :
    hodge (pull f G) U = hodge G (U.map f) := by
  unfold pull
  rw [hodge_degree (hg.pull (tensor_inj L hi)).decreasing,hodge_degree hg.decreasing,
    tensor_map,degree_pull (tensor_inj L hi)]

theorem hodge_preimage (hs : Function.Surjective f) (hf : Good F) (W : Submodule K Y) :
    hodge F (W.comap f) = hodge F (LinearMap.ker f) + hodge (imageFil f F) W := by
  have hker : (LinearMap.ker f).baseChange L = LinearMap.ker (f.baseChange L) := by
    have hh := tensor_comap L hs ⊥
    rwa [Submodule.comap_bot,Submodule.baseChange_bot,Submodule.comap_bot] at hh
  unfold imageFil
  rw [hodge_degree hf.decreasing,hodge_degree hf.decreasing,
    hodge_degree (hf.proj (tensor_surj L hs)).decreasing,tensor_comap L hs,hker,
    degree_proj (tensor_surj L hs) hf]

theorem balanced_pull (hv : InvariantOrder v σ) (hi : Function.Injective f)
    (hη : Function.Injective η) (e : ∀ x, f (ψ x) = η (f x)) (e' : ∀ x, f (A x) = B (f x))
    (hg : Good G) (hb : Balanced v η B G (LinearMap.range f)) :
    Balanced v ψ A (pull f G) ⊤ := by
  have hb' : Balanced v η B G (Submodule.map f ⊤) := by rw [Submodule.map_top];exact hb
  obtain ⟨_,hp,h,_⟩ := hb'
  obtain ⟨_,_,_,hh⟩ := hb
  have h₁ : preserved ψ (⊤ : Submodule K V) := fun _ _ ↦ Submodule.mem_top
  refine ⟨fun _ _ ↦ Submodule.mem_top,h₁,?_,?_⟩
  · rw [hodge_image hi hg,←newton_image hv hη hi e h₁]
    exact h
  intro U _ hψ hA
  rw [hodge_image hi hg,←newton_image hv hη hi e hψ]
  exact hh _ (by rw [←Submodule.map_top]; exact Submodule.map_mono le_top)
    _ (preserves_image e' hA)

theorem balanced_proj (hv : InvariantOrder v σ) (hs : Function.Surjective f)
    (hψ : Function.Injective ψ) (e : ∀ x, f (ψ x) = η (f x)) (e' : ∀ x, f (A x) = B (f x))
    (hf : Good F) (hb : Balanced v ψ A F ⊤)
    (hk : Balanced v ψ A F (LinearMap.ker f)) : Balanced v η B (imageFil f F) ⊤ := by
  have hb' : Balanced v ψ A F (Submodule.comap f ⊤) := by rw [Submodule.comap_top];exact hb
  obtain ⟨_,hp,h,_⟩ := hb'
  obtain ⟨_,_,_,hh⟩ := hb
  obtain ⟨_,hk,hk',_⟩ := hk
  have h₁ : preserved η (⊤ : Submodule K Y) := fun _ _ ↦ Submodule.mem_top
  refine ⟨fun _ _ ↦ Submodule.mem_top,h₁,?_,?_⟩
  · have h₂ := newton_preimage hv hψ hs e h₁ hk
    have h₃ := hodge_preimage hs hf ⊤
    rw [hk',h,h₂] at h₃
    exact (add_left_cancel h₃).symm
  intro W _ hη hB
  have h₂ := hh _ le_top (preserves_preimage e hη) (preserves_preimage e' hB)
  rw [hodge_preimage hs hf,newton_preimage hv hψ hs e hη hk,hk'] at h₂
  exact le_of_add_le_add_left h₂



end BUFM.Periods.FilteredDescent
end

end


-- CFPass
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {Y : Type u} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    {q : V →ₗ[K] Y} {η : Y →ₛₗ[σ.toRingEquiv.toRingHom] Y} {B : Y →ₗ[K] Y}
    {F : ℤ → Submodule L (L ⊗[K] Y)}

theorem base_frob (h : Compatible δ φ σ) (e : ∀ x, q (ψ x) = η (q x))
    (z : R ⊗[K] V) :
    frob h η (q.baseChange R z) = q.baseChange R (frob h ψ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => simp only [LinearMap.baseChange_tmul,frob_pure,e]

theorem base_mono (h : Compatible δ φ σ) (e : ∀ x, q (A x) = B (q x))
    (z : R ⊗[K] V) :
    mono h B (q.baseChange R z) = q.baseChange R (mono h A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => simp only [LinearMap.baseChange_tmul,mono_pure,e,map_add]

theorem base_push (i : R →ₐ[K] D) (q : V →ₗ[K] Y) (z : R ⊗[K] V) :
    FilteredDescent.push i (q.baseChange R z) = q.baseChange D (FilteredDescent.push i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => simp only [LinearMap.baseChange_tmul,FilteredDescent.push_tmul]

theorem lattice_pull (q : V →ₗ[K] Y) {z : D ⊗[K] V}
    (hz : z ∈ lattice l t H (pull q F)) :
    q.baseChange D z ∈ lattice l t H F := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,b,hb,x,hx,rfl⟩ := hz
    rw [map_smul,←base_push]
    exact Submodule.subset_span ⟨_,_,hb,_,hx,rfl⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul c x _ h =>
    rw [←IsScalarTower.algebraMap_smul D c x,map_smul,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ h

theorem lattice_image (q : V →ₗ[K] Y) {z : D ⊗[K] Y}
    (hz : z ∈ lattice l t H (imageFil q f)) :
    ∃ x∈lattice l t H f, q.baseChange D x=z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,b,hb,y,⟨x,hx,rfl⟩,rfl⟩ := hz
    exact ⟨_,Submodule.subset_span ⟨_,_,hb,_,hx,rfl⟩,by rw [map_smul,←base_push]⟩
  | zero => exact ⟨_,Submodule.zero_mem _,map_zero _⟩
  | add _ _ _ _ h k =>
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,rfl⟩ := k
    exact ⟨_,Submodule.add_mem _ hx hy,map_add _ _ _⟩
  | smul c x _ h =>
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hy,by
      rw [←IsScalarTower.algebraMap_smul D c y,map_smul,IsScalarTower.algebraMap_smul]⟩

theorem Cover.inclusion
    (hψ : preserved ψ U) (hA : preserved A U)
    (hc : Cover h (subSemilinear ψ U hψ) (A.restrict hA) i l t H (pull U.subtype f) ⊤) :
    Cover h ψ A i l t H f U := by
  intro y hy
  rw [←tensor_subtype] at hy
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨x,_,hx,hx',hz⟩ := hc z (by rw [Submodule.baseChange_top];exact Submodule.mem_top)
  refine ⟨U.subtype.baseChange R x,?_,?_,?_,?_⟩
  · rw [←tensor_subtype];exact ⟨_,rfl⟩
  · rw [base_frob (q:=U.subtype) (ψ:=subSemilinear ψ U hψ) h (fun _ ↦ rfl),hx]
  · rw [base_mono (q:=U.subtype) (A:=A.restrict hA) h (fun _ ↦ rfl),hx',map_zero]
  rw [base_push,←map_sub]
  exact lattice_pull _ hz


end BUFM.Periods.FilteredDescent
end

end


-- INewtonSup
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {U W : Submodule K V}
open BUFM.Periods.Weil.RationalDescent.Trivialization
variable [FiniteDimensional K V] {σ : K ≃+* K} {v : K → ℚ} {ψ : V →ₛₗ[σ.toRingHom] V}

theorem preserved_inf {η : V → V} (hU : preserved η U) (hW : preserved η W) :
    preserved η (U ⊓ W) :=
  fun x h ↦ ⟨hU x h.1,hW x h.2⟩

theorem preserved_sup (hU : preserved ψ U) (hW : preserved ψ W) :
    preserved ψ (U ⊔ W) := by
  intro x hx
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hU u hu,_,hW w hw,(map_add ψ u w).symm⟩

theorem newton_sup (hv : InvariantOrder v σ) (hψ : Function.Injective ψ)
    (hU : preserved ψ U) (hW : preserved ψ W) :
    BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ U hU +
      BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ W hW =
    BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ (U ⊔ W) (preserved_sup hU hW) +
      BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ (U ⊓ W) (preserved_inf hU hW) := by
  let Z := (U ⊓ W : Submodule K V)
  let T := (U ⊔ W : Submodule K V)
  let a := subSemilinear ψ U hU
  let b := subSemilinear ψ W hW
  let c : U × W →ₛₗ[σ.toRingHom] U × W :=
    { toFun := fun x ↦ (a x.1,b x.2)
      map_add' := fun x y ↦ Prod.ext (map_add a x.1 y.1) (map_add b x.2 y.2)
      map_smul' := fun x y ↦ Prod.ext (map_smulₛₗ a x y.1) (map_smulₛₗ b x y.2) }
  have hc : Function.Injective c := by
    intro x y h
    exact Prod.ext (subSemilinear.inj hψ hU (congrArg Prod.fst h))
      (subSemilinear.inj hψ hW (congrArg Prod.snd h))
  let e := finBasis K (U × W)
  have h₀ := order_exact hv (finBasis K U) (finBasis K W) e
    (j:=LinearMap.inl K U W) (q:=LinearMap.snd K U W)
    (fun x y h ↦ congrArg Prod.fst h) (fun w ↦ ⟨(0,w),rfl⟩)
    (fun x ↦ ⟨fun h ↦ ⟨x.1,Prod.ext rfl h.symm⟩,by rintro ⟨u,rfl⟩;rfl⟩)
    (α:=a) (β:=b) hc (fun x ↦ Prod.ext rfl (map_zero b)) (fun x ↦ rfl)
  let j : Z →ₗ[K] U × W := (Submodule.inclusion (show Z ≤ U from inf_le_left)).prod
    (-(Submodule.inclusion (show Z ≤ W from inf_le_right)))
  let q : U × W →ₗ[K] T := (Submodule.inclusion (show U ≤ T from le_sup_left)).coprod
    (Submodule.inclusion (show W ≤ T from le_sup_right))
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext (congrArg (fun y : U ↦ y.val) (congrArg Prod.fst h))
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp x.property
    exact ⟨(⟨u,hu⟩,⟨w,hw⟩),Subtype.ext he⟩
  have hker (x : U × W) : q x=0 ↔ ∃ z, j z=x := by
    constructor
    · intro hx
      have hh : x.1.val + x.2.val = 0 := congrArg Subtype.val hx
      have hn := neg_eq_of_add_eq_zero_right hh
      refine ⟨⟨x.1.val,x.1.property,?_⟩,Prod.ext rfl (Subtype.ext ?_)⟩
      · exact W.neg_mem_iff.mp (hn ▸ x.2.property)
      exact hn
    rintro ⟨z,rfl⟩
    exact Subtype.ext (add_neg_cancel z.val)
  have h₁ := order_exact hv (finBasis K Z) (finBasis K T) e hj hq hker
    (α:=subSemilinear ψ Z (preserved_inf hU hW)) (β:=subSemilinear ψ T (preserved_sup hU hW)) hc
    (fun z ↦ Prod.ext rfl (Subtype.ext (map_neg ψ z.val)))
    (fun y ↦ Subtype.ext (map_add ψ y.1.val y.2.val).symm)
  rw [add_comm _ (BUFM.Periods.Weil.RationalDescent.Trivialization.newton v ψ (U ⊓ W) _)]
  exact h₀.symm.trans h₁


end BUFM.Periods.FilteredDescent
end

end


-- IPositive
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open BUFM.Periods.Weil.RationalDescent.Trivialization BUFM.Periods.Weil.RationalDescent
variable {B V C : Type u} [Field B] [Field C] [Algebra B C] [AddCommGroup V]
    [Module B V] [FiniteDimensional B V]
    {τ : B ≃+* B} {η : V →ₛₗ[τ.toRingHom] V}
    {w : B → ℚ} {f : ℤ → Submodule C (C ⊗[B] V)}
    {U W : Submodule B V}

def positive (w : B → ℚ) (η : V → V) (f : ℤ → Submodule C (C ⊗[B] V)) (U : Submodule B V) :=
  ∃ hp : preserved η U, Trivialization.newton w η U hp < hodge f U

theorem positive_sup (hw : InvariantOrder w τ) (hη : Function.Injective η) (hf : Good f)
    (hU : positive w η f U) (hW : positive w η f W)
    (hmin : ∀ X, positive w η f X → finrank B U ≤ finrank B X) :
    positive w η f (U ⊔ W) := by
  by_cases h : U ≤ W
  · rwa [sup_eq_right.mpr h]
  obtain ⟨hu,hu'⟩ := hU
  obtain ⟨hw',hw''⟩ := hW
  have hn := newton_sup hw hη hu hw'
  have hh := degree_sup (U.baseChange C) (W.baseChange C) hf
  rw [←base_sup,←base_inf,←hodge_degree hf.decreasing,←hodge_degree hf.decreasing,
    ←hodge_degree hf.decreasing,←hodge_degree hf.decreasing] at hh
  have hr := Submodule.finrank_lt_finrank_of_lt (show (U ⊓ W : Submodule B V) < U from
    lt_of_le_of_ne inf_le_left (fun e ↦ h (e ▸ inf_le_right)))
  have hi : hodge f (U ⊓ W) ≤ Trivialization.newton w η (U ⊓ W) (preserved_inf hu hw') :=
    le_of_not_gt (fun e ↦ not_le_of_gt hr (hmin _ ⟨_,e⟩))
  refine ⟨preserved_sup hu hw',?_⟩
  linarith only [hn,hh,hi,hu',hw'']

theorem positive_orbit {G : Type v} [Nonempty G] [Fintype G] (Z : G → Submodule B V)
    (hw : InvariantOrder w τ) (hη : Function.Injective η) (hf : Good f)
    (hs : ∀ g, positive w η f (Z g))
    (hm : ∀ g X, positive w η f X → finrank B (Z g) ≤ finrank B X) :
    positive w η f (Finset.univ.sup Z) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty G)
  have h (s : Finset G) : positive w η f (Z a ⊔ s.sup Z) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty,sup_bot_eq]; exact hs a
    | @insert g s hg ih =>
      rw [Finset.sup_insert,sup_left_comm]
      exact positive_sup hw hη hf (hs g) ih (hm g)
  simpa only [sup_eq_right.mpr (Finset.le_sup (f:=Z) (Finset.mem_univ a))] using h Finset.univ


end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IDescent
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open BUFM.Periods.Weil.RationalDescent.Trivialization BUFM.Periods.Weil.RationalDescent
variable {B V C : Type u} [Field B] [Field C] [Algebra B C] [AddCommGroup V]
    [Module B V] [FiniteDimensional B V]
    {τ : B ≃+* B} {η : V →ₛₗ[τ.toRingHom] V}
    {w : B → ℚ} {f : ℤ → Submodule C (C ⊗[B] V)}
    {U W : Submodule B V}

theorem zero_term (v : B → ℚ) (ψ : V →ₛₗ[τ.toRingHom] V) (hv : v 1 = 0) (hf : Antitone f) (hp : preserved ψ (⊥ : Submodule B V)) :
    hodge f (⊥ : Submodule B V) ≤ Trivialization.newton v ψ (⊥ : Submodule B V) hp := by
  let U : Submodule B V := ⊥
  let b := finBasis B U
  have he : (fun i ↦ (⟨ψ (b i).val,hp _ (b i).property⟩ : U)) = b := by
    funext j
    apply Subtype.ext
    have h₁ : (b j).val = 0 := (b j).property
    exact (show ψ (b j).val = (b j).val by rw [h₁,map_zero])
  have hv' : Trivialization.newton v ψ U hp=0 := by
    change v (b.det _) = 0
    rw [he,b.det_self,hv]
  rw [show Trivialization.newton v ψ _ hp = 0 from hv',hodge_degree hf,Submodule.baseChange_bot]
  have zero_count (a : ℤ) : count (⊥ : Submodule C (C ⊗[B] V)) f a = 0 := by
    rw [count,bot_inf_eq,bot_inf_eq,Nat.sub_self]
  change degree (⊥ : Submodule C (C ⊗[B] V)) f ≤ 0
  simp [degree,zero_count]

theorem descend_positive (hw : InvariantOrder w τ) (hw₀ : w 1=0) (hη : Function.Injective η)
    (hf : Good f) (hp : preserved η ⊤)
    (he : hodge f (⊤ : Submodule B V) = Trivialization.newton w η ⊤ hp)
    {G : Type w} [Nonempty G] [Fintype G] (Y : Submodule B V → G → Submodule B V)
    (hY : ∀ W, positive w η f W → ∀ γ, positive w η f (Y W γ))
    (hrank : ∀ W γ, finrank B (Y W γ) = finrank B W)
    (hdesc : ∀ W, Finset.univ.sup (Y W)≠⊥ → preserved η (Finset.univ.sup (Y W)) →
      Finset.univ.sup (Y W) = ⊤) :
    Balanced w η (0 : V →ₗ[B] V) f ⊤ := by
  refine ⟨fun _ _ ↦ trivial,hp,he,?_⟩
  intro U _ hU _
  by_contra! hn
  have hu : ∃ n : ℕ, ∃ U : Submodule B V, finrank B U = n ∧ positive w η f U :=
    ⟨_,U,rfl,hU,hn⟩
  obtain ⟨W,hr,hW⟩ := Nat.find_spec hu
  have hm (γ) (X) (hX : positive w η f X) : finrank B (Y W γ) ≤ finrank B X := by
    rw [hrank,hr]
    exact Nat.find_min' hu ⟨X,rfl,hX⟩
  have ha := positive_orbit (Y W) hw hη hf (hY W hW) hm
  have ha' : Finset.univ.sup (Y W) ≠ ⊥ := by
    intro he'
    rw [he'] at ha
    obtain ⟨hp,hh⟩ := ha
    exact (zero_term w η hw₀ hf.decreasing hp).not_gt hh
  rw [hdesc W ha' ha.choose] at ha
  obtain ⟨_,hfalse⟩ := ha
  exact he.not_gt hfalse


end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- CFInequalities
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.DivisionTower
variable {E : Type w} [Field E] [Algebra k E] {e : E →+* D}
    {x : L ⊗[K] V}

def Covers (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (A : V →ₗ[K] V) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (t : D) (H : Subring D) (v : K → ℚ) : Prop :=
  ∀ (U : Submodule K V) (g : ℤ → Submodule L (L ⊗[K] V)), Good g →
    Balanced v ψ A g U → Cover h ψ A i l t H g U

theorem lower_positive (hv : v 1 = 0) (hv' : ∀ a, ∃ n : ℤ, v a = (n:ℚ))
    (hf : Good f) (hbad : ¬ inequalities v ψ A f) :
    ∃ (U : Submodule K V) (g : ℤ → Submodule L (L ⊗[K] V)),
      Good g ∧ g ≤ f ∧ Balanced v ψ A g U ∧
      ∃ (a : ℤ) (x : L ⊗[K] V), x∈U.baseChange L ∧ x∈f a ∧ x∉g a := by
  obtain ⟨U,hp,hu,hq,hg,hm⟩ := minimal_positive hv hf.decreasing hbad
  obtain ⟨m,h₁⟩ := total_int (U.baseChange L) hf.decreasing hf.first hf.last
  rw [←hodge_degree hf.decreasing] at h₁
  obtain ⟨n,h₂⟩ := (show ∃ n : ℤ, Trivialization.newton v ψ U hp = (n:ℚ) from hv' _)
  have hmn : n<m := by rw [h₁,h₂] at hg; exact_mod_cast hg
  have hpos : 0 < finrank L (U.baseChange L) := by
    rw [extension_rank]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hu)
  obtain ⟨x,hx⟩ := (nontrivial_iff_exists_ne (0 : U.baseChange L)).mp
    (Module.finrank_pos_iff.mp hpos)
  have hx' : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨g,hd,hle,hgap,hmo,hs⟩ := lower hf x.property hx' (m-n).toNat
  obtain ⟨a,ha,hb⟩ := hs (by omega)
  rw [←hodge_degree hf.decreasing,←hodge_degree hd.decreasing,h₁,
    show ((m-n).toNat:ℚ) = (m:ℚ) - n by
      rw [←Int.cast_sub]; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmn.le)] at hgap
  have he : hodge g U = Trivialization.newton v ψ U hp := (sub_right_inj.mp hgap).trans h₂.symm
  refine ⟨U,g,hd,hle,⟨hq,hp,he,?_⟩,a,x.val,x.property,ha,hb⟩
  intro W hW hψ hA
  rcases hW.eq_or_lt with hW|hW
  · subst W; exact he.le
  refine le_trans ?_ (hm W hW hψ hA)
  rw [hodge_degree hf.decreasing,hodge_degree hd.decreasing]
  exact hmo _

theorem Covers.necessary (hc : Covers h ψ A i l t H v)
    (hv : v 1 = 0) (hv' : ∀ a, ∃ n : ℤ, v a = (n:ℚ))
    (hf : Good f) (hfin : FiniteDimensional k (space h ψ A i l (steps t H) f))
    (ht : t ≠ 0) (hp : t ∈ H) (hu : ¬Clean H t)
    (hl : ∀ c, l c∈H) (he : ∀ a, e a∈H)
    (hj : ∀ c, i (algebraMap k R c) = e (algebraMap k E c))
    (hinf : ¬FiniteDimensional k E) : inequalities v ψ A f := by
  by_contra hbad
  obtain ⟨U,g,hg,hle,heq,a,x,hx,hx',hx''⟩ := lower_positive hv hv' hf hbad
  exact hinf ((hc U g hg heq).finite_remainder hle hfin ht hp hu hl hg.decreasing he hj hx hx' hx'')


end BUFM.Periods.FilteredDescent
end

end


-- CFTransport
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

def transposeF (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (q : V →ₗ[K] K) :
    V →ₗ[K] K where
  toFun v := σ.symm (q (ψ v))
  map_add' := by intro x y;rw [map_add,map_add,map_add]
  map_smul' c x := by
    rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul]
    change σ.symm (σ c) * _ = c * _
    rw [σ.symm_apply_apply]

theorem phi_K (h : Compatible δ φ σ) (a : K) :
    φ (algebraMap K R a) = algebraMap K R (σ a) := by
  simpa only [Algebra.smul_def,mul_one,map_one] using h.frobenius a 1

theorem eval_frob (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (q : V →ₗ[K] K) (x : R ⊗[K] V) :
    φ (evaluate R (transposeF ψ q) x) = evaluate R q (frob h ψ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    rw [eval_tmul,map_mul,phi_K h,frob_pure,eval_tmul]
    exact congrArg (fun z ↦ φ x * algebraMap K R z) (σ.apply_symm_apply _)

theorem vanishes {q : V →ₗ[K] K} (hq : ∀ v∈U, q v=0)
    {x : R ⊗[K] V} (hx : x∈U.baseChange R) : evaluate R q x = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    change evaluate R q (1 ⊗ₜ[K] v) = 0
    rw [eval_tmul,hq _ hv,map_zero,mul_zero]
  | zero => rw [map_zero]
  | add _ _ _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul a x _ hx => rw [eval_scalar,hx,mul_zero]

theorem power_action {x : R ⊗[K] V} (hf : frob h ψ x=x)
    {w : R} {c : K} (he : φ w=algebraMap K R c*w) {r : ℕ} {v : V}
    (q : V →ₗ[K] K)
    (hq : w^r * evaluate R q x = algebraMap K R (q v))
    (hq' : w^r * evaluate R (transposeF ψ q) x = algebraMap K R (transposeF ψ q v)) :
    q (ψ v)=c^r*q v := by
  have ht := congrArg φ hq'
  rw [map_mul,map_pow,he,mul_pow,mul_assoc,eval_frob h ψ,hf,hq,phi_K h,←map_pow,←map_mul] at ht
  exact (σ.apply_symm_apply (q (ψ v))).symm.trans ((algebraMap K R).injective ht.symm)

end BUFM.Periods.FilteredDescent
end

end


-- CFFull
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.DivisionTower
variable {G : Set (D →+* D)} {w : R} {c : K}

theorem Cover.full (Hc : Cover h ψ A i l t H f ⊤)
    (hg : Twisted δ φ i l t H G) (hi : Function.Injective i)
    (ht : t ≠ 0) (hp : t∈H) (hu : ¬Clean H t) (hw : i w = t) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Good f) (he : φ w=algebraMap K R c*w) (hc : c ≠ 0) (hc' : c ≠ 1)
    (hU : preserved ψ U)
    (hs : ∀ x ∈ space h ψ A i l (steps t H) f, x∈U.baseChange R) : U = ⊤ := by
  apply top_unique
  intro v _
  by_contra hv
  obtain ⟨q,hq,hq'⟩ := separator hv
  have hr (r : ℕ) (hr' : f (r:ℤ) = ⊥) : q (ψ v)=c^r := by
    obtain ⟨x,_,h₁,h₂,h₃⟩ := Hc ((t^r)⁻¹ ⊗ₜ[K] v)
      (Submodule.tmul_mem_baseChange_of_mem _ Submodule.mem_top)
    have hh (q : V →ₗ[K] K) (hq : ∀ v∈U, q v=0) :
        w^r*evaluate R q x = algebraMap K R (q v) :=
      eval_exact hg hi ht hp hu hw hl hrat hf.decreasing hr' h₁ h₂ h₃ q
        (fun z hz ↦ vanishes hq (hs _ hz))
    have hq'' (z) (hz : z∈U) : transposeF ψ q z = 0 :=
      (congrArg σ.symm (hq' _ (hU _ hz))).trans (map_zero _)
    exact (power_action h₁ he q (hh q hq') (hh _ hq'')).trans (by rw [hq,mul_one])
  obtain ⟨n,hn⟩ := hf.last
  have hn' (r : ℕ) (hy : n≤r) : f (r:ℤ) = ⊥ := eq_bot_iff.mpr ((hf.decreasing hy).trans hn.le)
  have heq := (hr (n.toNat+1) (hn' _ (by omega))).symm.trans (hr n.toNat (hn' _ (by omega)))
  rw [pow_succ] at heq
  exact hc' (mul_left_cancel₀ (pow_ne_zero _ hc) (heq.trans (mul_one _).symm))

theorem Covers.rank (Hc : Covers h ψ A i l t H v)
    (hg : Twisted δ φ i l t H G) (hi : Function.Injective i)
    (ht : t ≠ 0) (hp : t∈H) (hu : ¬Clean H t) (hw : i w = t) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Good f) (he : φ w=algebraMap K R c*w) (hc : c ≠ 0) (hc' : c ≠ 1)
    (hs : Lines δ φ i t H v) (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (hn : IsNilpotent (A : Module.End K V))
    (hm : inequalities v ψ A f) (u : preserved ψ (⊤ : Submodule K V))
    (hu' : hodge f ⊤ = Trivialization.newton v ψ ⊤ u) :
    finrank k (space h ψ A i l (steps t H) f) = finrank K V := by
  have hy := stable_rows h ψ A f (G:=G) (i:=i) (l:=l) (t:=t) (H:=H)
    (fun g hg' ↦ ⟨(hg g hg').choose⟩)
  obtain ⟨_,_,⟨U,hU,_,_,heq,hspan⟩,_⟩ := descent_and_degrees hi hrat hy hs hd hl
    hf.decreasing ht hp hf.first hf.last hn hm
  have hcov := Hc ⊤ f hf ⟨fun _ _ ↦ Submodule.mem_top,u,hu',fun W _ ↦ hm W⟩
  have htop := hcov.full hg hi ht hp hu hw hl hrat hf he hc hc' hU
    (fun x hx ↦ hspan ▸ Submodule.subset_span hx)
  rw [heq,htop,finrank_top]


end BUFM.Periods.FilteredDescent
end

end


-- CFFrame
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.DivisionTower
attribute [local instance] Canonical.restricted Canonical.tower

def Coordinates.picked [DecidableEq I] (Z : Coordinates z U b) :
    Coordinates (fun j ↦ z (Z.a j)) U b where
  M j := Z.M (Z.a j)
  a := id
  expand j := Z.expand (Z.a j)
  nonzero := Z.nonzero

def Framed (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (A : V →ₗ[K] V) (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D) (H : Subring D)
    (f : ℤ → Submodule L (L ⊗[K] V)) : Prop :=
  ∃ b : Basis (Fin (finrank K (⊤ : Submodule K V))) R (R ⊗[K] V),
    ∀ j, b j ∈ space h ψ A i l (steps t H) f

theorem Cover.frame {G : Set (D →+* D)} {w : R} {c : K}
    (Hc : Cover h ψ A i l t H f ⊤)
    (hg : Twisted δ φ i l t H G) (hi : Function.Injective i)
    (ht : t ≠ 0) (hp : t∈H) (hu : ¬Clean H t) (hw : i w = t) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Good f) (he : φ w=algebraMap K R c*w) (hc : c ≠ 0) (hc' : c ≠ 1)
    (hs : Lines δ φ i t H v) (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (hn : IsNilpotent (A : Module.End K V))
    (hb : Balanced v ψ A f ⊤) : Framed h ψ A i l t H f := by
  let S := space h ψ A i l (steps t H) f
  have hy := stable_rows h ψ A f (G:=G) (i:=i) (l:=l) (t:=t) (H:=H)
    (fun g hg' ↦ ⟨(hg g hg').choose⟩)
  obtain ⟨U,⟨Y⟩⟩ := chart_exists (z:=fun s : S ↦ s.val) (Module.finBasis K V) hi hrat hy
  obtain ⟨_,_,_,hm⟩ := hb
  obtain ⟨hU,m,hA,hval,hδ,hφ,htm⟩ := Y.laws hd hl hf.decreasing ht hp hf.first hf.last hn
  obtain ⟨u,_,_⟩ := hs _ _ _ Y.mat_nz hδ hφ (hval.trans_le (hm U le_top hU hA)) htm
  have htop := Hc.full hg hi ht hp hu hw hl hrat hf he hc hc' hU (by
    intro x hx
    rw [←Y.span u]
    exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
  subst U
  have hspan := Y.picked.span u
  rw [Submodule.baseChange_top] at hspan
  have hind := Fintype.linearIndependent_iff.mpr (Y.independent u)
  refine ⟨Basis.mk hind hspan.ge,?_⟩
  intro j
  rw [Basis.mk_apply]
  exact (Y.a j).property


end BUFM.Periods.FilteredDescent
end

end


-- CFDefect
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {c : K}

theorem frob_coeff (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (r : R) (x : R ⊗[K] V) : frob h ψ (r • x) = φ r • frob h ψ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | tmul a v => rw [smul_tmul',frob_pure,frob_pure,smul_tmul',smul_eq_mul,map_mul,smul_eq_mul]

theorem mono_coeff (h : Compatible δ φ σ) (A : V →ₗ[K] V)
    (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y) (r : R) (x : R ⊗[K] V) :
    mono h A (r • x) = r • mono h A x + δ r • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]; abel
  | tmul a v =>
    simp only [smul_tmul',smul_eq_mul,mono_pure,hd,smul_add,add_tmul]
    abel

theorem mono_frob (h : Compatible δ φ σ) (o : Object ψ A c)
    (hc : ∀ x, δ (φ x) = algebraMap K R c * φ (δ x)) (x : R ⊗[K] V) :
    mono h A (frob h ψ x) = algebraMap K R c • frob h ψ (mono h A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | tmul a v =>
    simp only [frob_pure,mono_pure,map_add,hc,o.rel,smul_add,smul_tmul',smul_eq_mul,
      ←smul_tmul,Algebra.smul_def]

structure Soluble (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (c : K) : Prop where
  leibniz : ∀ x y, δ (x*y) = x*δ y + δ x*y
  compatible : ∀ x, δ (φ x) = algebraMap K R c * φ (δ x)
  integrate : Function.Surjective δ
  solve : ∀ x, δ x=0 → ∃ y, δ y=0 ∧ φ y - y = x

theorem Framed.integrate (hf : Framed h ψ A i l t H f) (s : Soluble δ φ c)
    (x : R ⊗[K] V) : ∃ y, mono h A y=x := by
  obtain ⟨b,hb⟩ := hf
  choose r hr using fun j ↦ s.integrate (b.repr x j)
  refine ⟨∑ j, r j • b j,?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (b.sum_repr x)
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mono_coeff h A s.leibniz,(hb j).2.1,smul_zero,zero_add,hr]

theorem Framed.solve (hf : Framed h ψ A i l t H f) (s : Soluble δ φ c)
    {x : R ⊗[K] V} (hx : mono h A x=0) : ∃ y, mono h A y=0 ∧ frob h ψ y - y = x := by
  obtain ⟨b,hb⟩ := hf
  have h₀ : ∑ j, δ (b.repr x j) • b j = 0 := by
    refine Eq.trans ?_ hx
    have he := congrArg (mono h A) (b.sum_repr x)
    rw [map_sum] at he
    refine Eq.trans ?_ he
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mono_coeff h A s.leibniz,(hb j).2.1,smul_zero,zero_add]
  have hh := Fintype.linearIndependent_iff.mp b.linearIndependent _ h₀
  choose r hr hr' using fun j ↦ s.solve _ (hh j)
  refine ⟨∑ j, r j • b j,?_,?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [mono_coeff h A s.leibniz,(hb j).2.1,hr,zero_smul,smul_zero,add_zero]
  rw [map_sum,←Finset.sum_sub_distrib]
  refine Eq.trans ?_ (b.sum_repr x)
  exact Finset.sum_congr rfl fun j _ ↦ by rw [frob_coeff,(hb j).1,←hr' j,_root_.sub_smul]

theorem Framed.correct (hf : Framed h ψ A i l t H f) (s : Soluble δ φ c)
    (o : Object ψ A c) {x y : R ⊗[K] V}
    (hxy : mono h A x = algebraMap K R c • frob h ψ y - y) :
    ∃ z, frob h ψ z - z = x ∧ mono h A z = y := by
  obtain ⟨u,hu⟩ := hf.integrate s y
  have h₀ : mono h A (frob h ψ u - u - x) = 0 := by
    rw [map_sub,map_sub,mono_frob h o s.compatible,hu,hxy,sub_self]
  obtain ⟨w,hw,hw'⟩ := hf.solve s h₀
  refine ⟨u-w,?_,?_⟩
  · rw [map_sub,sub_sub_sub_comm,hw',sub_sub_cancel]
  rw [map_sub,hu,hw,sub_zero]


end BUFM.Periods.FilteredDescent
end

end


-- CFGlue
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {Y : Type u} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    {q : V →ₗ[K] Y} {η : Y →ₛₗ[σ.toRingEquiv.toRingHom] Y} {B : Y →ₗ[K] Y}
    {F : ℤ → Submodule L (L ⊗[K] Y)}

variable {c : K}

theorem tensor_ker (R : Type u) [CommRing R] [Algebra K R]
    (hs : Function.Surjective q) (hk : LinearMap.ker q=U) :
    LinearMap.ker (q.baseChange R) = U.baseChange R := by
  have he := tensor_comap R hs ⊥
  rw [Submodule.comap_bot,Submodule.baseChange_bot,Submodule.comap_bot,hk] at he
  exact he.symm

theorem lift_internal (s : Soluble δ φ c) (o : Object ψ A c)
    (hs : Function.Surjective q) (hk : LinearMap.ker q=U)
    (e : ∀ x, q (ψ x)=η (q x)) (e' : ∀ x, q (A x)=B (q x))
    (hp : preserved ψ U) (ha : preserved A U)
    (hb : Framed h (subSemilinear ψ U hp) (A.restrict ha) i l t H (pull U.subtype f))
    {w : R ⊗[K] Y} (h₁ : frob h η w=w) (h₂ : mono h B w=0) :
    ∃ x, q.baseChange R x=w ∧ frob h ψ x=x ∧ mono h A x=0 := by
  obtain ⟨y,rfl⟩ := tensor_surj R hs w
  have hF : frob h ψ y - y ∈ LinearMap.range (U.subtype.baseChange R) := by
    rw [tensor_subtype,←tensor_ker R hs hk,LinearMap.mem_ker,map_sub,←base_frob h e,h₁,sub_self]
  have hM : mono h A y ∈ LinearMap.range (U.subtype.baseChange R) := by
    rw [tensor_subtype,←tensor_ker R hs hk,LinearMap.mem_ker,←base_mono h e']
    exact h₂
  obtain ⟨u,hu⟩ := hF
  obtain ⟨v,hv⟩ := hM
  let α := subSemilinear ψ U hp
  let β := A.restrict ha
  have e₁ : ∀ x, U.subtype (α x) = ψ (U.subtype x) := fun _ ↦ rfl
  have e₂ : ∀ x, U.subtype (β x) = A (U.subtype x) := fun _ ↦ rfl
  have hc : mono h β u = algebraMap K R c • frob h α v - v := by
    apply tensor_inj R U.subtype_injective
    rw [←base_mono h e₂,map_sub,map_smul,←base_frob h e₁,hu,hv,map_sub,
      mono_frob h o s.compatible]
  obtain ⟨r,hr,hr'⟩ := hb.correct s (o.sub hp ha) hc
  refine ⟨y-U.subtype.baseChange R r,?_,?_,?_⟩
  · have h₀ : U.subtype.baseChange R r ∈ LinearMap.ker (q.baseChange R) := by
      rw [tensor_ker R hs hk,←tensor_subtype];exact ⟨_,rfl⟩
    rw [map_sub,LinearMap.mem_ker.mp h₀,sub_zero]
  · apply sub_eq_zero.mp
    rw [map_sub,sub_sub_sub_comm,base_frob h e₁,←map_sub,hr,hu,sub_self]
  rw [map_sub,base_mono h e₂,hr',hv,sub_self]

theorem Cover.glue (s : Soluble δ φ c) (o : Object ψ A c)
    (hs : Function.Surjective q) (hk : LinearMap.ker q=U)
    (e : ∀ x, q (ψ x)=η (q x)) (e' : ∀ x, q (A x)=B (q x))
    (hp : preserved ψ U) (ha : preserved A U)
    (hb : Framed h (subSemilinear ψ U hp) (A.restrict ha) i l t H (pull U.subtype f))
    (h₁ : Cover h ψ A i l t H f U)
    (h₂ : Cover h η B i l t H (imageFil q f) ⊤) :
    Cover h ψ A i l t H f ⊤ := by
  intro y _
  obtain ⟨w,_,hw,hw',hz⟩ := h₂ (q.baseChange D y)
    (by rw [Submodule.baseChange_top];exact Submodule.mem_top)
  obtain ⟨x,rfl,hx,hx'⟩ := lift_internal s o hs hk e e' hp ha hb hw hw'
  obtain ⟨z,hz,he⟩ := lattice_image q hz
  have hy : FilteredDescent.push i x - y - z ∈ U.baseChange D := by
    rw [←tensor_ker D hs hk,LinearMap.mem_ker,map_sub,map_sub,←base_push,he,sub_self]
  obtain ⟨a,_,ha,ha',hb⟩ := h₁ _ hy
  refine ⟨x-a,by rw [Submodule.baseChange_top];exact Submodule.mem_top,?_,?_,?_⟩
  · rw [map_sub,hx,ha]
  · rw [map_sub,hx',ha',sub_zero]
  have hh := (lattice l t H f).sub_mem hz hb
  rw [map_sub]
  convert hh using 1
  abel


end BUFM.Periods.FilteredDescent
end

end


-- TDepth
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.DivisionTower
attribute [local instance] Canonical.restricted Canonical.tower

def SharpLines (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D)
    (t : D) (H : Subring D) (v : K → ℚ) : Prop :=
  ∀ (a : K) (m : ℤ) (x : R), x ≠ 0 → δ x = 0 → φ x * algebraMap K R a = x →
    (m:ℚ) ≤ v a → t^m * i x ∈ H → Clean H (t^m*i x)

def Generates (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (A : V →ₗ[K] V) (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D) (H : Subring D)
    (f : ℤ → Submodule L (L ⊗[K] V)) : Prop :=
  ∃ n : ℕ, ∃ s : Fin n → space h ψ A i l (steps t H) f, ∀ y ∈ lattice l t H f,
    ∃ c : Fin n → H, ∑ j, (c j).val • FilteredDescent.push i (s j).val=y

theorem Cover.generates {G : Set (D →+* D)} {w : R} {c : K}
    (Hc : Cover h ψ A i l t H f ⊤)
    (hg : Twisted δ φ i l t H G) (hi : Function.Injective i)
    (ht : t ≠ 0) (hp : t∈H) (hu : ¬Clean H t) (hw : i w = t) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Good f) (he : φ w=algebraMap K R c*w) (hc : c ≠ 0) (hc' : c ≠ 1)
    (hs : Lines δ φ i t H v) (hs' : SharpLines δ φ i t H v)
    (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (hn : IsNilpotent (A : Module.End K V))
    (hb : Balanced v ψ A f ⊤) : Generates h ψ A i l t H f := by
  let S := space h ψ A i l (steps t H) f
  have hy := stable_rows h ψ A f (G:=G) (i:=i) (l:=l) (t:=t) (H:=H)
    (fun g hg' ↦ ⟨(hg g hg').choose⟩)
  obtain ⟨U,⟨Y⟩⟩ := chart_exists (z:=fun s : S ↦ s.val) (Module.finBasis K V) hi hrat hy
  obtain ⟨_,_,_,hm⟩ := hb
  obtain ⟨hU,m,hA,hval,hδ,hφ,htm⟩ := Y.laws hd hl hf.decreasing ht hp hf.first hf.last hn
  have hle := hval.trans_le (hm U le_top hU hA)
  have clean := hs' _ _ _ Y.mat_nz hδ hφ hle htm
  obtain ⟨u,_,_⟩ := hs _ _ _ Y.mat_nz hδ hφ hle htm
  have htop := Hc.full hg hi ht hp hu hw hl hrat hf he hc hc' hU (by
    intro x hx
    rw [←Y.span u]
    exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
  have hcard : Fintype.card (Fin (finrank K U))=finrank L (U.baseChange L) := by
    rw [extension_rank,Fintype.card_fin]
  obtain ⟨W⟩ := adapted _ hf.decreasing hf.first.choose_spec hf.last.choose_spec hcard
  have hw' : (∑ j, W.wt j) = m := by
    suffices (((∑ j, W.wt j) : ℤ):ℚ)=(m:ℚ) from Int.cast_injective this
    rw [Int.cast_sum,←W.sum,hval,hodge]
    simp only [jump_eq hf.decreasing]
  refine ⟨_,Y.a,fun y hy ↦ Y.integral_coordinates i hi hl hf.decreasing ht hp W
    (fun j ↦ (filtered_iff _).mp (Y.a j).property.2.2) (by rwa [hw']) ?_ hy⟩
  rw [htop,Submodule.baseChange_top]
  exact Submodule.mem_top


end BUFM.Periods.FilteredDescent
end

end
