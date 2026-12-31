import PencilCurveLine

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}

variable {E D : Type*} [CommRing E] [CommRing D] [IsDedekindDomain D] [Algebra k[X] E]
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem projected (b : Basis I k[X] E) (e : E ≃+* D) (h : (Fintype.card I : k) ≠ 0)
    (hJ : Fintype.card I = Fintype.card J) (u : I → D →+* k) (v : J → D →+* k)
    (hu : Injective u) (hv : Injective v) (c d : k)
    (hc : ∀ i z, u i (e (algebraMap k[X] E z)) = Polynomial.eval c z)
    (hd : ∀ i z, v i (e (algebraMap k[X] E z)) = Polynomial.eval d z)
    {a : D} (ha : Power n a) : ∃ w : k, (∏ i, u i a) / (∏ j, v j a) = w ^ n := by
  letI := (e.toRingHom.comp (algebraMap k[X] E)).toAlgebra
  let e' : E ≃ₐ[k[X]] D := { e with commutes' := fun _ => rfl }
  let b₁ := b.map e'.toLinearEquiv
  let b₂ := b₁.reindex (Fintype.equivOfCardEq hJ)
  letI := Module.Free.of_basis b₁
  letI := Module.Finite.of_basis b₁
  have hf : (finrank k[X] D : k) ≠ 0 := by rw [Module.finrank_eq_card_basis b₁]; exact h
  rw [←norm_prod b₁ (evalRingHom c) u hc hu,←norm_prod b₂ (evalRingHom d) v hd hv]
  exact power_ratio hf ha c d


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable [NeZero m] (h : A^m+B^m=1) (ha : A ≠ 0) (hb : B ≠ 0)

@[simp] theorem line_base (c : k) : toRing (m:=m) ha hb (constL A B m c) = base k m c := by
  rw [constL,RingHom.comp_apply,toRing,lift_of]
  exact eval₂_C _ _

@[simp] theorem line_time : toRing (m:=m) ha hb (timeL A B m) = path A B m := by
  rw [timeL,toRing,lift_of]
  exact eval₂_X _ _

@[simp] theorem line_root : toRing (m:=m) ha hb (rootL A B m) = axis A m := lift_root _

theorem fact' {E : Type*} [CommRing E] (j : k →+* E) {c : k} (hc : c ≠ 0) (z : E) :
    j c⁻¹ * (j c * z) = z := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,map_one,one_mul]

def lineEquiv : LineAt A B m ≃+* RingAt k m :=
  RingEquiv.ofHomInv (toRing ha hb) (fromRing A B m) (by
    let u := (fromRing A B m).comp (toRing ha hb)
    have hc (c : k) : u (constL A B m c) = constL A B m c := by
      simp only [u,RingHom.comp_apply,line_base,fromRing,point_base]
    have ht : u (timeL A B m) = timeL A B m := by
      simp only [u,RingHom.comp_apply,line_time,path,axis,map_mul,map_sub,fromRing,point_base,point_x,
        point_y,fact' _ ha,fact' _ hb,sub_sub_cancel]
    have he : u.comp (AdjoinRoot.of (lineEq A B m)) = AdjoinRoot.of (lineEq A B m) :=
      Polynomial.ringHom_ext hc ht
    apply root_ext
    · intro p; exact DFunLike.congr_fun he p
    change u (rootL A B m) = rootL A B m
    simp only [u,RingHom.comp_apply,line_root,axis,map_mul,fromRing,point_base,point_x,fact' _ ha]) (by
    change (toRing ha hb).comp (fromRing A B m) = RingHom.id _
    apply plane_ext
    · intro c; simp only [RingHom.comp_apply,fromRing,point_base,line_base,RingHom.id_apply]
    · simp only [RingHom.comp_apply,fromRing,point_x,map_mul,line_base,line_root,axis,fact _ ha,RingHom.id_apply]
    · simp only [RingHom.comp_apply,fromRing,point_y,map_mul,map_sub,line_base,line_root,line_time,
        path,sub_sub_cancel,fact _ hb,RingHom.id_apply])


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable [NeZero m] (h : A^m+B^m=1) (ha : A ≠ 0) (hb : B ≠ 0)

def sectionAt (A B t z : k) (hz : (A*z)^m + (B*(z-t))^m = 1) : RingAt k m →+* k :=
  point (RingHom.id k) (A*z) (B*(z-t)) hz

theorem sectionAt_x {z t : k} (hz : (A*z)^m + (B*(z-t))^m = 1) :
    sectionAt A B t z hz (x k m) = A*z := point_x _ _ _ hz

theorem sectionAt_injective {I : Type*} {t : k} {f : I → k} (hf : Injective f)
    (hF : ∀ i, (A*f i)^m + (B*(f i-t))^m = 1) (ha : A ≠ 0) :
    Injective (fun i => sectionAt A B t (f i) (hF i)) := by
  intro i j hij
  have e := DFunLike.congr_fun hij (x k m)
  simp only [sectionAt_x] at e
  exact hf (mul_left_cancel₀ ha e)

theorem sectionAt_eval {z t : k} (hz : (A*z)^m + (B*(z-t))^m = 1)
    (p : k[X]) : sectionAt A B t z hz (lineEquiv ha hb (algebraMap k[X] (LineAt A B m) p)) =
      Polynomial.eval t p := by
  have e : ((sectionAt A B t z hz).comp (toRing ha hb)).comp
      (AdjoinRoot.of (lineEq A B m)) = evalRingHom t := by
    apply Polynomial.ringHom_ext
    · intro c
      change sectionAt A B t z hz (toRing ha hb (constL A B m c)) = Polynomial.eval t (C c)
      rw [line_base,sectionAt,point_base,RingHom.id_apply,eval_C]
    · change sectionAt A B t z hz (toRing ha hb (timeL A B m)) = Polynomial.eval t X
      rw [line_time,sectionAt,eval_X,path,axis,map_sub,map_mul,map_mul,point_base,point_base,
        point_x,point_y,RingHom.id_apply,RingHom.id_apply,←mul_assoc,←mul_assoc,
        inv_mul_cancel₀ ha,inv_mul_cancel₀ hb,one_mul,one_mul,sub_sub_cancel]
  exact DFunLike.congr_fun e p


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable [NeZero m] (h : A^m+B^m=1) (ha : A ≠ 0) (hb : B ≠ 0)

variable [NeZero (m:k)] [IsDedekindDomain (RingAt k m)]
    {I J : Type*} [Fintype I] [Fintype J]
include h ha hb in
theorem line_norm (hi : Fintype.card I = m) (hj : Fintype.card J = m)
    (c d : k) (f : I → k) (g : J → k) (hf : Injective f) (hg : Injective g)
    (hF : ∀ i, (A*f i)^m + (B*(f i-c))^m = 1)
    (hG : ∀ j, (A*g j)^m + (B*(g j-d))^m = 1)
    {a : RingAt k m} (hs : Power n a) : ∃ w : k,
      (∏ i, sectionAt A B c (f i) (hF i) a) / (∏ j, sectionAt A B d (g j) (hG j) a) = w ^ n := by
  let b := (AdjoinRoot.powerBasisAux' (line_monic h)).reindex
    (Fintype.equivFinOfCardEq (hi.trans (line_degree h).symm)).symm
  exact projected b (lineEquiv ha hb) (by rw [hi]; exact NeZero.ne (m:k)) (hi.trans hj.symm)
    _ _ (sectionAt_injective hf hF ha) (sectionAt_injective hg hG ha) c d
    (fun i => sectionAt_eval ha hb (hF i)) (fun j => sectionAt_eval ha hb (hG j)) hs


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.line_norm
