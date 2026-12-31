import MovingCoordinates
import CoreBatch10025

/-! # Ordinary specialization on the affine line with the roots of unity removed

The same change of path works for every element of a local decomposition
group and for all coordinates of the representation. -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

open Local

theorem puncture (K : Type u) [NormedField K] [IsUltrametricDist K] (m : ℕ) [NeZero m] :
    IsUnit ((parameter K)^m-1) := by
  have hh : Ball 1 (1-X^m : K⟦X⟧) := by
    have hx : Ball 1 (X:K⟦X⟧) := by intro i; rw [coeff_X]; split <;> simp
    exact unit_bound.sub (by simpa using hx.powers m)
  have hc : constantCoeff K (1-X^m) = 1 := by
    rw [map_sub,map_one,map_pow,constantCoeff_X,zero_pow (NeZero.ne m),sub_zero]
  let v : B K := ⟨_,1,hh.inv hc⟩
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-v,Subtype.ext ?_⟩
  change ((X:K⟦X⟧)^m-1) * (-(1-X^m)⁻¹) = 1
  rw [mul_neg,← neg_mul,neg_sub]
  exact PowerSeries.mul_inv_cancel _ (by rw [hc];exact one_ne_zero)

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable (b : k →+* K) (U : Base k m)
open Polynomial

def onPolynomial := eval₂RingHom ((const K).comp b) (parameter K)

theorem allowed_on_disc (m : ℕ) [NeZero m] :
    IsUnit (onPolynomial b ((X:k[X])^m - 1)) := by
  rw [map_sub,map_pow,map_one]
  have hx : onPolynomial b X = parameter K := Polynomial.eval₂_X _ _
  rw [hx]
  exact puncture _ _

def baseMap : U.R →+* Disc.B K :=
  IsLocalization.Away.lift (S:=U.R) ((X:k[X])^m - 1) (allowed_on_disc b m)

theorem base_X : baseMap b U (algebraMap k[X] U.R X) = parameter K := by
  rw [baseMap,IsLocalization.Away.lift_eq]
  exact Polynomial.eval₂_X _ _

theorem base_C (r : k) : baseMap b U (algebraMap k U.R r) = const K (b r) := by
  rw [IsScalarTower.algebraMap_apply k k[X] U.R,baseMap,IsLocalization.Away.lift_eq]
  exact Polynomial.eval₂_C _ _

theorem ext_line {D : Type u} [CommRing D] {f g : U.R →+* D}
    (h : ∀ r, f (algebraMap k U.R r) = g (algebraMap k U.R r))
    (hx : f (algebraMap k[X] U.R X) = g (algebraMap k[X] U.R X)) :
    f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((X:k[X])^m-1))
  apply Polynomial.ringHom_ext _ hx
  intro r
  have := h r
  rw [IsScalarTower.algebraMap_apply k k[X] U.R] at this
  exact this

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable (b : k →+* K) (U : Base k m)

structure Spot (b : k →+* K) (t : H) where
  embed : AlgebraicClosure H →+* K
  same : ∀ x, embed (algebraMap k (AlgebraicClosure H) x) = b x
  close : ‖embed (algebraMap H (AlgebraicClosure H) t)‖ < 1

namespace Spot
variable {b} (V : Spot b t)

def location := V.embed (algebraMap H (AlgebraicClosure H) t)
def expansionAt : U.R →+* PowerSeries K := (expansion V.close).comp (baseMap b U)

theorem residue (ht : t^m ≠ 1) (r : U.R) :
    PowerSeries.constantCoeff K (V.expansionAt U r) = V.embed (U.evaluate ht r) := by
  have he : (PowerSeries.constantCoeff K).comp (V.expansionAt U) =
      V.embed.comp (U.evaluate ht).toRingHom := by
    apply ext_line U
    · intro a
      change PowerSeries.constantCoeff K (expansion V.close (baseMap b U _)) =
        V.embed (U.evaluate ht (algebraMap k U.R a))
      rw [base_C,expansion_constant,PowerSeries.constantCoeff_C,(U.evaluate ht).commutes,V.same]
    change PowerSeries.constantCoeff K (expansion V.close (baseMap b U _)) =
      V.embed (U.evaluate ht (algebraMap k[X] U.R Polynomial.X))
    rw [base_X,expansion_parameter, map_add, PowerSeries.constantCoeff_X, zero_add,
      PowerSeries.constantCoeff_C,evaluate_X]
  exact DFunLike.congr_fun he r

def origin (ht : t^m ≠ 1) :
    letI := (U.evaluate ht).toRingHom.toAlgebra
    Origin U.R (AlgebraicClosure H) K :=
  letI := (U.evaluate ht).toRingHom.toAlgebra
  { base := V.expansionAt U
    embed := V.embed
    fibre := V.residue U ht }

theorem fixed (s : K →+* K) (hb : ∀ x, s (b x) = b x)
    (ht' : s V.location = V.location) (r : U.R) :
    PowerSeries.map s (V.expansionAt U r) = V.expansionAt U r := by
  have he : (PowerSeries.map s).comp (V.expansionAt U) = V.expansionAt U := by
    apply ext_line U
    · intro a
      rw [RingHom.comp_apply,expansionAt,RingHom.comp_apply,base_C,
        expansion_constant,PowerSeries.map_C,hb]
    rw [RingHom.comp_apply,expansionAt,RingHom.comp_apply,base_X,expansion_parameter,
      map_add,PowerSeries.map_C,PowerSeries.map_X]
    rw [location] at ht'
    rw [ht']
  exact DFunLike.congr_fun he r
end Spot

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

/-- A coordinate on a geometric fibre. The single group acts simultaneously
on all covers, all geometric points, and all their coordinate functions. -/
structure Label (a : Γ ≃ₜ* Aut (fibre U)) where
  C : CoverOn U
  x : (fibre U).obj C
  z : C.A

instance labelAction : MulAction Γ (Label a) where
  smul g i := ⟨i.C,a g • i.x,i.z⟩
  one_smul i := by change Label.mk _ (a 1 • _) _ = _;rw [map_one,one_smul]
  mul_smul g h i := by
    change Label.mk _ (a (g*h) • _) _ = Label.mk _ (a g • (a h • _)) _
    rw [map_mul,mul_smul]; rfl

def germs (V : Spot b t) (p : Path U ht) (i : Label a) : PowerSeries K :=
  letI := (U.evaluate ht).toRingHom.toAlgebra
  (V.origin U ht).seriesOf (p.atPoint i.C i.x) i.z

theorem arithmetic (V : Spot b t) (p : Path U ht)
    (s : K →+* K) (hb : ∀ r, s (b r) = b r) (ht' : s V.location = V.location)
    (g : GK H) (hg : ∀ x, V.embed (actOn g x) = s (V.embed x)) (i : Label a) :
    germs a V p (Paths.via a p g • i) = PowerSeries.map s (germs a V p i) := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  apply (V.origin U ht).equivariance s (V.fixed U s hb ht') _ i.z
  intro v
  change V.embed ((p.atPoint i.C (a (Paths.via a p g) • i.x)) v) =
    s (V.embed (p.atPoint i.C i.x v))
  rw [Paths.along_path,Path.evaluate,hg]

theorem atCentre (P : Spot b (0:k)) : P.location = 0 := by
  unfold Spot.location
  rw [map_zero,map_zero]

theorem central_base (U : Base k m) (P : Spot b (0:k)) (r : U.R) :
    P.expansionAt U r = (boundedRing K).subtype (baseMap b U r) := by
  have ez (x : K) (h : ‖x‖ < 1) (e : x = 0) :
      expansion h = (boundedRing K).subtype := by subst x; exact at_zero
  exact DFunLike.congr_fun (ez P.location P.close (atCentre P)) (baseMap b U r)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

abbrev DiscFrame (U : Base k m) (P : Spot b (0:k)) (c : K) :=
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  Frame (P.origin U (initial k m)) (baseMap b U) c

theorem frame_exists (U : Base k m) (hc : ‖c‖ ≤ 1) (hn : c ≠ 0) :
    Nonempty (DiscFrame U P c) := by
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  exact Frame.make hc hn (central_base U P)

theorem regular_germ (i : Label a) : Local.Regular (germs a P p i) := by
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  let f := (P.origin U (initial k m)).seriesOf (p.atPoint i.C i.x)
  apply positive_radius (baseMap b U) f _ i.z
  exact fun r ↦ ((P.origin U (initial k m)).on_ring (p.atPoint i.C i.x) r).trans
    (central_base U P r)

theorem open_germ (P : Spot b (0:k)) (i : Label a) :
    IsOpen {g : Γ | germs a P p (g • i) ≠ germs a P p i} := by
  have he : Continuous (fun g : Γ ↦ autEmbedding (fibre U) (a g)) :=
    continuous_induced_rng.mp a.continuous
  have ht := (continuous_apply i.C).comp he
  have hh : IsLocallyConstant (fun g : Γ ↦ autEmbedding (fibre U) (a g) i.C) :=
    IsLocallyConstant.comp_continuous (IsLocallyConstant.of_discrete id) ht
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hh g] with h heq
  have h₁ : a h • i.x = a g • i.x :=
    congrArg (fun x : Aut ((fibre U).obj i.C) ↦ x.hom i.x) heq
  have h₂ : h • i = g • i := congrArg (fun x ↦ Label.mk (a:=a) i.C x i.z) h₁
  change germs a P p (h • i) ≠ _
  rwa [h₂]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

variable {P} (D : DiscFrame U P c)

def motion (g : G K) (C : CoverOn U) : Equiv.Perm ((fibre U).obj C) :=
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  ((p.atPoint C).trans (D.motion g)).trans (p.atPoint C).symm

theorem transport (g : G K) {C : CoverOn U} (x : (fibre U).obj C) :
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    p.atPoint C (motion p D g C x) = D.permute g (p.atPoint C x) :=
  (p.atPoint C).apply_symm_apply _

def auto (g : G K) : Aut (fibre U) :=
  NatIso.ofComponents (fun C ↦ FintypeCat.equivEquivIso (motion p D g C)) (by
    intro B C f
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    apply FintypeCat.hom_ext
    intro x
    apply (p.atPoint C).injective
    change p.atPoint C (motion p D g C ((fibre U).map f x)) =
      p.atPoint C ((fibre U).map f (motion p D g B x))
    rw [transport,p.natural,p.natural,transport]
    exact D.permute_natural (show C.A →ₐ[U.R] B.A from f) (p.atPoint B x) g)

theorem auto_move (g : G K) {C : CoverOn U} (x : (fibre U).obj C) :
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    p.atPoint C (auto p D g • x) = D.permute g (p.atPoint C x) := transport p D g x

def gen : G K →* Aut (fibre U) where
  toFun := auto p D
  map_one' := by
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    ext C x
    change auto p D 1 • x = x
    apply (p.atPoint C).injective
    rw [auto_move,D.permute_one]
  map_mul' g h := by
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    ext C x
    change auto p D (g*h) • x = (auto p D g * auto p D h) • x
    apply (p.atPoint C).injective
    rw [mul_smul,auto_move,auto_move,auto_move,D.permute_mul]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

variable {P} (D : DiscFrame U P c)

def rep : G K →* Γ :=
  a.symm.toMulEquiv.toMonoidHom.comp (gen p D)

theorem on_fibre (g : G K) {C : CoverOn U} (x : (fibre U).obj C) :
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    p.atPoint C (a (rep a p D g) • x) = D.permute g (p.atPoint C x) := by
  change p.atPoint C (a (a.symm (gen p D g)) • x) = _
  rw [a.apply_symm_apply]
  exact auto_move p D g x

theorem gen_cont : Continuous (gen p D) := by
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro C
  haveI : Finite (C.A →ₐ[U.R] AlgebraicClosure k) :=
    Finite.of_equiv _ (p.atPoint C)
  have h : IsLocallyConstant (fun g ↦ autEmbedding (fibre U) (gen p D g) C) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have he (x : (fibre U).obj C) := (D.local_permutation (p.atPoint C x)).eventually_eq g
    filter_upwards [Filter.eventually_all.mpr he] with b hb
    refine Iso.ext (FintypeCat.hom_ext _ _ ?_)
    intro x
    change auto p D b • x = auto p D g • x
    apply (p.atPoint C).injective
    rw [auto_move,auto_move]
    exact hb x
  exact h.continuous

theorem rep_cont : Continuous (rep a p D) := a.symm.continuous.comp (gen_cont p D)

def sheet : Sheet (rep a p D) (germs a P p) c :=
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  {
  element i := D.coordinate (p.atPoint i.C i.x) i.z
  mark := D.mark
  above := D.above
  germs i := D.mark_at (p.atPoint i.C i.x) i.z
  move g i := by
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    change g (D.coordinate (p.atPoint i.C i.x) i.z) =
      D.coordinate (p.atPoint i.C (a (rep a p D g) • i.x)) i.z
    rw [on_fibre,D.move]
  detects g h hg := by
    letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
    apply a.injective
    ext C x
    apply (p.atPoint C).injective
    exact D.faithful (fun v ↦ hg ⟨C,x,v⟩)

  }
theorem no_branch : (sheet a p D).Split := by
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  intro u hu j hj i
  exact D.splits hu j hj (p.atPoint i.C i.x) i.z

theorem supply : Supplied Γ (germs a P p) := by
  intro r hr hn
  obtain ⟨D⟩ := frame_exists P U hn hr
  exact ⟨_,sheet a p D,no_branch a p D,rep_cont a p D⟩

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

variable {P} (D : DiscFrame U P c)

theorem through (Q : Spot b t) (ht : t^m ≠ 1) (h : ‖Q.location‖ < ‖c‖) :
    ∃ p' : Path U ht, (sheet a p D).Branch (Q.location / c) (germs a Q p') := by
  letI := (U.evaluate (initial k m)).toRingHom.toAlgebra
  letI := (U.evaluate ht).toRingHom.toAlgebra
  have e : c * (Q.location / c) = Q.location := mul_div_cancel₀ _ D.nz
  have hn : ‖Q.location / c‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr D.nz)).mpr h
  have hd : ‖c * (Q.location / c)‖ < 1 := by rw [e];exact Q.close
  have he : ∀ r, (Q.origin U ht).base r = expansion hd (baseMap b U r) := by
    have he' (x y : K) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (e : x = y) :
        expansion hx = expansion hy := by subst x;rfl
    intro r
    exact DFunLike.congr_fun (he' Q.location _ Q.close hd e.symm) _
  obtain ⟨J⟩ := D.step_exists hn hd he
  let p' : Path U ht := {
    atPoint := fun C ↦ (p.atPoint C).trans J.slide
    natural := by
      intro B C f x
      change J.slide (p.atPoint C _) = push f (J.slide (p.atPoint B x))
      rw [p.natural]
      exact J.natural (show C.A →ₐ[U.R] B.A from f) (p.atPoint B x) }
  refine ⟨p',J.depth,J.label,J.action,?_⟩
  intro i
  exact J.image (p.atPoint i.C i.x) i.z

def transition (p q : Path U ht) : Aut (fibre U) :=
  NatIso.ofComponents (fun C ↦ FintypeCat.equivEquivIso
    ((p.atPoint C).trans (q.atPoint C).symm)) (by
      intro B C f
      apply FintypeCat.hom_ext
      intro x
      apply (q.atPoint C).injective
      change q.atPoint C ((q.atPoint C).symm (p.atPoint C ((fibre U).map f x))) =
        q.atPoint C ((fibre U).map f ((q.atPoint B).symm (p.atPoint B x)))
      rw [Equiv.apply_symm_apply,p.natural,q.natural,Equiv.apply_symm_apply])

theorem trans_at (p q : Path U ht) (C : CoverOn U) (x : (fibre U).obj C) :
    q.atPoint C (transition p q • x) = p.atPoint C x := (q.atPoint C).apply_symm_apply _

theorem commute (p q : Path U ht) (g : GK H) :
    transition p q * p.sectionMap g = q.sectionMap g * transition p q := by
  ext C x
  change (transition p q * p.sectionMap g) • x = (q.sectionMap g * transition p q) • x
  rw [mul_smul,mul_smul]
  apply (q.atPoint C).injective
  apply points_equal
  intro v
  rw [trans_at,Path.evaluate,Path.evaluate,trans_at]

theorem conjugate (p q : Path U ht) :
    ∃ d : Γ, ∀ g, Paths.via a p g = d * Paths.via a q g * d⁻¹ := by
  refine ⟨a.symm (transition q p),fun g ↦ ?_⟩
  apply a.injective
  rw [map_mul,map_mul,map_inv,Paths.along_path,Paths.along_path,
    a.apply_symm_apply,commute,mul_inv_cancel_right]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

variable {b : k →+* K} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U))

variable (P : Spot b (0:k)) (p : Path U (initial k m)) {c : K}

open BUFM.Sen BUFM.Sen.Rational
universe w₁
variable {S : Type w} [Group S] [TopologicalSpace S]
    [ContinuousInv S] [ContinuousMul S] [CompactSpace S]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : BUFM.Sen.Action S K}
    {χ : S →* ℚ_[ℓ]} {ε : S → ℤ_[ℓ]} {V : OpenSubgroup S} {d₀ : ℝ}
    {ι : Type w₁} [Fintype ι] [DecidableEq ι]

theorem compatible_arithmetic (V : Spot b t) (q : Path U ht)
    (s : K →+* K) (g : GK H) (hg : ∀ x, V.embed (actOn g x) = s (V.embed x))
    (i : Label a) : germs a V q (Paths.via a q g • i) = PowerSeries.map s (germs a V q i) := by
  have he (z : H) : s (V.embed (algebraMap H (AlgebraicClosure H) z)) =
      V.embed (algebraMap H (AlgebraicClosure H) z) := by rw [← hg,AlgEquiv.commutes]
  apply arithmetic a V q s _ (he t) g hg i
  intro r
  rw [← V.same,IsScalarTower.algebraMap_apply k H (AlgebraicClosure H),he]

/-- Simultaneous ordinary specialization for the marked affine line.
One conjugating element works for the entire decomposition group. -/
theorem specialized [CompactSpace Γ] (j : Scalars L ℓ) (cyc : Cyclo L ε)
    (R : Roots K ℓ) (hz : R.z ∈ L.K V) (hd : 0 ≤ d₀) (hA : L.Approx d₀)
    (hχ : Continuous χ) (hinf : (Set.range χ).Infinite) (hc : ∀ s, χ s = ↑(ε s))
    (M : ℕ) (σ : S → GK k)
    (hσ : ∀ s x, P.embed (actOn (σ s) x) = law L s (P.embed x))
    (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ) (hn : ∀ i, n i ≤ M)
    (hρ : ∀ i j, Continuous (fun g ↦ Motion.delta ρ g i j))
    (he : ∀ s i j, χ s ^ n i * ρ (Paths.via a p (σ s)) i j = (1 : Matrix ι ι ℚ_[ℓ]) i j) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} (Q : Spot b t), ‖Q.location‖ < ‖(ℓ:K)^N‖ →
        ∀ q : Path U ht, ∃ d : Γ,
        ∀ (s : K →+* K) (hiso : ∀ x, ‖s x‖ = ‖x‖) (g : GK H) (r : GK k),
          (∀ x, Q.embed (actOn g x) = s (Q.embed x)) →
          (∀ x, P.embed (actOn r x) = s (P.embed x)) →
          (∀ i j, i ≠ j → ρ (Paths.via a p r) i j = 0) →
          ∀ i j, n j ≤ n i → ρ (d * Paths.via a q g * d⁻¹) i j = ρ (Paths.via a p r) i j := by
  obtain ⟨N,hN⟩ := Local.ordinary j cyc R hz hd hA hχ hinf hc M
    (fun s ↦ Paths.via a p (σ s)) (supply a p (P:=P))
    (fun s ↦ compatible_arithmetic a P p (law L s) (σ s) (hσ s))
    (open_germ a p P) (regular_germ a P p) ρ n hn hρ he
  have hp₀ := pow_ne_zero N (show (ℓ:K) ≠ 0 by exact_mod_cast hℓ.out.ne_zero)
  have hp₁ : ‖(ℓ:K)^N‖ ≤ 1 := by
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rw [← map_natCast j.val,j.norm,padicNormE.norm_p]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.out.one_lt)).le
  obtain ⟨D⟩ := frame_exists P U hp₁ hp₀
  refine ⟨N,?_⟩
  intro H _ _ _ t ht Q hQ q
  obtain ⟨q',hb⟩ := through a p D Q ht hQ
  obtain ⟨d,hg⟩ := conjugate a q' q
  refine ⟨d,?_⟩
  intro s hiso g r h₁ h₂ h₃
  rw [← hg]
  refine hN hp₀ le_rfl (sheet a p D) hb s hiso ?_ _ _
    (compatible_arithmetic a P p (s) r h₂)
    (compatible_arithmetic a Q q' (s) g h₁) h₃
  rw [mul_div_cancel₀ _ hp₀,Spot.location,← h₁,AlgEquiv.commutes]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.specialized

