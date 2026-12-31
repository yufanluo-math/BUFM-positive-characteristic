import PencilHorizonAtlas

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

theorem frequent_axis : ∃ᶠ z in 𝓝[≠] (0:ℂ), axis z := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨V,hV,e⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hV
  let z : ℝ := δ / 2
  have hz : 0 < z := half_pos hδ
  refine ⟨z,e ⟨h ?_,Complex.ofReal_ne_zero.mpr hz.ne'⟩,z,hz,rfl⟩
  rw [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hz.le]
  exact half_lt_self hδ

theorem axis_unique {x y : E} (hx : Expansion f x) (hy : Expansion g y)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), axis z → f z = g z) : x = y := by
  have h := hx.sub hy
  apply sub_eq_zero.mp
  by_contra hxy
  obtain ⟨a,b,ha,_,hb,hc,ht⟩ := h
  have hn := nonvanishing ha (hc ▸ (mul_ne_zero hxy hb))
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := (frequent_axis.and_eventually (he.and (ht.and hn))).exists
  dsimp only at h₂
  exact h₃ (by rw [h₂,h₁ hz,sub_self,zero_mul])

theorem positive_principal (hz : axis z) : principal n (z^n) = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [principal,←ofReal_pow,←ofReal_log (pow_pos hx _).le,Real.log_pow,ofReal_mul,
    ofReal_natCast,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    ←ofReal_exp,Real.exp_log hx]

omit [NeZero k] in
theorem expand_inverse : Expansion (inverse k) ((embed X ^ k)⁻¹) := by
  have h : Expansion (fun z : ℂ => z^k) (embed X ^ k) := Expansion.id.pow k
  obtain ⟨a,b,ha,hb,hn,he,hf⟩ := h
  have hw : embed X ^ k ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ faithful).mpr X_ne_zero)
  refine ⟨b,a,hb,ha,?_,?_,?_⟩
  · rw [he];exact mul_ne_zero hw hn
  · rw [he,inv_mul_cancel_left₀ hw]
  filter_upwards [hf,self_mem_nhdsWithin] with z hz h
  rw [hz,inverse,inv_mul_cancel_left₀ (pow_ne_zero _ h)]


end Horizon
end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

theorem nz (hz : axis z) : z ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact Complex.ofReal_ne_zero.mpr hx.ne'

def rot (n r : ℕ) : ℂˣ := ((root n)^r)⁻¹

theorem rot_pow (r : ℕ) (z : ℂ) : ((rot n r).val * z)^n = z^n := by
  rw [mul_pow,rot,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,inv_pow,←pow_mul,
    mul_comm r,pow_mul,root_pow,one_pow,inv_one,one_mul]

theorem rot_line (r : ℕ) (z : ℂ) :
    inverse k ((rot (m*k) r).val * z) = ray m (r:ZMod m) * inverse k z := by
  rw [inverse,mul_pow,mul_inv,rot,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
    inv_pow,inv_inv,←pow_mul,mul_comm r,pow_mul,root_power,ray_nat,inverse]

namespace Atlas
variable (B : Atlas σ p U V)

theorem rot_index (hσ : turn σ ^ (m*k) = 1) (r : ℕ) (x : S) (hz : axis z) :
    belowIndex (σ:=σ) k x ((rot (m*k) r).val * z) = (turn σ ^ r) (x,0) := by
  let a := (root (m*k)).val
  have hr : principal (m*k) (((rot (m*k) r).val * z)^(m*k)) /
      ((rot (m*k) r).val * z) = a ^ r := by
    rw [rot_pow,positive_principal hz,rot,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
      mul_comm _ z,←div_div,div_self (nz hz),one_div,inv_inv]
  have hw : (a ^ r)^(m*k) = 1 := by
    unfold a
    rw [←pow_mul,mul_comm r,pow_mul,root_pow,one_pow]
  rw [belowIndex,locate,tag,lower,hr,same_power hσ (exp_pow hw)]

theorem rot_value (hσ : turn σ ^ (m*k) = 1) (r : ℕ) (x : S) (hz : axis z) :
    B.branch k x ((rot (m*k) r).val * z) =
    B.outer (r:ZMod m) (ray m (r:ZMod m) * inverse k z) (((turn σ)^r) (x,0)).1 := by
  rw [branch,rot_pow,if_pos (axis_pow hz _),rot_index hσ r x hz,turn_snd,rot_line]

theorem positive_value (hσ : turn σ ^ (m*k) = 1) (x : S) (hz : axis z) :
    B.branch k x z = B.outer 0 (inverse k z) x := by
  simpa only [rot,pow_zero,inv_one,Units.val_one,one_mul,Nat.cast_zero,ray,ZMod.val_zero,
    Equiv.Perm.one_apply] using B.rot_value hσ 0 x hz

end Atlas


end Horizon
end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

variable (hm : 1 < m)

def value (hσ : turn σ ^ (m*k) = 1) (x : S) : A →+* E :=
  evaluate (regular B h hm hσ x)

theorem resolves (hσ : turn σ ^ (m*k) = 1) (x : S) (a : A) :
    Expansion (fun z => h.j (B.branch k x z) a) (value B h hm hσ x a) :=
  evaluate_value _ _

theorem scaled (hσ : turn σ ^ (m*k) = 1) (r : ℕ) (x : S) (a : A) :
    Expansion (fun z => h.j (B.branch k x ((rot (m*k) r).val * z)) a)
      (spin (rot (m*k) r) (value B h hm hσ x a)) :=
  (resolves B h hm hσ x a).scale _

theorem value_const (hσ : turn σ ^ (m*k) = 1) (x : S) (c : K) :
    value B h hm hσ x (algebraMap K A c) = scalar (β c) := by
  exact ((resolves B h hm hσ x _).iff (Expansion.const _)).mpr
    (Eventually.of_forall fun _ => h.base _ c)

theorem value_point (hσ : turn σ ^ (m*k) = 1) (x : S) :
    value B h hm hσ x (coord K R A) = (embed X ^ k)⁻¹ := by
  apply ((resolves B h hm hσ x _).iff expand_inverse).mpr
  filter_upwards [close] with z hz
  rw [h.proj,B.projected hz.1 hz.2.1]

theorem value_refine (hσ : turn σ ^ (m*k) = 1) (r : ℕ) [NeZero r]
    (hσ' : turn σ ^ (m*(k*r)) = 1) (x : S) (a : A) :
    value B h hm hσ' x a = substPower r (value B h hm hσ x a) := by
  apply axis_unique (resolves B h hm hσ' x a) ((resolves B h hm hσ x a).substitute r)
  filter_upwards with z
  intro hz
  rw [B.positive_value hσ' x hz,B.positive_value hσ x (axis_pow hz _),inverse,inverse,
    ←pow_mul,mul_comm r]

theorem finite_const (hσ : turn σ ^ (m*k) = 1) (x : S) (a : A)
    (hc : Continuous fun y => h.j y a) (ha : (Set.range fun y => h.j y a).Finite) :
    value B h hm hσ x a = scalar (h.j (B.start x) a) := by
  apply axis_unique (resolves B h hm hσ x a) (Expansion.const _)
  haveI := B.region.front.pu
  haveI := B.region.front.pv
  filter_upwards [close] with z hz
  intro he
  rw [B.positive_value hσ x he]
  have hf : inverse k z ∈ V 0 := by
    have e := B.side_mem (k:=k) hz.1 hz.2.1 (axis_pow he _) x
    have hu := Atlas.rot_index hσ 0 x he
    simp only [rot,pow_zero,inv_one,Units.val_one,one_mul,Equiv.Perm.one_apply] at hu
    rw [hu] at e
    exact e
  rw [Atlas.outer,total_val hf]
  obtain ⟨u,v,hu⟩ := B.below 0 x
  exact (finite_constant hc ha (B.side 0 x) _ v).trans
    ((congrArg (fun y => h.j y a) hu.symm).trans ((finite_constant hc ha (B.main x) u _).trans
      (congrArg (fun y => h.j y a) (B.marked x))))


end Horizon
end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

variable (hm : 1 < m)

variable [Module.Finite R A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A]
    [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]

theorem value_inj (hσ : turn σ ^ (m*k) = 1) : Injective (value B h hm hσ) := by
  intro x y he
  letI := Module.Finite.finiteType (R:=R) A
  have hh := evaluate_equal R (regular B h hm hσ x) (regular B h hm hσ y) (by
    filter_upwards [close] with z hz
    refine over_eq (R:=R) ((Polynomial.X : K[X])^m - 1)
      (fun a => (h.base _ a).trans (h.base _ a).symm) ?_
    rw [h.proj,h.proj,B.projected hz.1 hz.2.1,B.projected hz.1 hz.2.1]) he
  obtain ⟨z,hz,ht⟩ := (close.and hh).exists
  exact B.one_to_one hz.1 hz.2.1 (h.inj ht)

include m in
omit [NeZero m] in
theorem point_injective (q : R →+* E) (hc : ∀ a, q (algebraMap K R a) = scalar (β a))
    (hx : q (algebraMap K[X] R Polynomial.X) = (embed X ^ k)⁻¹) : Injective q := by
  letI := scalar.toAlgebra
  let ξ : E := (embed X ^ k)⁻¹
  have ht : Transcendental ℂ ξ := by
    intro h
    obtain ⟨a,ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k:=ℂ) (K:=integralClosure ℂ E) |>.2 (⟨ξ,h.isIntegral⟩ : integralClosure ℂ E)
    have e : scalar a = ξ := congrArg Subtype.val ha
    have hh : parameter k = scalar (1 - a⁻¹) := by
      rw [parameter,map_sub,map_one,map_inv₀,e,show ξ = (embed X ^ k)⁻¹ from rfl,inv_inv]
    exact parameter_nonscalar _ hh
  let j := algebraMap K[X] R
  have hp : q.comp j = ((Polynomial.aeval ξ : ℂ[X] →ₐ[ℂ] E).toRingHom).comp
      (Polynomial.mapRingHom β) := by
    apply Polynomial.ringHom_ext
    · intro a
      change q (algebraMap K[X] R (algebraMap K K[X] a)) =
        Polynomial.aeval ξ (Polynomial.map β (Polynomial.C a))
      rw [←IsScalarTower.algebraMap_apply,hc,Polynomial.map_C,Polynomial.aeval_C];rfl
    change q _ = Polynomial.aeval ξ (Polynomial.map β Polynomial.X)
    rw [hx,Polynomial.map_X,Polynomial.aeval_X]
  have hi : Injective (q.comp j) := by
    rw [hp]
    exact (transcendental_iff_injective.mp ht).comp (Polynomial.map_injective _ β.injective)
  refine (injective_iff_map_eq_zero q).mpr fun r hr => ?_
  obtain ⟨s,hs⟩ := IsLocalization.surj (Submonoid.powers ((Polynomial.X:K[X])^m-1)) r
  have h := (injective_iff_map_eq_zero _).mp hi s.1 (by
    rw [RingHom.comp_apply,show j = algebraMap K[X] R from rfl,←hs,map_mul,hr,zero_mul])
  apply (IsLocalization.map_units R s.2).mul_right_cancel
  rw [hs,h,map_zero,zero_mul]


end Horizon
end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.Horizon.value_inj
#print axioms BUFM.PoleProof.Branch.Horizon.value_refine
