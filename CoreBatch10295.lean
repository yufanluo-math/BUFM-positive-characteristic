import CoreBatch10289
import CoreBatch00209
import CoreBatch00198
import BUFM.FiniteInertiaSupport
import CoreBatch00742


-- Positive.MonomialReductions
section




/-! # Continuity, residual reduction and integral polarization for the monomial lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open Filter
variable (s : Section σ c o)

def redRing (k : Type u) [Field k] [CharP k ℓ] : ℤ_[ℓ] →+* k :=
  (ZMod.castHom (show ℓ ∣ ℓ ^ 1 by simp) k).comp (toZModPow 1)

omit [NumberField K] [Finite k] in
theorem reduction (θ : σ.ker →* ℤ_[ℓ]ˣ) (g : GK K) :
    GeneralLinearGroup.map (redRing k) (Integral.induce s θ g) =
      s.induce (reduceChar k θ) g := by
  apply Units.ext
  ext i j
  change redRing k (if i = σ g j then (θ (s.shift g j)).val else 0) =
    if i = σ g j then _ else _
  split
  · rfl
  · exact map_zero _

omit [NumberField K] in
theorem Algebraic.continuous (a : Algebraic σ c o θ) (m : ℕ) :
    IsLocallyConstant fun g ↦ (toZModPow m).mapMatrix (Integral.induce s θ g).val := by
  haveI := top_group (K := K)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [a.openKer.eventually_eq g,eventually_all.mpr fun i : ι ↦
    ((finite_levels a.cont m).comp_continuous (s.cont_shift a.openKer i)).eventually_eq g]
    with y hy he
  ext i j
  change toZModPow m (if i = σ y j then (θ (s.shift y j)).val else 0) =
    toZModPow m (if i = σ g j then (θ (s.shift g j)).val else 0)
  rw [hy]
  split
  · exact he j
  · rfl

theorem Algebraic.polarization (a : Algebraic σ c o θ) (he : Even (Fintype.card ι)) :
    let χ := normPower ℓ (Fintype.card ι) K
    let T := Integral.induce s θ
    let J := Integral.pairing s χ
    J.valᵀ = -J.val ∧ ∀ g, (T g).valᵀ * J.val * (T g).val = (χ g).val • J.val := by
  apply Integral.alternating s _ a.dual
  obtain ⟨φ,hφ⟩ := a.infinity
  have hc : epsilon K ℓ c = -1 := Units.ext (hφ.cyclo ℓ)
  change epsilon K ℓ c ^ ((1:ℤ) - Fintype.card ι) = -1
  rw [hc,odd_signed_power he]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.MonomialConductor
section




/-! # The finite support of the induced integral representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open Filter
variable (s : Section σ c o)

omit [NumberField K] [Fintype ι] [LinearOrder ι] in
theorem Section.conjugate_shift (x : σ.ker) (i : ι) :
    (s.shift x.val i).val = (s.rep i)⁻¹ * x.val * s.rep i := by
  simp only [Section.shift,MonoidHom.mem_ker.mp x.prop,Equiv.Perm.one_apply]

theorem Algebraic.ramification (a : Algebraic σ c o θ) :
    ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, Primes.Unramified (Integral.induce s θ) v := by
  let H : OpenNormalSubgroup (GK K) := ⟨⟨σ.ker, a.openKer.isOpen_fiber 1⟩,σ.normal_ker⟩
  obtain ⟨S,hS,h⟩ := InertialSupport.support H
  obtain ⟨B,hB,hb⟩ := a.finite
  refine ⟨_,hS.union (RationalSet.finite K hB),?_⟩
  intro v hv w hw g hg
  let x : σ.ker := ⟨g,h v (fun u ↦ hv (Or.inl u)) w hw g hg⟩
  have he (i : ι) : θ (s.shift x.val i) = 1 := by
    apply hb v (fun u ↦ hv (Or.inr u)) _ (moved_above hw (s.rep i))
    rw [s.conjugate_shift]
    exact move_inertia (fun _ ↦ Iff.rfl) hg
  apply Units.ext
  change (Integral.induce s θ x.val).val = (1 : Matrix ι ι ℤ_[ℓ])
  rw [Integral.diagonal_at]
  simp only [he,Units.val_one,Matrix.diagonal_one]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.MonomialAtSplitPrimes
section


/-! # Diagonal characters at the auxiliary coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open Filter
variable (s : Section σ c o)

variable {w : RootIdeal K} {v : Place K}

def SplitCharacters (ℓ : ℕ) [Fact ℓ.Prime] (T : GK K →* GL ι ℤ_[ℓ]) (w : RootIdeal K) :
    Prop :=
  ∃ (a : ι ≃ Fin (Fintype.card ι)) (ξ : ι → decomp w →* ℤ_[ℓ]ˣ),
    (∀ i g, InertiaAt w g.val → ξ i g = 1) ∧
    ∀ g : decomp w, (T g.val).val =
      Matrix.diagonal fun i ↦ (ξ i g * (epsilon K ℓ g.val)⁻¹ ^ (a i).val).val

omit [NumberField K] [Fintype ι] [LinearOrder ι] in
def localIndex (h : decomp w ≤ σ.ker) (i : ι) : decomp w →* σ.ker where
  toFun g := s.shift g.val i
  map_one' := s.shift_id i
  map_mul' g y := by
    rw [Subgroup.coe_mul,s.shift_mul, MonoidHom.mem_ker.mp (h y.prop)]
    rfl

omit [NumberField K] in
theorem Algebraic.split_at (a : Algebraic σ c o θ) (hv : Primes.below v = ℓ)
    (hw : Above w v) : SplitCharacters ℓ (Integral.induce s θ) w := by
  have hm : decomp w ≤ σ.ker := fun g hg ↦ a.split v hv w hw g hg
  obtain ⟨e,he⟩ := a.powers v hv w hw
  let b := (epsilon K ℓ).comp (decomp w).subtype
  let ξ (i : ι) := (θ.comp (localIndex s hm i)) * b ^ (e i).val
  refine ⟨e,ξ,fun i g hg ↦ ?_,fun g ↦ ?_⟩
  · let x : σ.ker := ⟨g.val,hm g.prop⟩
    have ht : θ (s.shift g.val i) = (epsilon K ℓ g.val)⁻¹ ^ (e i).val := by
      have h := he (s.rep i) x hg (s.shift x.val i) (s.conjugate_shift x i)
      rw [s.above] at h
      exact h
    change θ (s.shift g.val i) * b g ^ (e i).val = 1
    rw [ht,inv_pow]
    exact inv_mul_cancel _
  let x : σ.ker := ⟨g.val,hm g.prop⟩
  rw [Integral.diagonal_at s θ x]
  apply congrArg Matrix.diagonal
  funext i
  change _ = (θ (s.shift x.val i) * b g ^ (e i).val * (b g)⁻¹ ^ (e i).val).val
  rw [inv_pow,mul_inv_cancel_right]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.IndexCosets
section


/-! # Identifying the inducing cosets with the finite cyclic quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
variable (s : Section σ c o)

open scoped Classical
omit [NumberField K] [Fintype ι] [LinearOrder ι]

include s in
theorem equal_at_origin {x y : GK K} (h : σ x o = σ y o) : σ x = σ y := by
  have hi : σ (y⁻¹ * x) o = o := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,h,Equiv.Perm.inv_apply_self]
  have hh := s.orbit.free _ hi
  rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hh

def index : σ.range ≃ ι where
  toFun x := x.val o
  invFun i := σ.rangeRestrict (s.rep i)
  left_inv := by
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (s.equal_at_origin (s.above _))
  right_inv := s.above

def representative (x : σ.range) := s.rep (s.index x)

theorem represents (x : σ.range) : σ.rangeRestrict (s.representative x) = x :=
  s.index.symm_apply_apply x

theorem index_mul (x y : σ.range) : s.index (x*y) = x.val (s.index y) := rfl

include s in
theorem fixed_iff (x : GK K) (i : ι) : σ x i = i ↔ σ x = 1 := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]; rfl⟩
  obtain ⟨y,rfl⟩ := s.orbit.transitive i
  have ht := DFunLike.congr_fun (s.orbit.commute x y) o
  apply s.orbit.free
  exact (σ y).injective (ht.symm.trans h)
end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TraceOfConjugates
section


/-! # Traces on the inducing kernel extended by zero -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open scoped Classical

def summand (θ : σ.ker →* ℤ_[ℓ]ˣ) (g t : GK K) : ℤ_[ℓ] :=
  if h : g ∈ σ.ker then (θ ⟨_,σ.normal_ker.conj_mem' _ h t⟩).val else 0

omit [NumberField K] in
theorem same_summand (θ : σ.ker →* ℤ_[ℓ]ˣ) (g : GK K) {x y : GK K}
    (hxy : σ x = σ y) : summand θ g x = summand θ g y := by
  by_cases h : g ∈ σ.ker
  · let t : σ.ker := ⟨y⁻¹ * x,by rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,inv_mul_cancel]⟩
    let a : σ.ker := ⟨_,σ.normal_ker.conj_mem' _ h y⟩
    have he : (⟨_,σ.normal_ker.conj_mem' _ h x⟩ : σ.ker) = t⁻¹ * a * t := by
      apply Subtype.ext
      change x⁻¹ * g * x = (y⁻¹ * x)⁻¹ * (y⁻¹ * g * y) * (y⁻¹ * x)
      group
    rw [summand,summand,dif_pos h,dif_pos h,he,map_mul,map_mul,map_inv,
      mul_comm _ (θ t),← mul_assoc,mul_inv_cancel,one_mul]
  simp only [summand,dif_neg h]

omit [NumberField K] in
theorem shift_summand (θ : σ.ker →* ℤ_[ℓ]ˣ) (g x y : GK K) :
    summand θ (x⁻¹ * g * x) y = summand θ g (x * y) := by
  by_cases h : g ∈ σ.ker
  · have ht := σ.normal_ker.conj_mem' _ h x
    rw [summand,summand,dif_pos ht,dif_pos h]
    congr 2
  have ht : x⁻¹ * g * x ∉ σ.ker := by
    intro he
    exact h (by simpa [mul_assoc] using σ.normal_ker.conj_mem _ he x)
  simp only [summand,dif_neg h,dif_neg ht]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TowerBranchTrace
section


/-! # The two terminal trace functions in the induction tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
variable (s : Section σ c o)

open scoped Classical
omit [NumberField K]

variable (θ : σ.ker →* ℤ_[ℓ]ˣ)

def branch (U : Subgroup σ.range) (g : GK K) : ℤ_[ℓ] :=
  ∑ x : U, summand θ g (s.representative x.val)

theorem starting (g : σ.ker) : s.branch θ ⊥ g.val = (θ g).val := by
  unfold branch
  refine (Finset.sum_eq_single default (fun _ _ hi ↦
    (hi (Subsingleton.elim _ _)).elim) ?_).trans ?_
  · simp
  have he : σ (s.representative ((default : (⊥ : Subgroup σ.range))).val) = σ 1 := by
    have hx : (default : (⊥ : Subgroup σ.range)).val = 1 := Subgroup.mem_bot.mp (Subtype.prop _)
    rw [hx, map_one]
    exact congrArg Subtype.val (s.represents 1)
  rw [same_summand θ _ he, summand,dif_pos g.prop]
  apply congrArg (fun x ↦ (θ x).val)
  exact Subtype.ext (by simp)

theorem final (g : GK K) : s.branch θ ⊤ g = (Integral.induce s θ g).val.trace := by
  let e := (Subgroup.topEquiv (G:=σ.range)).toEquiv.trans s.index
  rw [branch,Matrix.trace,← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  change summand θ g (s.rep (e x)) = (Integral.induce s θ g).val (e x) (e x)
  by_cases h : g ∈ σ.ker
  · let u : σ.ker := ⟨g,h⟩
    rw [Integral.diagonal_at s θ u,Matrix.diagonal_apply,if_pos rfl,summand,dif_pos h]
    apply congrArg (fun x ↦ (θ x).val)
    exact Subtype.ext (s.conjugate_shift u _).symm
  have he : e x ≠ σ g (e x) := fun u ↦ h ((s.fixed_iff g _).mp u.symm)
  simp only [summand,dif_neg h,Integral.col,Integral.columns,Matrix.of_apply,if_neg he]

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TraceInStages
section


/-! # Induction in stages for power traces, without division by a group order -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
variable (s : Section σ c o)

open scoped Classical
omit [NumberField K]

variable (θ : σ.ker →* ℤ_[ℓ]ˣ)

theorem trace_sum {W U : Subgroup σ.range} (h : W ≤ U) (g : GK K) :
    ∑ x : U, s.branch θ W ((s.representative x.val)⁻¹ * g * s.representative x.val) =
      (Nat.card W : ℤ_[ℓ]) * s.branch θ U g := by
  let f (x : U) := summand θ g (s.representative x.val)
  have he (y : W) :
      (∑ x : U, summand θ ((s.representative x.val)⁻¹ * g * s.representative x.val)
        (s.representative y.val)) = s.branch θ U g := by
    let z : U := ⟨y.val,h y.prop⟩
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight z) f)
    apply Finset.sum_congr rfl
    intro x _
    rw [shift_summand]
    apply same_summand
    exact congrArg Subtype.val
      (show σ.rangeRestrict (s.representative x.val * s.representative y.val) =
        σ.rangeRestrict (s.representative (x.val * y.val)) by
        rw [map_mul,s.represents,s.represents,s.represents])
  simp only [branch] at he ⊢
  rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducingLabels
section



/-! # Labelling the split coefficient places throughout the cyclic tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


structure PointAt (K : Type u) [Field K] (ℓ : ℕ) where
  v : Place K
  w : RootIdeal K
  char : Primes.below v = ℓ
  above : Above w v

theorem pointAt (K : Type u) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (PointAt K ℓ) := by
  obtain ⟨v,hv⟩ := RationalSet.exists_place K ℓ
  obtain ⟨w,hw⟩ := prime_above v
  exact ⟨v,w,hv,hw⟩

abbrev Labelling (K : Type u) [Field K] (ℓ n : ℕ) :=
  PointAt K ℓ → GK K → Set (Fin n)

variable {a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι)}

omit [NumberField K] [LinearOrder ι] in
theorem Algebraic.labels (h : Algebraic σ c o θ) :
    ∃ a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι), ∀ (v : PointAt K ℓ) (g : GK K) (x : σ.ker),
      InertiaAt v.w x.val → ∀ y : σ.ker, y.val = g⁻¹ * x.val * g →
        θ y = (epsilon K ℓ x.val)⁻¹ ^ (a v (σ g o)).val := by
  choose a ha using fun v : PointAt K ℓ ↦ h.powers v.v v.char v.w v.above
  exact ⟨a,ha⟩

namespace Section

def labels (s : Section σ c o) (a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι))
    (U : Subgroup σ.range) : Labelling K ℓ (Fintype.card ι) :=
  fun v g ↦ {j | ∃ x : σ.range, x ∈ U ∧ a v (σ g (s.index x)) = j}

variable (s : Section σ c o)
omit [NumberField K] [LinearOrder ι] [Fact ℓ.Prime]

theorem below (v : PointAt K ℓ) (g : GK K) :
    s.labels a ⊥ v g = {a v (σ g o)} := by
  ext j
  change (∃ x : σ.range, x ∈ (⊥ : Subgroup σ.range) ∧ a v (σ g (s.index x)) = j) ↔ _
  simp only [Subgroup.mem_bot,exists_eq_left, Set.mem_singleton_iff]
  exact eq_comm

theorem above_all (v : PointAt K ℓ) (g : GK K) : s.labels a ⊤ v g = Set.univ := by
  apply Set.eq_univ_of_forall
  intro j
  obtain ⟨x,hx⟩ := (s.index.trans ((σ g).trans (a v))).surjective j
  exact ⟨x,Subgroup.mem_top _,hx⟩

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.DisjointInducingWeights
section


/-! # Disjoint archimedean weights for the conjugates at every intermediate stage -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
variable (s : Section σ c o) (a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι))
    {U W : Subgroup σ.range}
omit [NumberField K] [LinearOrder ι] [Fact ℓ.Prime]

omit [Fintype ι] in
theorem translate (g : GK K) (x y : σ.range) :
    σ (g * s.representative x) (s.index y) = σ g (s.index (x*y)) := by
  have he : σ (s.representative x) = x.val := congrArg Subtype.val (s.represents x)
  rw [map_mul,Equiv.Perm.mul_apply,he,s.index_mul]

theorem disjoint (v : PointAt K ℓ) (g : GK K) {x : σ.range} (hx : x ∉ W) :
    Disjoint (s.labels a W v g) (s.labels a W v (g * s.representative x)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,h⟩
  rw [s.translate] at h
  have he := s.index.injective ((σ g).injective ((a v).injective h))
  apply hx
  rw [← mul_inv_cancel_right x z,he]
  exact W.mul_mem hy (W.inv_mem hz)

theorem total (h : W ≤ U) (v : PointAt K ℓ) (g : GK K) (j : Fin (Fintype.card ι)) :
    j ∈ s.labels a U v g ↔ ∃ x : U, j ∈ s.labels a W v (g * s.representative x.val) := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨⟨x,hx⟩,1,W.one_mem,by rw [s.translate,mul_one]; exact he⟩
  rintro ⟨x,y,hy,he⟩
  rw [s.translate] at he
  exact ⟨_,U.mul_mem x.prop (h hy),he⟩

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InductionSpectrum
section



/-! # A normalization of unitary cuspidal data for induction through a cyclic tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


/-- On the fixed field of H the unitary cuspidal representation is unramified
at all primes over ℓ. At the embedding represented by v and g its infinity
labels, in the convention of §3, are j - (n-1)/2 for j in a v g, without
multiplicities. The rank at each place is the size of this set. The function
f is zero off H, is continuous on H and gives the traces at every positive power of
almost all geometric Frobenii after undoing the unitary twist (n-1)/2. The shift is
kept fixed throughout the tower, independently of the intermediate rank. -/
structure InductionSpectrum.{a} where
  cusp : ∀ {K : Type a} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ),
    Subgroup (GK K) → (GK K → ℤ_[ℓ]) → Labelling K ℓ n → Prop

namespace InductionSpectrum
variable (D : InductionSpectrum.{u})

open scoped Classical

def byZero {H : Subgroup (GK K)} (ξ : H →* ℤ_[ℓ]ˣ) (g : GK K) : ℤ_[ℓ] :=
  if h : g ∈ H then (ξ ⟨g,h⟩).val else 0

/-- Degree one, global reciprocity for a locally algebraic character with
the specified purity and sign of the infinity exponents. -/
def rankOne : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {ℓ n : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (GK K)) [H.Normal] (c : GK K) (ξ : H →* ℤ_[ℓ]ˣ)
    (a : PointAt K ℓ → GK K → Fin n),
    RealBase K → 2 < ℓ → IsOpen (H : Set (GK K)) → c ∉ H → (∃ φ, RealLift φ c) →
    (∀ (φ : K →+* ℂ) (x : GK K), RealLift φ x → c⁻¹ * x ∈ H) →
    Continuous ((Units.coeHom ℤ_[ℓ]).comp ξ) →
    (∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
      ∀ l, Above l v → ∀ x : H, InertiaAt l x.val → ξ x = 1) →
    (∀ x y : H, y.val = c⁻¹ * x.val * c → ξ x * ξ y = normPower ℓ n K x.val) →
    (∀ v : PointAt K ℓ, decomp v.w ≤ H) →
    (∀ v g (x : H), InertiaAt v.w x.val →
      ∀ y : H, y.val = g⁻¹ * x.val * g → ξ y = (epsilon K ℓ x.val)⁻¹ ^ (a v g).val) →
    D.cusp ℓ n H (byZero ξ) (fun v g ↦ {a v g})

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.PrimeInduction
section


/-! # Prime cyclic automorphic induction in trace coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace InductionSpectrum

open scoped Classical

/-- Arthur--Clozel, Ch. III, §§4--5. Here W is the kernel in U of a nontrivial
map to a group of prime order. At a coefficient place the extension splits.
At a good place the trace formula is the sum over U/W of the conjugates
extended by zero. Summing over U instead multiplies this sum by #W.
The ranks, separation of distinct cosets and multiplicity formula
are required for every embedding in this application. -/
def prime (D : InductionSpectrum.{u}) : Prop :=
  ∀ {K X : Type u} [Field K] [NumberField K] [Group X] [Fintype X] [IsCyclic X]
    {ℓ n : ℕ} [Fact ℓ.Prime] (q : GK K →* X) (t : X → GK K)
    (U W : Subgroup X) {P : Type u} [CommGroup P] (d : U →* P)
    (f F : GK K → ℤ_[ℓ]) (a b : Labelling K ℓ n),
    RealBase K → 2 < ℓ → IsLocallyConstant q → (∀ x, q (t x) = x) →
    (∀ v : PointAt K ℓ, decomp v.w ≤ q.ker) →
    (Nat.card P).Prime → d ≠ 1 → W = d.ker.map U.subtype →
    D.cusp ℓ n (W.comap q) f a →
    (∀ v g, Nat.card ↥(a v g) = Nat.card W) →
    (∀ v g, Nat.card ↥(b v g) = Nat.card U) →
    (∀ v g (x y : U), x.val⁻¹ * y.val ∉ W →
      Disjoint (a v (g * t x.val)) (a v (g * t y.val))) →
    (∀ v g j, j ∈ b v g → Nat.card {x : U // j ∈ a v (g * t x.val)} = Nat.card W) →
    (∀ v g j, j ∈ b v g ↔ ∃ x : U, j ∈ a v (g * t x.val)) →
    (∀ g, ∑ x : U, f ((t x.val)⁻¹ * g * t x.val) = (Nat.card W : ℤ_[ℓ]) * F g) →
    D.cusp ℓ n (U.comap q) F b

structure CyclicLaws (D : InductionSpectrum.{u}) : Prop where
  one : D.rankOne
  step : D.prime

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RanksInInduction
section


/-! # Ranks and all translates of the archimedean labelling -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
variable (s : Section σ c o) (a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι))
    {U W : Subgroup σ.range}
omit [NumberField K] [LinearOrder ι] [Fact ℓ.Prime]


theorem rank_labels (U : Subgroup σ.range) (v : PointAt K ℓ) (g : GK K) :
    Nat.card ↥(s.labels a U v g) = Nat.card U := by
  let f : U → ↥(s.labels a U v g) := fun x ↦
    ⟨a v (σ g (s.index x.val)),x.val,x.prop,rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro x y h
    exact Subtype.ext (s.index.injective ((σ g).injective ((a v).injective (congrArg Subtype.val h))))
  rintro ⟨j,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem separate_cosets (v : PointAt K ℓ) (g : GK K) (x y : σ.range) (h : x⁻¹*y ∉ W) :
    Disjoint (s.labels a W v (g * s.representative x)) (s.labels a W v (g * s.representative y)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨z,hz,he⟩
  rw [s.translate,s.translate] at he
  have hh := s.index.injective ((σ g).injective ((a v).injective he))
  apply h
  rw [← mul_inv_cancel_right y z,hh,← mul_assoc,inv_mul_cancel_left]
  exact W.mul_mem hu (W.inv_mem hz)

end Section
end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InductionBottom
section


/-! # The rank-one input at the bottom of the cyclic tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
open scoped Classical
variable (s : Section σ c o) {D : InductionSpectrum.{u}}
    {a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι)}

omit [NumberField K] in
theorem zero_extension (θ : σ.ker →* ℤ_[ℓ]ˣ) :
    s.branch θ ⊥ = InductionSpectrum.byZero θ := by
  funext g
  by_cases h : g ∈ σ.ker
  · rw [InductionSpectrum.byZero,dif_pos h]
    exact s.starting θ ⟨g,h⟩
  simp [InductionSpectrum.byZero,h,branch,summand]

theorem rank_one (H : D.rankOne) (hK : RealBase K) (hℓ : 2 < ℓ) (h : Algebraic σ c o θ)
    (ha : ∀ (v : PointAt K ℓ) (g : GK K) (x : σ.ker), InertiaAt v.w x.val →
      ∀ y : σ.ker, y.val = g⁻¹ * x.val * g → θ y = (epsilon K ℓ x.val)⁻¹ ^ (a v (σ g o)).val) :
    D.cusp ℓ (Fintype.card ι) ((⊥ : Subgroup σ.range).comap σ.rangeRestrict)
      (s.branch θ ⊥) (s.labels a ⊥) := by
  have hb : (⊥ : Subgroup σ.range).comap σ.rangeRestrict = σ.ker := by
    exact σ.ker_rangeRestrict
  have hc : c ∉ σ.ker := by
    intro hh
    exact s.orbit.moved (by rw [show σ c = 1 from hh]; rfl)
  rw [hb,s.zero_extension,show s.labels a ⊥ = fun v g ↦ {a v (σ g o)} from
    funext fun v ↦ funext fun g ↦ s.below v g]
  refine H σ.ker c θ _ hK hℓ (h.openKer.isOpen_fiber 1) hc h.infinity ?_ h.cont
    h.finite h.dual ?_ ha
  · intro φ x hx
    rw [MonoidHom.mem_ker,map_mul,map_inv,h.cm φ x hx,inv_mul_cancel]
  exact fun v ↦ h.split v.v v.char v.w v.above

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.OrbitMultiplicity
section


/-! # Multiplicity under cyclic automorphic induction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
variable (s : Section σ c o) (a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι))
    {U W : Subgroup σ.range}
omit [NumberField K] [LinearOrder ι] [Fact ℓ.Prime]


theorem occurrences (h : W ≤ U) (v : PointAt K ℓ) (g : GK K) (j : Fin (Fintype.card ι))
    (hj : j ∈ s.labels a U v g) :
    Nat.card {x : U // j ∈ s.labels a W v (g * s.representative x.val)} = Nat.card W := by
  obtain ⟨r,hr,rfl⟩ := hj
  let f : W → {x : U // a v (σ g (s.index r)) ∈ s.labels a W v (g * s.representative x.val)} :=
    fun y ↦ ⟨⟨r*y.val⁻¹,U.mul_mem hr (U.inv_mem (h y.prop))⟩,y.val,y.prop,by
      rw [s.translate]
      simp⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro y z he
    have eq : r * y.val⁻¹ = r * z.val⁻¹ := congrArg (fun t ↦ t.val.val) he
    exact Subtype.ext (inv_injective (mul_left_cancel eq))
  rintro ⟨x,y,hy,he⟩
  rw [s.translate] at he
  have eq := s.index.injective ((σ g).injective ((a v).injective he))
  refine ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext ?_)⟩
  change r * y⁻¹ = x.val
  rw [← eq,mul_inv_cancel_right]

end Section
end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InductionAscent
section



/-! # Propagating cuspidality over a cyclic tower with a fixed normalization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
open scoped Classical
variable (s : Section σ c o) {D : InductionSpectrum.{u}}
    {a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι)}

theorem forward (H : D.prime) (hK : RealBase K) (hℓ : 2 < ℓ) (h : Algebraic σ c o θ)
    {U W : Subgroup σ.range} (series : CyclicTower.Series σ.range U W) :
    D.cusp ℓ (Fintype.card ι) (W.comap σ.rangeRestrict) (s.branch θ W) (s.labels a W) →
    D.cusp ℓ (Fintype.card ι) (U.comap σ.rangeRestrict) (s.branch θ U) (s.labels a U) := by
  induction series with
  | refl => exact id
  | trans _ _ IH JH => exact IH ∘ JH
  | @prime U P _ hp d =>
    by_cases hd : d = 1
    · have e : d.ker.map U.subtype = U := by
        rw [hd,MonoidHom.ker_one]
        ext x
        constructor
        · rintro ⟨y,_,rfl⟩
          exact y.prop
        exact fun hx ↦ ⟨⟨x,hx⟩,Subgroup.mem_top _,rfl⟩
      rw [e]
      exact id
    haveI := h.cyc
    have le : d.ker.map U.subtype ≤ U := by
      rintro _ ⟨y,_,rfl⟩
      exact y.prop
    have ho : IsLocallyConstant σ.rangeRestrict := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      exact ((IsLocallyConstant.iff_eventually_eq _).mp h.openKer g).mono
        (fun _ hi ↦ Subtype.ext hi)
    have hs (v : PointAt K ℓ) : decomp v.w ≤ σ.rangeRestrict.ker := by
      rw [MonoidHom.ker_rangeRestrict]
      exact h.split v.v v.char v.w v.above
    intro hh
    exact H σ.rangeRestrict s.representative U _ d _ _ _ _ hK hℓ ho s.represents hs hp hd
      rfl hh (s.rank_labels a _) (s.rank_labels a _)
      (fun v g x y hxy ↦ s.separate_cosets a v g x.val y.val hxy)
      (s.occurrences a le) (s.total a le) (s.trace_sum θ le)

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CuspidalInduction
section


/-! # The induced cusp form and all the labelled weights at the top of the tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace Section
open scoped Classical
variable (s : Section σ c o) {D : InductionSpectrum.{u}}
    {a : PointAt K ℓ → ι ≃ Fin (Fintype.card ι)}

theorem cuspidal (H : D.CyclicLaws) (hK : RealBase K) (hℓ : 2 < ℓ)
    (h : Algebraic σ c o θ) :
    D.cusp ℓ (Fintype.card ι) ⊤ (fun g ↦ (Integral.induce s θ g).val.trace)
      (fun _ _ ↦ Set.univ) := by
  haveI := h.cyc
  haveI := CyclicTower.soluble_of_cyclic σ.range
  have hs := CyclicTower.Series.soluble (MonoidHom.id σ.range) Function.injective_id
    (MonoidHom.id σ.range)
  rw [MonoidHom.ker_id,Subgroup.map_id,MonoidHom.range_eq_top.mpr
    (show Function.Surjective (MonoidHom.id σ.range) from Function.surjective_id)] at hs
  obtain ⟨a,ha⟩ := h.labels
  have ht := s.forward H.step hK hℓ h hs (s.rank_one H.one hK hℓ h ha)
  rw [Subgroup.comap_top,show s.branch θ ⊤ = _ from funext (s.final θ),
    show s.labels a ⊤ = fun _ _ ↦ Set.univ from
      funext fun v ↦ funext fun g ↦ s.above_all v g] at ht
  exact ht

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
