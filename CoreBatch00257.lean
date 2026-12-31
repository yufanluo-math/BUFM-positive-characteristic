import CoreBatch00250
import CoreBatch00248
import CoreBatch00244


-- Positive.ResidueMaps
section




/-! # Residue characters from the arithmetic choice of inertia -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Primes
variable {Z : MarkedSet p J} [Fact p.Prime]

/-- The residue-unit projection of local reciprocity, split by the
uniformizer corresponding to the specified Frobenius lift. -/
structure ResidueMaps (Z : MarkedSet p J) (P : Parameters J O p j) (L : J → Panel.Place.{u}) where
  card : ∀ k, Fintype.card (L k).K = P.q k
  r : ∀ k, decomp (Z.z k).w →* (L k).Kˣ
  lc : ∀ k, IsLocallyConstant (r k)
  norm : ∀ k g, g.val = (Z.b k).σ → r k g = 1
  onto : ∀ k x, ∃ g, InertiaAt (Z.z k).w g.val ∧ r k g = x

namespace ResidueMaps
variable (A : ResidueMaps Z P L)

abbrev unit (k : J) := A.r k (Z.b k).tau

omit [Fact p.Prime] in
theorem primitive (k : J) : Primitive p (A.unit k) := by
  obtain ⟨T⟩ := Z.tame k
  exact primitive_inertia T (A.r k) (A.lc k) (A.onto k)

include A in
omit [Fact p.Prime] in
theorem depth (k : J) : p^(2*j) ∣ Nat.card (L k).Kˣ := by
  rw [Nat.card_units,Nat.card_eq_fintype_card,A.card]
  exact (pow_dvd_pow p (by omega : 2*j ≤ 3*j)).trans (P.deep k)

def chars : Characters P L where
  card := A.card
  δ k := ((A.primitive k).retention (A.depth k)).choose
  onto k := cycle_onto ((A.primitive k).retention (A.depth k)).choose_spec.1

omit [Fact p.Prime] in
theorem character_unique (k : J) : ∃! f : (L k).Kˣ →* Component p j, f (A.unit k) = cycle p (2*j) :=
  (A.primitive k).retention (A.depth k)

theorem calibrated (k : J) : A.chars.δ k (A.unit k) = cycle p (2*j) :=
  ((A.primitive k).retention (A.depth k)).choose_spec.1

theorem kernel (k : J) (x : (L k).Kˣ) :
    A.chars.δ k x = 1 ↔ ∃ y, y^(p^(2*j)) = x := (A.primitive k).kernel (A.calibrated k) x

end ResidueMaps

end BUFM.Control.Panel

end
end


-- Positive.SplittingOfFiltrations
section


/-! # Counting each labelled filtration once after dividing out the coefficient multiplicity -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]
variable [Algebra K F] {I S J : Type u} [Fintype I] [Fintype S] [Fintype J] {n : ℕ}
    {B : S → Filtration F n} {U : Submodule F (Fin n → F)}


theorem split_intersection [FiniteDimensional K V] (P Q : Submodule K V)
    (e : (F ⊗[K] V) ≃ₗ[F] I → Fin n → F) (τ : I → F ≃+* F)
    (A D : I → Submodule F (Fin n → F))
    (hp : (P.baseChange F).map e.toLinearMap = transported τ A)
    (hq : (Q.baseChange F).map e.toLinearMap = transported τ D) :
    finrank K (P ⊓ Q : Submodule K V) =
      ∑ i, finrank F (A i ⊓ D i : Submodule F _) := by
  rw [intersection_dim F,← e.finrank_map_eq,Submodule.map_inf e.toLinearMap e.injective,
    hp,hq,transported_dim]

/-- A single splitting of the ambient filtered space. The two kinds of
subspaces are specified separately. The induced filtrations on their
intersections are computed below. -/
structure Filtered (K V : Type u) [Field K] [AddCommGroup V] [Module K V] [Algebra K F]
    (B : S → Filtration F n) (J : Type u) where
  fil : ℕ → Submodule K V
  split : (F ⊗[K] V) ≃ₗ[F] (S × J) → Fin n → F
  τ : S × J → F ≃+* F
  levels : ∀ j, ((fil j).baseChange F).map split.toLinearMap =
    transported τ (fun i ↦ (B i.1).D j)

namespace Filtered
variable (Y : Filtered K V B J)

def corresponds (P : Submodule K V) (U : Submodule F (Fin n → F)) :=
  (P.baseChange F).map Y.split.toLinearMap = transported Y.τ (fun _ ↦ U)

theorem depth_at [FiniteDimensional K V] {P : Submodule K V} (e : Y.corresponds P U) (j : ℕ) :
    finrank K (P ⊓ Y.fil j : Submodule K V) =
      Fintype.card J * ∑ s, depth (B s) U j := by
  rw [split_intersection P _ Y.split Y.τ _ _ e (Y.levels j),Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,depth]

end Filtered

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.HodgeMultiplicity
section


/-! # Normalized Hodge numbers over the period field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]
variable [Algebra K F] {S J : Type u} [Fintype S] [Fintype J] [Nonempty J] {n : ℕ}
    {B : S → Filtration F n} {U : Submodule F (Fin n → F)}


namespace Filtered
variable (Y : Filtered K V B J)

/-- The underlying Hodge number for weights in the range from zero
through n minus one, divided by the number of coefficient embeddings
above each label. -/
def number (P : Submodule K V) : ℚ :=
  (∑ i ∈ range n, (finrank K (P ⊓ Y.fil (i+1) : Submodule K V) : ℚ)) /
    (Fintype.card J : ℚ)

theorem on_subobject [FiniteDimensional K V] {P : Submodule K V} (e : Y.corresponds P U) :
    Y.number P = hodge B U := by
  have hj : (Fintype.card J : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [number,div_eq_iff hj, mul_comm (hodge _ _),hodge]
  simp only [Y.depth_at e,Nat.cast_mul,Nat.cast_sum,← Finset.mul_sum]
  rw [Finset.sum_comm (s := range n)]

end Filtered

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.CoefficientInterpolation
section


/-! # Interpolation in the coefficient embeddings of a filtered module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 360000
variable {L V F I E S J : Type u} [Field L] [Field F] [Field E] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] [Fintype S] [Fintype J] {n : ℕ}
attribute [local instance] RingHomInvPair.of_ringEquiv

omit [Field E] in
/-- A family of diagonal actions separating the factors cuts out every
projection. No hypothesis on the dimension of the joint image is needed. -/
theorem separated_full (U : Submodule F (I → Fin n → F)) (a : I → E → F)
    (sep : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (act : ∀ b, ∀ x ∈ U, (fun i ↦ a i b • x i) ∈ U) :
    U = Submodule.pi Set.univ (fun i ↦ U.map (LinearMap.proj i)) := by
  classical
  apply le_antisymm
  · exact fun x hx ↦ Submodule.mem_pi.mpr fun i _ ↦ ⟨x,hx,rfl⟩
  have isolate (i : I) (x : I → Fin n → F) (hx : x ∈ U) (s : Finset I) (hi : i ∉ s) :
      ∃ y ∈ U, y i = x i ∧ ∀ j ∈ s, y j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,rfl,by simp⟩
    | @insert j s _ ih =>
      rw [mem_insert,not_or] at hi
      obtain ⟨b,hb⟩ := sep i j hi.1
      obtain ⟨y,hy,he,hz⟩ := ih hi.2
      refine ⟨_,U.smul_mem ((a i b - a j b)⁻¹) (U.sub_mem (act b y hy)
        (U.smul_mem (a j b) hy)),?_,?_⟩
      · simp only [Pi.smul_apply,Pi.sub_apply,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hb),he]
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · simp
        · simp [hz k hk]
  intro x hx
  have pick (i : I) : ∃ y ∈ U, y i = x i ∧ ∀ j ∈ univ.erase i, y j = 0 := by
    obtain ⟨z,hz,h⟩ := Submodule.mem_map.mp (Submodule.mem_pi.mp hx i (Set.mem_univ i))
    change z i = x i at h
    rw [← h]
    exact isolate i z hz _ (by simp)
  choose y hy he hz using pick
  have eq : ∑ i, y i = x := by
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ i)]
    · exact he i
    · exact fun j _ hj ↦ hz j i (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩)
  exact eq ▸ U.sum_mem (fun i _ ↦ hy i)
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.JointProjectionImage
section


/-! # Simultaneous scalar extension of the coefficient projections -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 360000
variable {L V F I E S J : Type u} [Field L] [Field F] [Field E] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] [Fintype S] [Fintype J] {n : ℕ}
attribute [local instance] RingHomInvPair.of_ringEquiv

namespace Coefficient
variable (c : I → V →ₗ[L] (Fin n → F))

def joint : (F ⊗[L] V) →ₗ[F] I → Fin n → F :=
  LinearMap.pi fun i ↦ (c i).liftBaseChange F

omit [Fintype I] in
theorem joint_eval (x : V) (i : I) : joint c (1 ⊗ₜ[L] x) i = c i x := by
  simp only [joint,LinearMap.pi_apply,LinearMap.liftBaseChange_tmul,one_smul]

omit [Fintype I] in
theorem joint_image (A : Submodule L V) :
    (A.baseChange F).map (joint c) =
      Submodule.span F ((fun z i ↦ c i z) '' (A : Set V)) := by
  conv_lhs => rw [← Submodule.span_eq A,Submodule.baseChange_span,
    Submodule.map_span,Set.image_image]
  have h : (fun x ↦ joint c (TensorProduct.mk L F V 1 x)) = (fun z i ↦ c i z) :=
    funext fun z ↦ funext (joint_eval c z)
  rw [h]

omit [Field E] in
theorem product_image (A : Submodule L V) (a : I → E → F)
    (sep : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (act : ∀ b, ∀ x ∈ A, ∃ y ∈ A, ∀ i, c i y = a i b • c i x) :
    (A.baseChange F).map (joint c) =
      Submodule.pi Set.univ (fun i ↦ Submodule.span F (c i '' (A : Set V))) := by
  rw [joint_image]
  let U := Submodule.span F ((fun z i ↦ c i z) '' (A : Set V))
  have stable : ∀ b, ∀ x ∈ U, (fun i ↦ a i b • x i) ∈ U := by
    intro b x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,rfl⟩ := hx
      obtain ⟨y,hy,h⟩ := act b z hz
      exact Submodule.subset_span ⟨y,hy,funext h⟩
    | zero => simpa only [Pi.zero_apply,smul_zero] using U.zero_mem
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply,smul_add]
      exact U.add_mem hx hy
    | smul r x _ hx =>
      simp only [Pi.smul_apply,smul_comm _ r]
      exact U.smul_mem r hx
  refine (separated_full U a sep stable).trans ?_
  apply congrArg (Submodule.pi Set.univ)
  funext i
  unfold U
  rw [Submodule.map_span,Set.image_image]
  rfl

end Coefficient
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LabelledProjections
section


/-! # Filtered components indexed by the coefficient embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 360000
variable {L V F I E S J : Type u} [Field L] [Field F] [Field E] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] [Fintype S] [Fintype J] {n : ℕ}
attribute [local instance] RingHomInvPair.of_ringEquiv

/-- The filtration at one extension of each label. Other extensions
are related to these choices by semilinear descent. -/
structure Partitions (L V : Type u) [Field L] [AddCommGroup V] [Module L V] [Algebra L F]
    (B : S → Filtration F n) (J : Type u) [Fintype S] [Fintype J] where
  E : Type u
  [coeff : Field E]
  inc : E →+* F
  τ : S × J → F ≃+* F
  sep : ∀ i j, i ≠ j → ∃ b, τ i (inc b) ≠ τ j (inc b)
  dim : finrank L V = Fintype.card (S × J) * n
  fil : ℕ → Submodule L V
  project : S → V →+ (Fin n → F)
  descent : S × J → V ≃+ V
  preserve : ∀ i j x, descent i x ∈ fil j ↔ x ∈ fil j
  scalar : ∀ i (l : L) z, project i.1 (descent i (l • z)) =
    (τ i).symm (algebraMap L F l) • project i.1 (descent i z)
  act : E → V → V
  stable : ∀ j b z, z ∈ fil j → act b z ∈ fil j
  coefficient : ∀ i b z, project i.1 (descent i (act b z)) =
    inc b • project i.1 (descent i z)
  level : ∀ s j, Submodule.span F (project s '' (fil j : Set V)) = (B s).D j

attribute [instance] Partitions.coeff
namespace Partitions
variable {B : S → Filtration F n} (P : Partitions L V B J)

def chart (i : S × J) : V →ₗ[L] (Fin n → F) where
  toFun z := onEntries (P.τ i) (P.project i.1 (P.descent i z))
  map_add' x y := by simp only [map_add]
  map_smul' l z := by
    rw [P.scalar]
    ext k
    change P.τ i ((P.τ i).symm (algebraMap L F l) * _) = l • P.τ i _
    rw [map_mul,RingEquiv.apply_symm_apply,Algebra.smul_def]

theorem chart_action (i : S × J) (b : P.E) (z : V) :
    P.chart i (P.act b z) = P.τ i (P.inc b) • P.chart i z := by
  simp only [chart,LinearMap.coe_mk,AddHom.coe_mk,P.coefficient]
  ext k
  exact map_mul (P.τ i) (P.inc b) _

theorem by_descent (i : S × J) (j : ℕ) :
    P.descent i '' (P.fil j : Set V) = (P.fil j : Set V) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (P.preserve i j z).mpr hz
  · intro hx
    obtain ⟨y,rfl⟩ := (P.descent i).surjective x
    exact ⟨y,(P.preserve i j y).mp hx,rfl⟩

theorem chart_level (i : S × J) (j : ℕ) :
    Submodule.span F (P.chart i '' (P.fil j : Set V)) =
      ((B i.1).D j).map (onEntries (P.τ i)).toLinearMap := by
  rw [← P.level,Submodule.map_span]
  conv_rhs => rw [← P.by_descent i j,Set.image_image,Set.image_image]
  rfl

end Partitions
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.FiltrationByInterpolation
section


/-! # Splitting of the full filtered module by interpolation -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 360000
variable {L V F I E S J : Type u} [Field L] [Field F] [Field E] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] [Fintype S] [Fintype J] {n : ℕ}
attribute [local instance] RingHomInvPair.of_ringEquiv

namespace Partitions
open Coefficient
variable {B : S → Filtration F n} (P : Partitions L V B J)

theorem all_levels (j : ℕ) :
    ((P.fil j).baseChange F).map (joint P.chart) =
      transported P.τ (fun i ↦ (B i.1).D j) := by
  rw [product_image _ _ (fun i b ↦ P.τ i (P.inc b)) P.sep
    (fun b x hx ↦ ⟨_,P.stable j b x hx,fun i ↦ P.chart_action i b x⟩)]
  simp only [transported,P.chart_level]

theorem onto : Function.Surjective (joint P.chart) := by
  intro y
  have full (s : S) : (B s).D 0 = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [(B s).dim,finrank_pi,Fintype.card_fin,Nat.sub_zero])
  have hy : y ∈ ((P.fil 0).baseChange F).map (joint P.chart) := by
    rw [P.all_levels,transported]
    apply Submodule.mem_pi.mpr
    intro i _
    rw [full,Submodule.map_top,LinearEquiv.range]
    exact Submodule.mem_top
  obtain ⟨x,_,h⟩ := Submodule.mem_map.mp hy
  exact ⟨x,h⟩

variable [FiniteDimensional L V]

def filtered : Filtered L V B J where
  fil := P.fil
  split := LinearEquiv.ofBijective (joint P.chart)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_baseChange,P.dim,finrank_pi_fintype]
      simp only [finrank_pi,Fintype.card_fin,sum_const,card_univ,smul_eq_mul])).mpr P.onto,P.onto⟩
  τ := P.τ
  levels := P.all_levels

theorem read (i : S × J) (x : V) :
    onEntries (P.filtered.τ i).symm (P.filtered.split (1 ⊗ₜ[L] x) i) =
      P.project i.1 (P.descent i x) := by
  change onEntries (P.τ i).symm (joint P.chart (1 ⊗ₜ[L] x) i) = _
  rw [joint_eval]
  ext k
  exact RingEquiv.symm_apply_apply (P.τ i) _

end Partitions
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.CoefficientCosets
section


/-! # Enumeration and scalar transport of the conjugate coefficient projections -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000
variable {R : Type v} {L F E K V : Type u} [Field R] [Field E] [Algebra R E]
    [Field F] [Algebra E F] [Algebra R F] [IsScalarTower R E F] [Normal R F]
    [Field K] [Field L] [Algebra L F] [Algebra K F] [Algebra K L]
    [AddCommGroup V] [Module K V] {n : ℕ}

namespace Coefficient

variable (H : Subgroup (E ≃ₐ[R] E))

def enumerate : ((E ≃ₐ[R] E) ⧸ H) × H ≃ (E ≃ₐ[R] E) :=
  Equiv.ofBijective (fun i ↦ i.1.out * i.2.val) (by
    constructor
    · rintro ⟨s,j⟩ ⟨t,k⟩ (h : s.out * j.val = t.out * k.val)
      have he := congrArg (QuotientGroup.mk (s:=H)) h
      rw [QuotientGroup.mk_mul_of_mem _ j.property,QuotientGroup.mk_mul_of_mem _ k.property,
        QuotientGroup.out_eq',QuotientGroup.out_eq'] at he
      subst t
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro g
      let s := (g : (E ≃ₐ[R] E) ⧸ H)
      have hs : s.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' s)
      exact ⟨(s,⟨_,hs⟩),mul_inv_cancel_left _ _⟩)

theorem enumerate_apply (i : ((E ≃ₐ[R] E) ⧸ H) × H) :
    enumerate H i = i.1.out * i.2.val := by
  rfl

theorem count [FiniteDimensional R E] [IsGalois R E] :
    Fintype.card (((E ≃ₐ[R] E) ⧸ H) × H) = finrank R E := by
  rw [Fintype.card_congr (enumerate H),IsGalois.card_aut_eq_finrank]

variable (F) in
def twist (i : ((E ≃ₐ[R] E) ⧸ H) × H) : F ≃+* F :=
  ((enumerate H i).liftNormal F).symm.toRingEquiv

variable (F) in
theorem separate (i j : ((E ≃ₐ[R] E) ⧸ H) × H) (h : i ≠ j) :
    ∃ b, twist F H i (algebraMap E F b) ≠ twist F H j (algebraMap E F b) := by
  by_contra! he
  apply h
  apply (enumerate H).injective
  ext b
  apply (algebraMap E F).injective
  rw [← AlgEquiv.liftNormal_commutes,← AlgEquiv.liftNormal_commutes]
  apply (twist F H j).injective
  rw [AlgEquiv.liftNormal_commutes,← he,← AlgEquiv.liftNormal_commutes]
  exact ((enumerate H i).liftNormal F).symm_apply_apply _ |>.trans
    (((enumerate H j).liftNormal F).symm_apply_apply _).symm

theorem over_base (i : ((E ≃ₐ[R] E) ⧸ H) × H) (r : R) :
    twist F H i (algebraMap R F r) = algebraMap R F r :=
  ((enumerate H i).liftNormal F).symm.commutes r

theorem change_label (l : L →+* E) (compat : ∀ x, algebraMap E F (l x) = algebraMap L F x)
    (γ : H → L ≃+* L) (restricts : ∀ j x, j.val (l x) = l (γ j x))
    (i : ((E ≃ₐ[R] E) ⧸ H) × H) (x : L) :
    (twist F H i).symm (algebraMap L F x) = algebraMap E F (i.1.out (l (γ i.2 x))) := by
  rw [← compat]
  change (enumerate H i).liftNormal F _ = _
  rw [AlgEquiv.liftNormal_commutes,enumerate_apply,AlgEquiv.mul_apply,restricts]

end Coefficient
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SemilinearSource
section


/-! # A semilinear period module before choosing the filtered components -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000
variable {R : Type v} {L F E K V : Type u} [Field R] [Field E] [Algebra R E]
    [Field F] [Algebra E F] [Algebra R F] [IsScalarTower R E F] [Normal R F]
    [Field K] [Field L] [Algebra L F] [Algebra K F] [Algebra K L]
    [AddCommGroup V] [Module K V] {n : ℕ}

namespace Coefficient

/-- K is the maximal unramified subfield of L. E is a finite Galois
coefficient field containing L. H fixes the original local base field.
The map read records only the factor at the given embedding of K. -/
structure Source (R : Type v) (F : Type u) [Field R] [Field F] [Algebra R F] (n : ℕ) where
  K : Type u
  [fieldK : Field K]
  [overR : Algebra R K]
  [unramified : Normal R K]
  [embed : Algebra K F]
  [inside : IsScalarTower R K F]
  L : Type u
  [fieldL : Field L]
  [extendsK : Algebra K L]
  [over : Algebra L F]
  [incl : IsScalarTower K L F]
  E : Type u
  [fieldE : Field E]
  [base : Algebra R E]
  [finiteE : FiniteDimensional R E]
  [galois : IsGalois R E]
  [containsK : Algebra K E]
  [overK : IsScalarTower R K E]
  [containsL : Algebra L E]
  [viaL : IsScalarTower K L E]
  [coeff : Algebra E F]
  [extension : IsScalarTower R E F]
  [viaE : IsScalarTower L E F]
  V : Type u
  [add : AddCommGroup V]
  [moduleV : Module K V]
  [finite : FiniteDimensional K V]
  dim : finrank K V = finrank R E * n
  σ : K ≃ₐ[R] K
  cyclic : ∀ g : K ≃ₐ[R] K, g ∈ Submonoid.powers σ
  φ : V ≃+ V
  semi : ∀ x z, φ (x • z) = σ x • φ z
  monodromy : V →ₗ[K] V
  act : E → V →ₗ[K] V
  coeff_frob : ∀ b, Function.Commute φ (act b)
  H : Subgroup (E ≃ₐ[R] E)
  γ : H → L ≃+* L
  restricts : ∀ j x, j.val (algebraMap L E x) = algebraMap L E (γ j x)
  op : H → V ≃+ V
  identity : ∀ z, op 1 z = z
  compose : ∀ i j z, op (i*j) z = op i (op j z)
  coeff_op : ∀ i b, Function.Commute (op i) (act b)
  frob : ∀ i, Function.Commute φ (op i)
  mon : ∀ i, Function.Commute monodromy (op i)
  descent : H → (L ⊗[K] V) ≃+ (L ⊗[K] V)
  tensor : ∀ j x z, descent j (x ⊗ₜ[K] z) = γ j x ⊗ₜ[K] op j z
  fil : ℕ → Submodule L (L ⊗[K] V)
  mono : Antitone fil
  stable : ∀ j b z, z ∈ fil j → (act b).baseChange L z ∈ fil j
  preserve : ∀ i j x, descent i x ∈ fil j ↔ x ∈ fil j
  f : ℕ
  residue : 0 < f
  lift : H
  geometric : lift.val.restrictNormal K = (σ ^ f)⁻¹
  read : V →ₗ[K] (Fin n → F)
  linear : ∀ b z, read (act b z) = algebraMap E F b • read z

attribute [instance] Source.fieldK Source.overR Source.unramified Source.embed Source.inside
  Source.fieldL Source.extendsK Source.over Source.incl Source.fieldE Source.base Source.finiteE
  Source.galois Source.containsK Source.overK Source.containsL Source.viaL Source.coeff
  Source.extension Source.viaE Source.add Source.moduleV Source.finite

end Coefficient
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.GeometricFrobeniusOrder
section


/-! # Linear powers from the order of the chosen geometric Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000

variable {R : Type v} {F : Type u} [Field R] [Field F] [Algebra R F] {n : ℕ}
namespace Coefficient.Source
variable (P : Source R F n)

def k := orderOf P.lift

theorem pos : P.k ≠ 0 := (orderOf_pos P.lift).ne'

theorem kills : (P.op P.lift)^[P.k] = id := by
  have act (a : ℕ) (x : P.V) : (P.op P.lift)^[a] x = P.op (P.lift ^ a) x := by
    induction a with
    | zero => rw [Function.iterate_zero_apply,pow_zero,P.identity]
    | succ a h => rw [Function.iterate_succ_apply',h,pow_succ',P.compose]
  exact funext fun x ↦ by rw [act,k,pow_orderOf_eq_one,P.identity,id_eq]

theorem fixes_unramified : P.σ ^ (P.f * P.k) = 1 := by
  have e : AlgEquiv.restrictNormalHom P.K P.lift.val = (P.σ ^ P.f)⁻¹ := P.geometric
  have h : P.lift.val ^ P.k = 1 := congrArg Subtype.val (pow_orderOf_eq_one P.lift)
  have eq := congrArg (AlgEquiv.restrictNormalHom P.K (F:=R) (K₁:=P.E)) h
  rw [map_pow,e,inv_pow,map_one,inv_eq_one] at eq
  rw [pow_mul,eq]

theorem iterate_semi (a : ℕ) (x : P.K) (z : P.V) :
    P.φ^[a] (x • z) = (P.σ ^ a) x • P.φ^[a] z := by
  induction a with
  | zero => simp only [pow_zero,AlgEquiv.one_apply,Function.iterate_zero_apply]
  | succ a h =>
    rw [Function.iterate_succ_apply',h,P.semi,pow_succ',AlgEquiv.mul_apply,
      Function.iterate_succ_apply']

def linearPower : P.V →ₗ[P.K] P.V where
  toFun := P.φ^[P.f * P.k]
  map_add' := iterate_map_add _ _
  map_smul' a x := by rw [P.iterate_semi,P.fixes_unramified,AlgEquiv.one_apply,RingHom.id_apply]

def height (g : P.E ≃ₐ[R] P.E) : ℕ :=
  Classical.choose ((Submonoid.mem_powers_iff _ _).mp (P.cyclic (g.restrictNormal P.K)))

theorem rotation (g : P.E ≃ₐ[R] P.E) : P.σ ^ P.height g = g.restrictNormal P.K :=
  Classical.choose_spec ((Submonoid.mem_powers_iff _ _).mp (P.cyclic (g.restrictNormal P.K)))

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ProjectionByRotation
section


/-! # Construction of the projection at an extension of a label -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000

variable {R : Type v} {F : Type u} [Field R] [Field F] [Algebra R F] {n : ℕ}
namespace Coefficient.Source
variable (P : Source R F n)

variable (g : P.E ≃ₐ[R] P.E)

def embedL : P.L →+* F :=
  (algebraMap P.E F).comp (g.toRingEquiv.toRingHom.comp (algebraMap P.L P.E))

theorem embedK (x : P.K) :
    P.embedL g (algebraMap P.K P.L x) = algebraMap P.K F ((P.σ ^ P.height g) x) := by
  change algebraMap P.E F (g (algebraMap P.L P.E (algebraMap P.K P.L x))) = _
  rw [← IsScalarTower.algebraMap_apply,P.rotation,← AlgEquiv.restrictNormal_commutes]
  rw [IsScalarTower.algebraMap_apply P.K P.L F,IsScalarTower.algebraMap_apply P.L P.E F,
    ← IsScalarTower.algebraMap_apply P.K P.L P.E]

def pairing : P.L →+ P.V →+ (Fin n → F) where
  toFun x := {
    toFun := fun z ↦ P.embedL g x • P.read (P.φ^[P.height g] z)
    map_zero' := by rw [iterate_map_zero,map_zero,smul_zero]
    map_add' := fun y z ↦ by rw [iterate_map_add,map_add,smul_add] }
  map_zero' := by
    ext z i
    change (P.embedL g 0 • P.read _) i = 0
    rw [map_zero,zero_smul,Pi.zero_apply]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    change P.embedL g (x+y) • P.read _ = P.embedL g x • P.read _ + P.embedL g y • P.read _
    rw [map_add,add_smul]

theorem compatible (x : P.K) (l : P.L) (z : P.V) :
    P.pairing g (x • l) z = P.pairing g l (x • z) := by
  change P.embedL g (x • l) • P.read (P.φ^[P.height g] z) =
    P.embedL g l • P.read (P.φ^[P.height g] (x • z))
  rw [Algebra.smul_def x l,map_mul,P.embedK,P.iterate_semi,map_smul,
    ← IsScalarTower.algebraMap_smul F ((P.σ ^ P.height g) x),mul_comm,mul_smul]

def project : (P.L ⊗[P.K] P.V) →+ (Fin n → F) :=
  TensorProduct.liftAddHom (P.pairing g) (P.compatible g)

theorem project_tensor (l : P.L) (z : P.V) :
    P.project g (l ⊗ₜ[P.K] z) = P.embedL g l • P.read (P.φ^[P.height g] z) := by
  rw [project,TensorProduct.liftAddHom_tmul]
  rfl

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ProjectionScalarLaws
section


/-! # The two scalar laws on descended period projections -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000

variable {R : Type v} {F : Type u} [Field R] [Field F] [Algebra R F] {n : ℕ}
namespace Coefficient.Source
variable (P : Source R F n)

variable (g : P.E ≃ₐ[R] P.E) (j : P.H)

theorem scaling (x : P.L) (z : P.L ⊗[P.K] P.V) :
    P.project g (P.descent j (x • z)) =
      P.embedL g (P.γ j x) • P.project g (P.descent j z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero,map_zero]
  | tmul l z =>
    rw [TensorProduct.smul_tmul',P.tensor,P.tensor,P.project_tensor,P.project_tensor,
      smul_eq_mul,map_mul,map_mul,mul_smul]
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy,map_add,map_add,smul_add]

theorem coefficient (b : P.E) (z : P.L ⊗[P.K] P.V) :
    P.project g (P.descent j ((P.act b).baseChange P.L z)) =
      algebraMap P.E F b • P.project g (P.descent j z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,smul_zero]
  | tmul l z =>
    rw [LinearMap.baseChange_tmul,P.tensor,P.tensor,P.project_tensor,P.project_tensor,
      P.coeff_op j b,(P.coeff_frob b).iterate_left,P.linear,smul_comm]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add,smul_add]

abbrev Label := (P.E ≃ₐ[R] P.E) ⧸ P.H

def level (s : P.Label) (a : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F (P.project s.out '' (P.fil a : Set (P.L ⊗[P.K] P.V)))

/-- Dimensions of the Hodge filtration at one extension of each label. -/
def regular := ∀ s a, finrank F (P.level s a) = n - a

def flags (h : P.regular) (s : P.Label) : Filtration F n where
  D := P.level s
  mono _ _ he := Submodule.span_mono (Set.image_mono (P.mono he))
  dim := h s

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DecomposePeriodFiltration
section


/-! # Simultaneous decomposition of the period filtration from the labelled dimensions -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000

variable {R : Type v} {F : Type u} [Field R] [Field F] [Algebra R F] {n : ℕ}
namespace Coefficient.Source
variable (P : Source R F n)

variable [Normal R F] (h : P.regular)

def decompose : Partitions P.L (P.L ⊗[P.K] P.V) (P.flags h) P.H where
  E := P.E
  inc := algebraMap P.E F
  τ := twist F P.H
  sep := separate F P.H
  dim := by rw [finrank_baseChange,P.dim,count]
  fil := P.fil
  project s := P.project s.out
  descent i := P.descent i.2
  preserve i := P.preserve i.2
  scalar i x z := by
    rw [P.scaling,change_label P.H (algebraMap P.L P.E)
      (fun x ↦ (IsScalarTower.algebraMap_apply P.L P.E F x).symm) P.γ P.restricts]
    rfl
  act b := (P.act b).baseChange P.L
  stable := P.stable
  coefficient i := P.coefficient i.1.out i.2
  level _ _ := rfl

theorem factor (i : P.Label × P.H) (z : P.V) :
    onEntries (twist F P.H i).symm ((P.decompose h).filtered.split
      (1 ⊗ₜ[P.L] (1 ⊗ₜ[P.K] z)) i) = P.read (P.φ^[P.height i.1.out] (P.op i.2 z)) := by
  refine ((P.decompose h).read i _).trans ?_
  change P.project i.1.out (P.descent i.2 (1 ⊗ₜ[P.K] z)) = _
  rw [P.tensor,map_one,P.project_tensor,map_one,one_smul]

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DescentIsRational
section


/-! # Rationality of the descent action before extending the scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000

variable {R : Type v} {F : Type u} [Field R] [Field F] [Algebra R F] {n : ℕ}
namespace Coefficient.Source
variable (P : Source R F n)

theorem fixed_base (j : P.H) (a : R) :
    P.γ j (algebraMap P.K P.L (algebraMap R P.K a)) =
      algebraMap P.K P.L (algebraMap R P.K a) := by
  apply (algebraMap P.L P.E).injective
  rw [← P.restricts,← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply,j.val.commutes]

theorem op_linear (j : P.H) (a : R) (z : P.V) :
    P.op j (algebraMap R P.K a • z) = algebraMap R P.K a • P.op j z := by
  rw [← sub_eq_zero,← Module.FaithfullyFlat.one_tmul_eq_zero_iff P.K P.V (A:=P.L),
    TensorProduct.tmul_sub,sub_eq_zero]
  have h := congrArg (P.descent j) (TensorProduct.smul_tmul (algebraMap R P.K a) (1:P.L) z)
  rw [P.tensor,P.tensor,map_one,Algebra.smul_def,mul_one,P.fixed_base] at h
  rw [← h,← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]

theorem phi_linear (a : R) (z : P.V) :
    P.φ (algebraMap R P.K a • z) = algebraMap R P.K a • P.φ z := by
  rw [P.semi,P.σ.commutes]

def invariant (C : Submodule P.K P.V) : Prop :=
  (∀ b, ∀ x ∈ C, P.act b x ∈ C) ∧ (∀ j, ∀ x ∈ C, P.op j x ∈ C)

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCoefficientEigenspacesInAnExtendedFiltration
section


/-! # Coefficient eigenspaces inside any scalar extension of a filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

def eigen (T : E → Module.End L V) (χ : E → F) :
    Submodule F (F ⊗[L] V) where
  carrier := {x | ∀ e, (T e).baseChange F x = χ e • x}
  zero_mem' := by
    intro b
    rw [map_zero,smul_zero]
  add_mem' := by
    intro x y hx hy b
    rw [map_add,hx b,hy b,smul_add]
  smul_mem' := by
    intro r x hx b
    rw [map_smul,hx b,smul_comm]

def part (T : E → Module.End L V) (χ : E → F) (U : Submodule L V) :=
  U.baseChange F ⊓ eigen T χ

omit [Fintype I] in
theorem coordinate (he : ∀ i e x, c i (T e x) = a i e • c i x)
    (i : I) (e : E) (x : F ⊗[L] V) :
    joint c ((T e).baseChange F x) i = a i e • joint c x i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul,joint,LinearMap.pi_apply,LinearMap.liftBaseChange_tmul,
      he,smul_comm (a i e) r]
  | add x y hx hy => rw [map_add,map_add,Pi.add_apply,hx,hy,map_add,Pi.add_apply,smul_add]

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.SeparationOfCoefficientEigenspacesByTheirCoordinates
section


/-! # Separated coordinates of a vector in one coefficient eigenspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Matrix Module Finset
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 310000
variable {L V F I E : Type u} [Field L] [Field F] [Algebra L F]
    [AddCommGroup V] [Module L V] [Fintype I] {n : ℕ}

namespace Grading
variable (T : E → Module.End L V) (a : I → E → F)
    (c : I → V →ₗ[L] (Fin n → F))

variable (hs : ∀ i j, i ≠ j → ∃ b, a i b ≠ a j b)
    (he : ∀ i e x, c i (T e x) = a i e • c i x)

include hs he

theorem injective [FiniteDimensional L V]
    (hd : finrank L V = Fintype.card I * n)
    (hc : ∀ i, Submodule.span F (Set.range (c i)) = ⊤) :
    Function.Injective (joint c) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_baseChange,hd,finrank_pi_fintype]
    simp only [finrank_pi,Fintype.card_fin,sum_const,card_univ,smul_eq_mul])).mpr
  intro y
  have hy : y ∈ ((⊤ : Submodule L V).baseChange F).map (joint c) := by
    rw [product_image c _ a hs (fun b x _ ↦ ⟨_,Submodule.mem_top,fun i ↦ he i b x⟩)]
    apply Submodule.mem_pi.mpr
    intro i _
    rw [Submodule.top_coe,Set.image_univ,hc]
    exact Submodule.mem_top
  obtain ⟨x,_,h⟩ := Submodule.mem_map.mp hy
  exact ⟨x,h⟩

omit [Fintype I] in
theorem off_component {x : F ⊗[L] V} {i j : I} (hx : x ∈ eigen T (a i)) (h : i ≠ j) :
    joint c x j = 0 := by
  obtain ⟨b,hb⟩ := hs i j h
  have hz := coordinate T a c he j b x
  rw [hx b,map_smul,Pi.smul_apply] at hz
  by_contra hn
  exact hb (smul_left_injective F hn hz)

end Grading
end BUFM.Periods.Weil.Splitting.Coefficient

end
end
