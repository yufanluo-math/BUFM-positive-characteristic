import BUFM.TameDescent
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import BUFM.KrullRestriction
import CoreBatch00334
import CoreBatch00282
import CoreBatch00231
import Mathlib.Algebra.Field.ULift
import BUFM.DeterminantShear
import CoreBatch00178
import Positive.Complement
import BUFM.SingleSemisimple


-- Positive.WildKernelTransport
section



/-! # Transport of wild inertia and its prime to p property -/
noncomputable section
namespace BUFM.Tame

universe u v w
set_option maxHeartbeats 1200000

open scoped Classical

open Topology

/-- All finite continuous quotients of the kernel are groups of residue characteristic power order. -/
def ProResidue (ℓ : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup ℓ (G ⧸ N)

theorem pro_residue_pullback {D G H : Type u} [Group D] [TopologicalSpace D]
    [Group G] [TopologicalSpace G] [Group H] (e : D ≃ₜ* G) (β : G →* H)
    {ℓ p : ℕ} (h : ProResidue ℓ β.ker) (hp : ℓ.Coprime p) :
    PrimeTo p (β.comp e.toMulEquiv.toMonoidHom).ker := by
  let f := β.comp e.toMulEquiv.toMonoidHom
  let j := e.symm.toMulEquiv.toMonoidHom.comp β.ker.subtype
  have hj (x : β.ker) : j x ∈ f.ker := by
    change β (e (e.symm x.val)) = 1
    rw [e.apply_symm_apply]
    exact x.property
  let b := j.codRestrict f.ker hj
  have hc : Continuous b := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hj
  intro N hN hO x
  haveI := hN
  let y : β.ker := ⟨e x.val,x.property⟩
  have hy : b y = x := Subtype.ext (e.symm_apply_apply x.val)
  have hn := h (N.comap b) (hO.preimage hc) (QuotientGroup.mk' (N.comap b) y)
  obtain ⟨k,hk⟩ := hn
  rw [← map_pow] at hk
  have ck : y^(ℓ^k) ∈ N.comap b := (QuotientGroup.eq_one_iff _).mp hk
  refine ⟨ℓ^k,hp.pow_left k,?_⟩
  change b (y^(ℓ^k)) ∈ N at ck
  rwa [map_pow,hy] at ck

end BUFM.Tame

end
end


-- Positive.KrullContinuityAcrossTwoUniverses
section


/-! # Krull continuity for restriction between different universes -/
noncomputable section
namespace BUFM.Reduction
open NumberField
universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

theorem krullAcross (f : GK L →* GK K) (e : AlgebraicClosure K ≃+* AlgebraicClosure L)
    (he : ∀ g x, e (actOn (f g) x) = actOn g (e x)) : Continuous f := by
  haveI := top_group (K := K)
  haveI := top_group (K := L)
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt,map_one,Filter.tendsto_def]
  intro U hU
  obtain ⟨E,hE,hfix⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) U).mp hU
  obtain ⟨s,hs⟩ := hE.1
  let S := (fun x : E ↦ e x) '' (s : Set E)
  haveI : Finite S := (s.finite_toSet.image _).to_subtype
  let T := IntermediateField.adjoin L S
  have hT : FiniteDimensional L T := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  apply (krullTopology_mem_nhds_one_iff L (AlgebraicClosure L) _).mpr
  refine ⟨T,hT,?_⟩
  intro g hg
  apply hfix
  apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
  have hx : (actOn (f g)).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply LinearMap.ext_on hs
    intro a ha
    apply e.injective
    change e (actOn (f g) a) = e a
    rw [he]
    exact (IntermediateField.mem_fixingSubgroup_iff T g).mp hg _
      (IntermediateField.subset_adjoin L S ⟨a,ha,rfl⟩)
  intro x hx'
  exact LinearMap.congr_fun hx ⟨x,hx'⟩

end BUFM.Reduction

end
end


-- Positive.TheOpenSubgroupOfAFiniteExtension
section


/-! # Absolute Galois groups of finite extensions as open subgroups -/
noncomputable section
namespace BUFM.Reduction.FiniteExtension
open Topology
universe u v w
set_option maxHeartbeats 1550000
variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K)

def emb : GK K →* GK F where
  toFun g := e.autCongr.symm ((actOn g).restrictScalars F)
  map_one' := e.autCongr.symm.map_one
  map_mul' g h := e.autCongr.symm.map_mul ((actOn g).restrictScalars F) ((actOn h).restrictScalars F)

theorem compat (g : GK K) (x : AlgebraicClosure F) :
    e (actOn ((emb e) g) x) = actOn g (e x) := e.apply_symm_apply _

theorem injective : Function.Injective (emb e) := by
  intro g h he
  refine AlgEquiv.ext (f := actOn g) (g := actOn h) ?_
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [← compat e,← compat e,he]

theorem continuous : Continuous (emb e) := krullAcross _ e.toRingEquiv (compat e)

def subfield : K →ₐ[F] AlgebraicClosure F :=
  e.symm.toAlgHom.comp (IsScalarTower.toAlgHom F K (AlgebraicClosure K))

theorem over (a : K) : e ((subfield e) a) = algebraMap K (AlgebraicClosure K) a :=
  e.apply_symm_apply _

theorem mem_range (s : GK F) :
    s ∈ (emb e).range ↔ ∀ a : K, actOn s ((subfield e) a) = (subfield e) a := by
  constructor
  · rintro ⟨g,rfl⟩ a
    apply e.injective
    rw [compat e,over e,AlgEquiv.commutes]
  intro h
  let t := e.autCongr (actOn s)
  have ht (a : K) : t (algebraMap K (AlgebraicClosure K) a) =
      algebraMap K (AlgebraicClosure K) a := by
    rw [← over e]
    change e (actOn s (e.symm (e ((subfield e) a)))) = _
    rw [AlgEquiv.symm_apply_apply,h]
  let g : GK K := { t.toRingEquiv with commutes' := ht }
  exact ⟨g,e.autCongr.symm_apply_apply (actOn s)⟩

theorem range_eq : (emb e).range = (subfield e).fieldRange.fixingSubgroup := by
  ext s
  rw [mem_range e,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h x ⟨a,rfl⟩
    exact h a
  exact fun h a ↦ h _ ⟨a,rfl⟩

theorem opened [FiniteDimensional F K] : IsOpen ((emb e).range : Set (GK F)) := by
  haveI : FiniteDimensional F (subfield e).fieldRange :=
    (AlgEquiv.ofInjectiveField (subfield e)).toLinearEquiv.finiteDimensional
  rw [range_eq e]
  exact IntermediateField.fixingSubgroup_isOpen _

end BUFM.Reduction.FiniteExtension

end
end


-- Positive.FiniteGenerationAfterAnArbitraryFiniteFieldExtension
section



/-! # Finite generation after any finite field extension in characteristic zero -/
noncomputable section
namespace BUFM.Reduction.FiniteExtension
open Primes Topology
universe u v w
set_option maxHeartbeats 1550000
variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] {Y : Type w} [Finite Y] {l : Y → GK F}

theorem generators (K : Type v) [Field K] [Algebra F K] [FiniteDimensional F K]
    [CharZero F] (h : Marked.Generates l) :
    ∃ (Y : Type v), Finite Y ∧ ∃ t : Y → GK K, Marked.Generates t := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI := IsAlgClosure.ofAlgebraic F K (AlgebraicClosure K)
  let e := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  haveI := top_group (K:=F)
  haveI := compact_galois (K:=F)
  haveI := compact_galois (K:=K)
  haveI : T2Space (GK F) :=
    inferInstanceAs (T2Space (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  exact Classes.compact_embedding (emb e) (continuous e) (injective e) (opened e) h
end BUFM.Reduction.FiniteExtension

end
end


-- Positive.PerfectCupOnRealSummand
section


/-! # Restriction of a perfect cup product along a self-adjoint idempotent -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Frame
open Matrix Module
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000
variable {O Γ V ι : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {P : Matrix V V O}
    (F : Frame P ι) (J : GL V O) (ha : Pᵀ * J.val = J.val * P)

include ha in
theorem gram_inverse :
    (F.Uᵀ * J.val * F.U) * (F.L * (J⁻¹).val * F.Lᵀ) = 1 := by
  have hu : F.Uᵀ * Pᵀ = F.Uᵀ := by rw [← transpose_mul,Parts.fix_left]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ F.U,F.ul,
    Matrix.mul_assoc _ J.val,← ha,← Matrix.mul_assoc,hu,Matrix.mul_assoc _ J.val,
    Units.mul_inv,Matrix.mul_one,← transpose_mul,F.lu,transpose_one]

def perfect (ha : Pᵀ * J.val = J.val * P) : GL ι O :=
  ⟨_,_,F.gram_inverse J ha,Matrix.mul_eq_one_comm.mp (F.gram_inverse J ha)⟩

theorem skew (hs : J.valᵀ = -J.val) : (F.perfect J ha).valᵀ = -(F.perfect J ha).val := by
  change (F.Uᵀ * J.val * F.U)ᵀ = -(F.Uᵀ * J.val * F.U)
  rw [transpose_mul,transpose_mul,transpose_transpose,hs,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem similitude (r : Γ →* Matrix V V O) (hr : ∀ g, r g * P = P * r g)
    (g : Γ) (c : O) (hs : (r g)ᵀ * J.val * r g = c • J.val) :
    (F.cut r hr g).valᵀ * (F.perfect J ha).val * (F.cut r hr g).val = c • (F.perfect J ha).val := by
  have hc := F.cut_columns r hr g
  change (F.cut r hr g).valᵀ * (F.Uᵀ * J.val * F.U) * (F.cut r hr g).val = c • (F.Uᵀ * J.val * F.U)
  rw [Matrix.mul_assoc,Matrix.mul_assoc _ F.U,← hc,← Matrix.mul_assoc,← Matrix.mul_assoc _ F.Uᵀ,
    ← transpose_mul,← hc,transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J.val,← Matrix.mul_assoc (r g)ᵀ,← Matrix.mul_assoc (r g)ᵀ,hs,Matrix.smul_mul,
    Matrix.mul_smul]

end BUFM.Dwork.DualPair.Integral.Frame

end
end


-- Positive.LargeEllipticImages
section



/-! # The rank two input over the rational field -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Reduction Primes PadicInt
variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N] [Algebra N K]
    [Fact p.Prime]

/-- The surjectivity consequence of Serre's open image theorem, with
the determinant supplied by the Weil pairing. -/
def LargeEllipticImages : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ →
      ∃ U : GK F →* (Two (ULift.{u} (ZMod ℓ)))ˣ, IsLocallyConstant U ∧
        Function.Surjective U ∧ (∀ g, (U g).val.det = 1 ↔ epsBar F ℓ g = 1)

end BUFM.Dwork.Binary

end
end


-- Positive.IndexAndDeterminant
section



/-! # Full rank-two image from an index bound and the determinant -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace Elliptic
variable {k G F : Type u} [Field k] [Group G] [Field F] {p : ℕ} [Fact p.Prime]
    {ρ : G →* (Two k)ˣ} {M : Two k}

theorem shears [CharP k p] [Finite k] (h : ρ.range.index < p) : Shears ρ := by
  intro t A e
  obtain ⟨hd,he⟩ := shear_power (p := p) t A e
  have hu := (isUnit_iff_isUnit_det A).mpr (hd.symm ▸ isUnit_one)
  have hs : hu.unit ^ p = 1 := by
    apply Units.ext
    rw [Units.val_one,Units.val_pow_eq_pow_val]
    exact he
  obtain ⟨g,hg⟩ := small_index (Fact.out : p.Prime) ρ.range h hs
  exact ⟨g,by rw [hg]; rfl⟩

theorem full [CharP k p] [Finite k] (h : ρ.range.index < p)
    (hδ : ∀ a : kˣ, ∃ g, (ρ g).val.det = a.val) : Function.Surjective ρ := by
  intro A
  obtain ⟨g,hg⟩ := hδ (GeneralLinearGroup.det A)
  have hd : ((ρ g)⁻¹*A).val.det = 1 := by
    rw [Units.val_mul,det_mul,show A.val.det = _ from hg.symm,← det_mul,← Units.val_mul,
      inv_mul_cancel,Units.val_one,det_one]
  obtain ⟨y,hy⟩ := determinant_one (shears h) hd
  exact ⟨g*y,by rw [map_mul,show ρ y = (ρ g)⁻¹*A from Units.ext hy,mul_inv_cancel_left]⟩

end Elliptic
end BUFM.Dwork.Binary

end
end


-- Positive.TwoDimensionalPairing
section


/-! # The similitude of a nondegenerate alternating form in dimension two -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace Elliptic
variable {k G F : Type u} [Field k] [Group G] [Field F] {p : ℕ} [Fact p.Prime]
    {ρ : G →* (Two k)ˣ} {M : Two k}

def e (k : Type u) [Field k] (i : Fin 2) : Fin 2 → k := Pi.single i 1

theorem expansion (x : Fin 2 → k) : x = x 0 • e k 0 + x 1 • e k 1 := by
  funext i
  fin_cases i <;> simp [e,Pi.single_apply]

variable {B : LinearMap.BilinForm k (Fin 2 → k)}

theorem pair (h : B.IsAlt) (x y : Fin 2 → k) :
    B x y = (x 0 * y 1 - x 1 * y 0) * B (e k 0) (e k 1) := by
  have hd (i) : B (e k i) (e k i) = 0 := h _
  conv_lhs => rw [expansion x,expansion y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hd,← h.neg_eq (e k 0) (e k 1)]
  ring

theorem detects (h : B.IsAlt) (hn : B.Nondegenerate) {s : k}
    (he : ∀ x y, B (M *ᵥ x) (M *ᵥ y) = s * B x y) : M.det = s := by
  have h₀ : B (e k 0) (e k 1) ≠ 0 := by
    intro hz
    have h₁ := hn (e k 0) (fun y ↦ by rw [pair h,hz,mul_zero])
    have hc := congrFun h₁ 0
    simp [e] at hc
  apply mul_right_cancel₀ h₀
  rw [← he,det_fin_two,pair h (M *ᵥ e k 0)]
  simp only [e,mulVec_single_one,transpose_apply]
  ring

end Elliptic
end BUFM.Dwork.Binary

end
end


-- Positive.TorsionPairing
section


/-! # Weil pairing and the cyclotomic action on its actual target -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace Elliptic
variable {k G F : Type u} [Field k] [Group G] [Field F] {p : ℕ} [Fact p.Prime]
    {ρ : G →* (Two k)ˣ} {M : Two k}

abbrev PrimeField.{a} (p : ℕ) := ULift.{a} (ZMod p)
variable {U : GK F →* (Two (PrimeField.{u} p))ˣ}

def identify (p : ℕ) : ZMod (p^1) ≃+* PrimeField.{u} p :=
  (ZMod.ringEquivCongr (pow_one p)).trans ULift.ringEquiv.symm

/-- Weil pairing in coordinates on the p-torsion, with values in roots of unity. -/
structure Pairing (U : GK F →* (Two (PrimeField.{u} p))ˣ) where
  B : LinearMap.BilinForm (PrimeField.{u} p) (Fin 2 → PrimeField.{u} p)
  alt : B.IsAlt
  perfect : B.Nondegenerate
  root : Multiplicative (PrimeField.{u} p) →* (AlgebraicClosure F)ˣ
  inject : Function.Injective root
  natural : ∀ (g : GK F) x y, actOn g (root (Multiplicative.ofAdd (B x y))).val =
    (root (Multiplicative.ofAdd (B ((U g).val *ᵥ x) ((U g).val *ᵥ y)))).val

namespace Pairing
variable (P : Pairing U)

theorem evaluate [CharZero F] (g : GK F) (b : PrimeField.{u} p) :
    actOn g (P.root (Multiplicative.ofAdd b)).val =
      (P.root (Multiplicative.ofAdd (identify p (epsBar F p g).val * b))).val := by
  have h : (P.root (Multiplicative.ofAdd b)).val ^ (p^1) = 1 := by
    rw [pow_one,← Units.val_pow_eq_pow_val,← map_pow,← ofAdd_nsmul,nsmul_eq_mul,
      CharP.cast_eq_zero _ p,zero_mul]
    exact congrArg Units.val (map_one P.root)
  rw [action_root (p:=p) (n:=1) g h,← Units.val_pow_eq_pow_val,← map_pow,
    ← ofAdd_nsmul,nsmul_eq_mul]
  congr 4
  change ((epsBar F p g).val.val : PrimeField.{u} p) = identify p _
  rw [← map_natCast (identify p),ZMod.natCast_zmod_val]

include P in
theorem determinant [CharZero F] (g : GK F) :
    (U g).val.det = identify p (epsBar F p g).val := by
  apply detects P.alt P.perfect
  intro x y
  apply Multiplicative.ofAdd.injective
  apply P.inject
  apply Units.ext
  exact (P.natural g x y).symm.trans (P.evaluate g _)

end Pairing

end Elliptic
end BUFM.Dwork.Binary

end
end


-- Positive.ContravariantTorsion
section


/-! # Passing from the torsion action to first cohomology -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace Elliptic
variable {k G F : Type u} [Field k] [Group G] [Field F] {p : ℕ} [Fact p.Prime]
    {ρ : G →* (Two k)ˣ} {M : Two k}

def dual : (Two k)ˣ →* (Two k)ˣ where
  toFun A := {
    val := A.invᵀ
    inv := A.valᵀ
    val_inv := by rw [← transpose_mul,A.val_inv,transpose_one]
    inv_val := by rw [← transpose_mul,A.inv_val,transpose_one] }
  map_one' := by
    apply Units.ext
    change ((1 : (Two k)ˣ)⁻¹).valᵀ = _
    rw [inv_one,Units.val_one,transpose_one]
  map_mul' A B := by
    apply Units.ext
    change ((A * B)⁻¹).valᵀ = (A⁻¹).valᵀ * (B⁻¹).valᵀ
    rw [_root_.mul_inv_rev,Units.val_mul,transpose_mul]

theorem dual_surjective : Function.Surjective (dual (k := k)) := by
  intro A
  exact ⟨dual A,Units.ext (transpose_transpose A.val)⟩

theorem dual_det (A : (Two k)ˣ) : (dual A).val.det = A.val.det⁻¹ := by
  change (A⁻¹).valᵀ.det = _
  rw [det_transpose]
  have hh := congrArg Units.val (map_inv GeneralLinearGroup.det A)
  rw [Units.val_inv_eq_inv_val] at hh
  exact hh

theorem dual_criterion {F : Type u} [Field F] [CharZero F]
    {U : GK F →* (Two (PrimeField.{u} p))ˣ} (P : Pairing U) (g : GK F) :
    ((dual.comp U) g).val.det = 1 ↔ epsBar F p g = 1 := by
  rw [MonoidHom.comp_apply,dual_det,P.determinant,inv_eq_one,← map_one (identify p),
    (identify p).injective.eq_iff]
  exact ⟨fun h ↦ Units.ext h, fun h ↦ by rw [h]; rfl⟩

end Elliptic
end BUFM.Dwork.Binary

end
end


-- Positive.ExtendTransvection
section


/-! # Scalar extension of a nontrivial transvection -/
noncomputable section
namespace BUFM.Dwork
open Matrix Module SingleBlock
universe u v w
set_option maxHeartbeats 1200000

variable {E N ι : Type u} [Field E] [Field N] [Fintype ι] [DecidableEq ι]
    {A : GL ι N} (j : N →+* E)
set_option maxHeartbeats 2600000

theorem action_difference (A : GL ι N) (x : ι → N) :
    (action A - 1) x = (A.val - 1) *ᵥ x := by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  rfl

theorem Transvection.extend (h : Transvection A) :
    Transvection (GeneralLinearGroup.map j A) := by
  rcases h with ⟨hn,hd,w,hw⟩
  refine ⟨fun he ↦ hn (Units.ext ?_),?_,j ∘ w,fun x ↦ ?_⟩
  · have hi : Function.Injective (j.mapMatrix : Matrix ι ι N →+* Matrix ι ι E) :=
      Matrix.map_injective j.injective
    apply hi
    rw [Units.val_one,map_one]
    exact congrArg Units.val he
  · change (j.mapMatrix A.val).det = 1
    rw [← j.map_det,hd,map_one]
  have hs (i : ι) : ∃ t : N, (A.val - 1)ᵀ i = t • w := by
    simpa only [action_difference,Matrix.mulVec_single_one] using hw (Pi.single i 1)
  choose t ht using hs
  refine ⟨∑ i, j (t i) * x i,?_⟩
  rw [action_difference]
  change (j.mapMatrix A.val - 1) *ᵥ x = _
  rw [← j.mapMatrix.map_one,← map_sub]
  ext r
  change ∑ i, j ((A.val - 1) r i) * x i = (∑ i, j (t i) * x i) * j (w r)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have ht' : (A.val - 1) r i = t i * w r := congrFun (ht i) r
  rw [ht',map_mul,mul_right_comm]

end BUFM.Dwork

end
end


-- Positive.DescentOfAPseudoreflection
section




/-! # Descent of a transvection detected in characteristic zero -/
noncomputable section
namespace BUFM.Dwork.Hypergeometric
open Matrix Module SingleBlock
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 350000
variable {N E ι : Type u} [Field N] [Field E] [Fintype ι]

variable [DecidableEq ι] {A : GL ι N}

theorem rank_one (hr : finrank N (LinearMap.range (action A - 1)) = 1)
    (hd : A.val.det = 1) : Transvection A := by
  haveI : Nontrivial (LinearMap.range (action A - 1)) :=
    finrank_pos_iff.mp (by rw [hr];decide)
  obtain ⟨w,hw⟩ := exists_ne (0 : LinearMap.range (action A - 1))
  refine ⟨?_,hd,w.val,fun x ↦ ?_⟩
  · intro h
    rw [h,map_one,sub_self,LinearMap.range_zero,finrank_bot] at hr
    contradiction
  · have hs := (finrank_eq_one_iff_of_nonzero w hw).mp hr
    let y : LinearMap.range (action A - 1) := ⟨_,x,rfl⟩
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp
      (show y ∈ Submodule.span N {w} by rw [hs]; trivial)
    exact ⟨b,congrArg Subtype.val hb.symm⟩

theorem on_ground (j : N →+* E) (ha : Transvection (GeneralLinearGroup.map j A)) :
    Transvection A := by
  have hn : A ≠ 1 := by
    intro h
    exact ha.1 (by rw [h,map_one])
  have hd : A.val.det = 1 := by
    apply j.injective
    rw [j.map_det,map_one]
    exact ha.2.1
  have hu : all_minors (A.val - 1) := by
    apply all_minors.of_map j.injective
    rw [map_sub,map_one]
    have ht : Transvection (GeneralLinearGroup.map j A * 1⁻¹) := by simp [ha]
    exact diff_minors ht
  obtain ⟨a,b,hb⟩ : ∃ i k, (A.val - 1) i k ≠ 0 := by
    by_contra! h
    exact hn (Units.ext (sub_eq_zero.mp (Matrix.ext h)))
  refine ⟨hn,hd,fun i ↦ (A.val-1) i b,fun x ↦ ?_⟩
  rw [action_difference]
  refine ⟨((A.val-1) *ᵥ x) a / (A.val-1) a b,?_⟩
  ext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hb]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_right_comm,hu,mul_right_comm]
  ring
end BUFM.Dwork.Hypergeometric

end
end


-- Positive.DisjointTranslates
section



/-! # Moving a simple normal constituent away from a proper subspace -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace NormalBaseChange
open Clifford
variable {G H E ι : Type u} [Group G] [Group H] [Field E]
    [Fintype ι] [LinearOrder ι] {r : G →* GL ι E}
    {W T U B : Submodule E (ι → E)}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 3800000


abbrev linearAction (r : G →* GL ι E) := action.comp r

theorem translate (hs : Simple r.range) (h : U ≠ ⊤) (hn : B ≠ ⊥) :
    ∃ g, ¬ B.map (linearAction r g) ≤ U := by
  classical
  let Z : Submodule E (ι → E) := ⨅ g : G, U.comap (linearAction r g)
  have hZ : Invariant r.range Z := by
    rintro _ ⟨g,rfl⟩ x hx
    change linearAction r g x ∈ Z
    simp only [Z,Submodule.mem_iInf,Submodule.mem_comap] at hx ⊢
    exact fun a ↦ by simpa only [map_mul,Module.End.mul_apply] using hx (a*g)
  have h' : Z ≤ U := by
    intro x hx
    have he := (Submodule.mem_iInf _).mp hx 1
    change linearAction r 1 x ∈ U at he
    simpa only [map_one,Module.End.one_apply] using he
  have hz := (hs _ hZ).resolve_right (ne_top_of_le_ne_top h h')
  by_contra! he
  have hb : B ≤ Z := le_iInf fun g ↦ Submodule.map_le_iff_le_comap.mp (he g)
  exact hn (bot_unique (hb.trans hz.le))

omit [Fintype ι] [LinearOrder ι] in
theorem disjoint_sum (h : Disjoint T W) (q : Disjoint (T ⊔ W) B) :
    Disjoint T (W ⊔ B) := by
  rw [Submodule.disjoint_def] at h q ⊢
  intro x hx he
  obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp he
  have hz : y ∈ T ⊔ W := Submodule.mem_sup.mpr
    ⟨_,hx,-w,W.neg_mem hw,by abel⟩
  rw [q y hz hy,add_zero] at hx ⊢
  exact h w hx hw

end NormalBaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.MovesInSemisimple
section


/-! # Translates in a semisimple representation outside a prescribed proper subspace -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace NormalBaseChange
open Clifford
variable {G H E ι : Type u} [Group G] [Group H] [Field E]
    [Fintype ι] [LinearOrder ι] {r : G →* GL ι E}
    {W T U B : Submodule E (ι → E)}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 3800000



theorem outside (hs : Semisimple r.range) (h : U ≠ ⊤) :
    ∃ C, Invariant r.range C ∧ C ≠ ⊥ ∧
      ∀ B : Submodule E (ι → E), B ≤ C → B ≠ ⊥ → ∃ g, ¬ B.map (linearAction r g) ≤ U := by
  classical
  let Z : Submodule E (ι → E) := ⨅ g : G, U.comap (linearAction r g)
  have hZ : Invariant r.range Z := by
    rintro _ ⟨g,rfl⟩ x hx
    change linearAction r g x ∈ Z
    simp only [Z,Submodule.mem_iInf,Submodule.mem_comap] at hx ⊢
    exact fun a ↦ by simpa only [map_mul,Module.End.mul_apply] using hx (a*g)
  have h' : Z ≤ U := by
    intro x hx
    have he := (Submodule.mem_iInf _).mp hx 1
    change linearAction r 1 x ∈ U at he
    simpa only [map_one,Module.End.one_apply] using he
  obtain ⟨C,hC,he⟩ := hs _ hZ
  refine ⟨C,hC,?_,?_⟩
  · intro hc
    have ht := he.sup_eq_top
    rw [hc,sup_bot_eq] at ht
    exact ne_top_of_le_ne_top h h' ht
  intro B hb hn
  by_contra! he'
  have hB : B ≤ Z := le_iInf fun g ↦ Submodule.map_le_iff_le_comap.mp (he' g)
  exact hn (bot_unique ((le_inf hB hb).trans he.inf_eq_bot.le))

end NormalBaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SemisimpleComplement
section


/-! # Complements for a semisimple representation restricted to a normal subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace NormalBaseChange
open Clifford
variable {G H E ι : Type u} [Group G] [Group H] [Field E]
    [Fintype ι] [LinearOrder ι] {r : G →* GL ι E}
    {W T U B : Submodule E (ι → E)}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 3800000


theorem complement_ss (hs : Semisimple r.range) {D : Subgroup G} [D.Normal]
    (h : Stable (linearAction r) D T) :
    ∃ W, Stable (linearAction r) D W ∧ IsCompl T W := by
  classical
  have botStable : Stable (linearAction r) D ⊥ := by
    intro g _ x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  obtain ⟨W,⟨hw,hd⟩,hmax⟩ := (extrema
    (P:=fun X ↦ Stable (linearAction r) D X ∧ Disjoint T X) ⟨⊥,botStable,disjoint_bot_right⟩).1
  refine ⟨W,hw,isCompl_iff.mpr ⟨hd,codisjoint_iff.mpr ?_⟩⟩
  by_contra hn
  obtain ⟨C,hc,h₁,ht⟩ := outside hs hn
  have hC : Stable (linearAction r) D C := fun g _ _ hx ↦ hc _ ⟨g,rfl⟩ _ hx
  obtain ⟨B,⟨hb,h₂,h₀⟩,hmin⟩ := (extrema
    (P:=fun X ↦ Stable (linearAction r) D X ∧ X ≤ C ∧ X ≠ ⊥)
    ⟨C,hC,le_rfl,h₁⟩).2
  obtain ⟨g,hg⟩ := ht B h₂ h₀
  have hyc : B.map (linearAction r g) ≤ C := by
    rintro _ ⟨x,hx,rfl⟩
    exact hc _ ⟨g,rfl⟩ _ (h₂ hx)
  let Y := B.map (linearAction r g)
  have hy := hb.move g
  have hd' : Disjoint (T ⊔ W) Y := by
    rw [disjoint_iff]
    by_contra he
    have hq := hmin _ ⟨(h.sum hw).meet hy,inf_le_right.trans hyc,he⟩
    have hz : (T ⊔ W) ⊓ Y = Y :=
      Submodule.eq_of_le_of_finrank_le inf_le_right ((Submodule.finrank_map_le _ _).trans hq)
    exact hg (hz.ge.trans inf_le_left)
  have ht := hmax _ ⟨hw.sum hy,disjoint_sum hd hd'⟩
  have he : W = W ⊔ Y := Submodule.eq_of_le_of_finrank_le le_sup_left ht
  exact hg ((show Y ≤ W from le_sup_right.trans he.ge).trans le_sup_right)

end NormalBaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.NormalRestrictionOfSemisimple
section


/-! # A semisimple representation remains semisimple on any normal subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace NormalBaseChange
open Clifford
variable {G H E ι : Type u} [Group G] [Group H] [Field E]
    [Fintype ι] [LinearOrder ι] {r : G →* GL ι E}
    {W T U B : Submodule E (ι → E)}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 3800000


theorem restrict_ss (f : H →* G) [f.range.Normal] (hs : Semisimple r.range) :
    Semisimple (r.comp f).range := by
  intro T hT
  have ht : Stable (linearAction r) f.range T := by
    rintro _ ⟨g,rfl⟩ x hx
    exact hT _ ⟨g,rfl⟩ x hx
  obtain ⟨W,hw,hc⟩ := complement_ss hs ht
  refine ⟨W,?_,hc⟩
  rintro _ ⟨g,rfl⟩ x hx
  exact hw _ ⟨g,rfl⟩ x hx

end NormalBaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
