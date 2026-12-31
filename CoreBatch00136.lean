import CoreBatch00128
import Mathlib.RingTheory.PowerSeries.Inverse
import CoreBatch00127
import BUFM.SameRealization
import BUFM.RetainedMinor
import BUFM.ViewCyclotomy
import BUFM.OpenAvoidance
import BUFM.InducingMatrices
import BUFM.QuadraticTower
import BUFM.FiniteSeparation
import BUFM.FinePositions
import CoreBatch00116
import CoreBatch00104


-- Positive.CurveDVR
section



/-! # Embedding complete local domains of dimension at most one in coefficient DVRs -/
noncomputable section
namespace BUFM.Reduction.FiniteDVR
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry Curves
variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
    {p : ℕ} {f : R →+* S}

open PowerSeries

theorem complete_series (k : Type u) [Field k] :
    IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  haveI : IsPrecomplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    constructor
    intro f hf
    refine ⟨PowerSeries.mk (fun i ↦ PowerSeries.coeff k i (f (i+1))), fun n ↦ ?_⟩
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,maximalIdeal_eq_span_X,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro m hmn
    have h := hf (show m + 1 ≤ n from hmn)
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,maximalIdeal_eq_span_X,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff] at h
    rw [map_sub,coeff_mk,sub_eq_zero]
    have he := h m m.lt_succ_self
    rw [map_sub,sub_eq_zero] at he
    exact he.symm
  exact { }

theorem normalize (h : Normalizations.{u}) (p : ℕ) : Normalize.{u} p := by
  intro R _ _ _ _ _ _ _ hd
  by_cases hn : maximalIdeal R = ⊥
  · let k := ResidueField R
    haveI := complete_series k
    let j : ResidueField (PowerSeries k) ≃+* k := residueFieldOfPowerSeries
    haveI : CharP (ResidueField (PowerSeries k)) p :=
      charP_of_injective_ringHom j.symm.toRingHom.injective p
    haveI : Finite (ResidueField (PowerSeries k)) := Finite.of_injective j j.injective
    have hi : Function.Injective (residue R) := by
      rw [RingHom.injective_iff_ker_eq_bot]
      exact (show RingHom.ker (residue R) = maximalIdeal R from Ideal.mk_ker).trans hn
    refine ⟨{D := PowerSeries k},(PowerSeries.C k).comp (residue R),
      (PowerSeries.C k).injective.comp hi,?_⟩
    rw [hn, Ideal.map_bot]
    exact bot_le
  obtain ⟨N⟩ := h R
  exact normalized N hd hn

end BUFM.Reduction.FiniteDVR

end
end


-- BUFM.SteinbergLocal
section



set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

variable {s : G →* GL ι k}

/-- Local Weil--Deligne data, with r itself evaluated on deep inertia.
The tail coefficients need not be specified beyond first order. -/
structure Parameter (r : G →* GL ι k) (D : Subgroup G) where
  u : G
  φ : G
  q : ℕ
  large : 1 < q
  kernel : u ∈ D
  tame : (r φ)⁻¹ * r u * r φ = (r u)^q
  N : Module.End k (ι → k)
  single : Long N
  inertia : ∃ t : k, t ≠ 0 ∧ ∃ (m : ℕ) (b : ℕ → k),
    action (r u) - 1 = t • N + ∑ i ∈ Finset.range m, b i • N^(i+2)
  roots : ∃ a : k, a ≠ 0 ∧ ∃ b : ι → ℕ, Function.Injective b ∧
    (r φ).val.charpoly = (diagonal fun i ↦ a * (q : k) ^ b i).charpoly

namespace Parameter
variable (Z : Parameter r D)

omit [CharZero k] [IsAlgClosed k] [Nonempty ι] in
theorem inertia_block : Block (r Z.u) := by
  obtain ⟨t,ht,m,b,he⟩ := Z.inertia
  rw [Block,he]
  exact Z.single.polynomial ht m b

def pair : Pair r D where
  inertia := Z.u
  frobenius := Z.φ
  q := Z.q
  inside := Z.kernel
  block := Z.inertia_block
  rule := Z.tame
  distinct := by
    obtain ⟨a,ha,b,hb,he⟩ := Z.roots
    exact geometric_powers ha Z.large hb he

omit [CharZero k] [IsAlgClosed k] [Nonempty ι] in
include Z in
theorem simple (hs : Semisimple r.range) : Simple r.range :=
  hs.simple (show r Z.u ∈ r.range from ⟨_,rfl⟩) Z.inertia_block

omit [CharZero k] in
include Z in
theorem realize (E : Reduction.EndDensity.{w,u,u}) (h : Semisimple r.range)
    (ht : ∀ g, (s g).val.trace = (r g).val.trace) :
    Simple s.range ∧ ∃ P : GL ι k, ∀ g, P*s g*P⁻¹ = r g := by
  have hs := Z.simple h
  obtain ⟨P,hP⟩ := same_realization E hs ht
  exact ⟨transfer_simple hs hP,P,hP⟩

end Parameter
end BUFM.SingleBlock

end
end


-- BUFM.ParameterTransfer
section

set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

variable {s : G →* GL ι k} {P₀ : GL ι k}

omit [CharZero k] [Nonempty ι] [IsAlgClosed k] in
theorem block_transfer (h : Block A) (e : P₀ * B * P₀⁻¹ = A) : Block B := by
  let U := LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin P₀)
  let f := U.conjRingEquiv
  have he : f (action B) = action A := by
    rw [← e,map_mul,map_mul]
    rfl
  constructor
  · apply f.injective
    rw [map_pow,map_sub,map_one,he,map_zero]
    exact Long.zero h
  intro i hi hi'
  have h' := congrArg f hi'
  rw [map_pow,map_sub,map_one,he,map_zero] at h'
  exact Long.lower h i hi h'

def Pair.transfer (Z : Pair r D) (h : ∀ g, P₀ * s g * P₀⁻¹ = r g) : Pair s D where
  inertia := Z.inertia
  frobenius := Z.frobenius
  q := Z.q
  inside := Z.inside
  block := block_transfer Z.block (h _)
  rule := by
    have ht (g) : MulAut.conj P₀ (s g) = r g := h g
    apply (MulAut.conj P₀).injective
    rw [map_mul,map_mul,map_inv,map_pow,ht,ht,Z.rule]
  distinct := by
    intro m hm
    have he : MulAut.conj P₀ (s Z.frobenius^m) = r Z.frobenius^m :=
      (map_pow _ _ _).trans (congrArg (fun x : GL ι k ↦ x^m) (h Z.frobenius))
    have hs := Z.distinct m hm
    rw [← he] at hs
    exact (Discriminant.poly_conj P₀ (s Z.frobenius^m).val) ▸
      (show (P₀.val * (s Z.frobenius^m).val * P₀.inv).charpoly.Separable from hs)

theorem Parameter.same (E : Reduction.EndDensity.{w,u,u}) (Z : Parameter r D)
    (h : Semisimple r.range) (ht : ∀ g, (s g).val.trace = (r g).val.trace) :
    Simple s.range ∧ Nonempty (Pair s D) := by
  obtain ⟨hs,P,hP⟩ := Z.realize E h ht
  exact ⟨hs,⟨Z.pair.transfer hP⟩⟩

end BUFM.SingleBlock

end
end


-- BUFM.InitialPrecision
section



set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

open Primes Reduction Reduction.Avoidance Polar IsLocalRing
variable {T : Type u} [Field T] [NumberField T] {p : ℕ} [Fact p.Prime]
    {r : GK T →* GL ι k} {Q : ι → ι → Prop} [Fintype (Cells Q)]
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK T →* GL ι O} {f : O →+* k}

omit [Nonempty ι] [NumberField T] [Fintype (Cells Q)] [IsDiscreteValuationRing O] [IsDomain O] in
theorem Pair.spans (E : EndDensity.{u,u,u}) (hr : Simple r.range)
    (Z : Pair r (epsilon T p).ker) (he : ∀ x, f.mapMatrix (s x).val = (r x).val) :
    Dual.Denominator Q (f.mapMatrix ∘ fun x : (epsilon T p).ker ↦ (s x.val).val) 1 := by
  let H := (epsilon T p).ker
  let R := r.comp H.subtype
  have hs : Simple R.range := by
    have ht := Z.restrict hr ⊤
    rw [inf_eq_left.mpr le_top] at ht
    have h' : R.range = H.map r := by
      ext y
      exact ⟨by rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩,
        by rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩⟩
    rw [h']
    exact ht
  have hh := Simple.full E hs
  intro X hX
  clear hX
  rw [one_smul]
  obtain ⟨a,rfl⟩ := hh X
  induction a using MonoidAlgebra.induction_on with
  | hM x =>
    rw [Patch.mat,MonoidAlgebra.lift_of]
    exact Submodule.subset_span ⟨x,he x.val⟩
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul b x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [NumberField T] [Nonempty ι] in
theorem reserve (E : EndDensity.{u,u,u}) (hr : Simple r.range)
    (Z : Pair r (epsilon T p).ker) (he : ∀ x, f.mapMatrix (s x).val = (r x).val)
    (hQ : ∀ i j, Q i j) :
    ∃ n : ℕ, 1 ≤ n ∧ Retained Q (fun x : (epsilon T p).ker ↦ (s x.val).val) n :=
  retain_minor f (fun _ i j hn ↦ (hn (hQ i j)).elim) (Z.spans E hr he)

end BUFM.SingleBlock

end
end


-- BUFM.AutomorphicPrecision
section



set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 600000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

open Primes Reduction Reduction.Avoidance Polar IsLocalRing
variable {T : Type u} [Field T] [NumberField T] {p : ℕ} [Fact p.Prime]
    {r : GK T →* GL ι k} {Q : ι → ι → Prop} [Fintype (Cells Q)]
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {s : GK T →* GL ι O} {f : O →+* k}

open Transversal
abbrev modLevel (s : GK T →* GL ι O) (n : ℕ) :=
  Transversal.coeff (truncate O n) ((Units.coeHom (Matrix ι ι O)).comp s)

/-- The field to be avoided after obtaining the automorphic representation.
Its base is the field over which the initial parameter is known. -/
structure Control (p : ℕ) [Fact p.Prime] (Q : ι → ι → Prop) [Fintype (Cells Q)]
    (s : GK T →* GL ι O) where
  n : ℕ
  pos : 1 ≤ n
  retained : Retained Q (fun x : (epsilon T p).ker ↦ (s x.val).val) n
  avoid : AlgebraicField T
  finite : FiniteDimensional T avoid
  normal : IsGalois T avoid
  kept : ∀ (K : Type u) [Field K] [NumberField K] [Algebra T K] (Y : FieldView T K),
    Y.subfield.fieldRange ⊓ avoid = ⊥ →
      Kept p (MonoidHom.id (GK T)) (modLevel s n) Y

omit [Nonempty ι] in
theorem control (E : EndDensity.{u,u,u}) (hr : Simple r.range)
    (Z : Pair r (epsilon T p).ker) (he : ∀ x, f.mapMatrix (s x).val = (r x).val)
    (hQ : ∀ i j, Q i j) (hs : ∀ n, IsLocallyConstant (modLevel s n)) :
    Nonempty (Control p Q s) := by
  obtain ⟨n,hn,hm⟩ := reserve E hr Z he hQ
  obtain ⟨A,ha,hg,hk⟩ := open_avoidance p (j := MonoidHom.id (GK T)) (show IsOpenMap (MonoidHom.id (GK T)) from fun U hu ↦ by change IsOpen (id '' U); rwa [Set.image_id]) (hs n)
  exact ⟨⟨n,hn,hm,A,ha,hg,hk⟩⟩

namespace Control
variable {K : Type u} [Field K] [NumberField K] [Algebra T K]
    (C : Control p Q s) {Y : FieldView T K}
omit [Nonempty ι] [NumberField T] in
theorem match_over (hd : Y.subfield.fieldRange ⊓ C.avoid = ⊥) :
    Matched (fun x : (epsilon T p).ker ↦ (s x.val).val) C.n
      (fun y : (epsilon K p).ker ↦ (s (Y.emb y.val)).val) := by
  intro x
  obtain ⟨y,z,hz,he,hy⟩ := C.kept K Y hd x.val
  change z = Y.emb y at hz
  subst z
  exact ⟨⟨y,hy.trans (show epsilon T p x.val = 1 from x.property)⟩,he⟩

end Control
end BUFM.SingleBlock

end
end


-- Positive.DecompositionCut
section




/-! # One finite normal extension for the two local congruences -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace CutAt
variable {F L N A K : Type u} [Field F] [Field L] [Field N] [Field A] [Field K]
    [NumberField F] [NumberField L] [NumberField N] [NumberField A] [NumberField K]
    [Algebra F L] [Algebra L N] [Algebra L A] [Algebra A K] [Algebra N K]
    [Algebra F A] [IsScalarTower F L A]
    {O ι : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype ι] [LinearOrder ι]
    {Q : FieldView L N} {W₀ : FieldView F L} {R : FieldView L A}
    {V : FieldView A K} {Z : FieldView N K} {P : OpenNormalSubgroup (GK F)}
    {r : GK N →* GL ι O} {n : ℕ} {C : OpenNormalSubgroup (GK L)}

def Controls (W₀ : FieldView F L) (Q : FieldView L N) (P : OpenNormalSubgroup (GK F))
    (r : GK N →* GL ι O) (n : ℕ) (C : OpenNormalSubgroup (GK L)) : Prop :=
  ∀ x ∈ C.toSubgroup, W₀.emb x ∈ P.toSubgroup ∧
    ∃ y, modLevel r n y = 1 ∧ Q.emb y = x

omit [NumberField F] in
theorem exists_controls (W₀ : FieldView F L) (Q : FieldView L N)
    (P : OpenNormalSubgroup (GK F)) (h : IsLocallyConstant (modLevel r n)) :
    ∃ C, Controls W₀ Q P r n C := by
  haveI := top_group (K := L)
  haveI := compact_galois (K := L)
  haveI : TotallyDisconnectedSpace (GK L) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  let U := W₀.emb ⁻¹' (P.toSubgroup : Set (GK F)) ∩ Q.emb '' {x | modLevel r n x = 1}
  have hu : IsOpen U := (P.toOpenSubgroup.isOpen'.preimage W₀.continuous).inter
    (Q.open_embedding.isOpenMap _ (h.isOpen_fiber 1))
  have h₁ : (1 : GK L) ∈ U := ⟨show W₀.emb 1 ∈ P.toSubgroup by rw [map_one]; exact P.toSubgroup.one_mem,
    1,map_one _,map_one _⟩
  obtain ⟨C,hC⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one hu h₁
  exact ⟨C,fun _ hx ↦ hC hx⟩

end CutAt

end BUFM.PositiveBG

end
end


-- Positive.PositionAverage
section


/-! # Relative position sums at an arbitrary representative of a fine point -/
noncomputable section
namespace BUFM.Control
open MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {Δ H A X Y Z W O : Type u} [CommGroup Δ] [Group H] [MulAction H A] [MulAction H Z]
  [MulAction Δ X] [MulAction Δ Y] [Fintype Z] [DecidableEq W] [CommRing O]
  {rel : Z → Z → W}
namespace FlagQuotient
variable (Q : FlagQuotient Δ H A X Y Z)

omit [Fintype Z] in
theorem based (a : A) :
    ∃ h : H, h • a = Q.lift (Q.forget (Q.fine a)) ∧ h • Q.base = Q.seed (Q.fine a) := by
  let x := Q.forget (Q.fine a)
  obtain ⟨g,hg⟩ := (Q.coarse_orbit a (Q.lift x)).mp (by rw [Q.section_eq]; exact (Q.compat a).symm)
  have h : Q.label x (g • Q.base) = Q.label x (Q.seed (Q.fine a)) := by
    rw [show Q.label x (Q.seed (Q.fine a)) = Q.fine a from Q.at_seed _,label,← hg,
      Q.conjugate,Q.standard]
  obtain ⟨u,hu⟩ := (Q.by_stabilizer _ _ _).mp h
  refine ⟨u.val*g,?_,by rw [mul_smul]; exact hu⟩
  rw [mul_smul,hg]
  exact u.property

theorem average (hr : ∀ (g : H) z u, rel (g • z) (g • u) = rel z u)
    (w : W) (f : Y → O) (a : A) :
    (Q.position rel hr).op w f (Q.fine a) =
      ∑ z : Z, if rel Q.base z = w then f (Q.above a z) else 0 := by
  obtain ⟨g,hg,hb⟩ := Q.based a
  change ∑ z : Z, (if rel (Q.seed (Q.fine a)) z = w then
    f (Q.label (Q.forget (Q.fine a)) z) else 0) = _
  symm
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro z
  change _ = if rel _ (g • z) = w then f (Q.label _ (g • z)) else 0
  rw [← hb,hr,label,← hg,Q.conjugate]

end FlagQuotient

end BUFM.Control

end
end


-- Positive.ProjectedTrace
section


/-! # Projection of the projective fixed-point count -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

variable {B : Type w} [Fintype B] {X : ZMod m → B → L} {π : F → B}

variable [Nonempty ι] [Nonempty B] [CharZero L]

omit [NeZero m] [Nonempty B] [CharZero L] in
theorem weight_sum {u : ι → ZMod m} (h : ∀ i, ∑ z, X (u i) z = 0) :
    ∑ z, weight X u z = 0 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i z ↦ X (u i) z)]
  exact prod_eq_zero (mem_univ (Classical.arbitrary ι)) (h _)

def projected (X : ZMod m → B → L) (u : ι → ZMod m) (fix : (ι → B) → ℕ) : L :=
  (∑ z, weight X u z * (fix z : L)) / Fintype.card (ι → B)

omit [NeZero m] in
theorem projected_eq {u : ι → ZMod m} (h : ∀ i, ∑ z, X (u i) z = 0)
    (hp : ∀ i y, y ≠ 0 → X (u i) (π y) = χ (u i) y)
    {fix : (ι → B) → ℕ}
    (hf : ∀ z, countAffine π z = fix z * (Fintype.card F - 1) + 1) :
    projected X u fix = jacobi (fun i ↦ χ (u i)) / (Fintype.card F - 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hs : (Fintype.card F:L) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  have hb : (Fintype.card B:L)^Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hw := weighted_affine h hp
  simp only [hf,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hq.le,
    mul_add,mul_one,← mul_assoc,sum_add_distrib,weight_sum h,add_zero,← sum_mul] at hw
  rw [projected,Fintype.card_fun,Nat.cast_pow,div_eq_div_iff hb hs,hw,mul_comm]

end BUFM.Dwork.Fermat

end
end


-- Positive.ProjectiveCount
section


/-! # The factor Q minus one and the cone vertex -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

theorem projective_count [IsAlgClosed E] (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (z : ι → rootsOfUnity m E) :
    countAffine (tag f d) z =
      Nat.card (FixedLine (Fintype.card F) z) * (Fintype.card F - 1) + 1 := by
  obtain ⟨hf,hc⟩ := count_cone f d z
  haveI : Finite (cone (Fintype.card F) z) := hf
  have hr := fixed_representative (z := z) (Fintype.one_lt_card (α := F))
  haveI : Finite (FixedLine (Fintype.card F) z) := Finite.of_surjective _ hr
  letI := Fintype.ofFinite (FixedLine (Fintype.card F) z)
  let π := toLine (q := Fintype.card F) (z := z)
  have hn (l : FixedLine (Fintype.card F) z) :
      Nat.card {x // π x = l} = Fintype.card F - 1 := by
    obtain ⟨x,rfl⟩ := hr l
    rw [← Nat.card_congr (Equiv.ofBijective _ (multiples f x)),Nat.card_units,
      Nat.card_eq_fintype_card]
  have hp : Nat.card (NonzeroPoint (Fintype.card F) z) =
      Nat.card (FixedLine (Fintype.card F) z) * (Fintype.card F - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π),Nat.card_sigma]
    simp only [hn,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  let P := fun x : cone (Fintype.card F) z ↦ x.val ≠ 0
  haveI : Nonempty {x // ¬P x} := by
    have he : frob (Fintype.card F) z 0 = 0 := by
      ext i
      simp [frob,zero_pow Fintype.card_pos.ne']
    exact ⟨⟨⟨0,by simp [zero_pow (NeZero.ne m)],he⟩,fun h ↦ h rfl⟩⟩
  haveI : Subsingleton {x // ¬P x} := by
    refine ⟨fun x y ↦ Subtype.ext (Subtype.ext ?_)⟩
    exact (not_not.mp x.prop).trans (not_not.mp y.prop).symm
  rw [← hc,← Nat.card_congr (Equiv.sumCompl P),Nat.card_sum,
    Nat.card_unique (α := {x // ¬P x}),← hp]

end BUFM.Dwork.Fermat

end
end


-- Positive.TwistedLefschetz
section



/-! # Twisted Lefschetz counts and Jacobi sums -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

variable {L : Type v} [Field L] {χ : AddChar (ZMod m) (MulChar F L)}
    {X : ZMod m → (rootsOfUnity m E →* L)} 

theorem cancellation (hc : Function.Injective χ)
    (hX : ∀ b y, y ≠ 0 → X b (tag f d y) = χ b y)
    {b : ZMod m} (hb : b ≠ 0) : ∑ z, X b z = 0 := by
  by_contra h
  apply hb
  apply hc
  rw [AddChar.map_zero_eq_one]
  refine MulChar.ext (fun y ↦ ?_)
  rw [MulChar.one_apply y.isUnit,← hX _ _ y.ne_zero]
  apply mul_right_cancel₀ h
  rw [one_mul,mul_sum]
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft (tag f d y.val)) (X b)

variable [Nonempty ι] [CharZero L] [IsAlgClosed E]

def middleTrace (q : ℕ) (X : ZMod m → (rootsOfUnity m E →* L)) (u : ι → ZMod m) :=
  (-1:L)^(m-2) * projected (fun a ↦ X a) u (fun z ↦ Nat.card (FixedLine q z))

theorem line_eigenvalue (hn : ∀ i, s i ≠ 0) (hc : Function.Injective χ)
    (hX : ∀ b y, y ≠ 0 → X b (tag f d y) = χ b y) (i : ι) :
    middleTrace (Fintype.card F) X (fun x ↦ exponentAt s x + s i) =
      eigenvalue s χ i := by
  have hn' := (surviving_iff s hn (s i)).mpr ⟨i,rfl⟩
  rw [middleTrace,projected_eq (χ := χ)
    (fun x ↦ cancellation hc hX (hn' x)) (fun x y ↦ hX _ y)
    (projective_count f d),eigenvalue,mul_div_assoc]

end BUFM.Dwork.Fermat

end
end


-- Positive.CharacterOfTuple
section


/-! # Distinguishing the full diagonal characters of a Fermat hypersurface -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

abbrev tupleChar (X : ZMod m → B →* Ω) (u : α → ZMod m) (z : α → B) : Ω :=
  weight (fun i ↦ X i) u z

theorem tuple_mul (u : α → ZMod m) (z w : α → B) :
    tupleChar X u (z*w) = tupleChar X u z * tupleChar X u w := by
  simp only [tupleChar,weight,Pi.mul_apply,map_mul,prod_mul_distrib]

theorem tuple_one (u : α → ZMod m) : tupleChar X u 1 = 1 := by
  simp only [tupleChar,weight,Pi.one_apply,map_one,prod_const_one]

theorem tuple_ne (X : ZMod m → B →* Ω) (u : α → ZMod m) (z : α → B) :
    tupleChar X u z ≠ 0 := by
  have h := tuple_mul (X := X) u z z⁻¹
  rw [mul_inv_cancel,tuple_one] at h
  exact fun hz ↦ one_ne_zero (h.trans (by rw [hz,zero_mul]))

theorem tuple_single (i : α) (t : B) :
    tupleChar X u (Pi.mulSingle i t) = X (u i) t := by
  unfold tupleChar weight
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ h ↦ by
    simp only [Pi.mulSingle_eq_of_ne h,map_one]),Pi.mulSingle_eq_same]

theorem tuple_injective (hX : Function.Injective X) (h : ∀ z, tupleChar X u z = tupleChar X v z) :
    u = v := by
  ext i
  refine hX (MonoidHom.ext (fun t ↦ ?_))
  simpa only [tuple_single] using h (Pi.mulSingle i t)

end BUFM.Dwork.Fermat

end
end


-- Positive.TupleRestriction
section


/-! # Characters equal on the product-one subgroup differ by a constant exponent -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

theorem product_single (i : α) (t : B) : ∏ j : α, (Pi.mulSingle i t : α → B) j = t := by
  rw [prod_eq_single_of_mem i (mem_univ _) (fun _ _ h ↦ by rw [Pi.mulSingle_eq_of_ne h]),
    Pi.mulSingle_eq_same]

def same_on_kernel (X : ZMod m → B →* Ω) (u v : α → ZMod m) : Prop :=
  ∀ z : α → B, (∏ i, z i) = 1 → tupleChar X u z = tupleChar X v z

theorem ratio_on_kernel (h : same_on_kernel X u v) (i j : α) (t : B) :
    X (u i) t * (X (u j) t)⁻¹ = X (v i) t * (X (v j) t)⁻¹ := by
  let z : α → B := Pi.mulSingle i t * Pi.mulSingle j t⁻¹
  have hz : ∏ l : α, z l = 1 := by
    simp only [z,Pi.mul_apply,prod_mul_distrib,product_single,mul_inv_cancel]
  simpa only [z,tuple_mul,tuple_single,map_inv] using h z hz

/-- It suffices to test character differences on the values of
nonzero elements of the finite residue field. -/
def separates_differences (X : ZMod m → B →* Ω) : Prop :=
  ∀ i j a b, (∀ t, X i t * (X j t)⁻¹ = X a t * (X b t)⁻¹) → i-j = a-b

theorem restriction_translation [Nonempty α] (hs : separates_differences X)
    (h : same_on_kernel X u v) : ∃ b, ∀ i, u i = v i + b := by
  let j := Classical.arbitrary α
  refine ⟨u j - v j, fun i ↦ ?_⟩
  have he := hs _ _ _ _ (ratio_on_kernel h i j)
  rw [← sub_add_cancel (u i) (u j),he]
  abel

end BUFM.Dwork.Fermat

end
end


-- Positive.FermatTuples
section



/-! # The Fermat tuples lying over the prescribed character of the product-one subgroup -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] [Nonempty ι]

/-- Index set for the primitive part of the odd middle cohomology. -/
@[ext]
structure Characters (α : Type u) [Fintype α] (m : ℕ) [NeZero m] where
  val : α → ZMod m
  prop : (∀ j, val j ≠ 0) ∧ ∑ j, val j = 0

instance charFin : Fintype (Characters α m) :=
  Fintype.ofInjective Characters.val (fun _ _ h ↦ Characters.ext h)

structure Admissible (s : ι → ZMod m) : Prop where
  injective : Function.Injective s
  nonzero : ∀ i, s i ≠ 0
  odd : Odd m
  zero : ∑ i, s i = 0

namespace Admissible
variable (h : Admissible s)

def row (i : ι) : Characters (Slots s) m :=
  ⟨fun j ↦ exponentAt s j + s i,(surviving_iff s h.nonzero (s i)).mpr ⟨i,rfl⟩,
    character_sum h.injective h.odd h.zero _⟩

omit [Nonempty ι] in
theorem row_injective : Function.Injective h.row := by
  intro i j he
  have hh := congrFun (congrArg Characters.val he) (.inl i)
  exact h.injective (add_left_cancel hh)

theorem in_rows (hX : separates_differences X)
    (v : Characters (Slots s) m) (h₀ : same_on_kernel X v.val (exponentAt s)) :
    v ∈ Set.range h.row := by
  obtain ⟨b,hb⟩ := restriction_translation hX h₀
  have hn (i) : exponentAt s i + b ≠ 0 := by rw [← hb];exact v.prop.1 i
  obtain ⟨i,rfl⟩ := (surviving_iff _ h.nonzero _).mp hn
  exact ⟨i,Characters.ext (funext fun j ↦ (hb j).symm)⟩
end Admissible

end BUFM.Dwork.Fermat

end
end


-- Positive.CharacterDifferences
section


/-! # The characters defined by the point count separate differences of exponents -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable {F : Type v} [Field F] {χ : AddChar (ZMod m) (MulChar F Ω)}
    {π : F → B}

theorem differences_of_tag (hc : Function.Injective χ)
    (hX : ∀ b y, y ≠ 0 → X b (π y) = χ b y) :
    separates_differences X := by
  intro i j a b h
  apply sub_eq_sub_iff_add_eq_add.mpr
  apply hc
  rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
  refine MulChar.ext (fun y ↦ ?_)
  have he := h (π y.val)
  simp only [hX _ _ y.ne_zero,← div_eq_mul_inv] at he
  have hn (r : ZMod m) : χ r y.val ≠ 0 := (y.isUnit.map (χ r)).ne_zero
  rw [MulChar.mul_apply,MulChar.mul_apply]
  exact (div_eq_div_iff (hn j) (hn b)).mp he

theorem injective_of_differences (hs : separates_differences X) : Function.Injective X := by
  intro i j hij
  simpa using hs i 0 j 0 (fun _ ↦ by rw [hij])

end BUFM.Dwork.Fermat

end
end


-- Positive.DiagonalFermat
section



/-! # Eigenlines and their diagonal action on primitive Fermat cohomology -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] [Nonempty ι]

omit [NeZero m] in
theorem translation_iff [Nonempty α] (hs : separates_differences X)
    (ha : ∀ a b t, X (a+b) t = X a t * X b t) :
    same_on_kernel X u v ↔ ∃ b, ∀ i, u i = v i + b := by
  refine ⟨restriction_translation hs,?_⟩
  rintro ⟨b,hb⟩ z hz
  unfold tupleChar weight
  simp only [hb,ha,prod_mul_distrib]
  rw [← map_prod,hz,map_one,mul_one]

def fullDiagonal (X : ZMod m → B →* Ω) (z : α → B) :
    Matrix (Characters α m) (Characters α m) Ω :=
  diagonal fun w ↦ (tupleChar X w.val z)⁻¹

theorem diagonal_only (hs : separates_differences X)
    (M : Matrix (Characters α m) (Characters α m) Ω)
    (h : ∀ z, fullDiagonal X z * M = M * fullDiagonal X z) :
    M = diagonal fun i ↦ M i i := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ he]
  by_contra hn
  apply he
  refine Characters.ext (tuple_injective (injective_of_differences hs) (fun z ↦ ?_))
  have hr := congrArg (fun T ↦ T i j) (h z)
  simp only [fullDiagonal,diagonal_mul,mul_diagonal] at hr
  exact inv_injective (mul_right_cancel₀ hn (hr.trans (mul_comm _ _)))

theorem component_rows (hs : separates_differences X) (h : Admissible s)
    (U : Matrix (Characters (Slots s) m) ι Ω)
    (hU : ∀ z : Slots s → B, (∏ i, z i) = 1 →
      fullDiagonal X z * U = (tupleChar X (exponentAt s) z)⁻¹ • U)
    (i : Characters (Slots s) m) (hi : i ∉ Set.range h.row) (j : ι) : U i j = 0 := by
  by_contra hn
  refine hi (h.in_rows hs i (fun z hz ↦ ?_))
  have hr := congrArg (fun T ↦ T i j) (hU z hz)
  simp only [fullDiagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hr
  exact inv_injective (mul_right_cancel₀ hn hr)

end BUFM.Dwork.Fermat

end
end


-- Positive.FermatOrthogonality
section


/-! # Orthogonality for different Fermat tuples on the full diagonal group -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [Fintype B]

theorem tuple_orthogonal (hX : Function.Injective X) (hne : u ≠ v) :
    ∑ z : α → B, tupleChar X u z * (tupleChar X v z)⁻¹ = 0 := by
  let f := fun z ↦ tupleChar X u z * (tupleChar X v z)⁻¹
  have hm (z w : α → B) : f (z*w) = f z * f w := by
    simp only [f,tuple_mul,mul_inv]
    ring
  by_contra h
  refine hne (tuple_injective hX (fun z ↦ ?_))
  apply (div_eq_one_iff_eq (tuple_ne _ _ _)).mp
  rw [div_eq_mul_inv]
  apply mul_right_cancel₀ h
  rw [one_mul,mul_sum]
  change (∑ w, f z * f w) = ∑ w, f w
  simp_rw [← hm]
  exact Equiv.sum_comp (Equiv.mulLeft z) f

theorem tuple_orthogonal_self (X : ZMod m → B →* Ω) (u : α → ZMod m) :
    ∑ z : α → B, tupleChar X u z * (tupleChar X u z)⁻¹ = Fintype.card (α → B) := by
  simp only [mul_inv_cancel₀ (tuple_ne X u _),sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem tuple_zero (hX : Function.Injective X) (h₀ : ∀ t, X 0 t = 1) (hu : u ≠ 0) :
    ∑ z : α → B, tupleChar X u z = 0 := by
  have h (z : α → B) : tupleChar X 0 z = 1 := by
    simp only [tupleChar,weight,Pi.zero_apply,h₀,prod_const_one]
  simpa only [h,inv_one,mul_one] using tuple_orthogonal hX hu

end BUFM.Dwork.Fermat

end
end
