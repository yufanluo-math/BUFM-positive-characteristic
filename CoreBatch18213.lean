import CoreBatch18190
import BrCupFinitary
import CoreBatch18135
import CoreBatch18186
import SpecLawSpectrum
import CoreBatch18210


-- BrCupReal
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {C : CompactSupport.Action G L} {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Journal.Liu AtReal
variable {π : GK K →* G} {τ : K →+* ℂ} {D : CompactSupport.Action G (Mu K p b)}

lemma htwo_pos_real [Finite M] (h : RealLift τ c)
    (A : CompactSupport.Action h.subgroup M) : 0 < h₂ A := by
  haveI := h.finite
  haveI := discrete_real h
  rw [← real_orders (real_generator h)]
  exact Nat.card_pos_iff.mpr ⟨inferInstance,Finite.of_surjective (qOne A) (Segment.onto _ _)⟩

lemma real_lower [Finite M] (h : RealLift τ c) (hd : KRam.Compatible π D)
    (A : CompactSupport.Action G M) (hm : ∀ m : M, p^b • m = 0) :
    h₀ (A.comp (π.comp h.subgroup.subtype)) *
      h₀ ((dual A D).comp (π.comp h.subgroup.subtype)) ≤
      h₂ ((dual A D).comp (π.comp h.subgroup.subtype)) * Nat.card M := by
  haveI := h.finite
  haveI := discrete_real h
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  let V := (dual A D).comp (π.comp h.subgroup.subtype)
  let T := A (π c)
  let L := dualNorm K p b T (square π A h)
  have e : Nat.card L.ker = h₀ (A.comp (π.comp h.subgroup.subtype)) := by
    rw [real_at π A h]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card L.range from Nat.card_pos)
    rw [← card_hom L]
    exact (dual_card K hm).trans (norm_card K hm T (square π A h)).symm
  have hneg (w : Mu K p b) : D (π c) w = -w := by
    apply valMu_injective
    exact (congrArg valSc (hd c w)).trans (Journal.Liu.on_roots h w)
  have he (y : L.ker) : AtReal.norm V h.generator y.val = 0 := by
    apply AddMonoidHom.ext
    intro x
    have hz : y.val (x - T x) = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val (AddMonoidHom.mem_ker.mp y.prop)) x
    change y.val x + D (π c) (y.val (A (π c)⁻¹ x)) = 0
    have hi : (π c)⁻¹ = π c := by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul,show c*c = 1 from congrArg Subtype.val (real_generator h).square,map_one]
    rw [hi,hneg,← sub_eq_add_neg,← map_sub]
    exact hz
  let k : L.ker → cocycles V := fun y ↦
    ⟨_,test_cycle (real_generator h) (he y)⟩
  have hi : Function.Injective k := by
    intro y z hy
    have hh : AtReal.test y.val h.generator = AtReal.test z.val h.generator :=
      congrFun (congrArg Subtype.val hy) _
    exact Subtype.ext (by simpa [AtReal.test,(real_generator h).ne] using hh)
  have hh : Nat.card (cocycles V) * h₀ V = h₁ V * Nat.card (M →+ Mu K p b) := by
    apply count_invariants
    rintro _ ⟨x,rfl⟩
    exact coboundary (.of_discrete V) x
  rw [real_orders (real_generator h),show Nat.card (M →+ Mu K p b) = Nat.card M from
    dual_card K hm] at hh
  rw [← e]
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective k hi)).trans_eq hh


end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrCupProducts
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 315000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

namespace Context
variable (C : Context K G U p b)
variable [T2Space G]

variable [Fintype U] [Finite M]

lemma dual_comp {H : Type u} [Group H] (i : H →* G) :
    (dual A B).comp i = dual (A.comp i) (B.comp i) := by
  apply MonoidHom.ext
  intro g
  apply AddMonoidHom.ext
  intro j
  apply AddMonoidHom.ext
  intro m
  change B (i g) (j (A ((i g)⁻¹) m)) = B (i g) (j (A (i g⁻¹) m))
  rw [map_inv i g]

lemma finite_place (v : C.S) (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    let i := C.localities.i (C.labels (.inl v))
    h₁ (A.comp i) ≤ h₂ (A.comp i) * h₂ ((dual A C.W).comp i) * Nat.card M ^ localDegree p v.val := by
  obtain ⟨w,hw,e⟩ := C.at_finite v
  change h₁ (A.comp (C.π.comp (C.H (C.labels (.inl v))).subtype)) ≤
    h₂ (A.comp (C.π.comp (C.H (C.labels (.inl v))).subtype)) *
    h₂ ((dual A C.W).comp (C.π.comp (C.H (C.labels (.inl v))).subtype)) * _
  rw [e,dual_comp]
  have hi : Continuous (C.π.comp (decomp w).subtype) := C.q.quotient.continuous.comp continuous_subtype_val
  exact finite_local_ineq C.d hw C.hb
    (A₀:=A.comp (C.π.comp (decomp w).subtype)) (ha.comp_continuous hi) hm
    (Last.sub_compatible C.eq b (decomp w)) (C.smooth.comp_continuous hi)

lemma real_place (j : C.R.W) (hm : ∀ x : M, p^b • x = 0) :
    let i := C.localities.i (C.labels (.inr j))
    h₁ (A.comp i) * h₀ (A.comp (atReal C.π C.R j)) *
      h₀ ((dual A C.W).comp (atReal C.π C.R j)) ≤
      h₂ (A.comp i) * h₂ ((dual A C.W).comp i) * Nat.card M := by
  change h₁ (A.comp (C.π.comp (C.H (C.labels (.inr j))).subtype)) * _ * _ ≤
    h₂ (A.comp (C.π.comp (C.H (C.labels (.inr j))).subtype)) *
    h₂ ((dual A C.W).comp (C.π.comp (C.H (C.labels (.inr j))).subtype)) * _
  letI := AtReal.discrete_real (C.R.lift j)
  rw [C.at_infinite,AtReal.real_orders (AtReal.real_generator (C.R.lift j)),
    mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (real_lower (C.R.lift j) C.compatible A hm)

lemma prod_split [Fintype C.S] (a : U → ℕ) :
    ∏ i, a i = (∏ v : C.S, a (C.labels (.inl v))) *
      (∏ i : C.R.W, a (C.labels (.inr i))) := by
  rw [← C.labels.prod_comp a,Fintype.prod_sum_type]


lemma positive_site (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0)
    (i : U) : 0 < h₁ (A.comp (C.localities.i i)) ∧ 0 < h₂ (A.comp (C.localities.i i)) := by
  change 0 < h₁ (A.comp (C.π.comp (C.H i).subtype)) ∧
    0 < h₂ (A.comp (C.π.comp (C.H i).subtype))
  have h := C.sites i
  generalize C.H i = H at h ⊢
  generalize C.f i = j at h
  cases h with
  | finite v w hw =>
    let L := A.comp (C.π.comp (decomp w).subtype)
    have hl : IsLocallyConstant L := ha.comp_continuous
      (C.q.quotient.continuous.comp continuous_subtype_val)
    have t := bounded_local C.d hw C.hb hl hm
    haveI := t.two
    haveI := t.one
    rw [← two_order]
    haveI : Finite (Segment.HOne L) := Finite.of_surjective _ (Segment.onto _ _)
    exact ⟨Nat.card_pos (α:=Segment.HOne L), Nat.card_pos (α:=HTwo L)⟩
  | real j =>
    letI := AtReal.discrete_real (C.R.lift j)
    rw [AtReal.real_orders (AtReal.real_generator (C.R.lift j)),and_self]
    exact htwo_pos_real (C.R.lift j) _


lemma combine {x y v w a b i j m : ℕ} (hf : x ≤ v*a*m) (hr : y*i*j ≤ w*b*m) :
    x*y*i*j ≤ v*w*(a*b)*(m*m) := by
  refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul hf hr).trans_eq ?_) <;> ac_rfl

lemma product_bound (ha : IsLocallyConstant A)
    (hm : ∀ x : M, p^b • x = 0) :
    LocalProduct C.localities A (dual A C.W) := by
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  letI := C.hs.fintype
  have he := C.arch_order (dual_lc ha C.smooth) (annDual M)
  rw [show Nat.card (M →+ Mu K p b) = Nat.card M from Journal.Liu.dual_card K hm] at he
  refine ⟨Nat.card M ^ Module.finrank ℚ K,_,_,pow_pos (Nat.card_pos (α:=M)) _,
    C.arch_order ha hm,he,?_⟩
  let P : U → ℕ := fun i ↦ h₁ (A.comp (C.localities.i i))
  let Q : U → ℕ := fun i ↦ h₂ (A.comp (C.localities.i i))
  let T : U → ℕ := fun i ↦ h₂ ((dual A C.W).comp (C.localities.i i))
  let I : C.R.W → ℕ := fun i ↦ h₀ (A.comp (atReal C.π C.R i))
  let J : C.R.W → ℕ := fun i ↦ h₀ ((dual A C.W).comp (atReal C.π C.R i))
  let m := Nat.card M
  have hf : (∏ v : C.S, P (C.labels (.inl v))) ≤
      ∏ v : C.S, Q (C.labels (.inl v)) * T (C.labels (.inl v)) * m ^ localDegree p v.val :=
    Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun v _ ↦ C.finite_place v ha hm)
  have hr : (∏ i, P (C.labels (.inr i)) * I i * J i) ≤
      ∏ i, Q (C.labels (.inr i)) * T (C.labels (.inr i)) * m :=
    Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ C.real_place i hm)
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,C.degrees] at hf
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Sites.embeddings] at hr
  change (∏ i, P i) * (∏ i, I i) * (∏ i, J i) ≤ (∏ i, Q i) * (∏ i, T i) * _
  rw [C.prod_split P,C.prod_split Q,C.prod_split T]
  exact combine hf hr

lemma from_top {r : HCThree C.W C.localities →+ CompactSupport.Circle}
    (hr : Function.Injective r) (ht : TopPairing r)
    (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0)
    (hw : IsLocallyConstant C.W) :
    CompactSecond.FiniteRing.Detection.tests C.localities ha hw := by
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M →+ Mu K p b)
  have h' := dual_lc ha hw
  have hm' := annDual (p:=p) (b:=b) (K:=K) M
  exact ht.tests hr ha hw hm (C.bounded ha hm) (C.bounded h' hm')
    (C.bounded (dual_lc h' hw) (annDual _))
    (C.high ha hm) (C.high h' hm') (C.product_bound ha hm)
    (Finset.prod_pos (fun i _ ↦ (C.positive_site ha hm i).1))
    (Finset.prod_pos (fun i _ ↦ (C.positive_site h' hm' i).2))

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end








end


-- BrCupEpi
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
lemma epi [Finite M] [Finite N] {j : M →+ N}
    (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0)
    (hb : IsLocallyConstant B) (hn : ∀ x : N, p^b • x = 0)
    (hj : LocalRank.Equivariant A B j) (hs : Function.Surjective j) :
    Function.Surjective (cov C.localities hj) := by
  intro x
  obtain ⟨y,he,hz⟩ := C.finite_supported hb hn x
  have h (i) : ∃ z, down (local_eq hj C.localities i) z = y i := by
    obtain ⟨v|u,rfl⟩ := C.labels.surjective i
    · exact C.lift_fin ha hm hj hs v _
    exact ⟨0,(map_zero _).trans (hz u).symm⟩
  choose z e using h
  refine ⟨connectTwo A C.localities z,?_⟩
  rw [connect_natural,show atTwo C.localities hj z = y from funext e,he]

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrCupScalar
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

lemma separates (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b) [Finite M]
    {A : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}
    (ha : IsLocallyConstant A) (hm : ∀ m : M, p^b • m = 0)
    (hd : Compatible D (decomp w).subtype) {j : M →+ Mu K p b}
    (hj : LocalRank.Equivariant A D j) (hn : j ≠ 0) :
    ∃ x : HTwo A, down hj x ≠ 0 := by
  let k := (Mu K p b).subtype.comp j
  have hk : k ≠ 0 := fun e ↦ hn (AddMonoidHom.ext
    (fun m ↦ Subtype.ext (DFunLike.congr_fun e m)))
  have he (g m) : k (A g m) = algebraic (decomp w).subtype g (k m) :=
    (congrArg Subtype.val (hj g m)).trans (hd.acts g _)
  obtain ⟨z,hz⟩ := at_finite (standard d) (dimension d p) hb hw
    (AlgebraicUnits.chart_exists hw).some hm A ha k hk he
  refine ⟨qTwo _ z,fun e ↦ ?_⟩
  have h := congrArg (NormSymbol.brauer hd) e
  rw [down_apply,brauer_value,map_zero] at h
  exact hz _ (fun _ _ ↦ rfl) (by rw [h,map_zero])

namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
lemma choice (i : U) :
    ∃ ψ : Invariant (C.H i).subtype, TraceAt (traces C.d) C.R (C.f i) (C.H i) ψ := by
  have h := C.sites i
  generalize C.H i = H at h ⊢
  generalize C.f i = j at h ⊢
  cases h with
  | finite v w h => exact ⟨_,.finite v w h⟩
  | real j => exact ⟨_,.real j⟩

def ψ (i : U) : Invariant (C.H i).subtype := (C.choice i).choose
lemma hψ (i : U) : TraceAt (traces C.d) C.R (C.f i) (C.H i) (C.ψ i) :=
  (C.choice i).choose_spec

def readSite (i : U) : HTwo (C.W.comp (C.localities.i i)) →+ CompactSupport.Circle :=
  (C.ψ i).comp (NormSymbol.brauer (Last.sub_compatible C.eq b (C.H i)))

lemma read_inj (i : U) : Function.Injective (C.readSite i) :=
  Last.site_inj (C.hψ i) _

variable [Fintype U]

def total : LTwo C.W C.localities →+ CompactSupport.Circle :=
  sum_invariants C.H C.ψ C.q.quotient.continuous C.eq b

lemma scalar_kernel :
    C.total.ker = (connectTwo C.W C.localities).ker := by
  have h := Last.exactness C.d C.t p C.S C.hs C.hp C.R C.f C.hf C.H C.ψ C.hψ
    C.π C.q C.e C.levels C.eq b C.hb
  rw [AddMonoidHom.exact_iff,pairing_kernel] at h
  exact h.trans (local_two_exact _ _).symm

lemma top_onto : Function.Surjective (connectTwo C.W C.localities) := by
  haveI := finite_mu K p b
  exact C.connect_surj C.smooth (fun x ↦ Subtype.ext x.prop)

def scalar : HCThree C.W C.localities →+ CompactSupport.Circle :=
  (connectTwo C.W C.localities).liftOfSurjective C.top_onto ⟨C.total,C.scalar_kernel.ge⟩

lemma scalar_eq (x : LTwo C.W C.localities) :
    C.scalar (connectTwo C.W C.localities x) = C.total x := by simp [scalar]

lemma scalar_inj : Function.Injective C.scalar := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := C.top_onto y
  rw [C.scalar_eq] at hy
  exact AddMonoidHom.mem_ker.mp (C.scalar_kernel.le (AddMonoidHom.mem_ker.mpr hy))

lemma total_at (i : U) (x : LTwo C.W C.localities) (hx : ∀ j, j ≠ i → x j = 0) :
    C.total x = C.readSite i (x i) := by
  change ∑ j, C.readSite j (x j) = _
  rw [Finset.sum_eq_single i]
  · exact fun j _ e ↦ by rw [hx j e,map_zero]
  simp

lemma sees [Finite M] (ha : IsLocallyConstant A) (hm : ∀ m : M, p^b • m = 0)
    {j : M →+ Mu K p b} (hj : LocalRank.Equivariant A C.W j) (hn : j ≠ 0) :
    ∃ i, ∃ x, down (local_eq hj C.localities i) x ≠ 0 := by
  obtain ⟨v⟩ := Journal.Poitou.Ces.has_finite_site C.hp
  obtain ⟨w,hw,e⟩ := C.at_finite v
  let F := fun J : Subgroup (GK K) ↦
    @LocalRank.down J _ _ _ _ _ _ _ (A.comp (C.π.comp J.subtype))
      (C.W.comp (C.π.comp J.subtype)) j (fun g ↦ hj (C.π g.val))
  refine ⟨C.labels (.inl v),?_⟩
  change ∃ x, F (C.H (C.labels (.inl v))) x ≠ 0
  rw [e]
  exact separates C.d hw C.hb (A:=A.comp (C.π.comp (decomp w).subtype))
    (ha.comp_continuous (C.q.quotient.continuous.comp continuous_subtype_val))
    hm (Last.sub_compatible C.eq b (decomp w)) (fun _ ↦ hj _) hn

lemma inj [Finite M] (ha : IsLocallyConstant A) (hm : ∀ m : M, p^b • m = 0) :
    Function.Injective (pair3 A C.W C.scalar) := by
  rw [injective_iff_map_eq_zero]
  intro j hj
  by_contra hn
  have e : LocalRank.Equivariant A C.W j.val := inv_equivariant j
  obtain ⟨i,x,hx⟩ := C.sees ha hm e (fun h ↦ hn (Subtype.ext h))
  let y : LTwo A C.localities := Pi.single i x
  have h := DFunLike.congr_fun hj (connectTwo _ _ y)
  rw [pair3_apply,connect_natural,C.scalar_eq,C.total_at i] at h
  · have he : atTwo C.localities e y i = 0 :=
      C.read_inj i (h.trans (map_zero _).symm)
    change down (local_eq e C.localities i) (y i) = 0 at he
    rw [show y i = x from Pi.single_eq_same _ _] at he
    exact hx he
  intro k hk
  change down (local_eq e C.localities k) (y k) = 0
  rw [show y k = 0 from Pi.single_eq_of_ne hk _,map_zero]

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrCupOrbit
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector
namespace Orbit
variable {H : Subgroup G}

abbrev perm (H : Subgroup G) (N : Type u) [AddCommGroup N] :=
  act (LocalRank.trivial H N)

lemma apply (g : G) (x : X₀ H) (m : X₀ H → N) :
    perm H N g m (g • x) = m x := step _ _ _ _

lemma smooth (N : Type u) [AddCommGroup N] [Finite (X₀ H)]
    (ho : IsOpen (H : Set G)) : IsLocallyConstant (perm H N) :=
  act_lc _ ho (IsLocallyConstant.const 1)

variable [Fintype (X₀ H)]
variable (H) (E : ZMod (p^b) ≃+ N) (A : CompactSupport.Action G M)
    (hm : ∀ x : M, p^b • x = 0)

def component (m : M) : N →+ M :=
  letI := AddCommGroup.zmodModule hm
  AddMonoidHom.mk' (fun n ↦ (E.symm n) • m) fun x y ↦ by simp only [map_add,add_smul]

lemma component_one (m : M) : component E hm m (E 1) = m := by
  letI := AddCommGroup.zmodModule hm
  change (E.symm (E 1)) • m = m
  rw [E.symm_apply_apply,one_smul]

def send (m : M) : (X₀ H → N) →+ M :=
  AddMonoidHom.mk' (fun x ↦ ∑ i, A (rep H i) (component E hm m (x i)))
    (fun _ _ ↦ by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

lemma generator (m : M) : send H E A hm m (Pi.single (origin H) (E 1)) = m := by
  change (∑ i, A (rep H i) (component E hm m
    (Pi.single (f:=fun _ ↦ N) (origin H) (E 1) i))) = m
  rw [Finset.sum_eq_single (origin H),Pi.single_eq_same,component_one,rep_origin,
    map_one,AddMonoid.End.one_apply]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,map_zero,map_zero]
  simp

lemma eq (h : ∀ g : H, ∀ m, A g.val m = m) (m : M) :
    LocalRank.Equivariant (perm H N) A (send H E A hm m) := by
  intro g x
  let q (z : X₀ H) := A (rep H z) (component E hm m (perm H N g x z))
  change (∑ z, q z) = A g (∑ i, A (rep H i) (component E hm m (x i)))
  rw [← Equiv.sum_comp (MulAction.toPerm g) q,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change A (rep H (g • i)) (component E hm m (perm H N g x (g • i))) = _
  rw [apply,← act_mul,← mul_f,act_mul,h]

end Orbit

namespace Orbit
variable {H : Subgroup G}
lemma annPi {I : Type u} (h : ∀ x : M, p^b • x = 0) (f : I → M) :
    p^b • f = 0 := funext fun i ↦ h (f i)
lemma annRoots (x : Mu K p b) : p^b • x = 0 := Subtype.ext x.property

def basis (K : Type u) [Field K] [NumberField K] (p b : ℕ) [Fact p.Prime] :
    ZMod (p^b) ≃+ Mu K p b :=
  identify (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)).choose_spec

lemma card_roots : Nat.card ↥(Mu K p b) = p^b :=
  (Nat.card_congr (basis K p b).symm.toEquiv).trans (Nat.card_zmod _)

lemma lower [Finite M] [Finite N] [Finite (X₀ H)] (E : ZMod (p^b) ≃+ N)
    (hm : ∀ x : M, p^b • x = 0) (h : ∀ g : H, ∀ m, A g.val m = m) :
    Nat.card M ≤ Nat.card (invariants (dual (perm H N) A)) := by
  haveI := Signed.finite_maps (M:=M) (T:=X₀ H → N)
  letI := Fintype.ofFinite (X₀ H)
  let f : M → invariants (dual (perm H N) A) :=
    fun m ↦ ⟨send H E A hm m,fixed_of_eq (eq H E A hm h m)⟩
  apply Nat.card_le_card_of_injective f
  intro x y he
  exact (generator H E A hm x).symm.trans
    ((DFunLike.congr_fun (congrArg Subtype.val he) _).trans (generator H E A hm y))

end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrCupCoord
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector
namespace Orbit
variable {H : Subgroup G} {J D : Type u} [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] {δ : J →* G} {x : X₀ H}
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {ρ : D →* J}

lemma at_fixed {g : J} (h : δ g • x = x) (a : X₀ H → M) : perm H M (δ g) a x = a x := by
  have h' := Orbit.apply (δ g) x a
  rwa [h] at h'

variable (hc : Continuous ρ) (hs : ∀ g, δ (ρ g) • x = x)
include hc hs in
lemma along (z : ZTwo ((perm H M).comp δ)) :
    (fun g k ↦ z.val (ρ g) (ρ k) x) ∈ ZTwo (LocalRank.trivial D M) := by
  refine ⟨(z.prop.1.comp_continuous ((hc.comp continuous_fst).prodMk
    (hc.comp continuous_snd))).comp (fun a ↦ a x),?_⟩
  intro g k l
  have he := congrFun (z.prop.2 (ρ g) (ρ k) (ρ l)) x
  simp only [d₂,MonoidHom.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,at_fixed (hs g)] at he
  change z.val (ρ k) (ρ l) x - z.val (ρ (g*k)) (ρ l) x +
    z.val (ρ g) (ρ (k*l)) x - z.val (ρ g) (ρ k) x = 0
  rwa [map_mul,map_mul]

def coordZ (hc : Continuous ρ) (hs : ∀ g, δ (ρ g) • x = x) :
    ZTwo ((perm H M).comp δ) →+ ZTwo (LocalRank.trivial D M) :=
  AddMonoidHom.mk' (fun z ↦ ⟨_,along hc hs z⟩) fun _ _ ↦ rfl

def coord (hc : Continuous ρ) (hs : ∀ g, δ (ρ g) • x = x) :
    HTwo ((perm H M).comp δ) →+ HTwo (LocalRank.trivial D M) :=
  descent (qTwo _) (Segment.onto _ _) ((qTwo _).comp (coordZ hc hs)) (by
    intro z hz
    obtain ⟨b,hb,hb'⟩ := (zero_iff _).mp hz
    apply (zero_iff _).mpr
    refine ⟨fun g ↦ b (ρ g) x, (hb.comp_continuous hc).comp (fun a ↦ a x),?_⟩
    funext g k
    change z.val (ρ g) (ρ k) x = b (ρ g) x + b (ρ k) x - b (ρ (g*k)) x
    rw [hb',d₁,Pi.sub_apply,Pi.add_apply,MonoidHom.comp_apply,at_fixed (hs g),map_mul])

include hc hs in
lemma coord_apply (z : ZTwo ((perm H M).comp δ)) :
    coord hc hs (qTwo _ z) = qTwo _ (coordZ hc hs z) := descent_apply _ _ _ _ _

end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrCupChart
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector
namespace Orbit
variable {H : Subgroup G} {J I : Type u} [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] {δ : J →* G} {t : I → X₀ H}

structure Chart (δ : J →* G) (t : I → X₀ H) where
  r : X₀ H → I
  s : X₀ H → J
  move : ∀ g x, r (δ g • x) = r x
  reach : ∀ x, δ (s x) • t (r x) = x

def makeChart (h : ∀ x, ∃ i, ∃ g, δ g • t i = x) : Chart δ t := by
  let P (x : X₀ H) (i : I) := ∃ g, δ g • t i = x
  have hp (x) : ∃ i, P x i := h x
  let r (x) := (hp x).choose
  have hr (x) : P x (r x) := (hp x).choose_spec
  refine ⟨r,fun x ↦ (hr x).choose,?_,fun x ↦ (hr x).choose_spec⟩
  intro g x
  have e : P (δ g • x) = P x := by
    funext i
    apply propext
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨g⁻¹*k,by rw [map_mul,map_inv,mul_smul,hk,inv_smul_smul]⟩
    rintro ⟨k,rfl⟩
    exact ⟨g*k,by rw [map_mul,mul_smul]⟩
  exact congrArg (fun w : {P : I → Prop // ∃ i, P i} ↦ w.property.choose)
    (show (⟨P (δ g • x),hp _⟩ : {P : I → Prop // ∃ i, P i}) = ⟨P x,hp _⟩ from Subtype.ext e)

namespace Chart
variable (T : Chart δ t)
def rel (g : J) (x : X₀ H) : J := (T.s (δ g • x))⁻¹ * g * T.s x

lemma mul_rel (g : J) (x : X₀ H) : T.s (δ g • x) * T.rel g x = g * T.s x := by
  rw [rel,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

lemma rel_mul (g k : J) (x : X₀ H) :
    T.rel (g*k) x = T.rel g (δ k • x) * T.rel k x := by
  simp only [rel,map_mul,mul_smul]
  group

lemma fixes (g : J) (x : X₀ H) : δ (T.rel g x) • t (T.r x) = t (T.r x) := by
  apply MulAction.injective (δ (T.s (δ g • x)))
  dsimp only
  rw [← mul_smul,← map_mul,mul_rel,map_mul,mul_smul,T.reach]
  conv_rhs => rw [← T.move g x,T.reach]

lemma rel_cont (ho : IsOpen (H:Set G)) (he : Continuous δ) (x : X₀ H) :
    Continuous (fun g ↦ T.rel g ((δ g)⁻¹ • x)) := by
  have hm := ((Cosets.move_lc ho x).comp_continuous he.inv).comp T.s
  simp only [rel,smul_inv_smul]
  exact (continuous_const.mul continuous_id).mul hm.continuous

variable (z : ZTwo ((perm H M).comp δ))

def correction (b : I → J → M) (g : J) (x : X₀ H) : M :=
  z.val g (T.s ((δ g)⁻¹ • x)) x - z.val (T.s x) (T.rel g ((δ g)⁻¹ • x)) x +
    b (T.r x) (T.rel g ((δ g)⁻¹ • x))

lemma correction_lc [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (he : Continuous δ)
    {b : I → J → M} (hb : ∀ i f, Continuous f → (∀ g : J, δ (f g) • t i = t i) →
      IsLocallyConstant (b i ∘ f)) : IsLocallyConstant (T.correction z b) := by
  apply lc_pi
  intro x
  have hm := ((Cosets.move_lc ho x).comp_continuous he.inv).comp T.s
  have hf := T.rel_cont ho he x
  refine (((z.prop.1.comp_continuous (continuous_id.prodMk hm.continuous)).sub
    (z.prop.1.comp_continuous (continuous_const.prodMk hf))).comp
      (fun a ↦ a x)).add (hb (T.r x) _ hf ?_)
  intro g
  have h := T.fixes g ((δ g)⁻¹ • x)
  rwa [← map_inv,T.move,map_inv] at h

lemma correction_diff {b : I → J → M}
    (hb : ∀ i g k, δ g • t i = t i → δ k • t i = t i →
      z.val g k (t i) = b i g + b i k - b i (g*k)) :
    z.val = d₁ ((perm H M).comp δ) (T.correction z b) := by
  funext g k x
  obtain ⟨x,rfl⟩ := MulAction.surjective (δ (g*k)) x
  let u := T.rel g (δ k • x)
  let v := T.rel k x
  let y := T.s (δ g • δ k • x)
  let s := T.s (δ k • x)
  have hu : y * u = g * s := T.mul_rel g _
  have hv : s * v = k * T.s x := T.mul_rel k _
  have e₁ := congrFun (z.prop.2 g k (T.s x)) (δ g • δ k • x)
  have e₂ := congrFun (z.prop.2 g s v) (δ g • δ k • x)
  have e₃ := congrFun (z.prop.2 y u v) (δ g • δ k • x)
  simp only [d₂,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,MonoidHom.comp_apply,Orbit.apply] at e₁ e₂
  simp only [d₂,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,MonoidHom.comp_apply] at e₃
  rw [hv] at e₂
  have hy : δ y • t (T.r x) = δ g • δ k • x := by
    rw [← T.move k x,← T.move g (δ k • x),T.reach]
  have ez : perm H M (δ y) (z.val u v) (δ g • δ k • x) = z.val u v (t (T.r x)) := by
    rw [← hy,Orbit.apply]
  have huz := T.fixes g (δ k • x)
  rw [T.move] at huz
  rw [ez,hb _ _ _ huz (T.fixes k x),hu] at e₃
  dsimp only
  rw [d₁,MonoidHom.comp_apply,map_mul,mul_smul,Pi.sub_apply,Pi.add_apply,Orbit.apply]
  simp only [correction,mul_inv_rev,mul_smul,inv_smul_smul,map_mul,T.rel_mul,T.move]
  have e := congrArg₂ (· + ·) (congrArg₂ (· - ·) e₁ e₂) e₃
  simp only [sub_zero,add_zero] at e
  dsimp only [u,v,s,y] at e
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) (neg_eq_zero.mpr e)

end Chart
end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCupCompat
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector Signed.Earth
namespace Orbit
variable {F : Type u} [Field F] [NumberField F] [Algebra K F]
    {H : Subgroup G} {V : FieldView K F} {π : GK K →* G}
    {W : CompactSupport.Action G (Mu K p b)}

lemma compat (h : KRam.Compatible π W) (e : V.emb.range = H.comap π)
    (hw : ∀ g : H, ∀ m, W g.val m = m) :
    KRam.Compatible (on_group e) (LocalRank.trivial H (Mu F p b)) := by
  intro g x
  let z := (scEquiv V).symm x.val
  have hz : z ∈ Mu K p b := by
    change p^b • (scEquiv V).symm x.val = 0
    rw [← map_nsmul,show p^b • x.val = 0 from x.prop,map_zero]
  have ht := h (V.emb g) ⟨z,hz⟩
  have hn : W (π (V.emb g)) ⟨z,hz⟩ = ⟨z,hz⟩ := hw (on_group e g) _
  rw [hn] at ht
  have he : scEquiv V z = x.val := (scEquiv V).apply_symm_apply _
  change x.val = Sc F g x.val
  rw [← he, ← scChange V g,← ht]

lemma comp_local {π : GK F →* H} (h : KRam.Compatible π (LocalRank.trivial H (Mu F p b)))
    (l : RootIdeal F) :
    NormSymbol.Compatible (LocalRank.trivial (decomp l) (Mu F p b)) (decomp l).subtype :=
  fun g x ↦ congrArg valSc (h g.val x)

end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrCupJoint
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector
namespace Orbit
variable {H : Subgroup G} {J I : Type u} [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] [T2Space J] {δ : J →* G} {t : I → X₀ H}
  {P : I → Type u} [∀ i, Group (P i)] [∀ i, TopologicalSpace (P i)]
  [∀ i, IsTopologicalGroup (P i)] [∀ i, CompactSpace (P i)]
  {ρ : ∀ i, P i →* J}

lemma joint [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (he : Continuous δ)
    (cover : ∀ x, ∃ i, ∃ g, δ g • t i = x)
    (hc : ∀ i, Continuous (ρ i)) (hi : ∀ i, Function.Injective (ρ i))
    (hs : ∀ i g, δ (ρ i g) • t i = t i)
    (hr : ∀ i g, δ g • t i = t i → g ∈ (ρ i).range)
    {a b : HTwo ((perm H M).comp δ)}
    (hab : ∀ i, coord (hc i) (hs i) a = coord (hc i) (hs i) b) : a = b := by
  let T := makeChart cover
  have hz (i) : coord (hc i) (hs i) (a-b) = 0 := by rw [map_sub,hab,sub_self]
  rw [← sub_eq_zero]
  obtain ⟨z,hz'⟩ := Segment.onto _ _ (a-b)
  rw [← hz'] at hz ⊢
  have h (i) : ∃ f : P i → M, IsLocallyConstant f ∧
      ∀ g k, z.val (ρ i g) (ρ i k) (t i) = f g + f k - f (g*k) := by
    have e := hz i
    rw [coord_apply] at e
    obtain ⟨f,hf,hf'⟩ := (zero_iff _).mp e
    exact ⟨f,hf,fun g k ↦ congrFun (congrFun hf' g) k⟩
  choose f hf hf' using h
  let d := fun i ↦ f i ∘ Function.invFun (ρ i)
  refine (zero_iff _).mpr ⟨T.correction z d,T.correction_lc z ho he ?_,T.correction_diff z ?_⟩
  · intro i j hj h'
    have em := ((hc i).isClosedEmbedding (hi i)).isEmbedding.isInducing
    have hci : Continuous (Function.invFun (ρ i) ∘ j) :=
      em.continuous_iff.mpr (by
        rw [show (ρ i) ∘ (Function.invFun (ρ i) ∘ j) = j from
          funext fun g ↦ Function.invFun_eq (hr i _ (h' g))]
        exact hj)
    exact (hf i).comp_continuous hci
  intro i g k hg hk
  obtain ⟨g,rfl⟩ := hr i g hg
  obtain ⟨k,rfl⟩ := hr i k hk
  simp only [d,Function.comp_apply,← map_mul,Function.leftInverse_invFun (hi i) _,hf' i]

end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrCupTransfer
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector
namespace Orbit
variable {H : Subgroup G} {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

lemma transfer [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : ZTwo (LocalRank.trivial H M))
    (g : G) (a : D →* H) (d : D →* G) (ha : Continuous a) (hd : Continuous d)
    (he : ∀ j, g * (a j).val = d j * g) (hs : ∀ j, d j • (g • origin H) = g • origin H) :
    ∃ q : D → M, IsLocallyConstant q ∧ ∀ j k,
      z.val (a j) (a k) - (expand₂ ho z).val (d j) (d k) (g • origin H) =
        q j + q k - q (j*k) := by
  let w := expand₂ ho z
  let x := g • origin H
  let q (j) := w.val g (a j).val x - w.val (d j) g x
  refine ⟨q,?_,?_⟩
  · exact ((w.prop.1.comp_continuous (continuous_const.prodMk ha.subtype_val)).comp
      (fun t ↦ t x)).sub
      ((w.prop.1.comp_continuous (hd.prodMk continuous_const)).comp (fun t ↦ t x))
  intro j k
  have hm : w.val (a j).val (a k).val (origin H) = z.val (a j) (a k) :=
    congrFun (congrFun (congrArg Subtype.val (read_expand₂ ho z)) (a j)) (a k)
  have e := congrFun (Signed.Tunnel.inner2 w (he j) (he k)) (g • origin H)
  have he' (u : X₀ H → M) : perm H M (d j) u (g • origin H) = u (g • origin H) := by
    have e' := Orbit.apply (d j) (g • origin H) u
    rwa [hs j] at e'
  change perm H M g _ (g • origin H) - _ = _ + perm H M (d j) _ (g • origin H) - _ at e
  rw [Orbit.apply,hm,he'] at e
  dsimp only [q]
  rw [map_mul,map_mul,Subgroup.coe_mul]
  exact e

end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrCupPermReal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector Orbit

lemma norm_eq {H : Subgroup G} [Finite (X₀ H)]
    (g : G) (hg : g*g = 1) (hn : ∀ x : X₀ H, g • x ≠ x)
    (a : X₀ H → M) (ha : perm H M g a = a) :
    ∃ y, a = y + perm H M g y := by
  letI := Fintype.ofFinite (X₀ H)
  let e := Fintype.equivFin (X₀ H)
  let y := fun x ↦ if e x < e (g • x) then a x else 0
  refine ⟨y, funext fun x ↦ ?_⟩
  have hs : g • g • x = x := by rw [← mul_smul,hg,one_smul]
  have h : perm H M g y x = y (g • x) := by
    have h' := Orbit.apply g (g • x) y
    rwa [hs] at h'
  have he : a (g • x) = a x := (congrFun ha _).symm.trans (Orbit.apply g x a)
  rw [Pi.add_apply,h]
  dsimp only [y]
  rw [hs,he]
  rcases lt_or_gt_of_ne (e.injective.ne (hn x)) with ht|ht
  · rw [if_pos ht, if_neg (not_lt.mpr ht.le),zero_add]
  rw [if_pos ht, if_neg (not_lt.mpr ht.le),add_zero]

namespace Context
variable (C : Context K G U p b) [T2Space G] {H : Subgroup G}
def FreeAtInfinity (H : Subgroup G) : Prop :=
  ∀ (v : NumberField.InfinitePlace K) (x : X₀ H), C.arch.t v • x ≠ x

lemma shrink (ha : IsLocallyConstant A) :
    ∃ H : Subgroup G, IsOpen (H:Set G) ∧ (∀ g : H, ∀ m, A g.val m = m) ∧
      (∀ g : H, ∀ m, C.W g.val m = m) ∧ C.FreeAtInfinity H := by
  have hex : ∃ l, PadicInt.toZModPow l (-1 : ℤ_[p]) ≠ 1 := by
    by_contra! hn
    have h : (-1 : ℤ_[p]) = 1 :=
      PadicInt.ext_of_toZModPow.mp (fun n ↦ (hn n).trans (map_one _).symm)
    exact two_ne_zero ((one_add_one_eq_two.symm).trans (eq_neg_iff_add_eq_zero.mp h.symm))
  obtain ⟨l,hl⟩ := hex
  let χ := BUFM.Induction.red C.e l
  let P := A.ker ⊓ C.W.ker ⊓ χ.ker
  refine ⟨P,((ha.isOpen_fiber 1).inter (C.smooth.isOpen_fiber 1)).inter
    ((C.levels l).isOpen_fiber 1),fun g x ↦ ?_,fun g x ↦ ?_,?_⟩
  · rw [show A g.val = 1 from g.prop.1.1, AddMonoid.End.one_apply]
  · rw [show C.W g.val = 1 from g.prop.1.2, AddMonoid.End.one_apply]
  intro v x hx
  let g := C.arch.t v
  have ha' := mul_f P g x
  rw [show g • x = x from hx] at ha'
  have he : χ g = 1 := by
    have he' := congrArg χ ha'
    rw [map_mul, map_mul, show χ (Signed.Vector.f P g x).val = 1 from (Signed.Vector.f P g x).prop.2,
      mul_comm _ (χ (rep P x))] at he'
    exact ((Group.isUnit (rep P x)).map χ).mul_left_cancel he'.symm
  change PadicInt.toZModPow l (C.e (C.arch.t v)) = 1 at he
  rw [C.at_arch,C.eq,show cyclotomic K p (C.R.c ((Sites.archimedean C.R).symm v)) = -1 from (C.R.lift _).cyclo p] at he
  exact hl he

lemma perm_real [Finite (X₀ H)] (hf : C.FreeAtInfinity H) (i : C.R.W)
    (z : HTwo ((perm H N).comp (C.localities.i (C.labels (.inr i))))) : z = 0 := by
  obtain ⟨v,rfl⟩ := (Sites.archimedean C.R).symm.surjective i
  letI := C.discrete v
  obtain ⟨z,rfl⟩ := Segment.onto _ _ z
  obtain ⟨m,hm⟩ := norm_eq (C.arch.t v) (C.arch.sq v) (hf v) (note z (C.conj v))
    (note_fixed (C.invol v) z)
  exact note_zero (C.invol v) (m:=m) hm

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrCupRow
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

open Signed.Vector Signed.Earth
namespace Orbit
variable {F : Type u} [Field F] [NumberField F] [Algebra K F]
    [T2Space G] {H : Subgroup G} {V : FieldView K F}
    {S : Set (Place K)} {π : GK K →* G}
    (q : Restricted S π) (e : V.emb.range = H.comap π)
    (hc : KRam.Compatible (on_group e) (LocalRank.trivial H (Mu F p b)))
    (d : FiniteReciprocity.{u})
lemma local_inf {l : RootIdeal F} {u : Place F} (hl : Above l u)
    (z : ZTwo (LocalRank.trivial H (Mu F p b)))
    (x : ZTwo (LocalRank.trivial (decomp l) (Mu F p b)))
    (h : ∃ f : decomp l → Mu F p b, IsLocallyConstant f ∧ ∀ g k,
      z.val (on_group e g.val) (on_group e k.val) - x.val g k =
        f g + f k - f (g*k)) :
    finiteAt d u (KRam.image (on_restricted q e) hc (qTwo _ z)) =
      (traces d u).value hl (NormSymbol.brauer (comp_local hc l) (qTwo _ x)) := by
  obtain ⟨f,hf,hf'⟩ := h
  rw [KRam.image_eq,finite_apply d hl,brauer_value]
  apply congrArg
  rw [← sub_eq_zero,← map_sub]
  apply (zero_iff _).mpr
  refine ⟨fun g ↦ (f g).val,hf.comp Subtype.val,?_⟩
  funext g k
  change (z.val (on_group e g.val) (on_group e k.val)).val - (x.val g k).val =
    (f g).val + Sc F g.val (f k).val - (f (g*k)).val
  rw [← hc g.val (f k)]
  exact congrArg Subtype.val (hf' g k)

lemma row [Finite (X₀ H)] (ho : IsOpen (H:Set G))
    (D : Subgroup (GK K)) (hw : Above w v) (hD : D = decomp w) :
    ∃ r : OverSet F v → (HTwo ((perm H (Mu F p b)).comp (π.comp D.subtype)) →+
        CompactSupport.Circle),
      (∀ a a', (∀ i, r i a = r i a') → a = a') ∧
      (∀ i a, p^b • r i a = 0) ∧
      ∀ (z : ZTwo (LocalRank.trivial H (Mu F p b)))
        (y : ZTwo ((perm H (Mu F p b)).comp (π.comp D.subtype))),
        (∀ g k, y.val g k = (expand₂ ho z).val (π g.val) (π k.val)) →
        ∀ i, finiteAt d i.val (KRam.image (on_restricted q e) hc (qTwo _ z)) = r i (qTwo _ y) := by
  subst D
  let Y := primeFrame q e hw
  let δ := π.comp (decomp w).subtype
  have hd : Continuous δ := q.quotient.continuous.comp continuous_subtype_val
  have hs (i) (g) : δ (Y.ρ i g) • Y.x i = Y.x i :=
    (Y.stabilizer i _).mp ⟨g,rfl⟩
  let φ := fun i ↦ ((traces d i.val).value (Y.hl i)).comp (NormSymbol.brauer (comp_local hc _))
  let r := fun i ↦ (φ i).comp (coord (Y.continuous i) (hs i))
  refine ⟨r,?_,fun i a ↦ Last.site_killed (comp_local hc (Y.l i))
    ((traces d i.val).value (Y.hl i)) (coord (Y.continuous i) (hs i) a),?_⟩
  · intro a a' h
    haveI (i) := compact_decomp (Y.l i)
    haveI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
    apply joint (ρ:=Y.ρ) (t:=Y.x) ho hd Y.cover Y.continuous Y.injective hs
      (fun i g ↦ (Y.stabilizer i g).mpr)
    intro i
    have hi : Function.Injective ((traces d i.val).value (Y.hl i)) :=
      AtCompletion.induced_injective _ _ _
    exact (hi.comp (Last.roots_inj (comp_local hc _))) (h i)
  intro z y hy i
  rw [show r i (qTwo _ y) = φ i (coord (Y.continuous i) (hs i) (qTwo _ y)) from rfl,
    coord_apply]
  apply local_inf q e hc d (Y.hl i)
  let a := (on_group e).comp (decomp (Y.l i)).subtype
  have ha : Continuous a := (on_restricted q e).quotient.continuous.comp continuous_subtype_val
  have hx (j) : π (Y.g i) * (a j).val = (δ.comp (Y.ρ i)) j * π (Y.g i) := by
    change π _ * π (V.emb j.val) = π (Y.ρ i j).val * _
    rw [Y.apply,← map_mul,← map_mul,inv_mul_cancel_right]
  obtain ⟨f,hf,hf'⟩ := transfer ho z (π (Y.g i)) a (δ.comp (Y.ρ i)) ha
    (hd.comp (Y.continuous i)) hx (hs i)
  refine ⟨f,hf,fun g k ↦ ?_⟩
  change z.val (a g) (a k) - y.val (Y.ρ i g) (Y.ρ i k) (Y.x i) = _
  rw [hy]
  exact hf' g k
end Orbit

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end




end


-- SpCompactTest
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

theorem average {z : ℂ} {a e : ℝ} {m : ℕ} {f : Fin (m+1) → ℂ}
    (h : ∀ i, ‖z - f i‖ ≤ a) (hs : ‖∑ i, f i‖ < e * (m + 1)) :
    ‖z‖ ≤ a + e := by
  have h1 : ‖∑ i, (z - f i)‖ ≤ ((m : ℝ) + 1) * a := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun i _ ↦ h i).trans
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_add,
      Nat.cast_one,le_refl]
  have h2 : ‖∑ _ : Fin (m+1), z‖ = ((m:ℝ)+1) * ‖z‖ := by
    rw [Finset.sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,
      Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have h3 := norm_add_le (∑ i, (z - f i)) (∑ i, f i)
  have h4 := h3.trans (add_le_add h1 hs.le)
  rw [Finset.sum_sub_distrib,sub_add_cancel,h2,mul_comm e,← mul_add] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem small_at_cusp {x : Form K n} (hx : Cuspidal x) {g : Point K n}
    {s : Set (Ix.{u} n)} (hs : s.Nonempty) (ht : sᶜ.Nonempty) {a : ℝ}
    (h : ∀ u : Point K n, Radical s u →
      ‖(value x g).down - (value x (u * g)).down‖ ≤ a) :
    ‖(value x g).down‖ ≤ a := by
  refine le_of_forall_pos_le_add fun e he ↦ ?_
  obtain ⟨m,b,hb,hf⟩ := hx s hs ht g 1 e he
  have h1 : Radical s (1:Point K n) := by
    have h' (R : Type u) [CommRing R] : OffBlock s (1 : GL (Ix.{u} n) R) := by
      intro i j _
      change ((1:Matrix (Ix.{u} n) (Ix.{u} n) R) - 1) i j = 0
      rw [sub_self]
      rfl
    exact ⟨h' _,h' _⟩
  have hm := hf 1 h1
  simp only [one_mul,mul_one] at hm
  exact average (fun i ↦ h _ (hb i)) hm

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

theorem compact_test {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {C W : Set G} (hc : IsCompact C) (hw : W ∈ 𝓝 (1 : G)) :
    ∃ t : Finset G, ∀ g ∈ C, ∃ z ∈ t, ∃ a ∈ W, g = z * a := by
  obtain ⟨V,hVW,ho,hv⟩ := mem_nhds_iff.mp hw
  let U := fun z : G ↦ {g : G | z⁻¹ * g ∈ V}
  have h : C ⊆ ⋃ z, U z := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,show x⁻¹ * x ∈ V by simpa using hv⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun z ↦
    ho.preimage (continuous_const.mul continuous_id)) h
  refine ⟨t,?_⟩
  intro g hg
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht hg)
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
  exact ⟨z,a,z⁻¹ * g,hVW ha,(mul_inv_cancel_left _ _).symm⟩

theorem tests {W : Set (Point K n)} (hw : W ∈ 𝓝 (1 : Point K n)) :
    ∃ t : Finset (Point K n), ∀ x : Form K n, Left x → Cuspidal x →
      (∀ (g : Point K n) (a : (realRing K)ˣ),
        ‖(value x (g * (Adelic.scalar n a,1))).down‖ = ‖(value x g).down‖) →
      ∀ B : ℝ, (∀ g : Point K n, ∀ w ∈ W, ‖(value x g).down - (value x (g*w)).down‖ ≤ B) →
        (∀ z ∈ t, value x z = 0) → ∀ g : Point K n, ‖(value x g).down‖ ≤ B := by
  obtain ⟨C,hc,hd⟩ := dichotomy hw
  obtain ⟨t,ht⟩ := compact_test hc hw
  refine ⟨t,?_⟩
  intro x hL hX hZ B hB hz g
  obtain ⟨P,hP⟩ := reduce g
  rw [← hL P g]
  generalize rational P * g = f at hP ⊢
  rcases hd f hP with ha|⟨s,hs,hs',h⟩
  · obtain ⟨a,ha⟩ := ha
    obtain ⟨z,hm,w,hw',he⟩ := ht _ ha
    rw [← hZ f a,he]
    have h := hB z w hw'
    rw [hz z hm] at h
    change ‖(0:ℂ) - _‖ ≤ _ at h
    rwa [zero_sub,norm_neg] at h
  · apply small_at_cusp hX hs hs'
    intro u hu
    obtain ⟨m,w,hw',he⟩ := h u hu
    rw [← hL m (u * f),he]
    exact hB f w hw'

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open CompactFamily

def supNorm (x : Form K n) := ⨆ g : Point K n, ‖(value x g).down‖

variable {X : ClassicalSpace K n} {ω : Idelic K →* ℂˣ}

theorem sup_bound (hb : X.UniformBounds) (x : X.V) (g : Point K n) :
    ‖(value x.val g).down‖ ≤ supNorm x.val := by
  obtain ⟨B,hB⟩ := hb x
  exact le_ciSup (f:=fun g ↦ ‖(value x.val g).down‖) ⟨B,Set.forall_mem_range.mpr hB⟩ g

theorem sup_nonneg (hb : X.UniformBounds) (x : X.V) : 0 ≤ supNorm x.val :=
  (norm_nonneg _).trans (sup_bound hb x 1)

theorem scalar_norm (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (x : X.V) (g : Point K n) (a : (realRing K)ˣ) :
    ‖(value x.val (g * (Adelic.scalar n a,1))).down‖ = ‖(value x.val g).down‖ := by
  rw [← map_one (Adelic.scalar n (R:=FiniteRing K)),h.action]
  change ‖(ω (1,coordinates a)).val * (value x.val g).down‖ = _
  rw [norm_mul,hu,one_mul]

def Equi (X : ClassicalSpace K n) (D : Submodule Coefficient.{u} X.V) : Prop :=
  ∃ W ∈ 𝓝 (1 : Point K n), ∀ x ∈ D, ∀ g : Point K n, ∀ w ∈ W,
    ‖(value x.val g).down - (value x.val (g*w)).down‖ ≤ supNorm x.val / 2

theorem finite_dim (hb : X.UniformBounds) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (D : Submodule Coefficient.{u} X.V) (hd : Equi X D) :
    FiniteDimensional Coefficient.{u} D := by
  obtain ⟨W,hw,hD⟩ := hd
  obtain ⟨t,ht⟩ := tests hw
  let F : D →ₗ[Coefficient.{u}] (↥t → Coefficient.{u}) :=
    LinearMap.pi fun z ↦ (atAdele X z.val).comp D.subtype
  refine FiniteDimensional.of_injective (V₂:=↥t → Coefficient.{u}) F ?_
  intro u v huv
  apply sub_eq_zero.mp
  have hh : F (u-v) = 0 := by
    funext z
    change F u z - F v z = 0
    exact sub_eq_zero.mpr (congrFun huv z)
  generalize u - v = x at hh ⊢
  have h0 := ht x.val.val (X.discrete.left _ x.val.property) (X.discrete.cusp _ x.val.property)
    (scalar_norm h hu x.val) _ (hD _ x.property) (fun z hz ↦ congrFun hh ⟨z,hz⟩)
  have hs : supNorm x.val.val ≤ supNorm x.val.val / 2 := ciSup_le h0
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply ULift.ext
  change (value x.val.val (a,b)).down = 0
  exact norm_le_zero_iff.mp ((h0 (a,b)).trans (by linarith))

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- CFResidual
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

def functional (q : (L ⊗[K] V) →ₗ[L] L) (a : ℤ) :
    space h ψ A i l (steps t H) f →+ D where
  toFun s := t^a * contract l q (FilteredDescent.push i s.val)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem functional_smul (q : (L ⊗[K] V) →ₗ[L] L) (a : ℤ) (c : k)
    (s : space h ψ A i l (steps t H) f) :
    functional q a (c • s) = i (algebraMap k R c) * functional q a s := by
  change t^a * contract l q (Trivialization.push i (algebraMap k R c • s.val)) =
    i (algebraMap k R c) * (t^a * contract l q (Trivialization.push i s.val))
  rw [Canonical.push_smul,map_smul,smul_eq_mul,mul_left_comm]

theorem Cover.finite_remainder (hc : Cover h ψ A i l t H g U) (hg : g ≤ f)
    (hfin : FiniteDimensional k (space h ψ A i l (steps t H) f))
    (ht : t≠0) (hp : t∈H) (hu : ¬Clean H t)
    (hl : ∀ c, l c∈H) (hd : Antitone g) (he : ∀ a, e a∈H)
    (hj : ∀ c, i (algebraMap k R c) = e (algebraMap k E c))
    (hx : x ∈ U.baseChange L) (hf : x ∈ f a) (hn : x ∉ g a) :
    FiniteDimensional k E := by
  obtain ⟨q,hq,hq'⟩ := separator hn
  let z : space h ψ A i l (steps t H) f →+ D := functional q a
  apply FilteredDescent.finite_remainder he hp hu z
  · intro c s
    rw [←hj]
    exact functional_smul q a c s
  intro y
  have hy : t^a * (t^(-a) * e y) = e y := by
    rw [←mul_assoc,←zpow_add₀ ht,add_neg_cancel,zpow_zero,one_mul]
  obtain ⟨s,hs⟩ := hc.lift hg hx hf (t^(-a) * e y) (by rw [hy];exact he y)
  obtain ⟨u,hu',hh⟩ := lattice_depth hl hd ht hp hq' hs
  rw [map_sub,map_smul,contract_push,hq,map_one,smul_eq_mul,mul_one,mul_sub,hy] at hh
  exact ⟨s,u,hu',hh⟩


end BUFM.Periods.FilteredDescent
end

end
