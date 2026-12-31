import BrRamTower
import CoreBatch18136
import CoreBatch18131
import CoreBatch18135
import CoreBatch00231
import CoreBatch10412
import CoreBatch10382
import CoreBatch10554


-- BrRamDegree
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

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

open PadicInt

lemma change_decomp {l : RootIdeal K} {s g : GK K}
    (hs : ∀ x : AInt K, applyInt s x ∈ w ↔ x ∈ l) (hg : g ∈ decomp w) :
    s⁻¹ * g * s ∈ decomp l := by
  intro x
  rw [← hs,← apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,apply_mul,hg,hs]

def Deep (v : Place K) (p b n : ℕ) [Fact p.Prime] : Prop :=
  ∀ w, Above w v → ∃ g ∈ decomp w, ∀ m : ℕ, g^m ∈ (level K p n).ker → p^b ∣ m

lemma deep_eventually (v : Place K) (p b : ℕ) [Fact p.Prime] :
    ∀ᶠ n in atTop, Deep v p b n := by
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg,he⟩ := infinite_at p hw
  obtain ⟨i,hi⟩ := large_level b he
  filter_upwards [eventually_ge_atTop i] with n hn l hl
  obtain ⟨s,hs⟩ := IntegralLevels.transitive v l w hl hw
  refine ⟨s⁻¹*g*s,change_decomp hs hg,fun m hm ↦ hi m ?_⟩
  have hj : (level K p i) ((s⁻¹*g*s)^m) = 1 := lower_level hn hm
  rw [map_pow,map_mul,map_mul,map_inv,show _ * _ * level K p i s = level K p i g by
    rw [mul_comm _ (level K p i s),← mul_assoc,mul_inv_cancel,one_mul]] at hj
  have hh := congrArg Units.val hj
  rwa [Units.val_pow_eq_pow_val,level_val,Units.val_one] at hh

lemma above_chart (A : Chart v w) : Above w v := by
  have e : AlgebraicUnits.prime A.i = w := Ideal.ext (A.place)
  exact e ▸ AlgebraicUnits.above A.i A.onK

lemma field_of_open (H : Subgroup (GK K)) [H.Normal] (ho : IsOpen (H : Set (GK K))) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (V : FieldView K L), V.emb.range = H := by
  let E := IntermediateField.fixedField H
  have he : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen ho⟩
  haveI : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).mp (by rwa [he])
  haveI : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).mp (by rw [he];infer_instance)
  haveI := NumberField.of_module_finite K E
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,FieldView.fromSubfield E,?_⟩
  rw [FieldView.range_eq,FieldView.natural_range,he]

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L] {t : Place L}

lemma deep_degree (V : FieldView K L) (h : Reduction.below K t = v)
    (he : V.emb.range ≤ (level K p n).ker) (hd : Deep v p b n) :
    p^b ∣ Nat.card (LocalBase.D K t) := by
  obtain ⟨l,A,hA⟩ := LocalBase.restriction_range V h
  have hl := above_chart A
  obtain ⟨g,hg,hpow⟩ := hd l hl
  obtain ⟨a,ha⟩ := (A.onto hl).surjective ⟨g,hg⟩
  have hh : Step.restriction V g ∈ LocalBase.D K t := by
    rw [← hA,← (show A.ρ a = g from congrArg Subtype.val ha)]
    exact ⟨a,rfl⟩
  apply hpow
  apply he
  rw [← Step.kernel,MonoidHom.mem_ker,map_pow]
  exact congrArg Subtype.val (pow_card_eq_one' (x:=(⟨_,hh⟩ : LocalBase.D K t)))

end KRam

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrRamRelative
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

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

open PadicInt

lemma level_contains (q : Restricted S π) (hs : ContainsP S p) (n : ℕ) :
    π.ker ≤ (level K p n).ker := by
  rw [q.kernel,rel_le ((level K p n).ker.isClosed_of_isOpen (level_open _ _ _))]
  rintro g ⟨v,hv,w,hw,hg⟩
  change Units.map _ (epsilon K p g) = 1
  rw [inertia_law hw (mt (hs v) hv) hg,map_one]

lemma choose_tower (d : FiniteReciprocity.{u}) (p b : ℕ) [Fact p.Prime]
    (x : Br K) : ∃ n : ℕ, toZModPow n (-1 : ℤ_[p]) ≠ 1 ∧
      ∀ v, finiteAt d v x ≠ 0 → Deep v p b n := by
  obtain ⟨i,hi⟩ := detects_neg p
  have h : ∀ᶠ n in atTop, ∀ v ∈ {v | finiteAt d v x ≠ 0}, Deep v p b n :=
    (support d K x).eventually_all.mpr (fun v _ ↦ deep_eventually v p b)
  obtain ⟨n,h₁,h₂⟩ := (h.and (eventually_ge_atTop i)).exists
  refine ⟨n,?_,h₁⟩
  intro hn
  apply hi
  rw [← cast_toZModPow i n h₂,hn]
  simpa only [map_one] using cast_toZModPow i n h₂ (1 : ℤ_[p])

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

lemma imaginary (V : FieldView K L) (he : V.emb.range ≤ (level K p n).ker)
    (hn : toZModPow n (-1 : ℤ_[p]) ≠ 1) (σ : L →+* ℝ) : False := by
  obtain ⟨g,hg⟩ := lift_exists σ
  have h : level K p n (V.emb g) = 1 := he ⟨g,rfl⟩
  have hv := congrArg Units.val h
  rw [level_val,V.cyclotomic,hg.cyclo,Units.val_one] at hv
  exact hn hv

lemma tower_split (d : FiniteReciprocity.{u}) (V : FieldView K L)
    (Z : ZTwo (Sc K)) (hx : p^b • qTwo _ Z = 0)
    (he : V.emb.range ≤ (level K p n).ker)
    (hn : toZModPow n (-1 : ℤ_[p]) ≠ 1)
    (hd : ∀ v, finiteAt d v (qTwo _ Z) ≠ 0 → Deep v p b n) :
    Split Z V.emb.range := by
  haveI := compact_galois (K:=L)
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have h : qTwo _ (resC V Z) = 0 := by
    apply separated d L
    · intro t
      rw [restrict_finite d V (v:=Reduction.below K t) rfl]
      by_cases hzero : finiteAt d (Reduction.below K t) (qTwo _ Z) = 0
      · rw [hzero,smul_zero]
      obtain ⟨m,hm⟩ := deep_degree V (t:=t) rfl he (hd _ hzero)
      rw [hm,mul_nsmul,← map_nsmul,hx,map_zero,smul_zero]
    exact fun σ ↦ (imaginary V he hn σ).elim
  have hs := ((split_top _).mpr h).descend V.injective (by simp)
  exact hs.smaller (by rintro _ ⟨g,rfl⟩;exact ⟨g,trivial,rfl⟩)

lemma relative_rep (q : Restricted S π) (hs : ContainsP S p)
    (d : FiniteReciprocity.{u}) {x : Br K} (hx : p^b • x = 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (V : FieldView K L) (Z : ZTwo (Sc K)), qTwo _ Z = x ∧
      π.ker ≤ (Step.restriction V).ker ∧ Relative Z (Step.restriction V).ker := by
  obtain ⟨Z,rfl⟩ := Segment.onto (twoBoundaries (Sc K)) (ZTwo (Sc K)) x
  obtain ⟨i,hi,hd⟩ := choose_tower d p b (qTwo _ Z)
  have ho := level_open K p i
  obtain ⟨L,_,_,_,_,V,he⟩ := field_of_open _ ho
  have h := tower_split d V Z hx he.le hi hd
  rw [he] at h
  obtain ⟨z,hz,hr⟩ := h.normalize ho smoothSc (one_zero ho)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,V,z,hz,?_⟩
  rw [Step.kernel,he]
  exact ⟨level_contains q hs _,hr⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrRamRealize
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

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

lemma Down.weaken {B : Type u} [Group B] [TopologicalSpace B] {ρ : GK K →* B}
    (h : π.ker ≤ ρ.ker) (hf : Down ρ f) : Down π f := by
  refine ⟨hf.lc,?_,fun g s hs ↦ hf.fixed' g s (h hs)⟩
  intro g k he
  have hm : g⁻¹*k ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  have he' := h hm
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at he'
  exact hf.same g k he'

lemma realize (q : Restricted S π) (h : Compatible π W) (hz : Relative Z π.ker)
    (hf : Down π f) (h₀ : f 1 = 0)
    (he : ∀ g k, d₁ (Sc K) f g k = p^b • Z.val g k)
    (ha : a ∈ fixed π.ker) (hm : ∀ g, f g - d₀ (Sc K) a g ∈ roots (p^b) π.ker) :
    qTwo _ Z ∈ (image q h).range := by
  obtain ⟨u,hu,eu,hu'⟩ := (hf.sub (Down.d0 ha)).divide hm
  have hu₀ := hu' (by rw [h₀,d₀,sc_one,sub_self,sub_self])
  have hr : Relative (Z - bd hu.lc) π.ker := by
    have hb := hu.relative hu₀
    refine ⟨fun g k hk ↦ ?_,fun g k hg ↦ ?_⟩
    · change Z.val g k - (bd hu.lc).val g k = 0
      rw [hz.right _ _ hk,hb.right _ _ hk,sub_zero]
    · change Z.val g k - (bd hu.lc).val g k = 0
      rw [hz.left _ _ hg,hb.left _ _ hg,sub_zero]
  have hk (g k) : p^b • (Z - bd hu.lc).val g k = 0 := by
    change p^b • (Z.val g k - d₁ (Sc K) u g k) = _
    rw [nsmul_sub,← Signed.Kummer.mult_d1,
      show (fun g ↦ p^b • u g) = (fun g ↦ f g - d₀ (Sc K) a g) from funext eu,
      sc_sub_d1,d₁_d₀,sub_zero,he,sub_self]
  obtain ⟨z,hz'⟩ := descend_two q h hr hk
  refine ⟨qTwo W z,?_⟩
  rw [image_eq,hz',map_sub,bd_zero,sub_zero]

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamRange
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

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

lemma realizes_class (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (d : FiniteReciprocity.{u}) (x : Br K)
    (hx : p^b • x = 0) (hv : ∀ v ∉ S, finiteAt d v x = 0) : x ∈ (image q h).range := by
  obtain ⟨L,_,_,_,_,V,Z,rfl,hq,hz⟩ := relative_rep q hs d hx
  obtain ⟨f,hf,h₀,he⟩ := relative_boundary V hz hx
  obtain ⟨u,D,hu,hD⟩ := order_corrector q hs hq hz hf h₀ he hv
  obtain ⟨a,ha,hm⟩ := correct_all q hs hq hu hD
  have hr : Relative Z π.ker :=
    ⟨fun g k hk ↦ hz.right _ _ (hq hk),fun g k hg ↦ hz.left _ _ (hq hg)⟩
  exact realize q h hr (hf.weaken hq) (h₀ 1 (Subgroup.one_mem _)) he ha hm

theorem image_range [IsTopologicalGroup G] (q : Restricted S π) (hs : ContainsP S p)
    (h : Compatible π W) (d : FiniteReciprocity.{u}) (x : Br K) :
    x ∈ (image q h).range ↔ p^b • x = 0 ∧ ∀ v ∉ S, finiteAt d v x = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨image_killed q h a,fun _ hv ↦ image_away q h d a hv⟩
  exact fun hx ↦ realizes_class q hs h d x hx.1 hx.2

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrEndIndices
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
namespace Last
variable {G U : Type u} [Group G] [TopologicalSpace G]
  {p b : ℕ} [Fact p.Prime] {π : GK K →* G} {e : G →* ℤ_[p]}
  {S : Set (Place K)} {R : Infinity K} {f : U → Place K ⊕ R.W}
  {D : U → Subgroup (GK K)} {φ : ∀ i, Invariant (D i).subtype}

lemma bij_real (t : RealBase K) : Function.Bijective (realEmb (K:=K)) := by
  constructor
  · intro σ τ h
    exact RingHom.ext (fun x ↦ Complex.ofReal_injective (DFunLike.congr_fun h x))
  intro τ
  have h (x : K) : ((τ x).re : ℂ) = τ x := Complex.conj_eq_iff_re.mp (t τ x)
  refine ⟨{ toFun := fun x ↦ (τ x).re
            map_zero' := by simp
            map_add' := by simp
            map_one' := by simp
            map_mul' := fun x y ↦ Complex.ofReal_injective
              (by rw [Complex.ofReal_mul,h,h,h,map_mul]) }, RingHom.ext h⟩

def rwIndex (t : RealBase K) (R : Infinity K) : (K →+* ℝ) ≃ R.W :=
  (Equiv.ofBijective _ (bij_real t)).trans R.σ.symm

lemma index_eq (t : RealBase K) (R : Infinity K) (σ : K →+* ℝ) :
    R.σ (rwIndex t R σ) = realEmb σ := R.σ.apply_symm_apply _

lemma index_eq' (t : RealBase K) (R : Infinity K) (i : R.W) :
    realEmb ((rwIndex t R).symm i) = R.σ i := by
  rw [← index_eq t R,Equiv.apply_symm_apply]

def reindex (t : RealBase K) (hf : Invariants.Enumeration S R f) :
    S ⊕ (K →+* ℝ) ≃ U := by
  let j : S ⊕ (K →+* ℝ) → Place K ⊕ R.W := Sum.map Subtype.val (rwIndex t R)
  have H : Function.Injective j := Subtype.val_injective.sumMap (rwIndex t R).injective
  have h (x) : ∃ i, f i = j x := by
    cases x with
    | inl v => exact (hf.finite v.val).mp v.prop
    | inr σ => exact hf.real _
  refine Equiv.ofBijective (fun x ↦ (h x).choose) ⟨?_,?_⟩
  · exact fun x y e ↦ H ((h x).choose_spec.symm.trans
      ((congrArg f e).trans (h y).choose_spec))
  intro i
  cases hi : f i with
  | inl v =>
    let v' : S := ⟨v,(hf.finite v).mpr ⟨_,hi⟩⟩
    exact ⟨.inl v',hf.inj ((h (.inl v')).choose_spec.trans hi.symm)⟩
  | inr k =>
    refine ⟨.inr ((rwIndex t R).symm k),hf.inj ((h _).choose_spec.trans ?_)⟩
    simp [j,hi]

lemma reindex_apply (t : RealBase K) (hf : Invariants.Enumeration S R f)
    (i : S ⊕ (K →+* ℝ)) :
    f (reindex t hf i) = Sum.map Subtype.val (rwIndex t R) i := by
  unfold reindex
  simp only [Equiv.ofBijective_apply]
  generalize_proofs h₁
  exact h₁.choose_spec


def coord (d : FiniteReciprocity.{u}) (t : RealBase K) (R : Infinity K) :
    Place K ⊕ R.W → Br K →+ CompactSupport.Circle :=
  Sum.elim (finiteAt d) (fun i ↦ realAt ((rwIndex t R).symm i))

lemma coord_f (d : FiniteReciprocity.{u}) (t : RealBase K)
    (hf : Invariants.Enumeration S R f) (v : S) :
    coord d t R (f (reindex t hf (.inl v))) = finiteAt d v.val := by
  rw [reindex_apply t hf]; rfl

lemma coord_r (d : FiniteReciprocity.{u}) (t : RealBase K)
    (hf : Invariants.Enumeration S R f) (σ : K →+* ℝ) :
    coord d t R (f (reindex t hf (.inr σ))) = realAt σ := by
  rw [reindex_apply t hf]
  change realAt ((rwIndex t R).symm (rwIndex t R σ)) = _
  rw [Equiv.symm_apply_apply]

lemma sum_indices [Fintype U] (t : RealBase K) (hs : S.Finite)
    (hf : Invariants.Enumeration S R f)
    (α : U → CompactSupport.Circle) (A : Place K → CompactSupport.Circle)
    (h : ∀ v : S, A v.val = α (reindex t hf (.inl v))) :
    ∑ i, α i = (∑ v ∈ hs.toFinset, A v) +
      ∑ σ, α (reindex t hf (.inr σ)) := by
  letI := hs.fintype
  rw [← (reindex t hf).sum_comp α,Fintype.sum_sum_type,Finset.sum_subtype
    (p:=fun v ↦ v ∈ S) _ (fun _ ↦ hs.mem_toFinset) A]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun v _ ↦ (h v).symm))

end Last

end BUFM.PositiveBG.GlobalBrauer
end






end


-- BrEndLift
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
namespace Last
variable {G U : Type u} [Group G] [TopologicalSpace G]
  {p b : ℕ} [Fact p.Prime] {π : GK K →* G} {e : G →* ℤ_[p]}
  {S : Set (Place K)} {R : Infinity K} {f : U → Place K ⊕ R.W}
  {D : U → Subgroup (GK K)} {φ : ∀ i, Invariant (D i).subtype}

variable [Fintype U]

lemma sum_formula (d : FiniteReciprocity.{u}) (t : RealBase K) (hs : S.Finite)
    (hf : Invariants.Enumeration S R f) (x : Br K) (hx : ∀ v ∉ S, finiteAt d v x = 0) :
    ∑ i, coord d t R (f i) x = 0 := by
  rw [sum_indices t hs hf _ (fun v ↦ finiteAt d v x)
    (fun v ↦ by dsimp; rw [coord_f])]
  simp only [coord_r]
  exact product_formula d x (fun v hv ↦ hx v (fun h ↦ hv (hs.mem_toFinset.mpr h)))

lemma lift_family (d : FiniteReciprocity.{u}) (t : RealBase K) (hs : S.Finite)
    (hf : Invariants.Enumeration S R f) {n : ℕ} (α : U → CompactSupport.Circle)
    (ho : ∀ i, n • α i = 0)
    (h₂ : ∀ i j, f i = .inr j → (2 : ℕ) • α i = 0)
    (ha : ∑ i, α i = 0) :
    ∃ x : Br K, (n • x = 0 ∧ ∀ v ∉ S, finiteAt d v x = 0) ∧
      ∀ i, coord d t R (f i) x = α i := by
  let A : Place K → CompactSupport.Circle :=
    fun v ↦ if hv : v ∈ S then α (reindex t hf (.inl ⟨v,hv⟩)) else 0
  let B (σ : K →+* ℝ) := α (reindex t hf (.inr σ))
  have hi (v : S) : A v.val = α (reindex t hf (.inl v)) := by simp [A,v.prop]
  have he (v : Place K) (hv : v ∉ S) : A v = 0 := by simp [A,hv]
  have h₂' (σ) : 2 • B σ = 0 := h₂ _ (rwIndex t R σ) (reindex_apply t hf (.inr σ))
  obtain ⟨x,hx,hy⟩ := (range_criterion d K hs.toFinset A B
    (fun v hv ↦ he v (mt hs.mem_toFinset.mpr hv)) h₂').mpr
      ((sum_indices t hs hf α A hi).symm.trans ha)
  refine ⟨x,⟨separated d K _ ?_ ?_,fun v hv ↦ (hx v).trans (he _ hv)⟩,?_⟩
  · intro v
    rw [map_nsmul,hx]
    by_cases hv : v ∈ S
    · rw [show A v = _ from hi ⟨v,hv⟩,ho]
    rw [he v hv,smul_zero]
  · intro σ
    rw [map_nsmul,hy]
    exact ho _
  · intro i
    obtain ⟨v|σ,rfl⟩ := (reindex t hf).surjective i
    · rw [coord_f,hx,hi]
    rw [coord_r,hy]


end Last

end BUFM.PositiveBG.GlobalBrauer
end

end


-- KDRealSign
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam AtReal
open NumberField.InfinitePlace
variable {σ : K →+* ℝ} {c : GK K}

lemma sign_two (x : Mu K 2 1) (h : x ≠ 0) : valSc x.val = -1 := by
  have hv : valSc x.val ^ (2:ℕ) = 1 := by
    have t : (2:ℕ) • x.val = 0 := by
      have e : (2:ℕ)^1 • x.val = 0 := x.property
      rwa [pow_one] at e
    rw [← ProPresentation.sc_smul,t]
    rfl
  exact (sq_eq_one_iff.mp hv).resolve_left (fun e => h (Subtype.ext (sc_injective e)))

abbrev W₂ (G K : Type u) [Group G] [Field K] := LocalRank.trivial G (Mu K 2 1)
lemma compatible₂ (π : GK K →* G) : KRam.Compatible π (W₂ G K) := by
  intro g x
  by_cases hx : x = 0
  · subst x
    rw [map_zero,AddSubgroup.coe_zero,map_zero]
  apply sc_injective
  change valSc x.val = actOn g (valSc x.val)
  rw [sign_two x hx,map_neg,map_one]

lemma test₂ (q : Restricted S π) (hc : RealLift (realEmb σ) c) (z : ZTwo (W₂ G K)) :
    realAt σ (KRam.image q (compatible₂ π) (qTwo _ z)) = 0 ↔ note z (π c) (π c) = 0 := by
  obtain ⟨i,_,hi⟩ := hc.lift
  rw [KRam.image_eq,real_apply hc,AtReal.Comparison.brauer_value hc i hi]
  let Z := KRam.infZ q (compatible₂ π) z
  let w := note z (π c) (π c)
  have e : AtReal.entry hc.generator (Journal.Residue.rest hc.subgroup Z) = w.val := by
    change (z.val (π c) (π c)).val - Sc K c (z.val (π 1) (π 1)).val = _
    rw [map_one,← compatible₂ π c]
    rfl
  rw [e]
  change (if 0 < (i (valSc w.val)).re then _ else _) = 0 ↔ w = 0
  by_cases hw : w = 0
  · rw [hw,show valSc (0 : Mu K 2 1).val = (1:AlgebraicClosure K) from rfl,map_one]
    simp
  rw [sign_two w hw,map_neg,map_one,if_neg (by simp)]
  exact iff_of_false midpoint_ne hw

lemma give₂ (A : Action G M) (h : Killed 2 M) (m : M) (hm : ∀ g, A g m = m) :
    ∃ i : Mu K 2 1 →+ M, LocalRank.Equivariant (W₂ G K) A i ∧
      ∀ x, x ≠ 0 → i x = m := by
  letI : Module (ZMod 2) M := AddCommGroup.zmodModule h
  let a := Mirror.basis (LocalRank.mu_card K 2)
  let i := AddMonoidHom.mk' (fun x => a x • m) (by intro x y; simp [add_smul])
  have t (x : Mu K 2 1) (hx : x ≠ 0) : i x = m := by
    have e : a x ≠ 0 := fun h => hx ((map_eq_zero_iff _ a.injective).mp h)
    have he : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    change a x • m = m
    rw [he _ e,one_smul]
  refine ⟨i,?_,t⟩
  intro g x
  change i x = A g (i x)
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero]
  rw [t _ hx,hm]
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDPulse
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam AtReal
open NumberField.InfinitePlace

lemma emb_real (σ : K →+* ℝ) : ComplexEmbedding.IsReal (realEmb σ) :=
  ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => Complex.conj_ofReal (σ x))

lemma real_given {φ : K →+* ℂ} (h : ComplexEmbedding.IsReal φ) :
    ∃ σ : K →+* ℝ, realEmb σ = φ :=
  ⟨h.embedding,RingHom.ext (ComplexEmbedding.IsReal.coe_embedding_apply h)⟩

lemma real_unique {σ τ : K →+* ℝ} :
    InfinitePlace.mk (realEmb σ) = InfinitePlace.mk (realEmb τ) ↔ σ = τ := by
  constructor
  · intro h
    have he := congrArg InfinitePlace.embedding h
    rw [embedding_mk_eq_of_isReal (emb_real σ),embedding_mk_eq_of_isReal (emb_real τ)] at he
    exact RingHom.ext fun x => Complex.ofReal_injective (RingHom.congr_fun he x)
  rintro rfl; rfl

lemma two_class (d : FiniteReciprocity.{u}) (q : Restricted S π) (hp : ContainsP S 2)
    (σ : K →+* ℝ) : ∃ z : ZTwo (W₂ G K), ∀ (τ : K →+* ℝ) (g : GK K), RealLift (realEmb τ) g →
      (note z (π g) (π g) = 0 ↔ τ ≠ σ) := by
  obtain ⟨w,hw,_⟩ := FieldView.place_over K 2
  let f : Place K → CompactSupport.Circle := fun y => if y = w then midpoint else 0
  let a : (K →+* ℝ) → CompactSupport.Circle := fun τ => if τ = σ then midpoint else 0
  have h (y : Place K) (hy : y ∉ ({w}:Finset (Place K))) : f y = 0 :=
    if_neg (fun he => hy (Finset.mem_singleton.mpr he))
  have h' (x : K →+* ℝ) : 2 • a x = 0 := by
    unfold a
    split_ifs
    · exact (two_smul _ _).trans double_midpoint
    exact smul_zero _
  obtain ⟨x,hx,ha⟩ := (range_criterion d K _ f a h h').mpr (by
    simp [f,a,double_midpoint])
  have ht : (2:ℕ)^1 • x = 0 := by
    apply separated d K
    · intro v
      rw [pow_one,map_nsmul,hx]
      unfold f
      split_ifs
      · rw [two_smul,double_midpoint]
      rw [smul_zero]
    · intro τ
      rw [pow_one,map_nsmul,ha,h']
  obtain ⟨y,hy⟩ := (image_range q hp (compatible₂ π) d x).mpr
    ⟨ht,fun v hv => (hx v).trans (if_neg (fun (e : v = w) => hv (e.symm ▸ hp w hw)))⟩
  obtain ⟨z,rfl⟩ := Segment.onto _ _ y
  refine ⟨z,fun τ g hg => ?_⟩
  rw [← test₂ q hg,hy,ha]
  by_cases hτ : τ = σ
  · rw [show a τ = AtReal.midpoint from if_pos hτ]
    exact iff_of_false midpoint_ne (not_not.mpr hτ)
  rw [show a τ = 0 from if_neg hτ]
  exact iff_of_true rfl hτ

lemma pulses (d : FiniteReciprocity.{u}) : Pulses.{u} := by
  intro K _ _ G _ _ _ _ S π _ hp q v hv M _ _ A h m hm
  obtain ⟨σ,hσ⟩ := real_given (isReal_iff.mp hv)
  obtain ⟨z,hz⟩ := two_class d q hp σ
  obtain ⟨i,he,hi⟩ := give₂ (K:=K) A h m hm
  refine ⟨LocalRank.push he z,?_⟩
  intro φ c hc
  obtain ⟨τ,rfl⟩ := real_given (isReal_mk_iff.mp (lift_real hc))
  have e : note (LocalRank.push he z) (π c) (π c) = i (note z (π c) (π c)) := by
    change i _ - A (π c) (i _) = _
    rw [note,map_sub,he]
  rw [e,← show InfinitePlace.mk (realEmb σ) = v by rw [hσ,mk_embedding]]
  by_cases ht : τ = σ
  · rw [if_pos (real_unique.mpr ht)]
    exact hi _ (fun h => (hz _ _ hc).mp h ht)
  rw [if_neg (mt real_unique.mp ht),(hz _ _ hc).mpr ht,map_zero]

end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDClassFinite
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open FiniteUnits IsDedekindDomain GlobalArtin.RationalModulus

lemma supports_all (f : Place K →₀ ℤ) : ∃ I : Dwork.Hecke.Ideals K, ∀ v, valuation v I = f v := by
  refine ⟨∏ v ∈ f.support, Dwork.Hecke.primeIdeal v ^ f v, fun v ↦ ?_⟩
  change Multiplicative.toAdd (exponentMap v _) = _
  rw [map_prod,Finset.prod_eq_single v]
  · rw [map_zpow,toAdd_zpow]
    change f v • valuation v (Dwork.Hecke.primeIdeal v) = _
    rw [show valuation v (Dwork.Hecke.primeIdeal v) = 1 from FractionalIdeal.count_self K (spectrum v)]
    simp
  · intro w _ h
    have hw : spectrum w ≠ spectrum v := fun e ↦ h (Subtype.ext (congrArg (·.asIdeal) e))
    have he : exponentMap v (Dwork.Hecke.primeIdeal w) = 1 :=
      congrArg Multiplicative.ofAdd (show valuation v (Dwork.Hecke.primeIdeal w) = 0 from
        FractionalIdeal.count_maximal_coprime K _ hw)
    rw [map_zpow,he,one_zpow]
  intro h
  rw [show f v = 0 from by simpa only [Finsupp.mem_support_iff,not_not] using h,zpow_zero,map_one]

lemma divisors_all (x : ClassS S) : ∃ (D : KRam.Div S) (I : Dwork.Hecke.Ideals K),
    toClass S D = x ∧ ∀ v : KRam.Away S, valuation v.val I = D v := by
  obtain ⟨D,rfl⟩ := class_onto S x
  let e : KRam.Away S ↪ Place K := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨I,hI⟩ := supports_all (D.embDomain e)
  exact ⟨D,I,rfl,fun v ↦ (hI (e v)).trans (Finsupp.embDomain_apply e D v)⟩

lemma class_finite (S : Set (Place K)) : Finite (ClassS S) := by
  let T := (Dwork.Hecke.principal K).range
  haveI : Finite (Dwork.Hecke.Ideals K ⧸ T) :=
    Finite.of_equiv (ClassGroup (𝓞 K)) (ClassGroup.equiv (R := 𝓞 K) K).toEquiv
  choose D I hD hI using fun x : ClassS S ↦ divisors_all x
  refine Finite.of_injective (fun x ↦ QuotientGroup.mk' T (I x)) ?_
  intro x y he
  obtain ⟨a,ha⟩ := show (I x)⁻¹ * I y ∈ T from QuotientGroup.eq.mp he
  suffices toClass S (D y - D x) = 0 by
    rw [map_sub,hD,hD] at this
    exact (sub_eq_zero.mp this).symm
  refine (class_zero _).mpr ⟨Additive.ofMul a,Finsupp.ext fun v ↦ ?_⟩
  rw [principal_apply,Finsupp.sub_apply]
  change IdeleOrder.values (diagonal K a) v.val = _
  rw [← val_principal,ha,GlobalArtin.RationalModulus.val_mul,GlobalArtin.RationalModulus.val_inv,hI,hI,sub_eq_add_neg,add_comm]

end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDSUnits
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open CMNorm FiniteUnits IdeleOrder
theorem integral_diagonal (x : (𝓞 K)ˣ) :
    diagonal K (Dwork.Hecke.asUnit K x) ∈ (integralUnits K).range := by
  apply (IdeleOrder.zero_iff _).mp
  funext v
  have he : CMNorm.exponent v x.val = 0 := by
    by_contra hn
    have hv := (exp_iff v x.ne_zero 1).mp (Nat.one_le_iff_ne_zero.mpr hn)
    rw [pow_one] at hv
    exact v.prop.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hv x.isUnit)
  have ht : Dwork.Hecke.asUnit K x = CMNorm.asUnit x.ne_zero := Units.ext rfl
  rw [ht,order_principal,he,Nat.cast_zero]
  rfl



abbrev SUnits (S : Set (Place K)) := (principal S).ker
lemma unit_iff (S : Set (Place K)) (x : Additive Kˣ) :
    x ∈ SUnits S ↔ ∀ v ∉ S, ord v x.toMul = 0 := by
  change principal S x = 0 ↔ _
  constructor
  · intro h v hv
    rw [← principal_apply S x ⟨v,hv⟩,h]; rfl
  · exact fun h ↦ Finsupp.ext fun v ↦ (principal_apply S x v).trans (h v.val v.prop)

lemma zero_ord (v : Place K) (x : (𝓞 K)ˣ) : ord v (Dwork.Hecke.asUnit K x) = 0 :=
  congrFun ((IdeleOrder.zero_iff _).mpr (integral_diagonal x)) v

def unit_in (S : Set (Place K)) : Dvr.units (𝓞 K) →+ SUnits S :=
  (Dwork.Hecke.asUnit K).toAdditive.codRestrict _
    fun x ↦ (unit_iff _ _).mpr (fun v _ ↦ zero_ord v x.toMul)

lemma unit_inj (S : Set (Place K)) : Function.Injective (unit_in S) := by
  intro x y e
  exact Additive.toMul.injective (Units.ext (RingOfIntegers.ext
    (congrArg (fun a : SUnits S ↦ a.val.toMul.val) e)))

def unit_out (S : Set (Place K)) : SUnits S →+ (S → ℤ) :=
  AddMonoidHom.mk' (fun x v ↦ ord v.val x.val.toMul)
    (fun x y ↦ funext fun v ↦ ord_mul v.val x.val.toMul y.val.toMul)

lemma unit_ker (x : SUnits S) :
    unit_out S x = 0 ↔ ∃ u, unit_in S u = x := by
  constructor
  · intro h
    have h0 : IdeleOrder.values (diagonal K x.val.toMul) = 0 := by
      funext v
      by_cases hv : v ∈ S
      · exact congrFun h ⟨v,hv⟩
      exact (unit_iff _ _).mp x.prop v hv
    obtain ⟨u,hu⟩ := IdeleOrder.integral_unit ((IdeleOrder.zero_iff _).mp h0)
    exact ⟨Additive.ofMul u,Subtype.ext (Additive.toMul.injective hu)⟩
  · rintro ⟨u,rfl⟩
    exact funext fun v ↦ zero_ord v.val u.toMul

lemma unit_quot (S : Set (Place K)) [Finite S] :
    Finite ((S → ℤ) ⧸ (unit_out S).range) := by
  let T : Set (Place K) := ∅
  haveI := class_finite T
  let n := Nat.card (ClassS T)
  haveI : NeZero n := ⟨Nat.card_pos.ne'⟩
  apply Orbit.finite_quotient _ (Orbit.integer_parts S n)
  intro f
  let D : KRam.Div T := Finsupp.ofSupportFinite
    (fun v ↦ if hv : v.val ∈ S then f ⟨v.val,hv⟩ else 0) (by
      apply Set.Finite.subset ((Set.toFinite S).preimage (f:=fun v : KRam.Away T ↦ v.val)
        Subtype.val_injective.injOn)
      intro v h
      by_contra hv
      exact h (dif_neg hv))
  have e : toClass T (n • D) = 0 := by rw [map_nsmul]; exact card_nsmul_eq_zero'
  obtain ⟨a,ha⟩ := (class_zero _).mp e
  have hv (v : Place K) : ord v a.toMul =
      n • (if h : v ∈ S then f ⟨v,h⟩ else 0) := by
    let w : KRam.Away T := ⟨v,by simp [T]⟩
    change ord w.val a.toMul = _
    rw [← principal_apply T a w,ha,Finsupp.smul_apply]
    exact congrArg (n • ·) (congrFun Finsupp.ofSupportFinite_coe w)
  have hu : a ∈ SUnits S := (unit_iff _ _).mpr fun v h ↦ by rw [hv,dif_neg h,smul_zero]
  refine ⟨⟨a,hu⟩,funext fun v ↦ ?_⟩
  change ord v.val a.toMul = n • f v
  rw [hv,dif_pos v.prop]
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDGlobalOne
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 330000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
def includeK (K : Type u) [Field K] [NumberField K] : Additive Kˣ →+ Scalars K :=
  AddMonoidHom.mk' (fun x ↦ KRam.base x.toMul) (fun x y ↦ base_mul x.toMul y.toMul)

lemma includeK_inj (K : Type u) [Field K] [NumberField K] :
    Function.Injective (includeK K) := fun _ _ e =>
  Additive.toMul.injective (Units.ext ((algebraMap K (AlgebraicClosure K)).injective
    (congrArg valSc e)))

def Lifts (π : GK K →* G) (x : Additive Kˣ) (c : Segment.HOne W) : Prop :=
  ∃ (z : cocycles W) (b : Scalars K), qOne W z = c ∧ p • b = includeK K x ∧
    ∀ g, (z.val (π g)).val = Sc K g b - b

lemma mu_zero (m : Mu K p 1) : p • m.val = 0 := by
  simpa only [pow_one] using (show p^1 • m.val = 0 from m.prop)

lemma Lifts.sub (a : Lifts π x c) (b : Lifts π y f) : Lifts π (x-y) (c-f) := by
  obtain ⟨z,u,rfl,hu,hz⟩ := a
  obtain ⟨w,v,rfl,hv,hw⟩ := b
  refine ⟨z-w,u-v,map_sub _ _ _,by rw [nsmul_sub,hu,hv,map_sub],fun g => ?_⟩
  change (z.val (π g)).val - (w.val (π g)).val = _
  rw [hz,hw,map_sub]
  abel

lemma Lifts.add (a : Lifts π x c) (b : Lifts π y f) : Lifts π (x+y) (c+f) := by
  obtain ⟨z,u,rfl,hu,hz⟩ := a
  obtain ⟨w,v,rfl,hv,hw⟩ := b
  refine ⟨z+w,u+v,map_add _ _ _,by rw [nsmul_add,hu,hv,map_add],fun g => ?_⟩
  change (z.val (π g)).val + (w.val (π g)).val = _
  rw [hz,hw,map_add]
  abel

lemma Lifts.exists_left (q : Restricted S π) (h : Compatible π W)
    (c : Segment.HOne W) : ∃ x, Lifts π x c := by
  obtain ⟨z,rfl⟩ := onto _ _ c
  have hf : Z₁ (Sc K) (fun g ↦ (z.val (π g)).val) := by
    refine ⟨(z.prop.1.comp Subtype.val).comp_continuous q.quotient.continuous,fun g k ↦ ?_⟩
    have e := z.prop.2 (π g) (π k)
    rw [d₁] at e
    rw [d₁,map_mul,← h]
    exact congrArg Subtype.val e
  obtain ⟨b,hb⟩ := abs_h90 hf
  have he (g : GK K) : (z.val (π g)).val = Sc K g b - b := congrFun hb g
  obtain ⟨x,hx⟩ := base_onto (a:=p • b) (fun g => by
    rw [map_nsmul,← sub_eq_zero,← nsmul_sub,← he]
    exact mu_zero _)
  exact ⟨Additive.ofMul x,z,b,rfl,hx,he⟩

lemma Lifts.exists_right (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
    (hd : p • D = principal S x) : ∃ c : Segment.HOne W, Lifts π x c := by
  have hr : includeK K x ∈ roots (p^1) π.ker := by
    apply (base_test q hp _).mpr
    intro v hv
    rw [pow_one,← principal_apply S x ⟨v,hv⟩]
    exact (div_multiple _).mpr ⟨D,hd⟩ _
  obtain ⟨a,ha,he⟩ := rooted.mp hr
  obtain ⟨u,hu,eu⟩ := Down.descend (p:=p) (b:=1) q (Down.d0 ha) (fun g => by
    rw [d₀,nsmul_sub,← map_nsmul,he]
    exact sub_eq_zero.mpr (base_sc _ _))
  have hz : Z₁ W u := by
    refine ⟨hu,fun g k ↦ ?_⟩
    obtain ⟨i,rfl⟩ := q.quotient.surjective g
    obtain ⟨j,rfl⟩ := q.quotient.surjective k
    apply Subtype.ext
    change (u _).val + (W (π i) (u (π j))).val - (u (π i * π j)).val = 0
    rw [← map_mul,h,eu,eu,eu]
    exact d₁_d₀ _ _ _ _
  rw [pow_one] at he
  exact ⟨_,⟨u,hz⟩,a,rfl,he,eu⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDGlobalLift
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 330000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
lemma Lifts.division (q : Restricted S π) (hp : ContainsP S p)
    (a : Lifts π x c) : ∃ D, p • D = principal S x := by
  obtain ⟨z,b,rfl,hb,hz⟩ := a
  have hf : b ∈ fixed π.ker := by
    intro g hg
    apply sub_eq_zero.mp
    rw [← hz,show π g = 1 from hg,← map_one π,hz,sc_one,sub_self]
  have hr : includeK K x ∈ roots (p^1) π.ker :=
    rooted.mpr ⟨b,hf,by rw [pow_one,hb]⟩
  have h := (base_test q hp x.toMul).mp hr
  rw [pow_one] at h
  exact (div_multiple _).mp fun v => by rw [principal_apply]; exact h v.val v.prop

lemma Lifts.zero (q : Restricted S π) (h : Compatible π W)
    (a : Lifts π x c) : c = 0 ↔ ∃ y : Additive Kˣ, p • y = x := by
  obtain ⟨z,b,rfl,hb,hz⟩ := a
  constructor
  · intro he
    obtain ⟨m,hm⟩ := (zero_iff _).mp he
    have hb' : ∀ g, Sc K g (b-m.val) = b-m.val := by
      intro g
      have heq := congrArg Subtype.val (congrFun hm (π g))
      change (W (π g) m).val - m.val = (z.val (π g)).val at heq
      rw [h,hz] at heq
      rw [map_sub]
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at heq
      exact Eq.trans (by abel) (neg_eq_zero.mpr heq)
    obtain ⟨y,hy⟩ := base_onto hb'
    refine ⟨Additive.ofMul y,includeK_inj K ?_⟩
    rw [map_nsmul,← hb]
    change p • KRam.base y = _
    rw [← hy,nsmul_sub,mu_zero,sub_zero]
  · rintro ⟨y,rfl⟩
    rw [map_nsmul] at hb
    have ht : b-includeK K y ∈ Mu K p 1 := by
      change p^1 • (b-includeK K y) = 0
      rw [pow_one,nsmul_sub,hb,sub_self]
    refine (zero_iff _).mpr ⟨⟨_,ht⟩,funext fun g => ?_⟩
    obtain ⟨k,rfl⟩ := q.quotient.surjective g
    apply Subtype.ext
    change (W _ _).val - (b-includeK K y) = (z.val (π k)).val
    rw [h,hz]
    change Sc K k (b-KRam.base _) - (b-KRam.base _) = _
    rw [map_sub,base_sc]
    abel

lemma Lifts.functional (q : Restricted S π) (h : Compatible π W)
    (a : Lifts π x c) (b : Lifts π x f) : c = f :=
  sub_eq_zero.mp ((a.sub b).zero q h |>.mpr ⟨0,by rw [smul_zero,sub_self]⟩)
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDToOne
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 480000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
lemma div_inj (p : ℕ) [Fact p.Prime] {D D' : KRam.Div S} (e : p • D = p • D') :
    D = D' := by
  apply Finsupp.ext
  intro v
  have hv := DFunLike.congr_fun e v
  rw [Finsupp.smul_apply,Finsupp.smul_apply] at hv
  exact nsmul_right_injective (NeZero.ne p) hv

def toOneAux (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
    (u : SUnits S) := (Lifts.exists_right q hp h
      (x:=u.val) (D:=0) ((smul_zero p).trans (show principal S u.val = 0 from u.prop).symm)).choose

lemma lifts_unit (u : SUnits S) :
    Lifts π u.val (toOneAux q hp h u) :=
  (Lifts.exists_right q hp h (x:=u.val) (D:=0) ((smul_zero p).trans (show principal S u.val = 0 from u.prop).symm)).choose_spec

def unitOne (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W) :
    SUnits S →+ Segment.HOne W := AddMonoidHom.mk' (toOneAux q hp h) (fun u v =>
  (lifts_unit q hp h (u+v)).functional q h ((lifts_unit q hp h u).add (lifts_unit q hp h v)))

lemma unitOne_zero (u : SUnits S) :
    unitOne q hp h u = 0 ↔ ∃ v : SUnits S, p • v = u := by
  constructor
  · intro hu
    obtain ⟨v,hv⟩ := ((lifts_unit q hp h u).zero q h).mp hu
    have hv' : v ∈ SUnits S := by
      change principal S v = 0
      apply div_inj p
      rw [← map_nsmul,hv,smul_zero]
      exact u.prop
    exact ⟨⟨_,hv'⟩,Subtype.ext hv⟩
  · rintro ⟨v,rfl⟩
    exact ((lifts_unit q hp h _).zero q h).mpr ⟨_,rfl⟩

def toOne (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W) :
    Slice.mod p (SUnits S) →+ Segment.HOne W :=
  QuotientAddGroup.lift _ (unitOne q hp h) (fun u hu => (unitOne_zero q hp h u).mpr hu)

lemma toOne_eq (u : SUnits S) :
    toOne q hp h (take p _ u) = unitOne q hp h u := rfl

lemma toOne_inj : Function.Injective (toOne q hp h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v
  obtain ⟨u,rfl⟩ := take_surj _ v
  rw [toOne_eq,unitOne_zero,take_eq]
  exact id
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDFromOne
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
def DivisibleOne (π : GK K →* G) (c : Segment.HOne W) (D : KRam.Div S) :=
  ∃ x, Lifts π x c ∧ p • D = principal S x

include q hp h in
lemma exists_divisible (c : Segment.HOne W) : ∃ D : KRam.Div S, DivisibleOne π c D := by
  obtain ⟨x,hx⟩ := Lifts.exists_left q h c
  obtain ⟨D,hD⟩ := hx.division q hp
  exact ⟨D,x,hx,hD⟩

lemma DivisibleOne.add (a : DivisibleOne π c D) (b : DivisibleOne π f D') :
    DivisibleOne π (c+f) (D+D') := by
  obtain ⟨x,hx,hx'⟩ := a
  obtain ⟨y,hy,hy'⟩ := b
  exact ⟨x+y,hx.add hy,by rw [nsmul_add,hx',hy',map_add]⟩

include q h in
lemma DivisibleOne.unique (a : DivisibleOne π c D) (b : DivisibleOne π c D') :
    toClass S D = toClass S D' := by
  obtain ⟨x,hx,hx'⟩ := a
  obtain ⟨y,hy,hy'⟩ := b
  obtain ⟨v,hv⟩ := ((hx.sub hy).zero q h).mp (sub_self _)
  rw [← sub_eq_zero,← map_sub,class_zero]
  exact ⟨v,div_inj p (by rw [← map_nsmul,hv,map_sub,nsmul_sub,hx',hy'])⟩

lemma DivisibleOne.torsion (a : DivisibleOne π c D) :
    toClass S D ∈ tors p (ClassS S) := by
  obtain ⟨x,hx,hx'⟩ := a
  change p • toClass S D = 0
  rw [← map_nsmul,class_zero]
  exact ⟨x,hx'.symm⟩

def fromOne (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W) :
    Segment.HOne W →+ tors p (ClassS S) :=
  AddMonoidHom.mk' (fun c => ⟨_,(exists_divisible q hp h c).choose_spec.torsion⟩) (by
    intro c f
    apply Subtype.ext
    exact ((exists_divisible q hp h (c+f)).choose_spec.unique q h
      ((exists_divisible q hp h c).choose_spec.add (exists_divisible q hp h f).choose_spec)).trans
        (map_add _ _ _))

lemma fromOne_eq (a : DivisibleOne π c D) :
    (fromOne q hp h c).val = toClass S D :=
  (exists_divisible q hp h c).choose_spec.unique q h a

lemma fromOne_sur : Function.Surjective (fromOne q hp h) := by
  intro z
  obtain ⟨D,hD⟩ := class_onto S z.val
  have he : toClass S (p • D) = 0 := by rw [map_nsmul,hD];exact z.prop
  obtain ⟨x,hx⟩ := (class_zero _).mp he
  obtain ⟨c,hc⟩ := Lifts.exists_right q hp h hx.symm
  exact ⟨c,Subtype.ext ((fromOne_eq q hp h (D:=D) ⟨x,hc,hx.symm⟩).trans hD)⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDMotion
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 330000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
def rational (τ : RingAut K) : K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f:=τ) (τ.toRingHom.toRatAlgHom.commutes)

def finiteAction (σ : E →* RingAut K) : MulAction E (Place K) where
  smul g v := moved (σ g) v
  one_smul v := by
    change moved (σ 1) v = v
    rw [map_one]; rfl
  mul_smul g h v := by
    change moved (σ (g*h)) v = _
    rw [map_mul]; rfl

def Stable (S : Set (Place K)) (σ : E →* RingAut K) :=
  ∀ g v t, Over (rational (σ g)) v t → (v ∈ S ↔ t ∈ S)

lemma pull (σ : E →* RingAut K) (g : E) (v : Place K) :
    letI := finiteAction σ
    Over (rational (σ g)) (g⁻¹ • v) v := by
  change Over (rational (σ g)) (moved (σ g⁻¹) v) v
  rw [map_inv]
  exact source_over (rational (σ g)) v

lemma ord_action (σ : E →* RingAut K) (g : E) (v : Place K) (x : Dvr.units K) :
    letI := finiteAction σ
    ord v (Dvr.unitAction σ g x).toMul = ord (g⁻¹ • v) x.toMul :=
by
  letI := finiteAction σ
  have e : localization v (Dvr.unitAction σ g x).toMul =
      shift (pull σ g v) (localization (g⁻¹ • v) x.toMul) :=
    Units.ext (shift_global (pull σ g v) x.toMul.val).symm
  rw [← CyclicBound.lv_localization,e,CyclicBound.lv_shift,CyclicBound.lv_localization]

variable (s : Stable S σ)

def Stable.within (s : Stable S σ) : MulAction E S where
  smul g v := ⟨moved (σ g) v.val,(s g _ _ (over_moved (rational (σ g)) v.val)).mp v.prop⟩
  one_smul v := Subtype.ext ((finiteAction σ).one_smul v.val)
  mul_smul g h v := Subtype.ext ((finiteAction σ).mul_smul g h v.val)

def Stable.away (s : Stable S σ) : MulAction E (KRam.Away S) where
  smul g v := ⟨moved (σ g) v.val,(s g _ _ (over_moved (rational (σ g)) v.val)).not.mp v.prop⟩
  one_smul v := Subtype.ext ((finiteAction σ).one_smul v.val)
  mul_smul g h v := Subtype.ext ((finiteAction σ).mul_smul g h v.val)

def Stable.units (s : Stable S σ) : Action E (SUnits S) :=
  subAct (A:=Dvr.unitAction σ) (fun g x hx => (unit_iff _ _).mpr fun v hv =>
    (ord_action σ g v x).trans ((unit_iff _ _).mp hx _ ((s g _ _ (pull σ g v)).not.mpr hv)))

lemma Stable.enter (s : Stable S σ) :
    LocalRank.Equivariant (Archimedean.ordinary σ) s.units (unit_in S) := fun _ _ => rfl

lemma Stable.leave (s : Stable S σ) :
    letI := s.within
    LocalRank.Equivariant s.units (Orbit.plain E S) (unit_out S) :=
  fun g x => funext fun v => ord_action σ g v.val x.val
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDClassAction
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 330000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
def Stable.divisors (s : Stable S σ) : Action E (KRam.Div S) :=
  letI := s.away
  { toFun := fun g => (Finsupp.domCongr (MulAction.toPerm g)).toAddMonoidHom
    map_one' := by
      apply AddMonoidHom.ext
      intro x
      apply Finsupp.ext
      intro v
      change x ((1:E)⁻¹ • v) = x v
      rw [inv_one,one_smul]
    map_mul' := by
      intro g h
      apply AddMonoidHom.ext
      intro x
      apply Finsupp.ext
      intro v
      change x ((g*h)⁻¹ • v) = x (h⁻¹ • (g⁻¹ • v))
      rw [mul_inv_rev,mul_smul] }

lemma Stable.equiv (s : Stable S σ) :
    LocalRank.Equivariant (Dvr.unitAction σ) s.divisors (principal S) := by
  letI := s.away
  intro g x
  apply Finsupp.ext
  intro v
  change principal S _ v = principal S x (g⁻¹ • v)
  rw [principal_apply,principal_apply]
  exact ord_action σ g v.val x

def Stable.classes (s : Stable S σ) : Action E (ClassS S) := inducedQuot s.equiv

lemma Stable.to_class (s : Stable S σ) (g : E) (D : KRam.Div S) :
    s.classes g (toClass S D) = toClass S (s.divisors g D) := rfl

lemma Stable.at_over (s : Stable S σ) (g : E) (v t : KRam.Away S)
    (hv : Over (rational (σ g)) v.val t.val) (D : KRam.Div S) : D v = s.divisors g D t := by
  letI := s.away
  change D v = D (g⁻¹ • t)
  exact congrArg D (Subtype.ext (Subtype.ext (Ideal.ext fun x =>
    (hv x).trans (pull σ g t.val x).symm)))

open Orbit
lemma Stable.unit_rate (s : Stable S σ) [Finite S] [Finite E] (F : Mass E p) :
    letI := s.within
    letI := Archimedean.arch σ
    Parts p (SUnits S) ∧ F.norm s.units * F.norm (LocalRank.trivial E Archimedean.axis.{u}) =
      F.norm (plain E S) * F.norm (plain E (InfinitePlace K)) := by
  letI := s.within
  letI := Archimedean.arch σ
  haveI := unit_quot S
  let C := Signed.image s.leave
  let i := (unit_out S).range.subtype
  have e : LocalRank.Equivariant C (plain E S) i := fun _ _ => rfl
  have a : Exact (Archimedean.ordinary σ) s.units C (unit_in S) (unit_out S).rangeRestrict :=
    ⟨s.enter,image_eq _,unit_inj _,AddMonoidHom.rangeRestrict_surjective _,
      fun x => Iff.trans ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩ (unit_ker x)⟩
  have hi : Function.Injective i := Subtype.val_injective
  haveI : Finite ((S → ℤ) ⧸ i.range) := by
    rw [show i.range = (unit_out S).range from AddSubgroup.subtype_range _]
    exact unit_quot S
  have hd := Archimedean.dirichlet σ F
  have h := (exact_range e hi).left_part (integer_parts S p) (finite_parts _ _)
  refine ⟨a.middle hd.1 h,?_⟩
  rw [F.norm_exact a hd.1 h,F.norm_embed e hi h,hd.2]
  ac_rfl
end Earth
end BUFM.PositiveBG.Signed
end

end
