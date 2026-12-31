import CoreBatch18131


-- BrRamRep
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

def Represents (π : GK K →* G) (D : Div S) (z : ZTwo W) : Prop :=
  ∃ (a : Scalars K) (f : GK K → Scalars K), Labels (p^b) a D ∧ Down π f ∧
    (∀ g, p^b • f g = Sc K g a - a) ∧
    ∀ g k, (z.val (π g) (π k)).val = d₁ (Sc K) f g k

lemma represents_exists (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (D : Div S) : ∃ z : ZTwo W, Represents π D z := by
  obtain ⟨a,ha⟩ := label_exists hs b D
  obtain ⟨f,hf,he,h₀⟩ := (Down.d0 (ha.invariant q)).divide (ha.correction q hs)
  have hf₁ := h₀ (by rw [d₀,sc_one,sub_self])
  have hx (g k : GK K) : p^b • (bd hf.lc).val g k = 0 := by
    change p^b • d₁ (Sc K) f g k = 0
    rw [← Signed.Kummer.mult_d1,show (fun g ↦ p^b • f g) = d₀ (Sc K) a from funext he]
    exact d₁_d₀ _ _ _ _
  obtain ⟨z,hz⟩ := descend_two q h (hf.relative hf₁) hx
  exact ⟨z,a,f,ha,hf,he,fun g k ↦ congrFun (congrFun (congrArg Subtype.val hz) g) k⟩

lemma Represents.add (hz : Represents π D z) (hy : Represents π E y₀) :
    Represents π (D+E) (z+y₀) := by
  obtain ⟨a,f,ha,hf,he,h₁⟩ := hz
  obtain ⟨c,r,hc,hr,hg,h₂⟩ := hy
  refine ⟨_,_,ha.add hc,hf.add hr,?_,?_⟩
  · intro g
    rw [nsmul_add,he,hg,map_add,add_sub_add_comm]
  · intro g k
    exact (congrArg₂ (·+·) (h₁ g k) (h₂ g k)).trans (sc_add_d1 _ _ _ _).symm

lemma Represents.sub (hz : Represents π D z) (hy : Represents π E y₀) :
    Represents π (D-E) (z-y₀) := by
  obtain ⟨a,f,ha,hf,he,h₁⟩ := hz
  obtain ⟨c,r,hc,hr,hg,h₂⟩ := hy
  refine ⟨_,_,ha.sub hc,hf.sub hr,?_,?_⟩
  · intro g
    rw [nsmul_sub,he,hg,map_sub,sub_sub_sub_comm]
  · intro g k
    exact (congrArg₂ (·-·) (h₁ g k) (h₂ g k)).trans (sc_sub_d1 _ _ _ _).symm

lemma Represents.unique (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (hz : Represents π D z) (hy : Represents π D y₀) : qTwo W z = qTwo W y₀ := by
  have he := hz.sub hy
  rw [sub_self] at he
  obtain ⟨a,f,ha,hf,hm,hf'⟩ := he
  have ha' : a ∈ roots (p^b) π.ker := by
    apply (roots_iff q hs).mpr
    intro v hv w hw
    simpa using ha ⟨v,hv⟩ w hw
  obtain ⟨x,hx,ex⟩ := rooted.mp ha'
  rw [← sub_eq_zero,← map_sub]
  apply Down.trivial q h (hf.sub (Down.d0 hx))
  · intro g
    rw [nsmul_sub,hm,d₀,nsmul_sub,← map_nsmul,ex,sub_self]
  · intro g k
    rw [sc_sub_d1,d₁_d₀,sub_zero]
    exact hf' _ _

lemma Represents.vanish (q : Restricted S π) (h : Compatible π W)
    (hz : Represents π D z) : image q h (qTwo W z) = 0 := by
  obtain ⟨a,f,ha,hf,hm,hf'⟩ := hz
  rw [image_eq]
  exact (zero_iff _).mpr ⟨f,hf.lc,funext fun g ↦ funext (hf' g)⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamEquals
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

lemma Represents.exact (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (hz : image q h (qTwo W z) = 0) : ∃ D : Div S, Represents π D z := by
  obtain ⟨f,hf,he⟩ := inf_clean q h hz
  have hm (g k) : p^b • d₁ (Sc K) f g k = 0 := by
    rw [← he]
    exact (z.val (π g) (π k)).property
  obtain ⟨a,ha,hf'⟩ := potential hf hm
  obtain ⟨D,hD⟩ := from_action q hs ha (b:=b) (fun g ↦ rooted.mpr ⟨_,hf.fixed' g,hf' g⟩)
  exact ⟨D,a,f,hD,hf,hf',he⟩

lemma Represents.of_principal (hs : ContainsP S p) (x : Additive Kˣ) :
    Represents π (principal S x) (0 : ZTwo W) := by
  refine ⟨_,fun _ ↦ 0,Labels.principal S hs x.toMul,⟨IsLocallyConstant.const _,
    fun _ _ _ ↦ rfl,fun _ ↦ (fixed _).zero_mem⟩,?_,?_⟩
  · intro g
    rw [base_sc,sub_self,smul_zero]
  · intro g k
    rw [d₁,map_zero,add_zero,sub_zero]
    rfl

lemma Represents.zero (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (hz : Represents π D z) (he : qTwo W z = 0) :
    ∃ x : Additive Kˣ, ∃ F : Div S, p^b • F = D - principal S x := by
  obtain ⟨a,f,ha,hf,hm,hf'⟩ := hz
  obtain ⟨u,hu,eu⟩ := (zero_iff _).mp he
  let t : GK K → Scalars K := fun g ↦ (u (π g)).val
  have ht : IsLocallyConstant t :=
    (hu.comp Subtype.val).comp_continuous q.quotient.continuous
  have hc : Z₁ (Sc K) (fun g ↦ f g - t g) := by
    refine ⟨hf.lc.sub ht,?_⟩
    intro g k
    rw [sc_sub_d1,← hf',eu,d₁,d₁,← map_mul]
    change (u (π g)).val + (W (π g) _).val - _ - _ = _
    rw [h g]
    exact sub_self _
  obtain ⟨x,hx⟩ := abs_h90 hc
  have hₓ (g) : f g - t g = Sc K g x - x := congrFun hx g
  have hi : x ∈ fixed π.ker := by
    intro g hg
    rw [← sub_eq_zero,← hₓ]
    have e : π g = π 1 := (show π g = 1 from hg).trans (map_one _).symm
    rw [hf.same g 1 e,show t g = t 1 by simp only [t,e],hₓ,sc_one,sub_self]
  have hb (g) : Sc K g (a-p^b • x) = a-p^b • x := by
    have ht' : p^b • t g = 0 := (u _).property
    have h' := congrArg (fun y : Scalars K ↦ p^b • y) (hₓ g)
    simp only [nsmul_sub,hm,ht',sub_zero,← map_nsmul] at h'
    rw [map_sub,sub_eq_sub_iff_sub_eq_sub]
    exact h'
  obtain ⟨y,hy⟩ := base_onto hb
  have hr := ha.change q (x:=p^b • x) (rooted.mpr ⟨_,hi,rfl⟩)
  rw [hy] at hr
  exact ⟨Additive.ofMul y,(hr.congr_iff hs).mp (Labels.principal S hs y)⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrRamConnect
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

def connect (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W) :
    Div S →+ HTwo W :=
  AddMonoidHom.mk' (fun D ↦ qTwo W (represents_exists q hs h D).choose)
    (fun D E ↦ by
      rw [← map_add]
      exact Represents.unique q hs h (represents_exists q hs h (D+E)).choose_spec
        ((represents_exists q hs h D).choose_spec.add (represents_exists q hs h E).choose_spec))

lemma connect_eq (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (hz : Represents π D z) : connect q hs h D = qTwo W z :=
  Represents.unique q hs h (represents_exists q hs h D).choose_spec hz

lemma connect_principal (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (x : Additive Kˣ) : connect q hs h (principal S x) = 0 :=
  (connect_eq q hs h (Represents.of_principal hs x)).trans (map_zero _)

lemma image_connect (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (D : Div S) : image q h (connect q hs h D) = 0 :=
  Represents.vanish q h (represents_exists q hs h D).choose_spec

lemma connect_range (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W) :
    (connect q hs h).range = (image q h).ker := by
  ext x
  constructor
  · rintro ⟨D,rfl⟩
    exact image_connect q hs h D
  intro hx
  obtain ⟨z,hz⟩ := Segment.onto (twoBoundaries W) (ZTwo W) x
  obtain ⟨D,hD⟩ := Represents.exact q hs h (z:=z) (by
    change qTwo W z = _ at hz
    rw [hz]
    exact hx)
  exact ⟨D,(connect_eq q hs h hD).trans hz⟩

def toClass (S : Set (Place K)) : Div S →+ ClassS S :=
  QuotientAddGroup.mk' (principal S).range

lemma class_onto (S : Set (Place K)) : Function.Surjective (toClass S) :=
  QuotientAddGroup.mk'_surjective _

lemma class_zero (D : Div S) : toClass S D = 0 ↔ ∃ x, principal S x = D :=
  QuotientAddGroup.eq_zero_iff D

open Signed.Slice

def quotient (S : Set (Place K)) (n : ℕ) : Div S →+ mod n (ClassS S) :=
  (take n (ClassS S)).comp (toClass S)

lemma quotient_onto (S : Set (Place K)) (n : ℕ) : Function.Surjective (quotient S n) :=
  (take_surj n).comp (class_onto S)

lemma quotient_zero (D : Div S) :
    quotient S n D = 0 ↔ ∃ x : Additive Kˣ, ∃ F : Div S, n • F = D - principal S x := by
  rw [quotient,AddMonoidHom.comp_apply,take_eq]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨F,rfl⟩ := class_onto S y
    obtain ⟨x,hx⟩ := (class_zero (D - n • F)).mp (by rw [map_sub,map_nsmul,hy,sub_self])
    exact ⟨x,F,by rw [hx,sub_sub_cancel]⟩
  rintro ⟨x,F,hF⟩
  refine ⟨toClass S F,?_⟩
  rw [← map_nsmul,hF,map_sub,(class_zero _).mpr ⟨x,rfl⟩,sub_zero]

lemma connect_zero [IsTopologicalGroup G] (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (D : Div S) : connect q hs h D = 0 ↔ quotient S (p^b) D = 0 := by
  rw [quotient_zero]
  constructor
  · exact Represents.zero q hs h (represents_exists q hs h D).choose_spec
  rintro ⟨x,F,hF⟩
  have he : D = p^b • F + principal S x := (eq_sub_iff_add_eq.mp hF).symm
  rw [he,map_add,connect_principal,add_zero,map_nsmul]
  exact Signed.Tunnel.two_killed W (p:=p^b) (fun x ↦ Subtype.ext x.property) _

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrRamChange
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

lemma Compatible.fixes (h : Compatible π W) (x : Mu K p b) :
    x.val ∈ fixed π.ker := by
  intro g hg
  rw [← h,show π g = 1 from hg,map_one]
  rfl

lemma of_connect (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (hz : connect q hs h D = qTwo W z) : Represents π D z := by
  obtain ⟨y,hy⟩ := represents_exists q hs h D
  have e : qTwo W z = qTwo W y := hz.symm.trans (connect_eq q hs h hy)
  obtain ⟨u,hu,eu⟩ := (same_iff _ _).mp e
  obtain ⟨a,f,ha,hf,hm,he⟩ := hy
  let t := fun g : GK K ↦ (u (π g)).val
  have ht : Down π t :=
    ⟨(hu.comp Subtype.val).comp_continuous q.quotient.continuous,
     fun g k hk ↦ congrArg (fun v ↦ (u v).val) hk,fun _ ↦ h.fixes _⟩
  refine ⟨a,_,ha,hf.add ht,?_,?_⟩
  · intro g
    rw [nsmul_add,hm,show p^b • t g = 0 from (u _).property,add_zero]
  intro g k
  have h₁ : (z.val (π g) (π k)).val - (y.val (π g) (π k)).val =
      (u (π g)).val + (W (π g) (u (π k))).val - (u (π g*π k)).val :=
    congrArg Subtype.val (congrFun (congrFun eu (π g)) (π k))
  rw [h g,← map_mul,he] at h₁
  rw [sc_add_d1,add_comm]
  exact sub_eq_iff_eq_add.mp h₁

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] {t : Place L} {l : RootIdeal L}

lemma sc_base (V : FieldView K L) (x : Kˣ) :
    scEquiv V (base x) = base (inc K L x) := sc_injective (V.e.commutes x.val)

lemma sc_roots (V : FieldView K L) (h : a ∈ roots n (Primes.inertia (V.pullPrime l))) :
    scEquiv V a ∈ roots n (Primes.inertia l) := by
  obtain ⟨x,hx,rfl⟩ := rooted.mp h
  refine rooted.mpr ⟨scEquiv V x,?_,(map_nsmul _ _ _).symm⟩
  intro g hg
  rw [← scChange V g,hx _ (V.inert_down hg)]

lemma Labels.across (V : FieldView K L) {T : Set (Place L)} (ht : ContainsP T p)
    {F : Div T} (he : ∀ t : Away T, ∃ v : Away S, Reduction.below K t.val = v.val ∧
      ord t.val (inc K L (unif v.val)) = 1 ∧ D v = F t)
    (h : Labels (p^b) a D) : Labels (p^b) (scEquiv V a) F := by
  intro t w hw
  obtain ⟨v,h₁,h₂,h₃⟩ := he t
  have hp : Above (V.pullPrime w) v.val := h₁ ▸ V.above_below hw
  have hx := sc_roots V (h v _ hp)
  rw [map_sub,map_zsmul,sc_base,h₃] at hx
  have hy := zero_order (b:=b) hw (mt (ht t.val) t.prop)
    (x:=inc K L (unif v.val) / unif t.val)
    (by rw [ord_div,h₂,par_order,sub_self])
  rw [base_div] at hy
  have hz := (roots _ _).zsmul_mem hy (F t)
  rw [zsmul_sub] at hz
  simpa using (roots _ _).add_mem hx hz

variable {T : Set (Place L)} {F : Div T} {B : Type u} [Group B] [TopologicalSpace B]
  {ρ : GK L →* B} {R : CompactSupport.Action B (Mu L p b)}
  {z' : ZTwo R}

lemma Down.across (V : FieldView K L) (hf : Down π f)
    (hπ : ∀ g k, ρ g = ρ k → π (V.emb g) = π (V.emb k)) :
    Down ρ (fun g ↦ scEquiv V (f (V.emb g))) := by
  refine ⟨(hf.lc.comp (scEquiv V)).comp_continuous V.continuous,
    fun g k hg ↦ congrArg _ (hf.same _ _ (hπ g k hg)),?_⟩
  intro g k hk
  have he := hπ k 1 ((show ρ k = 1 from hk).trans (map_one ρ).symm)
  rw [map_one,map_one] at he
  rw [← scChange V k,hf.fixed' _ _ he]

lemma Represents.across (V : FieldView K L) (ht : ContainsP T p)
    (he : ∀ t : Away T, ∃ v : Away S, Reduction.below K t.val = v.val ∧
      ord t.val (inc K L (unif v.val)) = 1 ∧ D v = F t)
    (hπ : ∀ g k, ρ g = ρ k → π (V.emb g) = π (V.emb k))
    (hy : ∀ g k, (z'.val (ρ g) (ρ k)).val =
      scEquiv V (z.val (π (V.emb g)) (π (V.emb k))).val)
    (hz : Represents π D z) : Represents ρ F z' := by
  obtain ⟨a,f,ha,hf,hm,hu⟩ := hz
  refine ⟨_,_,ha.across V ht he,hf.across V hπ,?_,?_⟩
  · intro g
    rw [← map_nsmul,hm,map_sub,scChange V]
  intro g k
  rw [hy,hu,d₁,d₁,map_mul,map_sub,map_add,scChange V]

end KRam

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrRamField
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

open ConjugateArtin
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : FieldView K L} {t s u₀ : Place L} {l : RootIdeal L} {g r₀ : GK K}

def inside (V : FieldView K L) (x : Lˣ) := (scEquiv V).symm (base x)

lemma inside_val (V : FieldView K L) (x : Lˣ) :
    valSc (inside V x) = V.subfield x.val := rfl

lemma inside_fixed (V : FieldView K L) (x : Lˣ) : inside V x ∈ fixed (Step.restriction V).ker := by
  rw [Step.kernel]
  intro g hg
  exact sc_injective ((V.mem_range _).mp hg x.val)

lemma as_inside (ha : a ∈ fixed (Step.restriction V).ker) :
    ∃ x : Lˣ, a = inside V x := by
  rw [Step.kernel] at ha
  obtain ⟨x,hx⟩ := base_onto (a:=scEquiv V a) (by
    intro g
    rw [← scChange V,ha _ (show V.emb g ∈ V.emb.range from ⟨g,rfl⟩)])
  exact ⟨x,(scEquiv V).injective (by rw [hx,inside,AddEquiv.apply_symm_apply])⟩

lemma inside_mul (V : FieldView K L) (x y : Lˣ) : inside V (x*y) = inside V x + inside V y := by
  rw [inside,base_mul,map_add];rfl

lemma inside_div (V : FieldView K L) (x y : Lˣ) : inside V (x/y) = inside V x - inside V y := by
  rw [inside,base_div,map_sub];rfl

lemma inside_zpow (V : FieldView K L) (x : Lˣ) (m : ℤ) : inside V (x^m) = m • inside V x := by
  rw [inside,base_zpow,map_zsmul];rfl

lemma inside_act (V : FieldView K L) (x : Lˣ) (g : GK K) :
    Sc K g (inside V x) = inside V (op (Step.restriction V g) x) :=
  sc_injective (Step.commutes V g x.val).symm

lemma above_move {v : Place K} (hw : Above w v) (g : GK K) :
    Above (w.comap (ringAt g)) v := by
  haveI := hw.1
  refine ⟨Ideal.comap_isPrime _ _,?_⟩
  intro a
  have h (x : AInt K) (hx : x.val = algebraMap K (AlgebraicClosure K) a.val) : ringAt g x = x := by
    apply Subtype.ext
    change actOn g x.val = x.val
    rw [hx,AlgEquiv.commutes]
  rw [hw.2]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,show ringAt g x ∈ w by rwa [h x he],he⟩
  · rintro ⟨x,hx,he⟩
    change ringAt g x ∈ w at hx
    exact ⟨x,by rwa [h x he] at hx,he⟩

abbrev Moves (V : FieldView K L) (g : GK K) (s t : Place L) : Prop :=
  Over ((Step.restriction V g).restrictScalars ℚ) s t

lemma Moves.transfer (hg : Moves V g s t) (hw : Above w v) (ht : Above (V.transfer w) t) :
    Above (V.transfer (w.comap (ringAt g))) s := by
  let f := algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L))
  have h' (a : 𝓞 L) :
      ringAt g (V.integers.symm (f a)) =
        V.integers.symm (f (RingOfIntegers.mapRingHom (Step.restriction V g) a)) :=
    Subtype.ext (Step.commutes V g a.val).symm
  have hp := (above_move hw g).1.comap V.integers.symm
  apply (FieldView.above_contract_iff (w:=V.transfer (w.comap (ringAt g))) hp).mpr
  apply Ideal.ext
  intro a
  change a ∈ s.val ↔ ringAt g (V.integers.symm (f a)) ∈ w
  rw [h',hg a,(FieldView.above_contract_iff ht.1).mp ht]
  rfl

lemma Moves.lift (hg : Moves V g t t) (hw : Above w v) (ht : Above (V.transfer w) t) :
    ∃ d ∈ decomp w, Step.restriction V d = Step.restriction V g := by
  obtain ⟨a,ha⟩ := IntegralLevels.transitive t _ _ (hg.transfer hw ht) ht
  have he (x : AInt K) : applyInt (V.emb a) x ∈ w ↔ applyInt g x ∈ w := by
    rw [← V.transfer_iff, V.integral_compat,ha]
    exact V.transfer_iff (w:=w.comap (ringAt g)) x
  have hd : V.emb a * g⁻¹ ∈ decomp w := by
    intro x
    rw [apply_mul,he,← apply_mul,mul_inv_cancel,apply_one]
  have h₀ : V.emb a ∈ (Step.restriction V).ker := by rw [Step.kernel];exact ⟨a,rfl⟩
  refine ⟨_,(decomp w).inv_mem hd,?_⟩
  rw [map_inv,map_mul,show Step.restriction V (V.emb a) = 1 from h₀,one_mul,map_inv,inv_inv]

lemma Moves.inv (hg : Moves V g s t) : Moves V g⁻¹ t s := by
  unfold Moves
  rw [map_inv]
  exact hg.symm

lemma Moves.mul (hg : Moves V g s t) (hr : Moves V r₀ u₀ s) : Moves V (g*r₀) u₀ t := by
  unfold Moves
  rw [map_mul]
  exact fun x ↦ (hr x).trans (hg _)

lemma Moves.below (hg : Moves V g s t) : Reduction.below K s = Reduction.below K t := by
  obtain ⟨l,hl⟩ := prime_above t
  have hw := V.above_below hl
  exact V.below_eq (above_move hw g) (hg.transfer hw (by rwa [V.transfer_back]))

lemma Moves.order (hg : Moves V g s t) (x : Lˣ) :
    ord t (op (Step.restriction V g) x) = ord s x := ord_op (s:=Step.restriction V g) hg _

end KRam

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrRamUp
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

open ConjugateArtin
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : FieldView K L} {t s u₀ : Place L} {l : RootIdeal L} {g r₀ : GK K}

def Up (L : Type u) [Field L] [NumberField L] [Algebra K L] (S : Set (Place K)) :=
  {t : Place L | Reduction.below K t ∈ S}

lemma up_p (L : Type u) [Field L] [NumberField L] [Algebra K L] (hs : ContainsP S p) :
    ContainsP (Up L S) p := fun t ht ↦ hs _ ((FieldView.residue_below t p).mpr ht)

lemma up_away (V : FieldView K L) (ht : t ∉ Up L S) (hl : Above (V.transfer w) t)
    (hw : Above w v) : v ∉ S := by
  change Reduction.below K t ∉ S at ht
  rwa [V.below_eq hw hl] at ht

lemma Moves.away (h : Moves V g s t) (ht : t ∉ Up L S) : s ∉ Up L S := by
  change Reduction.below K s ∉ S
  rw [h.below]
  exact ht

lemma scalar_fixed_iff (V : FieldView K L) (h : Primes.inertia w ≤ (Step.restriction V).ker) :
    a ∈ fixed (Primes.inertia w) ↔ scEquiv V a ∈ fixed (Primes.inertia (V.transfer w)) := by
  rw [Step.kernel] at h
  constructor
  · intro ha g hg
    rw [← scChange V,ha _ (V.inert.mpr hg)]
  intro ha g hg
  obtain ⟨s,rfl⟩ := h hg
  apply (scEquiv V).injective
  rw [scChange V]
  exact ha s (V.inert.mp hg)

lemma scalar_root_iff (V : FieldView K L) (h : Primes.inertia w ≤ (Step.restriction V).ker) :
    a ∈ roots n (Primes.inertia w) ↔ scEquiv V a ∈ roots n (Primes.inertia (V.transfer w)) := by
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := rooted.mp ha
    exact rooted.mpr ⟨scEquiv V x,(scalar_fixed_iff V h).mp hx,(map_nsmul _ _ _).symm⟩
  intro ha
  obtain ⟨x,hx,he⟩ := rooted.mp ha
  obtain ⟨y,rfl⟩ := (scEquiv V).surjective x
  exact rooted.mpr ⟨y,(scalar_fixed_iff V h).mpr hx,(scEquiv V).injective
    ((map_nsmul _ _ _).trans he)⟩

lemma test_inside (V : FieldView K L) (h : Primes.inertia w ≤ (Step.restriction V).ker)
    (ht : Above (V.transfer w) t) (hp : (p : OK L) ∉ t.val) (x : Lˣ) :
    inside V x ∈ roots (p^b) (Primes.inertia w) ↔ ((p^b:ℕ):ℤ) ∣ ord t x := by
  rw [scalar_root_iff V h,inside,AddEquiv.apply_symm_apply,order_test ht hp]

lemma Labels.at_transfer {u : Scalars L} {D : Div (Up L S)}
    (q : Restricted S π) (V : FieldView K L) (hq : π.ker ≤ (Step.restriction V).ker)
    (h : Labels n u D) (hw : Above w v) (t : Away (Up L S)) (ht : Above (V.transfer w) t.val) :
    (scEquiv V).symm u - D t • inside V (unif t.val) ∈ roots n (Primes.inertia w) := by
  rw [scalar_root_iff V ((ram_le q (up_away V t.prop ht hw) hw).trans hq),
    map_sub,inside,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  exact h t _ ht

lemma Labels.pulled_fixed {u : Scalars L} {D : Div (Up L S)}
    (q : Restricted S π) (V : FieldView K L) (hq : π.ker ≤ (Step.restriction V).ker)
    (h : Labels n u D) : (scEquiv V).symm u ∈ fixed π.ker := by
  apply (fixed_iff q).mpr
  intro v hv w hw
  obtain ⟨t,ht⟩ := V.transfer_above hw
  have ht' : t ∉ Up L S := by
    change Reduction.below K t ∉ S
    rwa [V.below_eq hw ht]
  have he := roots_le (h.at_transfer q V hq hw ⟨t,ht'⟩ ht)
  have hz : inside V (unif t) ∈ fixed (Primes.inertia w) :=
    fun g hg ↦ inside_fixed V _ g (hq (ram_le q hv hw hg))
  simpa using (fixed _).add_mem he ((fixed _).zsmul_mem hz (D ⟨t,ht'⟩))

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamOrbit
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

open ConjugateArtin
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : FieldView K L} {t s u₀ : Place L} {l : RootIdeal L} {g r₀ : GK K}

variable {u : GK K → Lˣ}

def OrderRelation (V : FieldView K L) (S : Set (Place K)) (u : GK K → Lˣ) (n : ℕ) :
    Prop := ∀ {t s : Place L} {g : GK K}, t ∉ Up L S → Moves V g s t →
      ∀ k, (n:ℤ) ∣ ord t (u g) + ord s (u k) - ord t (u (g*k))

def OnStabilizer (V : FieldView K L) (S : Set (Place K)) (u : GK K → Lˣ) (n : ℕ) :
    Prop := ∀ {t : Place L} {g : GK K}, t ∉ Up L S → Moves V g t t → (n:ℤ) ∣ ord t (u g)

lemma transport_exists (V : FieldView K L) (t : Place L) :
    ∃ g, Moves V g (topOf L (Reduction.below K t)) t := by
  obtain ⟨s,hs⟩ := transitivity (below_top L (Reduction.below K t))
  obtain ⟨g,hg⟩ := Step.onto V s
  exact ⟨g,by rw [Moves,hg];exact hs⟩

lemma OrderRelation.resolve (h : OrderRelation V S u n) (hs : OnStabilizer V S u n)
    (hu : IsLocallyConstant u) :
    ∃ D : Div (Up L S), ∀ (s t : Away (Up L S)) (g : GK K), Moves V g s.val t.val →
      (n:ℤ) ∣ ord t.val (u g) - (D s - D t) := by
  haveI := compact_galois (K:=K)
  choose k hk using transport_exists V
  let f := fun t : Away (Up L S) ↦ -ord t.val (u (k t.val))
  have hf : (Function.support f).Finite := by
    have h₀ := hu.range_finite.biUnion fun x _ ↦ finite_ord (Up L S) x
    apply h₀.subset
    intro t ht
    exact Set.mem_iUnion₂.mpr ⟨_,Set.mem_range_self (k t.val),fun he ↦ ht (by
      change ord t.val (u (k t.val)) = 0 at he
      simp [f,he])⟩
  refine ⟨Finsupp.ofSupportFinite _ hf,?_⟩
  intro s t g hg
  have h' : Moves V (k s.val) (topOf L (Reduction.below K t.val)) s.val :=
    hg.below ▸ hk s.val
  let x := (k t.val)⁻¹ * (g*k s.val)
  have hx : Moves V x (topOf L (Reduction.below K t.val)) (topOf L (Reduction.below K t.val)) :=
    (hk t.val).inv.mul (hg.mul h')
  have hz := hs ((hk t.val).away t.prop) hx
  have h₁ := h t.prop hg (k s.val)
  have h₂ := h t.prop (hk t.val) x
  rw [show k t.val*x = g*k s.val by unfold x; group] at h₂
  rw [Finsupp.ofSupportFinite_coe]
  unfold f
  convert dvd_add (dvd_sub h₁ h₂) hz using 1
  abel

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamAutomorphism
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

section
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] {T : Set (Place L)}
  {F : Div T} {B : Type u} [Group B] [TopologicalSpace B]
  {ρ : GK L →* B} {R : CompactSupport.Action B (Mu L p b)}
  {z' : ZTwo R}

lemma change_representative (ht : ContainsP T p)
    (U : AlgebraicClosure K ≃+* AlgebraicClosure L)
    (hu : ∀ a : K, U (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L a))
    (θ : GK L →* GK K) (hc : ∀ g a, U (actOn (θ g) a) = actOn g (U a))
    (he : ∀ t : Away T, ∃ v : Away S, Reduction.below K t.val = v.val ∧
      ord t.val (inc K L (unif v.val)) = 1 ∧ D v = F t)
    (hπ : ∀ g k, ρ g = ρ k → π (θ g) = π (θ k))
    (hy : ∀ g k, valSc (z'.val (ρ g) (ρ k)).val =
      U (valSc (z.val (π (θ g)) (π (θ k))).val))
    (hz : Represents π D z) : Represents ρ F z' := by
  let V : FieldView K L := ⟨AlgEquiv.ofRingEquiv (f:=U) (by
    intro a
    rw [hu]
    exact (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) a).symm)⟩
  have he' : θ = V.emb := by
    apply MonoidHom.ext
    intro g
    refine AlgEquiv.ext (f:=actOn (θ g)) (g:=actOn (V.emb g)) (fun a ↦ U.injective ?_)
    exact (hc _ _).trans (V.compat g a).symm
  rw [he'] at hπ hy
  exact hz.across V ht he hπ (fun g k ↦ sc_injective (hy g k))

end

open ConjugateArtin

theorem connect_automorphism (q : Restricted S π) (hs : ContainsP S p)
    (h : Compatible π W) (τ : K ≃ₐ[ℚ] K)
    (U : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hu : ∀ a : K, U (algebraMap K (AlgebraicClosure K) a) =
      algebraMap K (AlgebraicClosure K) (τ a))
    (θ : GK K →* GK K) (hc : ∀ g a, U (actOn (θ g) a) = actOn g (U a))
    (hπ : ∀ g k, π g = π k → π (θ g) = π (θ k))
    (hS : ∀ v t : Place K, Over τ v t → t ∉ S → v ∉ S)
    (hD : ∀ v t : Away S, Over τ v.val t.val → D v = E t)
    (hy : ∀ g k, valSc (y₀.val (π g) (π k)).val =
      U (valSc (z.val (π (θ g)) (π (θ k))).val))
    (hz : connect q hs h D = qTwo W z) :
    connect q hs h E = qTwo W y₀ := by
  apply connect_eq q hs h
  apply @change_representative K _ _ p b _ G _ _ S π D W z K _ _
    τ.toRingEquiv.toRingHom.toAlgebra S E G _ _ π W y₀ hs U hu θ hc _ hπ hy
    (of_connect q hs h hz)
  intro t
  let v := source τ t.val
  have hv : Over τ v t.val := source_over _ _
  refine ⟨⟨v,hS _ _ hv t.prop⟩,?_,?_,hD _ _ hv⟩
  · exact Subtype.ext (Ideal.ext fun a ↦ (hv a).symm)
  · let u := (@inc K K _ _ _ _ τ.toRingEquiv.toRingHom.toAlgebra) (unif v)
    have e : localization t.val u = Fundamental.shift hv (localization v (unif v)) :=
      Units.ext (shift_global hv (unif v).val).symm
    change ord t.val u = 1
    rw [← lv_localization,e,lv_shift,lv_localization,par_order]

theorem image_automorphism (q : Restricted S π) (h : Compatible π W)
    (d : FiniteReciprocity.{u}) (τ : K ≃ₐ[ℚ] K)
    (U : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hu : ∀ a : K, U (algebraMap K (AlgebraicClosure K) a) =
      algebraMap K (AlgebraicClosure K) (τ a))
    (θ : GK K →* GK K) (hc : ∀ g a, U (actOn (θ g) a) = actOn g (U a))
    (hy : ∀ g k, valSc (y₀.val (π g) (π k)).val =
      U (valSc (z.val (π (θ g)) (π (θ k))).val)) :
    (∀ v t : Place K, Over τ v t →
      finiteAt d t (image q h (qTwo W y₀)) = finiteAt d v (image q h (qTwo W z))) ∧
    ∀ χ ρ : K →+* ℝ, χ.comp τ.toRingHom = ρ →
      realAt χ (image q h (qTwo W y₀)) = realAt ρ (image q h (qTwo W z)) := by
  rw [image_eq,image_eq]
  exact automorphism d τ.toRingEquiv U hu θ hc _ _ hy

end KRam

end BUFM.PositiveBG.GlobalBrauer
end






end


-- BrRamAwaySplit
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

lemma restricted_split (q : Restricted S π) (h : Compatible π W) (z : ZTwo W)
    (hv : v ∉ S) (hw : Above w v) : Split (infZ q h z) (decomp w) := by
  have hz := Journal.Residue.away q hv hw (Nat.pos_of_ne_zero (primepow_ne p b))
    (fun x : Mu K p b ↦ Subtype.ext x.property) z
  obtain ⟨u,hu,he⟩ := (zero_iff _).mp hz
  refine ⟨fun g ↦ (u g).val,hu.comp Subtype.val,?_⟩
  intro g k
  have he' := congrArg Subtype.val (congrFun (congrFun he g) k)
  change (z.val (π g.val) (π k.val)).val =
    (u g).val + (W (π g.val) (u k)).val - (u (g*k)).val at he'
  rw [h g.val] at he'
  exact he'

lemma image_away (q : Restricted S π) (h : Compatible π W) (d : FiniteReciprocity.{u})
    (a : HTwo W) (hv : v ∉ S) : finiteAt d v (image q h a) = 0 := by
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨z,hz⟩ := Segment.onto (twoBoundaries W) (ZTwo W) a
  change qTwo W z = a at hz
  rw [← hz,image_eq,finite_zero d hw]
  exact restricted_split q h _ hv hw

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamKernel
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

open Signed.Slice
variable [IsTopologicalGroup G]

def kernelMap (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W) :
    Div S →+ (image q h).ker :=
  (connect q hs h).codRestrict _ (image_connect q hs h)

lemma kernelMap_zero (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (D : Div S) : kernelMap q hs h D = 0 ↔ quotient S (p^b) D = 0 :=
  (Subtype.ext_iff).trans (connect_zero q hs h D)

def kernelClass (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W) :
    mod (p^b) (ClassS S) →+ (image q h).ker :=
  Segment.descent (quotient S (p^b)) (quotient_onto _ _) (kernelMap q hs h)
    (fun D ↦ (kernelMap_zero q hs h D).mpr)

lemma kernelClass_eq (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (D : Div S) : kernelClass q hs h (quotient S (p^b) D) = kernelMap q hs h D := by
  rw [kernelClass,Segment.descent_apply]

def classEquiv (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W) :
    mod (p^b) (ClassS S) ≃+ (image q h).ker := by
  refine AddEquiv.ofBijective (kernelClass q hs h)
    ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x
    obtain ⟨D,rfl⟩ := quotient_onto _ _ x
    rw [kernelClass_eq,kernelMap_zero]
    exact id
  · intro y
    obtain ⟨D,hD⟩ := (show y.val ∈ (connect q hs h).range by
      rw [connect_range]
      exact y.property)
    exact ⟨quotient S _ D,(kernelClass_eq _ _ _ _).trans (Subtype.ext hD)⟩

lemma classEquiv_apply (q : Restricted S π) (hs : ContainsP S p) (h : Compatible π W)
    (D : Div S) :
    (classEquiv q hs h (quotient S (p^b) D)).val = connect q hs h D :=
  congrArg (fun x : (image q h).ker ↦ x.val) (kernelClass_eq q hs h D)

end KRam

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrRamModify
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

open ConjugateArtin
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : FieldView K L} {t s u₀ : Place L} {l : RootIdeal L} {g r₀ : GK K}

lemma at_conjugate {x : Scalars L} {D : Div (Up L S)} (q : Restricted S π)
    (hq : π.ker ≤ (Step.restriction V).ker)
    (h : Labels n x D) (hw : Above w v) (t s : Away (Up L S)) (ht : Above (V.transfer w) t.val)
    (hg : Moves V g s.val t.val) :
    Sc K g ((scEquiv V).symm x) - D s • inside V (op (Step.restriction V g) (unif s.val)) ∈
      roots n (Primes.inertia w) := by
  have h' := h.at_transfer q V hq (above_move hw g) s (hg.transfer hw ht)
  rw [← inside_act,← map_zsmul,← map_sub]
  exact conjugate_root g (fun _ hi ↦ move_inertia (w:=w) (l:=w.comap (ringAt g)) (s:=g)
    (fun _ ↦ Iff.rfl) hi) h'

lemma correct_one {x : Scalars L} {D : Div (Up L S)} (q : Restricted S π)
    (hs : ContainsP S p) (hq : π.ker ≤ (Step.restriction V).ker)
    (h : Labels (p^b) x D) (hw : Above w v) (t s : Away (Up L S)) (ht : Above (V.transfer w) t.val)
    (hg : Moves V g s.val t.val) (y : Lˣ) (hy : ((p^b:ℕ):ℤ) ∣ ord t.val y - (D s - D t)) :
    inside V y - (Sc K g ((scEquiv V).symm x) - (scEquiv V).symm x) ∈
      roots (p^b) (Primes.inertia w) := by
  have h₀ := h.at_transfer q V hq hw t ht
  have h₁ := at_conjugate q hq h hw t s ht hg
  have hI := (ram_le q (up_away V t.prop ht hw) hw).trans hq
  have h' := (test_inside (b:=b) V hI ht (mt (up_p L hs t.val) t.prop)
    (y / (op (Step.restriction V g) (unif s.val) ^ D s / unif t.val ^ D t))).mpr (by
      rw [ord_div,ord_div,ord_zpow,ord_zpow,hg.order,par_order,par_order,mul_one,mul_one]
      exact hy)
  rw [inside_div,inside_div,inside_zpow,inside_zpow] at h'
  have hx := (roots _ _).add_mem ((roots _ _).sub_mem h' h₁) h₀
  convert hx using 1
  abel

lemma correct_all {u : GK K → Lˣ} {D : Div (Up L S)} (q : Restricted S π)
    (hs : ContainsP S p) (hq : π.ker ≤ (Step.restriction V).ker)
    (hu : ∀ g, f g = inside V (u g))
    (he : ∀ (s t : Away (Up L S)) (g : GK K), Moves V g s.val t.val →
      ((p^b:ℕ):ℤ) ∣ ord t.val (u g) - (D s - D t)) :
    ∃ a ∈ fixed π.ker, ∀ g, f g - d₀ (Sc K) a g ∈ roots (p^b) π.ker := by
  obtain ⟨x,hx⟩ := label_exists (up_p L hs) b D
  refine ⟨_,hx.pulled_fixed q V hq,fun g ↦ (roots_iff q hs).mpr ?_⟩
  intro v hv w hw
  obtain ⟨t,ht⟩ := V.transfer_above hw
  have ht' : t ∉ Up L S := by
    change Reduction.below K t ∉ S
    rwa [V.below_eq hw ht]
  let s := source ((Step.restriction V g).restrictScalars ℚ) t
  have hg : Moves V g s t := source_over _ _
  rw [hu,d₀]
  exact correct_one q hs hq hx hw ⟨t,ht'⟩ ⟨s,hg.away ht'⟩ ht hg _ (he _ _ _ hg)

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamFixed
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

open AtCoefficient.Demushkin.Primary
lemma local_adjust (hI : Primes.inertia w ≤ H)
    (hz : Relative Z H) (hs : Split Z (decomp w)) :
    ∃ u : decomp w → Scalars K, IsLocallyConstant u ∧
      (∀ g k, Z.val g.val k.val = d₁ (algebraic (decomp w).subtype) u g k) ∧
      (∀ i ∈ I₀ w, u i = 0) ∧ ∀ g, u g ∈ fixed (Primes.inertia w) := by
  haveI : CompactSpace (I₀ w) := isCompact_iff_compactSpace.mp (compact_I w)
  obtain ⟨t,ht,et⟩ := hs
  let l := (decomp w).subtype
  have he (g k : decomp w) : Z.val g.val k.val = d₁ (algebraic l) t g k := et g k
  have ht₁ : t 1 = 0 := (left_at_one l t 1).symm.trans
    ((he 1 1).symm.trans (hz.left _ _ H.one_mem))
  obtain ⟨u,hu,eu,hi⟩ := adjust (l:=l) (U:=I₀ w) continuous_subtype_val
    Subtype.val_injective ht (by
      intro g k _ hk
      rw [← he,← he,hz.right _ k.val (hI hk),hz.right _ (1:decomp w).val H.one_mem])
  have h (g k) := (he g k).trans (eu g k).symm
  have h₀ (i) (hi' : i ∈ I₀ w) : u i = 0 := (hi i hi').trans ht₁
  refine ⟨u,hu,h,h₀,?_⟩
  intro g i h' 
  let j : decomp w := ⟨i,inertia_le _ h'⟩
  have hm : g⁻¹*j*g ∈ I₀ w := move_inertia (w:=w) (s:=g.val) (l:=w) g.prop h'
  have hn := h g (g⁻¹*j*g)
  rw [hz.right _ (g⁻¹*j*g).val (hI hm),d₁,h₀ _ hm,map_zero,add_zero,show g * (g⁻¹*j*g) = j*g by group,eq_comm,sub_eq_zero] at hn
  have hh := h j g
  rw [hz.left j.val _ (hI h'),d₁,h₀ j h',zero_add,← hn,eq_comm,sub_eq_zero] at hh
  exact hh

lemma relative_local (hI : Primes.inertia w ≤ H) (hz : Relative Z H)
    (hs : Split Z (decomp w)) (hf : IsLocallyConstant f)
    (h₀ : ∀ g ∈ H, f g = 0) (he : ∀ g k, d₁ (Sc K) f g k = p^b • Z.val g k)
    (hw : Above w v) (hv : (p : OK K) ∉ v.val) (g : decomp w) :
    f g.val ∈ roots (p^b) (Primes.inertia w) := by
  haveI := compact_decomp w
  obtain ⟨u,hu,eu,hi,hi'⟩ := local_adjust hI hz hs
  let l := (decomp w).subtype
  let t := fun k : decomp w ↦ f k.val - p^b • u k
  have hc : Z₁ (algebraic l) t := by
    refine ⟨(hf.comp_continuous continuous_subtype_val).sub (hu.comp (fun x ↦ p^b • x)),?_⟩
    intro g k
    unfold t
    rw [sub_d1,Signed.Kummer.mult_d1]
    exact sub_eq_zero.mpr ((he g.val k.val).trans (congrArg (fun x ↦ p^b • x) (eu g k)))
  obtain ⟨a,ha⟩ := absolute_hilbert_ninety (l:=l) continuous_subtype_val Subtype.val_injective hc
  have h (k : decomp w) : f k.val - p^b • u k = Sc K k.val a - a := congrFun ha k
  have hf' : a ∈ fixed (Primes.inertia w) := by
    intro i h'
    let j : decomp w := ⟨i,inertia_le _ h'⟩
    have hh := h j
    rw [h₀ _ (hI h'),hi _ h',smul_zero,sub_zero] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨k,hk⟩ := tame_exists hw hv hf' b
  have hg : Sc K g.val (a - k • base (unif v)) ∈ roots (p^b) (Primes.inertia w) :=
    conjugate_root _ (fun _ hx ↦ move_inertia (w:=w) (s:=g.val) (l:=w) g.prop hx) hk
  rw [map_sub,map_zsmul,base_sc] at hg
  have hd := (roots _ _).sub_mem hg hk
  rw [sub_sub_sub_cancel_right,←h] at hd
  simpa only [sub_add_cancel] using (roots (p^b) (Primes.inertia w)).add_mem hd
    (rooted.mpr ⟨u g,hi' g,rfl⟩ : p^b • u g ∈ roots (p^b) (Primes.inertia w))

end KRam

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrRamBoundary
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

open ConjugateArtin
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : FieldView K L} {t s u₀ : Place L} {l : RootIdeal L} {g r₀ : GK K}

lemma relative_values (hz : Relative Z π.ker) (g k : GK K) : Z.val g k ∈ fixed π.ker := by
  intro s hs
  have he := Z.property.2 s g k
  rw [d₂,hz.left _ _ hs,hz.left _ _ hs,add_zero,sub_zero,
    relative_on_fibres hz (g:=s*g) (i:=g) (j:=k)
      (by rw [map_mul,show π s = 1 from hs,one_mul]) rfl,sub_eq_zero] at he
  exact he

lemma relative_boundary (V : FieldView K L) (hz : Relative Z (Step.restriction V).ker)
    (hx : n • qTwo _ Z = 0) :
    ∃ f, Down (Step.restriction V) f ∧ (∀ g ∈ (Step.restriction V).ker, f g = 0) ∧
      ∀ g k, d₁ (Sc K) f g k = n • Z.val g k := by
  haveI := compact_galois (K:=K)
  haveI : CompactSpace (Step.restriction V).ker := isCompact_iff_compactSpace.mp
    ((Step.restriction V).ker.isClosed_of_isOpen ((restrict_locally V).isOpen_fiber 1)).isCompact
  rw [← map_nsmul] at hx
  obtain ⟨t,ht,he⟩ := (zero_iff _).mp hx
  have h₁ (g k) : d₁ (Sc K) t g k = n • Z.val g k := by
    rw [← he]
    change (n • Z.val) g k = _
    rw [Pi.smul_apply,Pi.smul_apply]
  obtain ⟨f,hf,hf'⟩ := clean (π:=Step.restriction V) ht (by
    intro g k hk
    simp only [h₁,hz.right _ _ hk,hz.left _ _ hk,hz.right _ _ (Subgroup.one_mem _),
      hz.left _ _ (Subgroup.one_mem _),and_self])
  refine ⟨f,hf,?_,fun g k ↦ (hf' g k).trans (h₁ g k)⟩
  intro g hg
  have e := (hf' g 1).trans (h₁ g 1)
  rw [hz.left _ _ hg,smul_zero,d₁,mul_one,add_sub_cancel_left,hf.fixed' _ g hg] at e
  exact (hf.same g 1 ((show Step.restriction V g = 1 from hg).trans (map_one _).symm)).trans e

lemma inside_injective (V : FieldView K L) : Function.Injective (inside V) := by
  intro x y e
  exact Units.ext (V.subfield.injective (congrArg valSc e))

lemma value_lift (hf : Down (Step.restriction V) f) :
    ∃ u : GK K → Lˣ, IsLocallyConstant u ∧ ∀ g, f g = inside V (u g) := by
  choose u hu using fun g ↦ as_inside (hf.fixed' g)
  exact ⟨u,IsLocallyConstant.desc _ (inside V) (by
    rw [show inside V ∘ u = f from (funext hu).symm]
    exact hf.lc) (inside_injective _),hu⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrRamOrder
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

open ConjugateArtin
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : FieldView K L} {t s u₀ : Place L} {l : RootIdeal L} {g r₀ : GK K}

variable {u : GK K → Lˣ}

lemma order_relation (hz : Relative Z (Step.restriction V).ker)
    (he : ∀ g k, d₁ (Sc K) f g k = n • Z.val g k)
    (hu : ∀ g, f g = inside V (u g)) : OrderRelation V S u n := by
  intro t s g _ hg k
  obtain ⟨y,hy⟩ := as_inside (relative_values hz g k)
  have h := he g k
  rw [d₁,hu,hu,hu,inside_act,← inside_mul,← inside_div,hy] at h
  have hn : n • inside V y = inside V (y^n) := by
    simpa using (inside_zpow V y (n:ℤ)).symm
  rw [hn] at h
  have hv := congrArg (ord t) (inside_injective V h)
  rw [ord_div,ord_mul,hg.order,ord_pow] at hv
  exact ⟨ord t y,hv⟩

lemma order_stabilizer (q : Restricted S π) (hs : ContainsP S p)
    (hq : π.ker ≤ (Step.restriction V).ker)
    (hz : Relative Z (Step.restriction V).ker) (hf : Down (Step.restriction V) f)
    (h₀ : ∀ g ∈ (Step.restriction V).ker, f g = 0)
    (he : ∀ g k, d₁ (Sc K) f g k = p^b • Z.val g k)
    (hu : ∀ g, f g = inside V (u g))
    (hZ : ∀ v ∉ S, finiteAt d v (qTwo _ Z) = 0) :
    OnStabilizer V S u (p^b) := by
  intro t g ht hg
  obtain ⟨l,hl⟩ := prime_above t
  let w := V.pullPrime l
  have hw : Above w (Reduction.below K t) := V.above_below hl
  have h' : Above (V.transfer w) t := by rw [show V.transfer w = l from V.transfer_back _]; exact hl
  have hI := (ram_le q ht hw).trans hq
  obtain ⟨s,hs',he'⟩ := hg.lift hw h'
  have hsplit := (finite_zero d hw Z).mp (hZ _ ht)
  rw [← test_inside V hI h' (mt (up_p L hs t) ht),← hu,← hf.same s g he']
  exact relative_local hI hz hsplit hf.lc h₀ he hw (mt (hs _) ht) ⟨s,hs'⟩

theorem order_corrector (q : Restricted S π) (hs : ContainsP S p)
    (hq : π.ker ≤ (Step.restriction V).ker)
    (hz : Relative Z (Step.restriction V).ker) (hf : Down (Step.restriction V) f)
    (h₀ : ∀ g ∈ (Step.restriction V).ker, f g = 0)
    (he : ∀ g k, d₁ (Sc K) f g k = p^b • Z.val g k)
    (hZ : ∀ v ∉ S, finiteAt d v (qTwo _ Z) = 0) :
    ∃ (u : GK K → Lˣ) (D : Div (Up L S)), (∀ g, f g = inside V (u g)) ∧
      ∀ (s t : Away (Up L S)) (g : GK K), Moves V g s.val t.val →
        ((p^b:ℕ):ℤ) ∣ ord t.val (u g) - (D s - D t) := by
  obtain ⟨u,hl,hu⟩ := value_lift hf
  obtain ⟨D,hD⟩ := OrderRelation.resolve (S:=S) (V:=V) (u:=u) (n:=p^b)
    (fun ht hg => order_relation (S:=S) hz he hu ht hg)
    (fun ht hg => order_stabilizer q hs hq hz hf h₀ he hu hZ ht hg) hl
  exact ⟨u,D,hu,hD⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end
