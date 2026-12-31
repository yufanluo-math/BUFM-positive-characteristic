import CoreBatch18184
import BrEndLocal
import CoreBatch18135


-- BrEndCompare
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

variable {H : Subgroup (GK K)} {ξ : Place K ⊕ R.W} {ψ : Invariant H.subtype}

lemma real_coord {τ : K →+* ℂ} (h : RealLift τ c) (he : realEmb σ = τ)
    (x : Br K) : realAt σ x = AtReal.brauer h (localize h.subgroup x) := by
  subst τ
  exact real_local h _

lemma coord_local (t : RealBase K) (hφ : TraceAt (traces d) R ξ H ψ)
    (x : Br K) : coord d t R ξ x = ψ (localize H x) := by
  cases hφ with
  | finite v w hw => exact finite_local d hw x
  | real i => exact real_coord (R.lift i) (index_eq' t R i) x

lemma is_real {W : CompactSupport.Action H (Mu K p b)}
    (hφ : TraceAt (traces d) R ξ H ψ)
    (h : Compatible W H.subtype) (x : HTwo W) (i : R.W) (e : ξ = .inr i) :
    2 • ψ (NormSymbol.brauer h x) = 0 := by
  cases hφ with
  | finite v w hw => cases e
  | real j => exact site_real _ _

lemma tate_compatible (he : ∀ g, e (π g) = cyclotomic K p g) (b : ℕ) :
    KRam.Compatible π (Tate K e b) :=
  (on_roots (b:=b) (i:=π) (l:=MonoidHom.id (GK K)) he).acts

lemma sub_compatible (he : ∀ g, e (π g) = cyclotomic K p g) (b : ℕ)
    (H : Subgroup (GK K)) :
    Compatible ((Tate K e b).comp (π.comp H.subtype)) H.subtype :=
  on_roots (fun g ↦ he g.val)

lemma loc_compat (q : Restricted S π) (he : ∀ g, e (π g) = cyclotomic K p g)
    (z : HTwo (Tate K e b)) (D : U → Subgroup (GK K)) (i : U) :
    localize (D i) (KRam.image q (tate_compatible he b) z) =
      NormSymbol.brauer (sub_compatible he b (D i))
        (locTwo (Tate K e b) (collection D q.quotient.continuous) z i) := by
  obtain ⟨y,rfl⟩ := (Segment.onto _ _) z
  rw [KRam.image_eq,localize_apply,locTwo_apply]
  exact (brauer_value (sub_compatible he b (D i))
    (resTwo _ (collection D q.quotient.continuous) y i)).symm


theorem exactness (d : FiniteReciprocity.{u}) (t : RealBase K)
    (p : ℕ) [Fact p.Prime] : ExactPerPlace (K:=K) (traces d) p := by
  intro S hs hp R U _ f hf D φ hφ G _ _ _ _ π q e hl he b hb
  rw [AddMonoidHom.exact_iff,pairing_kernel]
  let Ω := collection D q.quotient.continuous
  let W := Tate K e b
  let β := fun i ↦ (φ i).comp (NormSymbol.brauer (sub_compatible he b (D i)))
  let J := KRam.image q (tate_compatible he b)
  have eβ (z : HTwo W) (i : U) :
      coord d t R (f i) (J z) = β i (locTwo W Ω z i) := by
    rw [coord_local t (hφ i)]
    exact congrArg (φ i) (loc_compat q he z D i)
  apply AddSubgroup.ext
  intro y
  change (∑ i, β i (y i)) = 0 ↔ ∃ z, locTwo W Ω z = y
  constructor
  · intro hy
    obtain ⟨x,hx,hx'⟩ := lift_family d t hs hf (n:=p^b) (fun i ↦ β i (y i))
      (fun i ↦ site_killed _ _ _) (fun i ↦ is_real (hφ i) _ _) hy
    obtain ⟨z,rfl⟩ := (KRam.image_range q hp (tate_compatible he b) d x).mpr hx
    refine ⟨z,funext fun i ↦ ?_⟩
    exact site_inj (hφ i) (sub_compatible he b (D i))
      ((eβ z i).symm.trans (hx' i))
  rintro ⟨z,rfl⟩
  exact (Finset.sum_congr rfl (fun i _ ↦ (eβ z i).symm)).trans
    (sum_formula d t hs hf (J z) (fun _ ↦ KRam.image_away q _ d z))



end Last

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrCupFunctor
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

variable {i : M →+ N} {j : N →+ L}

lemma cancel (A : CompactSupport.Action G M) (g : G) (x : M) :
    A g (A g⁻¹ x) = x := by rw [← act_mul,mul_inv_cancel,map_one,AddMonoid.End.one_apply]

lemma fixed_of_eq (hi : LocalRank.Equivariant A B i) :
    i ∈ invariants (dual A B) := by
  rw [mem_invariants]
  intro g
  apply AddMonoidHom.ext
  intro m
  change B g (i (A g⁻¹ m)) = _
  rw [hi g⁻¹,cancel]

def cov (Ω : Places G U) (hi : LocalRank.Equivariant A B i) :
    HCThree A Ω →+ HCThree B Ω :=
  CompactSecond.Infinite.classes Ω ⟨i,fixed_of_eq hi⟩

def push3 (hi : LocalRank.Equivariant A B i) (x : thirdCycles A Ω) :
    thirdCycles B Ω := ⟨_,pushThree_cycle ⟨i,fixed_of_eq hi⟩ x.property⟩

lemma cov_apply (hi : LocalRank.Equivariant A B i) (x : thirdCycles A Ω) :
    cov Ω hi (qThree _ _ x) = qThree _ _ (push3 hi x) :=
  classes_apply Ω ⟨i,fixed_of_eq hi⟩ x

lemma cov_comp (hi : LocalRank.Equivariant A B i) (hj : LocalRank.Equivariant B C j)
    (hk : LocalRank.Equivariant A C (j.comp i)) (x : HCThree A Ω) :
    cov Ω hj (cov Ω hi x) = cov Ω hk x := by
  obtain ⟨y,rfl⟩ := Segment.onto _ _ x
  rw [cov_apply,cov_apply,cov_apply]
  rfl

lemma cov_add {j : M →+ N} (hi : LocalRank.Equivariant A B i)
    (hj : LocalRank.Equivariant A B j) (hk : LocalRank.Equivariant A B (i+j))
    (x : HCThree A Ω) :
    cov Ω hk x = cov Ω hi x + cov Ω hj x := by
  obtain ⟨y,rfl⟩ := Segment.onto _ _ x
  rw [cov_apply,cov_apply,cov_apply,← map_add]
  rfl

lemma cov_id (x : HCThree A Ω) :
    cov Ω (i:=AddMonoidHom.id M) (A:=A) (B:=A) (fun _ _ ↦ rfl) x = x := by
  obtain ⟨y,rfl⟩ := Segment.onto _ _ x
  rw [cov_apply]
  rfl


def ev3 (Ω : Places G U) (A : CompactSupport.Action G M) (B : CompactSupport.Action G N) :
    invariants (dual A B) →+ HCThree A Ω →+ HCThree B Ω :=
  AddMonoidHom.mk' (fun i ↦ cov Ω (show LocalRank.Equivariant A B i.val from inv_equivariant i))
    (fun i j ↦ AddMonoidHom.ext fun x ↦ cov_add (i:=i.val) (j:=j.val)
      (inv_equivariant i) (inv_equivariant j) (inv_equivariant (i+j)) x)

def pair3 (A : CompactSupport.Action G M) (B : CompactSupport.Action G N)
    (r : HCThree B Ω →+ CompactSupport.Circle) :
    invariants (dual A B) →+ (HCThree A Ω →+ CompactSupport.Circle) :=
  AddMonoidHom.mk' (fun i ↦ r.comp (ev3 Ω A B i)) (fun i j ↦
    AddMonoidHom.ext fun x ↦ by simp)

lemma pair3_apply (r : HCThree B Ω →+ CompactSupport.Circle) (i : invariants (dual A B))
    (x : HCThree A Ω) : pair3 A B r i x = r (cov Ω (i:=i.val) (inv_equivariant i) x) := rfl

lemma ev3_apply (i : invariants (dual A B)) (x : thirdCycles A Ω) :
    ev3 Ω A B i (qThree _ _ x) =
    qThree B Ω ⟨_,pushThree_cycle i x.prop⟩ := classes_apply Ω i x

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrCupExtension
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

variable (y : cocycles (dual A B))

def block (a : AddMonoid.End M) (b : AddMonoid.End N) (t : M →+ N) :
    AddMonoid.End (M × N) :=
  (a.comp (AddMonoidHom.fst M N)).prod ((t.comp a).coprod b)

def extAct : CompactSupport.Action G (M × N) where
  toFun g := block (A g) (B g) (y.val g)
  map_one' := by
    have h : y.val 1 = 0 := by
      have he := Z₁.rule y.prop 1 1
      rw [one_mul,map_one,AddMonoid.End.one_apply] at he
      exact add_eq_left.mp he.symm
    apply AddMonoidHom.ext
    intro x
    change (A 1 x.1,y.val 1 (A 1 x.1) + B 1 x.2) = x
    rw [h,map_one,map_one,AddMonoidHom.zero_apply,zero_add];rfl
  map_mul' g k := by
    apply AddMonoidHom.ext
    intro x
    change (A (g*k) x.1,y.val (g*k) (A (g*k) x.1) + B (g*k) x.2) =
      (A g (A k x.1),y.val g (A g (A k x.1)) + B g (y.val k (A k x.1) + B k x.2))
    rw [act_mul,act_mul,map_add,Lim.derivation y.prop]
    exact Prod.ext rfl (by dsimp; abel)

lemma ext_lc (ha : IsLocallyConstant A) (hb : IsLocallyConstant B) :
    IsLocallyConstant (extAct y) :=
  (ha.comp₂ hb Prod.mk).comp₂ y.prop.1 (fun ab t ↦ block ab.1 ab.2 t)

lemma inc : LocalRank.Equivariant B (extAct y) (AddMonoidHom.inr M N) := by
  intro g x
  change (0,B g x) = (A g 0, y.val g (A g 0) + B g x)
  rw [map_zero,map_zero,zero_add]


lemma splits (j : invariants (dual (extAct y) B)) (h : ∀ n, j.val (0,n) = n) :
    qOne _ y = 0 := by
  let a := j.val.comp (AddMonoidHom.inl M N)
  apply (zero_iff _).mpr
  refine ⟨a,?_⟩
  funext g
  apply AddMonoidHom.ext
  intro x
  let t := A g⁻¹ x
  have ht : A g t = x := by rw [← show A g⁻¹ x = t from rfl,← act_mul,
    mul_inv_cancel,map_one,AddMonoid.End.one_apply]
  have e := inv_equivariant j g (t,0)
  change j.val (A g t, y.val g (A g t) + B g 0) = _ at e
  rw [ht,map_zero,add_zero,show (x,y.val g x) = (x,0) + (0,y.val g x) by simp,
    map_add,h] at e
  symm
  change y.val g x = B g (a t) - a x
  rw [eq_sub_iff_add_eq,add_comm]
  exact e

lemma ext_eq (g : G) (x : M × N) :
    extAct y g x = (A g x.1,y.val g (A g x.1) + B g x.2) := rfl

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end






end


-- BrCupBidual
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

abbrev dbl (N M : Type u) [AddCommGroup M] [AddCommGroup N] := (M →+ N) →+ N

def intoDbl (N M : Type u) [AddCommGroup M] [AddCommGroup N] : M →+ dbl N M :=
  AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (fun i ↦ i m) (fun _ _ ↦ rfl))
    (fun _ _ ↦ AddMonoidHom.ext (fun i ↦ map_add i _ _))

lemma dbl_equiv (A : CompactSupport.Action G M) (B : CompactSupport.Action G N) :
    LocalRank.Equivariant A (dual (dual A B) B) (intoDbl N M) := by
  intro g m
  apply AddMonoidHom.ext
  intro i
  change i (A g m) = B g (B g⁻¹ (i (A (g⁻¹)⁻¹ m)))
  rw [inv_inv,cancel]

lemma annDual (M : Type u) [AddCommGroup M] :
    ∀ i : M →+ Mu K p b, p^b • i = 0 := by
  intro i
  apply AddMonoidHom.ext
  intro m
  exact Subtype.ext (i m).property

lemma bidual (K : Type u) [Field K] [NumberField K] [Finite M]
    (hm : ∀ m : M, p^b • m = 0) :
    Function.Bijective (intoDbl (Mu K p b) M) := by
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M →+ Mu K p b)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro x y h
    apply Segment.detects
    apply AddMonoidHom.ext
    intro i
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
    let e := NormSymbol.identify hζ
    let f := (CompactSecond.FiniteRing.Detection.identify hm).symm i
    have he : e (f x) = e (f y) := DFunLike.congr_fun h (e.toAddMonoidHom.comp f)
    change i x = i y
    rw [← CompactSecond.FiniteRing.Detection.identify_value hm i x,
      ← CompactSecond.FiniteRing.Detection.identify_value hm i y,show _ = _ from e.injective he]
  · exact ((Journal.Liu.dual_card K (annDual (p:=p) (b:=b) (K:=K) M)).trans
      (Journal.Liu.dual_card K hm)).symm


variable {i : M →+ N}

lemma push_bound (hi : LocalRank.Equivariant A B i) (z : cocycles A)
    (h : qOne A z = 0) : qOne B (Signed.oneMap hi z) = 0 := by
  obtain ⟨m,hm⟩ := (zero_iff _).mp h
  apply (zero_iff _).mpr
  refine ⟨i m,funext fun g ↦ ?_⟩
  change B g (i m) - i m = i (z.val g)
  rw [← hm,← hi,← map_sub]
  rfl

lemma push_strict (hi : LocalRank.Equivariant A B i) (z : cocycles A)
    (h : locOne A Ω (qOne A z) = 0) :
    locOne B Ω (qOne B (Signed.oneMap hi z)) = 0 := by
  rw [locOne_strict,strict_iff] at h ⊢
  refine ⟨(Signed.oneMap hi z).prop,fun v ↦ ?_⟩
  obtain ⟨m,hm⟩ := h.2 v
  refine ⟨i m,funext fun g ↦ ?_⟩
  change B (Ω.i v g) (i m) - i m = i (z.val (Ω.i v g))
  rw [← hi,← map_sub]
  exact congrArg i (congrFun hm g)

def oneClass (hi : LocalRank.Equivariant A B i) : Segment.HOne A →+ Segment.HOne B :=
  Segment.descent (qOne A) (Segment.onto _ _) ((qOne B).comp (Signed.oneMap hi))
    (push_bound hi)

lemma oneClass_apply (hi : LocalRank.Equivariant A B i) (z : cocycles A) :
    oneClass hi (qOne A z) = qOne B (Signed.oneMap hi z) :=
  by rw [oneClass,Segment.descent_apply];rfl

lemma oneClass_inj (hi : LocalRank.Equivariant A B i) (h : Function.Bijective i) :
    Function.Injective (oneClass hi) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := Segment.onto _ _ x
  rw [oneClass_apply] at hx
  obtain ⟨y,he⟩ := (zero_iff _).mp hx
  obtain ⟨m,rfl⟩ := h.2 y
  apply (zero_iff _).mpr
  refine ⟨m,funext fun g ↦ h.1 ?_⟩
  change i (A g m - m) = _
  rw [map_sub,hi]
  exact congrFun he g

lemma oneClass_local (hi : LocalRank.Equivariant A B i) (z : Segment.HOne A)
    (h : locOne A Ω z = 0) : locOne B Ω (oneClass hi z) = 0 := by
  obtain ⟨w,rfl⟩ := Segment.onto _ _ z
  rw [oneClass_apply]
  exact push_strict hi _ h

lemma fix_order (hi : LocalRank.Equivariant A B i) (h : Function.Bijective i) :
    h₀ A = h₀ B := by
  let m : invariants A → invariants B := fun x ↦ ⟨i x.val,
    (mem_invariants _).mpr fun g ↦ (hi g x.val).symm.trans
      (congrArg i ((mem_invariants _).mp x.prop g))⟩
  refine Nat.card_congr (Equiv.ofBijective m ⟨fun x y e ↦
    Subtype.ext (h.1 (congrArg Subtype.val e)),?_⟩)
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := h.2 y
  exact ⟨⟨x,(mem_invariants _).mpr fun g ↦ h.1
    ((hi g x).trans ((mem_invariants _).mp hy g))⟩,rfl⟩

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCupOrder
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

lemma cancel_order {a b c r s t k h q m i j u v w : ℕ}
    (ha : a*c*m = b*i) (hr : r*t*m = s*j)
    (hl : u*i*j ≤ v*w*(m*m))
    (hk : k ≤ h) (hc : k*u*c*r = b*q*v) (he : h*w = t*a)
    (hp : 0 < k*u*c*r) (hw : 0 < w) (hm : 0 < m) :
    0 < q ∧ q ≤ s := by
  rw [hc] at hp
  have hbq := pos_of_mul_pos_left hp (Nat.zero_le _)
  have hv := pos_of_mul_pos_right hp (Nat.zero_le _)
  have hb := pos_of_mul_pos_left hbq (Nat.zero_le _)
  have hq := pos_of_mul_pos_right hbq (Nat.zero_le _)
  refine ⟨hq,Nat.le_of_mul_le_mul_left (c:=b*v*w*m*m) ?_ (by positivity)⟩
  calc
    b*v*w*m*m*q = b*q*v*(w*m*m) := by ac_rfl
    _ = k*u*c*r*(w*m*m) := by rw [← hc]
    _ ≤ h*u*c*r*(w*m*m) := by gcongr
    _ = (h*w)*(c*m)*(r*m)*u := by ac_rfl
    _ = (a*c*m)*(r*t*m)*u := by rw [he];ac_rfl
    _ = (b*s)*(u*i*j) := by rw [ha,hr];ac_rfl
    _ ≤ (b*s)*(v*w*(m*m)) := by gcongr
    _ = b*v*w*m*m*s := by ac_rfl

lemma comp_three (ha : IsLocallyConstant A) (hh : DegreeThreeInjective A Ω)
    [Fintype U] :
    Nat.card (locTwo A Ω).ker * H₂ A Ω =
    h₂ A * Nat.card (HCThree A Ω) := by
  have h := card_surj (connectTwo A Ω) (last_surjective ha hh)
  rw [ltwo_order,local_two_exact] at h
  rw [h,← two_order,card_hom (locTwo A Ω)]
  ac_rfl

lemma surj_criterion {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (g : X →+ Y →+ CompactSupport.Circle) (hg : Function.Injective g)
    (hy : 0 < Nat.card Y ∧ Nat.card Y ≤ Nat.card X) : Function.Bijective g := by
  haveI := (Nat.card_pos_iff.mp hy.1).2
  haveI : Finite (Y →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero ((dual_order Y).trans_ne Nat.card_pos.ne')
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hg,
    le_antisymm (Nat.card_le_card_of_injective _ hg) ((dual_order Y).le.trans hy.2)⟩


def TopPairing {D : CompactSupport.Action G (Mu K p b)}
    (r : HCThree D Ω →+ CompactSupport.Circle) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : CompactSupport.Action G M),
    IsLocallyConstant A → (∀ x, p^b • x = (0:M)) → Function.Bijective (pair3 A D r)

def LocalProduct [Fintype U] (Ω : Places G U)
    (A : CompactSupport.Action G M) (B : CompactSupport.Action G N) : Prop :=
  ∃ m i j : ℕ, 0 < m ∧
    h₀ A * h₂ A * m = h₁ A * i ∧ h₀ B * h₂ B * m = h₁ B * j ∧
    H₁ A Ω * i * j ≤ H₂ A Ω * H₂ B Ω * (m*m)

lemma top_size [Finite M] [Finite N] (r : HCThree B Ω →+ CompactSupport.Circle)
    (h : Function.Bijective (pair3 A B r)) : Nat.card (HCThree A Ω) = h₀ (dual A B) := by
  haveI := Signed.finite_maps (M:=N) (T:=M)
  exact (dual_finiteness (AddEquiv.ofBijective _ h)).2

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrCupPerfect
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

open CompactSecond.FiniteRing.Detection

lemma both_of_perfect {X Y Z α β P : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup P]
    (a : α → X) (b : β → Y) (v : α → β → Z)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (e : X ≃+ P) (s : Z →+ CompactSupport.Circle)
    (f : Y →+ P →+ CompactSupport.Circle) (hf : Function.Bijective f)
    (h : ∀ x y, f (b y) (e (a x)) = s (v x y)) :
    Both a b v := by
  constructor
  · intro x hx
    apply e.injective
    rw [map_zero]
    apply Segment.detects
    apply AddMonoidHom.ext
    intro i
    obtain ⟨z,rfl⟩ := hf.2 i
    obtain ⟨y,rfl⟩ := hb z
    change f (b y) (e (a x)) = f (b y) 0
    rw [h,hx,map_zero,map_zero]
  intro y hy
  apply hf.1
  rw [map_zero]
  apply AddMonoidHom.ext
  intro p
  obtain ⟨z,rfl⟩ := e.surjective p
  obtain ⟨x,rfl⟩ := ha z
  rw [h,hy,map_zero];rfl

lemma pair3_eq (r : HCThree B Ω →+ CompactSupport.Circle)
    (i : invariants (dual A B)) (x : HCThree A Ω) :
    pair3 A B r i x = dualThree (trace_of_map r) A x i := by
  obtain ⟨y,rfl⟩ := Segment.onto _ _ x
  rw [pair3_apply,cov_apply,three_on_cycles];rfl

lemma tests_of_perfect {D : CompactSupport.Action G (Mu K p b)}
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
    (r : HCThree D Ω →+ CompactSupport.Circle)
    (h2 : Function.Bijective (dualCup (trace_of_map r) ha hd))
    (h3 : Function.Bijective (pair3 A D r)) : tests Ω ha hd := by
  constructor
  · exact both_of_perfect _ _ _ (Segment.onto _ _) (Segment.onto _ _)
      (Lim.identify (boundaries A Ω) (compactCycles A Ω))
      (shiftedTrace r) _ h2 (apply_two r ha hd)
  refine both_of_perfect _ _ _ (Segment.onto _ _) Function.surjective_id
    (Lim.identify (thirdBounds A Ω) (thirdCycles A Ω))
    (shiftedTrace r) _ h3 (fun x y ↦ ?_)
  rw [pair3_eq]
  exact apply_three (A:=A) r x y


end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrCupProjection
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

variable {y : cocycles (dual A B)}
    {t : thirdCycles B Ω} {F : G → G → M × N} {Z : LocalOne Ω (M × N)}

def fstCo (F : G → G → M × N) (Z : LocalOne Ω (M × N)) : Cochain Ω M :=
  (fun g h ↦ (F g h).1,fun v g ↦ (Z v g).1)

lemma proj_cycle (hf : LC₂ F) (hz : ∀ i, IsLocallyConstant (Z i))
    (h : pushThree (AddMonoidHom.inr M N) t.val = dCompact (extAct y) Ω F Z) :
    CompactSupport.Cycle A Ω (fstCo F Z) := by
  refine ⟨hf.comp Prod.fst,fun i ↦ (hz i).comp Prod.fst,?_,?_⟩
  · intro g k l
    exact (congrArg (fun u : Third Ω (M × N) ↦ (u.1 g k l).1) h).symm
  intro i g k
  exact (sub_eq_zero.mp (show (fstCo F Z).1 (Ω.i i g) (Ω.i i k) -
    d₁ (A.comp (Ω.i i)) ((fstCo F Z).2 i) g k = 0 from
    (congrArg (fun u : Third Ω (M × N) ↦ (u.2 i g k).1) h).symm)).symm

lemma snd_co (h : pushThree (AddMonoidHom.inr M N) t.val = dCompact (extAct y) Ω F Z) :
    t.val - Lim.rightCup A Ω y.val (fstCo F Z) =
    dCompact B Ω (fun g k ↦ (F g k).2) (fun i g ↦ (Z i g).2) := by
  apply Prod.ext
  · funext g k l
    have h₁ := congrArg (fun u : Third Ω (M × N) ↦ (u.1 g k l).2) h
    change t.val.1 g k l - y.val g (A g (F k l).1) = _
    change t.val.1 g k l = (d₂ (extAct y) F g k l).2 at h₁
    rw [h₁]
    dsimp only [dCompact,d₂,ext_eq,Prod.snd_sub,Prod.snd_add]
    abel
  funext i g k
  have h₂ := congrArg (fun u : Third Ω (M × N) ↦ (u.2 i g k).2) h
  change t.val.2 i g k - (-y.val (Ω.i i g) (A (Ω.i i g) (Z i k).1)) = _
  change t.val.2 i g k = (F (Ω.i i g) (Ω.i i k) - d₁ ((extAct y).comp (Ω.i i)) (Z i) g k).2 at h₂
  rw [h₂]
  dsimp only [dCompact,d₁,MonoidHom.comp_apply,ext_eq,Prod.snd_sub,Prod.snd_add]
  abel


lemma inc_injective (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (r : HCThree B Ω →+ CompactSupport.Circle) (hr : Function.Injective r)
    (h : dualCup (trace_of_map r) ha hb (qOne _ y) = 0) :
    Function.Injective (cov Ω (inc y)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨t,rfl⟩ := Segment.onto _ _ x
  rw [cov_apply] at hx
  obtain ⟨F,hF,Z,hZ,he⟩ := (zero_iff _).mp hx
  have hc := proj_cycle (y:=y) (t:=t) hF hZ he
  let a : compactCycles A Ω := ⟨_,hc⟩
  let w : thirdCycles B Ω := ⟨_,Lim.right_cycle ha hb hc y.prop⟩
  have h₁ : qThree B Ω t = qThree B Ω w := by
    apply (same_iff _ _).mpr
    exact ⟨fun g k ↦ (F g k).2,hF.comp Prod.snd,fun i g ↦ (Z i g).2,fun i ↦ (hZ i).comp Prod.snd,
      snd_co (y:=y) (t:=t) he⟩
  rw [h₁]
  apply hr
  rw [map_zero]
  have e := DFunLike.congr_fun h (qc _ _ a)
  rw [dualCup_apply] at e
  change r (qThree _ _ ⟨_,compact_product ha hb hc y.prop⟩) = 0 at e
  rwa [Lim.same_class ha hb hc y.prop] at e

lemma cup_injective (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (r : HCThree B Ω →+ CompactSupport.Circle) (hr : Function.Injective r)
    (hi : Function.Injective (pair3 B B r))
    (hs : ∀ y : cocycles (dual A B), Function.Surjective (pair3 (extAct y) B r)) :
    Function.Injective (dualCup (trace_of_map r) ha hb) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨y,rfl⟩ := Segment.onto _ _ z
  have hi' := inc_injective ha hb r hr hz
  obtain ⟨s,he⟩ := (Module.Baer.of_divisible CompactSupport.Circle).extension_property_addMonoidHom
    (cov Ω (inc y)) hi' r
  obtain ⟨j,rfl⟩ := hs y s
  let k := j.val.comp (AddMonoidHom.inr M N)
  have hk : LocalRank.Equivariant B B k := fun g x ↦
    (congrArg j.val (inc y g x)).trans (inv_equivariant j g _)
  have e : (⟨k,fixed_of_eq hk⟩ : invariants (dual B B)) = identityAt B := by
    apply hi
    apply AddMonoidHom.ext
    intro x
    change r (cov Ω hk x) = r (cov Ω (i:=AddMonoidHom.id N) (B:=B) (A:=B)
      (fun _ _ ↦ rfl) x)
    rw [cov_id,← cov_comp (inc y) (j:=j.val) (inv_equivariant j) hk]
    exact DFunLike.congr_fun he x
  exact splits y j (fun n ↦ DFunLike.congr_fun (congrArg Subtype.val e) n)



end Fibre

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCupRadical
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

lemma strict_orthogonal (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (r : HCThree B Ω →+ CompactSupport.Circle) (y : Segment.HOne (dual A B))
    (hy : locOne _ Ω y = 0) (x : HcTwo A Ω) (hx : toOrdinary A Ω x = 0) :
    dualCup (trace_of_map r) ha hb y x = 0 := by
  obtain ⟨a,rfl⟩ := Segment.onto _ _ y
  rw [locOne_strict,strict_iff] at hy
  choose j hj using hy.2
  rw [← AddMonoidHom.mem_ker,compact_two_exact] at hx
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := localOne_onto _ _ z
  rw [connectOne_apply,dualCup_apply]
  let t := includeOne A Ω u
  change r (qThree _ _ ⟨_,compact_product ha hb t.prop a.prop⟩) = 0
  rw [Lim.same_class ha hb t.prop a.prop]
  refine (congrArg r ((zero_iff _).mpr ?_)).trans (map_zero _)
  refine ⟨0,IsLocallyConstant.const _,fun i g ↦ j i ((u i).val g),
    fun i ↦ (u i).prop.1.comp (j i),Prod.ext ?_ ?_⟩
  · funext g k l
    change a.val g (A g 0) = d₂ B 0 g k l
    simp [d₂]
  funext i g k
  have e : a.val (Ω.i i g) = dual A B (Ω.i i g) (j i) - j i := (congrFun (hj i) g).symm
  change -a.val (Ω.i i g) (A (Ω.i i g) ((u i).val k)) =
    (0:N) - d₁ (B.comp (Ω.i i)) (fun t ↦ j i ((u i).val t)) g k
  rw [e,AddMonoidHom.sub_apply,dual_eval,d₁, Z₁.rule (u i).prop,map_add]
  simp only [MonoidHom.comp_apply]
  abel

lemma bound_by_image {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite Z]
    (f : X →+ Z) (g : Y → (X →+ CompactSupport.Circle)) (hg : Function.Injective g)
    (h : ∀ y x, f x = 0 → g y x = 0) :
    Nat.card Y ≤ Nat.card f.range := by
  let t : Y → f.range →+ CompactSupport.Circle := fun y ↦
    f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
      ⟨g y,fun x hx ↦ h y x (congrArg Subtype.val
        (show f.rangeRestrict x = 0 from hx))⟩
  have hi : Function.Injective t := by
    intro x y e
    apply hg
    apply AddMonoidHom.ext
    intro z
    have h₀ := DFunLike.congr_fun e (f.rangeRestrict z)
    simpa [t] using h₀
  haveI : Finite (f.range →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero ((dual_order f.range).trans_ne Nat.card_pos.ne')
  exact (Nat.card_le_card_of_injective _ hi).trans_eq (dual_order f.range)


lemma strict_bound [Finite (HTwo A)] (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (r : HCThree B Ω →+ CompactSupport.Circle)
    (h : Function.Injective (dualCup (trace_of_map r) ha hb)) :
    Nat.card (locOne (dual A B) Ω).ker ≤ Nat.card (locTwo A Ω).ker := by
  rw [global_two_exact]
  exact bound_by_image (toOrdinary A Ω)
    (fun x : (locOne (dual A B) Ω).ker ↦ dualCup (trace_of_map r) ha hb x.val)
    (h.comp Subtype.val_injective)
    (fun x ↦ strict_orthogonal ha hb r x.val x.prop)

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCupCompare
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

variable {D : CompactSupport.Action G (Mu K p b)}
    {r : HCThree D Ω →+ CompactSupport.Circle}

lemma TopPairing.first [Finite M] (h : TopPairing r) (hr : Function.Injective r)
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D) (hm : ∀ x : M, p^b • x = 0) :
    Function.Injective (dualCup (trace_of_map r) ha hd) := by
  haveI := finite_mu K p b
  have hn : ∀ n : Mu K p b, p^b • n = 0 := fun n ↦ Subtype.ext n.prop
  exact cup_injective ha hd r hr (h _ D hd hn).1 (fun y ↦
    (h _ (extAct y) (ext_lc y ha hd) (fun x ↦ Prod.ext (hm x.1) (hn x.2))).2)

lemma TopPairing.compare [Finite M] (h : TopPairing r) (hr : Function.Injective r)
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D) (hm : ∀ x : M, p^b • x = 0)
    (hs : Signed.Bounded (dual A D)) (hs' : Signed.Bounded (dual (dual A D) D)) :
    Nat.card (locOne A Ω).ker ≤ Nat.card (locTwo (dual A D) Ω).ker := by
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  haveI := hs.two
  haveI := hs'.one
  haveI : Finite (Segment.HOne (dual (dual A D) D)) :=
    Finite.of_surjective _ (Segment.onto _ _)
  refine le_trans ?_ (strict_bound (dual_lc ha hd) hd r
    (h.first hr (dual_lc ha hd) hd (annDual M)))
  let m : (locOne A Ω).ker → (locOne (dual (dual A D) D) Ω).ker := fun x ↦
    ⟨oneClass (dbl_equiv A D) x.val,oneClass_local _ x.val x.prop⟩
  exact Nat.card_le_card_of_injective m (fun _ _ e ↦ Subtype.ext
    (oneClass_inj (dbl_equiv A D) (bidual K hm) (congrArg Subtype.val e)))



lemma TopPairing.tests [Fintype U] [Finite M] (h : TopPairing r) (hr : Function.Injective r)
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D) (hm : ∀ x : M, p^b • x = 0)
    (hf : Signed.Bounded A) (hs : Signed.Bounded (dual A D))
    (hs' : Signed.Bounded (dual (dual A D) D))
    (hi : DegreeThreeInjective A Ω) (hi' : DegreeThreeInjective (dual A D) Ω)
    (hc : LocalProduct Ω A (dual A D))
    (hl : 0 < H₁ A Ω) (hl' : 0 < H₂ (dual A D) Ω) :
    CompactSecond.FiniteRing.Detection.tests Ω ha hd := by
  haveI := finite_mu K p b
  haveI := Signed.finite_maps (M:=↥(Mu K p b)) (T:=M)
  haveI := hf.two
  haveI := hf.one
  haveI : Finite (Segment.HOne A) := Finite.of_surjective _ (Segment.onto _ _)
  have ha₃ := h M A ha hm
  have hd₃ := h _ (dual A D) (dual_lc ha hd) (annDual M)
  refine tests_of_perfect ha hd r (surj_criterion _ (h.first hr ha hd hm) ?_) ha₃
  have he := comp_three (dual_lc ha hd) hi'
  rw [top_size r hd₃,← fix_order (dbl_equiv A D) (bidual K hm)] at he
  have ho := cone_orders ha hi
  rw [← strict_order,top_size r ha₃] at ho
  obtain ⟨m,i,j,hp,hm₁,hm₂,ht⟩ := hc
  have h₂A : 0 < h₂ A := by rw [← two_order]; exact Nat.card_pos
  exact cancel_order hm₁ hm₂ ht (h.compare hr ha hd hm hs hs') ho he
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.card_pos hl) h₂A) Nat.card_pos) hl' hp



end Fibre

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrCupDimension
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

open Journal Journal.Poitou Signed Signed.Complete AlgebraicUnits

def standard (d : FiniteReciprocity.{u}) (v : Place K) : Poitou.LocalInvariant v :=
  ⟨(LocalBrauer.invariant (R:=O v) d).choose,(LocalBrauer.invariant (R:=O v) d).choose_spec⟩

lemma dimension (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] :
    Poitou.LocalDimension K p := by
  intro v b hb M _ _ A ha hm c hc he
  let V := marks (GK (FractionRing (O v))) (Dvr.degree (O v) p)
  haveI : CompactSpace (GK (FractionRing (O v))) :=
    compact_galois (K:=FractionRing (O v))
  have ht : TameAt V p := by
    intro H _ ho Q _ _ π hπ _ hp T _ _ D hT
    obtain ⟨h,r⟩ := subgroup_tame (R:=O v) d ho π hπ hp D hT
    exact induce ho (hπ.comp D) h r
  let s : GK (FractionRing (O v)) →* PUnit.{1} := 1
  have hs : Subfields V p 1 s := by
    refine ⟨IsLocallyConstant.const 1,by rw [Nat.card_unique];exact Nat.coprime_one_right _,?_⟩
    intro H ho _
    exact ⟨marks H (Dvr.degree (O v) p * H.index),(fun y => nomatch y),
      Complete.family (R:=O v) d ho⟩
  exact (hs.euler (Complete.marked _ _ _ _) ht hb).2 M A ha hm c hc he (fun y ↦ nomatch y)

lemma bounded_local (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b) [Finite M]
    {A : CompactSupport.Action (decomp w) M} (ha : IsLocallyConstant A)
    (hm : ∀ m : M, p^b • m = 0) : Bounded A := by
  let e := (chart_exists hw).some.onto hw
  exact (along e ha
    (local_euler (R:=O v) d p hb M (A.comp e.toMonoidHom) (ha.comp_continuous e.continuous) hm).1).1


lemma lift_local (d : FiniteReciprocity.{u}) (hw : Above w v) (hb : 0 < b)
    [Finite M] {A : CompactSupport.Action (decomp w) M}
    {B : CompactSupport.Action (decomp w) N} (ha : IsLocallyConstant A)
    (hm : ∀ m : M, p^b • m = 0) {j : M →+ N} (hj : LocalRank.Equivariant A B j)
    (hs : Function.Surjective j) : Function.Surjective (down hj) := by
  let e := (chart_exists hw).some.onto hw
  have h : Poitou.NoThree (subaction j hj) := by
    let W := subaction j hj
    intro c hc he
    let y := fun g k l ↦ c (e g) (e k) (e l)
    have hy : LC₃ y := hc.comp_continuous ((e.continuous.comp continuous_fst).prodMk
      ((e.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
       (e.continuous.comp (continuous_snd.comp continuous_snd))))
    obtain ⟨f,hf,hf'⟩ := dimension d p v b hb _ (W.comp e.toMonoidHom)
      ((sub_lc j hj ha).comp_continuous e.continuous)
      (fun x ↦ Subtype.ext (hm x.val)) y hy (by
        intro g k l m
        simpa only [d₃,y,map_mul,MonoidHom.comp_apply] using he (e g) (e k) (e l) (e m))
    refine ⟨fun g k ↦ f (e.symm g) (e.symm k),
      hf.comp_continuous ((e.symm.continuous.comp continuous_fst).prodMk
        (e.symm.continuous.comp continuous_snd)),?_⟩
    funext g k l
    have h' := congrFun (congrFun (congrFun hf' (e.symm g)) (e.symm k)) (e.symm l)
    simpa only [d₂,y,map_mul,MonoidHom.comp_apply,show e.toMonoidHom (e.symm g) = g from e.apply_symm_apply _,
      ContinuousMulEquiv.apply_symm_apply,W] using h'
  intro x
  obtain ⟨z,rfl⟩ := Segment.onto _ _ x
  obtain ⟨y,hy⟩ := obstruction j hj ha h z (fun g k ↦ hs _)
  refine ⟨qTwo _ y,?_⟩
  rw [down_apply]
  exact congrArg (qTwo _) (Subtype.ext (funext fun g ↦ funext (hy g)))

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrCupContext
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

structure Context (K G U : Type u) [Field K] [NumberField K] [Group G]
    [TopologicalSpace G] (p b : ℕ) [Fact p.Prime] where
  d : FiniteReciprocity.{u}
  t : RealBase K
  law : Signed.Earth.GlobalLaw.{u} p
  S : Set (Place K)
  hs : S.Finite
  hp : ContainsP S p
  R : Infinity K
  f : U → Place K ⊕ R.W
  hf : Invariants.Enumeration S R f
  H : U → Subgroup (GK K)
  sites : ∀ i, Site R (f i) (H i)
  π : GK K →* G
  q : Restricted S π
  e : G →* ℤ_[p]
  levels : BUFM.Induction.FiniteLevels e
  eq : ∀ g, e (π g) = cyclotomic K p g
  hb : 0 < b

namespace Context
variable (C : Context K G U p b)
abbrev localities := collection C.H C.q.quotient.continuous
abbrev W := Tate K C.e b
lemma smooth : IsLocallyConstant C.W := scale_lc (C.levels b)
lemma compatible : KRam.Compatible C.π C.W := Last.tate_compatible C.eq b

def labels : C.S ⊕ C.R.W ≃ U :=
  (Equiv.sumCongr (Equiv.refl _) (Last.rwIndex C.t C.R).symm).trans
    (Last.reindex C.t C.hf)

lemma labels_fin (v : C.S) : C.f (C.labels (.inl v)) = .inl v.val :=
  Last.reindex_apply C.t C.hf (.inl v)

lemma labels_inf (i : C.R.W) : C.f (C.labels (.inr i)) = .inr i := by
  change C.f (Last.reindex C.t C.hf (.inr ((Last.rwIndex C.t C.R).symm i))) = _
  rw [Last.reindex_apply C.t C.hf,Sum.map_inr,Equiv.apply_symm_apply]

lemma at_finite (v : C.S) : ∃ w, Above w v.val ∧ C.H (C.labels (.inl v)) = decomp w := by
  have h := C.sites (C.labels (.inl v))
  rw [C.labels_fin] at h
  generalize C.H (C.labels (.inl v)) = J at h ⊢
  cases h with
  | finite _ w hw => exact ⟨w,hw,rfl⟩

lemma at_infinite (i : C.R.W) :
    C.H (C.labels (.inr i)) = (C.R.lift i).subgroup := by
  have h := C.sites (C.labels (.inr i))
  rw [C.labels_inf] at h
  generalize C.H (C.labels (.inr i)) = J at h ⊢
  cases h
  rfl

lemma degrees [Fintype C.S] : ∑ v : C.S, localDegree p v.val = Module.finrank ℚ K := by
  let L : Primes.Catalogue C.S C.S :=
    ⟨Equiv.refl _,fun v ↦ (prime_above v.val).choose,fun v ↦
      (prime_above v.val).choose_spec,C.R⟩
  exact (sum_localDegree L C.hp).trans (Sites.embeddings C.R)

end Context


namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
include C in
lemma bounded [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    Signed.Bounded A := by
  exact ((C.law.all C.hs C.hp C.q (Signed.Earth.realSystem C.R) C.hb).1 M A ha hm).1

lemma high [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    DegreeThreeInjective A C.localities :=
  degree_three_collection C.law.three C.hs C.hp C.q (R:=C.R)
    (fun i ↦ ⟨_,C.at_infinite i⟩) C.hb ha hm

lemma connect_surj [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    Function.Surjective (connectTwo A C.localities) :=
  last_surjective ha (C.high ha hm)

lemma arch_order [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    h₀ A * h₂ A * Nat.card M ^ Module.finrank ℚ K =
    h₁ A * ∏ i, h₀ (A.comp (atReal C.π C.R i)) :=
  C.law.euler.global _ C.hs C.hp C.R C.π C.q b C.hb M A ha hm

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end






end


-- BrCupArchCriteria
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

open AtReal

def note (z : ZTwo A) (c : G) : M := z.val c c - A c (z.val 1 1)

lemma note_fixed {c : G} (hc : Involution c) (z : ZTwo A) :
    A c (note z c) = note z c :=
  (mem_invariants _).mp (difference hc (show z.val ∈ second A from z.prop.2)) c

lemma note_zero [DiscreteTopology G] {c : G} (hc : Involution c)
    {z : ZTwo A} {m : M} (e : note z c = m + A c m) : qTwo A z = 0 := by
  let f (g : G) := if g = 1 then z.val 1 1 else z.val 1 1 + m
  have hz : z.val ∈ second A := z.prop.2
  apply (zero_iff _).mpr
  refine ⟨f,.of_discrete _,?_⟩
  funext g k
  rcases hc.split g with hg|hg <;> subst g
  · rw [left_unit hz,d₁,one_mul,map_one,AddMonoid.End.one_apply,add_sub_cancel_right]
    simp only [f,if_true]
  rcases hc.split k with hk|hk <;> subst k
  · rw [right_unit hz,d₁,mul_one,add_sub_cancel_left]
    simp only [f,if_true]
  rw [d₁,hc.square,show f c = z.val 1 1 + m from if_neg hc.ne,
    show f 1 = z.val 1 1 from if_pos rfl,map_add]
  unfold note at e
  exact (sub_eq_iff_eq_add.mp e).trans (by abel)

lemma note_compare [DiscreteTopology G] {c : G} (hc : Involution c)
    {x z : ZTwo A} {m : M} (e : note x c - note z c = m + A c m) :
    qTwo A x = qTwo A z := by
  rw [← sub_eq_zero,← map_sub]
  apply note_zero hc (m:=m)
  change (x.val c c - z.val c c) - A c (x.val 1 1 - z.val 1 1) = _
  rw [← e,map_sub]
  unfold note
  abel


namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
abbrev archIndex (v : NumberField.InfinitePlace K) :=
  C.labels (.inr ((Sites.archimedean C.R).symm v))

def conj (v : NumberField.InfinitePlace K) : C.localities.D (C.archIndex v) := by
  let i := (Sites.archimedean C.R).symm v
  refine ⟨C.R.c i,?_⟩
  change C.R.c i ∈ C.H (C.labels (.inr i))
  rw [C.at_infinite]
  exact (C.R.lift i).generator.prop

lemma invol (v : NumberField.InfinitePlace K) : Involution (C.conj v) := by
  let i := (Sites.archimedean C.R).symm v
  have hc := real_generator (C.R.lift i)
  refine ⟨fun he ↦ hc.ne (Subtype.ext (by have heq := congrArg Subtype.val he; exact heq)),
    Subtype.ext (by have heq := congrArg Subtype.val hc.square; exact heq),?_⟩
  intro g
  have h : g.val ∈ (C.R.lift i).subgroup := by rw [← C.at_infinite]; exact g.prop
  rcases hc.split ⟨g.val,h⟩ with e|e
  · exact .inl (Subtype.ext (by have heq := congrArg Subtype.val e; exact heq))
  exact .inr (Subtype.ext (by have heq := congrArg Subtype.val e; exact heq))

lemma discrete (v : NumberField.InfinitePlace K) :
    DiscreteTopology (C.localities.D (C.archIndex v)) := by
  let i := (Sites.archimedean C.R).symm v
  change DiscreteTopology (C.H (C.labels (.inr i)))
  rw [C.at_infinite]
  exact discrete_real _

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCupArchLift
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

open Signed
variable {W : Marks G} {D : CompactSupport.Action G L}
    {i : M →+ N} {q : N →+ L}

lemma ev_push (W : Marks G) (hi : LocalRank.Equivariant A B i) (y : W.Y) (z : ZTwo A) :
    (W.eval y (LocalRank.push hi z)).val = i (W.eval y z).val := by
  change i (z.val (W.t y) (W.t y)) - B (W.t y) (i (z.val 1 1)) =
    i (z.val (W.t y) (W.t y) - A (W.t y) (z.val 1 1))
  rw [map_sub,hi]

lemma trace_push (W : Marks G) (hi : LocalRank.Equivariant A B i) (y : W.Y) (m : M) :
    W.trace B y (i m) = i (W.trace A y m) := by
  rw [Marks.trace,Marks.trace,map_add,hi]

lemma mark_lift (hn : ∀ y, W.t y ≠ 1)
    (s : Signed.Sequence A B D i q) (ha : High W A) (hd : W.Onto D)
    (t : ∀ y, W.plus B y) :
    ∃ x : ZTwo B, ∀ y, ∃ m, q ((W.eval y x).val - (t y).val) = W.trace D y m := by
  obtain ⟨z,hz⟩ := hd (fun y ↦ s.fixedMap W y (t y))
  obtain ⟨a,ea⟩ := s.lift_of_high W ha z (by
    intro y
    obtain ⟨m,hm⟩ := hz y (hn y)
    obtain ⟨n,rfl⟩ := s.sur m
    refine ⟨t y + ⟨_,W.trace_mem B y n⟩,?_⟩
    change q ((t y).val + W.trace B y n) = _
    rw [map_add,← trace_push W s.right]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hm).symm)
  obtain ⟨x,rfl⟩ := Segment.onto _ _ a
  rw [down_apply] at ea
  refine ⟨x,fun y ↦ ?_⟩
  obtain ⟨m,hm⟩ := W.eval_zero (LocalRank.push s.right x - z)
    (by rw [map_sub,ea,sub_self]) y
  rw [map_sub,AddSubgroup.coe_sub,ev_push] at hm
  obtain ⟨n,h'⟩ := hz y (hn y)
  refine ⟨m+n,?_⟩
  change (W.eval y z).val - q (t y).val = _ at h'
  rw [map_sub,← sub_add_sub_cancel _ (W.eval y z).val,hm,h']
  simp only [Marks.trace,map_add]
  abel


lemma mark_step (hn : ∀ y, W.t y ≠ 1) (s : Signed.Sequence A B D i q)
    (ha : High W A) (ho : W.Onto A) (hd : W.Onto D) : W.Onto B := by
  intro t
  obtain ⟨x,hx⟩ := mark_lift hn s ha hd t
  have lift (y : W.Y) :
      ∃ u : W.plus A y, ∃ n : N, i u.val =
        (W.eval y x).val - (t y).val - W.trace B y n := by
    obtain ⟨m,hm⟩ := hx y
    obtain ⟨n,rfl⟩ := s.sur m
    let v : W.plus B y := W.eval y x - t y - ⟨_,W.trace_mem B y n⟩
    have hv : q v.val = 0 := by
      change q ((W.eval y x).val - (t y).val - W.trace B y n) = 0
      rw [map_sub,hm,trace_push W s.right,sub_self]
    obtain ⟨u,hu⟩ := (s.seq _).mp hv
    exact ⟨⟨u,(W.plus_iff _ _ _).mpr (s.inj (by
      rw [s.left,hu]; exact (W.plus_iff _ _ _).mp v.prop))⟩,n,hu⟩
  choose u n hu using lift
  obtain ⟨z,hz⟩ := ho u
  refine ⟨x - LocalRank.push s.left z,fun y hy ↦ ?_⟩
  obtain ⟨m,hm⟩ := hz y hy
  refine ⟨n y - i m,?_⟩
  have e := congrArg i hm
  rw [map_sub,hu,← trace_push W s.left] at e
  rw [map_sub,AddSubgroup.coe_sub,ev_push]
  rw [show W.trace B y (n y - i m) = W.trace B y (n y) - W.trace B y (i m) by
    simp only [Marks.trace,map_sub]; abel,← e]
  abel

lemma all_marked (hn : ∀ y, W.t y ≠ 1) (ho : Marked W p 1)
    (h : AllHigh W p 1) (hb : 0 < b) : Marked W p b := by
  induction b, hb using Nat.le_induction with
  | base => exact ho
  | succ b hb ih =>
    intro M _ _ A ha hm
    obtain ⟨N,iN,fN,L,iL,fL,B,D,i,q,t,hB,hD,hn',hl⟩ := p_extension A ha hm
    exact mark_step hn t (higher ho h hb _ _ hB hn') (ih _ _ hB hn') (ho _ _ hD hl)

namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
def arch : Marks G := (Signed.Earth.realSystem C.R).marks C.π

lemma at_arch (v : NumberField.InfinitePlace K) :
    C.arch.t v = C.π (C.R.c ((Sites.archimedean C.R).symm v)) := rfl

lemma nontrivial_arch (v : NumberField.InfinitePlace K) : C.arch.t v ≠ 1 := by
  rw [C.at_arch]
  let j := (Sites.archimedean C.R).symm v
  have h : cyclotomic K p (C.R.c j) = -1 := (C.R.lift j).cyclo p
  intro e
  have he := C.eq (C.R.c j)
  change C.π (C.R.c j) = 1 at e
  rw [h,e,map_one] at he
  exact two_ne_zero ((one_add_one_eq_two.symm).trans (eq_neg_iff_add_eq_zero.mp he))

lemma real_onto [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    C.arch.Onto A :=
  all_marked C.nontrivial_arch
    (C.law.over C.hs C.hp C.q (Signed.Earth.realSystem C.R)).1
    (C.law.all C.hs C.hp C.q (Signed.Earth.realSystem C.R) (b:=1) (by decide)).2 C.hb
    M A ha hm

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCupArchTuple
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

lemma arch_tuple [Finite M] (ha : IsLocallyConstant A) (hm : ∀ m : M, p^b • m = 0)
    (x : LTwo A C.localities) :
    ∃ a : HTwo A, ∀ i : C.R.W,
      locTwo A C.localities a (C.labels (.inr i)) = x (C.labels (.inr i)) := by
  obtain ⟨w,rfl⟩ := localTwo_onto _ _ x
  let F (v : NumberField.InfinitePlace K) := note (w (C.archIndex v)) (C.conj v)
  have h (v) : F v ∈ C.arch.plus A v :=
    (C.arch.plus_iff A v _).mpr (note_fixed (C.invol v) (w (C.archIndex v)))
  obtain ⟨z,hz⟩ := C.real_onto ha hm (fun v ↦ ⟨F v,h v⟩)
  refine ⟨qTwo _ z,?_⟩
  rw [locTwo_apply]
  intro i
  obtain ⟨v,rfl⟩ := (Sites.archimedean C.R).symm.surjective i
  letI := C.discrete v
  obtain ⟨m,hm⟩ := hz v (C.nontrivial_arch v)
  apply note_compare (C.invol v) (x:=resTwo _ C.localities z (C.archIndex v))
    (z:=w (C.archIndex v)) (m:=m)
  change z.val (C.arch.t v) (C.arch.t v) - A (C.arch.t v) (z.val (C.localities.i (C.archIndex v) 1) (C.localities.i (C.archIndex v) 1)) - F v =
    C.arch.trace A v m
  rw [map_one]
  exact hm

lemma finite_supported [Finite M] (ha : IsLocallyConstant A) (hm : ∀ m : M, p^b • m = 0)
    (x : HCThree A C.localities) :
    ∃ y : LTwo A C.localities, connectTwo A C.localities y = x ∧
      ∀ i : C.R.W, y (C.labels (.inr i)) = 0 := by
  obtain ⟨z,rfl⟩ := C.connect_surj ha hm x
  obtain ⟨a,ha'⟩ := C.arch_tuple ha hm z
  refine ⟨z - locTwo A C.localities a,?_,fun i ↦ sub_eq_zero.mpr (ha' i).symm⟩
  have he : locTwo A C.localities a ∈ (connectTwo A C.localities).ker := by
    rw [local_two_exact]
    exact ⟨a,rfl⟩
  rw [map_sub, AddMonoidHom.mem_ker.mp he, sub_zero]

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrCupNatural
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

variable {j : M →+ N}

lemma local_eq (hi : LocalRank.Equivariant A B j) (Ω : Places G U) (i : U) :
    LocalRank.Equivariant (A.comp (Ω.i i)) (B.comp (Ω.i i)) j :=
  fun g ↦ hi (Ω.i i g)

def atTwo (Ω : Places G U) (hi : LocalRank.Equivariant A B j) :
    LTwo A Ω →+ LTwo B Ω where
  toFun y i := down (local_eq hi Ω i) (y i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

lemma atTwo_val (hi : LocalRank.Equivariant A B j) (z : LZTwo A Ω) :
    atTwo Ω hi (localTwo A Ω z) =
      localTwo B Ω (fun i ↦ LocalRank.push (local_eq hi Ω i) (z i)) :=
  funext fun i ↦ down_apply (local_eq hi Ω i) _

lemma connect_natural (hi : LocalRank.Equivariant A B j) (x : LTwo A Ω) :
    cov Ω hi (connectTwo A Ω x) = connectTwo B Ω (atTwo Ω hi x) := by
  obtain ⟨y,rfl⟩ := localTwo_onto _ _ x
  rw [atTwo_val,connectTwo_apply,connectTwo_apply,cov_apply]
  apply congrArg
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext g h k
  exact map_zero _


namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
lemma lift_fin [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0)
    (hj : LocalRank.Equivariant A B j) (hs : Function.Surjective j) (v : C.S) :
    Function.Surjective (down (local_eq hj C.localities (C.labels (.inl v)))) := by
  let F := fun J : Subgroup (GK K) ↦
    @LocalRank.down J _ _ _ _ _ _ _ (A.comp (C.π.comp J.subtype))
      (B.comp (C.π.comp J.subtype)) j (fun g ↦ hj (C.π g.val))
  change Function.Surjective (F (C.H (C.labels (.inl v))))
  obtain ⟨w,hw,e⟩ := C.at_finite v
  rw [e]
  exact lift_local C.d hw C.hb
    (A:=A.comp (C.π.comp (decomp w).subtype))
    (B:=B.comp (C.π.comp (decomp w).subtype))
    (ha.comp_continuous (C.q.quotient.continuous.comp continuous_subtype_val))
    hm (fun _ ↦ hj _) hs

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end



end
