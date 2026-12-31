import CoreBatch19152
import CoreBatch10380
import BUFM.ChosenView
import CoreBatch00201
import CoreBatch00300
import CoreBatch10888
import CoreBatch10454
import CoreBatch00737
import BUFM.RealOrigin
import CoreBatch10893
import CoreBatch10626


-- GrunLayer
section



/-! # One prime-degree layer with auxiliary splitting -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

def Splits (U : Subgroup (GK K)) (S : Set (Place K)) : Prop :=
  ∀ t ∈ S, ∀ l : RootIdeal K, Above l t → decomp l ≤ U

def RealSplit (U : Subgroup (GK K)) : Prop :=
  ∀ {σ : K →+* ℂ} {s : GK K}, RealLift σ s → s ∈ U

variable {v : Place K} {w : RootIdeal K} {C : Type u} [CommGroup C] [Fintype C]
    [hp : Fact (Nat.card C).Prime]

theorem firstLayer (hw : Above w v) (hS : S.Finite) (hv : v ∉ S)
    (f : decomp w →* C) (hf : IsLocallyConstant f) (sf : Surjective f) :
    ∃ g : GK K →* C, IsLocallyConstant g ∧ RealSplit g.ker ∧ Splits g.ker S ∧
      (∀ x : decomp w, g x.val = 1 ↔ f x = 1) ∧ Surjective (g.comp (decomp w).subtype) := by
  let T := insert v S
  let j : T := ⟨v,Set.mem_insert _ _⟩
  letI : Fintype T := (hS.insert v).fintype
  haveI : Nonempty T := ⟨j⟩
  have aux (i : T) : ∃ (l : RootIdeal K) (a : decomp l →* C), Above l i.val ∧
      IsLocallyConstant a ∧ (Surjective a ∨ a = 1) ∧
      ∀ g : GK K →* C, (∀ x : decomp l, g x.val = 1 ↔ a x = 1) →
      (i = j → ∀ x : decomp w, g x.val = 1 ↔ f x = 1) ∧
      (i.val ∈ S → ∀ l' : RootIdeal K, Above l' i.val → decomp l' ≤ g.ker) := by
    by_cases e : i = j
    · subst i
      exact ⟨w,f,hw,hf,Or.inl sf,fun _ eq ↦ ⟨fun _ ↦ eq,fun h ↦ (hv h).elim⟩⟩
    obtain ⟨l,hl⟩ := prime_above i.val
    refine ⟨l,1,hl,IsLocallyConstant.const 1,Or.inr rfl,fun g eq ↦
      ⟨fun he ↦ (e he).elim,fun _ l' hl' x hx ↦ ?_⟩⟩
    obtain ⟨b,hb,h⟩ := Completions.move_test hl hl' hx
    exact (h _ g.normal_ker).mpr ((eq ⟨b,hb⟩).mpr rfl)
  choose W a h using aux
  obtain ⟨g,hg,r,b⟩ := prescribe W (fun i ↦ (h i).1) a (fun i ↦ (h i).2.1)
    (fun i ↦ (h i).2.2.1)
  have e := ((h j).2.2.2 g (b j)).1 rfl
  refine ⟨g,hg,r,fun t ht ↦ ?_,e,?_⟩
  · let i : T := ⟨t,Set.mem_insert_of_mem _ ht⟩
    exact ((h i).2.2.2 g (b i)).2 ht
  · haveI : IsSimpleGroup C := isSimpleGroup_of_prime_card rfl
    let u := g.comp (decomp w).subtype
    apply MonoidHom.range_eq_top.mp
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal u.range inferInstance).resolve_left fun h0 ↦ ?_
    obtain ⟨c,hc⟩ := exists_ne (1 : C)
    obtain ⟨x,hx⟩ := sf c
    have hm : u x ∈ u.range := ⟨x,rfl⟩
    rw [h0,Subgroup.mem_bot] at hm
    exact hc (hx.symm.trans ((e x).mp hm))


end BUFM.PositiveBG.Grunwald
end

end


-- GrunCore
section


/-! # Passage to the Galois closure under complete local generation -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function

variable {G : Type u} [Group G] {H : Type v} [Group H] {A : Type w} [CommGroup A]

theorem derivedAnti (G : Type u) [Group G] : Antitone (derivedSeries G) := by
  apply antitone_nat_of_succ_le
  intro n
  haveI := derivedSeries_normal G n
  rw [derivedSeries_succ]
  exact Subgroup.commutator_le_left _ _

theorem derivedCore (ι : H →* G) (g : G →* A) (e : ι.range = g.ker)
    (U : Subgroup H) {n : ℕ} (h : derivedSeries H n ≤ U) :
    derivedSeries G (n+1) ≤ (U.map ι).normalCore := by
  haveI hnr := derivedSeries_normal G (n+1)
  refine Subgroup.normal_le_normalCore.mpr (le_trans ?_ (Subgroup.map_mono h))
  clear h hnr
  induction n with
  | zero =>
    rw [derivedSeries_zero,← ι.range_eq_map,e,derivedSeries_one]
    exact Abelianization.commutator_subset_ker g
  | succ n ih =>
    rw [derivedSeries_succ G (n+1),derivedSeries_succ H n,Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem openCore [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (J : Subgroup G) (hj : IsOpen (J : Set G)) : IsOpen (J.normalCore : Set G) := by
  letI := Subgroup.quotient_finite_of_isOpen J hj
  letI : J.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex J.normalCore
    (J.normalCore_isClosed (J.isClosed_of_isOpen hj))

theorem coreLocal (ι : H →* G) (g : G →* A) (e : ι.range = g.ker)
    (U : Subgroup H) [hn : U.Normal] (D : Subgroup G)
    (s : Surjective (g.comp D.subtype)) (N : Subgroup D) [n : N.Normal]
    (h : ∀ d : D, d.val ∈ U.map ι ↔ d ∈ N) :
    ∀ d : D, d.val ∈ (U.map ι).normalCore ↔ d ∈ N := by
  intro d
  refine ⟨fun hd ↦ (h d).mp ((U.map ι).normalCore_le hd), fun hd t ↦ ?_⟩
  obtain ⟨b,hb⟩ := s (g t)
  change g b.val = g t at hb
  have hi : t * b.val⁻¹ ∈ ι.range := by
    rw [e,MonoidHom.mem_ker,map_mul,map_inv,hb,mul_inv_cancel]
  obtain ⟨a,ha⟩ := hi
  have ht : t = ι a * b.val := by rw [ha,inv_mul_cancel_right]
  obtain ⟨x,hx,hxe⟩ := (h _).mpr (n.conj_mem d hd b)
  refine ⟨a*x*a⁻¹,hn.conj_mem x hx a,?_⟩
  rw [map_mul,map_mul,map_inv,hxe,ht]
  change ι a * (b.val * d.val * b.val⁻¹) * (ι a)⁻¹ = _
  group


end BUFM.PositiveBG.Grunwald
end

end


-- GrunDegree
section


/-! # Strict decrease in local degree -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function

theorem stepDegree {D H A : Type u} [Group D] [Group H] [Group A] [Nontrivial A]
    (N : Subgroup D) [N.Normal] [Finite (D ⧸ N)] (r : H →* D)
    (f : D →* A) (hf : Surjective f) (e : N ≤ f.ker) (h : ∀ x : H, f (r x) = 1) :
    Nat.card (H ⧸ N.comap r) < Nat.card (D ⧸ N) := by
  let φ := QuotientGroup.map (N.comap r) N r le_rfl
  have hi : Injective φ := by
    intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (N.comap r) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (N.comap r) y
    intro hab
    have hh : (r a)⁻¹ * r b ∈ N := QuotientGroup.eq.mp hab
    apply QuotientGroup.eq.mpr
    exact show r (a⁻¹*b) ∈ N by rw [map_mul,map_inv]; exact hh
  haveI := Finite.of_injective φ hi
  letI := Fintype.ofFinite (D ⧸ N)
  letI := Fintype.ofFinite (H ⧸ N.comap r)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective φ hi
  intro hs
  obtain ⟨z,hz⟩ := exists_ne (1 : A)
  obtain ⟨d,hd⟩ := hf z
  obtain ⟨x,hx⟩ := hs (QuotientGroup.mk' N d)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (N.comap r) x
  have hh := congrArg (QuotientGroup.lift N f e) hx
  change f (r a) = f d at hh
  exact hz (hd.symm.trans (hh.symm.trans (h _)))


end BUFM.PositiveBG.Grunwald
end

end


-- GrunTransfer
section



/-! # Decomposition groups and conjugations in a tower -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (V : FieldView K L) {w : RootIdeal K}

def localInclusion (w : RootIdeal K) : decomp (V.transfer w) →* decomp w :=
  (V.emb.comp (decomp (V.transfer w)).subtype).codRestrict (decomp w) fun x ↦
    V.stabilizes.mpr x.property

theorem localContinuous (w : RootIdeal K) : Continuous (localInclusion V w) :=
  (V.continuous.comp continuous_subtype_val).subtype_mk _

def pull (N : OpenNormalSubgroup (decomp w)) :
    OpenNormalSubgroup (decomp (V.transfer w)) where
  toSubgroup := N.toSubgroup.comap (localInclusion V w)
  isOpen' := N.toOpenSubgroup.isOpen'.preimage (localContinuous V w)
  isNormal' := by infer_instance

theorem pullTest (N : OpenNormalSubgroup (decomp w)) {U : Subgroup (GK L)}
    (hN : ∀ x : decomp w, x ∈ N.toSubgroup → x.val ∈ V.emb.range)
    (h : ∀ b : decomp (V.transfer w), b.val ∈ U ↔ b ∈ (pull V N).toSubgroup) :
    ∀ x : decomp w, x.val ∈ U.map V.emb ↔ x ∈ N.toSubgroup := by
  intro x
  by_cases hx : x.val ∈ V.emb.range
  · obtain ⟨a,ha⟩ := hx
    let b : decomp (V.transfer w) := ⟨a,V.stabilizes.mp (ha.symm ▸ x.property)⟩
    have hb : localInclusion V w b = x := Subtype.ext ha
    rw [← hb]
    exact (Subgroup.mem_map_iff_mem V.injective).trans (h b)
  · exact iff_of_false (fun ⟨a,_,ha⟩ ↦ hx ⟨a,ha⟩) (fun e ↦ hx (hN x e))

theorem realConj {σ : K →+* ℂ} {s : GK K} (h : RealLift σ s) (a : GK K) :
    ∃ τ, RealLift τ (a*s*a⁻¹) := by
  obtain ⟨i,_,hi⟩ := h.lift
  let j := i.comp (actOn a⁻¹).toRingHom
  refine ⟨j.comp (algebraMap K _),⟨j,fun _ ↦ rfl,fun x ↦ ?_⟩⟩
  change i (actOn (a⁻¹*(a*s*a⁻¹)) x) = star (i (actOn a⁻¹ x))
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
  exact hi (actOn a⁻¹ x)

theorem realPull {σ : K →+* ℂ} {a : GK L} (h : RealLift σ (V.emb a)) :
    ∃ τ, RealLift τ a := by
  obtain ⟨i,_,hi⟩ := h.lift
  let j := i.comp V.e.symm.toRingHom
  refine ⟨j.comp (algebraMap L _),⟨j,fun _ ↦ rfl,fun x ↦ ?_⟩⟩
  obtain ⟨y,rfl⟩ := V.e.surjective x
  change i (V.e.symm (actOn a (V.e y))) = star (i (V.e.symm (V.e y)))
  rw [← V.compat,V.e.symm_apply_apply,V.e.symm_apply_apply]
  exact hi y


end BUFM.PositiveBG.Grunwald
end

end


-- GrunTower
section


/-! # Solvable towers with prescribed splitting conditions -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (V : FieldView K L) {w : RootIdeal K}

structure Tower (U : Subgroup (GK K)) : Prop where
  normal : U.Normal
  opened : IsOpen (U : Set (GK K))
  derived : ∃ n : ℕ, derivedSeries (GK K) n ≤ U
  real : RealSplit U

theorem topTower (K : Type u) [Field K] [NumberField K] : Tower (⊤ : Subgroup (GK K)) :=
  ⟨inferInstance,isOpen_univ,⟨0,le_top⟩,fun _ ↦ Subgroup.mem_top _⟩

theorem realCore {U : Subgroup (GK L)} (h : RealSplit V.emb.range) (s : RealSplit U) :
    RealSplit (U.map V.emb).normalCore := by
  intro σ t ht b
  obtain ⟨τ,hτ⟩ := realConj ht b
  obtain ⟨a,ha⟩ := h hτ
  rw [← ha] at hτ
  obtain ⟨δ,hδ⟩ := realPull V hτ
  exact ⟨a,s hδ,ha⟩

theorem splitCore {U : Subgroup (GK L)} (h : Splits V.emb.range S)
    (s : Splits U (Reduction.below K ⁻¹' S)) : Splits (U.map V.emb).normalCore S := by
  intro t ht l hl x hx b
  have hy := IsolatingPrime.decomp_conj hx b⁻¹
  rw [inv_inv] at hy
  have hp := moved_above hl b⁻¹
  obtain ⟨a,ha⟩ := h _ ht _ hp hy
  rw [← ha] at hy
  obtain ⟨v,hv⟩ := V.transfer_above hp
  have hm : v ∈ Reduction.below K ⁻¹' S := by
    rw [Set.mem_preimage,V.below_eq hp hv]; exact ht
  exact ⟨a,s v hm _ hv (V.stabilizes.mp hy),ha⟩

theorem towerCore {U : Subgroup (GK L)} (hU : Tower U)
    {C : Type u} [CommGroup C] (g : GK K →* C) (e : V.emb.range = g.ker)
    (r : RealSplit g.ker) : Tower (U.map V.emb).normalCore := by
  haveI := compact_galois (K:=K)
  haveI := top_group (K:=K)
  obtain ⟨n,hn⟩ := hU.derived
  refine ⟨inferInstance,openCore _ ?_,⟨n+1,derivedCore V.emb g e U hn⟩,realCore V ?_ hU.real⟩
  · exact V.open_embedding.isOpenMap _ hU.opened
  · rwa [e]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunOne
section


/-! # A local open normal subgroup with split auxiliary places -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

theorem oneBound (n : ℕ) : ∀ (K : Type u) [Field K] [NumberField K]
    (v : Place K) (w : RootIdeal K) (_ : Above w v) (S : Set (Place K)) (_ : S.Finite)
    (_ : v ∉ S) (N : OpenNormalSubgroup (decomp w)) (_ : Nat.card (decomp w ⧸ N.toSubgroup) < n),
    ∃ U : Subgroup (GK K), Tower U ∧ Splits U S ∧
      ∀ x : decomp w, x.val ∈ U ↔ x ∈ N.toSubgroup := by
  induction n with
  | zero =>
    intro K _ _ v w hw S hS hv N hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro K _ _ v w hw S hS hv N hn
    by_cases e : N.toSubgroup = ⊤
    · refine ⟨⊤,topTower K,fun _ _ _ _ ↦ le_top,fun x ↦ ?_⟩
      rw [e]
      exact iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)
    obtain ⟨C,c,t,p,f,hf,sf,ef⟩ := primeFactor hw N e
    haveI : Fact (Nat.card C).Prime := ⟨p⟩
    haveI : IsSimpleGroup C := isSimpleGroup_of_prime_card rfl
    obtain ⟨g,hg,r,sp,eq,sg⟩ := firstLayer hw hS hv f hf sf
    obtain ⟨X⟩ := realization (H:=g.ker) (hg.isOpen_fiber 1)
    let V := X.view
    have im : V.emb.range = g.ker := X.image
    let T := Reduction.below (L:=X.E) K ⁻¹' S
    obtain ⟨v',hv'⟩ := V.transfer_above hw
    have ev : v' ∉ T := by
      unfold T
      rw [Set.mem_preimage,V.below_eq hw hv']
      exact hv
    haveI := top_group (K:=K)
    haveI := compact_decomp w
    haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
    have lower : Nat.card (decomp (V.transfer w) ⧸ (pull V N).toSubgroup) < n := by
      refine lt_of_lt_of_le (stepDegree N.toSubgroup (localInclusion V w) f sf ef ?_)
        (Nat.le_of_lt_succ hn)
      intro b
      apply (eq _).mp
      exact (le_of_eq im) (show V.emb b.val ∈ V.emb.range from ⟨b.val,rfl⟩)
    obtain ⟨U,ht,hs,hm⟩ := ih X.E v' _ hv' T (above_finite hS) ev (pull V N) lower
    haveI := ht.normal
    have hx : ∀ x : decomp w, x ∈ N.toSubgroup → x.val ∈ V.emb.range := by
      intro x h
      rw [im]
      exact (eq x).mpr (ef h)
    refine ⟨(U.map V.emb).normalCore,towerCore V ht g im r,splitCore V ?_ hs,
      coreLocal V.emb g im U (decomp w) sg N.toSubgroup (pullTest V N hx hm)⟩
    rwa [im]

theorem one {v : Place K} {w : RootIdeal K} (hw : Above w v) (hS : S.Finite)
    (hv : v ∉ S) (N : OpenNormalSubgroup (decomp w)) :
    ∃ U : Subgroup (GK K), Tower U ∧ Splits U S ∧
      ∀ x : decomp w, x.val ∈ U ↔ x ∈ N.toSubgroup :=
  oneBound _ K v w hw S hS hv N (Nat.lt_succ_self _)


end BUFM.PositiveBG.Grunwald
end

end


-- GrunIntersect
section


/-! # Simultaneous prescription by independent split conditions -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

theorem towerInf {ι : Type u} [Finite ι] (U : ι → Subgroup (GK K)) (h : ∀ i, Tower (U i)) :
    Tower (⨅ i, U i) := by
  refine ⟨⟨fun x hx y ↦ ?_⟩,?_,?_,fun {τ} {x} hs ↦ ?_⟩
  · exact Subgroup.mem_iInf.mpr fun i ↦
      (h i).normal.conj_mem x (Subgroup.mem_iInf.mp hx i) y
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ (h i).opened
  · choose n hn using fun i ↦ (h i).derived
    obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
    exact ⟨m,le_iInf fun i ↦ (derivedAnti _ (hm (Set.mem_range_self i))).trans (hn i)⟩
  · exact Subgroup.mem_iInf.mpr fun i ↦ (h i).real hs

theorem simultaneous (hS : S.Finite) {T : Set (Place K)} (hT : T.Finite)
    (hd : Disjoint S T) (W : S → RootIdeal K) (hw : ∀ i, Above (W i) i.val)
    (N : ∀ i, OpenNormalSubgroup (decomp (W i))) :
    ∃ U : Subgroup (GK K), Tower U ∧ Splits U T ∧
      ∀ i : S, ∀ x : decomp (W i), x.val ∈ U ↔ x ∈ (N i).toSubgroup := by
  letI := hS.fintype
  let A (i : S) := T ∪ (S \ {i.val})
  have a (i : S) : (A i).Finite := hT.union (hS.diff)
  have b (i : S) : i.val ∉ A i :=
    fun h ↦ h.elim (Set.disjoint_left.mp hd i.property) fun k ↦ k.2 rfl
  choose U h s t using fun i ↦ one (hw i) (a i) (b i) (N i)
  refine ⟨⨅ i, U i,towerInf U h,fun v hv l hl ↦ le_iInf fun i ↦ s i _ (.inl hv) l hl,?_⟩
  intro i x
  rw [Subgroup.mem_iInf]
  refine ⟨fun hx ↦ (t i x).mp (hx i),fun hx j ↦ ?_⟩
  by_cases e : i = j
  · subst j; exact (t i x).mpr hx
  · exact s j i.val (.inr ⟨i.property,fun h ↦ e (Subtype.ext h)⟩) (W i) (hw i) x.property


end BUFM.PositiveBG.Grunwald
end

end


-- GrunAvoid
section




/-! # Disjointness via auxiliary completely split primes -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
open IntermediateField InfiniteGalois Avoidance

theorem auxiliary (c : Chebotarev K) (hS : S.Finite) (B : AlgebraicField K)
    [FiniteDimensional K B] [IsGalois K B] :
    ∃ T : Set (Place K), T.Finite ∧ Disjoint S T ∧
      ∀ U : Subgroup (GK K), Splits U T → fixedField U ⊓ B = ⊥ := by
  haveI := top_group (K:=K)
  let q : GK K →* (B ≃ₐ[K] B) := AlgEquiv.restrictNormalHom B
  have key : q.ker = B.fixingSubgroup := B.restrictNormalHom_ker
  have hq : IsLocallyConstant q := Marked.lc_of_open (by
    rw [key]; exact (isOpen_iff_finite B).mpr inferInstance)
  have sq : Surjective q := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  have ex (a : B ≃ₐ[K] B) : ∃ z : Frobenius K, z.v ∉ S ∧ q z.φ = a := by
    obtain ⟨x,rfl⟩ := sq a
    obtain ⟨z,hz,_,_,he⟩ := c.at_element q hq x hS (Set.finite_empty)
    exact ⟨z,hz,he⟩
  choose z hz he using ex
  refine ⟨Set.range fun a ↦ (z a).v, Set.finite_range _, Set.disjoint_left.mpr ?_, ?_⟩
  · rintro t ht ⟨a,rfl⟩
    exact hz a ht
  intro U s
  apply eq_bot_iff.mpr
  intro y hy
  rw [← fixedField_bot,mem_fixedField_iff]
  intro g _
  let b := z (q g)
  have hu : b.φ ∈ U := s _ (Set.mem_range_self _) _ b.frob.1 (frob_decomp b.frob)
  have hb : b.φ⁻¹ * (show GK K from g) ∈ B.fixingSubgroup := by
    rw [← key,MonoidHom.mem_ker,map_mul,map_inv,show q b.φ = q g from he _,inv_mul_cancel]
  have h₁ := (mem_fixingSubgroup_iff _ _).mp hb y (mem_inf.mp hy).2
  have h₂ := ((mem_fixedField_iff _ _).mp (mem_inf.mp hy).1) b.φ hu
  have h₃ := (congrArg (actOn b.φ) h₁).trans h₂
  change actOn (b.φ * (b.φ⁻¹ * (show GK K from g))) y = y at h₃
  rwa [mul_inv_cancel_left] at h₃

theorem solubleGroup (L : AlgebraicField K) [IsGalois K L]
    {U : Subgroup (GK K)} (hU : Tower U) (h : L.fixingSubgroup = U) :
    IsSolvable (L ≃ₐ[K] L) := by
  let f : GK K →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hf : Surjective f := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  obtain ⟨n,hn⟩ := hU.derived
  have he : f.ker = U := L.restrictNormalHom_ker.trans h
  refine ⟨n,eq_bot_iff.mpr ?_⟩
  rw [← map_derivedSeries_eq hf]
  rintro _ ⟨g,hg,rfl⟩
  exact Subgroup.mem_bot.mpr (show g ∈ f.ker by rw [he]; exact hn hg)


end BUFM.PositiveBG.Grunwald
end

end


-- GrunMatching
section




/-! # Recovering the prescribed completion over its actual base -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (V : FieldView K L) {w : RootIdeal K}
open Completions SinglePlace.Induction FiniteUnits Avoidance
open AlgebraicUnits.Chart
variable {v : Place K} {C : Chart v w} {t : Place L}

theorem fromCompleted {Z : LocalExtension (fieldAt v)}
    (ht : Reduction.below K t = v) (E : IntermediateField (FractionRing (O v)) (Ω v))
    (e : (LocalExtension.change (DirectArtin.Tower.toCompletion v).symm Z.E).E
      ≃ₐ[FractionRing (O v)] E)
    (h : letI := (DirectArtin.Tower.embed ht).toAlgebra
         Nonempty (FractionRing (O t) ≃ₐ[FractionRing (O v)] E)) : Z.matches ht := by
  letI := (DirectArtin.Tower.embed ht).toAlgebra
  obtain ⟨b⟩ := h
  let j := b.trans e.symm
  refine ⟨(DirectArtin.Tower.toCompletion t).symm.trans j.toRingEquiv, fun x ↦ ?_⟩
  let y := (DirectArtin.Tower.toCompletion v).symm x
  have h₀ : DirectArtin.Tower.toCompletion t (DirectArtin.Tower.embed ht y) =
      IdeleBase.fields ht x := by
    have eq := DFunLike.congr_fun (DirectArtin.Tower.comparison ht) y
    change DirectArtin.Tower.toCompletion t (DirectArtin.Tower.embed ht y) =
      IdeleBase.fields ht (DirectArtin.Tower.toCompletion v y) at eq
    rwa [show DirectArtin.Tower.toCompletion v y = x from RingEquiv.apply_symm_apply _ _] at eq
  change j ((DirectArtin.Tower.toCompletion t).symm (IdeleBase.fields ht x)) = _
  rw [← h₀, RingEquiv.symm_apply_apply]
  exact (j.commutes y).trans (LocalExtension.change_scalar (E:=Z.E)
    (DirectArtin.Tower.toCompletion v).symm x)

theorem recoverField (hw : Above w v) (C : Chart v w)
    (E : IntermediateField (FractionRing (O v)) (Ω v))
    [FiniteDimensional (FractionRing (O v)) E] [IsGalois (FractionRing (O v)) E] :
    ∃ N : OpenNormalSubgroup (decomp w),
      ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] (V : FieldView K L),
        (∀ x : decomp w, x.val ∈ V.emb.range ↔ x ∈ N.toSubgroup) → compositeAt C V = E := by
  let e := C.onto hw
  obtain ⟨ho,hn⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mpr
    ⟨inferInstance,inferInstance⟩
  let N : OpenNormalSubgroup (decomp w) :=
    ⟨⟨E.fixingSubgroup.comap e.symm.toMonoidHom,ho.preimage e.symm.continuous⟩,hn.comap _⟩
  refine ⟨N,fun L _ _ _ V H ↦ ?_⟩
  have hg : (compositeAt C V).fixingSubgroup = E.fixingSubgroup := by
    rw [fixing_composite hw]
    ext x
    refine (H (e x)).trans ?_
    change e.symm (e x) ∈ E.fixingSubgroup ↔ _
    rw [e.symm_apply_apply]
  rw [← InfiniteGalois.fixedField_fixingSubgroup (compositeAt C V),hg,
    InfiniteGalois.fixedField_fixingSubgroup]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunField
section




/-! # A totally real solvable field realizing a tower -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
open IntermediateField InfiniteGalois Avoidance
open Completions

theorem viewOfSubfield (L : AlgebraicField K) :
    ∃ J : FieldView K L, J.emb.range = L.fixingSubgroup := by
  haveI : IsAlgClosure L (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  let J : FieldView K L :=
    ⟨(IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)).restrictScalars K⟩
  have h (x : L) : J.subfield x = x.val := by
    apply J.e.injective
    rw [FieldView.over]
    exact ((IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)).commutes x).symm
  refine ⟨J,?_⟩
  have he : J.subfield.fieldRange = L := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change J.subfield y ∈ L
      rw [h]
      exact y.property
    · exact fun hx ↦ ⟨⟨x,hx⟩,h ⟨x,hx⟩⟩
  rw [J.range_eq,he]

open NumberField.ComplexEmbedding
theorem realField (hK : RealBase K) {A : Type u} [Field A] [Algebra K A] (W : FieldView K A)
    (hW : RealSplit W.emb.range) : RealBase A := by
  intro ψ x
  let τ := (NumberField.ComplexEmbedding.lift (AlgebraicClosure A) ψ).comp W.e.toRingEquiv.toRingHom
  let φ := τ.comp (algebraMap K _)
  obtain ⟨c,hc⟩ := real_origin τ φ (hK φ) rfl
  have hl : RealLift φ c := ⟨τ,fun _ ↦ rfl,hc⟩
  have hx := (W.mem_range _).mp (hW hl) x
  have hφ : τ (W.subfield x) = ψ x := by
    change (NumberField.ComplexEmbedding.lift (AlgebraicClosure A) ψ) (W.e (W.subfield x)) = _
    rw [W.over,lift_algebraMap_apply]
  rw [← hφ,← hc,hx]

theorem fieldTower (hK : RealBase K) {U : Subgroup (GK K)} (h : Tower U) :
    let L := fixedField U
    FiniteDimensional K L ∧ IsGalois K L ∧ IsSolvable (L ≃ₐ[K] L) ∧ RealBase L ∧
    ∃ J : FieldView K L, J.emb.range = U := by
  haveI := top_group (K:=K)
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen h.opened⟩
  obtain ⟨f,g⟩ := finite_galois h.opened h.normal
  obtain ⟨J,hJ⟩ := viewOfSubfield L
  have e := hJ.trans he
  exact ⟨f,g,solubleGroup L h he,realField hK J (by rw [e]; exact h.real),J,e⟩


end BUFM.PositiveBG.Grunwald
end

end


-- GrunTarget
section


/-! # From a finite Galois extension to a local open normal subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (V : FieldView K L) {w : RootIdeal K}
open Completions SinglePlace.Induction FiniteUnits Avoidance
open AlgebraicUnits.Chart
variable {v : Place K} {C : Chart v w} {t : Place L}

theorem realizeTarget (hw : Above w v) (Z : LocalExtension (fieldAt v)) :
    ∃ N : OpenNormalSubgroup (decomp w),
      ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] (V : FieldView K L),
        (∀ x : decomp w, x.val ∈ V.emb.range ↔ x ∈ N.toSubgroup) →
          ∃ t : Place L, ∃ h : Reduction.below K t = v, Z.matches h := by
  let C := (chart_exists hw).some
  let Y := LocalExtension.change (DirectArtin.Tower.toCompletion v).symm Z.E
  let d : Y.E →ₐ[FractionRing (O v)] Ω v := IsAlgClosed.lift
  let e : Y.E ≃ₐ[FractionRing (O v)] d.fieldRange := AlgEquiv.ofInjectiveField d
  haveI := e.toLinearEquiv.finiteDimensional
  haveI := IsGalois.of_algEquiv e
  obtain ⟨N,hN⟩ := recoverField hw C d.fieldRange
  refine ⟨N, fun L _ _ _ W hW ↦ ?_⟩
  obtain ⟨t,h⟩ := W.transfer_above hw
  have ht := W.below_eq hw h
  refine ⟨t,ht,fromCompleted ht d.fieldRange e ?_⟩
  have b := completion_equiv W C hw ht h
  rwa [hN L W hW] at b


end BUFM.PositiveBG.Grunwald
end

end


-- GrunResult
section



/-! # Solvable prescription over totally real fields, with a Galois avoidance field -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
open IntermediateField InfiniteGalois Avoidance
open Completions

theorem solubleOne
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F) :
    SolubleOne.{u} := by
  intro K _ _ hK B fB gB S hS Z
  obtain ⟨T,hT,hd,hB⟩ := auxiliary (c K).quotients hS B
  choose W hw using fun i : S ↦ prime_above i.val
  choose N hN using fun i : S ↦ realizeTarget (hw i) (Z i)
  obtain ⟨U,hU,s,t⟩ := simultaneous hS hT hd W hw N
  obtain ⟨f,g,sol,real,V,hV⟩ := fieldTower hK hU
  let L := fixedField U
  letI := NumberField.of_module_finite K L
  refine ⟨L,f,g,sol,hB U s,real,fun i ↦ hN i L V ?_⟩
  rw [hV]
  exact t i




end BUFM.PositiveBG.Grunwald
end

end


-- RedMReduced
section




/-! # From split affine approximation to the full prescription of Galois completions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Approximation by a totally real point whose conjugates are all rational at the
specified primes. No local extension, Galois action on the prescribed data,
or isomorphism of completed fields enters this assertion. -/
def SplitApproximation.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) →
    (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (ι : Type a) [Fintype ι] (x : ι → A),
  ∀ (S : Set (Place K)), S.Finite → ∀ U : ∀ v : S, Visit v.val x,
  ∀ H : AlgebraicField K, FiniteDimensional K H → IsGalois K H →
    ∃ (N : AlgebraicField K) (_ : FiniteDimensional K N) (_ : IsGalois K N) (P : A →ₐ[K] N),
      RealBase N ∧ N ⊓ H = ⊥ ∧ ∀ v : S, (U v).met P

theorem with_prescription (C : SolubleOne.{u}) (M : SplitApproximation.{u}) :
    OneApproximation.{u} := by
  intro K _ _ rK A _ _ sA gA rA ι _ x hx S hS U H fH gH
  obtain ⟨E,fE,gE,_,dE,rE,mE⟩ := C K rK H fH gH S hS (fun v ↦ target (U v))
  letI := NumberField.of_module_finite K E
  let b := Module.Free.chooseBasis K E
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex K E)
  obtain ⟨B,_,_,sB,⟨W⟩⟩ := restriction b x hx
  have gB := W.geometric E.val gA
  have rB (σ : K →+* ℝ) : ∃ p : B →+* ℝ, p.comp (algebraMap K B) = σ := by
    obtain ⟨p,hp⟩ := rA σ
    exact W.small_point σ p hp
  choose j hj using fun v : S ↦ some_match (E:=E) (U v) (mE v)
  let Z (v : S) := pull (U v) W b (j v) (hj v)
  obtain ⟨N,fN,gN,Q,rN,dN,mN⟩ := M K rK B sB gB rB _ (W.sample b x) S hS Z
    (E ⊔ H) inferInstance inferInstance
  letI := NumberField.of_module_finite K N
  obtain ⟨L,fL,gL,_,_,d,h,rL,dL⟩ := combine E N H rE rN dE dN
  letI := NumberField.of_module_finite K L
  exact ⟨L,fL,gL,W.project (IsScalarTower.toAlgHom K E L) (d.comp Q),rL,dL,
    fun v ↦ push (U v) W b d h (mE v) (j v) (hj v) Q (mN v)⟩

theorem one_of_split
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F)
    (M : SplitApproximation.{u}) : OneApproximation.{u} :=
  with_prescription (Grunwald.solubleOne c) M



end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPControl
section


/-! # Forcing avoidance by powers in decomposition groups -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

theorem disjoint_powers (H D : AlgebraicField K)
    [FiniteDimensional K H] [IsGalois K H] [IsGalois K D]
    (h : ∀ (a : H ≃ₐ[K] H) (d : ℕ), 1 < d → d ≤ Nat.card (H ≃ₐ[K] H) →
      ∃ (g : GK K) (n : ℕ), AlgEquiv.restrictNormalHom H g = a ∧ ¬ d ∣ n ∧
        g^n ∈ D.fixingSubgroup) :
    D ⊓ H = ⊥ := by
  let J := D ⊓ H
  let q : GK K →* (H ≃ₐ[K] H) := AlgEquiv.restrictNormalHom H
  let r : GK K →* (J ≃ₐ[K] J) := AlgEquiv.restrictNormalHom J
  have qk : q.ker = H.fixingSubgroup := H.restrictNormalHom_ker
  have rk : r.ker = J.fixingSubgroup := J.restrictNormalHom_ker
  have HJ : q.ker ≤ r.ker := by
    rw [qk,rk]
    intro g hg
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y (mem_inf.mp hy).2
  have DJ : D.fixingSubgroup ≤ r.ker := by
    rw [rk]
    intro g hg
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y (mem_inf.mp hy).1
  have trivial (x : GK K) : r x = 1 := by
    by_contra hx
    let d := orderOf (r x)
    have hu : d ∣ Nat.card (H ≃ₐ[K] H) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]
      exact HJ (by rw [MonoidHom.mem_ker,map_pow]; exact pow_card_eq_one')
    have hd : 1 < d := by
      have hp := Nat.pos_of_dvd_of_pos hu Nat.card_pos
      have hn : d ≠ 1 := fun e ↦ hx (orderOf_eq_one_iff.mp e)
      omega
    obtain ⟨g,n,he,hn,hg⟩ := h (q x) d hd (Nat.le_of_dvd Nat.card_pos hu)
    have hq : q g = q x := he
    have hr : r g = r x := by
      have t := HJ (show g*x⁻¹ ∈ q.ker by
        rw [MonoidHom.mem_ker,map_mul,map_inv,hq,mul_inv_cancel])
      rwa [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at t
    exact hn (orderOf_dvd_of_pow_eq_one (by rw [← hr,← map_pow];exact DJ hg))
  apply eq_bot_iff.mpr
  intro y hy
  rw [← fixedField_bot,mem_fixedField_iff]
  intro x _
  have e : x ∈ J.fixingSubgroup := rk ▸ (show x ∈ r.ker from trivial x)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp e y hy

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPLocal
section



/-! # A power of each decomposition element fixes the global field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

variable {v : Place K} {w : RootIdeal K}

theorem fixes_completion (W : FieldView K L) (hw : Above w v) (C : Chart v w)
    (Z : LocalExtension (fieldAt v))
    (h : ∀ (t : Place L) (e : Reduction.below K t = v), Z.matches e)
    (α : Chart.Loc v) :
    α ^ finrank (fieldAt v) Z.E ∈ (compositeAt C W).fixingSubgroup := by
  obtain ⟨t,h'⟩ := W.transfer_above hw
  have e := W.below_eq hw h'
  letI := (Tower.embed e).toAlgebra
  obtain ⟨b⟩ := completion_equiv W C hw e h'
  obtain ⟨g,hg⟩ := h t e
  let m := g.symm.trans ((Tower.toCompletion t).symm.trans b.toRingEquiv)
  apply power_fixed _ α (Tower.toCompletion v).symm m
  intro x
  have u : Tower.toCompletion t (Tower.embed e ((Tower.toCompletion v).symm x)) =
      IdeleBase.fields e x := by
    have r := DFunLike.congr_fun (Tower.comparison e) ((Tower.toCompletion v).symm x)
    change Tower.toCompletion t (Tower.embed e ((Tower.toCompletion v).symm x)) =
      IdeleBase.fields e (Tower.toCompletion v ((Tower.toCompletion v).symm x)) at r
    rwa [RingEquiv.apply_symm_apply] at r
  change b ((Tower.toCompletion t).symm (g.symm _)) = _
  rw [← hg, RingEquiv.symm_apply_apply,← u,RingEquiv.symm_apply_apply]
  exact b.commutes _

theorem fixes_global (W : FieldView K L) (hw : Above w v)
    (Z : LocalExtension (fieldAt v))
    (h : ∀ (t : Place L) (e : Reduction.below K t = v), Z.matches e)
    {g : GK K} (hg : g ∈ decomp w) :
    g ^ finrank (fieldAt v) Z.E ∈ W.emb.range := by
  obtain ⟨C⟩ := chart_exists hw
  obtain ⟨α,hα⟩ := (C.onto hw).surjective ⟨g,hg⟩
  have e : C.ρ α = g := congrArg Subtype.val hα
  have t := fixes_completion W hw C Z h α
  rw [fixing_composite hw, Subgroup.mem_comap, map_pow,e] at t
  exact t

theorem power_place {x : ι → A} {V : OpenCondition (actual v) A x}
    (D : AlgebraicField K) [NumberField D] [IsGalois K D] (P : A →ₐ[K] D)
    (h : AtOnePlace V P) (hw : Above w v) {g : GK K} (hg : g ∈ decomp w) :
    g ^ finrank (actual v).F V.E ∈ D.fixingSubgroup := by
  obtain ⟨W,hW⟩ := Grunwald.viewOfSubfield D
  rw [← hW]
  refine fixes_global W hw (target V) ?_ hg
  intro t e
  obtain ⟨m,hm,_⟩ := h.all t e
  exact ⟨m,hm⟩

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPWeak
section


/-! # Prescription without an auxiliary avoidance field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]
/-- The split problem with no auxiliary field. -/
def SplitWithoutAvoidance.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) →
    (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (ι : Type a) [Fintype ι] (x : ι → A),
  ∀ (S : Set (Place K)), S.Finite → ∀ U : ∀ v : S, Visit v.val x,
    ∃ (N : AlgebraicField K) (_ : FiniteDimensional K N) (_ : IsGalois K N) (P : A →ₐ[K] N),
      RealBase N ∧ ∀ v : S, (U v).met P

def WithoutAvoidance.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) →
    (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (ι : Type a) [Fintype ι] (x : ι → A), Algebra.adjoin K (Set.range x) = ⊤ →
  ∀ (S : Set (Place K)), S.Finite → ∀ U : ∀ v : S, OpenCondition (actual v.val) A x,
    ∃ (N : AlgebraicField K) (_ : FiniteDimensional K N) (_ : IsGalois K N) (P : A →ₐ[K] N),
      RealBase N ∧
      letI := NumberField.of_module_finite K N
      ∀ v : S, AtOnePlace (U v) P

theorem weak_prescription (C : SolubleOne.{u}) (M : SplitWithoutAvoidance.{u}) :
    WithoutAvoidance.{u} := by
  intro K _ _ rK A _ _ sA gA rA ι _ x hx S hS U
  obtain ⟨E,fE,gE,_,_,rE,mE⟩ := C K rK ⊥ inferInstance inferInstance S hS (fun v ↦ target (U v))
  letI := NumberField.of_module_finite K E
  let b := Module.Free.chooseBasis K E
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex K E)
  obtain ⟨B,_,_,sB,⟨W⟩⟩ := restriction b x hx
  have gB := W.geometric E.val gA
  have rB (σ : K →+* ℝ) : ∃ p : B →+* ℝ, p.comp (algebraMap K B) = σ := by
    obtain ⟨p,hp⟩ := rA σ
    exact W.small_point σ p hp
  choose j hj using fun v : S ↦ some_match (E:=E) (U v) (mE v)
  let Z (v : S) := pull (U v) W b (j v) (hj v)
  obtain ⟨N,fN,gN,Q,rN,mN⟩ := M K rK B sB gB rB _ (W.sample b x) S hS Z
  letI := NumberField.of_module_finite K N
  let L := E ⊔ N
  let e := IntermediateField.inclusion (le_sup_left : E ≤ L)
  let d := IntermediateField.inclusion (le_sup_right : N ≤ L)
  letI := e.toRingHom.toAlgebra
  haveI : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have h := pair_spans E N
  letI := NumberField.of_module_finite K L
  exact ⟨L,inferInstance,inferInstance,W.project (IsScalarTower.toAlgHom K E L) (d.comp Q),pair_real h rE rN,
    fun v ↦ push (U v) W b d h (mE v) (j v) (hj v) Q (mN v)⟩


end BUFM.PositiveBG.Specialization.Approx
end

end
