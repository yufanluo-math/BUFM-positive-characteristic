import KDLocalEuler
import CoreBatch10374
import BUFM.ViewBelow
import CoreBatch10532
import BUFM.RealOrigin
import CoreBatch00359
import CoreBatch00198
import CoreBatch00154
import CoreBatch16111


-- KDCompletedEuler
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
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois Slice
namespace Complete
open Dvr Sites Primes.Catalogue
set_option maxHeartbeats 2200000
attribute [local instance] local_top
variable {K : Type u} [Field K] [NumberField K]

lemma degree_local (p : ℕ) [Fact p.Prime] (v : Place K) :
    Dvr.degree (O v) p = localDegree p v := by
  have e := Sites.normalized_finite (p:=p) v 1
  rw [pow_one] at e
  unfold Dvr.degree
  rw [Nat.card_congr (Dvr.residue (O v) p).toEquiv]
  exact (congrArg (Nat.log p) e).trans (Nat.log_pow (Fact.out : p.Prime).one_lt _)

theorem completed (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] :
    Sites.CompletedEuler K p := by
  intro v b hb M _ _ A ha hm
  obtain ⟨h,r⟩ := local_euler (R:=O v) d p hb M A ha hm
  rw [score,degree_local] at r
  have h' := (ratio_test ha h 1 ((Nat.card M)^localDegree p v)
    (pow_pos Nat.card_pos _)).mp (by rw [Nat.cast_one,Nat.cast_pow]; exact r)
  rw [mul_one] at h'
  obtain ⟨z,hz⟩ := Sites.primary_order hm
  rw [hz] at h' ⊢
  rw [Sites.normalized_finite,h']

end Complete
end BUFM.PositiveBG.Signed
end

end


-- KDRelations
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

lemma rel_weak {B : Subgroup (GK K)} (hc : IsClosed (B : Set (GK K)))
    (h : awayInertias S ⊆ B) : relations S ≤ B := by
  apply Subgroup.topologicalClosure_minimal _ _ hc
  apply (Subgroup.closure_le B).mpr
  intro x hx
  obtain ⟨a,⟨v,hv,w,hw,ha⟩,he⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨s,rfl⟩ := isConj_iff.mp he
  apply h
  refine ⟨v,hv,_,moved_above hw s⁻¹,?_⟩
  simpa only [inv_inv] using (move_inertia (s:=s⁻¹) (l:=w.comap (ringAt s⁻¹))
    (fun _ => Iff.rfl) ha)

abbrev upper (F : Type u) [Field F] [NumberField F] [Algebra K F] (S : Set (Place K)) :=
  Reduction.below (L:=F) K ⁻¹' S

lemma above_p (hp : ContainsP S p) : ContainsP (upper F S) p :=
  fun w hw => hp _ ((FieldView.residue_below (F:=K) w p).mpr hw)

lemma ascent (V : FieldView K F) (k : relations S ≤ V.emb.range) :
    (relations (upper F S)).map V.emb = relations S := by
  haveI := compact_galois (K:=F)
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply rel_weak ((Subgroup.isClosed_topologicalClosure _).preimage V.continuous)
    rintro g ⟨v,hv,w,hw,hg⟩
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
      ⟨_,hv,_,V.above_below hw,V.inert_down hg⟩)
  · apply rel_weak
    · exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image V.continuous).isClosed
    rintro g ⟨v,hv,w,hw,hg⟩
    obtain ⟨y,hy⟩ := V.transfer_above hw
    obtain ⟨g,rfl⟩ := k (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
      ⟨v,hv,w,hw,hg⟩))
    have hy' : y ∉ upper F S := by
      change Reduction.below K y ∉ S
      rwa [V.below_eq hw hy]
    exact ⟨g,Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
      ⟨y,hy',_,hy,V.inert.mp hg⟩),rfl⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDExtension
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
variable (q : Restricted S π)

def on_group (e : V.emb.range = H.comap π) : GK F →* H :=
  (π.comp V.emb).codRestrict H (fun g => e.le ⟨g,rfl⟩)

include q in
lemma on_restricted (e : V.emb.range = H.comap π) :
    Restricted (upper F S) (on_group e) := by
  haveI := compact_galois (K:=F)
  have hc : Continuous (on_group e) := (q.quotient.continuous.comp V.continuous).subtype_mk _
  have hs : Function.Surjective (on_group e) := by
    intro x
    obtain ⟨g,hg⟩ := q.quotient.surjective x.val
    obtain ⟨g,rfl⟩ := e.ge (show π g ∈ H by rw [hg]; exact x.property)
    exact ⟨g,Subtype.ext hg⟩
  refine ⟨hc.isClosedMap.isQuotientMap hc hs,?_⟩
  have k : relations S ≤ V.emb.range := by
    rw [← q.kernel,e]
    intro g hg
    exact show π g ∈ H by rw [MonoidHom.mem_ker.mp hg];exact H.one_mem
  ext g
  rw [MonoidHom.mem_ker,Subtype.ext_iff]
  change π (V.emb g) = 1 ↔ _
  rw [← MonoidHom.mem_ker,q.kernel,← ascent V k]
  exact (Subgroup.mem_map_iff_mem V.injective).trans Iff.rfl

def subview (M : IntermediateField K (AlgebraicClosure K)) : FieldView K M := by
  haveI : IsAlgClosure M (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  exact ⟨(IsAlgClosure.equiv M (AlgebraicClosure K) (AlgebraicClosure M)).restrictScalars K⟩

lemma subview_eq (M : IntermediateField K (AlgebraicClosure K)) (x : M) :
    (subview M).subfield x = x.val := by
  apply (subview M).e.injective
  rw [(subview M).over]
  haveI : IsAlgClosure M (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  exact ((IsAlgClosure.equiv M (AlgebraicClosure K) (AlgebraicClosure M)).commutes x).symm

lemma subview_range (M : IntermediateField K (AlgebraicClosure K)) :
    (subview M).emb.range = M.fixingSubgroup := by
  ext g
  rw [(subview M).mem_range]
  simp only [subview_eq]
  exact ⟨fun h x => h x,fun h x => h x⟩

include q in
lemma open_field (ho : IsOpen (H:Set G)) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (V : FieldView K F),
      V.emb.range = H.comap π ∧ Module.finrank K F = H.index := by
  have h : IsOpen (H.comap π:Set (GK K)) := ho.preimage q.quotient.continuous
  let L := IntermediateField.fixedField (H.comap π)
  have e : L.fixingSubgroup = H.comap π :=
    fixingSubgroup_fixedField ⟨_,(H.comap π).isClosed_of_isOpen h⟩
  haveI : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp (by rwa [e])
  haveI := NumberField.of_module_finite K L
  exact ⟨L,inferInstance,inferInstance,inferInstance,subview L,(subview_range L).trans e,by
    rw [L.finrank_eq_fixingSubgroup_index,e,H.index_comap_of_surjective q.quotient.surjective]⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDInfinity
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
open NumberField.InfinitePlace Fibres
abbrev topPlaces (K : Type u) [Field K] := InfinitePlace (AlgebraicClosure K)

scoped instance placesAction (K : Type u) [Field K] :
    MulAction (GK K) (topPlaces K) :=
  inferInstanceAs (MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (InfinitePlace (AlgebraicClosure K)))

abbrev contract (x : topPlaces K) : InfinitePlace K :=
  x.comap (algebraMap K (AlgebraicClosure K))

lemma contract_smul (x : topPlaces K) (g : GK K) : contract (g • x) = contract x :=
  (InfinitePlace.mem_orbit_iff.mp (show g • x ∈ MulAction.orbit
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x from ⟨g,rfl⟩)).symm

lemma conjugate (x y : topPlaces K) (e : contract x = contract y) :
    ∃ g : GK K, g • x = y := InfinitePlace.exists_smul_eq_of_comap_eq e

structure System (K : Type u) [Field K] [NumberField K] where
  t : InfinitePlace K → GK K
  condition : ∀ v, RealLift v.embedding (t v) ∨ (v.IsComplex ∧ t v = 1)

namespace System
variable (R : System K)

lemma choose (K : Type u) [Field K] [NumberField K] : Nonempty (System K) := by
  have h (v : InfinitePlace K) : ∃ g : GK K,
      RealLift v.embedding g ∨ (v.IsComplex ∧ g = 1) := by
    by_cases hv : v.IsReal
    · obtain ⟨c,hc⟩ := real_at (φ:=v.embedding)
        (fun x => RingHom.congr_fun (conjugate_embedding_eq_of_isReal hv) x)
      exact ⟨c,Or.inl hc⟩
    exact ⟨1,Or.inr ⟨not_isReal_iff_isComplex.mp hv,rfl⟩⟩
  choose c hc using h
  exact ⟨⟨c,hc⟩⟩

lemma lift (v : InfinitePlace K) :
    ∃ i : AlgebraicClosure K →+* ℂ, i.comp (algebraMap K _) = v.embedding ∧
      ((∀ x, i (actOn (R.t v) x) = star (i x)) ∨ (v.IsComplex ∧ R.t v = 1)) := by
  rcases R.condition v with h|h
  · obtain ⟨i,he,hi⟩ := h.lift
    exact ⟨i,RingHom.ext he,Or.inl hi⟩
  exact ⟨ComplexEmbedding.lift (AlgebraicClosure K) v.embedding,
    ComplexEmbedding.lift_comp_algebraMap v.embedding,Or.inr h⟩

lemma sq (v : InfinitePlace K) : R.t v * R.t v = 1 := by
  rcases R.condition v with h|h
  · exact h.square
  rw [h.2,one_mul]

lemma real {v : InfinitePlace K} (hv : v.IsReal) : RealLift v.embedding (R.t v) :=
  (R.condition v).resolve_right (fun h => not_isReal_iff_isComplex.mpr h.1 hv)

lemma complex {v : InfinitePlace K} (hv : v.IsComplex) : R.t v = 1 := by
  rcases R.condition v with h|h
  · obtain ⟨i,he,hi⟩ := h.lift
    exfalso
    apply isComplex_iff.mp hv
    apply ComplexEmbedding.isReal_iff.mpr
    ext1 x
    change star (v.embedding x) = _
    rw [← he,← hi,AlgEquiv.commutes]
  exact h.2
end System
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDPolar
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
open NumberField.InfinitePlace Fibres
namespace System
variable (R : System K)

abbrev ι (v : InfinitePlace K) := (R.lift v).choose
abbrev apex (v : InfinitePlace K) : topPlaces K := InfinitePlace.mk (R.ι v)
lemma comp (v : InfinitePlace K) : (R.ι v).comp (algebraMap K _) = v.embedding :=
  (R.lift v).choose_spec.1
lemma apex_over (v : InfinitePlace K) : contract (R.apex v) = v := by
  rw [contract,apex,comap_mk,R.comp,mk_embedding]

lemma apex_fixed (v : InfinitePlace K) (g : GK K) :
    g • R.apex v = R.apex v ↔ g = 1 ∨ g = R.t v := by
  let i := R.ι v
  have hh := (R.lift v).choose_spec.2
  have ig : g • R.apex v = InfinitePlace.mk (i.comp (actOn g).symm.toRingHom) := rfl
  have ie : (actOn (R.t v)).symm = actOn (R.t v) :=
    show actOn ((R.t v)⁻¹) = _ by rw [inv_eq_of_mul_eq_one_right (R.sq v)]
  constructor
  · intro h
    rw [ig] at h
    rcases InfinitePlace.mk_eq_iff.mp h.symm with h|h
    · left
      have he : (actOn g).symm = 1 := AlgEquiv.ext fun x =>
        i.injective (RingHom.congr_fun h x).symm
      exact inv_eq_one.mp (show g⁻¹ = 1 from he)
    rcases hh with hv|hv
    · right
      have he : (actOn g).symm = (actOn (R.t v)).symm := by
        rw [ie]
        exact AlgEquiv.ext fun x => i.injective ((RingHom.congr_fun h x).symm.trans (hv x).symm)
      exact inv_injective (show g⁻¹ = (R.t v)⁻¹ from he)
    exfalso
    apply isComplex_iff.mp hv.1
    apply ComplexEmbedding.isReal_iff.mpr
    ext1 x
    rw [← R.comp]
    change star (i (algebraMap K _ x)) = i (algebraMap K _ x)
    exact (RingHom.congr_fun h _).trans (congrArg i ((actOn g).symm.commutes x))
  · rintro (rfl|rfl)
    · exact one_smul _ _
    rcases hh with hv|hv
    · rw [ig,ie]
      exact (InfinitePlace.mk_eq_iff.mpr (.inr (RingHom.ext fun x => (hv x).symm))).symm
    rw [hv.2,one_smul]

def frame : Frame (GK K) (topPlaces K) (InfinitePlace K) where
  atX := R.apex
  t := R.t
  stab := R.apex_fixed
  cover x := ⟨contract x,conjugate _ _ (R.apex_over _)⟩
  separate y z g h := by
    have e := congrArg contract h
    rwa [contract_smul,R.apex_over,R.apex_over] at e

def marks (π : GK K →* G) : Marks G where
  Y := InfinitePlace K
  t := fun v => π (R.t v)
  sq := fun v => by rw [← map_mul,R.sq,map_one]
  degree := finrank ℚ K

lemma section_card [Finite M] (π : GK K →* G) (A : Action G M) :
    Nat.card (sectionSet (topPlaces K) (A.comp π)) =
    ∏ y, Nat.card ((R.marks π).plus A y) := by
  rw [R.frame.count]
  apply Finset.prod_congr rfl
  intro y _
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun m => ((R.marks π).plus_iff A y m).symm))
end System
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDArchTransfer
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
open NumberField.InfinitePlace Fibres Vector

def across (V : FieldView K F) : topPlaces F ≃ topPlaces K where
  toFun y := y.comap V.e.toRingHom
  invFun x := x.comap V.e.symm.toRingHom
  left_inv y := by
    apply DFunLike.ext
    intro a
    exact congrArg y (V.e.apply_symm_apply a)
  right_inv x := by
    apply DFunLike.ext
    intro a
    exact congrArg x (V.e.symm_apply_apply a)

lemma across_eq (V : FieldView K F) (j : GK F) (x : topPlaces F) :
    across V (j • x) = V.emb j • across V x := by
  apply DFunLike.ext
  intro a
  have h := V.compat j⁻¹ a
  rw [map_inv] at h
  exact congrArg x h.symm

namespace System
variable (R : System K) (D : System F)

lemma over (e : V.emb.range = H.comap π) :
    (R.marks π).LiesOver (D.marks (on_group e)) := by
  intro y hy
  let x := across V (D.apex y)
  let v := contract x
  obtain ⟨g,hg⟩ := conjugate (R.apex v) x (R.apex_over v)
  let j := V.emb (D.t y)
  have hx : j • x = x := by
    exact (across_eq _ _ _).symm.trans (congrArg (across V)
      ((D.apex_fixed y _).mpr (Or.inr rfl)))
  have h : (g⁻¹ * j * g) • R.apex v = R.apex v := by
    rw [mul_smul,hg,mul_smul,hx,← hg,inv_smul_smul]
  have he : g⁻¹*j*g = R.t v := by
    apply ((R.apex_fixed v _).mp h).resolve_left
    intro h'
    have h0 : j = 1 := by
      calc
        _ = g * (g⁻¹*j*g) * g⁻¹ := by group
        _ = 1 := by rw [h',mul_one,mul_inv_cancel]
    apply hy
    exact Subtype.ext ((congrArg π h0).trans (map_one π))
  refine ⟨v,π g,?_⟩
  change π j * π g = π g * π (R.t v)
  rw [← map_mul,← map_mul,← he]
  exact congrArg π (by group)

lemma induced [Finite (G ⧸ H)] (q : Restricted S π) (e : V.emb.range = H.comap π)
    (hd : finrank K F = H.index) (ho : IsOpen (H:Set G))
    [Finite M] (B : Action H M) (hc : IsLocallyConstant B)
    (h : (D.marks (on_group e)).Correct B) :
    (R.marks π).Correct (Vector.act B) := by
  obtain ⟨b,r⟩ := Vector.transfer ho hc h.1
  refine ⟨b,r.trans (h.2.trans ?_)⟩
  have t := Fibres.distributed (across_eq V) (r:=on_group e) (fun j => rfl)
    e q.quotient.surjective B
  rw [R.section_card,D.section_card] at t
  rw [Marks.score,Marks.score,t,X₀,Nat.card_fun,Nat.cast_pow,← pow_mul]
  congr 2
  change finrank ℚ F = Nat.card (G ⧸ H) * finrank ℚ K
  rw [← Subgroup.index_eq_card,← hd,mul_comm,finrank_mul_finrank]
end System
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDGlobalLaw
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

def Generic (W : Marks G) (p : ℕ) : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q] (r : G →* Q),
    IsLocallyConstant r → Function.Surjective r → p.Coprime (Nat.card Q) →
    ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action Q M),
    Killed p M → W.Correct (A.comp r)

structure GlobalLaw (p : ℕ) : Prop where
  over : ∀ {K : Type u} [Field K] [NumberField K] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {S : Set (Place K)}
    {π : GK K →* G}, S.Finite → ContainsP S p → Restricted S π → ∀ R : System K,
    Marked (R.marks π) p 1 ∧ Generic (R.marks π) p

lemma Generic.trivial {W : Marks G} (t : Generic W p) [Finite M] (h : Killed p M) :
    W.Correct (LocalRank.trivial G M) := by
  let r : G →* PUnit.{u+1} := 1
  have ht : p.Coprime (Nat.card PUnit.{u+1}) := by rw [Nat.card_unique];exact Nat.coprime_one_right _
  exact t _ r (IsLocallyConstant.const 1) (fun y => ⟨1,Subsingleton.elim _ _⟩)
    ht M (LocalRank.trivial _ M) h

namespace GlobalLaw
variable (t : GlobalLaw.{u} p) (hs : S.Finite) (hp : ContainsP S p) (q : Restricted S π)
    (R : System K)
include t hs hp q

lemma family : Family (R.marks π) p 1 := by
  obtain ⟨a,b⟩ := t.over hs hp q R
  refine ⟨a,fun M _ _ h => b.trivial (Mirror.scalar_k h),?_⟩
  intro H _ ho hfin T _ _ hT
  obtain ⟨F,i,j,k,V,e,hD⟩ := open_field q ho
  obtain ⟨D⟩ := System.choose F
  have h := (t.over (above_finite hs) (above_p hp) (on_restricted q e) D).2
  exact R.induced D q e hD ho _ (IsLocallyConstant.const 1)
    (h.trivial (show Killed p T by simpa using hT))

lemma all {b : ℕ} (hb : 0 < b) :
    All (R.marks π) p b ∧ AllHigh (R.marks π) p b := by
  haveI := compact_galois (K:=K)
  haveI : CompactSpace G := by
    apply isCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr q.quotient.surjective]
    exact isCompact_range q.quotient.continuous
  let s : G →* PUnit.{1} := 1
  have h : Subfields (R.marks π) p 1 s := by
    refine ⟨IsLocallyConstant.const 1,by rw [Nat.card_unique];exact Nat.coprime_one_right _,?_⟩
    intro H ho _
    obtain ⟨F,i,j,k,V,e,_⟩ := open_field q ho
    obtain ⟨D⟩ := System.choose F
    exact ⟨_,R.over D e,t.family (above_finite hs) (above_p hp) (on_restricted q e) D⟩
  refine h.euler (t.over hs hp q R).1 ?_ hb
  intro H _ ho Q _ _ r hc hr hq M _ _ B hM
  obtain ⟨F,i,j,k,V,e,hD⟩ := open_field q ho
  obtain ⟨D⟩ := System.choose F
  have h := (t.over (above_finite hs) (above_p hp) (on_restricted q e) D).2
  exact R.induced D q e hD ho _ (hc.comp B) (h Q r hc hr hq M B hM)
end GlobalLaw
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDGlobalReduce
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
open Primes.Catalogue Sites

lemma compatible (d : InfinitePlace K → Subgroup (GK K))
    (hd : ∀ v, Sites.decomposition v (d v)) :
    ∃ R : System K, ∀ v g, g ∈ d v ↔ g = 1 ∨ g = R.t v := by
  have h (v : InfinitePlace K) : ∃ c : GK K,
      (RealLift v.embedding c ∨ (v.IsComplex ∧ c = 1)) ∧
      ∀ g, g ∈ d v ↔ g = 1 ∨ g = c := by
    rcases hd v with ⟨c,hc,he⟩|⟨hv,he⟩
    · exact ⟨c,Or.inl hc,fun g => by rw [he]; rfl⟩
    exact ⟨1,Or.inr ⟨hv,rfl⟩,fun g => by rw [he,Subgroup.mem_bot,or_self]⟩
  choose c hc e using h
  exact ⟨⟨c,hc⟩,e⟩

lemma GlobalLaw.euler (t : GlobalLaw.{u} p) : Sites.ArchEuler K p := by
  intro S hs hp d hd G _ _ _ _ π q b hb M _ _ A ha hm
  obtain ⟨R,hR⟩ := compatible d hd
  obtain ⟨h,e⟩ := (t.all hs hp q R hb).1 M A ha hm
  have j (v : InfinitePlace K) : invariants (A.comp (π.comp (d v).subtype)) =
      (R.marks π).plus A v := by
    ext m
    rw [mem_invariants,Marks.plus_iff]
    refine ⟨fun h => h ⟨R.t v,(hR _ _).mpr (Or.inr rfl)⟩,?_⟩
    intro h g
    change A (π g.val) m = m
    rcases (hR v g.val).mp g.property with e|e
    · rw [e,map_one,map_one,AddMonoid.End.one_apply]
    rw [e]
    exact h
  simp only [normalized_product,h₀,j]
  apply (ratio_test ha h _ _ (pow_pos Nat.card_pos _)).mp
  rw [Nat.cast_pow]
  exact e

def realSystem (R : Infinity K) : System K where
  t := fun v => R.c ((archimedean R).symm v)
  condition := fun v => Or.inl (by
    have e : R.σ ((archimedean R).symm v) = v.embedding := R.σ.apply_symm_apply _
    exact e ▸ R.lift ((archimedean R).symm v))

lemma GlobalLaw.three (t : GlobalLaw.{u} p) : RealLocalization K p := by
  intro S hs hp R G _ _ _ _ π q b hb M _ _ A ha hm c hc he hv
  apply (t.all hs hp q (realSystem R) hb).2 M A ha hm c hc he
  intro v
  let i := (archimedean R).symm v
  obtain ⟨f,_,hf⟩ := hv i
  exact from_local (atReal π R i) (R.lift i).generator (Subtype.ext (R.lift i).square) f hf
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDMarkCore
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
open Vector
variable {H : Subgroup G} [Finite (X₀ H)]

lemma cut_orbits (D : Action H M) {g : G} (hg : g*g = 1) (w : X₀ H → M)
    (hw : Vector.act D g w = w) :
    ∃ m, ∀ i, (w - (m + Vector.act D g m)) i = if g • i = i then w i else 0 := by
  letI := Fintype.ofFinite (X₀ H)
  let e := Fintype.equivFin (X₀ H)
  let m : X₀ H → M := fun i => if e i < e (g • i) then w i else 0
  have hi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  have h (i : X₀ H) : D (f H g (g • i)) (w (g • i)) = w i := by
    have hv := congrFun hw i
    change D (f H g (g⁻¹ • i)) (w (g⁻¹ • i)) = _ at hv
    rwa [hi] at hv
  refine ⟨m,fun i => ?_⟩
  change w i - (m i + D (f H g (g⁻¹ • i)) (m (g⁻¹ • i))) = _
  rw [hi]
  simp only [m,← mul_smul,hg,one_smul]
  rcases lt_trichotomy (e i) (e (g • i)) with ht|ht|ht
  · have hn : g • i ≠ i := fun h' => ht.ne (congrArg e h'.symm)
    rw [if_neg hn,if_pos ht,if_neg (not_lt_of_ge ht.le),map_zero,add_zero,sub_self]
  · rw [← e.injective ht]
    simp
  · have hn : g • i ≠ i := fun h' => ht.ne (congrArg e h')
    rw [if_neg hn,if_neg (not_lt_of_ge ht.le),if_pos ht,h,zero_add,sub_self]

lemma mark_core (W : Marks G) (y : W.Y) (ho : IsOpen (H:Set G))
    (z : ZTwo (A.comp H.subtype)) (t : M)
    (ht : ∀ i, W.t y • i = i →
      note z (f H (W.t y) i) (f H (W.t y) i) = if i = origin H then t else 0)
    (h0 : t ≠ 0 → W.t y ∈ H) :
    ∃ m, (W.eval y (core (C:=A) ho z)).val - t = W.trace A y m := by
  letI := Fintype.ofFinite (X₀ H)
  let g := W.t y
  let D := A.comp H.subtype
  let a := expand₂ ho z
  let w := (W.eval y a).val
  have hw : Vector.act D g w = w := (W.plus_iff _ _ _).mp (W.eval y a).property
  obtain ⟨m,hm⟩ := cut_orbits D (W.sq y) w hw
  let d := w - (m + Vector.act D g m)
  have hd (i : X₀ H) : d i = if i = origin H then t else 0 := by
    rw [show d i = _ from hm i]
    by_cases h : W.t y • i = i
    · rw [if_pos h,← ht i h]
      change z.val (f H g (g⁻¹ • i)) (f H g ((g*g)⁻¹ • i)) -
        D (f H g (g⁻¹ • i)) (z.val (f H 1 _) (f H 1 _)) = _
      rw [f_one,f_one,show g*g = 1 from W.sq y,inv_one,one_smul,
        show g⁻¹ = g from inv_eq_of_mul_eq_one_right (W.sq y),show g • i = i from h]
      rfl
    · rw [if_neg h]
      split_ifs with e
      · by_contra hn
        subst i
        exact h (stabilizer H ⟨_,h0 (Ne.symm hn)⟩)
      rfl
  have ht' : counit H A d = t := by
    change ∑ i, A (rep H i) (d i) = t
    rw [Finset.sum_eq_single (origin H)]
    · rw [hd,if_pos rfl,rep_origin,map_one,AddMonoid.End.one_apply]
    · intro i _ h
      rw [hd,if_neg h,map_zero]
    · simp
  have he : (W.eval y (core (C:=A) ho z)).val = counit H A w := by
    change counit H A (a.val g g) - A g (counit H A (a.val 1 1)) =
      counit H A (a.val g g - Vector.act D g (a.val 1 1))
    rw [map_sub,counit_eq]
  refine ⟨counit H A m,?_⟩
  rw [he,← ht']
  simp only [d,map_sub,map_add,counit_eq,Marks.trace,g,D]
  rw [counit_eq H A (W.t y) m]
  abel
end BUFM.PositiveBG.Signed
end

end


-- KDMarkPieces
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

def fixedAt (A : Action G M) (m : M) : Subgroup G where
  carrier := {g | A g m = m}
  one_mem' := by change A 1 m = _;rw [map_one,AddMonoid.End.one_apply]
  mul_mem' := fun {g h} (hg : A g m = m) (hh : A h m = m) => by
    change A (g*h) m = _
    rw [act_mul,hh,hg]
  inv_mem' := fun {g} (hg : A g m = m) =>
    show A g⁻¹ m = m by
      calc
        _ = A g⁻¹ (A g m) := by rw [hg]
        _ = _ := by rw [← act_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply]

lemma fixedAt_open (ha : IsLocallyConstant A) (m : M) : IsOpen (fixedAt A m : Set G) :=
  (ha.comp (fun f => f m)).isOpen_fiber m

namespace Marks
variable (W : Marks G)

lemma pieces (A : Action G M)
    (h : ∀ x, W.t x ≠ 1 → ∀ t : W.plus A x, ∃ z : ZTwo A, ∀ y, W.t y ≠ 1 →
      ∃ m, (W.eval y z).val - (if y = x then t.val else 0) = W.trace A y m) :
    W.Onto A := by
  intro t
  have k (x : W.Y) : ∃ z : ZTwo A, ∀ y, W.t y ≠ 1 →
      ∃ m, (W.eval y z).val - (if y = x then (t x).val else 0) = W.trace A y m := by
    by_cases hx : W.t x = 1
    · refine ⟨0,fun y hy => ⟨0,?_⟩⟩
      have e : y ≠ x := fun h => hy (h.symm ▸ hx)
      rw [if_neg e,map_zero,AddSubgroup.coe_zero,sub_zero,Marks.trace,map_zero,add_zero]
    exact h _ hx _
  choose z hz using k
  refine ⟨∑ x, z x,fun y hy => ?_⟩
  choose m hm using fun x => hz x y hy
  refine ⟨∑ x, m x,?_⟩
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => hm x)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    trace,Finset.sum_add_distrib,← map_sum] at he
  change (W.plus A y).subtype (W.eval y (∑ x, z x)) - _ = _
  rw [map_sum,map_sum]
  exact he

lemma odd_onto {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h : Killed p M) (A : Action G M) :
    W.Onto A := by
  intro t
  refine ⟨0,fun y _ => ?_⟩
  rw [map_zero,AddSubgroup.coe_zero,zero_sub]
  have hc := (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp
  let i := (1 + A (W.t y) : AddMonoid.End M)
  have hi : -(t y).val ∈ i.range := by
    apply Tunnel.cop_lift hc _ (h _)
    exact ⟨-(t y).val,show -(t y).val + A (W.t y) (-(t y).val) = _ by
      rw [map_neg,(W.plus_iff _ _ _).mp (t y).property,two_smul]⟩
  obtain ⟨m,hm⟩ := hi
  exact ⟨m,hm.symm⟩
end Marks
end BUFM.PositiveBG.Signed
end

end


-- KDRealFibre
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
open NumberField.InfinitePlace Fibres Vector
namespace System
variable (R : System K) (e : V.emb.range = H.comap π)
    {v w : InfinitePlace K} {i j : X₀ H}

def AboveReal (v : InfinitePlace K) (i : X₀ H) (y : InfinitePlace F) : Prop :=
  ∃ (x : topPlaces F) (g : GK K), π g = rep H i ∧
    contract x = y ∧ g • across V x = R.apex v

include e in
lemma same {y : InfinitePlace F}
    (a : R.AboveReal (π:=π) (V:=V) v i y) (b : R.AboveReal (π:=π) (V:=V) w j y)
    (h : π (R.t v) • i = i) : v = w ∧ i = j := by
  obtain ⟨x,g,hg,hx,h₁⟩ := a
  obtain ⟨x',g',hg',hx',h₂⟩ := b
  obtain ⟨k,hk⟩ := conjugate x x' (hx.trans hx'.symm)
  let s := g' * V.emb k * g⁻¹
  have he : s • R.apex v = R.apex w := by
    rw [← h₁,show s = _ from rfl,mul_smul,inv_smul_smul,mul_smul,← across_eq,hk,h₂]
  obtain rfl := R.frame.separate _ _ _ he
  refine ⟨rfl,?_⟩
  have ht : π s • i = i := by
    rcases (R.apex_fixed v _).mp he with h'|h'
    · rw [h',map_one,one_smul]
    rwa [h']
  have h₃ : π (V.emb k) ∈ H := e.le ⟨k,rfl⟩
  rw [← Vector.reaches H i,hg.symm,← mul_smul,← map_mul,
    show s * g = g' * V.emb k by rw [show s = _ from rfl,mul_assoc,inv_mul_cancel,mul_one],
    map_mul,mul_smul,stabilizer H ⟨_,h₃⟩,hg',Vector.reaches] at ht
  exact ((congrArg (fun a => a • origin H) hg).trans (Vector.reaches H i)).symm.trans ht.symm

include e in
lemma site (hs : Function.Surjective π) (hv : v.IsReal) (h : π (R.t v) • i = i) :
    ∃ (φ : F →+* ℂ) (d : GK F), RealLift φ d ∧ on_group e d = f H (π (R.t v)) i ∧
      R.AboveReal (π:=π) (V:=V) v i (InfinitePlace.mk φ) := by
  obtain ⟨g,hg⟩ := hs (rep H i)
  let b := f H (π (R.t v)) i
  have hb : π (g⁻¹ * (R.t v * g)) = b.val := by
    rw [map_mul,map_inv,map_mul,hg]
    change _ = (rep H (π (R.t v) • i))⁻¹ * _
    rw [h]
  obtain ⟨d,hd⟩ := e.ge (show π (g⁻¹ * (R.t v * g)) ∈ H by rw [hb]; exact b.property)
  let j := (R.ι v).comp ((actOn g).toRingHom.comp V.e.symm.toRingHom)
  refine ⟨j.comp (algebraMap F _),d,⟨j,fun _ => rfl,?_⟩,
    Subtype.ext ((congrArg π hd).trans hb),InfinitePlace.mk j,g,hg,rfl,?_⟩
  · have he := (R.lift v).choose_spec.2.resolve_right
      (fun u => not_isReal_iff_isComplex.mpr u.1 hv)
    intro x
    obtain ⟨x,rfl⟩ := V.e.surjective x
    change R.ι v (actOn g (V.e.symm (actOn d (V.e x)))) = star (R.ι v (actOn g (V.e.symm (V.e x))))
    rw [← V.compat,V.e.symm_apply_apply,V.e.symm_apply_apply,hd]
    change R.ι v (actOn g ((actOn g).symm (actOn (R.t v) (actOn g x)))) = _
    rw [AlgEquiv.apply_symm_apply]
    exact he _
  · apply DFunLike.ext
    intro x
    change ‖R.ι v (actOn g (V.e.symm (V.e ((actOn g).symm x))))‖ = ‖R.ι v x‖
    rw [V.e.symm_apply_apply,AlgEquiv.apply_symm_apply]
end System
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDMarked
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
open NumberField.InfinitePlace Vector

def Pulses : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {S : Set (Place K)} {π : GK K →* G},
    S.Finite → ContainsP S 2 → Restricted S π → ∀ (v : InfinitePlace K), v.IsReal →
    ∀ {M : Type u} [AddCommGroup M] [Finite M] (A : Action G M), Killed 2 M →
    ∀ m, (∀ g, A g m = m) → ∃ z : ZTwo A, ∀ (φ : K →+* ℂ) (c : GK K),
      RealLift φ c → note z (π c) (π c) = if InfinitePlace.mk φ = v then m else 0

lemma is_real {R : System K} {v : InfinitePlace K} (hv : π (R.t v) ≠ 1) : v.IsReal := by
  by_contra h
  exact hv (by rw [R.complex (not_isReal_iff_isComplex.mp h),map_one])

lemma lift_real {φ : K →+* ℂ} {c : GK K} (h : RealLift φ c) :
    (InfinitePlace.mk φ).IsReal := by
  apply isReal_mk_iff.mpr
  obtain ⟨i,hi,hc⟩ := h.lift
  apply ComplexEmbedding.isReal_iff.mpr
  ext1 x
  change star (φ x) = φ x
  rw [← hi,← hc,AlgEquiv.commutes]

lemma Pulses.marked (t : Pulses.{u}) (hs : S.Finite) (hp : ContainsP S p) (q : Restricted S π)
    (R : System K) : Marked (R.marks π) p 1 := by
  intro M _ _ A ha hm
  have hn : Killed p M := by simpa using hm
  by_cases he : p = 2
  · subst p
    apply Marks.pieces
    intro v hv m
    let H := fixedAt A m.val
    have ho := fixedAt_open ha m.val
    have ht : π (R.t v) ∈ H := ((R.marks π).plus_iff A v m).mp m.property
    obtain ⟨F,i,j,k,V,e,hD⟩ := open_field q (H:=H) ho
    haveI := compact_galois (K:=K)
    haveI : CompactSpace G := by
      apply isCompact_univ_iff.mp
      rw [← Set.range_eq_univ.mpr q.quotient.surjective]
      exact isCompact_range q.quotient.continuous
    haveI : Finite (X₀ H) := Subgroup.quotient_finite_of_isOpen H ho
    obtain ⟨φ,c,hc,_,hx⟩ := R.site e q.quotient.surjective
      (is_real (π:=π) (R:=R) (v:=v) hv) (stabilizer H ⟨_,ht⟩)
    obtain ⟨z,hz⟩ := t (above_finite hs) (above_p hp) (on_restricted q e) _ (lift_real hc)
      (A.comp H.subtype) hn m.val (fun g => g.property)
    refine ⟨core (C:=A) ho z,fun w hw => ?_⟩
    apply mark_core (R.marks π) w ho z
    · intro a h
      obtain ⟨ψ,d,hd,hd',hy⟩ := R.site e q.quotient.surjective
        (is_real (π:=π) (R:=R) (v:=w) hw) (i:=a) h
      change note z (f H (π (R.t w)) a) (f H (π (R.t w)) a) = _
      rw [← hd',hz _ _ hd]
      by_cases h1 : InfinitePlace.mk ψ = InfinitePlace.mk φ
      · rw [h1] at hy
        obtain ⟨h2,h3⟩ := R.same e hy hx h
        rw [if_pos h1,if_pos h3,if_pos h2]
      rw [if_neg h1]
      split_ifs with he hf
      · exfalso
        subst w a
        obtain ⟨x,g,hg,hx,h₁⟩ := hx
        obtain ⟨x',g',hg',hx',h₂⟩ := hy
        obtain ⟨b,hb⟩ := e.ge (show π (g⁻¹ * g') ∈ H by
          rw [map_mul,map_inv,hg,hg',inv_mul_cancel]; exact H.one_mem)
        have h' : b • x' = x := by
          apply (across V).injective
          rw [across_eq,hb,mul_smul,h₂,← h₁,inv_smul_smul]
        exact h1 (hx'.symm.trans ((contract_smul x' b).symm.trans ((congrArg contract h').trans hx)))
      all_goals rfl
    intro h
    by_cases he : w = v
    · subst w
      exact ht
    exfalso
    exact h (if_neg he)
  exact (R.marks π).odd_onto he hn A
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDPrimeFrame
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
set_option maxHeartbeats 370000
open Vector
variable {v : Place K} {w : RootIdeal K}
abbrev OverSet (F : Type u) [Field F] [NumberField F] [Algebra K F] (v : Place K) :=
  {t : Place F // Reduction.below K t = v}
structure PrimeFrame (V : FieldView K F) (π : GK K →* G) (H : Subgroup G)
    (v : Place K) (w : RootIdeal K) where
  l : OverSet F v → RootIdeal F
  hl : ∀ t, Above (l t) t.val
  g : OverSet F v → GK K
  prime : ∀ t, V.pullPrime (l t) = w.comap (ringAt (g t))
  ρ : ∀ t, decomp (l t) →* decomp w
  continuous : ∀ t, Continuous (ρ t)
  injective : ∀ t, Function.Injective (ρ t)
  apply : ∀ t a, (ρ t a).val = g t * V.emb a.val * (g t)⁻¹
  range : ∀ t s, s ∈ (ρ t).range ↔ π s.val • (π (g t) • origin H) = π (g t) • origin H
  cover : ∀ a : X₀ H, ∃ t, ∃ s : decomp w, π s.val • (π (g t) • origin H) = a

def PrimeFrame.x (Y : PrimeFrame V π H v w) (t : OverSet F v) : X₀ H :=
  π (Y.g t) • origin H

lemma PrimeFrame.stabilizer (Y : PrimeFrame V π H v w) (t : OverSet F v) (s : decomp w) :
    s ∈ (Y.ρ t).range ↔ π s.val • Y.x t = Y.x t := Y.range t s
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDPrimeTransport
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
set_option maxHeartbeats 370000
open Vector
variable {v : Place K} {w : RootIdeal K} {l : RootIdeal F} {g : GK K}
namespace PrimeFrame

lemma choose_lift (V : FieldView K F) (hw : Above w v) (t : OverSet F v) :
    ∃ (l : RootIdeal F) (g : GK K), Above l t.val ∧ V.pullPrime l = w.comap (ringAt g) := by
  obtain ⟨l,hl⟩ := prime_above t.val
  have ha := V.above_below hl
  rw [t.property] at ha
  obtain ⟨g,hg⟩ := IntegralLevels.transitive v _ _ ha hw
  exact ⟨l,g,hl,Ideal.ext fun a => (hg a).symm⟩

lemma moved_eq (he : V.pullPrime l = w.comap (ringAt g)) :
    Completions.moved V w g⁻¹ = l := by
  rw [Completions.moved,inv_inv,← he,V.transfer_back]

lemma decomposition (he : V.pullPrime l = w.comap (ringAt g)) (k : GK F) :
    g * V.emb k * g⁻¹ ∈ decomp w ↔ k ∈ decomp l := by
  have h := Completions.moved_relation (R:=V) (s:=g⁻¹) (t:=g⁻¹) (l:=w) (g:=k)
  rw [moved_eq he,inv_inv] at h
  exact h.symm

def transport (he : V.pullPrime l = w.comap (ringAt g)) : decomp l →* decomp w :=
  MonoidHom.mk' (fun a => ⟨g * V.emb a.val * g⁻¹,(decomposition he _).mpr a.prop⟩)
    (fun a b => Subtype.ext (by
      change g * V.emb (a.val * b.val) * g⁻¹ =
        g * V.emb a.val * g⁻¹ * (g * V.emb b.val * g⁻¹)
      rw [map_mul];group))

lemma transport_continuous (he : V.pullPrime l = w.comap (ringAt g)) :
    Continuous (transport he) := by
  have f := V.continuous.comp (continuous_subtype_val (p:=fun a => a ∈ decomp l))
  exact ((continuous_const.mul f).mul continuous_const).subtype_mk _

lemma transport_injective (he : V.pullPrime l = w.comap (ringAt g)) :
    Function.Injective (transport he) := by
  intro a b h
  have e : g * V.emb a.val * g⁻¹ = g * V.emb b.val * g⁻¹ := congrArg Subtype.val h
  exact Subtype.ext (V.injective (mul_left_cancel (mul_right_cancel e)))

lemma origin_iff (H : Subgroup G) (x : G) : x • origin H = origin H ↔ x ∈ H := by
  constructor
  · intro h
    change x • ((1:G) : X₀ H) = ((1:G) : X₀ H) at h
    rw [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one] at h
    simpa only [inv_one,one_mul] using QuotientGroup.eq.mp h.symm
  exact fun hx => Vector.stabilizer H ⟨x,hx⟩

lemma transport_range (e : V.emb.range = H.comap π)
    (he : V.pullPrime l = w.comap (ringAt g)) (s : decomp w) :
    s ∈ (transport he).range ↔
      π s.val • (π g • origin H) = π g • origin H := by
  have hs : s ∈ (transport he).range ↔ g⁻¹ * s.val * g ∈ V.emb.range := by
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,by change _ = g⁻¹ * (g * V.emb a.val * g⁻¹) * g;group⟩
    rintro ⟨a,ha⟩
    have hh : g * V.emb a * g⁻¹ = s.val := by rw [ha];group
    exact ⟨⟨a,(decomposition he a).mp (hh.symm ▸ s.property)⟩,Subtype.ext hh⟩
  rw [hs,e]
  change π (g⁻¹ * s.val * g) ∈ H ↔ _
  rw [← origin_iff,map_mul,map_mul,map_inv,mul_smul,mul_smul,inv_smul_eq_iff]

end PrimeFrame
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDPrimeOrbits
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
set_option maxHeartbeats 370000
open Vector
variable {v : Place K} {w : RootIdeal K} {l : RootIdeal F} {g : GK K}
open PrimeFrame

lemma covered (q : Restricted S π) (e : V.emb.range = H.comap π) (hw : Above w v)
    (l : OverSet F v → RootIdeal F) (g : OverSet F v → GK K)
    (hl : ∀ t, Above (l t) t.val)
    (hg : ∀ t, V.pullPrime (l t) = w.comap (ringAt (g t))) (a : X₀ H) :
    ∃ t, ∃ s : decomp w, π s.val • (π (g t) • origin H) = a := by
  obtain ⟨j,hj⟩ := q.quotient.surjective (rep H a)
  obtain ⟨u,hu⟩ := V.transfer_above (moved_above hw j)
  let t : OverSet F v := ⟨u,V.below_eq (moved_above hw j) hu⟩
  have h : Above (Completions.moved V w j⁻¹) t.val := by
    rw [Completions.moved,inv_inv];exact hu
  have h' : Above (Completions.moved V w (g t)⁻¹) t.val := by
    rw [moved_eq (hg t)];exact hl t
  obtain ⟨k,hk⟩ := (Completions.moved_same IntegralLevels.transitive h h').mp rfl
  rw [inv_inv] at hk
  refine ⟨t,⟨_,hk⟩,?_⟩
  have hs := (origin_iff H (π (V.emb k))).mpr (e.le ⟨k,rfl⟩)
  change π (j * V.emb k * (g t)⁻¹) • (π (g t) • origin H) = a
  rw [← mul_smul,← map_mul,inv_mul_cancel_right,map_mul,hj,mul_smul,hs,Vector.reaches]

def primeFrame (q : Restricted S π) (e : V.emb.range = H.comap π) (hw : Above w v) :
    PrimeFrame V π H v w := by
  choose l g hl hg using choose_lift V hw
  exact ⟨l,hl,g,hg,fun t => transport (hg t),fun t => transport_continuous (hg t),
    fun t => transport_injective (hg t),fun _ _ => rfl,fun t => transport_range e (hg t),
    covered q e hw l g hl hg⟩


end Earth
end BUFM.PositiveBG.Signed
end

end


-- LCPadicFieldNorm
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/Norm.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-! # Norms from the extended valuation on the fixed algebraic closure

The absolute value is defined through any embedding into the fixed closure. The
action on the completion preserves the norm, so the resulting value is independent
of the embedding. The product over all embeddings then gives discreteness.
-/
open Polynomial
open BUFM.PositiveBG.Specialization.NormExtension
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed Inertial

namespace PadicField

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]

noncomputable def extVal : Compatible ℚ_[p] (A p) :=
  Classical.choice Compatible.exists_ring

variable [Algebra.IsAlgebraic ℚ_[p] K]

noncomputable def inc : K →ₐ[ℚ_[p]] A p := IsAlgClosed.lift

noncomputable def nrm : AbsoluteValue K ℝ :=
  (extVal p).absolute.comp (f := (inc p K).toRingHom) (inc p K).injective

variable {p K}

theorem ext_norm (a : A p) :
    ‖emb (standardCp p) a‖ = (extVal p).absolute a := by
  letI := (extVal p).absolute.toNormedField
  exact UniformSpace.Completion.norm_coe a

theorem conjugate (g : G p) (a : A p) :
    (extVal p).absolute (g a) = (extVal p).absolute a := by
  rw [←ext_norm, ←ext_norm, ←on_base]
  exact RationalSen.preserves_norm (standardCp p) g _

theorem same_value (f : K →ₐ[ℚ_[p]] A p) (x : K) :
    (extVal p).absolute (f x) = nrm p K x := by
  have he : aeval (inc p K x) (minpoly ℚ_[p] (f x)) = 0 := by
    rw [minpoly.algHom_eq f f.injective, aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _) he
  rw [←hg,conjugate]
  rfl

@[simp]
theorem nrm_algebraMap (a : ℚ_[p]) : nrm p K (algebraMap ℚ_[p] K a) = ‖a‖ := by
  rw [←same_value (inc p K), AlgHom.commutes]
  exact (extVal p).isometry a

theorem nrm_nonneg (x : K) : 0 ≤ nrm p K x := apply_nonneg _ x

@[simp]
theorem nrm_eq_zero_iff {x : K} : nrm p K x = 0 ↔ x = 0 := map_eq_zero_iff_eq_zero _

theorem nrm_pos_iff {x : K} : 0 < nrm p K x ↔ x ≠ 0 := by
  rw [(nrm_nonneg x).lt_iff_ne, ne_comm, Ne, nrm_eq_zero_iff]

@[simp]
theorem nrm_mul (x y : K) : nrm p K (x * y) = nrm p K x * nrm p K y := map_mul _ x y

@[simp]
theorem nrm_one : nrm p K 1 = 1 := map_one _

@[simp]
theorem nrm_pow (x : K) (n : ℕ) : nrm p K (x ^ n) = nrm p K x ^ n := map_pow _ x n

@[simp]
theorem nrm_inv (x : K) : nrm p K x⁻¹ = (nrm p K x)⁻¹ := by
  exact map_inv₀ _ x

@[simp]
theorem nrm_div (x y : K) : nrm p K (x / y) = nrm p K x / nrm p K y := by
  rw [div_eq_mul_inv, nrm_mul, nrm_inv, div_eq_mul_inv]

@[simp]
theorem nrm_zpow (x : K) (n : ℤ) : nrm p K (x ^ n) = nrm p K x ^ n := by
  rcases n with n | n
  · simp
  · simp [zpow_negSucc]

@[simp]
theorem nrm_neg (x : K) : nrm p K (-x) = nrm p K x := map_neg_eq_map _ x

theorem nrm_add_le_max (x y : K) : nrm p K (x + y) ≤ max (nrm p K x) (nrm p K y) :=
  by
    change (extVal p).absolute (inc p K (x+y)) ≤ _
    rw [map_add]
    exact (extVal p).triangle _ _

theorem nrm_sub_le_max (x y : K) : nrm p K (x - y) ≤ max (nrm p K x) (nrm p K y) := by
  simpa [sub_eq_add_neg] using nrm_add_le_max x (-y)

theorem nrm_add_eq_left {x y : K} (h : nrm p K y < nrm p K x) : nrm p K (x + y) = nrm p K x := by
  refine le_antisymm ((nrm_add_le_max x y).trans (max_le le_rfl h.le)) ?_
  by_contra! H
  have : nrm p K x ≤ max (nrm p K (x + y)) (nrm p K y) := by
    simpa using nrm_sub_le_max (x + y) y
  exact (not_le_of_gt (max_lt H h)) this

theorem nrm_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, nrm p K (f i) ≤ c) : nrm p K (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (nrm_add_le_max _ _).trans (max_le (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi])))

/-- The absolute value only depends on the minimal polynomial over `ℚ_[p]`: it is invariant under
`ℚ_[p]`-algebra homomorphisms. -/
theorem nrm_map {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L]
    (f : K →ₐ[ℚ_[p]] L) (x : K) : nrm p L (f x) = nrm p K x := by
  exact (same_value ((inc p L).comp f) x)

/-- Compatibility of the absolute values in a tower. -/
theorem nrm_algebraMap_tower {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L]
    [Algebra K L] [IsScalarTower ℚ_[p] K L] (x : K) :
    nrm p L (algebraMap K L x) = nrm p K x :=
  nrm_map (IsScalarTower.toAlgHom ℚ_[p] K L) x

/-- The absolute value is invariant under `ℚ_[p]`-algebra automorphisms. -/
theorem nrm_algEquiv (σ : K ≃ₐ[ℚ_[p]] K) (x : K) : nrm p K (σ x) = nrm p K x :=
  nrm_map σ.toAlgHom x

/-- An element satisfying a monic equation whose lower coefficients have norm `≤ 1` has norm
`≤ 1`. -/
theorem nrm_le_one_of_monic_root {x : K} (f : K[X]) (hf : f.Monic) (hroot : aeval x f = 0)
    (hcoeff : ∀ i, nrm p K (f.coeff i) ≤ 1) : nrm p K x ≤ 1 := by
  by_contra! hx
  have hdeg : 0 < f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [hf.natDegree_eq_zero.1 h] at hroot; simp at hroot
    · exact h
  -- `x ^ d = - ∑_{i < d} a_i x ^ i`, and the right side is too small.
  have key : x ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_smul] at hroot
    simp only [smul_eq_mul] at hroot
    linear_combination hroot
  have hlt : nrm p K (∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i) <
      nrm p K x ^ f.natDegree := by
    have hpos : 0 < nrm p K x ^ (f.natDegree - 1) := pow_pos (one_pos.trans hx) _
    refine lt_of_le_of_lt (nrm_sum_le _ _ hpos.le fun i hi ↦ ?_) ?_
    · rw [nrm_mul, nrm_pow]
      calc nrm p K (f.coeff i) * nrm p K x ^ i ≤ 1 * nrm p K x ^ i := by
            gcongr; exact hcoeff i
        _ ≤ nrm p K x ^ (f.natDegree - 1) := by
            rw [one_mul]
            exact pow_le_pow_right₀ hx.le (by simp at hi; omega)
    · exact pow_lt_pow_right₀ hx (by omega)
  rw [← nrm_pow, key, nrm_neg] at hlt
  exact hlt.false

theorem norm_product [FiniteDimensional ℚ_[p] K] (x : K) :
    ‖Algebra.norm ℚ_[p] x‖ = nrm p K x ^ Module.finrank ℚ_[p] K := by
  rw [←(extVal p).isometry, Algebra.norm_eq_prod_embeddings _ (A p), map_prod]
  simp_rw [same_value]
  rw [Finset.prod_const, Finset.card_univ, AlgHom.card]

noncomputable def nrmAlgebra (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    letI := (nrm p K).toNormedField
    NormedAlgebra ℚ_[p] K :=
  letI := (nrm p K).toNormedField
  ⟨fun a x ↦ by
    rw [Algebra.smul_def, norm_mul]
    exact (congrArg (fun v ↦ v * ‖x‖) (nrm_algebraMap (K:=K) a)).le⟩

end PadicField



end
