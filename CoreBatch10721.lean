import Positive.Preparation
import Thm13Equivalent
import CoreBatch00358


-- DirectEmpty
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct

def Blank (p n : ℕ) : Prop := ∃ W : Witness.{u,v} p n, W.S = ∅
def First (p n : ℕ) : Prop := ∀ m < n, ¬ Blank.{u,v} p m

theorem first (C : GenericLaws.{u,v}) (h : Blank.{u,v} p n) :
    ∃ m, 2 ≤ m ∧ m ≤ n ∧ First.{u,v} p m ∧ Blank.{u,v} p m := by
  have h' : ∃ m, Blank.{u,v} p m := ⟨n,h⟩
  let m := Nat.find h'
  have h₀ : ∀ r, Blank.{u,v} p r → 2 ≤ r := by
    rintro (_|(_|r)) ⟨R,_⟩
    · exact (Nat.not_lt_zero _ R.pos).elim
    · exact (R.infinite (rank_one C.classAway R.finite R.cont R.ram R.torsion)).elim
    omega
  exact ⟨m,h₀ m (Nat.find_spec h'),Nat.find_min' h' h,
    fun _ hlt ↦ Nat.find_min h' hlt,Nat.find_spec h'⟩

theorem no_inertia (C : GenericLaws.{u,v}) (U : Witness.{u,v} p n) (hs : Away U.S p) :
    Blank.{u,v} p n := by
  have hf := U.finiteAway (C.frobenius _) (C.tame _ p Fact.out)
  obtain ⟨H,_,ho,hk⟩ := kill_away (C.conjugate U.K) hf U.cont U.ram U.finite
  obtain ⟨T⟩ := realization ho
  let V := U.restrictTo T ho
  have h : UnramifiedOutside ∅ V.r := by
    intro x _ w hw g hg
    let y := Reduction.below U.K (show Place T.E from x)
    by_cases hy : y ∈ U.S
    · exact hk y (hs y hy) _ (T.restrict_above hw) _ (T.f g).prop (T.restrict_inertia hg)
    exact U.ram y hy _ (T.restrict_above hw) _ (T.restrict_inertia hg)
  exact ⟨⟨V.K,V.D,V.pos,∅,Set.finite_empty,V.r,V.cont,h,V.torsion,V.infinite⟩,rfl⟩

theorem unramified_disc (C : GenericLaws.{u,v})
    {A : Type v} [CommRing A] [IsLocalRing A] (hn : 0 < n) (hc : Coefficients A p)
    {S : Set (Place K)} (hS : S.Finite) (ha : Away S p)
    {ρ : GK K →* GLn n A} (hr : AdicContinuous ρ)
    (hu : UnramifiedOutside S ρ) (he : ¬ (Set.range ρ).Finite) :
    ∃ m, 2 ≤ m ∧ m ≤ n ∧ First.{u,v} p m ∧ Blank.{u,v} p m := by
  haveI := hc.noeth
  obtain ⟨D,f,hc',hl,hf⟩ := detect_all C.classBound C.endDensity hn hc (C.pit _)
    (C.normalize _ hc.prime) hS hr hu he
  exact first C (no_inertia C ⟨K,D,hn,S,hS,change f ρ,change_continuous hr hl,
    change_ramification f hu,change_torsion f (torsion_of_away ha hu),hf⟩ ha)

theorem forbid (C : GenericLaws.{u,v}) (h : ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
    First.{u,v} p n → ¬ Blank.{u,v} p n) : Statement.{u,v} := by
  apply of_finite_primes
  apply GaloisModel.away_iff.mp
  apply Boston.quotient_unramified
  intro K _ _ p n hn A _ _ hc S hs ha ρ hr hu
  haveI : Fact p.Prime := ⟨hc.prime⟩
  by_contra he
  obtain ⟨m,hm,_,h₀,h₁⟩ := unramified_disc C hn hc hs ha hr hu he
  exact h p m hm h₀ h₁

end Direct

end BUFM.Theorem13
end



end


-- DirectPlane
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

/- Adapted from Positive.SquareZero and Positive.NoPlane for the least rank
among representations unramified at every finite prime. -/
namespace Direct
variable (U : Witness.{u,v} p n) (e : U.S = ∅)
include e
theorem minimal_slice (M : First.{u,v} p n) {D : Fin n → Prop}
    (a : Slice U.r D) (hi : ∃ i, D i) (hj : ∃ i, ¬ D i) :
    IsOpen (a.rep.ker : Set (GK U.K)) := by
  haveI := top_group (K := U.K)
  haveI := compact_galois (K := U.K)
  apply (finite_iff_open (a.continuous U.cont)).mp
  by_contra he
  apply (M _ (Slice.upper hj))
  exact ⟨⟨U.K,U.D,Slice.lower hi,U.S,U.finite,a.rep,a.continuous U.cont,
    fun v hv w hw g hg ↦ a.subker (MonoidHom.mem_ker.mpr (U.ram v hv w hw g hg)),
    fun v hv w hw g hg ↦ a.torsion (U.torsion v hv w hw g hg),he⟩,e⟩

theorem no_plane (C : AbelianExponent.{u}) (M : First.{u,v} p n)
    {d : ℕ} (hd : 0 < d) (hlt : d < n)
    (ht : ∀ g, Pattern.On (corner d) (U.r g).val) : False := by
  let D : Fin n → Prop := fun i ↦ i.val < d
  have hi : ∃ i, D i := ⟨⟨0,U.pos⟩,hd⟩
  have hj : ∃ i, ¬ D i := ⟨⟨d,hlt⟩,lt_irrefl _⟩
  have ha : Slice U.r D := by
    intro g h i _ k hk j hj
    rw [ht h j k (fun h₁ ↦ hj (h₁ hk)),mul_zero]
  have hb : Slice U.r (fun i ↦ ¬ D i) := by
    intro g h i hi k _ j hj
    rw [ht g i j (fun h₁ ↦ hj (fun he ↦ hi (h₁ he))),zero_mul]
  have hk := minimal_slice U e M ha hi hj
  have hl := minimal_slice U e M hb hj (hi.imp fun _ h ↦ not_not.mpr h)
  let J := ha.rep.ker ⊓ hb.rep.ker
  have h₀ : ∀ g ∈ J, ∀ i j, (¬ D i ∨ D j) → U.dev g i j = 0 := by
    intro g hg i j h
    change (U.r g).val i j - (1 : Matrix (Fin n) (Fin n) U.D.D) i j = 0
    apply sub_eq_zero.mpr
    by_cases hh : D i
    · exact ha.identity hg.1 _ _ hh (h.resolve_left (not_not.mpr hh))
    by_cases hj : D j
    · rw [ht g i j (fun h₁ ↦ hh (h₁ hj)),Matrix.one_apply_ne (show i ≠ j from
        fun he ↦ hh (he ▸ hj))]
    exact hb.identity hg.2 _ _ hh hj
  apply U.no_square_zero C (H := J) (hk.inter hl) (le_inf ha.subker hb.subker)
  intro x hx y hy
  ext i j
  rw [mul_apply,zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha' : D a
  · rw [h₀ x hx i a (Or.inr ha'),zero_mul]
  rw [h₀ y hy a j (Or.inl ha'),mul_zero]

theorem absolute (C : AbelianExponent.{u}) (L : FiniteExtensions.{v} p) (P : IwasawaGL.{v} p)
    (M : First.{u,v} p n) : SimpleOver (change (closedMap U.D) U.r) := by
  by_contra h
  obtain ⟨d,hd,h',W,f,hf,hl,S,hs⟩ := integral_split U.D L P h
  let T := U.extendTo W f hf
  apply no_plane (T.rotated S) e C M hd h'
  intro g
  change Pattern.On _ (rotate S (change f U.r) g).val
  rw [rotate_apply]
  exact hs g

theorem geom_open (C : AbelianExponent.{u}) (L : FiniteExtensions.{v} p) (P : IwasawaGL.{v} p)
    (M : First.{u,v} p n) (H : Subgroup (GK U.K)) (ho : IsOpen (H : Set (GK U.K))) :
    SimpleOver ((change (closedMap U.D) U.r).comp H.subtype) := by
  obtain ⟨T⟩ := realization ho
  intro W hW
  apply absolute (U.restrictTo T ho) (by change (Reduction.below (L:=T.E) U.K) ⁻¹' U.S = ∅;rw [e];rfl) C L P M W
  exact fun g ↦ hW (T.f g)


end Direct

end BUFM.Theorem13
end

end


-- DirectCoset
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
open Set
theorem finite_translate_test {G : Type*} [Group G] {L : Type*} [Field L]
    {r : G →* Matrix (Fin n) (Fin n) L} (A : Matrix (Fin n) (Fin n) L)
    (hf : (range fun g ↦ (A * r g).trace).Finite)
    {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ matrixSpan r) :
    (range fun g ↦ (A * x * r g).trace).Finite := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h,rfl⟩ := hx
    apply hf.subset
    rintro a ⟨g,rfl⟩
    exact ⟨h*g, by simp only [map_mul,mul_assoc]⟩
  | zero =>
    simp only [mul_zero,zero_mul]
    exact finite_range_const
  | add x y _ _ ih jh =>
    apply (ih.add jh).subset
    rintro a ⟨g,rfl⟩
    exact ⟨_, ⟨g,rfl⟩, _, ⟨g,rfl⟩, by simp only [mul_add,add_mul,Matrix.trace_add]⟩
  | smul a x _ ih =>
    apply (ih.image (fun v ↦ a • v)).subset
    rintro b ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,by simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]⟩

theorem finite_translate {G : Type*} [Group G] {L : Type*} [Field L]
    {r : G →* GLn n L} (A : GLn n L)
    (hf : (range fun g ↦ (A.val * (r g).val).trace).Finite)
    (hs : matrixSpan (matrices r) = ⊤) :
    (range r).Finite := by
  have h := finite_translate_test (r := matrices r) A.val hf
    (x := (A⁻¹).val) (by rw [hs]; exact Submodule.mem_top)
  rw [show A.val * (A⁻¹).val = 1 from A.val_inv] at h
  simp only [one_mul] at h
  have hf' := finite_of_trace_full h hs
  apply Set.Finite.of_finite_image (f := fun x : GLn n L ↦ x.val)
  · rw [← Set.range_comp]
    exact hf'
  exact fun _ _ _ _ h ↦ Units.ext h
end Direct

end BUFM.Theorem13
end



end


-- DirectDense
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
variable (U : Witness.{u,v} p n) (e : U.S = ∅) (C : GenericLaws.{u,v}) (M : First.{u,v} p n)
include e C M

theorem finite_restrict (J : Subgroup (GK U.K)) [J.FiniteIndex] :
    SimpleOver ((change (closedMap U.D) U.r).comp J.subtype) := by
  haveI := top_group (K := U.K)
  haveI := Subgroup.finiteIndex_of_le J.le_topologicalClosure
  exact dense_restrict _ U.cont (geom_open U e C.classBound (C.extensions p Fact.out)
    (C.iwasawa p Fact.out) M _
    (J.topologicalClosure.isOpen_of_isClosed_of_finiteIndex J.isClosed_topologicalClosure))

theorem abelian_restrict (J : Subgroup (GK U.K)) [J.FiniteIndex] (H : Subgroup J)
    [H.Normal] (h : AbelianAbove H) :
    SimpleOver (((change (closedMap U.D) U.r).comp J.subtype).comp H.subtype) := by
  haveI : NeZero n := ⟨U.pos.ne'⟩
  refine Clifford.simple_restriction (fun I hI ↦ ?_) h
  haveI : (I.map J.subtype).FiniteIndex :=
    ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hI.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=J))⟩
  intro W hw
  apply finite_restrict U e C M (I.map J.subtype) W
  rintro ⟨g,hg⟩
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hg
  exact hw ⟨a,ha⟩

theorem full (J : Subgroup (GK U.K)) [J.FiniteIndex]
    {L : Type v} [Field L] (f : U.D.D →+* L) (hf : Function.Injective f) :
    matrixSpan (matrices (change f (U.r.comp J.subtype))) = ⊤ := by
  let a := algebraMap U.D.D (FractionRing U.D.D)
  let r := U.r.comp J.subtype
  have hd : matrixSpan (matrices (change a r)) = ⊤ :=
    C.burnside (change a r) (finite_restrict U e C M J)
  have he : (IsFractionRing.lift hf : FractionRing U.D.D →+* L).comp a = f :=
    RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap hf x
  rw [← he]
  exact change_full (ρ := change a r) (IsFractionRing.lift hf : FractionRing U.D.D →+* L) hd

theorem full_cyclo (J : Subgroup (GK U.K)) [J.FiniteIndex]
    {L : Type v} [Field L] (f : U.D.D →+* L) (hf : Function.Injective f) :
    matrixSpan (matrices (change f (U.r.comp (U.cyclotomic ⊓ J).subtype))) = ⊤ := by
  let e' := (epsilon U.K p).comp J.subtype
  let H := e'.ker
  have ha : AbelianAbove H := by
    intro a b
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm (e' b),inv_mul_cancel]
  let a := algebraMap U.D.D (FractionRing U.D.D)
  let r := U.r.comp (U.cyclotomic ⊓ J).subtype
  have hd : matrixSpan (matrices (change a r)) = ⊤ := by
    apply C.burnside
    intro W hw
    apply abelian_restrict U e C M J H ha W
    exact fun g ↦ hw ⟨g.val.val,g.property,g.val.property⟩
  have he : (IsFractionRing.lift hf : FractionRing U.D.D →+* L).comp a = f :=
    RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap hf x
  rw [← he]
  exact change_full (ρ := change a r) (IsFractionRing.lift hf : FractionRing U.D.D →+* L) hd

end Direct

end BUFM.Theorem13
end



end


-- DirectOscillate
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
variable (U : Witness.{u,v} p n)

def tr (a : GK U.K) := (U.r a).val.trace

theorem tr_map {L : Type*} [CommRing L] (f : U.D.D →+* L) (a : GK U.K) :
    f (tr U a) = (change f U.r a).val.trace := by
  simp only [tr, Matrix.trace, diag_apply, map_sum]
  rfl

theorem oscillate (e : U.S = ∅) (C : GenericLaws.{u,v}) (M : First.{u,v} p n)
    (a : GK U.K) (J : Subgroup (GK U.K)) (ho : IsOpen (J : Set (GK U.K))) :
    (Set.range fun j : J ↦ tr U (a*j.val)).Infinite := by
  haveI := top_group (K := U.K)
  haveI := compact_galois (K := U.K)
  haveI := J.quotient_finite_of_isOpen ho
  haveI : J.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let f := algebraMap U.D.D (FractionRing U.D.D)
  let r := change f U.r
  have hi := IsFractionRing.injective U.D.D (FractionRing U.D.D)
  intro he
  apply infinite_change f hi (infinite_open U.cont U.infinite ho)
  apply finite_translate (r a) _ (full U e C M J f hi)
  apply (he.image f).subset
  rintro _ ⟨g,rfl⟩
  refine ⟨_,⟨g,rfl⟩,?_⟩
  exact (tr_map U f (a * g.val)).trans (by rw [map_mul]; rfl)

theorem avoid_zeros (a : GK U.K) {T : Set U.D.D} (ht : T.Finite) (h : tr U a ∉ T) :
    ∃ J : Subgroup (GK U.K), IsOpen (J : Set (GK U.K)) ∧
      ∀ b, a⁻¹ * b ∈ J → tr U b ∉ T := by
  haveI := top_group (K := U.K)
  induction T,ht using Set.Finite.induction_on with
  | empty => exact ⟨⊤,isOpen_univ,fun _ _ ↦ by simp⟩
  | @insert c T _ ht ih =>
    simp only [Set.mem_insert_iff,not_or] at h
    obtain ⟨J,ho,hj⟩ := ih h.2
    have hex : ∃ i, Ideal.Quotient.mk (maximalIdeal U.D.D ^ i) (tr U a) ≠
        Ideal.Quotient.mk (maximalIdeal U.D.D ^ i) c := by
      by_contra h'
      exact h.1 (Patch.eq_of_precisions _ (fun i ↦ Classical.byContradiction fun h₀ ↦ h' ⟨i,h₀⟩))
    obtain ⟨i,hne⟩ := hex
    let f := Ideal.Quotient.mk (maximalIdeal U.D.D ^ i)
    refine ⟨J ⊓ (change f U.r).ker,ho.inter (open_level U.cont i),?_⟩
    intro b hb
    simp only [Set.mem_insert_iff,not_or]
    refine ⟨fun he ↦ hne ?_,hj b hb.1⟩
    have hi := MonoidHom.mem_ker.mp hb.2
    rw [map_mul,map_inv,inv_mul_eq_one] at hi
    rw [← he,tr_map,tr_map,hi]
end Direct

end BUFM.Theorem13
end



end


-- DirectConst
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
theorem algebraic_zero {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra (ZMod p) A] {x : A} (ha : IsAlgebraic (ZMod p) x)
    (hx : x ∈ maximalIdeal A) : x = 0 := by
  let R := Algebra.adjoin (ZMod p) ({x} : Set A)
  haveI : Module.Finite (ZMod p) R := Algebra.finite_adjoin_simple_of_isIntegral ha.isIntegral
  haveI : Finite R := Module.finite_of_finite (ZMod p)
  let y : R := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ y^(p^i))
  have h : x ^ (p^i) = x ^ (p^j) := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact nil_or_constant (p:=p) h' hx h
  exact nil_or_constant (p:=p) h' hx h.symm

theorem constants_finite (D : Curves.Valuation.{v} p) [CharP D.D p] [Algebra (ZMod p) D.D] :
    {x : D.D | IsAlgebraic (ZMod p) x}.Finite := by
  apply Set.Finite.of_finite_image (f:=residue D.D) (Set.toFinite _)
  intro x hx y hy h
  apply sub_eq_zero.mp
  apply algebraic_zero (IsAlgebraic.sub hx hy)
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact h
end Direct

end BUFM.Theorem13
end


end


-- DirectOrder
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
open Polynomial
theorem periodic_tr {A : Type*} [CommRing A] [CharP A p] [Algebra (ZMod p) A]
    [Nonempty (Fin n)] {X : GLn n A} (hx : IsOfFinOrder X) :
    IsAlgebraic (ZMod p) (X.val.trace) := by
  let S := Submonoid.powers X
  haveI : Finite S := hx.finite_powers.to_subtype
  let Y (i : ℕ) : S := ⟨X ^ p ^ i,⟨_,rfl⟩⟩
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite Y
  have hne : p^i ≠ p^j := fun h ↦ hn (Nat.pow_right_injective
    (Fact.out : p.Prime).one_lt h)
  refine ⟨Polynomial.X ^ (p^i) - Polynomial.X ^ (p^j), sub_ne_zero.mpr ?_, ?_⟩
  · intro h
    exact hne (by simpa using congrArg natDegree h)
  · have h : (X ^ (p^i)).val.trace = (X ^ (p^j)).val.trace :=
      congrArg (fun y : S ↦ y.val.val.trace) he
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,trace_power,trace_power] at h
    rw [map_sub,map_pow,map_pow,aeval_X,sub_eq_zero]
    exact h
end Direct

end BUFM.Theorem13
end


end


-- DirectConverse
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
open scoped PositiveBG.Boston

theorem no_blank (H : Statement.{u,v}) (p n : ℕ) [Fact p.Prime] : ¬ Blank.{u,v} p n := by
  rintro ⟨U,e⟩
  haveI := top_group (K := U.K)
  let S := (∅ : Set (Place U.K))
  have h : relations S ≤ U.r.ker := by
    apply (rel_le (closed_kernel U.cont)).mpr
    rintro g ⟨v,hv,w,hw,hg⟩
    exact MonoidHom.mem_ker.mpr (U.ram v (by rw [e]; exact hv) w hw g hg)
  let r : Boston.GKS U.K S →* GLn n U.D.D := QuotientGroup.lift (relations S) U.r h
  have he : r.comp (Boston.projection S) = U.r := MonoidHom.ext fun g ↦
    QuotientGroup.lift_mk' _ h g
  have HC := GaloisModel.away_iff.mpr (to_finite_primes H)
  apply U.infinite
  rw [← he,Boston.same_range]
  apply HC U.K S Set.finite_empty U.D.D _ (by simp [S]) n r
  · exact (Boston.pullback_continuous r).mpr (he.symm ▸ U.cont)
  · rw [ringChar.eq U.D.D p]
    exact (Fact.out : p.Prime).ne_zero

theorem iff_no_blank (C : GenericLaws.{u,v}) :
    Statement.{u,v} ↔ ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
      First.{u,v} p n → ¬ Blank.{u,v} p n :=
  ⟨fun h p n _ _ _ ↦ no_blank h p n,forbid C⟩
end Direct

end BUFM.Theorem13
end


end


-- DirectDet
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
variable (W : Witness.{u,v} p n)

theorem det_open (h : Classes.HilbertClass W.K) (e : W.S = ∅) :
    IsOpen (((GeneralLinearGroup.det.comp W.r).ker) : Set (GK W.K)) := by
  haveI := top_group (K:=W.K)
  let a := GeneralLinearGroup.det.comp W.r
  let f (i : ℕ) := Ideal.Quotient.mk (maximalIdeal W.D.D ^ i)
  let d (i : ℕ) := (Units.map (f i).toMonoidHom).comp a
  have ho (i) : IsOpen ((d i).ker : Set (GK W.K)) := by
    apply Subgroup.isOpen_mono _ (open_level W.cont i)
    intro g hg
    change GeneralLinearGroup.map (f i) (W.r g) = 1 at hg
    change Units.map (f i).toMonoidHom (GeneralLinearGroup.det (W.r g)) = 1
    exact (GeneralLinearGroup.map_det (f i) (W.r g)).symm.trans (by rw [hg,map_one])
  have he : (a.ker : Set (GK W.K)) = ⋂ i : ℕ, ((d i).ker : Set (GK W.K)) := by
    ext g
    simp only [Set.mem_iInter,SetLike.mem_coe,MonoidHom.mem_ker]
    refine ⟨fun hg i ↦ by simp [d,hg],?_⟩
    intro hg
    apply Units.ext
    apply Patch.eq_of_precisions (maximalIdeal W.D.D)
    intro i
    rw [Units.val_one,map_one]
    exact congrArg Units.val (hg i)
  apply h ⊤ a.ker isOpen_univ le_top
  · rw [he]
    exact isClosed_iInter fun i ↦ Subgroup.isClosed_of_isOpen _ (ho i)
  · intro x _ y _
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm (a x),mul_inv_cancel]
  intro v w hw g _ hg
  change GeneralLinearGroup.det (W.r g) = 1
  rw [W.ram v (by simp [e]) w hw g hg,map_one]

end Direct

namespace Direct

/-- One finite extension with the prescribed congruence, determinant and cyclotomic conditions. -/
theorem shrink (U : Witness.{u,v} p n) (h : Classes.HilbertClass U.K) (e : U.S = ∅)
    (k m : ℕ) [NeZero m] :
    ∃ V : Witness.{u,v} p n, V.S = ∅ ∧ V.Trivial ∧
      (∀ g, g ∈ congruence V.r (maximalIdeal V.D.D ^ k)) ∧
      (∀ g, GeneralLinearGroup.det (V.r g) = 1) ∧
      (∃ z : V.K, IsPrimitiveRoot z m) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure U.K) m
  let L := IntermediateField.adjoin U.K ({ζ} : Set (AlgebraicClosure U.K))
  have hf : FiniteDimensional U.K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let H : Subgroup (GK U.K) :=
    ((reduct U.r).ker ⊓ congruence U.r (maximalIdeal U.D.D ^ k) ⊓
      (GeneralLinearGroup.det.comp U.r).ker) ⊓ L.fixingSubgroup
  have ho : IsOpen (H : Set (GK U.K)) :=
    (((open_reduction U.cont).inter (open_level U.cont k)).inter (det_open U h e)).inter ((InfiniteGalois.isOpen_iff_finite L).mpr hf)
  obtain ⟨T⟩ := realization ho
  have hz : T.e ζ ∈ Set.range (algebraMap T.E (AlgebraicClosure T.E)) := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    intro g _
    change actOn g (T.e ζ) = _
    rw [← T.compat]
    have h : (T.f g).val ∈ L.fixingSubgroup := (T.f g).property.2
    have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h ζ
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ))
    exact congrArg T.e he
  obtain ⟨z,he⟩ := hz
  refine ⟨U.restrictTo T ho,?_,fun g ↦ (T.f g).prop.1.1.1,fun g ↦ (T.f g).prop.1.1.2,
    fun g ↦ (T.f g).prop.1.2,z,?_⟩
  · change (Reduction.below (L:=T.E) U.K) ⁻¹' U.S = ∅
    rw [e]
    rfl
  apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap T.E (AlgebraicClosure T.E))
    _ (algebraMap T.E (AlgebraicClosure T.E)).injective
  rw [he]
  exact hζ.map_of_injective T.e.injective

end Direct

end BUFM.Theorem13
end


end
