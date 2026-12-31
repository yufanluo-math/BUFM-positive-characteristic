import CoreBatch10278
import BUFM.FieldView
import CoreBatch10459
import CoreBatch10017
import CoreBatch00113
import CoreBatch10357
import CoreBatch10112


-- LCFieldIntegral
section



/-! # The model of a finite extension in the specified common closure -/
namespace BUFM.LocalNorm
open PositiveBG Reduction IsLocalRing
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

universe u
variable {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)] [CharZero S]
    [CharP (ResidueField R) p] [Algebra ℤ_[p] R]
    [Algebra (FractionRing R) (FractionRing S)]
    {E : Type u} [Field E] [Algebra (FractionRing R) E]
    [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] (FractionRing R) E]

abbrev integerEmbedding (e : FractionRing S ≃ₐ[FractionRing R] E) : S →+* E :=
  e.toRingHom.comp (algebraMap S (FractionRing S))

theorem fractional (e : FractionRing S ≃ₐ[FractionRing R] E) :
    letI := (integerEmbedding e).toAlgebra
    IsFractionRing S E := by
  letI := (integerEmbedding e).toAlgebra
  haveI : FaithfulSMul S E := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact e.injective.comp (IsFractionRing.injective S _)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (A := S) z
  exact ⟨a,b,map_div₀ e _ _⟩

theorem integralModel (j : R →+* S) [IsLocalHom j]
    (hj : ∀ a, algebraMap (FractionRing R) (FractionRing S)
        (algebraMap R (FractionRing R) a) = algebraMap S (FractionRing S) (j a))
    (e : FractionRing S ≃ₐ[FractionRing R] E) :
    letI := (integerEmbedding e).toAlgebra
    IsIntegralClosure S ℤ_[p] E := by
  haveI : CharP (ResidueField S) p := charP_of_injective_ringHom (ResidueField.map j).injective p
  let κ := j.comp (algebraMap ℤ_[p] R)
  letI := κ.toAlgebra
  letI := (integerEmbedding e).toAlgebra
  haveI : IsScalarTower ℤ_[p] S E := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply ℤ_[p] (FractionRing R) E,
      IsScalarTower.algebraMap_apply ℤ_[p] R (FractionRing R)]
    change _ = e (algebraMap S (FractionRing S) (j (algebraMap ℤ_[p] R a)))
    rw [← hj, e.commutes]
  haveI : IsFractionRing S E := fractional e
  haveI : Module.Finite ℤ_[p] S := Coefficient.finite_scalar_map (V := ⟨S⟩) κ
  exact IsIntegralClosure.of_isIntegrallyClosed _ _ _

end
end BUFM.LocalNorm



end


-- LAdmissible
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Parabolic Jacquet.Factors Control
open Blocks Blocks.Nested
open Filter Topology PositiveBG.PlaceRing

theorem finite_translate_test {G K V W : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Nontrivial W] {r : G →* End K V} (hs : Factors.Simple r)
    {B U : Subgroup G} (hb : Iterated.CompactMod B) (hu : IsOpen (U : Set G))
    {A : V →ₗ[K] W} (ha : Function.Surjective A)
    (hz : ∀ b : B, ∀ x, A x = 0 → A (r b.val x) = 0)
    (hf : ∀ g : G, ∃ D : Submodule K W, FiniteDimensional K D ∧
      ∀ x ∈ FixSpace (r.comp U.subtype), A (r g x) ∈ D) :
    FiniteDimensional K (FixSpace (r.comp U.subtype)) := by
  obtain ⟨M,hM,hm⟩ := hb
  let f (g : G) := {x | g⁻¹*x ∈ U}
  obtain ⟨T,hT⟩ := hM.elim_finite_subcover f
    (fun g ↦ hu.preimage (continuous_const.mul continuous_id))
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g,by simp [f,U.one_mem]⟩)
  choose D hd he using hf
  letI : ∀ g : T, FiniteDimensional K (D g.val) := fun g ↦ hd g.val
  let X := FixSpace (r.comp U.subtype)
  let p : ↥X →ₗ[K] ∀ g : T, D g.val := LinearMap.pi fun g ↦
    ((A.comp (r g.val)).comp X.subtype).codRestrict (D g.val) (fun x ↦ he _ x x.prop)
  apply FiniteDimensional.of_injective p
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have hk (g : G) (hg : g ∈ T) : A (r g x.val) = 0 :=
    congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hx) ⟨g,hg⟩)
  have hh : orbit r x.val ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨b,k,hk',hg⟩ := hm g
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hT hk')
    obtain ⟨ht,hkt⟩ := Set.mem_iUnion.mp ht
    have heq : r (t⁻¹*k) x.val = x.val := x.prop ⟨_,hkt⟩
    have hh' : r k x.val = r t x.val := by
      simpa only [← End.mul_apply,← map_mul,mul_inv_cancel_left] using congrArg (r t) heq
    apply LinearMap.mem_ker.mpr
    change A (r g x.val) = 0
    rw [hg,map_mul,End.mul_apply,hh']
    exact hz _ _ (hk t ht)
  change x = 0
  apply Subtype.ext
  change x.val = 0
  apply Classical.byContradiction
  intro hn
  obtain ⟨w,hw⟩ := exists_ne (0:W)
  obtain ⟨v,rfl⟩ := ha w
  exact hw (LinearMap.mem_ker.mp (hh (hs.all hn v)))

variable {ι F V : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}
    {C : Cut ι} {v : P.Valuation} (T : PanelTopology P) {U : Subgroup (GL ι P.F)}
    (Y : Cut.Piece C P v (1 : Multiplicative ℤ →* Fˣ) r)

theorem fixed_piece (hu : letI := T.top; IsOpen (U : Set (GL ι P.F))) (g : GL ι P.F) :
    letI := T.top
    ∃ K : ∀ i, Subgroup (GL (C.D i) P.F),
      (∀ i, IsOpen (K i : Set (GL (C.D i) P.F))) ∧
      (∀ i, IsCompact (K i : Set (GL (C.D i) P.F))) ∧
      ∀ x ∈ FixSpace (r.comp U.subtype), Y.A (r g x) ∈ Factors.fixed Y.R K := by
  letI := T.top
  letI := T.ring
  let f (i : C.I) : GL (C.D i) P.F →* GL ι P.F :=
    (MulAut.conj g⁻¹).toMonoidHom.comp ((C.d.group P).subtype.comp
      ((C.d.put P).comp (MonoidHom.mulSingle (fun j ↦ GL (C.D j) P.F) i)))
  have h (i : C.I) : Continuous (f i) := by
    have hp := (C.d.put_cont P).comp (continuous_mulSingle (π:=fun j ↦ GL (C.D j) P.F) i)
    exact (continuous_const.mul (continuous_subtype_val.comp hp)).mul continuous_const
  let K (i : C.I) := P.hyp (C.D i) ⊓ U.comap (f i)
  have ho (i) : IsOpen (U.comap (f i) : Set (GL (C.D i) P.F)) := hu.preimage (h i)
  refine ⟨K,fun i ↦ (T.open_gl _).isOpen_range.inter (ho i),
    fun i ↦ (T.compact_gl _).inter_right ((U.comap (f i)).isClosed_of_isOpen (ho i)),?_⟩
  intro x hx i a ha
  let p := C.d.put P (Pi.mulSingle i a)
  have he : r (g⁻¹ * p.val * (g⁻¹)⁻¹) x = x := hx ⟨f i a,ha.2⟩
  have he' : r p.val (r g x) = r g x := by
    simpa only [inv_inv,← End.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel,one_mul]
      using congrArg (r g) he
  have h := Y.acts p (r g x)
  rw [he',MonoidHom.one_apply,Units.val_one,one_smul] at h
  unfold p at h
  rw [tuple_put] at h
  exact h.symm

theorem local_admissible [IsAlgClosed F] [Uncountable F] [CharZero F] [Nonempty ι]
    (v : P.Valuation)
    (h : letI := T.top; letI := T.ring; Panel.Frame.IrreducibleSmooth (P:=P) r)
    (hu : letI := T.top; IsOpen (U : Set (GL ι P.F))) :
    FiniteDimensional F (FixSpace (r.comp U.subtype)) := by
  letI := T.top
  letI := T.ring
  haveI := h.nonzero
  obtain ⟨C,hC,hl⟩ := Cut.longest (P:=P) r
  obtain ⟨Y⟩ := C.piece v T (1 : Multiplicative ℤ →* Fˣ) h hC
  refine finite_translate_test h.simple (Blocks.Nested.compact C.d P v T) hu Y.onto ?_ ?_
  · intro b x hx
    rw [Y.acts,hx,map_zero,smul_zero]
  intro g
  obtain ⟨K,ho,hk,he⟩ := fixed_piece T Y hu g
  obtain ⟨x,hx⟩ := exists_ne (0:Y.W)
  have hr := Y.smooth T h
  refine ⟨_,finite_fixed hr Y.simple hx hk ?_,he⟩
  intro i
  have hc : Factors.Cuspidal P (slot Y.R i) := Y.cuspidal hl i
  exact hc.finite T v _ (ho i) (Slot.local_action (D:=C.D) (P:=P) T hr i)
    (scalar_slot C.D T v _ Y.simple hr hx i) x

#print axioms local_admissible

end BUFM.LLC
end

end


-- PencilTwists
section



/-! Transport of the projective fixed point counts through the reduction of the diagonal group. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
namespace Fermat
variable {J K E F Ω : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] [Field Ω]

def change (J : Type u) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E) :
    (J → rootsOfUnity m K) ≃ (J → rootsOfUnity m E) :=
  Equiv.arrowCongr (Equiv.refl J) ρ.toEquiv

def kappa (j : K →+* Ω) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E) : rootsOfUnity m E →* Ω :=
  (j.toMonoidHom.comp ((Units.coeHom K).comp (rootsOfUnity m K).subtype)).comp
    ((invMonoidHom : rootsOfUnity m K →* rootsOfUnity m K).comp ρ.symm.toMonoidHom)

theorem faithful (j : K →+* Ω) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E) :
    Injective (kappa j ρ) := by
  intro a b h
  apply ρ.symm.injective
  apply inv_injective
  apply Subtype.ext
  apply Units.ext
  exact j.injective h

theorem kappa_value (j : K →+* Ω) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (s : J → ZMod m) (z : J → rootsOfUnity m K) :
    Diamond.value (label j s) z⁻¹ =
      weight (fun b ↦ twist (kappa j ρ) b) s (change J ρ z) := by
  change j (∏ i, ((z i)⁻¹).val.val ^ (s i).val) = _
  rw [map_prod,weight]
  refine prod_congr rfl fun i _ ↦ ?_
  change j _ = kappa j ρ ((ρ (z i))^(s i).val)
  rw [map_pow (kappa j ρ)]
  change j _ = (j (((ρ.symm (ρ (z i)))⁻¹).val.val)) ^ _
  rw [ρ.symm_apply_apply,map_pow]

theorem product_label [IsAlgClosed E] [IsAlgClosed Ω] [CharZero Ω]
    (j : K →+* Ω) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    {s t : Characters J m}
    (h : ∀ g, Diamond.value (label j s.val) g * Diamond.value (label j t.val) g = 1) (a : ℤ) :
    Fourier.coeff (fun g ↦ (twisted (Fintype.card F) (change J ρ) a g:Ω))
        (Diamond.value (label j s.val)) *
      Fourier.coeff (fun g ↦ (twisted (Fintype.card F) (change J ρ) a g:Ω))
        (Diamond.value (label j t.val)) =
      (Fintype.card (J → rootsOfUnity m K):Ω)^2 * ↑((Fintype.card F)^(m-2)) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hj.symm ▸ NeZero.pos m)
  rw [Nat.cast_pow]
  exact product_coeff ho hm hj f d _ (faithful j ρ) s.prop.1 s.prop.2
    (kappa_value j ρ s.val) h a

end Fermat
end BUFM.PoleProof
end


end


-- PencilBalanced
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset BUFM.Dwork.Fermat
namespace Fermat
variable {J F Ω : Type u} [Fintype J] [Field F] [Fintype F] [Field Ω] [CharZero Ω]
    {m : ℕ} [NeZero m] {s : J → ZMod m}
    {χ : AddChar (ZMod m) (MulChar F Ω)}

variable {E : Type u} [Field E] [IsAlgClosed E]
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    {β : rootsOfUnity m E →* Ω} (hβ : Injective β)

include hβ in
theorem multiplicity_kernel (b : ZMod m) (y : F) :
    (∑ z, twist β b z * (multiplicity (tag f d) z y : Ω)) =
      Fintype.card (rootsOfUnity m E) * kernel (orbit f d β) b y := by
  by_cases hb : b = 0
  · have hz (x : rootsOfUnity m E) : twist β 0 x = 1 := by
      change β (x^(0:ZMod m).val) = 1
      rw [ZMod.val_zero,pow_zero,map_one]
    by_cases hy : y = 0 <;> simp [hb,hz,kernel,Dwork.Fermat.multiplicity,hy]
  have hc := cancellation (orbit_distinct f d hβ) (orbit_agree f d β) hb
  rw [kernel,if_neg hb]
  exact sum_multiplicity (a:=b) (π:=tag f d) (χ:=orbit f d β) (X:=fun b ↦ twist β b) hc (orbit_agree f d β b) y

include hβ in
theorem all_affine (s : J → ZMod m) :
    (∑ z, tupleChar (twist β) s z * (countAffine (tag f d) z:Ω)) =
      Fintype.card (J → rootsOfUnity m E) * balanced (orbit f d β) s := by
  simp only [countAffine,Nat.cast_sum,apply_ite (Nat.cast : ℕ → Ω),Nat.cast_prod,
    Nat.cast_zero,mul_sum,balanced]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  by_cases hy : ∑ i, y i = 0
  · simp only [hy,if_true,tupleChar,weight,←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i z ↦ twist β (s i) z * (multiplicity (tag f d) z (y i):Ω))]
    simp only [multiplicity_kernel f d hβ,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fun,Nat.cast_pow]
  · simp [hy]

def ambient (m q : ℕ) : ℤ := ∑ j ∈ range (m-2+1),(q:ℤ)^j

theorem ambient_cover (q : ℕ) (hm : 2 ≤ m) :
    (ambient m q:Ω) * ((q:Ω)-1) + 1 = (q:Ω)^(m-1) := by
  rw [ambient,Int.cast_sum]
  simp only [Int.cast_pow,Int.cast_natCast]
  rw [geom_sum_mul,sub_add_cancel,show m-2+1=m-1 by omega]

def middle (q : ℕ) (z : J → rootsOfUnity m E) : ℤ :=
  ambient m q - Nat.card (FixedLine q z)

theorem affine_relation (hm : 2 ≤ m) (z : J → rootsOfUnity m E) :
    (middle (Fintype.card F) z:Ω) * ((Fintype.card F:Ω)-1) =
      (Fintype.card F:Ω)^(m-1) - (countAffine (tag f d) z:Ω) := by
  rw [middle,Int.cast_sub,Int.cast_natCast,projective_count f d,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_sub Fintype.card_pos,Nat.cast_one,← ambient_cover (Fintype.card F) hm]
  ring

end Fermat
end BUFM.PoleProof
end


end


-- PencilSupport
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset BUFM.Dwork.Fermat
namespace Fermat
variable {J F Ω : Type u} [Fintype J] [Field F] [Fintype F] [Field Ω] [CharZero Ω]
    {m : ℕ} [NeZero m] {s : J → ZMod m}
    {χ : AddChar (ZMod m) (MulChar F Ω)}

variable {E : Type u} [Field E] [IsAlgClosed E]
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    {β : rootsOfUnity m E →* Ω} (hβ : Injective β)

open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces

include hβ d f in
theorem mono_sum (s : J → ZMod m) :
    ∑ z, tupleChar (twist β) s z =
      if s = 0 then (Fintype.card (J → rootsOfUnity m E):Ω) else 0 := by
  split
  · next h =>
    rw [h]
    have hz (x : rootsOfUnity m E) : twist β 0 x = 1 := by
      change β (x^(0:ZMod m).val) = 1
      rw [ZMod.val_zero,pow_zero,map_one]
    simp [tupleChar,weight,hz]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change s i ≠ 0 at hi
    unfold tupleChar weight
    rw [←Fintype.prod_sum (fun i z ↦ twist β (s i) z)]
    exact prod_eq_zero (mem_univ i) (cancellation (orbit_distinct f d hβ) (orbit_agree f d β) hi)

theorem off_balance [IsAlgClosed Ω] (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (hc : Injective χ) (hs : ¬ survives s) :
    balanced χ s = if s = 0 then (Fintype.card F:Ω)^(m-1) else 0 := by
  by_cases hn : ∀ i, s i ≠ 0
  · have hu := nonzero_sum hc hn (fun hv ↦ hs ⟨hn,hv⟩)
    have hne : s ≠ 0 := by
      obtain ⟨i⟩ := (Fintype.card_pos_iff (α:=J)).mp (hj.symm ▸ NeZero.pos m)
      intro h
      exact hn i (congrFun h i)
    rw [hu,if_neg hne]
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card F:Ω) ≠ 0)
  rw [at_zero_coordinate hc i hi,hj]
  split
  · rw [←pow_succ',Nat.sub_add_cancel (show 1 ≤ m by omega)]
  · rw [mul_zero]

include f d hβ in
theorem off_middle [IsAlgClosed Ω] (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (hs : ¬ survives s) :
    ∑ z, tupleChar (twist β) s z * (middle (Fintype.card F) z : Ω) = 0 := by
  have hq : (Fintype.card F:Ω)-1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α:=F)).ne')
  apply mul_right_cancel₀ hq
  rw [zero_mul,Finset.sum_mul]
  simp only [mul_assoc,affine_relation f d hm]
  simp only [mul_sub,sum_sub_distrib]
  rw [←Finset.sum_mul,mono_sum f d hβ,all_affine f d hβ,
    off_balance hm hj (orbit_distinct f d hβ) hs]
  split <;> simp

include f d in
theorem off_label {K : Type u} [Field K] [IsAlgClosed Ω]
    (j : K →+* Ω) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (hm : 2 ≤ m) (hj : Fintype.card J = m) (hs : ¬ survives s) :
    Fourier.coeff (fun g ↦ (middle (Fintype.card F) (change J ρ g) : Ω))
        (Diamond.value (label j s)) = 0 := by
  rw [←off_middle f d (faithful j ρ) hm hj hs]
  refine Fintype.sum_equiv (change J ρ) _ _ fun g ↦ ?_
  rw [kappa_value j ρ,mul_comm]

end Fermat
end BUFM.PoleProof
end


end
