import CoreBatch18123


-- BrPlain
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

open SinglePlace.Induction.GlobalArtin.RationalModulus

theorem pos_principal (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (x : Kˣ) (hx : ∀ τ : K →+* ℝ, 0 < τ x.val) :
    ideleSymbol d.every.theorems.fields.allFields hq (diagonal K x) = 1 := by
  haveI := finite_image hq
  let h := ((iff_symbols d.every).mp (global_transfer d.every)).positive
    K (restrict_image hq) x hx
  rw [←symbol_principal] at h
  have e := congrArg q.range.subtype h
  rw [map_symbol,map_one] at e
  exact e

theorem compare_symbol (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    {t : Ideles K →* H} (ht : IsLocallyConstant t)
    (hn : ∀ a ∈ GlobalArtin.narrow K, t a = 1)
    (hs : ∀ᶠ v : Place K in cofinite, ∀ x : Locals v, lv v x = 1 →
      t (slot v x) = localValue d.every.theorems.fields.allFields hq v x) :
    ∀ a, t a = ideleSymbol d.every.theorems.fields.allFields hq a := by
  let P := d.every.theorems.fields.allFields
  obtain ⟨r,hr,he⟩ := descend_classes ht hn
  have hp (a : Ideles K) (ha : a ∈ GlobalArtin.narrow K) : ideleSymbol P hq a = 1 := by
    obtain ⟨x,hx,rfl⟩ := ha
    exact pos_principal d hq x hx
  obtain ⟨s,hl,hu⟩ := descend_classes (symbol_lc P hq) hp
  have h : r = s := by
    apply density_ext hr hl
    filter_upwards [hs] with v hv
    have h₀ : rAt r v = rAt s v := by
      apply uniformizer_test
      intro x hx
      rw [rAt_eval,rAt_eval]
      exact (he (slot v x)).trans ((hv x hx).trans
        ((symbol_slot P hq v x).symm.trans (hu (slot v x)).symm))
    exact fun x ↦ DFunLike.congr_fun h₀ x
  subst s
  exact fun a ↦ (he a).symm.trans (hu a)

theorem symbol_mul (P : LocalSymbols.{u}) {a b : GK K →* H}
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (hc : IsLocallyConstant ⇑(a * b)) (x : Ideles K) :
    ideleSymbol P hc x = ideleSymbol P ha x * ideleSymbol P hb x := by
  unfold ideleSymbol
  simp only [MonoidHom.coe_mk,OneHom.coe_mk]
  rw [←finprod_mul_distrib (finite_evaluations P ha x) (finite_evaluations P hb x)]
  apply finprod_congr
  intro v
  obtain ⟨g,hg⟩ := Global.projection_onto K (P.contribution v (Fundamental.localPart v x))
  rw [evaluate_apply _ hg,evaluate_apply _ hg,evaluate_apply _ hg]
  rfl

theorem principal_square (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q) (x : Kˣ) :
    ideleSymbol d.every.theorems.fields.allFields hq (diagonal K x) ^ 2 = 1 := by
  rw [←map_pow,←map_pow]
  exact pos_principal d hq _ (fun τ ↦ by
    rw [Units.val_pow_eq_pow_val,map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero τ).mpr x.ne_zero))

theorem principal_mix (d : FiniteReciprocity.{u}) {a b : GK K →* H}
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (hc : IsLocallyConstant ⇑(a^2 * b)) (x : Kˣ) :
    ideleSymbol d.every.theorems.fields.allFields hc (diagonal K x) =
      ideleSymbol d.every.theorems.fields.allFields hb (diagonal K x) := by
  have hs : IsLocallyConstant ⇑(a*a) := ha.mul ha
  rw [symbol_mul _ (a:=a^2) (by rw [sq];exact hs) hb hc]
  have he := symbol_mul d.every.theorems.fields.allFields ha ha hs (diagonal K x)
  rw [←sq (ideleSymbol _ ha _),principal_square d] at he
  have h' : ∀ he : IsLocallyConstant ⇑(a^2),
      ideleSymbol d.every.theorems.fields.allFields he (diagonal K x) = 1 := by
    rw [sq]
    exact fun _ ↦ he
  rw [h',one_mul]

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrCorrect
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

open SinglePlace SinglePlace.BaseChange SinglePlace.BaseChange.Satake SinglePlace.BaseChange.Satake.Cuspidal
open Coefficient TameGeometry OrdinaryGrading
open GlobalArtin.Cyclotomy
variable {p : ℕ} [Fact p.Prime] {E F : Type u} [Field E] [Field F] [IsAlgClosed F]
    [CharZero E] [Algebra ℤ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsAlgClosed E] [Algebra.IsAlgebraic ℤ_[p] E]
    {P : AdicPlace p E} {z : AlgebraicClosure K}

theorem negative_adelic (B : LocalEmbeddings K P) {x : Kˣ} (hx : SingleNeg σ x) :
    Cyclotomy.correction B (diagonal K x) = includeUnits p E (-1) := by
  rw [Cyclotomy.value,principal_content]
  have e : normAbs (signedNorm K x) = -(signedNorm K x) :=
    Units.ext ((abs_val _).trans (abs_of_neg (norm_negative hx)))
  have h : (∏ τ, B.eval τ (diagonal K x)) = rationalUnits E (signedNorm K x) := by
    apply Units.ext
    change (Units.coeHom E) (∏ τ, B.eval τ (diagonal K x)) = algebraMap ℚ E (Algebra.norm ℚ x.val)
    rw [map_prod,Algebra.norm_eq_prod_embeddings]
    exact Finset.prod_congr rfl fun τ _ ↦ B.extend τ x.val
  rw [e,h,div_eq_iff_eq_mul]
  apply Units.ext
  change algebraMap ℚ E (signedNorm K x).val =
    algebraMap ℤ_[p] E (-1) * algebraMap ℚ E (-(signedNorm K x).val)
  rw [map_neg,map_one,map_neg,neg_mul_neg,one_mul]

theorem principal_three_aux (d : FiniteReciprocity.{u}) (h : IsPrimitiveRoot z p)
    (u : (ZMod p)ˣ →* Fˣ) (B : LocalEmbeddings K P)
    (C : AdicField (algebraMap ℤ_[p] E)) (hC : RayAvatar.SmallBalls C)
    (hB : Chosen P B) {x : Kˣ} (hx : SingleNeg σ x) :
    ideleSymbol d.every.theorems.fields.allFields (post_lc h u) (diagonal K x) = u (-1) := by
  obtain ⟨φ,hφ,he⟩ := extend_digit C u
  let t := φ.comp (Cyclotomy.correction B)
  have ht : IsLocallyConstant t := hφ.comp_continuous (Cyclotomy.continuous B C hC hB)
  have hn (x : Ideles K) (hx : x ∈ GlobalArtin.narrow K) : t x = 1 := by
    unfold t
    rw [MonoidHom.comp_apply,Cyclotomy.trivial B x hx,map_one]
  have eh := compare_symbol d (post_lc h u) ht hn (by
    filter_upwards [elsewhere K p] with v hv
    exact fun x h' ↦ slot_compatibility B _ h u φ he hv x h')
  rw [←eh,show t = _ from (rfl : t = φ.comp (Cyclotomy.correction B)),
    MonoidHom.comp_apply,negative_adelic B hx,he]
  have hneg : CyclicBound.digit p (-1) = -1 := by
    apply Units.ext
    change PadicInt.toZMod (-1 : ℤ_[p]) = (-1 : ZMod p)
    rw [map_neg,map_one]
  rw [hneg]

theorem principal_three (d : FiniteReciprocity.{u}) (h : IsPrimitiveRoot z p)
    (u : (ZMod p)ˣ →* Fˣ) {x : Kˣ} (hx : SingleNeg σ x) :
    ideleSymbol d.every.theorems.fields.allFields (post_lc h u) (diagonal K x) = u (-1) := by
  obtain ⟨v⟩ := pointAt K p
  let V := OrdinaryGrading.integral v
  let κ := OrdinaryGrading.scalar v
  haveI : CharZero V.D := PlaceRing.char_zero v.v
  obtain ⟨γ⟩ := comparison_exists V.D
  letI := Valued.mk' γ.A.valuation
  letI := ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[p] (Closure V.D) := closed_point κ
  obtain ⟨W⟩ := AdicPlace.exists_place p (Closure V.D)
  obtain ⟨B,hB⟩ := choose_maps (K:=K) W
  obtain ⟨_,A,hA⟩ := RayAvatar.practical
    (AlgebraicComparison.localField V κ γ (RingEquiv.refl _))
  exact principal_three_aux d h u B A hA hB hx

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrSeparated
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

theorem layer_degree {n : ℕ} [NeZero n] (A : Layer K)
    (i : A.Automorphism ≃* Multiplicative (ZMod n)) :
    finrank K A.E = n := by
  rw [← IsGalois.card_aut_eq_finrank,←Nat.card_eq_fintype_card]
  exact (Nat.card_congr (i.toEquiv.trans Multiplicative.toAdd)).trans (Nat.card_zmod _)

theorem character_eq {n : ℕ} (χ ψ : Carry.Character K n) (e : ∀ g, χ.val g = ψ.val g) :
    χ = ψ := by
  have he := funext e
  cases χ
  cases ψ
  congr

theorem vanishing (d : FiniteReciprocity.{u}) : PrimeVanishing d := by
  intro K f nf p h χ hl hs x hz
  obtain ⟨A,i,he⟩ := Carry.represent χ hl hs
  have eq : character χ hl = fromLayer A i :=
    character_eq _ _ (fun g ↦ congrArg Multiplicative.toAdd (he g).symm)
  rw [eq] at hz ⊢
  letI : NumberField A.E := NumberField.of_module_finite K _
  let V := FieldView.fromSubfield A.E
  have hp : (finrank K A.E).Prime := (layer_degree A i).symm ▸ h.out
  have hk : ∀ g, (fromLayer A i).val g = 0 → g ∈ V.emb.range := by
    intro g hg
    rw [←Step.kernel,MonoidHom.mem_ker]
    exact i.injective ((Multiplicative.toAdd.injective hg).trans (map_one i).symm)
  have hr := positive_bad V hk hz.2
  apply Carry.norm_zero
  apply hasse_prime d.every V hp x hr
  letI : CommGroup (A.E ≃ₐ[K] A.E) :=
    { (inferInstance : Group (A.E ≃ₐ[K] A.E)) with mul_comm := A.ab }
  exact fun v ↦ (cyclic_zero d v (restrict_locally V) i x).mp (hz.1 v)

/-- Hasse injectivity for all absolute degree-two classes over a number field. -/
theorem separated (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    Separated d K := separated_of_prime (vanishing d)

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrSupport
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

theorem support (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    UnramifiedAlmostEverywhere d K := by
  intro a
  haveI := compact_galois (K:=K)
  haveI : TotallyDisconnectedSpace (GK K) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨z,rfl⟩ := onto (twoBoundaries (Sc K)) (ZTwo (Sc K)) a
  obtain ⟨N,hs⟩ := split_normal z
  obtain ⟨y,he,hr⟩ := hs.normalize N.toOpenSubgroup.isOpen' smoothSc
    (one_zero N.toOpenSubgroup.isOpen')
  obtain ⟨S,hS,hN⟩ := InertialSupport.support N
  change {v | finiteAt d v (qTwo _ z) ≠ 0}.Finite
  rw [←he]
  apply eventually_cofinite.mp
  have hout : ∀ᶠ v in cofinite, v ∉ S := eventually_cofinite.mpr (by simpa using hS)
  filter_upwards [hout,entries_late y] with v hv hu
  let hw := (prime_above v).choose_spec
  let C := (chart_exists hw).some
  obtain ⟨a,ha,hc⟩ := Journal.Residue.restrictAt_explicit hw C y
  let H := N.toSubgroup.comap C.ρ
  have ho : IsOpen (H : Set (Loc v)) := N.toOpenSubgroup.isOpen'.preimage C.cont
  have hi : ∀ g : Loc v, ResiduePower (O v) g 1 → g ∈ H :=
    fun g hg ↦ hN v hv _ hw _ ((C.inertia_iff hw g).mp hg)
  have hz : Relative a H := by
    constructor
    · intro g h hh
      rw [hc,hr.right _ _ hh,map_zero]
    · intro h g hh
      rw [hc,hr.left _ _ hh,map_zero]
  have hzero := vanish (d (O v)) a ho hz hi (fun g h ↦ by rw [hc];exact hu _ _ _)
  change (AtCompletion.geometric (traces d v).pair).inv (restrictAt hw C (qTwo _ y)) = 0
  rw [ha,hzero,map_zero]

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrWide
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

local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H}

structure Wide (d : FiniteReciprocity.{u}) (S : Finset (Place K)) (f : Place K → QZ)
    (q : GK K →* H) : Prop where
  lc : IsLocallyConstant q
  onto : Function.Surjective q
  finite : ∀ v ∈ S, addOrderOf (f v) ∣ orderOf (q (symbolLift d v))
  real : ∀ (σ : K →+* ℝ) (c : GK K), RealLift (realEmb σ) c → q c ≠ 1

theorem wide (d : FiniteReciprocity.{u}) (S : Finset (Place K)) (f : Place K → QZ) :
    ∃ (H : Type u) (_ : CommGroup H) (_ : Finite H) (_ : IsCyclic H) (q : GK K →* H),
      Wide d S f q := by
  let n := ∏ v ∈ S, addOrderOf (f v)
  have hn : 0 < n := Finset.prod_pos (fun v _ ↦ circle_pos _)
  obtain ⟨a,ha,ht⟩ := simultaneous d (n:=n*4) (by positivity) S
  obtain ⟨b,hb,hs,hr⟩ := sign_exists K
  let χ := a^2*b
  have hl : IsLocallyConstant χ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha g,
      (IsLocallyConstant.iff_eventually_eq _).mp hb g] with h h₁ h₂
    simp only [χ,MonoidHom.mul_apply,MonoidHom.pow_apply,h₁,h₂]
  haveI := finite_image hl
  haveI : IsCyclic χ.range := inferInstance
  refine ⟨χ.range,inferInstance,inferInstance,inferInstance,χ.rangeRestrict,
    restrict_image hl,χ.rangeRestrict_surjective,?_,?_⟩
  · intro v hv
    rw [←Subgroup.orderOf_coe]
    change _ ∣ orderOf (a _ ^ 2 * b _)
    exact (Finset.dvd_prod_of_mem (fun w ↦ addOrderOf (f w)) hv).trans
      (sign_adjust (ht v hv) (hs _))
  · intro σ c hc h
    apply hr σ c hc
    have e : a c ^ 2 * b c = 1 := congrArg Subtype.val h
    rwa [sq,←map_mul,hc.square,map_one,one_mul] at e

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrSplitting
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

def charOf (hq : IsLocallyConstant q) (i : H ≃* Multiplicative (ZMod m)) : Carry.Character K m :=
  character (i.toMonoidHom.comp q) (hq.comp i)

theorem ker_vanish (hq : IsLocallyConstant q) (i : H ≃* Multiplicative (ZMod m))
    (x : Kˣ) : Split ((charOf hq i).classAt x) q.ker := by
  have he (g : q.ker) : (charOf hq i).val g.val = 0 := by
    change (i (q g.val)).toAdd = 0
    rw [show q g.val = 1 from g.property,map_one]
    rfl
  refine ⟨fun _ ↦ 0,IsLocallyConstant.const _,fun g h ↦ ?_⟩
  rw [classAt_apply,carry,he g,he h]
  simp [d₁]

theorem wide_slot (h : Wide d S f q) (i : H ≃* Multiplicative (ZMod m))
    (hv : v ∈ S) :
    ∃ x : Kˣ, finiteAt d v ((charOf h.lc i).value x) = f v := by
  obtain ⟨j,hj⟩ := circle_multiple (f v) (-fraction m (i (q (symbolLift d v))).toAdd) (by
    rw [order_fraction]
    exact h.finite v hv)
  refine ⟨chosen v ^ j,?_⟩
  rw [charOf,cyclic_at d v h.lc i.toMonoidHom,map_zpow,map_zpow,
    evaluate_apply h.lc (symbolLift_spec d v),map_zpow,toAdd_zpow,map_zsmul,←smul_neg]
  exact hj

theorem split_inter (hq : IsLocallyConstant q) (i : H ≃* Multiplicative (ZMod m))
    {z : ZTwo (Sc K)} (hw : Above w v) {x : Kˣ}
    (he : finiteAt d v (qTwo _ z) = finiteAt d v ((charOf hq i).value x)) :
    Split z (decomp w ⊓ q.ker) := by
  let y := (charOf hq i).classAt x
  have h₁ : Split (z-y) (decomp w) := by
    apply (finite_zero d hw _).mp
    rw [map_sub,map_sub,sub_eq_zero]
    exact he
  have h₂ : Split y q.ker := ker_vanish hq i x
  let U := decomp w ⊓ q.ker
  have h := (split_iff U _).mp (h₁.smaller inf_le_left)
  rw [map_sub,map_sub,(split_iff U _).mp (h₂.smaller inf_le_right),sub_zero] at h
  exact (split_iff U _).mpr h

theorem wide_split (z : ZTwo (Sc K)) (h : Wide d S (fun v ↦ finiteAt d v (qTwo _ z)) q)
    (i : H ≃* Multiplicative (ZMod m)) (hs : ∀ v ∉ S, finiteAt d v (qTwo _ z) = 0) :
    Split z q.ker := by
  obtain ⟨Z⟩ := Reduction.realization (H:=q.ker) (h.lc.isOpen_fiber 1)
  haveI := compact_galois (K:=Z.E)
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let V := Z.view
  let y := pull V.continuous (scChange V) z
  have hm (g : GK Z.E) : V.emb g ∈ q.ker := Z.image.le ⟨g,rfl⟩
  have hz : qTwo _ y = 0 := by
    apply separated d Z.E
    · intro v
      obtain ⟨w,hw⟩ := prime_above v
      apply (finite_zero d hw _).mpr
      have hu := V.above_below hw
      have hz' : Split z (decomp (V.pullPrime w) ⊓ q.ker) := by
        by_cases hv : Reduction.below K v ∈ S
        · obtain ⟨x,hx⟩ := wide_slot h i hv
          exact split_inter h.lc i hu hx.symm
        exact ((finite_zero d hu _).mp (hs _ hv)).smaller inf_le_left
      exact hz'.restrict V.continuous (scChange V) (fun g hg ↦ ⟨V.decomp_down hg,hm g⟩)
    · intro τ
      obtain ⟨g,hg⟩ := lift_exists τ
      exact (h.real _ _ (below_real V hg) (hm g)).elim
  have ht := ((split_top y).mpr hz).descend V.injective (by simp)
  apply ht.smaller
  intro g hg
  obtain ⟨a,rfl⟩ := Z.image.ge hg
  exact ⟨a,trivial,rfl⟩

theorem wide_cyclic (a : Br K) (h : Wide d S (fun v ↦ finiteAt d v a) q)
    (i : H ≃* Multiplicative (ZMod m)) (hs : ∀ v ∉ S, finiteAt d v a = 0) :
    ∃ x : Kˣ, a = (charOf h.lc i).value x := by
  obtain ⟨z,rfl⟩ := onto (twoBoundaries (Sc K)) (ZTwo (Sc K)) a
  apply cyclic_class (χ:=i.toMonoidHom.comp q) (h.lc.comp i) (i.surjective.comp h.onto)
  apply (wide_split z h i hs).smaller
  intro g hg
  exact i.injective ((show i (q g) = 1 from hg).trans (map_one i).symm)

/-- Each absolute class over a number field is cyclic. -/
theorem cyclic (d : FiniteReciprocity.{u}) (a : Br K) :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ χ : Carry.Character K n, ∃ x : Kˣ, a = χ.value x := by
  let S := (support d K a).toFinset
  obtain ⟨H,_,_,_,q,h⟩ := wide d S (fun v ↦ finiteAt d v a)
  let i := (zmodCyclicMulEquiv (show IsCyclic H from inferInstance)).symm
  haveI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  refine ⟨_,inferInstance,charOf h.lc i,wide_cyclic a h i ?_⟩
  intro v hv
  exact not_not.mp (fun he ↦ hv ((support d K a).mem_toFinset.mpr he))

end BUFM.PositiveBG.GlobalBrauer
end







end


-- BrTotals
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

def read (i : H ≃* Multiplicative (ZMod m)) (x : H) : QZ := -fraction m (i x).toAdd

theorem read_one (i : H ≃* Multiplicative (ZMod m)) : read i 1 = 0 := by
  simp [read]

theorem read_mul (i : H ≃* Multiplicative (ZMod m)) (x y : H) :
    read i (x*y) = read i x + read i y := by
  simp [read,map_mul,toAdd_mul,map_add,add_comm]

theorem read_zero (i : H ≃* Multiplicative (ZMod m)) (x : H) : read i x = 0 ↔ x = 1 := by
  rw [read,neg_eq_zero,← map_zero (fraction m),
    (Catalogue.CompactSecond.FiniteRing.fraction_injective m).eq_iff]
  exact (Multiplicative.toAdd.injective.eq_iff (b:=(1 : Multiplicative (ZMod m)))).trans
    i.map_eq_one_iff

theorem read_prod {ι : Type*} (i : H ≃* Multiplicative (ZMod m)) (s : Finset ι) (a : ι → H) :
    read i (∏ v ∈ s, a v) = ∑ v ∈ s, read i (a v) := by
  simp only [read,map_prod,toAdd_prod,map_sum,Finset.sum_neg_distrib]

theorem read_at (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (i : H ≃* Multiplicative (ZMod m)) (x : Kˣ) (v : Place K) :
    finiteAt d v ((charOf hq i).value x) =
      read i (localValue d.every.theorems.fields.allFields hq v (localization v x)) :=
  cyclic_at d v hq i.toMonoidHom x

theorem sum_finite (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (i : H ≃* Multiplicative (ZMod m)) (x : Kˣ)
    (hs : ∀ v ∉ S, finiteAt d v ((charOf hq i).value x) = 0) :
    (∑ v ∈ S, finiteAt d v ((charOf hq i).value x)) =
    read i (ideleSymbol d.every.theorems.fields.allFields hq (diagonal K x)) := by
  rw [symbol_principal,finprod_eq_prod_of_mulSupport_subset _ (s:=S),read_prod]
  · exact Finset.sum_congr rfl (fun v _ ↦ read_at _ _ _ _ _)
  intro v hv
  by_contra hn
  apply hv
  exact (read_zero i _).mp ((read_at d hq i x v).symm.trans (hs v hn))

theorem real_period (σ : K →+* ℝ) (a : Br K) :
    (2 : ℕ) • realAt σ a = 0 := by
  rw [two_smul]
  let h := (lift_exists σ).choose_spec
  change AtReal.valueAtTwo (localize h.subgroup a) + AtReal.valueAtTwo (localize h.subgroup a) = 0
  unfold AtReal.valueAtTwo
  split
  · exact zero_add _
  exact AtReal.double_midpoint

theorem read_real (hq : IsLocallyConstant q) (i : H ≃* Multiplicative (ZMod m))
    (hc : RealLift (realEmb σ) c) (x : Kˣ) : realAt σ ((charOf hq i).value x) =
      if 0 < σ x.val then 0 else read i (q c) :=
  real_cyclic _ x hc


theorem by_signs (P : Kˣ → Prop)
    (hp : ∀ x : Kˣ, (∀ σ : K →+* ℝ, 0 < σ x.val) → P x)
    (hi : ∀ (σ : K →+* ℝ) (y x : Kˣ), SingleNeg σ y → P (x * y) → P x) :
    ∀ x : Kˣ, P x := by
  suffices aux : ∀ T : Finset (K →+* ℝ), ∀ x : Kˣ,
      (∀ τ : K →+* ℝ, τ ∉ T → 0 < τ x.val) → P x from
    fun x ↦ aux Finset.univ x (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun x h ↦ hp x (fun τ ↦ h τ (by simp))
  | @insert σ T hσ ih =>
    intro x hx
    rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr x.ne_zero) with ht|ht
    · obtain ⟨y,hy⟩ := single_exists σ
      apply hi σ y x hy
      apply ih
      intro τ hτ
      rw [Units.val_mul,map_mul]
      by_cases h : τ = σ
      · subst τ
        exact mul_pos_of_neg_of_neg ht hy.1
      exact mul_pos (hx τ (by simp [h,hτ])) (hy.2 τ h)
    apply ih
    intro τ hτ
    by_cases h : τ = σ
    · exact h.symm ▸ ht
    exact hx τ (by simp [h,hτ])

theorem sum_real_single (hq : IsLocallyConstant q) (i : H ≃* Multiplicative (ZMod m))
    (hc : RealLift (realEmb σ) c) {x : Kˣ} (hx : SingleNeg σ x) :
    (∑ τ : K →+* ℝ, realAt τ ((charOf hq i).value x)) = read i (q c) := by
  rw [Finset.sum_eq_single σ,read_real hq i hc,if_neg (not_lt.mpr hx.1.le)]
  · intro τ _ hτ
    rw [read_real hq i (lift_exists τ).choose_spec,if_pos (hx.2 τ hτ)]
  simp

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrBad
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem no_real (h : Wide d S f q) (V : FieldView K L) (he : V.emb.range = q.ker)
    (i : RealHom K) : ¬ Extends L i := by
  intro e
  let j : RealHom L := ⟨Fundamental.above L i.val,e⟩
  obtain ⟨g,hg⟩ := lift_exists (embedding j)
  exact h.real _ _ (below_real V hg) (show V.emb g ∈ q.ker from he ▸ ⟨g,rfl⟩)

theorem positive_norm_real (i : Bad K L) (x : fullGroup L) :
    0 < realPart i.val (normFull K x).2 := by
  obtain ⟨s,hs,he⟩ := involution i
  let j := Fundamental.above L i.val.val
  let e := Equiv.mulLeft s
  let f (a : L ≃ₐ[K] L) := (x.2.val (prolong j a)).val
  have hi : Function.Involutive e := by
    intro a
    change s*(s*a) = a
    rw [←mul_assoc,←sq,←hs,pow_orderOf_eq_one,one_mul]
  have hcon (a) : f (e a) = starRingEnd ℂ (f a) := by
    have h' : prolong j (e a) = mate (prolong j a) := by
      rw [prolong_mate,←show prolong j s = mate j from he]
      rfl
    unfold f
    rw [h',x.2.prop]
  have hfix (a) (ha : e a = a) : ∃ y : ℝ, 0 ≤ y ∧ (y : ℂ) = f a := by
    have h₁ : s = 1 := mul_right_cancel ((show s*a = a from ha).trans (one_mul a).symm)
    rw [h₁,orderOf_one] at hs
    contradiction
  obtain ⟨z,hz⟩ := GlobalArtin.Cyclotomy.positive_product e hi f hcon hfix
  apply lt_of_le_of_ne _ (Ne.symm (realPart_ne _ _))
  change 0 ≤ (↑(infinityAt j (productFull K x)) : ℂ).re
  rw [product_arch,←Units.coeHom_apply,map_prod]
  change 0 ≤ (∏ a, f a).re
  rw [hz,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _


theorem positive_principal (h : Wide d S f q) (V : FieldView K L)
    (he : V.emb.range = q.ker) {t : Ideles K} {x : Kˣ} {y : fullGroup L}
    (ht : finitePart K t = normFull K y * Infinity.principal K x) (τ : K →+* ℝ) :
    0 < τ x.val := by
  let i : RealHom K := ⟨complexify τ,complexify_mate τ⟩
  have hp := positive_norm_real ⟨i,no_real h V he i⟩ y
  have hv := congrArg (fun z : fullGroup K ↦ realPart i z.2) ht
  change 1 = realPart i ((normFull K y).2 * Infinity.diagonalPart x) at hv
  rw [realPart_mul] at hv
  exact (mul_pos_iff_of_pos_left hp).mp (hv ▸ one_pos)

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrCoordinates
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

theorem read_injective (i : H ≃* Multiplicative (ZMod m)) : Function.Injective (read i) := by
  intro x y h
  apply i.injective
  exact Multiplicative.toAdd.injective
    (Catalogue.CompactSecond.FiniteRing.fraction_injective _ (neg_injective h))

theorem prescribe_finite (h : Wide d S f q) (i : H ≃* Multiplicative (ZMod m))
    (hs : ∀ v ∉ S, f v = 0) :
    ∃ t : Ideles K, (∀ v, read i (localValue d.every.theorems.fields.allFields h.lc v
        (Fundamental.localPart v t)) = f v) ∧
      read i (ideleSymbol d.every.theorems.fields.allFields h.lc t) = ∑ v ∈ S, f v := by
  let P := d.every.theorems.fields.allFields
  choose x hx using (fun v : ↥S ↦ wide_slot h i v.property)
  let a (v : ↥S) := localization v.val (x v)
  let t := combine S a
  have he (v : Place K) : read i (localValue P h.lc v (Fundamental.localPart v t)) = f v := by
    by_cases hv : v ∈ S
    · let w : ↥S := ⟨v,hv⟩
      rw [show Fundamental.localPart v t = a w from combine_here a w]
      exact (read_at d h.lc i _ _).symm.trans (hx w)
    rw [show Fundamental.localPart v t = 1 from combine_support a hv,map_one,read_one,hs v hv]
  refine ⟨t,he,?_⟩
  change read i (∏ᶠ v, localValue P h.lc v (Fundamental.localPart v t)) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s:=S),read_prod]
  · exact Finset.sum_congr rfl (fun v _ ↦ he v)
  intro v hv
  by_contra hn
  exact hv ((read_zero i _).mp ((he v).trans (hs v hn)))

theorem prescribe_real (h : Wide d S f q) (i : H ≃* Multiplicative (ZMod m))
    (g : (K →+* ℝ) → QZ) (hg : ∀ σ, 2 • g σ = 0) :
    ∃ x : Kˣ, ∀ σ, realAt σ ((charOf h.lc i).value x) = g σ := by
  let T := Finset.univ.filter (fun σ ↦ g σ ≠ 0)
  obtain ⟨x,hx⟩ := prescribed_signs T
  refine ⟨x,fun σ ↦ ?_⟩
  obtain ⟨c,hc⟩ := lift_exists σ
  by_cases hz : g σ = 0
  · rw [read_real h.lc i hc,if_pos ((hx σ).2 (by simp [T,hz])),hz]
  have ht := (hx σ).1 (by simp [T,hz])
  have hn : realAt σ ((charOf h.lc i).value x) ≠ 0 := by
    rw [read_real h.lc i hc,if_neg (not_lt.mpr ht.le),Ne,read_zero]
    exact h.real σ c hc
  exact (AtReal.only_half (by rw [←two_smul ℕ,real_period]) hn).trans
    (AtReal.only_half (by rw [←two_smul ℕ,hg]) hz).symm

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrPrincipal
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem lift_principal {z : fullGroup K} (h : project K z ∈ classNorm K L) :
    ∃ (y : fullGroup L) (a : Kˣ), z = normFull K y * Infinity.principal K a := by
  rw [←normClass_range] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal L).range b
  change normClass K L (project L y) = project K z at hb
  rw [normClass_project] at hb
  obtain ⟨a,ha⟩ := (QuotientGroup.eq (s:=(Infinity.principal K).range)
    (a:=normFull K y) (b:=z)).mp hb
  exact ⟨y,a,by rw [ha,mul_inv_cancel_left]⟩

theorem principal_kernel (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (V : FieldView K L) (he : V.emb.range = q.ker) (hc : commutative K L)
    {t : Ideles K} (ht : ideleSymbol d.every.theorems.fields.allFields hq t = 1) :
    project K (finitePart K t) ∈ classNorm K L := by
  let P := d.every.theorems.fields.allFields
  obtain ⟨r,hr,hm,_,hR⟩ := ((iff_symbols d.every).mp (global_transfer d.every) K).to_classes q hq
  have hh : restrictFinite r t = 1 := by
    refine (compare_symbol d hq (localFinite hr)
      (fun a ha ↦ narrow_trivial hr ha) (Eventually.of_forall ?_) t).trans ht
    exact fun v x _ ↦ (matches_evaluate hq).mp hm v x
  have hle := hm.contains d.every.theorems.fields.test.norm V hr he.le
  have hi : r.ker.index = finrank K L := by
    rw [Subgroup.index_ker,hR,←full_degree V he]
  have h := (prime_bound d.every).all hc
  rw [←hi] at h
  have e := Nat.dvd_antisymm h (Subgroup.index_dvd_of_le hle)
  have h₁ := Subgroup.relindex_mul_index hle
  rw [e,hi] at h₁
  have hs : r.ker ≤ classNorm K L := Subgroup.relindex_eq_one.mp
    (Nat.eq_of_mul_eq_mul_right Module.finrank_pos (h₁.trans (one_mul _).symm))
  exact hs (show project K (finitePart K t) ∈ r.ker from hh)

theorem principal_values [Finite H] (h : Wide d S f q) {t : Ideles K}
    (ht : ideleSymbol d.every.theorems.fields.allFields h.lc t = 1) :
    ∃ x : Kˣ, (∀ τ : K →+* ℝ, 0 < τ x.val) ∧ ∀ v,
      localValue d.every.theorems.fields.allFields h.lc v (localization v x) =
      localValue d.every.theorems.fields.allFields h.lc v (Fundamental.localPart v t) := by
  obtain ⟨L,a,b,l,k,V,he,_,hc⟩ := character_field h.lc
  obtain ⟨y,x,hx⟩ := lift_principal (principal_kernel d h.lc V he hc ht)
  refine ⟨x,positive_principal h V he hx,fun v ↦ ?_⟩
  obtain ⟨w,hw⟩ := IdeleBase.places_onto K L v
  have hm := norm_local_part hw y.1
  rw [← LocalBase.local_kernel d.every V h.lc he.symm hw,MonoidHom.mem_ker] at hm
  have ht' : t = normFinite K y.1 * diagonal K x := congrArg Prod.fst hx
  rw [ht',map_mul,Fundamental.local_principal,map_mul,hm,one_mul]

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrTri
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

open GlobalArtin.Cyclotomy

theorem three_cases (a : (ZMod 3)ˣ) : a = 1 ∨ a = -1 := by
  revert a
  decide

theorem cubic_nontrivial {z : AlgebraicClosure K} (hz : IsPrimitiveRoot z 3)
    (hc : RealLift (realEmb σ) c) : (residueCyclo hz c).down = -1 := by
  apply (three_cases _).resolve_left
  intro h
  have ht := residue_fixed hz c (ULift.ext _ _ h)
  obtain ⟨ι,hi,he⟩ := hc.lift
  have hu : (((ι z).re : ℝ) : ℂ) = ι z :=
    Complex.conj_eq_iff_re.mp ((he z).symm.trans (congrArg ι ht))
  have hv : (ι z).re = 1 := by
    apply (Odd.pow_inj (R:=ℝ) (n:=3) (by decide)).mp
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,hu,←map_pow,hz.pow_eq_one,one_pow,map_one,Complex.ofReal_one]
  apply hz.ne_one (by decide)
  apply ι.injective
  rw [←hu,hv,Complex.ofReal_one,map_one]

theorem sign_character (K : Type u) [Field K] [NumberField K] :
    ∃ f : (ZMod 3)ˣ →* (AlgebraicClosure K)ˣ, f (-1) = -1 := by
  apply extend_units
  rw [←orderOf_units,Units.val_neg,Units.val_one,orderOf_neg_one,ringChar.eq (ZMod 3) 3]
  norm_num

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrGood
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

def SingleLaw (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q) : Prop :=
  ∀ (σ : K →+* ℝ) (c : GK K), RealLift (realEmb σ) c → ∀ x, SingleNeg σ x →
    ideleSymbol d.every.theorems.fields.allFields hq (diagonal K x) = q c

theorem signed_exists (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    ∃ b : GK K →* (AlgebraicClosure K)ˣ, ∃ hb : IsLocallyConstant b, (∀ g, b g ^ 2 = 1) ∧
      (∀ (σ : K →+* ℝ) (c : GK K), RealLift (realEmb σ) c → b c ≠ 1) ∧ SingleLaw d hb := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) 3
  obtain ⟨u,hu⟩ := sign_character K
  refine ⟨post hz u,post_lc _ _,?_,?_,?_⟩
  · intro g
    change u (residueCyclo hz g).down ^ 2 = 1
    rcases three_cases (residueCyclo hz g).down with h|h <;> simp [h,hu]
  · intro σ c hc
    change u (residueCyclo hz c).down ≠ 1
    rw [cubic_nontrivial hz hc,hu]
    intro hf
    have e : (-1 : AlgebraicClosure K) = 1 := congrArg Units.val hf
    norm_num at e
  intro σ c hc x hx
  change _ = u (residueCyclo hz c).down
  rw [cubic_nontrivial hz hc,principal_three d hz u hx]

theorem good (d : FiniteReciprocity.{u}) (S : Finset (Place K)) (f : Place K → QZ) :
    ∃ (H : Type u) (_ : CommGroup H) (_ : Finite H) (_ : IsCyclic H) (q : GK K →* H),
      ∃ h : Wide d S f q, SingleLaw d h.lc := by
  let n := ∏ v ∈ S, addOrderOf (f v)
  have hn : 0 < n := Finset.prod_pos (fun v _ ↦ circle_pos _)
  obtain ⟨a,ha,ht⟩ := simultaneous d (n:=n*4) (by positivity) S
  obtain ⟨b,hb,hs,hr,hw⟩ := signed_exists d K
  let χ := a^2*b
  have hl : IsLocallyConstant χ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha g,
      (IsLocallyConstant.iff_eventually_eq _).mp hb g] with h h₁ h₂
    simp only [χ,MonoidHom.mul_apply,MonoidHom.pow_apply,h₁,h₂]
  haveI := finite_image hl
  haveI : IsCyclic χ.range := inferInstance
  refine ⟨χ.range,inferInstance,inferInstance,inferInstance,χ.rangeRestrict,
    ⟨restrict_image hl,χ.rangeRestrict_surjective,?_,?_⟩,?_⟩
  · intro v hv
    rw [←Subgroup.orderOf_coe]
    change _ ∣ orderOf (a _ ^ 2 * b _)
    exact (Finset.dvd_prod_of_mem (fun w ↦ addOrderOf (f w)) hv).trans
      (sign_adjust (ht v hv) (hs _))
  · intro σ c hc h
    apply hr σ c hc
    have e : a c ^ 2 * b c = 1 := congrArg Subtype.val h
    rwa [sq,←map_mul,hc.square,map_one,one_mul] at e

  · intro σ c hc x hx
    apply Subtype.ext
    have he := map_symbol d.every.theorems.fields.allFields (restrict_image hl)
      χ.range.subtype (diagonal K x)
    refine he.trans ?_
    change ideleSymbol _ hl _ = χ c
    rw [principal_mix d ha hb hl,hw σ c hc x hx]
    change b c = a c ^ 2 * b c
    rw [sq,←map_mul,hc.square,map_one,one_mul]

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrProduct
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

theorem sum_global {hq : IsLocallyConstant q} (he : SingleLaw d hq)
    (i : H ≃* Multiplicative (ZMod m)) (x : Kˣ) :
    read i (ideleSymbol d.every.theorems.fields.allFields hq (diagonal K x)) +
      (∑ σ : K →+* ℝ, realAt σ ((charOf hq i).value x)) = 0 := by
  revert x
  apply by_signs
  · intro x hx
    rw [pos_principal d hq _ hx,read_one,zero_add]
    apply Finset.sum_eq_zero
    intro σ _
    rw [read_real hq i (lift_exists σ).choose_spec,if_pos (hx σ)]
  intro σ y x hy hxy
  obtain ⟨g,hg⟩ := lift_exists σ
  rw [map_mul,map_mul,read_mul,he σ g hg _ hy,Character.value_mul] at hxy
  simp only [map_add,Finset.sum_add_distrib] at hxy
  rw [sum_real_single hq i hg hy,add_add_add_comm] at hxy
  have h₂ : read i (q g) + read i (q g) = 0 := by
    rw [← read_mul,←map_mul,hg.square,map_one,read_one]
  rwa [h₂,add_zero] at hxy

theorem product_formula (d : FiniteReciprocity.{u}) (a : Br K)
    (hs : ∀ v ∉ S, finiteAt d v a = 0) :
    (∑ v ∈ S, finiteAt d v a) + (∑ σ : K →+* ℝ, realAt σ a) = 0 := by
  obtain ⟨H,_,_,_,q,h,he⟩ := good d S (fun v ↦ finiteAt d v a)
  let i := (zmodCyclicMulEquiv (show IsCyclic H from inferInstance)).symm
  haveI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨x,hx⟩ := wide_cyclic a h i hs
  rw [hx] at hs ⊢
  rw [sum_finite d h.lc i x hs]
  exact sum_global he i x

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrRange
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}

theorem realize [Finite H] (h : Wide d S f q) (he : SingleLaw d h.lc)
    (i : H ≃* Multiplicative (ZMod m)) (g : (K →+* ℝ) → QZ)
    (hs : ∀ v ∉ S, f v = 0) (hg : ∀ σ, 2 • g σ = 0)
    (hz : (∑ v ∈ S, f v) + ∑ σ, g σ = 0) :
    ∃ a : Br K, (∀ v, finiteAt d v a = f v) ∧ ∀ σ, realAt σ a = g σ := by
  let P := d.every.theorems.fields.allFields
  obtain ⟨t,ht,ht'⟩ := prescribe_finite h i hs
  obtain ⟨x,hx⟩ := prescribe_real h i g hg
  have hp := sum_global he i x
  simp only [hx] at hp
  have hm : ideleSymbol P h.lc (t / diagonal K x) = 1 := by
    rw [map_div,div_eq_one]
    apply read_injective i
    apply add_right_cancel (b:=∑ σ, g σ)
    rw [ht']
    exact hz.trans hp.symm
  obtain ⟨y,hy,hy'⟩ := principal_values h hm
  refine ⟨(charOf h.lc i).value (y*x),?_,?_⟩
  · intro v
    rw [read_at d h.lc i,map_mul,map_mul,hy',map_div,Fundamental.local_principal,
      map_div,div_mul_cancel]
    exact ht v
  intro σ
  rw [Character.value_mul,map_add,hx,read_real h.lc i (lift_exists σ).choose_spec,if_pos (hy σ),
    zero_add]

theorem range_criterion (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    RangeCriterion d K := by
  intro S f g hs hg
  constructor
  · rintro ⟨a,ha,hb⟩
    rw [←funext ha,←funext hb]
    exact product_formula d a (fun v hv ↦ (ha v).trans (hs v hv))
  intro hz
  obtain ⟨H,_,_,_,q,h,he⟩ := good d S f
  haveI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  exact realize h he (zmodCyclicMulEquiv (show IsCyclic H from inferInstance)).symm g hs hg hz

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRestriction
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

open LocalBase
variable {t : Place L} {z : ZTwo (Sc K)}

theorem local_degree (h : Reduction.below K t = v) (x : Kˣ) :
    localNorm h (localization t (inc K L x)) =
      (localization v x) ^ Nat.card (LocalBase.D K t) := by
  apply LocalBase.lift_injective h
  rw [LocalBase.norm_formula,map_pow,
    show LocalBase.lift h (localization v x) = localization t (inc K L x) from
      Units.ext (LocalBase.incl_global h x.val)]
  rw [Nat.card_eq_fintype_card,←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_congr rfl
  intro s _
  apply Units.ext
  exact (shift_global (LocalBase.fixes s) (algebraMap K L x.val)).trans
    (congrArg (atField t) (s.val.commutes x.val))

def resC (V : FieldView K L) := LocalBrauer.pull V.continuous (scChange V)

theorem resC_eq (V : FieldView K L) {y : ZTwo (Sc K)} (h : qTwo _ z = qTwo _ y) :
    qTwo _ (resC V z) = qTwo _ (resC V y) := by
  have hs : Split (z-y) ⊤ := (split_top _).mpr (by rw [map_sub,h,sub_self])
  have hu := hs.restrict (V:=⊤) V.continuous (scChange V) (fun _ _ ↦ trivial)
  have he : resC V (z-y) = resC V z - resC V y := by
    apply Subtype.ext
    funext g k
    exact map_sub (scEquiv V) (z.val (V.emb g) (V.emb k)) (y.val (V.emb g) (V.emb k))
  rw [←sub_eq_zero,←map_sub,←he]
  exact (split_top _).mp hu

theorem resC_class (V : FieldView K L) (hq : IsLocallyConstant q)
    (i : H ≃* Multiplicative (ZMod m)) (x : Kˣ) :
    resC V ((charOf hq i).classAt x) =
      (charOf (q:=q.comp V.emb) (hq.comp_continuous V.continuous) i).classAt (inc K L x) := by
  apply Subtype.ext
  funext g k
  change scEquiv V (((charOf hq i).classAt x).val (V.emb g) (V.emb k)) = _
  rw [classAt_apply,classAt_apply,map_nsmul]
  apply congrArg (fun a : Scalars L ↦ (carry (charOf hq i).val (V.emb g) (V.emb k)) • a)
  apply sc_injective
  exact V.e.commutes x.val

theorem cyclic_explicit (d : FiniteReciprocity.{u}) (z : ZTwo (Sc K)) :
    ∃ (H : Type u) (_ : CommGroup H) (q : GK K →* H) (hq : IsLocallyConstant q)
      (m : ℕ) (_ : NeZero m) (i : H ≃* Multiplicative (ZMod m)) (x : Kˣ),
      qTwo _ z = (charOf hq i).value x := by
  let S := (support d K (qTwo _ z)).toFinset
  obtain ⟨H,_,_,_,q,h⟩ := wide d S (fun v ↦ finiteAt d v (qTwo _ z))
  let i := (zmodCyclicMulEquiv (show IsCyclic H from inferInstance)).symm
  haveI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  refine ⟨H,inferInstance,q,h.lc,_,inferInstance,i,wide_cyclic (qTwo _ z) h i ?_⟩
  intro v hv
  exact not_not.mp (fun he ↦ hv ((support d K _).mem_toFinset.mpr he))

theorem restrict_finite (d : FiniteReciprocity.{u}) (V : FieldView K L)
    (h : Reduction.below K t = v) (z : ZTwo (Sc K)) :
    finiteAt d t (qTwo _ (resC V z)) =
      Nat.card (LocalBase.D K t) • finiteAt d v (qTwo _ z) := by
  obtain ⟨H,_,q,hq,m,_,i,x,hx⟩ := cyclic_explicit d z
  rw [resC_eq V (y:=(charOf hq i).classAt x) hx,resC_class,hx]
  let ht : IsLocallyConstant (q.comp V.emb) := hq.comp_continuous V.continuous
  change finiteAt d t ((charOf ht i).value (inc K L x)) = _
  rw [read_at,read_at,restrict_value d.every hq V h,local_degree h,map_pow]
  simp only [read,map_pow,toAdd_pow,map_nsmul,smul_neg]

theorem restrict_real (d : FiniteReciprocity.{u}) (V : FieldView K L)
    (τ : L →+* ℝ) (z : ZTwo (Sc K)) :
    realAt τ (qTwo _ (resC V z)) = realAt (τ.comp (algebraMap K L)) (qTwo _ z) := by
  obtain ⟨H,_,q,hq,m,_,i,x,hx⟩ := cyclic_explicit d z
  rw [resC_eq V (y:=(charOf hq i).classAt x) hx,resC_class,hx]
  let ht : IsLocallyConstant (q.comp V.emb) := hq.comp_continuous V.continuous
  obtain ⟨g,hg⟩ := lift_exists τ
  change realAt τ ((charOf ht i).value (inc K L x)) = _
  rw [read_real ht i hg,read_real hq i (below_real V hg)]
  rfl

end BUFM.PositiveBG.GlobalBrauer
end






end


-- BrCovariance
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

open LocalBase
variable {L : Type u} [Field L] [NumberField L]

theorem degree_one [Algebra K L] (h : Function.Bijective (algebraMap K L)) :
    IsGalois K L :=
  IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId K L) h)

theorem small_group [Algebra K L] (h : Function.Surjective (algebraMap K L)) (t : Place L) :
    Nat.card (LocalBase.D K t) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1,fun s ↦ Subtype.ext ?_⟩
  apply AlgEquiv.ext
  intro a
  obtain ⟨x,rfl⟩ := h a
  exact s.val.commutes _

theorem across [Algebra K L] (d : FiniteReciprocity.{u}) (h : Function.Bijective (algebraMap K L))
    (U : AlgebraicClosure K ≃+* AlgebraicClosure L)
    (hu : ∀ a : K, U (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L a))
    (θ : GK L →* GK K) (hc : ∀ g a, U (actOn (θ g) a) = actOn g (U a))
    (z : ZTwo (Sc K)) (y : ZTwo (Sc L))
    (hy : ∀ g k, valSc (y.val g k) = U (valSc (z.val (θ g) (θ k)))) :
    (∀ t : Place L, finiteAt d t (qTwo _ y) = finiteAt d (Reduction.below K t) (qTwo _ z)) ∧
    ∀ τ : L →+* ℝ, realAt τ (qTwo _ y) = realAt (τ.comp (algebraMap K L)) (qTwo _ z) := by
  haveI := degree_one h
  let V : FieldView K L := ⟨AlgEquiv.ofRingEquiv (f:=U) (by
    intro a
    rw [hu]
    exact (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) a).symm)⟩
  have he : θ = V.emb := by
    apply MonoidHom.ext
    intro g
    refine AlgEquiv.ext (f:=actOn (θ g)) (g:=actOn (V.emb g)) (fun a ↦ U.injective ?_)
    exact (hc _ _).trans (V.compat g a).symm
  have hz : y = resC V z := by
    rw [he] at hy
    apply Subtype.ext
    funext g k
    exact sc_injective (hy _ _)
  rw [hz]
  refine ⟨fun t ↦ ?_,fun τ ↦ restrict_real d V τ z⟩
  rw [restrict_finite d V (v:=Reduction.below K t) rfl,small_group h.surjective,one_smul]

theorem automorphism (d : FiniteReciprocity.{u}) (τ : K ≃+* K)
    (U : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hu : ∀ a : K, U (algebraMap K (AlgebraicClosure K) a) =
      algebraMap K (AlgebraicClosure K) (τ a))
    (θ : GK K →* GK K) (hc : ∀ g a, U (actOn (θ g) a) = actOn g (U a))
    (z y : ZTwo (Sc K)) (hy : ∀ g k, valSc (y.val g k) = U (valSc (z.val (θ g) (θ k)))) :
    (∀ v t : Place K, (∀ x : 𝓞 K, x ∈ v.val ↔ RingOfIntegers.mapRingHom τ x ∈ t.val) →
      finiteAt d t (qTwo _ y) = finiteAt d v (qTwo _ z)) ∧
    ∀ χ ρ : K →+* ℝ, χ.comp τ.toRingHom = ρ → realAt χ (qTwo _ y) = realAt ρ (qTwo _ z) := by
  have h := @across K _ _ K _ _ τ.toRingHom.toAlgebra d τ.bijective U hu θ hc z y hy
  refine ⟨fun v t hv ↦ ?_, fun χ ρ e ↦ e ▸ h.2 χ⟩
  have e : @Reduction.below K _ K _ _ τ.toRingHom.toAlgebra t = v := by
    apply Subtype.ext
    apply Ideal.ext
    exact fun x ↦ (hv x).symm
  exact (h.1 t).trans (congrArg (fun p ↦ finiteAt d p (qTwo _ z)) e)

end BUFM.PositiveBG.GlobalBrauer
end





end
