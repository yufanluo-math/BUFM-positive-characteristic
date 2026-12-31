import CoreBatch10190
import CoreBatch10902
import CoreBatch00350
import CoreBatch10464
import CoreBatch10838
import CoreBatch10233
import CoreBatch10512
import CoreBatch10541


-- RedDCyclic
section


/-! # Evaluation of a relative factor set on a finite cyclic quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

variable {n : ℕ} [NeZero n] {χ : G →* Multiplicative (ZMod n)} {t : G} {z : ZTwo A}

open Finset
omit [IsTopologicalGroup G] in
theorem Relative.first (hz : Relative z H) [H.Normal] (g h : G) (hh : h ∈ H) (s : G) :
    z.val (g*h) s = z.val g s := by
  have e := z.property.2 g h s
  rw [d₂,hz.left _ _ hh, map_zero,hz.right _ _ hh, left_mul hz.right _ _ _ hh,
    zero_sub,sub_zero,neg_add_eq_zero] at e
  exact e

omit [IsTopologicalGroup G] [NeZero n] in
theorem Relative.change₁ (hz : Relative z χ.ker) {g h : G} (hh : χ g = χ h) (s : G) :
    z.val g s = z.val h s := by
  have hx : g⁻¹*h ∈ χ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hh,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using (hz.first g _ hx s).symm

omit [IsTopologicalGroup G] [NeZero n] in
theorem Relative.change₂ (hz : Relative z χ.ker) (g : G) {h s : G} (hh : χ h = χ s) :
    z.val g h = z.val g s :=
  right_coset hz.right g (QuotientGroup.eq.mpr (by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hh,inv_mul_cancel]))

omit [TopologicalSpace G] [IsTopologicalGroup G] [NeZero n] in
theorem generator_eq (ht : (χ t).toAdd = 1) (j : ℕ) : (χ (t ^ j)).toAdd = j := by
  rw [map_pow,toAdd_pow,ht,nsmul_eq_mul,mul_one]

def row (z : ZTwo A) (t : G) (i : ZMod n) := z.val (t ^ i.val) t

omit [IsTopologicalGroup G] in
theorem Relative.row_eq (hz : Relative z χ.ker) (ht : (χ t).toAdd = 1)
    (j : ℕ) : row (n:=n) z t j = z.val (t^j) t := by
  apply hz.change₁ _ _
  exact Multiplicative.toAdd.injective (by rw [generator_eq ht,generator_eq ht,ZMod.natCast_zmod_val])

omit [IsTopologicalGroup G] in
theorem Relative.sums (hz : Relative z χ.ker) (ht : (χ t).toAdd = 1) (g : G)
    (j : ℕ) :
    let b := row (n:=n) z t
    let i := (χ g).toAdd.val
    partialSum b (i+j) = partialSum b i + z.val g (t^j) + A g (partialSum b j) := by
  let b := row (n:=n) z t
  let i := (χ g).toAdd.val
  change partialSum b (i+j) = partialSum b i + z.val g (t^j) + A g (partialSum b j)
  induction j with
  | zero => simp [hz.right g 1 χ.ker.one_mem,partialSum]
  | succ j ih =>
    have es (k : ℕ) : partialSum b (k+1) = partialSum b k + z.val (t^k) t := by
      rw [partialSum,partialSum,sum_range_succ]
      exact congrArg _ (hz.row_eq ht k)
    have e : z.val (t^(i+j)) t = z.val (g*t^j) t := by
      apply hz.change₁ _ _
      apply Multiplicative.toAdd.injective
      rw [generator_eq ht,map_mul,toAdd_mul,generator_eq ht,Nat.cast_add,ZMod.natCast_zmod_val]
    rw [← Nat.add_assoc, es, ih, es, e, map_add, pow_succ]
    have h := z.property.2 g (t^j) t
    rw [d₂,sub_add_eq_add_sub,sub_eq_zero,sub_eq_iff_eq_add] at h
    rw [show z.val g (t^j*t) = z.val g (t^j) + z.val (g*t^j) t - A g (z.val (t^j) t)
      from eq_sub_of_add_eq' h]
    abel

omit [IsTopologicalGroup G] in
theorem Relative.fixed_sum (hz : Relative z χ.ker) (ht : (χ t).toAdd = 1) (g : G) :
    let a := partialSum (row (n:=n) z t) n
    A g a = a := by
  have hh : t^n ∈ χ.ker := by
    rw [MonoidHom.mem_ker]
    exact Multiplicative.toAdd.injective ((generator_eq ht n).trans (ZMod.natCast_self n))
  have e := hz.sums ht g n
  dsimp only at e
  have hc (k : ℕ) : partialSum (row (n:=n) z t) (k+n) =
      partialSum (row (n:=n) z t) k + partialSum (row (n:=n) z t) n := by
    simpa only [mul_one,one_smul,add_comm] using partialSum_cycle (row (n:=n) z t) k 1
  rw [hz.right _ _ hh,add_zero,hc] at e
  exact (add_left_cancel e).symm

omit [IsTopologicalGroup G] in
theorem Relative.formula (hz : Relative z χ.ker) (ht : (χ t).toAdd = 1) (g h : G) :
    let b := row (n:=n) z t
    let f := fun y ↦ (χ y).toAdd
    z.val g h - carry f g h • partialSum b n =
      d₁ A (fun y ↦ -partialSum b (f y).val) g h := by
  let f := fun y ↦ (χ y).toAdd
  have hf : ∀ x y, f (x*y) = f x + f y := by simp only [f,map_mul,toAdd_mul,implies_true]
  have e := hz.sums ht g (f h).val
  dsimp only at e
  have he : χ (t^(f h).val) = χ h :=
    Multiplicative.toAdd.injective ((generator_eq ht _).trans (ZMod.natCast_zmod_val (f h)))
  rw [hz.change₂ g he, ← carry_identity hf, partialSum_cycle] at e
  dsimp only [d₁]
  rw [map_neg]
  have ht' : z.val g h = carry f g h • partialSum (row (n:=n) z t) n +
      partialSum (row (n:=n) z t) (f (g*h)).val -
      A g (partialSum (row (n:=n) z t) (f h).val) -
      partialSum (row (n:=n) z t) (f g).val := by
    rw [e,add_sub_cancel_right,add_sub_cancel_left]
  rw [ht']
  unfold f
  abel

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDClass
section


/-! # The relative Brauer group of any cyclic extension is generated by carry classes -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry IntegralBoundary

open IntermediateField
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
local notation "Id₀" => MonoidHom.id (GK K)

abbrev Sc (K : Type u) [Field K] := algebraic (MonoidHom.id (GK K))
abbrev Br (K : Type u) [Field K] := HTwo (Sc K)

omit [CharZero K] in
theorem smoothSc : Smooth (Sc K) := fun x ↦ sc_lc (radical_lc (valSc x))

theorem one_zero {H : Subgroup (GK K)} (ho : IsOpen (H : Set (GK K))) :
    HOneZero (Sc K) H := by
  haveI : IsTopologicalGroup (GK K) := inferInstanceAs
    (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen ho).isCompact
  exact fun b hb ↦ absolute_hilbert_ninety (l:=H.subtype) continuous_subtype_val
    Subtype.val_injective hb

theorem from_base (a : Scalars K) (ha : ∀ g : GK K, Sc K g a = a) :
    ∃ x : Kˣ, a = Additive.ofMul (scalar x) := by
  have h : valSc a ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun g _ ↦ congrArg valSc (ha g)
  obtain ⟨x,hx⟩ := mem_bot.mp h
  have he : x ≠ 0 := by
    intro he
    rw [he,map_zero] at hx
    exact (a.toMul).ne_zero hx.symm
  exact ⟨Units.mk0 x he,sc_injective hx.symm⟩

omit [CharZero K] in
theorem classAt_apply (χ : Character K n) (a : Kˣ) (g h : GK K) :
    (χ.classAt a).val g h = carry χ.val g h • (Additive.ofMul (scalar a) : Scalars K) := by
  apply Additive.toMul.injective
  rw [toMul_nsmul]
  rfl

def character (χ : GK K →* Multiplicative (ZMod n)) (hl : IsLocallyConstant χ) :
    Character K n where
  val g := (χ g).toAdd
  lc := hl.comp Multiplicative.toAdd
  law g h := by simp only [map_mul,toAdd_mul]

theorem cyclic_class {z : ZTwo (Sc K)} {χ : GK K →* Multiplicative (ZMod n)}
    (hl : IsLocallyConstant χ) (hu : Function.Surjective χ) (hs : Split z χ.ker) :
    ∃ x : Kˣ, qTwo _ z = (character χ hl).value x := by
  haveI : IsTopologicalGroup (GK K) := inferInstanceAs
    (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨t,ht⟩ := hu (.ofAdd 1)
  have ht' : (χ t).toAdd = 1 := congrArg Multiplicative.toAdd ht
  have ho : IsOpen (χ.ker : Set (GK K)) := hl.isOpen_fiber 1
  obtain ⟨y,hy,hr⟩ := hs.normalize ho smoothSc (one_zero ho)
  obtain ⟨x,hx⟩ := from_base _ (hr.fixed_sum ht')
  refine ⟨x,?_⟩
  rw [←hy,Character.value,←sub_eq_zero,←map_sub,qTwo,zero_iff]
  let b := row (n:=n) y t
  refine ⟨fun g ↦ -partialSum b (χ g).toAdd.val,hl.comp (fun a ↦ -partialSum b a.toAdd.val),?_⟩
  funext g h
  change y.val g h - ((character χ hl).classAt x).val g h = _
  rw [classAt_apply,←hx]
  exact hr.formula ht' g h

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDNormSource
section


/-! # A trivial carry has a primitive with values in the splitting field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open IntermediateField
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
local notation "Id₀" => MonoidHom.id (GK K)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
variable (E : Layer K) (i : E.Automorphism ≃* Multiplicative (ZMod n))

theorem conjugate_preimage (a : Scalars K) (ha : ∀ g ∈ E.res.ker, Sc K g a = a) :
    ∃ u : E.Eˣ, a = conjugate E i u 0 := by
  have h : valSc a ∈ E.E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.E,mem_fixedField_iff]
    intro g hg
    rw [← E.ker] at hg
    exact congrArg valSc (ha g hg)
  let x : E.E := ⟨valSc a,h⟩
  have hx : x ≠ 0 := fun e ↦ a.toMul.ne_zero (congrArg Subtype.val e)
  let u := Units.mk0 x hx
  refine ⟨u,sc_injective ?_⟩
  change valSc a = (FieldView.fromSubfield E.E).subfield (i.symm (.ofAdd 0) u.val)
  rw [FieldView.natural_map,ofAdd_zero,map_one]
  rfl

theorem fromLayer_ker {g : GK K} (hg : g ∈ E.res.ker) : (fromLayer E i).val g = 0 := by
  change (i (E.res g)).toAdd = 0
  rw [MonoidHom.mem_ker.mp hg,map_one,toAdd_one]

theorem fromLayer_relative (x : Kˣ) :
    Relative ((fromLayer E i).classAt x) E.res.ker := by
  refine ⟨fun g h hh ↦ ?_,fun h g hh ↦ ?_⟩
  · rw [classAt_apply,carry,fromLayer_ker _ _ hh,ZMod.val_zero,Nat.add_zero,
      Nat.div_eq_of_lt (ZMod.val_lt _),zero_smul]
  · rw [classAt_apply,carry,fromLayer_ker _ _ hh,ZMod.val_zero,Nat.zero_add,
      Nat.div_eq_of_lt (ZMod.val_lt _),zero_smul]

theorem source {x : Kˣ} (hx : (fromLayer E i).value x = 0) (t : GK K) :
    ∃ (b : GK K → Scalars K) (u : E.Eˣ),
      (∀ g h, ((fromLayer E i).classAt x).val g h = d₁ (Sc K) b g h) ∧
      (∀ h, h ∈ E.res.ker → b h = 0) ∧ b t = conjugate E i u 0 := by
  obtain ⟨b,hb,h₀,hf⟩ := (fromLayer_relative E i x).primitive
    (one_zero (E.locally.isOpen_fiber 1)) hx
  obtain ⟨u,hu⟩ := conjugate_preimage E i (b t) (hf t)
  exact ⟨b,u,hb,h₀,hu⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDNorm
section

/-! # Exactness of the norm criterion for cyclic splitting fields -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open IntermediateField
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
local notation "Id₀" => MonoidHom.id (GK K)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
variable (E : Layer K) (i : E.Automorphism ≃* Multiplicative (ZMod n))

theorem fromLayer_pow {t : GK K} (ht : (fromLayer E i).val t = 1) (j : ℕ) :
    (fromLayer E i).val (t^j) = j :=
  generator_eq (χ:=i.toMonoidHom.comp E.res) ht j

theorem carry_next {t : GK K} (ht : (fromLayer E i).val t = 1)
    (hn : 1 < n) (j : ℕ) :
    j / n + carry (fromLayer E i).val (t^j) t = (j+1) / n := by
  have e := carry_identity (fromLayer E i).law (t^j) t
  rw [←pow_succ,fromLayer_pow E i ht, fromLayer_pow E i ht,ht,
      ZMod.val_natCast,ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hn)
  rw [Nat.mul_add]
  have h₁ := Nat.mod_add_div j n
  have h₂ := Nat.mod_add_div (j+1) n
  omega

theorem zero_norm {x : Kˣ} (hx : (fromLayer E i).value x = 0) (hn : 1 < n) :
    x ∈ E.normGroup := by
  obtain ⟨t,ht⟩ := E.onto (i.symm (.ofAdd 1))
  have ht' : (fromLayer E i).val t = 1 := by
    change (i (E.res t)).toAdd = 1
    rw [ht,i.apply_symm_apply,toAdd_ofAdd]
  obtain ⟨b,u,hb,h₀,hu⟩ := source E i hx t
  let a : Scalars K := Additive.ofMul (scalar x)
  have he (j : ℕ) : partialSum (conjugate E i u) j = b (t^j) + (j/n) • a := by
    induction j with
    | zero => simp [partialSum,h₀ 1 E.res.ker.one_mem]
    | succ j ih =>
      have h := hb (t^j) t
      rw [classAt_apply,d₁,hu] at h
      have hu' : Sc K (t^j) (conjugate E i u 0) = conjugate E i u j :=
        (translate E i u _ _).trans (by rw [fromLayer_pow E i ht',add_zero])
      rw [hu'] at h
      rw [partialSum,Finset.sum_range_succ,←partialSum,ih,←carry_next E i ht' hn,
        add_smul,pow_succ]
      change _ = b _ + (_ + carry _ _ _ • (Additive.ofMul (scalar x) : Scalars K))
      rw [h]
      abel
  have hm : t^n ∈ E.res.ker := by
    rw [MonoidHom.mem_ker]
    apply i.injective
    rw [map_one]
    exact Multiplicative.toAdd.injective ((fromLayer_pow E i ht' n).trans (ZMod.natCast_self n))
  have ev := he n
  rw [sum_norm,h₀ _ hm,zero_add,Nat.div_self (NeZero.pos n),one_smul] at ev
  refine ⟨u,Units.ext ((algebraMap K (AlgebraicClosure K)).injective ?_)⟩
  exact congrArg valSc ev

theorem norm_criterion {x : Kˣ} (hn : 1 < n) :
    (fromLayer E i).value x = 0 ↔ x ∈ E.normGroup :=
  ⟨fun h ↦ zero_norm E i h hn,norm_zero E i x⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDFrobenius
section


/-! # The fundamental cyclic class of an unramified layer -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

structure Frobenius (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R] (n : ℕ) where
  E : Layer (FractionRing R)
  i : E.Automorphism ≃* Multiplicative (ZMod n)
  inert : ∀ g : LocalGroup R, ResiduePower R g 1 → E.res g = 1
  β : LocalGroup R
  power : ResiduePower R β (Nat.card (ResidueField R))
  normalized : (i (E.res β)).toAdd = 1

theorem exists_frobenius (D : BareSymbols (R:=R)) (n : ℕ) [NeZero n] :
    Nonempty (Frobenius R n) := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨β,hβ⟩ := TameGeometry.MatrixTheorem.arithmetic_lift (A:=R) ℓ
  obtain ⟨E,i,hu,hi⟩ := canonical_unramified D β hβ n
  exact ⟨E,i,hu,β,hβ,hi⟩

variable (P : Frobenius R n) (D : BareSymbols (R:=R))
namespace Frobenius
abbrev η := fromLayer P.E P.i

def fundamental (π : R) (hπ : Irreducible π) : Br F₀ := P.η.value (parameterUnit π hπ)

include D in
omit [NeZero n] in
theorem parameter (π : R) (hπ : Irreducible π) :
    art (D.single P.E).choose (parameterUnit π hπ) = (P.E.res P.β)⁻¹ :=
  base_frobenius (D.single P.E).choose_spec P.inert π hπ P.β P.power

include D in
theorem independent (π t : R) (hπ : Irreducible π) (ht : Irreducible t) :
    P.fundamental π hπ = P.fundamental t ht := by
  let x := parameterUnit π hπ
  let y := parameterUnit t ht
  have hy : x*y⁻¹ ∈ P.E.normGroup := by
    rw [←kernel (D.single P.E).choose,MonoidHom.mem_ker,map_mul,map_inv,
      P.parameter D _ hπ,P.parameter D _ ht,mul_inv_cancel]
  have hx := norm_zero P.E P.i (x*y⁻¹) hy
  change P.η.value x = P.η.value y
  rw [← mul_inv_cancel_right x y⁻¹,inv_inv, Character.value_mul,hx,zero_add]

include D in
theorem prime (χ : Character F₀ n) (π : R) (hπ : Irreducible π) :
    χ.value (parameterUnit π hπ) ∈ AddSubgroup.zmultiples (P.fundamental π hπ) := by
  let x := parameterUnit π hπ
  obtain ⟨t,ht,hr⟩ :=
    D.finiteLaws.arithmetic P.E (D.single P.E).choose_spec x
  have he : P.η.val t⁻¹ = 1 := by
    change (P.i (P.E.res t⁻¹)).toAdd = 1
    rw [hr,P.parameter D _ hπ,inv_inv,P.normalized]
  let b := (-χ.val t⁻¹).val
  have hb : b • (1 : ZMod n) = -χ.val t⁻¹ := by
    rw [nsmul_eq_mul,mul_one]
    exact ZMod.natCast_zmod_val _
  have hz : (χ.plus (P.η.times b)).val t⁻¹ = 0 := by
    change χ.val t⁻¹ + b • P.η.val t⁻¹ = 0
    rw [he,hb,add_neg_cancel]
  have ho := zero_at_kernel D _ x t⁻¹ (by rw [map_inv,ht]) hz
  rw [Character.value_add,Character.value_times,add_eq_zero_iff_eq_neg] at ho
  rw [ho]
  exact AddSubgroup.neg_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)

include D in
theorem range (χ : Character F₀ n) (π : R) (hπ : Irreducible π) (x : F₀ˣ) :
    χ.value x ∈ AddSubgroup.zmultiples (P.fundamental π hπ) := by
  let Z := AddSubgroup.zmultiples (P.fundamental π hπ)
  have hp (t : R) (ht : Irreducible t) : χ.value (parameterUnit t ht) ∈ Z := by
    have hm := P.prime D χ t ht
    rw [P.independent D t π ht hπ] at hm
    exact hm
  have hu (u : Rˣ) : χ.value (unitsInto R u) ∈ Z := by
    have hπ' := (irreducible_mul_units u).mpr hπ
    have he : parameterUnit (π * u.val) hπ' = parameterUnit π hπ * unitsInto R u :=
      Units.ext (map_mul (into R) π u.val)
    have hh := hp _ hπ'
    rw [he,Character.value_mul] at hh
    exact (Z.add_mem_cancel_left (hp _ hπ)).mp hh
  obtain ⟨j,u,he⟩ := Local.factors hπ x.val x.ne_zero
  let v := Units.map (integralCopy R).symm.toRingHom.toMonoidHom u
  have hx : x = parameterUnit π hπ ^ j * unitsInto R v := by
    apply Units.ext
    rw [Units.val_mul,Units.val_zpow_eq_zpow_val]
    refine he.trans ?_
    have hv : (unitsInto R v).val = u.val.val :=
      congrArg Subtype.val ((integralCopy R).apply_symm_apply u.val)
    rw [hv]
    rfl
  let h : F₀ˣ →* Multiplicative (HTwo (Sc F₀)) := MonoidHom.mk'
    (fun a ↦ .ofAdd (χ.value a))
    (fun a b ↦ by dsimp only; rw [χ.value_mul,ofAdd_add])
  rw [hx,Character.value_mul]
  apply Z.add_mem _ (hu v)
  change (h (parameterUnit π hπ ^ j)).toAdd ∈ Z
  rw [map_zpow,toAdd_zpow]
  exact Z.zsmul_mem (hp _ hπ) j

end Frobenius

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDInertSplit
section

/-! # Every cyclic class over a local field dies on an unramified extension -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

variable (P : Frobenius R n) (D : BareSymbols (R:=R))

theorem splitFrob {z : ZTwo (Sc F₀)} {π : R} (hπ : Irreducible π)
    (hz : qTwo _ z ∈ AddSubgroup.zmultiples (P.fundamental π hπ)) :
    Split z P.E.res.ker := by
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  let y := P.η.classAt (parameterUnit π hπ)
  have hs : Split (j • y) P.E.res.ker := by
    refine ⟨fun _ ↦ 0,IsLocallyConstant.const _,fun g h ↦ ?_⟩
    change j • y.val g.val h.val = 0 + Sc F₀ g.val 0 - 0
    have h₁ : y.val g.val h.val = 0 := (fromLayer_relative P.E P.i _).right _ _ h.property
    rw [h₁,smul_zero,map_zero,add_zero,sub_zero]
  exact hs.tweak (by rw [map_zsmul];exact hj.symm)

include D in
theorem split_cyclic {z : ZTwo (Sc F₀)}
    {χ : G₀ →* Multiplicative (ZMod n)} (hl : IsLocallyConstant χ)
    (hu : Function.Surjective χ) (hs : Split z χ.ker) :
    ∃ V : Subgroup G₀, IsOpen (V : Set G₀) ∧
      (∀ g : LocalGroup R, ResiduePower R g 1 → g ∈ V) ∧ Split z V := by
  obtain ⟨x,hx⟩ := cyclic_class hl hu hs
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨P⟩ := exists_frobenius D n
  refine ⟨P.E.res.ker,P.E.locally.isOpen_fiber 1,P.inert,splitFrob P hπ ?_⟩
  rw [hx]
  exact P.range D _ π hπ _

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDLocalTransfer
section


/-! # The cyclic descent criterion on every open subgroup of a local Galois group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open IntermediateField InfiniteGalois
attribute [local instance] local_top

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

def scEquiv (j : FieldView K L) : Scalars K ≃+ Scalars L where
  toFun a := Additive.ofMul (Units.map j.e.toRingEquiv.toMonoidHom a.toMul)
  invFun a := Additive.ofMul (Units.map j.e.symm.toRingEquiv.toMonoidHom a.toMul)
  left_inv a := sc_injective (j.e.symm_apply_apply _)
  right_inv a := sc_injective (j.e.apply_symm_apply _)
  map_add' a b := sc_injective (map_mul j.e _ _)

theorem scChange (j : FieldView K L) : Change (Sc K) (Sc L) j.emb (scEquiv j) :=
  fun g x ↦ sc_injective (j.compat _ _)

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

omit [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem model {U : Subgroup G₀} (ho : IsOpen (U : Set G₀)) :
    ∃ B : LocalSymbols.Comparison.Over R, B.resHom.range = U := by
  let E := fixedField U
  have he : E.fixingSubgroup = U := fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen ho⟩
  haveI : FiniteDimensional F₀ E := (InfiniteGalois.isOpen_iff_finite E).mp (by rwa [he])
  obtain ⟨B,hB⟩ := integer_model (R:=R) E
  exact ⟨B,hB.trans he⟩

omit [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem local_descent (d : FiniteReciprocity.{u}) (z : ZTwo (Sc F₀)) (I : Subgroup G₀)
    (hi : ∀ g ∈ I, ResiduePower R g 1) : Descent z I := by
  intro U ho
  haveI : T2Space G₀ := inferInstanceAs
    (T2Space (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀))
  obtain ⟨B,hB⟩ := model (R:=R) ho
  letI := B.f.toAlgebra
  haveI : IsTopologicalGroup (GK (FractionRing B.S)) := top_group (K:=FractionRing B.S)
  haveI : CompactSpace (GK (FractionRing B.S)) := compact_galois (K:=FractionRing B.S)
  apply of_open (J:=GK (FractionRing B.S)) (B:=Sc (FractionRing B.S)) z ho B.J.continuous B.J.injective hB (scChange B.J)
  intro n hn χ hl hu hs
  obtain ⟨V,hv,hI,hs'⟩ := split_cyclic (d B.S) hl hu hs
  exact ⟨V,hv,fun g hg ↦ hI g ((B.power_iff g 1).mp (hi _ hg)),hs'⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDGenerates
section




/-! # The unramified fundamental classes generate the full local Brauer group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

open Published
attribute [local instance] local_top

theorem generated (d : FiniteReciprocity.{u}) (π : R) (hπ : Irreducible π) (b : Br F₀) :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ P : Frobenius R n,
      b ∈ AddSubgroup.zmultiples (P.fundamental π hπ) := by
  obtain ⟨z,rfl⟩ := CompactSupport.Segment.onto _ _ b
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨S⟩ := deriveTame ℓ R (TameGeometry.padic_integers ℓ R)
  let ρ : G₀ →* S.D := S.π.comp S.β
  have hρ : Continuous ρ := S.groups.cont.comp S.quotient.continuous
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  haveI : TotallyDisconnectedSpace G₀ := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀))
  have hD : Descent z ρ.ker := local_descent (R:=R) d z ρ.ker (fun g hg ↦ (S.inertia g).mpr hg)
  obtain ⟨N,hN⟩ := split_normal z
  let f := QuotientGroup.mk' N.toSubgroup
  haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
  have hf : IsLocallyConstant f := Marked.lc_quot N.toOpenSubgroup.isOpen'
  haveI : IsSolvable (G₀ ⧸ N.toSubgroup) :=
    wild_soluble S f hf (QuotientGroup.mk'_surjective _)
  have hs : Split z f.ker := by rw [QuotientGroup.ker_mk'];exact hN
  obtain ⟨V,ho,_,hi,hv⟩ := hD.soluble f hf hs (U:=⊤) isOpen_univ
  obtain ⟨t,ht⟩ := S.quotient.surjective S.σ
  have he : ρ t = S.π S.σ := congrArg S.π ht
  have hd : Dense (Subgroup.zpowers (ρ t) : Set S.D) := by rw [he];exact S.groups.unramified
  obtain ⟨n,hn,χ,hl,hu,_,hk⟩ := cyclic_quotient hρ hd ho ((le_inf le_rfl le_top).trans hi)
  obtain ⟨x,hx⟩ := cyclic_class hl hu (hv.smaller hk)
  obtain ⟨P⟩ := exists_frobenius (d R) n
  rw [hx]
  exact ⟨n,hn,P,P.range (d R) _ π hπ x⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDCompatibility
section


/-! # Compatibility of the unramified fundamental classes across the finite layers -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

open Published
attribute [local instance] local_top
namespace Frobenius
variable {m d : ℕ} [NeZero m] [NeZero d] (P : Frobenius R n) (Q : Frobenius R d)

theorem at_lift (D : BareSymbols (R:=R)) (t : LocalGroup R)
    (ht : ResiduePower R t (Nat.card (ResidueField R))) : P.η.val t = 1 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h := base_frobenius (D.single P.E).choose_spec P.inert π hπ t ht
  rw [P.parameter D _ hπ,inv_inj] at h
  change (P.i (P.E.res t)).toAdd = 1
  rw [←h]
  exact P.normalized

theorem agree (D : BareSymbols (R:=R)) (g : G₀) :
    ∃ j : ℤ, P.η.val g = j • (1 : ZMod n) ∧ Q.η.val g = j • (1 : ZMod d) := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨S⟩ := deriveTame ℓ R (TameGeometry.padic_integers ℓ R)
  let ρ : G₀ →* S.D := S.π.comp S.β
  have hρ : Continuous ρ := S.groups.cont.comp S.quotient.continuous
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  have hβ : ρ P.β = S.π S.σ := S.arithmetic P.β P.power
  have hd : Dense (Subgroup.zpowers (ρ P.β) : Set S.D) := by
    rw [hβ];exact S.groups.unramified
  let q := P.E.res.prod Q.E.res
  have hl : IsLocallyConstant q := P.E.locally.comp₂ Q.E.locally Prod.mk
  have hk : ρ.ker ≤ q.ker := by
    intro x hx
    have hi : ResiduePower R x 1 := (S.inertia x).mpr hx
    exact Prod.ext (P.inert x hi) (Q.inert x hi)
  obtain ⟨j,hj⟩ := same_power hρ hd q hl hk g
  rw [←map_zpow] at hj
  have ea : P.E.res (P.β ^ j) = P.E.res g := congrArg Prod.fst hj
  have eb : Q.E.res (P.β ^ j) = Q.E.res g := congrArg Prod.snd hj
  have h := Q.at_lift D P.β P.power
  change (Q.i (Q.E.res P.β)).toAdd = 1 at h
  refine ⟨j,?_,?_⟩
  · change (P.i (P.E.res g)).toAdd = _
    rw [←ea,map_zpow,map_zpow,toAdd_zpow,P.normalized]
  · change (Q.i (Q.E.res g)).toAdd = _
    rw [←eb,map_zpow,map_zpow,toAdd_zpow,h]

theorem extend (D : BareSymbols (R:=R)) (h : d = n*m) (π : R) (hπ : Irreducible π) :
    m • Q.fundamental π hπ = P.fundamental π hπ := by
  unfold fundamental
  rw [←Character.value_times]
  apply Character.value_eq
  intro g
  obtain ⟨j,hj,hk⟩ := P.agree Q D g
  change fraction d (m • Q.η.val g) = fraction n (P.η.val g)
  rw [hk,hj,map_nsmul,map_zsmul,map_zsmul,smul_comm,extend_frac h]
end Frobenius

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDOrder
section

/-! # The unramified fundamental class has exact order equal to the residual degree -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

namespace Frobenius
variable (P : Frobenius R n)

theorem detects (D : BareSymbols (R:=R)) (x : F₀ˣ) :
    P.η.value x = 0 ↔ (P.i (art (D.single P.E).choose x)).toAdd = 0 := by
  have h : P.η.value x = 0 ↔ x ∈ P.E.normGroup := by
    rcases eq_or_lt_of_le (show 1 ≤ n from NeZero.pos n) with hn|hn
    · subst n
      have hm : x ∈ P.E.normGroup := by
        rw [←kernel (D.single P.E).choose,MonoidHom.mem_ker]
        apply P.i.injective
        exact Subsingleton.elim _ _
      exact iff_of_true (norm_zero _ _ _ hm) hm
    exact norm_criterion _ _ hn
  rw [h,←kernel (D.single P.E).choose,MonoidHom.mem_ker]
  constructor
  · intro he
    rw [he,map_one,toAdd_one]
  intro he
  apply P.i.injective
  rw [map_one]
  exact Multiplicative.toAdd.injective he

theorem order (D : BareSymbols (R:=R)) (π : R) (hπ : Irreducible π) (j : ℤ) :
    j • P.fundamental π hπ = 0 ↔ j • fraction n 1 = 0 := by
  let x := parameterUnit π hπ
  let h : F₀ˣ →* Multiplicative (HTwo (Sc F₀)) := MonoidHom.mk'
    (fun a ↦ .ofAdd (P.η.value a))
    (fun a b ↦ by dsimp only; rw [Character.value_mul,ofAdd_add])
  have hv : P.η.value (x^j) = j • P.fundamental π hπ := by
    change (h (x^j)).toAdd = _
    rw [map_zpow,toAdd_zpow]
    rfl
  rw [←hv,P.detects D,map_zpow,P.parameter D _ hπ,map_zpow,map_inv,toAdd_zpow,
    toAdd_inv,P.normalized,smul_neg,neg_eq_zero,←map_zsmul]
  exact (map_eq_zero_iff (fraction n) (Primes.Catalogue.CompactSecond.FiniteRing.fraction_injective n)).symm
end Frobenius

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedKPrimitive
section


/-! # Embedding constant cyclic coefficients into the algebraic closure -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

structure Root (n : ℕ) (K : Type u) [Field K] where
  z : K
  primitive : IsPrimitiveRoot z n

theorem sc_smul (x : Scalars K) (d : ℕ) : valSc (d • x) = valSc x ^ d := by
  rw [valSc,toMul_nsmul,Units.val_pow_eq_pow_val]
  rfl

theorem sc_ne (x : Scalars K) : valSc x ≠ 0 := x.toMul.ne_zero

theorem sc_divisible (n : ℕ) [NeZero n] (x : Scalars K) : ∃ b : Scalars K, n • b = x := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (valSc x) (NeZero.pos n)
  have hn : w ≠ 0 := by
    intro e
    exact sc_ne x (hw.symm.trans (by rw [e,zero_pow (NeZero.ne n)]))
  exact ⟨.ofMul (Units.mk0 w hn),sc_injective ((sc_smul _ _).trans hw)⟩

namespace Root
variable (Z : Root n K)

def value : AlgebraicClosure K := algebraMap K _ Z.z

theorem prim : IsPrimitiveRoot Z.value n := Z.primitive.map_of_injective (algebraMap K _).injective

def base : Scalars K := Additive.ofMul (Units.mk0 Z.value (Z.prim.ne_zero (NeZero.ne _)))

theorem torsion : n • Z.base = 0 := sc_injective ((sc_smul _ _).trans Z.prim.pow_eq_one)

def coeff : ZMod n →+ Scalars K where
  toFun x := x.val • Z.base
  map_zero' := by rw [ZMod.val_zero,zero_smul]
  map_add' x y := by
    rw [ZMod.val_add,←add_nsmul]
    nth_rw 2 [←Nat.mod_add_div (x.val+y.val) n]
    rw [add_nsmul,mul_comm n,mul_smul,Z.torsion,smul_zero,add_zero]

theorem val (x : ZMod n) : valSc (Z.coeff x) = Z.value ^ x.val := sc_smul _ _

theorem injective : Function.Injective Z.coeff := by
  intro x y e
  have h := congrArg valSc e
  rw [Z.val,Z.val] at h
  exact ZMod.val_injective _ (Z.prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

theorem image (x : Scalars K) (hx : n • x = 0) : ∃ c, Z.coeff c = x := by
  obtain ⟨a,ha,e⟩ := Z.prim.eq_pow_of_pow_eq_one
    (show valSc x ^ n = 1 by rw [←sc_smul,hx];rfl)
  exact ⟨a,sc_injective (by rw [Z.val,ZMod.val_natCast_of_lt ha,e])⟩

theorem fixed (g : GK K) (x : ZMod n) : Sc K g (Z.coeff x) = Z.coeff x := by
  apply sc_injective
  change actOn g (valSc (Z.coeff x)) = _
  rw [Z.val,map_pow]
  exact congrArg (· ^ x.val) ((actOn g).commutes _)

theorem smul (x y : ZMod n) : Z.coeff (x*y) = x.val • Z.coeff y := by
  rw [←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedDInvariant
section

/-! # The normalized local Brauer isomorphism from finite reciprocity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 160000

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

def Rep (π : R) (hπ : Irreducible π) (b : Br F₀) (x : CompactSupport.Circle) : Prop :=
  ∃ n : ℕ, ∃ _ : NeZero n, ∃ P : Frobenius R n, ∃ j : ℤ,
    b = j • P.fundamental π hπ ∧ x = j • fraction n 1

variable {π : R} {hπ : Irreducible π} {b b' : Br (FractionRing R)} {x x' : CompactSupport.Circle}

theorem Rep.sub (D : BareSymbols (R:=R)) (h : Rep π hπ b x) (h' : Rep π hπ b' x') :
    Rep π hπ (b-b') (x-x') := by
  unfold Rep at h h' ⊢
  rcases h with ⟨n,hn,P,i,hb,hx⟩
  rcases h' with ⟨m,hm,Q,j,hb',hx'⟩
  rw [hb,hx,hb',hx']
  obtain ⟨W⟩ := exists_frobenius D (n*m)
  refine ⟨n*m,inferInstance,W,i*m-j*n,?_,?_⟩
  · rw [sub_zsmul,mul_zsmul,mul_zsmul,natCast_zsmul,natCast_zsmul,
      P.extend W D (m:=m) rfl,Q.extend W D (Nat.mul_comm _ _), sub_eq_add_neg]
  rw [sub_zsmul,mul_zsmul,mul_zsmul,natCast_zsmul,natCast_zsmul,
    extend_frac (n:=n) (m:=m) rfl,extend_frac (Nat.mul_comm n m), sub_eq_add_neg]

theorem Rep.zero (D : BareSymbols (R:=R)) (h : Rep π hπ b x) : b = 0 ↔ x = 0 := by
  unfold Rep at h
  rcases h with ⟨n,hn,P,j,hb,hx⟩
  rw [hb,hx]
  exact P.order D π hπ j

theorem invariant (d : FiniteReciprocity.{u}) :
    ∃ e : Br F₀ ≃+ CompactSupport.Circle, Carry.Unramified (R:=R) e.toAddMonoidHom := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h (b : Br F₀) : ∃ x, Rep π hπ b x := by
    obtain ⟨n,hn,P,hb⟩ := generated d π hπ b
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    exact ⟨_,n,hn,P,j,hj.symm,rfl⟩
  have h' (x : CompactSupport.Circle) : ∃ b, Rep π hπ b x := by
    obtain ⟨n,hn,j,hj⟩ := fraction_surjective x
    obtain ⟨P⟩ := exists_frobenius (d R) n
    exact ⟨_,n,hn,P,j,rfl,hj⟩
  have hc := graph_iso (Rep π hπ) h h'
    (fun a b ↦ Rep.sub (d R) a b) (fun a ↦ Rep.zero (d R) a)
  let e := hc.choose
  have he := hc.choose_spec
  refine ⟨e,?_⟩
  intro E hu t ht n hn i hi a ha
  let P : Frobenius R n := ⟨E,i,hu,t,ht,hi⟩
  change e (P.fundamental a ha) = _
  exact he _ _ ⟨n,hn,P,1,by rw [one_zsmul]; exact P.independent (d R) a π ha hπ,
    by rw [one_zsmul]⟩

def cyclicInvariant (d : FiniteReciprocity.{u}) (R : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] : CyclicInvariant (d R) :=
  let h := invariant (R:=R) d
  Carry.realize (d R) h.choose.toAddMonoidHom h.choose.injective h.choose_spec







end BUFM.PositiveBG.LocalBrauer
end

end


-- RedKScalar
section

/-! # Kummer classes over a field with the given roots of unity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

def pointUnit (x : Kˣ) : Scalars K := Additive.ofMul (scalar x)

theorem point_val (x : Kˣ) : valSc (pointUnit x) = algebraMap K _ x.val := rfl

theorem point_add (x y : Kˣ) : pointUnit (x*y) = pointUnit x + pointUnit y :=
  sc_injective (by rw [point_val,Units.val_mul,valSc_add,point_val,point_val,map_mul])

theorem point_pow (x : Kˣ) (n : ℕ) : pointUnit (x^n) = n • pointUnit x :=
  sc_injective (by rw [point_val,Units.val_pow_eq_pow_val,sc_smul,point_val,map_pow])

theorem point_inj : Function.Injective (pointUnit (K:=K)) := by
  intro a b e
  exact Units.ext ((algebraMap K (AlgebraicClosure K)).injective (congrArg valSc e))

theorem point_fixed (x : Kˣ) (g : GK K) : Sc K g (pointUnit x) = pointUnit x :=
  sc_injective ((actOn g).commutes _)

theorem hilbert [CharZero K] {f : GK K → Scalars K} (hf : Z₁ (Sc K) f) :
    ∃ b, f = d₀ (Sc K) b := by
  haveI : IsTopologicalGroup (GK K) := inferInstanceAs
    (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  exact absolute_hilbert_ninety (l:=MonoidHom.id (GK K)) continuous_id Function.injective_id hf

theorem delta_lc (b : Scalars K) : IsLocallyConstant (d₀ (Sc K) b) :=
  (smoothSc b).sub (IsLocallyConstant.const _)

namespace Root
variable (Z : Root n K)

theorem decode {X : Type u} [TopologicalSpace X] {f : X → Scalars K}
    (hl : IsLocallyConstant f) (ht : ∀ x, n • f x = 0) :
    ∃ c : X → ZMod n, IsLocallyConstant c ∧ ∀ x, Z.coeff (c x) = f x := by
  choose c hc using fun x ↦ Z.image _ (ht x)
  refine ⟨c,?_,hc⟩
  rw [IsLocallyConstant.iff_exists_open] at hl ⊢
  intro x
  obtain ⟨U,hU,hx,he⟩ := hl x
  exact ⟨U,hU,hx,fun y hy ↦ Z.injective ((hc y).trans ((he y hy).trans (hc x).symm))⟩

theorem kill (c : ZMod n) : n • Z.coeff c = 0 := by
  rw [←map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

theorem char_of_point (x : Kˣ) {b : Scalars K} (hb : n • b = pointUnit x) :
    ∃ χ : Ch n (GK K), ∀ g, Z.coeff (χ.val g) = d₀ (Sc K) b g := by
  have ht (g) : n • d₀ (Sc K) b g = 0 := by
    rw [d₀,nsmul_sub,←map_nsmul,hb,point_fixed,sub_self]
  obtain ⟨c,hl,hc⟩ := Z.decode (delta_lc b) ht
  refine ⟨⟨c,hl,?_⟩,hc⟩
  intro g h
  apply Z.injective
  have he := d₁_d₀ (Sc K) b g h
  rw [d₁,←hc,←hc,←hc,Z.fixed,sub_eq_zero] at he
  rw [map_add]
  exact he.symm

theorem point_of_char [CharZero K] (χ : Ch n (GK K)) :
    ∃ x : Kˣ, ∃ b : Scalars K, n • b = pointUnit x ∧
      ∀ g, Z.coeff (χ.val g) = d₀ (Sc K) b g := by
  let f := Z.coeff ∘ χ.val
  have hf : Z₁ (Sc K) f := by
    refine ⟨(Ch.lc χ).comp Z.coeff,?_⟩
    intro g k
    simp only [d₁,f,Function.comp_apply,Z.fixed,Ch.mul,map_add,sub_self]
  obtain ⟨b,hb⟩ := hilbert hf
  have he (g : GK K) : Sc K g (n • b) = n • b := by
    rw [map_nsmul,←sub_eq_zero,←nsmul_sub]
    change n • d₀ (Sc K) b g = 0
    rw [←hb]
    exact Z.kill _
  obtain ⟨x,hx⟩ := from_base (n • b) he
  exact ⟨x,b,hx,fun g ↦ congrFun hb g⟩
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- KDSplitField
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
attribute [local instance] local_top
open Tunnel Dvr
variable {K : Type u} [Field K] [CharZero K] {E : Type u} [Group E]
variable (π : GK K →* E)
abbrev extension := IntermediateField.fixedField π.ker

lemma extension_eq (hc : IsLocallyConstant π) : (extension π).fixingSubgroup = π.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker,π.ker.isClosed_of_isOpen (hc.isOpen_fiber 1)⟩

lemma properties (hc : IsLocallyConstant π) :
    FiniteDimensional K (extension π) ∧ IsGalois K (extension π) := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
  rw [extension_eq π hc]
  exact ⟨hc.isOpen_fiber 1,inferInstance⟩

lemma restriction [IsGalois K (extension π)] (hc : IsLocallyConstant π)
    (hs : Function.Surjective π) :
    ∃ ρ : E ≃* (extension π ≃ₐ[K] extension π),
      ∀ g : GK K, ∀ x : extension π, (ρ (π g) x).val = actOn g x.val := by
  let L := extension π
  let r : GK K →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have h : r.ker = π.ker := L.restrictNormalHom_ker.trans (extension_eq π hc)
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  let f : E →* (L ≃ₐ[K] L) :=
    MonoidHom.liftOfSurjective π hs ⟨r,h.ge⟩
  have he (g : GK K) : f (π g) = r g := by
    have e := congrArg Subtype.val
      ((MonoidHom.liftOfSurjective π hs).symm_apply_apply ⟨r,h.ge⟩)
    exact DFunLike.congr_fun e g
  have hb : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro y
      obtain ⟨g,rfl⟩ := hs y
      rw [he,← MonoidHom.mem_ker,h]
      exact id
    · intro x
      obtain ⟨g,rfl⟩ := hr x
      exact ⟨π g,he g⟩
  refine ⟨MulEquiv.ofBijective f hb,fun g x => ?_⟩
  change (f (π g) x).val = _
  rw [he]
  exact (actOn g).restrictNormal_commutes L x

def field_map : Dvr.units (extension π) →+ invariants (res π (Sc K)) := by
  let j := Dvr.incline (extension π) (AlgebraicClosure K)
  refine j.codRestrict _ ?_
  intro x
  rw [mem_invariants]
  intro g
  apply sc_injective
  exact x.toMul.val.property g

lemma field_bij : Function.Bijective (field_map π) := by
  constructor
  · intro x y h
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun m => valSc (K:=K) m.val) h
  · intro x
    have hx : valSc x.val ∈ extension π := by
      intro g
      exact congrArg (valSc (K:=K)) ((mem_invariants _).mp x.property g)
    let z : extension π := ⟨_,hx⟩
    have hz : z ≠ 0 := fun h => ProPresentation.sc_ne x.val (congrArg Subtype.val h)
    exact ⟨Additive.ofMul (Units.mk0 z hz),Subtype.ext (sc_injective rfl)⟩

lemma field_equivariant (hs : Function.Surjective π) (ρ : E ≃* (extension π ≃ₐ[K] extension π))
    (h : ∀ g : GK K, ∀ x : extension π, (ρ (π g) x).val = actOn g x.val) :
    LocalRank.Equivariant (unitAction (fieldAut ρ)) (Tunnel.field π (Sc K) hs) (field_map π) := by
  intro g x
  obtain ⟨g,rfl⟩ := hs g
  rw [show Tunnel.field π (Sc K) hs (π g) = _ from DFunLike.congr_fun (field_eq π (Sc K) hs) g]
  exact Subtype.ext (sc_injective (h g x.toMul.val))
end Complete
end BUFM.PositiveBG.Signed
end

end


-- KDAbsolute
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
attribute [local instance] local_top
open Tunnel Dvr
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
variable {p : ℕ} [Fact p.Prime]
open IntegralBoundary
variable {K : Type u} [Field K] [CharZero K]

lemma full_kummer (n : ℕ) [NeZero n] : Kummer n (Sc K) :=
  ⟨smoothSc,ProPresentation.sc_divisible n,fun _ h => ProPresentation.hilbert h⟩

lemma open_kummer (n : ℕ) [NeZero n] {H : Subgroup (GK K)} (ho : IsOpen (H : Set (GK K))) :
    Kummer n ((Sc K).comp H.subtype) :=
  ⟨fun m => (smoothSc m).comp_continuous continuous_subtype_val,
    ProPresentation.sc_divisible n, one_zero ho⟩

lemma roots_card (K : Type u) [Field K] [CharZero K] (n : ℕ) [NeZero n] :
    Nat.card (tors n (Scalars K)) = n := by
  let e : tors n (Scalars K) ≃ rootsOfUnity n (AlgebraicClosure K) :=
    { toFun x := ⟨Additive.toMul x.val,(mem_rootsOfUnity _ _).mpr (by
        rw [← toMul_nsmul, show n • x.val = 0 from x.property]; rfl)⟩
      invFun x := ⟨Additive.ofMul x.val, by
        show n • Additive.ofMul x.val = 0
        rw [← ofMul_pow, (mem_rootsOfUnity _ _).mp x.property]; rfl⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

lemma circle_card (n : ℕ) [NeZero n] : Nat.card (tors n CompactSupport.Circle) = n := by
  let r := ((1 / (n:ℚ) : ℚ) : CompactSupport.Circle)
  let U := AddSubgroup.zmultiples r
  haveI : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  have h : addOrderOf r = n := AddCircle.addOrderOf_period_div (p := (1:ℚ)) (NeZero.pos n)
  have he : tors n CompactSupport.Circle = U := by
    apply le_antisymm
    · exact fun _ hx => cyclic_range (NeZero.pos n) hx
    · apply AddSubgroup.zmultiples_le.mpr
      exact show n • r = 0 by rw [← h,addOrderOf_nsmul_eq_zero]
  rw [he]
  exact (Nat.card_zmultiples _).trans h

universe v
def tor_equiv {Y : Type v} [AddCommGroup Y] (n : ℕ) (e : M ≃+ Y) :
    tors n M ≃+ tors n Y where
  toFun x := ⟨e x.val,show n • e x.val = 0 by
    rw [← map_nsmul, show n • x.val = 0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val,show n • e.symm x.val = 0 by
    rw [← map_nsmul, show n • x.val = 0 from x.property,map_zero]⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
variable [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
lemma local_two (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    (d : FiniteReciprocity.{u}) (n : ℕ) [NeZero n] :
    Nat.card (HTwo (tor n (Sc (FractionRing R)))) = n := by
  haveI : CharZero (FractionRing R) := IsFractionRing.charZero R
  obtain ⟨e,_⟩ := LocalBrauer.invariant (R:=R) d
  let i := (full_kummer n (K:=FractionRing R)).second.trans (tor_equiv n e)
  exact (Nat.card_congr i.toEquiv).trans (circle_card n)
end Complete
end BUFM.PositiveBG.Signed
end

end


-- KDSplitMass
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
attribute [local instance] local_top
open Tunnel Dvr
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
variable {p : ℕ} [Fact p.Prime]
variable {E : Type u} [Group E] [Finite E]
set_option maxHeartbeats 2600000

lemma split_mass (π : GK (FractionRing R) →* E) (hc : IsLocallyConstant π)
    (hs : Function.Surjective π) (hp : p.Coprime (Nat.card E))
    [Finite M] [Finite N] (A : Action E M) (B : Action E N)
    (hm : Killed p M) (hn : Nat.card N = p) :
    Parts p (invariants (res π (Sc (FractionRing R)))) ∧
    (charge hp A B).norm (Tunnel.field π (Sc (FractionRing R)) hs) = (Nat.card M:ℚ)^degree R p *
      (charge hp A B).value (LocalRank.trivial E (digit.{u} p)) := by
  let L := extension π
  let S := integralClosure R L
  haveI : CharZero (FractionRing R) := IsFractionRing.charZero R
  obtain ⟨hd,hg⟩ := properties π hc
  haveI : Module.Finite R S := IsIntegralClosure.finite R (FractionRing R) L S
  have hf : (algebraMap R S).Finite := finite_base
  obtain ⟨hl,hc'⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  haveI := FiniteDVR.finite_residue hf
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain R (FractionRing R) L
  have hi : Function.Injective (algebraMap R S) := fun x y h => Dvr.into R (FractionRing R) L
    (by rw [IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L y,h])
  haveI : IsDiscreteValuationRing S := Scaling.valuation_of_finite (O:=R) S hi
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap (FractionRing R) L).injective
  haveI : CharZero S := inferInstanceAs (CharZero (integralClosure R L))
  haveI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R (FractionRing R) L S
  haveI : IsLocalHom (algebraMap R S) := FiniteDVR.is_local hf.to_isIntegral
  obtain ⟨ρ,hρ⟩ := restriction π hc hs
  obtain ⟨a,c⟩ := Dvr.unit_mass R ρ hp A B hm hn
  have e := field_equivariant π hs ρ hρ
  have h := field_bij π
  haveI : Finite ((invariants (res π (Sc (FractionRing R)))) ⧸ (field_map π).range) := by
    rw [AddMonoidHom.range_eq_top.mpr h.2]
    infer_instance
  exact ⟨(exact_range e h.1).middle a (finite_parts _ _),
    ((charge hp A B).norm_embed e h.1 a).symm.trans c⟩
end Complete
end BUFM.PositiveBG.Signed
end

end
