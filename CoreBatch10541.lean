import RedGRoots
import BUFM.ChosenView
import CoreBatch10415
import CoreBatch00381
import CoreBatch10139
import CoreBatch10374
import RedGUnrestrictedSeries
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.TensorProduct.Nontrivial


-- RedGOpenSubgroup
section





/-! # Realizing an open subgroup of a decomposition group over a number field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 160000

open Reduction Primes PlaceRing.DirectArtin

theorem open_extension {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (B : Subgroup G)
    (H : Subgroup B) (ho : IsOpen (H:Set B)) :
    ∃ U : Subgroup G, IsOpen (U:Set G) ∧ ∀ x : B, x.val ∈ U ↔ x ∈ H := by
  obtain ⟨O,hO,hE⟩ := isOpen_induced_iff.mp ho
  have hO1 : (1:G) ∈ O := by
    have h1 : (1:B) ∈ (H:Set B) := H.one_mem
    rwa [← hE] at h1
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one hO hO1
  let a := QuotientGroup.mk' N.toSubgroup
  let U := (H.map (a.comp B.subtype)).comap a
  refine ⟨U,U.isOpen_of_openSubgroup (U:=N.toOpenSubgroup) ?_,fun x ↦ ⟨?_,?_⟩⟩
  · intro g hg
    exact ⟨1,H.one_mem, (map_one _).trans ((QuotientGroup.eq_one_iff g).mpr hg).symm⟩
  · rintro ⟨y,hy,h⟩
    have hn : (y⁻¹*x : B) ∈ H := by
      change (y⁻¹*x : B) ∈ (H:Set B)
      rw [← hE]
      exact hN ((QuotientGroup.eq (a:=y.val) (b:=x.val) (s:=N.toSubgroup)).mp h)
    simpa using H.mul_mem hy hn
  · exact fun hx ↦ ⟨x,hx,rfl⟩

theorem scalar_transport {G H : Type u} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] {p : ℕ} (e : G ≃ₜ* H) (h : ScalarBound G p) : ScalarBound H p := by
  intro L _ _ hL
  have hh := h L hL
  have hc : Nat.card (HTwo (trivial G L)) = Nat.card (HTwo (trivial H L)) := by
    rw [two_order,two_order]
    exact Chart.second_count e (trivial H L)
  refine ⟨Nat.finite_of_card_ne_zero ?_,hc.ge.trans hh.2⟩
  rw [← hc]
  letI := hh.1
  exact Nat.card_pos.ne'

variable {K : Type u} [Field K] [NumberField K] {w : RootIdeal K}

theorem open_decomp {H : Subgroup (decomp w)} (ho : IsOpen (H:Set (decomp w))) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (V : FieldView K L) (e : decomp (V.transfer w) ≃ₜ* H),
        ∀ g, (e g).val.val = V.emb g.val := by
  haveI := top_group (K:=K)
  haveI := compact_galois (K:=K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : T2Space (GK K) :=
    inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨U,hU,he⟩ := open_extension (decomp w) H ho
  obtain ⟨R⟩ := realization hU
  let V := R.view
  let f : decomp (V.transfer w) →* H :=
    (restrict V w).codRestrict H (fun g ↦ (he _).mp (R.image.le ⟨g.val,rfl⟩))
  have hf : Function.Bijective f := by
    refine ⟨fun g g' h ↦ Subtype.ext (V.injective
      (congrArg (fun x : H ↦ x.val.val) h)),?_⟩
    intro x
    have hx : x.val.val ∈ U := (he _).mpr x.property
    rw [← R.image] at hx
    obtain ⟨g,hg⟩ := hx
    exact ⟨⟨g,V.stabilizes.mp (hg.symm ▸ x.val.property)⟩,Subtype.ext (Subtype.ext hg)⟩
  let E := MulEquiv.ofBijective f hf
  have hc : Continuous E := (restrict_continuous V w).subtype_mk _
  letI := compact_decomp (V.transfer w)
  let e : decomp (V.transfer w) ≃ₜ* H :=
    ⟨E,hc,(Continuous.homeoOfEquivCompactToT2 (f:=E.toEquiv) hc).continuous_invFun⟩
  exact ⟨R.E,R.fieldE,R.num,R.alg,V,e,fun _ ↦ rfl⟩

end BUFM.PositiveBG.LocalRank
end

end


-- RedGBrauer
section



/-! # Uniform upper bound for second cohomology at a finite place -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 160000

open Reduction Primes PlaceRing PlaceRing.DirectArtin
open NormSymbol
open Primes.Catalogue

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p : ℕ} [Fact p.Prime]

theorem decomp_scalar (D : NormSymbol.Invariant (decomp w).subtype) (hD : Function.Injective D)
    (h : ∀ g : decomp w, PadicInt.toZModPow 1 (cyclotomic K p g.val) = 1) :
    ScalarBound (decomp w) p := by
  letI := top_group (K:=K)
  letI := compact_decomp w
  apply scalar_bound (l:=(decomp w).subtype) continuous_subtype_val Subtype.val_injective
    D hD
  intro g x
  have hf := on_roots (l:=(decomp w).subtype) (i:=(decomp w).subtype)
    (ε:=cyclotomic K p) (b:=1) (fun _ ↦ rfl) g x
  change valMu (PadicInt.toZModPow 1 (cyclotomic K p g.val) • x) = _ at hf
  rw [h g, one_smul] at hf
  exact hf

def Traces : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K},
    Above w v → ∃ D : NormSymbol.Invariant (decomp w).subtype, Function.Injective D

theorem decomp_bound (T : Traces.{u}) (hw : Above w v) {M : Type u}
    [AddCommGroup M] [Finite M] (A : Action (decomp w) M) (ha : IsLocallyConstant A)
    (hm : ∀ x : M, p • x = 0) : Small A := by
  letI := top_group (K:=K)
  let s := (Induction.red (cyclotomic K p) 1).toHomUnits.comp (decomp w).subtype
  have hc : Continuous (cyclotomic K p) :=
    Units.continuous_val.comp (Reduction.epsilon_continuous K)
  have hs : IsLocallyConstant s :=
    (Polar.units_constant _ (finite_levels hc 1)).comp_continuous continuous_subtype_val
  have hz : p.Coprime (Nat.card (ZMod (p^1))ˣ) := by
    rw [pow_one,Nat.card_units,Nat.card_zmod]
    exact (Nat.coprime_self_sub_right (Fact.out : p.Prime).pos).mpr (Nat.coprime_one_right _)
  refine sylow_bound s hs hz (fun H ho hH ↦ ?_) A ha hm
  obtain ⟨L,hL,hN,hA,V,e,he⟩ := open_decomp ho
  obtain ⟨v',hw'⟩ := V.transfer_above hw
  obtain ⟨D,hD⟩ := T hw'
  refine scalar_transport e (decomp_scalar D hD ?_)
  intro g
  have h : s (e g).val = 1 := hH (e g).property
  have heq : PadicInt.toZModPow 1 (cyclotomic K p (e g).val.val) = 1 :=
    congrArg Units.val h
  rw [he] at heq
  change PadicInt.toZModPow 1 (epsilon K p (V.emb g.val)).val = 1 at heq
  rwa [V.cyclotomic] at heq

end BUFM.PositiveBG.LocalRank
end

end


-- RedGOrders
section



/-! # A cubic bound on continuous crossed homomorphisms -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 160000

open Reduction Primes Primes.Catalogue Sites

def Cubic (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] [Finite M]
    (A : Action G M), IsLocallyConstant A → (∀ x : M, p • x = 0) →
      Finite (cocycles A) ∧ Nat.card (cocycles A) ≤ Nat.card M ^ 3

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

theorem cubic (T : Traces.{u}) (hw : Above w v)
    (E : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p)
    (hd : degree v ≤ 1) : Cubic (decomp w) := by
  intro p _ M _ _ A ha hm
  obtain ⟨hf,h₂'⟩ := decomp_bound T hw A ha hm
  letI := hf
  have hdeg : localDegree p v ≤ 1 := by
    unfold localDegree
    split
    · exact hd
    · exact Nat.zero_le _
  have he := (E p).nonarch.finite v w hw 1 one_pos M A ha (by simpa only [pow_one] using hm)
  rw [← two_order] at he
  have h : Nat.card (cocycles A) = Nat.card (HTwo A) * Nat.card M ^ localDegree p v * Nat.card M := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < h₀ A from Nat.card_pos)
    have ht : Nat.card (cocycles A) * h₀ A = h₁ A * Nat.card M :=
      count_invariants (A:=A) (C:=cocycles A) (by
        rintro _ ⟨x,rfl⟩
        exact coboundary ha x)
    rw [ht,he]
    ac_rfl
  have hc : 0 < Nat.card M := Nat.card_pos
  refine ⟨Nat.finite_of_card_ne_zero ?_,?_⟩
  · rw [h]
    exact (Nat.mul_pos (Nat.mul_pos Nat.card_pos (pow_pos hc _)) hc).ne'
  · rw [h]
    calc
      _ ≤ Nat.card M * Nat.card M ^ 1 * Nat.card M :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h₂' (Nat.pow_le_pow_right hc hdeg))
      _ = _ := by ring

end BUFM.PositiveBG.LocalRank
end

end


-- RedGFiniteDescent
section


/-! # Faithfully flat descent of finite generation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FullNagata
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open scoped TensorProduct
variable [Algebra A B] {M : Type u} [AddCommGroup M] [Module A M]

theorem finite_descent (B : Type u) [CommRing B] [Algebra A B] [FaithfullyFlat A B]
    [Module.Finite B (B ⊗[A] M)] : Module.Finite A M := by
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp
    (Module.Finite.fg_top (R:=B) (M:=B ⊗[A] M))
  obtain ⟨N,hN,h⟩ := TensorProduct.exists_finite_submodule_right_of_finite s hs
  have hv : LinearMap.range (N.subtype.baseChange B) = ⊤ := by
    apply top_unique
    rw [← he]
    exact Submodule.span_le.mpr h
  have hu := LinearMap.range_eq_top.mp hv
  exact Module.Finite.of_surjective N.subtype
    ((FaithfullyFlat.lTensor_surjective_iff_surjective A B _).mp hu)

end BUFM.Geometry.FullNagata
end


end


-- RedGIntegralDescent
section

/-! # Embedding the scalar extension of the integral closure -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FullNagata
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open scoped TensorProduct
open Arbitrary FiniteResidueNormalization TameGeometry.TensorCompletion
variable {E L : Type u} [Field E] [Field L]

variable [Algebra A B] [Algebra A E] [Algebra A L] [IsNoetherianRing B]
    [FaithfullyFlat A B] [Module.Finite A (integralClosure A L)]

theorem through_tensor (g : B →+* A) (hg : g.Finite) (t : E →+* L)
    (ht : ∀ z : integralClosure A E, t z.val ∈ integralClosure A L)
    (q : B ⊗[A] E →+* L) (hi : Function.Injective q)
    (hq : ∀ b, q (firstMap A B E b) = algebraMap A L (g b))
    (he : ∀ x, q (secondMap A B E x) = t x) :
    Module.Finite A (integralClosure A E) := by
  let C := integralClosure A E
  let D := integralClosure A L
  let a := Algebra.TensorProduct.map (AlgHom.id A B) C.val
  have ha : Function.Injective a :=
    Module.Flat.lTensor_preserves_injective_linearMap C.val.toLinearMap
      (show Function.Injective C.val.toLinearMap from fun _ _ h ↦ Subtype.ext h)
  let w := q.comp a.toRingHom
  have hw (b : B) : w (firstMap A B C b) = algebraMap A L (g b) := by
    change q (a (b ⊗ₜ[A] (1:C))) = _
    rw [show a (b ⊗ₜ[A] (1:C)) = firstMap A B E b by
      rw [Algebra.TensorProduct.map_tmul,map_one];rfl,hq]
  have hw' (x : C) : w (secondMap A B C x) = t x.val := by
    change q (a ((1:B) ⊗ₜ[A] x)) = _
    rw [show a ((1:B) ⊗ₜ[A] x) = secondMap A B E x.val by
      rw [Algebra.TensorProduct.map_tmul,map_one];rfl,he]
  have hm (x) : w x ∈ D := by
    refine RegularAscent.induction (ordinary (Λ:=A) (R:=B) (K:=C)) (C:=fun x ↦ w x ∈ D)
      ?_ ?_ ?_ x
    · change w 0 ∈ D
      rw [map_zero];exact D.zero_mem
    · intro b y
      rw [map_mul,hw,hw']
      exact D.mul_mem (D.algebraMap_mem (g b)) (ht y)
    intro x y hx hy
    rw [map_add]
    exact D.add_mem hx hy
  let φ : B ⊗[A] C →+* D := w.codRestrict D.toSubring hm
  have inj : Function.Injective φ := fun x y h ↦
    ha (hi (congrArg (fun d : D ↦ d.val) h))
  have hf : (φ.comp (algebraMap B (B ⊗[A] C))).Finite := by
    rw [show φ.comp (algebraMap B (B ⊗[A] C)) = (algebraMap A D).comp g from
      RingHom.ext (fun b ↦ Subtype.ext (hw b))]
    exact (finite_algebraMap_iff.mpr inferInstance).comp hg
  haveI : Module.Finite B (B ⊗[A] C) := finite_source φ inj hf
  exact finite_descent B

end BUFM.Geometry.FullNagata
end


end


-- RedGNagataStep
section

/-! # Inseparable descent of finite normalization over an arbitrary coefficient field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FullNagata
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open scoped TensorProduct
open Arbitrary FiniteResidueNormalization TameGeometry.TensorCompletion
variable {E L : Type u} [Field E] [Field L]

open MvPowerSeries
attribute [local instance] seriesDomain series_char seriesClosed
variable {τ : Type u} [Fintype τ]
    [Fact p.Prime] [CharP k p] [Algebra (MvPowerSeries τ k) K]
    [IsFractionRing (MvPowerSeries τ k) K] [Algebra K E] [FiniteDimensional K E]
    [Algebra (MvPowerSeries τ k) E] [IsScalarTower (MvPowerSeries τ k) K E]

theorem step [Algebra K L] [Algebra (MvPowerSeries τ k) L]
    [IsScalarTower (MvPowerSeries τ k) K L]
    [Module.Finite (MvPowerSeries τ k) (integralClosure (MvPowerSeries τ k) L)]
    (t : E →+* L) (he : ∀ x : K, t (algebraMap K E x) = algebraMap K L (x ^ p))
    (ht : ∀ z : integralClosure (MvPowerSeries τ k) E,
      t z.val ∈ integralClosure (MvPowerSeries τ k) L) :
    Module.Finite (MvPowerSeries τ k) (integralClosure (MvPowerSeries τ k) E) := by
  let A := MvPowerSeries τ k
  let a := algebraMap A K
  let v := Module.finBasis K E
  obtain ⟨H,u,g,hi,hg,hp,hind⟩ := factors (σ:=τ) (k:=k) v.linearIndependent t
    (algebraMap K L) he
  let B := MvPowerSeries τ H
  let f := MvPowerSeries.map τ u
  let b := (algebraMap K L).comp a
  letI := f.toAlgebra
  haveI := Series.Variables.noetherian (A:=k) (σ:=τ)
  haveI := Series.Variables.noetherian (A:=H) (σ:=τ)
  haveI : IsLocalHom (algebraMap A B) := map_local (f:=u)
  haveI : Module.Flat A B := (Approximation.flat ((approximation_field u).series (σ:=τ)))
  haveI : FaithfullyFlat A B := FaithfullyFlat.of_flat_of_isLocalHom
  have hf : Function.Injective f := map_injective u.injective
  have hr : Function.Injective (b.comp g) :=
    ((algebraMap K L).injective.comp (IsFractionRing.injective A K)).comp hi
  have hp' (z : B) : ∃ x, f x = z^p := by
    refine ⟨g z,hi ?_⟩
    exact (DFunLike.congr_fun hp (g z)).trans (map_pow g z p).symm
  have hc (x : A) : (b.comp g) (f x) =
      t (((algebraMap K E).comp (algebraMap A K)) x) := by
    rw [RingHom.comp_apply,show g (f x) = x ^ p from DFunLike.congr_fun hp x,
      RingHom.comp_apply,RingHom.comp_apply,he,map_pow]
  have h := ordinary (Λ:=A) (R:=B) (K:=E)
  rw [IsScalarTower.algebraMap_eq A K E] at h
  obtain ⟨q,⟨hq,hq'⟩,_⟩ := h.univ (b.comp g) t hc
  have hq'' := pure_injective (v:=v) h hf (Fact.out : p.Prime).pos hp' hr hind q hq hq'
  exact through_tensor g hg t ht q hq''
    (fun x ↦ (hq x).trans (IsScalarTower.algebraMap_apply A K L (g x)).symm) hq'

end BUFM.Geometry.FullNagata
end


end


-- RedMTensor
section




/-! # Coefficients after extension of scalars -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Algebra.TensorProduct Function
open scoped TensorProduct
variable {K E A B R T U : Type u} [Field K] [CommRing E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {ι κ : Type u} [Fintype κ]

variable (E)

def extend (f : R →ₐ[K] T) : R ⊗[K] E →ₐ[K] T ⊗[K] E :=
  Algebra.TensorProduct.map f (AlgHom.id K E)

@[simp] theorem extend_tmul (f : R →ₐ[K] T) (r : R) (e : E) :
    extend E f (r ⊗ₜ[K] e) = f r ⊗ₜ[K] e := rfl

@[simp] theorem extend_id : extend E (AlgHom.id K R) = AlgHom.id K (R ⊗[K] E) :=
  Algebra.TensorProduct.map_id

theorem extend_comp (f : T →ₐ[K] U) (g : R →ₐ[K] T) :
    extend E (f.comp g) = (extend E f).comp (extend E g) :=
  Algebra.TensorProduct.map_comp f g (AlgHom.id K E) (AlgHom.id K E)

variable {E} (b : Basis κ K E)

def coord (z : R ⊗[K] E) (k : κ) := (b.baseChange R).repr z k

@[simp] theorem coord_tensor (r : R) (e : E) (k : κ) :
    coord b (r ⊗ₜ[K] e) k = b.repr e k • r :=
  Basis.baseChange_repr_tmul _ _ _ _ _

@[simp] theorem coord_zero (k : κ) : coord b (0 : R ⊗[K] E) k = 0 := by
  simp [coord]

theorem coord_extend (f : R →ₐ[K] T) (z : R ⊗[K] E) (k : κ) :
    coord b (extend E f z) k = f (coord b z k) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => rw [extend_tmul,coord_tensor,coord_tensor,map_smul]
  | add x y hx hy =>
    simp only [coord,map_add,Finsupp.add_apply] at *
    rw [hx,hy]

theorem sum_coord (z : R ⊗[K] E) : ∑ k, coord b z k ⊗ₜ[K] b k = z := by
  simpa only [coord,Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,
    mul_one] using (b.baseChange R).sum_repr z

theorem coord_sum (y : κ → R) (k : κ) :
    coord b (∑ i, y i ⊗ₜ[K] b i) k = y k := by
  simp [coord,map_sum,Finsupp.finset_sum_apply,Basis.repr_self,Finsupp.single_apply,ite_smul]

theorem coord_ext (x y : R ⊗[K] E) (h : ∀ k, coord b x k = coord b y k) : x = y := by
  exact (b.baseChange R).repr.injective (Finsupp.ext h)

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMLift
section


/-! # Tensoring square-zero covers with a free algebra -/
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

open Module Algebra.TensorProduct Function
open scoped TensorProduct
variable {K E A B R T U : Type u} [Field K] [CommRing E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {ι κ : Type u} [Fintype κ]

variable (b : Basis κ K E) (f : R →ₐ[K] T)

include b in
theorem extend_surjective (h : Surjective f) : Surjective (extend E f) := by
  intro z
  choose y hy using fun k : κ ↦ h (coord b z k)
  refine ⟨∑ k, y k ⊗ₜ[K] b k, ?_⟩
  simp only [map_sum,extend_tmul,hy,sum_coord]

include b in
theorem extend_ker (h : RingHom.ker f.toRingHom ^ 2 = ⊥) :
    RingHom.ker (extend E f).toRingHom ^ 2 = ⊥ := by
  rw [sq] at *
  apply eq_bot_iff.mpr
  apply Ideal.mul_le.mpr
  intro r hr s hs
  have key {z : R ⊗[K] E} (hz : z ∈ RingHom.ker (extend E f).toRingHom) (k : κ) :
      coord b z k ∈ RingHom.ker f.toRingHom := by
    change extend E f z = 0 at hz
    change f (coord b z k) = 0
    rw [← coord_extend,hz,coord_zero]
  change r * s = 0
  rw [← sum_coord b r,← sum_coord b s, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hz := Ideal.mul_mem_mul (key hr i) (key hs j)
  rw [h,Ideal.mem_bot] at hz
  rw [Algebra.TensorProduct.tmul_mul_tmul,hz,TensorProduct.zero_tmul]

/-- Affine restriction of scalars specified by its action on points over test rings. -/
structure Weil (K E A B : Type u) [Field K] [CommRing E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] where
  origin : A →ₐ[K] B ⊗[K] E
  unique : ∀ (R : Type u) [CommRing R] [Algebra K R] (Q : A →ₐ[K] R ⊗[K] E),
    ∃! f : B →ₐ[K] R, (extend E f).comp origin = Q

namespace Weil
variable (W : Weil K E A B)

theorem inject (g f : B →ₐ[K] R)
    (h : (extend E g).comp W.origin = (extend E f).comp W.origin) : g = f :=
  (W.unique R _).unique h rfl

include b W in
theorem smooth [Algebra.Smooth K A] [Algebra.FiniteType K B] : Algebra.Smooth K B := by
  refine ⟨⟨?_⟩,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro R _ _ I hI f
  let π := Ideal.Quotient.mkₐ K I
  have hs := extend_surjective b π (Ideal.Quotient.mkₐ_surjective K I)
  have hn : IsNilpotent (RingHom.ker (extend E π).toRingHom) :=
    ⟨2,extend_ker b π (by simpa [π,Ideal.mk_ker] using hI)⟩
  let q := (extend E f).comp W.origin
  obtain ⟨g,hg,_⟩ := W.unique R
    (Algebra.FormallySmooth.liftOfSurjective q (extend E π) hs hn)
  refine ⟨g, W.inject (π.comp g) f ?_⟩
  rw [extend_comp,AlgHom.comp_assoc,hg,Algebra.FormallySmooth.comp_liftOfSurjective]

end Weil

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMRelations
section


/-! # Restricting generators and relations -/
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

open Module Algebra.TensorProduct Function
open scoped TensorProduct
variable {K E A B R T U : Type u} [Field K] [CommRing E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {ι κ : Type u} [Fintype κ]

open MvPolynomial

theorem onto_of_span (x : ι → A) (h : Algebra.adjoin K (Set.range x) = ⊤) :
    Surjective (aeval x : MvPolynomial ι K →ₐ[K] A) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact (AlgHom.range_eq_top _).mp h

theorem through (q : A →ₐ[K] B) (hq : Surjective q) (g : A →ₐ[K] R)
    (h : ∀ a, q a = 0 → g a = 0) : ∃ f : B →ₐ[K] R, f.comp q = g := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let u := Ideal.Quotient.liftₐ (RingHom.ker q.toRingHom) g h
  refine ⟨u.comp e.symm.toAlgHom, AlgHom.ext fun a ↦ ?_⟩
  have hx : e.symm (q a) = Ideal.Quotient.mk _ a := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (RingHom.kerLift_mk _ _).symm
  change u (e.symm (q a)) = g a
  rw [hx]
  rfl

theorem homs_agree (x : ι → A) (h : Algebra.adjoin K (Set.range x) = ⊤)
    (f g : A →ₐ[K] T) (e : ∀ i, f (x i) = g (x i)) : f = g := by
  have hh : f.comp (aeval x) = g.comp (aeval x) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X,e]
  refine AlgHom.ext fun a ↦ ?_
  obtain ⟨p,rfl⟩ := onto_of_span x h a
  exact DFunLike.congr_fun hh p

variable (b : Basis κ K E) (x : ι → A)

abbrev Poly (κ ι K : Type u) [Field K] := MvPolynomial (κ × ι) K

def formal : MvPolynomial ι K →ₐ[K] Poly κ ι K ⊗[K] E :=
  aeval (fun i ↦ ∑ k, X (k,i) ⊗ₜ[K] b k)

def equations : Ideal (Poly κ ι K) :=
  Ideal.span {r | ∃ (p : MvPolynomial ι K) (k : κ),
    aeval x p = 0 ∧ r = coord b (formal b p) k}

theorem relations (f : Poly κ ι K →ₐ[K] R) :
    equations b x ≤ RingHom.ker f.toRingHom ↔
      ∀ p : MvPolynomial ι K, aeval x p = 0 → extend E f (formal b p) = 0 := by
  rw [equations,Ideal.span_le]
  constructor
  · intro h p hp
    apply coord_ext b
    intro k
    rw [coord_extend,coord_zero]
    exact h ⟨p,k,hp,rfl⟩
  · rintro h _ ⟨p,k,hp,rfl⟩
    change f (coord b (formal b p) k) = 0
    rw [← coord_extend,h p hp,coord_zero]

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMPresentation
section


/-! # The universal affine Weil restriction -/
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

open Module Algebra.TensorProduct Function
open scoped TensorProduct
variable {K E A B R T U : Type u} [Field K] [CommRing E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {ι κ : Type u} [Fintype κ]

open MvPolynomial
variable (b : Basis κ K E) (x : ι → A)

theorem formal_point (P : A →ₐ[K] R ⊗[K] E) :
    ∃ f : Poly κ ι K →ₐ[K] R, (extend E f).comp (formal b) = P.comp (aeval x) := by
  let f : Poly κ ι K →ₐ[K] R := aeval (fun p ↦ coord b (P (x p.2)) p.1)
  refine ⟨f,?_⟩
  ext i
  simp only [AlgHom.comp_apply,formal,aeval_X,map_sum,extend_tmul,f,sum_coord]

theorem formal_injective (f g : Poly κ ι K →ₐ[K] R)
    (h : (extend E f).comp (formal b) = (extend E g).comp (formal b)) : f = g := by
  ext ⟨k,i⟩
  have t := DFunLike.congr_fun h (X i)
  simp only [AlgHom.comp_apply,formal,aeval_X,map_sum,extend_tmul] at t
  have e := congrArg (fun z ↦ coord b z k) t
  dsimp only at e
  rwa [coord_sum,coord_sum] at e

theorem make_weil (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    Nonempty (Weil K E A (Poly κ ι K ⧸ equations b x)) := by
  let I := equations b x
  let q := Ideal.Quotient.mkₐ K I
  have hk : I ≤ RingHom.ker q.toRingHom := by simp [q,Ideal.mk_ker]
  obtain ⟨u,hu⟩ := through (aeval x) (onto_of_span x hx)
    ((extend E q).comp (formal b)) ((relations b x q).mp hk)
  refine ⟨⟨u,?_⟩⟩
  intro R _ _ P
  have iff (f : (Poly κ ι K ⧸ I) →ₐ[K] R) :
      (extend E f).comp u = P ↔
        (extend E (f.comp q)).comp (formal b) = P.comp (aeval x) := by
    rw [extend_comp,AlgHom.comp_assoc,← hu,← AlgHom.comp_assoc]
    constructor
    · intro e; rw [e]
    intro h
    refine AlgHom.ext fun a ↦ ?_
    obtain ⟨p,rfl⟩ := onto_of_span x hx a
    exact DFunLike.congr_fun h p
  obtain ⟨g,hg⟩ := formal_point b x P
  have h : I ≤ RingHom.ker g.toRingHom := by
    rw [show I = equations b x from rfl,relations]
    intro p hp
    exact (DFunLike.congr_fun hg p).trans (by rw [AlgHom.comp_apply,hp,map_zero])
  let f := Ideal.Quotient.liftₐ I g h
  have hf : f.comp q = g := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨f,(iff f).mpr (by rw [hf]; exact hg),fun f' hf' ↦ ?_⟩
  have t : f'.comp q = f.comp q := formal_injective b _ _
    (((iff f').mp hf').trans (by rw [hf]; exact hg.symm))
  refine AlgHom.ext fun a ↦ ?_
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  exact DFunLike.congr_fun t p

include b in
theorem restriction [Algebra.Smooth K A] [Fintype ι]
    (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B), Algebra.Smooth K B ∧
      Nonempty (Weil K E A B) := by
  obtain ⟨W⟩ := make_weil b x hx
  exact ⟨_,inferInstance,inferInstance,Weil.smooth b W,⟨W⟩⟩

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMClosed
section



/-! # Rational detection in a finitely generated domain -/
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

open Module Function
open scoped TensorProduct
variable {F A B : Type u} [Field F] [IsAlgClosed F]
    [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

open MvPolynomial
theorem detected [Algebra.FiniteType F A] [IsDomain A] {x : A} (h : x ≠ 0) :
    ∃ p : A →ₐ[F] F, p x ≠ 0 := by
  obtain ⟨ι,fi,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType F A)
  obtain ⟨q,rfl⟩ := hf x
  let I := RingHom.ker f.toRingHom
  haveI : I.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hn : q ∉ vanishingIdeal (zeroLocus I) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact h
  rw [mem_vanishingIdeal_iff] at hn
  push_neg at hn
  obtain ⟨z,hz,hq⟩ := hn
  obtain ⟨p,hp⟩ := through f hf (aeval z) (fun a ha ↦ by
    exact hz a ha)
  refine ⟨p,?_⟩
  rw [← AlgHom.comp_apply,hp]
  exact hq

def specialize (B : Type u) [CommRing B] [Algebra F B] (p : A →ₐ[F] F) : A ⊗[F] B →ₐ[F] B :=
  Algebra.TensorProduct.productMap ((Algebra.ofId F B).comp p) (AlgHom.id F B)

theorem specialize_tmul (p : A →ₐ[F] F) (a : A) (b : B) :
    specialize B p (a ⊗ₜ[F] b) = p a • b := (Algebra.smul_def _ _).symm

theorem specialize_coeff {ι : Type u} (b : Basis ι F B) (p : A →ₐ[F] F)
    (z : A ⊗[F] B) (i : ι) :
    p ((b.baseChange A).repr z i) = b.repr (specialize B p z) i := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    simp only [Basis.baseChange_repr_tmul,map_smul,specialize_tmul,Finsupp.smul_apply,smul_eq_mul]
    rw [mul_comm]
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMSplitPair
section



/-! # Separating the factors of a split extension -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 115000
set_option synthInstance.maxHeartbeats 50000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F R T : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [CommRing R] [Algebra K R] [Algebra F R] [IsScalarTower K F R]
    [CommRing T] [Algebra K T] [Algebra F T] [IsScalarTower K F T]

def evaluate (j : E →ₐ[K] R) : R ⊗[K] E →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) j (fun _ _ ↦ Commute.all _ _)

@[simp] theorem evaluate_tmul (j : E →ₐ[K] R) (r : R) (e : E) :
    evaluate j (r ⊗ₜ[K] e) = r * j e := rfl

theorem eval_change (j : E →ₐ[K] R) (f : R →ₐ[K] T) (z : R ⊗[K] E) :
    evaluate (f.comp j) (extend E f z) = f (evaluate j z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp
  | add x y hx hy => simp only [map_add,hx,hy]

variable (j : E →ₐ[K] F) (R)
def branch (σ : E ≃ₐ[K] E) : R ⊗[K] E →ₐ[R] R :=
  evaluate ((IsScalarTower.toAlgHom K F R).comp (j.comp σ.toAlgHom))

@[simp] theorem branch_tmul (σ : E ≃ₐ[K] E) (r : R) (e : E) :
    branch R j σ (r ⊗ₜ[K] e) = r * algebraMap F R (j (σ e)) := rfl

theorem branch_pair (σ τ : E ≃ₐ[K] E) (h : τ ≠ σ) :
    ∃ z : R ⊗[K] E, branch R j σ z = 1 ∧ branch R j τ z = 0 := by
  obtain ⟨x,hx⟩ : ∃ x : E, σ x ≠ τ x := by
    by_contra! ha
    exact h (AlgEquiv.ext fun x ↦ (ha x).symm)
  let a : F := j (σ x) - j (τ x)
  have hn : a ≠ 0 := sub_ne_zero.mpr (j.injective.ne hx)
  refine ⟨algebraMap F R a⁻¹ • ((1 : R) ⊗ₜ[K] x - algebraMap F R (j (τ x)) ⊗ₜ[K] (1:E)), ?_, ?_⟩
  · simp only [map_smul,map_sub,branch_tmul,map_one,one_mul,mul_one,smul_eq_mul]
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ hn,map_one]
  · simp only [map_smul,map_sub,branch_tmul,map_one,one_mul,mul_one,smul_eq_mul,sub_self,mul_zero]


end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMDomain
section



/-! # Products preserve integrality over an algebraically closed field -/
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

open Module Function
open scoped TensorProduct
variable {F A B : Type u} [Field F] [IsAlgClosed F]
    [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

theorem witness_coefficient {z : A ⊗[F] B} (hz : z ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ p : A →ₐ[F] F, specialize B p z = 0 → p a = 0 := by
  let b := Module.Free.chooseBasis F B
  obtain ⟨i,hi⟩ : ∃ i, (b.baseChange A).repr z i ≠ 0 := by
    by_contra! e
    exact hz ((b.baseChange A).repr.injective (by rw [map_zero]; exact Finsupp.ext e))
  exact ⟨_, hi, fun p h ↦ by rw [specialize_coeff,h,map_zero,Finsupp.zero_apply]⟩

theorem tensor_domain [Algebra.FiniteType F A] [IsDomain A] [IsDomain B] :
    IsDomain (A ⊗[F] B) := by
  haveI : NoZeroDivisors (A ⊗[F] B) := by
    constructor
    intro z w h
    by_contra! hn
    obtain ⟨a,ha,ah⟩ := witness_coefficient hn.1
    obtain ⟨b,hb,bh⟩ := witness_coefficient hn.2
    obtain ⟨p,hp⟩ := detected (F:=F) (mul_ne_zero ha hb)
    apply hp
    rw [map_mul]
    have he := congrArg (specialize B p) h
    rw [map_mul,map_zero] at he
    exact (mul_eq_zero.mp he).elim (fun e ↦ mul_eq_zero.mpr (.inl (ah p e)))
      (fun e ↦ mul_eq_zero.mpr (.inr (bh p e)))
  exact NoZeroDivisors.to_isDomain _

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMPower
section


/-! # Universal property of tensor powers -/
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

open Module Algebra.TensorProduct Function
open scoped TensorProduct
variable {K E A B R T U : Type u} [Field K] [CommRing E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {ι κ : Type u} [Fintype κ]

structure Power (K A ι R : Type u) [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] where
  node : ι → A →ₐ[K] R
  covers : ∀ (T : Type u) [CommRing T] [Algebra K T] (q : ι → A →ₐ[K] T),
    ∃! f : R →ₐ[K] T, ∀ i, f.comp (node i) = q i

namespace Power

def empty (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    Power K A PEmpty.{u+1} K where
  node := fun i ↦ i.elim
  covers T _ _ q :=
    ⟨Algebra.ofId K T,fun i ↦ i.elim,fun f _ ↦ AlgHom.ext fun x ↦ f.commutes x⟩

def reindex (P : Power K A ι R) (e : ι ≃ κ) : Power K A κ R where
  node := fun k ↦ P.node (e.symm k)
  covers T _ _ q := by
    obtain ⟨f,hf,uf⟩ := P.covers T (fun i ↦ q (e i))
    refine ⟨f,fun k ↦ ?_,fun g h ↦ uf g (fun i ↦ ?_)⟩
    · rw [hf,e.apply_symm_apply]
    · simpa only [e.symm_apply_apply] using h (e i)

theorem tensor_ext (f g : A ⊗[K] B →ₐ[K] T)
    (h₁ : f.comp Algebra.TensorProduct.includeLeft = g.comp Algebra.TensorProduct.includeLeft)
    (h₂ : f.comp Algebra.TensorProduct.includeRight = g.comp Algebra.TensorProduct.includeRight) : f = g := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    have a : f (x ⊗ₜ[K] (1:B)) = g (x ⊗ₜ[K] (1:B)) := DFunLike.congr_fun h₁ x
    have b : f ((1:A) ⊗ₜ[K] y) = g ((1:A) ⊗ₜ[K] y) := DFunLike.congr_fun h₂ y
    have t : x ⊗ₜ[K] y = (x ⊗ₜ[K] (1:B)) * ((1:A) ⊗ₜ[K] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [t,map_mul,map_mul,a,b]

def step (P : Power K A ι R) : Power K A (Option ι) (A ⊗[K] R) where
  node
    | none => Algebra.TensorProduct.includeLeft
    | some i => Algebra.TensorProduct.includeRight.comp (P.node i)
  covers T _ _ q := by
    obtain ⟨g,hg,ug⟩ := P.covers T (fun i ↦ q (some i))
    let f := Algebra.TensorProduct.productMap (q none) g
    have left : f.comp Algebra.TensorProduct.includeLeft = q none := by
      refine AlgHom.ext fun x ↦ ?_
      change q none x * g 1 = q none x
      rw [map_one,mul_one]
    have right : f.comp Algebra.TensorProduct.includeRight = g := by
      refine AlgHom.ext fun x ↦ ?_
      change q none 1 * g x = g x
      rw [map_one,one_mul]
    refine ⟨f,?_,fun u hu ↦ tensor_ext u f ?_ ?_⟩
    · rintro (_|i)
      · exact left
      change f.comp (Algebra.TensorProduct.includeRight.comp (P.node i)) = _
      rw [← AlgHom.comp_assoc,right,hg]
    · exact (hu none).trans left.symm
    · exact (ug _ (fun i ↦ hu (some i))).trans right.symm

end Power

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMSplitOne
section


/-! # Isolating one factor -/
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

open Module Function
open scoped TensorProduct
variable {K E A B F R T : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [CommRing R] [Algebra K R] [Algebra F R] [IsScalarTower K F R]
    [CommRing T] [Algebra K T] [Algebra F T] [IsScalarTower K F T]

variable (R) (j : E →ₐ[K] F) [FiniteDimensional K E]

set_option maxHeartbeats 140000 in
theorem branch_one (σ : E ≃ₐ[K] E) :
    ∃ z : R ⊗[K] E, branch R j σ z = 1 ∧
      ∀ τ : E ≃ₐ[K] E, τ ≠ σ → branch R j τ z = 0 := by
  let D := {τ : E ≃ₐ[K] E // τ ≠ σ}
  have ht (τ : D) := branch_pair R j σ τ.val τ.property
  choose y hy hy' using ht
  refine ⟨∏ τ : D, y τ,?_,fun τ hτ ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun i _ ↦ hy i
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨τ,hτ⟩ : D)) (hy' ⟨τ,hτ⟩)

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMSplit
section


/-! # Galois splitting of a finite free algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 205000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F R T : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [CommRing R] [Algebra K R] [Algebra F R] [IsScalarTower K F R]
    [CommRing T] [Algebra K T] [Algebra F T] [IsScalarTower K F T]

variable (R) (j : E →ₐ[K] F) [FiniteDimensional K E] [IsGalois K E]

def branches : R ⊗[K] E →ₐ[R] ((E ≃ₐ[K] E) → R) :=
  Pi.algHom R _ (branch R j)

@[simp] theorem branches_apply (z : R ⊗[K] E) (σ : E ≃ₐ[K] E) :
    branches R j z σ = branch R j σ z := rfl

theorem branches_onto : Surjective (branches R j) := by
  intro u
  choose z hz hz' using branch_one R j
  refine ⟨∑ σ, u σ • z σ, funext fun τ ↦ ?_⟩
  rw [branches_apply,map_sum]
  rw [Finset.sum_eq_single τ]
  · rw [map_smul,hz,smul_eq_mul,mul_one]
  · intro σ _ h
    rw [map_smul,hz' σ τ (Ne.symm h),smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ τ)).elim

theorem branches_bijective : Bijective (branches R j) := by
  let b := (Module.finBasis K E).reindex
    (Fintype.equivFinOfCardEq (IsGalois.card_aut_eq_finrank K E)).symm
  let e := (b.baseChange R).equivFun
  exact ⟨OrzechProperty.injective_of_surjective_of_injective e.toLinearMap
    (branches R j).toLinearMap e.injective (branches_onto R j), branches_onto R j⟩

def branchEquiv : R ⊗[K] E ≃ₐ[R] ((E ≃ₐ[K] E) → R) :=
  AlgEquiv.ofBijective (branches R j) (branches_bijective R j)

variable {R}

theorem branch_extend (f : R →ₐ[F] T) (σ : E ≃ₐ[K] E) (z : R ⊗[K] E) :
    branch T j σ (extend E (f.restrictScalars K) z) = f (branch R j σ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp
  | add x y hx hy => simp only [map_add,hx,hy]

end BUFM.PositiveBG.Specialization.Approx
end

end
