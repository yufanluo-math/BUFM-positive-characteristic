import BUFM.OperatorSpaces
import Mathlib.RingTheory.AdicCompletion.Noetherian
import CoreBatch00113
import Mathlib.FieldTheory.Perfect
import BUFM.SingleKernel
import CoreBatch00110
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import BUFM.IntegralFlag
import Mathlib.RingTheory.Localization.Integral
import CoreBatch00111
import BUFM.ReverseChart
import Positive.GenericDual
import CoreBatch00101
import BUFM.ViewBelow
import BUFM.FiniteInertiaSupport
import BUFM.QuadraticBase
import BUFM.SubtagFine
import BUFM.RelativeAvoidance


-- Positive.FiniteFreeComplete
section



/-! # Precompleteness of finite free modules in coordinates -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem map_congruence {x y : M} (f : M →ₗ[R] N)
    (h : x ≡ y [SMOD (I • ⊤ : Submodule R M)]) :
    f x ≡ f y [SMOD (I • ⊤ : Submodule R N)] := by
  have he := h.map f
  rw [Submodule.map_smul''] at he
  exact he.mono (Submodule.smul_mono le_rfl le_top)

theorem product_prec [IsPrecomplete I R] (n : ℕ) : IsPrecomplete I (Fin n → R) := by
  constructor
  intro f h
  have hi (i : Fin n) : ∃ z : R, ∀ k, f k i ≡ z [SMOD (I ^ k • ⊤ : Ideal R)] := by
    apply IsPrecomplete.prec' (I:=I) (fun k ↦ f k i)
    intro k l hkl
    exact map_congruence (LinearMap.proj i : (Fin n → R) →ₗ[R] R) (h hkl)
  choose z hz using hi
  refine ⟨z,fun k ↦ SModEq.sub_mem.mpr ?_⟩
  rw [← Finset.univ_sum_single (f k - z)]
  apply Submodule.sum_mem
  intro i _
  have h₀ := hz i k
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] at h₀
  change (Pi.single i (f k i - z i) : Fin n → R) ∈ (I ^ k • ⊤ : Submodule R (Fin n → R))
  have hm := Submodule.smul_mem_smul h₀
    (show (Pi.single i 1 : Fin n → R) ∈ (⊤ : Submodule R (Fin n → R)) from Submodule.mem_top)
  rwa [← Pi.single_smul',smul_eq_mul,mul_one] at hm

end BUFM.Patch.CompleteAlgebra

end
end


-- Positive.FiniteModuleComplete
section


/-! # Lifting Cauchy differences along a surjection of modules -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem precomplete_of_surjective [IsPrecomplete I M] (q : M →ₗ[R] N)
    (hq : Function.Surjective q) : IsPrecomplete I N := by
  constructor
  intro f hf
  have hv (k : ℕ) : ∃ z : M, z ∈ (I ^ k • ⊤ : Submodule R M) ∧ q z = f (k+1) - f k := by
    change _ ∈ Submodule.map q (I ^ k • ⊤ : Submodule R M)
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hq]
    exact SModEq.sub_mem.mp (hf (Nat.le_succ k)).symm
  choose z hz he using hv
  obtain ⟨y,hy⟩ := hq (f 0)
  let g (n : ℕ) := y + ∑ k ∈ Finset.range n, z k
  have hg (k : ℕ) : g (k + 1) = g k + z k := by
    simp only [g,Finset.sum_range_succ,add_assoc]
  have ho (k : ℕ) : q (g k) = f k := by
    induction k with
    | zero => simp [g,hy]
    | succ k ih => rw [hg,map_add,ih,he,add_sub_cancel]
  have hc : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n e
    induction n, e using Nat.le_induction with
    | base => exact .refl _
    | succ n hn ih =>
      apply ih.trans
      apply SModEq.symm
      rw [SModEq.sub_mem,hg,add_sub_cancel_left]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hn) (hz n)
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I:=I) g hc
  exact ⟨q x,fun n ↦ by rw [← ho n]; exact map_congruence q (hx n)⟩

theorem finite_prec [IsPrecomplete I R] [Module.Finite R M] : IsPrecomplete I M := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=M)
  haveI := product_prec (I:=I) n
  exact precomplete_of_surjective (Fintype.linearCombination R v)
    (LinearMap.range_eq_top.mp ((Fintype.range_linearCombination R v).trans hv))

end BUFM.Patch.CompleteAlgebra

end
end


-- Positive.ChangeAdicIdeal
section


/-! # Passing from the base ideal to its extension and then to a cofinal ideal -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]


theorem extend_prec [IsPrecomplete I R] [Algebra R S] [Module.Finite R S] :
    IsPrecomplete (Ideal.map (algebraMap R S) I) S := by
  haveI := finite_prec (I:=I) (M:=S)
  constructor
  intro f hf
  have hs (x y : S) (n : ℕ) :
      x ≡ y [SMOD (I ^ n • ⊤ : Submodule R S)] ↔
      x ≡ y [SMOD (Ideal.map (algebraMap R S) I ^ n • ⊤ : Ideal S)] := by
    rw [SModEq.sub_mem,SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,
      Ideal.smul_top_eq_map,Ideal.map_pow]
    rfl
  obtain ⟨z,hz⟩ := IsPrecomplete.prec' (I:=I) f fun h ↦ (hs _ _ _).mpr (hf h)
  exact ⟨z,fun n ↦ (hs _ _ _).mp (hz n)⟩

theorem cofinal_prec [IsPrecomplete I R] {J : Ideal R} (hi : I ≤ J)
    {a : ℕ} (ha : J ^ a ≤ I) : IsPrecomplete J R := by
  constructor
  intro f hf
  let g (n : ℕ) := f ((a + 1) * n)
  have hg : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    intro m n e
    have hle : J ^ ((a+1)*m) ≤ I^m := by
      rw [pow_mul]
      exact Ideal.pow_right_mono (le_trans (Ideal.pow_le_pow_right (Nat.le_succ _)) ha) _
    exact (hf (Nat.mul_le_mul_left _ e)).mono (Submodule.smul_mono_left hle)
  obtain ⟨z,hz⟩ := IsPrecomplete.prec' (I:=I) g hg
  refine ⟨z,fun n ↦ ?_⟩
  have hne : n ≤ (a+1)*n := by rw [Nat.succ_mul]; exact Nat.le_add_left _ _
  exact (hf hne).trans ((hz n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono hi _)))

end BUFM.Patch.CompleteAlgebra

end
end


-- Positive.FinitePresentationLift
section



/-! # Lifting a presentation of a finite extension of the residue field -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]


theorem presentation [Finite E] [Finite F] {s : R →+* E} (hs : Function.Surjective s)
    (b : E →+* F) :
    ∃ f : R[X], f.Monic ∧ Irreducible (f.map s) ∧ (f.map s).Separable ∧
    ∃ q : AdjoinRoot f →+* F, Function.Surjective q ∧
      q.comp (AdjoinRoot.of f) = b.comp s ∧
      RingHom.ker q = Ideal.map (AdjoinRoot.of f) (RingHom.ker s) := by
  letI := b.toAlgebra
  haveI : Module.Finite E F := Module.Finite.of_finite
  let pb := Field.powerBasisOfFiniteOfSeparable E F
  have hl : minpoly E pb.gen ∈ lifts s :=
    (mem_lifts _).mpr (map_surjective s hs _)
  obtain ⟨f,hf,_,hm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic pb.isIntegral_gen)
  refine ⟨f,hm,?_,?_,primitive_quotient pb hs hf⟩
  · rw [hf]
    exact minpoly.irreducible pb.isIntegral_gen
  · rw [hf]
    exact Algebra.IsSeparable.isSeparable E pb.gen

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.FiniteFieldEtale
section


/-! # The Henselian lifting property for maps of finite fields -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

theorem transfer_lifting {S : Type u} [CommRing S] {i : R →+* S} {b : R →+* T}
    (h : LiftConstants i) (q : S →+* T) (hq : Function.Bijective q)
    (he : q.comp i = b) : LiftConstants b := by
  subst b
  intro A _ _ _ _ _ a w hw
  obtain ⟨z,hz,hz'⟩ := h a (w.comp q) (by rw [RingHom.comp_assoc,hw])
  let e := RingEquiv.ofBijective q hq
  refine ⟨z.comp e.symm.toRingHom,RingHom.ext (fun x ↦ ?_),RingHom.ext (fun x ↦ ?_)⟩
  · change z (e.symm (e (i x))) = a x
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hz x
  · change residue A (z (e.symm x)) = w x
    have ht := DFunLike.congr_fun hz' (e.symm x)
    change residue A (z (e.symm x)) = w (e (e.symm x)) at ht
    rwa [e.apply_symm_apply] at ht

theorem finite_fields [Finite E] [Finite F] (b : E →+* F) : LiftConstants b := by
  obtain ⟨f,hm,_,hp,q,hq,he,hk⟩ := presentation (s:=RingHom.id E) Function.surjective_id b
  rw [Polynomial.map_id] at hp
  have hh : LiftConstants (AdjoinRoot.of f) := lift_monic hm (fun _ ↦ hp.map)
  have hi : Function.Injective q := (RingHom.injective_iff_ker_eq_bot q).mpr (by
    rw [hk,(RingHom.injective_iff_ker_eq_bot (RingHom.id E)).mp Function.injective_id,Ideal.map_bot])
  intro A _ _ _ _ _ a w hw
  exact transfer_lifting (i:=AdjoinRoot.of f) (b:=b) hh q ⟨hi,hq⟩ he a w hw

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.UniqueEigenline
section



/-! # A matrix whose power has a single unipotent block -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}

theorem root_line {A : Matrix ι ι k} {a : k}
    (ha : A.charpoly.IsRoot a) :
    ∃ v, Module.End.HasEigenvector (Matrix.toLin' A) a v := by
  have he : (scalar ι a - A).det = 0 := by
    rw [Polynomial.IsRoot, Matrix.charpoly, eval_det, matPolyEquiv_charmatrix] at ha
    simpa using ha
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  refine ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,hv⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  rw [Matrix.toLin'_apply, ← h, scalar_apply]
  ext i
  rw [Matrix.mulVec_diagonal]
  rfl

open Module.End
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {f : Module.End k V} {x y : V} {a c : k}

theorem only_line (h : Long (f^m - 1)) (hx : f.HasEigenvector a x) :
    Submodule.span k {x} = LinearMap.ker (f^m - 1) := by
  have hs : ∀ z ∈ Submodule.span k {x}, (f^m - 1) z ∈ Submodule.span k {x} := by
    intro z hz
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul]
    apply Submodule.smul_mem
    rw [LinearMap.sub_apply,hx.pow_apply,Module.End.one_apply]
    exact (Submodule.span k {x}).sub_mem (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
      (Submodule.mem_span_singleton_self _)
  simpa only [finrank_span_singleton hx.2,pow_one] using h.unique _ hs

theorem only_root (h : Long (f^m - 1)) (hx : f.HasEigenvector a x) : a^m = 1 := by
  have he : x ∈ LinearMap.ker (f^m - 1) := (only_line h hx) ▸
    (show x ∈ Submodule.span k {x} from Submodule.mem_span_singleton_self _)
  rw [LinearMap.mem_ker,LinearMap.sub_apply,hx.pow_apply,Module.End.one_apply,sub_eq_zero] at he
  exact smul_left_injective k hx.2 (he.trans (one_smul k x).symm)

theorem only_eigenvalue (h : Long (f^m - 1)) (hx : f.HasEigenvector a x)
    (hy : f.HasEigenvector c y) : a = c := by
  have he : y ∈ Submodule.span k {x} := by
    rw [only_line h hx,← only_line h hy]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp he
  apply smul_left_injective k hy.2
  change a • y = c • y
  rw [← hy.apply_eq_smul,← hs,map_smul,hx.apply_eq_smul,smul_comm]

end BUFM.Dwork

end
end


-- Positive.PowerCharpoly
section



/-! # Removing the power in geometric monodromy at infinity -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


theorem unipotent_charpoly [IsAlgClosed k] [Nonempty ι] {M : Matrix ι ι k}
    (h : Long (Matrix.toLin' M ^ m - 1)) (hd : M.det = 1) (hc : m.Coprime (Fintype.card ι)) :
    M.charpoly = (1 : Matrix ι ι k).charpoly := by
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  have hr := Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits M.charpoly)
  rw [Polynomial.map_id] at hr
  have he : M.charpoly.roots = Multiset.replicate (Fintype.card ι) a := by
    rw [← M.charpoly_natDegree_eq_dim,hr]
    refine Multiset.eq_replicate_of_mem fun b hb ↦ ?_
    obtain ⟨y,hy⟩ := root_line (Polynomial.mem_roots M.charpoly_monic.ne_zero |>.mp hb)
    exact only_eigenvalue h hy hx
  rw [Matrix.det_eq_prod_roots_charpoly,he,Multiset.prod_replicate] at hd
  have ha' : a = 1 := orderOf_eq_one_iff.mp
    ((hc.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr (only_root h hx))).eq_one_of_dvd
      (orderOf_dvd_iff_pow_eq_one.mpr hd))
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic hr.symm,he,
    Multiset.map_replicate,Multiset.prod_replicate,ha',map_one,one_poly]

end BUFM.Dwork

end
end


-- Positive.IntegralCoordinates
section



/-! # A single integral model for a finite set of algebraic elements -/
noncomputable section
namespace BUFM.Reduction.FiniteDVR
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry Curves
variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
    {p : ℕ} {f : R →+* S}

theorem finite_map [Algebra R S] (h : Module.Finite R S) :
    (algebraMap R S).Finite := by
  have he : (algebraMap R S).toAlgebra = ‹Algebra R S› :=
    Algebra.algebra_ext _ _ (fun _ ↦ rfl)
  unfold RingHom.Finite
  rw [he]
  exact h

theorem integral_model [IsDomain R] [Algebra R L] [Algebra.IsAlgebraic R L]
    (T : Set L) (ht : T.Finite) :
    ∃ B : Subalgebra R L, (algebraMap R B).Finite ∧
      ∃ r : R, r ≠ 0 ∧ ∀ x ∈ T, algebraMap R L r * x ∈ B := by
  classical
  obtain ⟨r,hr,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples R ht.toFinset
  let Y := (fun x : L ↦ r • x) '' T
  have hf := ht.image (fun x ↦ r • x)
  have hi : ∀ y ∈ Y, IsIntegral R y := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x (ht.mem_toFinset.mpr hx)
  have hm := Algebra.finite_adjoin_of_finite_of_isIntegral hf hi
  refine ⟨Algebra.adjoin R Y,?_,r,hr,fun x hx ↦ ?_⟩
  · exact finite_map hm
  rw [← Algebra.smul_def]
  exact Algebra.subset_adjoin ⟨x,hx,rfl⟩

theorem contains [IsDomain S] [Algebra R L] (hi : Function.Injective (algebraMap R L))
    {B : Subalgebra R L} {T : Set L} {r : R}
    (hr : r ≠ 0) (ht : ∀ x ∈ T, algebraMap R L r * x ∈ B)
    (h : B →+* S) (j : FractionRing S →+* L)
    (hj : ∀ x : B, j (algebraMap S _ (h x)) = x.val) : T ⊆ Set.range j := by
  intro x hx
  let y := h ⟨algebraMap R L r * x,ht x hx⟩
  let z := h (algebraMap R B r)
  refine ⟨algebraMap S _ y / algebraMap S _ z,?_⟩
  rw [map_div₀]
  unfold y z
  rw [hj,hj]
  change algebraMap R L r * x / algebraMap R L r = x
  rw [mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hi).mpr hr)]

end BUFM.Reduction.FiniteDVR

end
end


-- Positive.ConjugateChart
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : RichDual (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)
variable {c : GK F} (ht : ∀ g, j (τ g) = c * j g * c⁻¹)

abbrev mate (c : GK F) (w : RootIdeal F) := w.comap (ringAt c⁻¹)

include ht in
omit [NumberField F] in
theorem mate_slice (hg : g ∈ localSlice j N w) :
    (τ g)⁻¹ ∈ localSlice j N (mate c w) := by
  apply (localSlice j N (mate c w)).inv_mem
  rw [localSlice,Subgroup.mem_comap,ht]
  refine ⟨?_,(inferInstance : N.toSubgroup.Normal).conj_mem _ hg.2 _⟩
  have hu : j g ∈ decomp w := hg.1
  simpa only [inv_inv] using decomp_conj hu c⁻¹

include ht in
omit [NumberField F] in
theorem mate_inert (hg : g ∈ inertSlice j w) :
    (τ g)⁻¹ ∈ inertSlice j (mate c w) := by
  apply (inertSlice j (mate c w)).inv_mem
  rw [inertSlice,Subgroup.mem_comap,ht]
  change InertiaAt (mate c w) _
  simpa only [inv_inv] using move_inertia (w := w) (s := c⁻¹) (l := mate c w)
    (g := j g) (fun _ ↦ Iff.rfl) hg

def DualAdapted (C : FlagSum.Chart (HalfAction.coarse (P.model T) H) U.D.D)
    (j : G →* GK F) (N : OpenNormalSubgroup (GK F)) (w : RootIdeal F) (τ : G ≃* G) :=
  ∀ g ∈ localSlice j N w, C.Fits (P.model T (τ g)⁻¹)ᵀ ∧ (g ∈ inertSlice j w →
    ∀ i, C.rewritten (P.model T (τ g)⁻¹)ᵀ i i = 1)

include hj hf hN hH L ht in
theorem second_chart (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (h : ∀ g : G, ∃ s ∈ inertSlice j (mate c w), epsilon F p (j s) = epsilon F p (j g)) :
    ∃ C, P.DualAdapted T (H := H) C j N w τ := by
  obtain ⟨B⟩ := P.coordinated T hj hf hN (moved_above hw c⁻¹) hx hH h
  have hp := P.orbit_positions T hf L hH
  have hu := P.stationary T hj hf hN (w := mate c w)
  refine ⟨B.reverse hp U.pos,fun _ hg ↦ ?_⟩
  have he := mate_slice ht hg
  exact ⟨B.reverse_fits hp U.pos hu he,
    fun hi ↦ B.reverse_unramified hp U.pos hu he (mate_inert ht hi)⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.FullCyclotomicInertia
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : RichDual (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)
variable {c : GK F} (ht : ∀ g, j (τ g) = c * j g * c⁻¹)


/-- The local input at the rational base: total ramification of the
p-power cyclotomic tower, including the prime two. -/
def FullInertia (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ x : Place F, (p : OK F) ∈ x.val → ∀ w, Above w x →
    ∀ a : ℤ_[p]ˣ, ∃ s ∈ inertia w, epsilon F p s = a

omit [NumberField F] in
theorem lifted_inertia (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)
    (hw : Above w x) (hx : (p : OK F) ∈ x.val) (g : G) :
    ∃ s ∈ inertSlice j w, epsilon F p (j s) = epsilon F p (j g) := by
  obtain ⟨s,hs,he⟩ := hI x hx w hw (epsilon F p (j g))
  have hm : s * (j g)⁻¹ ∈ (epsilon F p).ker :=
    MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have hu : s ∈ j.range := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      j.range.mul_mem (hc hm) (show j g ∈ j.range from ⟨g,rfl⟩)
  obtain ⟨y,rfl⟩ := hu
  exact ⟨y,hs,he⟩

include hj hf L hH ht hN in
theorem matching (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)
    (hw : Above w x) (hx : (p : OK F) ∈ x.val) :
    ∃ A B, P.LocallyAdapted T (H := H) A j N w ∧
      P.DualAdapted T (H := H) B j N w τ := by
  obtain ⟨A,ha⟩ := P.first_chart T hj hf hN L hH hw hx (lifted_inertia hI hc hw hx)
  obtain ⟨B,hb⟩ := P.second_chart T hj hf hN L hH ht hw hx
    (lifted_inertia hI hc (moved_above hw c⁻¹) hx)
  exact ⟨A,B,ha,hb⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.PairTrivial
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

variable {B : Type u} [Group B] (C : SignedSource B τ)

open Transversal
variable {g : G} {x : B}

omit [H.Normal] [Finite (ResidueField R)] [IsDiscreteValuationRing R] in
omit [IsDomain R] in
theorem left_one {S : Type u} [CommRing S] (f : R →+* S)
    (h : coeff f (matrix O M τ η) g = 1) : coeff f M g = 1 := by
  have h' := h.trans (map_one (coeff f (matrix O M τ η))).symm
  rw [← map_one (coeff f M)]
  exact congrArg (fun Y ↦ Y.submatrix left left) h'

theorem trivial_tag (hx : C.sign x = 1) (he : η (C.part x) = 1)
    (hm : reductionOf M (C.part x) = 1) : (lattice L E C x).tag = 1 := by
  rw [shared_tag,tag_of,hx]
  exact Prod.ext (Subtype.ext (Prod.ext (L.special.identity hm) he)) rfl

theorem trivial_level {n : ℕ} (hn : 1 ≤ n) (hx : C.sign x = 1) (he : η (C.part x) = 1)
    (hm : coeff (truncate R n) (matrix O M τ η) (C.part x) = 1) :
    level L E C n x = 1 := by
  apply Point.ext
  · apply trivial_tag L E C hx he
    rw [← map_one (reductionOf M)]
    have hu := (left_one (truncate R n) hm).trans (map_one (coeff (truncate R n) M)).symm
    ext i j
    have hp := congrArg (fun Y ↦ Y i j) hu
    exact Ideal.Quotient.eq.mpr ((show maximalIdeal R ^ n ≤ maximalIdeal R from
      (Ideal.pow_le_pow_right hn).trans_eq (pow_one _)) (Ideal.Quotient.eq.mp hp))
  apply Units.ext
  change (truncate R n).mapMatrix ((lattice L E C x).mat.val) = 1
  rw [lattice_at L E C hx]
  exact hm

theorem trivial_pair (hx : C.sign x = 1) (he : η (C.part x) = 1)
    (hm : M (C.part x) = 1) (ht : M (τ (C.part x)) = 1) :
    lattice L E C x = 1 := by
  apply Point.ext
  · apply trivial_tag L E C hx he
    change (residue R).mapMatrix (M (C.part x)) = 1
    rw [hm,map_one]
  have hu : M ((τ (C.part x))⁻¹) = 1 := by
    have h := map_mul M (τ (C.part x)) (τ (C.part x))⁻¹
    rwa [mul_inv_cancel,map_one,ht,one_mul,eq_comm] at h
  apply Units.ext
  rw [lattice_at L E C hx]
  change PairedModel.blocks O (M (C.part x)) ((η (C.part x)).val • (M ((τ (C.part x))⁻¹))ᵀ) = 1
  rw [hm,hu,he,Units.val_one,one_smul,transpose_one,PairedModel.blocks,fromBlocks_one,fromBlocks_one]

end Whole
end BUFM.Reduction

end
end


-- Positive.LocalPair
section




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)

include D in
omit [NumberField A] [NumberField F] in
theorem local_level (hk : 1 ≤ k) (hs : σ g = 1) (hg : W.emb g ∈ N.toSubgroup) :
    Whole.level L E Z.source k g = 1 := by
  have hn : j (Z.part g) ∈ N.toSubgroup := (Z.pos hs).symm ▸ hg
  exact Whole.trivial_level L E Z.source hk hs (D.scalar _ hn) (D.matrix _ hn)

include D in
theorem local_away (hf : ∀ d, j (e d) = V.emb d) (hx : (p : OK A) ∉ x.val)
    (hl : Above l x) (hi : InertiaAt l g) (hs : σ g = 1)
    (hg : W.emb g ∈ N.toSubgroup) :
    Whole.lattice L E Z.source g = 1 := by
  have hn : j (Z.part g) ∈ N.toSubgroup := by rwa [Z.pos hs]
  have hv := W.above_below hl
  have hy : (p : OK F) ∉ (below F x).val := mt (FieldView.residue_below x p).mp hx
  have ht : InertiaAt (W.pullPrime l) (j (Z.part g)) := by
    rw [Z.pos hs]
    exact W.inert_down hi
  refine Whole.trivial_pair L E Z.source hs (D.scalar _ hn)
    (P.model_away T Z.faithful hf D.encloses hv hy hn ht) ?_
  apply P.model_away T Z.faithful hf D.encloses (moved_above hv (W.emb c)⁻¹) hy
  · change j (τ (Z.part g)) ∈ N.toSubgroup
    rw [Z.conj]
    exact (inferInstance : N.toSubgroup.Normal).conj_mem _ hn _
  change InertiaAt _ (j (τ (Z.part g)))
  rw [Z.conj]
  simpa only [inv_inv] using
    (move_inertia (l := (W.pullPrime l).comap (ringAt (W.emb c)⁻¹))
      (s := (W.emb c)⁻¹) (fun _ ↦ Iff.rfl) ht)

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.LocalSupport
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

/-- Finite conditions on the base field, specified before any further extension. -/
structure BadPlaces (N : OpenNormalSubgroup (GK F)) (p : ℕ) (S₀ : Set (Place F)) : Prop where
  finite : S₀.Finite
  prime : ContainsP S₀ p
  inertia : ∀ v ∉ S₀, ∀ w, Above w v → ∀ g, InertiaAt w g → g ∈ N.toSubgroup

theorem bad_places (N : OpenNormalSubgroup (GK F)) (p : ℕ) [Fact p.Prime] :
    ∃ S₀, BadPlaces N p S₀ := by
  obtain ⟨Y,hy,h⟩ := InertialSupport.support N
  exact ⟨Y ∪ atPrime F p,hy.union (atPrime_finite F p),fun _ hx ↦ Or.inr hx,
    fun v hv ↦ h v (fun h' ↦ hv (Or.inl h'))⟩

/-- Splitting and congruence conditions on the final totally real field. -/
structure LocalChoice (W : FieldView F A) (σ : GK A →* ℤˣ)
    (N : OpenNormalSubgroup (GK F)) (S₀ : Set (Place F)) (S : Set (Place A)) : Prop where
  includes : ∀ y, below F y ∈ S₀ → y ∈ S
  unramified : ∀ y, ∀ l, Above l y → ∀ g, InertiaAt l g → σ g = 1
  split : ∀ y ∈ S, ∀ l, Above l y → ∀ g ∈ decomp l, σ g = 1 ∧ W.emb g ∈ N.toSubgroup

omit [Fact p.Prime] in
theorem LocalChoice.contains (b : BadPlaces N p S₀) (h : LocalChoice W σ N S₀ S) :
    ContainsP S p := fun y hy ↦ h.includes _ (b.prime _ ((FieldView.residue_below y p).mpr hy))

include D in
theorem LocalChoice.clear (b : BadPlaces N p S₀) (h : LocalChoice W σ N S₀ S)
    (hf : ∀ d, j (e d) = V.emb d) (hx : (p : OK A) ∉ x.val) :
    Primes.Unramified (Whole.lattice L E Z.source) x := by
  intro l hl g hg
  refine P.local_away T L E Z D hf hx hl hg (h.unramified x l hl g hg) ?_
  by_cases hx' : x ∈ S
  · exact (h.split _ hx' l hl g (inertia_le l hg)).2
  exact b.inertia _ (mt (h.includes _) hx') _ (W.above_below hl) _ (W.inert_down hg)

include D in
omit [NumberField A] in
theorem LocalChoice.trivial (h : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
    (i : T₀) (g : X.oldGroup i) : Whole.level L E Z.source k g.val = 1 := by
  obtain ⟨a,b⟩ := h.split _ (X.primes i).property _ (X.above i) _ g.property
  exact P.local_level T L E Z D hk a b

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.CMPreparation
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)

theorem admissible (hH : H = (epsilon F p).ker.comap j)
    (hd : (W.tower V').subfield.fieldRange ⊓ D.avoid = ⊥) :
    Whole.meets L E B.split D :=
  Whole.meets_of_disjoint L E B.split D (β := V'.emb) hH
    (fun y ↦ ⟨B.positive y,W.tower_emb V' y⟩) hd

omit [NumberField F] [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))] in
theorem continuous_lattice [TopologicalSpace G] [IsTopologicalGroup G]
    (hj : Topology.IsEmbedding j) (he : IsOpenMap e) (hη : IsLocallyConstant η) :
    AdicPoints (Whole.lattice L E B.source) := by
  haveI := top_group (K := A)
  haveI := top_group (K := F)
  exact Whole.lattice_adic L E B.source (P.model_lc T he) hη
    (B.split.continuous_conj hj) (B.continuous hj) (FieldView.quadratic_lc B.degree)

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.RelativePoint
section




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)

abbrev Retains (_B : CMStep j τ W V' X) (D : Whole.Lock p j (P.model T) H τ η O) :=
  KeptOn p j (coeff (truncate U.D.D D.n) (PairedModel.matrix O (P.model T) τ η)) (W.tower V')

theorem admissible_kernel (hH : H = (epsilon F p).ker.comap j)
    (hd : P.Retains T B D) : Whole.meets L E B.split D := by
  intro g hg
  obtain ⟨y,z,hz,hu,hχ⟩ := hd g (by rw [hH] at hg;exact hg)
  obtain ⟨hs,hb⟩ := B.value y
  have he : B.source.part (V'.emb y) = z := B.faithful (hb.trans hz.symm)
  have hn : B.source.part (V'.emb y) ∈ H := by
    rw [hH,Subgroup.mem_comap,MonoidHom.mem_ker,hb,FieldView.cyclotomic,hχ]
  refine ⟨V'.emb y,?_,hs,?_⟩
  · change (epsilon A p (V'.emb y),(Whole.reduced L E B.source (V'.emb y)).tag) = (1,1)
    rw [V'.cyclotomic,hχ,Whole.tag_of,hs,MonoidHom.mem_ker.mp (Whole.label_kernel L E.kernel hn)]
    rfl
  change (truncate U.D.D D.n).mapMatrix
    (PairedModel.matrix O (P.model T) τ η (B.source.part (V'.emb y))) = _
  rw [he]
  exact hu

theorem kept_point [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton O]
    (hj : Topology.IsEmbedding j) (he : IsOpenMap e) (hη : IsLocallyConstant η)
    (hf : ∀ d, j (e d) = V.emb d)
    (hH : H = (epsilon F p).ker.comap j)
    (_hd : P.Retains T B D)
    (hm : Small P T j O τ η D.n N) (hb : BadPlaces N p S₀)
    (hu : LocalChoice W B.sign N S₀ S)
    (h₂ : p = 2 → ∃ z : K, IsPrimitiveRoot z (p^2)) :
    Ground X p (Subtags.actual (Whole.reduced L E B.source)) := by
  apply Subtags.actual_ground
  refine Whole.point L E B.split D hH
    (P.continuous_lattice T L E B hj he hη) ?_ ?_ B.arch_sign ?_
  · exact fun v hv ↦ LocalChoice.clear P T L E B.split hm hb hu hf
      (fun hp ↦ hv (hu.contains hb _ hp))
  · exact LocalChoice.trivial P T L E B.split hm hu D.pos
  intro hp
  exact V'.on_positive B.degree (h₂ hp)

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.BeforeCM
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance

variable [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    {M₀ : Type u} [Field M₀] [NumberField M₀] [Algebra F M₀] {J₀ : FieldView F M₀}

/-- The two finite controls are chosen before selecting any extension:
an open normal subgroup Whole.over the original base for the local conditions,
and a finite Galois extension Whole.over the base of avoidance. -/
structure Prior (j : G →* GK F) (J₀ : FieldView F M₀)
    (D : Whole.Lock p j (P.model T) H τ η O) where
  N : OpenNormalSubgroup (GK F)
  small : Small P T j O τ η D.n N
  bad : Set (Place F)
  places : BadPlaces N p bad
  avoid : AlgebraicField M₀
  finite : FiniteDimensional M₀ avoid
  normal : IsGalois M₀ avoid
  kept : ∀ (K : Type u) [Field K] [NumberField K] [Algebra F K] [Algebra M₀ K]
    (Y : FieldView F K) (V : FieldView M₀ K), V.subfield.fieldRange ⊓ avoid = ⊥ →
      (∀ y, J₀.emb (V.emb y) = Y.emb y) →
      KeptOn p j (coeff (truncate U.D.D D.n) (PairedModel.matrix O (P.model T) τ η)) Y

include L E in
theorem before [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton O]
    (hj : Topology.IsOpenEmbedding j) (he : IsOpenMap e)
    (hτ : Continuous τ) (hη : IsLocallyConstant η)
    (hi : J₀.emb.range ≤ j.range) (hc : (epsilon F p).ker ≤ J₀.emb.range) :
    ∃ D : Whole.Lock p j (P.model T) H τ η O, Nonempty (Prior P T j J₀ D) := by
  obtain ⟨D⟩ := Whole.lock L E p hj.isOpenMap (P.model_lc T he) hη hτ
  obtain ⟨N,hn⟩ := P.small T O hj he hτ hη D.n
  obtain ⟨Y,hy⟩ := bad_places N p
  have hf := truncated_lc O D.n (P.model_lc T he D.n) hη hτ
  obtain ⟨A,ha,hg,hk⟩ := relative p hj.toIsEmbedding hf hi hc
  exact ⟨D,⟨⟨N,hn,Y,hy,A,ha,hg,hk⟩⟩⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end
