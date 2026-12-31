import CoreBatch10381
import CoreBatch10315
import CoreBatch10377
import CoreBatch10376
import CoreBatch10334
import CoreBatch10362


-- Positive.ExtendingTheNormalizedFiltrationToAllIntegralDegrees
section



/-! # The full integer filtration after the normalizing Tate twist -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

open BUFM.PositiveBG.AtCoefficient

theorem degreeZero (H : Filtration F n) : H.D 0 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [H.dim,finrank_pi,Fintype.card_fin,Nat.sub_zero]

theorem allIntegers (H : Filtration F n) (W : RawFiltration F n) (k : ℤ)
    (h : ∀ j : ℕ, H.D j = W.D (j-k)) (j : ℤ) :
    H.D j.toNat = W.D (j-k) := by
  by_cases hj : 0 ≤ j
  · simpa only [Int.toNat_of_nonneg hj] using h j.toNat
  · rw [Int.toNat_of_nonpos (by omega),degreeZero]
    exact le_antisymm (by
      rw [← degreeZero H,h]
      exact W.decreasing (by omega)) le_top

theorem integralRank (H : Filtration F n) (W : RawFiltration F n) (k : ℤ)
    (h : ∀ j : ℕ, H.D j = W.D (j-k)) (j : ℤ) :
    finrank F (W.D (j-k)) = n-j.toNat := by
  rw [← allIntegers H W k h,H.dim]

end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AmbientWeakAdmissibilityByTheSubrepresentationComparison
section


/-! # Ambient weak admissibility follows from the comparison on rational subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F} {Z : RationalPeriods ℚ_[p] G}

theorem ambient (h : Y.realizes Z r) : P.weakAt p ⊤ := by
  letI := Y.base
  obtain ⟨ι₀,s,_,⟨d⟩⟩ := h
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
  obtain ⟨C,hw,hC⟩ := d.subrepresentation ⊤ (fun _ _ _ ↦ Submodule.mem_top)
  have ht : C = ⊤ := by
    refine top_unique fun x _ ↦ (hC.left x).mp ?_
    rw [Submodule.baseChange_top]
    exact Submodule.mem_top
  rwa [ht] at hw

end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheUniqueCompleteNormalizationOfAnIntegralFiltration
section


/-! # The unique normalized filtration prescribed by ranks in all integral degrees -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

open BUFM.PositiveBG.AtCoefficient

def consecutive (W : S → RawFiltration F n) (k : ℤ) : Prop :=
  ∀ s (j : ℤ), finrank F ((W s).D (j-k)) = n-j.toNat

def normalized (W : S → RawFiltration F n) (k : ℤ) (h : consecutive W k) :
    S → Filtration F n :=
  fun s ↦ (W s).shifted k fun j ↦ by simpa only [Int.toNat_natCast] using h s j

theorem normalized_all (W : S → RawFiltration F n) (k : ℤ) (h : consecutive W k)
    (s : S) (j : ℤ) :
    (normalized W k h s).D j.toNat = (W s).D (j-k) :=
  allIntegers _ _ _ (fun _ ↦ rfl) _

theorem unique (W : S → RawFiltration F n) (k : ℤ)
    (h : ∀ s (j : ℕ), (B s).D j = (W s).D (j-k)) :
    ∃ h₀ : consecutive W k, B = normalized W k h₀ := by
  refine ⟨fun s ↦ integralRank _ _ _ (h s), ?_⟩
  funext s
  have ext : ∀ T U : Filtration F n, T.D = U.D → T = U := by
    rintro ⟨d,h₁,h₂⟩ ⟨e,h₃,h₄⟩ he
    cases show d = e from he
    rfl
  exact ext _ _ (funext (h s))

end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheFermatComparisonOnASingleUnramifiedEmbedding
section



/-! # Fermat comparison using a single embedding and its residue operator -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
def residueAtFermat (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ (C : Period B X.ν) (Y : Weil.Splitting.CrystalInput.SingleComponent C a), X.q = p ^ C.f ∧ C.weakAt p ⊤ ∧
      Nonempty (Y.assembled.RationalCrystal Z
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V)))

theorem residueAtFermat.rational {Z : Crystalline.RationalPeriods ℚ_[p] G} {X : CommonFibre p e E} (h : X.residueAtFermat Z u r ε) :
    X.rationalAtFermat Z u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  obtain ⟨C,Y,hq,hw,hz⟩ := h c l P F V hV d k a ha B hB
  exact ⟨C,Y.compatible,Y.assembled,hq,hw,hz⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheFermatComparisonOverFiniteCoefficientFields
section



/-! # The Fermat comparison using only finite coefficient fields and the rational period ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

def fieldAtFermat (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ (C : Period B X.ν) (Y : Weil.Splitting.CrystalInput.ResidueData p C a), X.q = p ^ C.f ∧ C.weakAt p ⊤ ∧
      Y.realizes Z
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V))

theorem fieldAtFermat.residue {Z : Crystalline.RationalPeriods ℚ_[p] G} {X : CommonFibre p e E} (h : X.fieldAtFermat Z u r ε) :
    X.residueAtFermat Z u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  obtain ⟨C,Y,hq,hw,hz⟩ := h c l P F V hV d k a ha B hB
  exact ⟨C,Y.asSingle,hq,hw,Y.crystal hz⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.FermatComparisonForTheNormalizedIntegralGrading
section



/-! # The full integral grading determines the normalization at the Fermat point -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

def integerAtFermat (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
    let W := fun x ↦ Graded.filtration (X.lift x) (X.hodge x).w F.U d
    ∀ h : consecutive W k,
    ∃ (C : Period (normalized W k h) X.ν) (Y : Weil.Splitting.CrystalInput.ResidueData p C a), X.q = p ^ C.f ∧
      Y.realizes Z
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V))

theorem integerAtFermat.fields {Z : Crystalline.RationalPeriods ℚ_[p] G} {X : CommonFibre p e E} (h : X.integerAtFermat Z u r ε) :
    X.fieldAtFermat Z u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  let R := fun x ↦ Graded.filtration (X.lift x) (X.hodge x).w F.U d
  obtain ⟨hd,rfl⟩ := CrystalInput.unique R k hB
  obtain ⟨C,Y,hq,hz⟩ := h c l P F V hV d k a ha hd
  exact ⟨C,Y,hq,Y.ambient hz,hz⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ClearingThePivotInASaturatedSubmodule
section


/-! # Integral elimination and the condition on invariant quotients -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
variable {L : Type v} {F I V G : Type u} [Field L] [CommRing F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]
def saturated {V : Type w} [AddCommGroup V] [Module F V]
    (D : Submodule F V) : Prop :=
  ∀ (r : F), r ≠ 0 → ∀ x : V, r • x ∈ D → x ∈ D

def ratios (σ : G → F ≃ₐ[L] F) : Prop :=
  ∀ (a b : F), b ≠ 0 → (∀ g, σ g a * b = σ g b * a) →
    ∃ x : L, a = b * algebraMap L F x


def supported (t : Finset I) (x : I → F) : Prop := ∀ i, i ∉ t → x i = 0

omit [Fintype I] in
theorem down {t : Finset I} {x : I → F} (h : supported t x) (i : I) (hi : x i = 0) :
    supported (t.erase i) x := by
  intro j hj
  by_cases hji : j = i
  · exact hji ▸ hi
  · exact h j fun ht ↦ hj (Finset.mem_erase.mpr ⟨hji,ht⟩)

omit [Fintype I] in
theorem cross {t : Finset I} {x y : I → F} (h : supported t x) (g : supported t y)
    (i : I) : supported (t.erase i) (y i • x - x i • y) := by
  apply down
  · intro j hj
    simp only [Pi.sub_apply,Pi.smul_apply,h j hj,g j hj,smul_zero,sub_zero]
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,sub_self]

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.DescentByEliminationWithoutInvertingAnyNonunit
section


/-! # Descent using saturation and cross multiplication -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
variable {L : Type v} {F I V G : Type u} [Field L] [CommRing F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

variable {D U : Submodule F (I → F)} {σ : G → F ≃ₐ[L] F}

omit [Fintype I] in
theorem lower (r : ratios σ)
    (h : ∀ (g : G) (x : I → F), x ∈ D → σ g ∘ x ∈ D)
    (hs : saturated D) (hu : saturated U)
    (u : ∀ a : I → L, (algebraMap L F ∘ a) ∈ D → (algebraMap L F ∘ a) ∈ U)
    (t : Finset I) : ∀ x ∈ D, supported t x → x ∈ U := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro x hx ht
    by_cases eq : x = 0
    · exact eq.symm ▸ U.zero_mem
    by_cases s : ∃ y ∈ D, supported t y ∧ y ≠ 0 ∧ ∃ i ∈ t, y i = 0
    · obtain ⟨y,hy,gy,ne,i,hi,yi⟩ := s
      have uy := ih _ (Finset.erase_ssubset hi) y hy (down gy i yi)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      have hj' : j ∈ t := Classical.byContradiction fun he ↦ hj (gy j he)
      have e := ih _ (Finset.erase_ssubset hj') _ (D.sub_mem (D.smul_mem (y j) hx)
        (D.smul_mem (x j) hy)) (cross ht gy j)
      exact hu (y j) hj x ((U.sub_mem_iff_left (U.smul_mem _ uy)).mp e)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    change x i ≠ 0 at hi
    have it : i ∈ t := Classical.byContradiction fun he ↦ hi (ht i he)
    have pair (j : I) (g : G) : σ g (x j) * x i = σ g (x i) * x j := by
      have e : x i • (σ g ∘ x) - σ g (x i) • x = 0 := by
        by_contra ne
        apply s
        refine ⟨_,D.sub_mem (D.smul_mem _ (h g x hx)) (D.smul_mem _ hx),?_,ne,i,it,?_⟩
        · intro k hk
          simp only [Pi.sub_apply,Pi.smul_apply,Function.comp_apply,ht k hk,map_zero,smul_zero,sub_zero]
        · simp only [Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_comm,sub_self]
      rw [mul_comm]
      exact sub_eq_zero.mp (congrFun e j)
    choose a ha using fun j ↦ r (x j) (x i) hi (pair j)
    have e : x = x i • (algebraMap L F ∘ a) := funext ha
    have ha' := hs _ hi _ (show x i • (algebraMap L F ∘ a) ∈ D by rw [← e]; exact hx)
    exact e.symm ▸ U.smul_mem (x i) (u a ha')

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.ContinuousAdicEmbeddings
section





/-! # Continuity of each algebraic embedding at the coefficient place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


variable [TopologicalSpace C] (A : AdicField (algebraMap ℤ_[p] C)) (hA : RayAvatar.SmallBalls A)
    (v : PointAt L p) (s : LocalEmb v C)

include A hA in
theorem ring_cts : Continuous (onO v s) := by
  have hd : AdicMap (V:=OrdinaryGrading.integral v) (evalLocal v s) :=
    RayAvatar.continuous_extension A hA (OrdinaryGrading.scalar v)
      (RingHom.ext (on_scalars v s))
  rw [continuous_def]
  intro U hu
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n,hn⟩ := hd U hu x hx
  refine ⟨_,?_,(eval_lc (I:=v.v.val) (n:=n)).isOpen_fiber (PlaceRing.eval v.v.val n x),rfl⟩
  intro y hy
  apply hn
  rw [truncate,Ideal.Quotient.eq,← eval_kernel v.v,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact hy

include A hA in
theorem local_cts [IsTopologicalRing C] : Continuous (localMap v s) := by
  have he : IsOpenEmbedding (Subtype.val : integers v.v → fieldAt v.v) :=
    (Valued.valuationSubring_isOpen (fieldAt v.v)).isOpenEmbedding_subtypeVal
  apply continuous_of_continuousAt_zero (localMap v s)
  apply (he.continuousAt_iff (x:=(0 : integers v.v)) (g:=localMap v s)).mp
  have h : localMap v s ∘ Subtype.val = onO v s ∘ (FiniteUnits.equiv v.v).symm :=
    funext fun x ↦ congrArg (evalLocal v s) (toLocal_int v x)
  rw [h]
  exact ((ring_cts A hA v s).comp (symm_continuous v.v)).continuousAt

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContinuousIdeleEvaluation
section


/-! # Continuous evaluation of the components of a finite idele -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


variable [TopologicalSpace C] [IsTopologicalRing C] [IsAlgClosed C]
    [Algebra.IsAlgebraic ℤ_[p] C] (A : AdicField (algebraMap ℤ_[p] C))
    (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)

include A hA hB in
theorem eval_continuous (τ : L →ₐ[ℚ] C) : Continuous (B.eval τ) := by
  obtain ⟨z,rfl⟩ := (bijective_restriction P).surjective τ
  have he : (fun t ↦ (B.eval (restrictAll z) t).val) =
      fun t ↦ localMap (atPlace z.1) z.2 (component z.1.val t).val := funext (hB z)
  have hc : Continuous (fun t ↦ (B.eval (restrictAll z) t).val) := by
    rw [he]
    exact (local_cts A hA _ _).comp
      (Units.continuous_val.comp (SplitPlace.component_continuous _))
  haveI := top_ideles L
  refine Units.continuous_iff.mpr ⟨hc,?_⟩
  simp only [← map_inv]
  exact hc.comp continuous_inv

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.HeckeCharacterCorrection
section


/-! # The algebraic correction to the finite part of a Hecke character -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}

variable (B : LocalEmbeddings L P) (j : ℂ ≃+* C)
    (b : (L →ₐ[ℚ] ℂ) → ℤ) (χ : Ideles L →* ℂˣ)

def transfer (τ : L →ₐ[ℚ] ℂ) := (j.toRingHom.comp τ.toRingHom).toRatAlgHom

def powers : Ideles L →* Cˣ where
  toFun t := ∏ τ, (B.eval (transfer j τ) t) ^ b τ
  map_one' := by simp only [map_one,one_zpow,Finset.prod_const_one]
  map_mul' t u := by simp only [map_mul,mul_zpow,Finset.prod_mul_distrib]

def cast : Ideles L →* Cˣ := (Units.map j.toRingHom.toMonoidHom).comp χ

def adjusted : Ideles L →* Cˣ := cast j χ / powers B j b

theorem principal_powers (x : Lˣ) :
    powers B j b (diagonal L x) = Units.map j.toRingHom.toMonoidHom (monomial b x) := by
  apply Units.ext
  change Units.coeHom C (∏ τ, (B.eval (transfer j τ) (diagonal L x)) ^ b τ) =
    j (monomial b x).val
  rw [map_prod,monomial_eval,map_prod]
  apply Finset.prod_congr rfl
  intro τ _
  rw [LocalEmbeddings.on_principal,map_zpow₀]
  exact Units.val_zpow_eq_zpow_val _ _

theorem trivial_on_principal (h : ∀ x, χ (diagonal L x) = monomial b x) (x : Lˣ) :
    adjusted B j b χ (diagonal L x) = 1 := by
  rw [adjusted,MonoidHom.div_apply,cast,MonoidHom.comp_apply,h,principal_powers,div_self']

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end
