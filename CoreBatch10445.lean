import CoreBatch10431
import CoreBatch10406
import CoreBatch10377


-- Positive.TheFullComparisonIsIndependentOfTheSelectedProjector
section


/-! # Independence of the comparison data from any subsequent projector -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

abbrev replaceProjector (A' : Matrix W W F) (X : Matrix W W M.E)
    (h : (algebraMap M.E F).mapMatrix X = A') :
    CoefficientFields p ν A' a := { M with P := X, lift := h }

variable (A' : Matrix W W F) (X : Matrix W W M.E)
    (h : (algebraMap M.E F).mapMatrix X = A')

def FullComparison.replace (B : M.FullComparison Z V D P R) :
    (M.replaceProjector A' X h).FullComparison Z V D P R where
  f := B.f
  flags := B.flags
  anti := B.anti
  lo := B.lo
  hi := B.hi
  e := B.e
  coeff := B.coeff
  galois := B.galois
  filtered := B.filtered

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ComparingAllSymmetriesBeforeChoosingAnyGroupAlgebraElement
section


/-! # One isomorphism before choosing any group algebra element -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable {Z V M D}
def onAll {H : Type u} [CommGroup H] [Fintype H] (M : CoefficientFields p ν A a)
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (V : G →* Matrix W' W' ℚ_[p]) (D : S → ℤ → Submodule F (W → F))
    (R : Matrix W W ℚ_[p]) (P : M.constants Z ι₀)
    (s : H →* Matrix W W F) (u : H →* Matrix W' W' F) : Prop :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  ∃ B : M.FullComparison Z V D P R, ∀ z, B.correspond (s z) (u z)

open BUFM.PositiveBG.AtCoefficient.CommonFibre

variable {H₁ : Type u} [CommGroup H₁] [Fintype H₁]
    {s : H₁ →* Matrix W W F} {u : H₁ →* Matrix W' W' F}
    (c : F) (l : H₁ → F)
    (hh : IsIdempotentElem (combination s c l))
    (hs : Commute ((algebraMap ℚ_[p] F).mapMatrix R) (combination s c l))
    (hu : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) (combination u c l))

theorem onAll.summand (X : Matrix W W M.E)
    (hX : (algebraMap M.E F).mapMatrix X = combination s c l)
    (hN : IsIdempotentElem (combination u c l))
    (h₁ : ∃ a : M.E, algebraMap M.E F a = c) (h₂ : ∀ z, ∃ b : M.E, algebraMap M.E F b = l z)
    {P : M.constants Z ι₀}
    (h : M.onAll Z ι₀ V D R P s u) :
    (M.replaceProjector _ X hX).measured hh hs (inducedFlag _ D) 0 Z ι₀
      (combination u c l) V χ hu P := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨B,hB⟩ := h
  let B' := B.replace M Z V D (combination s c l) X hX
  have h' := B.group_algebra h₁ h₂ hB
  exact ⟨B'.atProjector hh hs χ hu hN h'⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ResolvingTheRationalCoefficientSpaceIntoFinitelyManyCopies
section


/-! # Expanding and reconstructing vectors in a finite system of coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {k : Type v} [Field k] {V A R : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [CommRing R] [Algebra k R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[k] (I → V))

def put (i : I) : V →ₗ[k] A :=
  s.symm.toLinearMap.comp (LinearMap.single k (fun _ : I ↦ V) i)

def get (i : I) : A →ₗ[k] V :=
  (LinearMap.proj i).comp s.toLinearMap

omit [Fintype I] in
theorem get_put (i : I) (x : V) : get s i (put s i x) = x := by
  simp [get,put]

omit [Fintype I] in
theorem get_other {i j : I} (h : i ≠ j) (x : V) : get s i (put s j x) = 0 := by
  simp [get,put,h,Pi.single_eq_of_ne]

theorem reconstruct (x : A) : ∑ i : I, put s i (get s i x) = x := by
  apply s.injective
  rw [map_sum]
  ext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · exact get_put s i _
  · exact fun j _ h ↦ get_other s h.symm _
  · simp

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.DistributingTheCoefficientCoordinatesOverAPeriodAlgebra
section


/-! # Scalar extension of a finite coordinate decomposition -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {k : Type v} [Field k] {V A R : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [CommRing R] [Algebra k R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[k] (I → V))

def distribute (R : Type u) [CommRing R] [Algebra k R] :
    (R ⊗[k] A) ≃ₗ[R] (I → R ⊗[k] V) :=
  (LinearEquiv.baseChange k R _ _ s).trans
    (TensorProduct.piRight k R R (fun _ : I ↦ V))

theorem distribute_tmul (r : R) (x : A) (i : I) :
    distribute s R (r ⊗ₜ[k] x) i = r ⊗ₜ[k] get s i x := by
  rw [distribute,LinearEquiv.trans_apply]
  change TensorProduct.piRight k R R (fun _ : I ↦ V) (s.toLinearMap.baseChange R _) i = _
  rw [LinearMap.baseChange_tmul]
  rfl

theorem distribute_at (x : R ⊗[k] A) (i : I) :
    distribute s R x i = (get s i).baseChange R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add a b ha hb => rw [map_add,Pi.add_apply,ha,hb,map_add]
  | tmul a b => rw [distribute_tmul,LinearMap.baseChange_tmul]

theorem rebuild (x : R ⊗[k] A) :
    ∑ i : I, (put s i).baseChange R (distribute s R x i) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,ha,hb]
  | tmul r y =>
    simp only [distribute_tmul,LinearMap.baseChange_tmul,← TensorProduct.tmul_sum,reconstruct]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.AnIsomorphismOnACollectionOfRationalCoefficientCopies
section


/-! # The comparison in every coefficient coordinate -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

def parallelMap : (R ⊗[K] A) ≃ₗ[R] (R ⊗[k] B) :=
  (distribute s R).trans ((LinearEquiv.piCongrRight (fun _ : I ↦ e)).trans
    (distribute t R).symm)

theorem apply_at (x : R ⊗[K] A) (i : I) :
    (get t i).baseChange R (parallelMap s t e x) = e ((get s i).baseChange R x) := by
  rw [← distribute_at,parallelMap,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,← distribute_at]
  rfl

theorem at_column (x : A) (i : I) :
    (get t i).baseChange R (value (parallelMap s t e) x) = value e (get s i x) := by
  rw [value,apply_at,LinearMap.baseChange_tmul]
  rfl

theorem check {x y : R ⊗[k] B}
    (h : ∀ i, (get t i).baseChange R x = (get t i).baseChange R y) : x = y := by
  apply (distribute t R).injective
  ext i
  rw [distribute_at,distribute_at,h]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.NaturalityAndFrobeniusInTheExtendedComparison
section


/-! # The two rings, Frobenius and operators on the original rational spaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

theorem canonical_square {D : Type u} [Field D] [Algebra K D] [Algebra k D]
    (i : R →ₐ[K] D) (j : R →ₐ[k] D) (d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W))
    (h : ∀ x, d (push i x) = push j (e x)) (x : R ⊗[K] A) :
    parallelMap s t d (push i x) = push j (parallelMap s t e x) := by
  apply check t
  intro n
  rw [apply_at,← push_base,← push_base,h,apply_at]

theorem equivariant (φ : R →ₐ[k] R) (ψ : V → V) (ψ' : A → A)
    (h : ∀ n x, get s n (ψ' x) = ψ (get s n x))
    (hφ : ∀ x, value e (ψ x) = push φ (value e x)) (x : A) :
    value (parallelMap s t e) (ψ' x) = push φ (value (parallelMap s t e) x) := by
  apply check t
  intro n
  rw [at_column,h,hφ,← push_base,at_column]

theorem intertwine (a : V → V) (b : A → A) (c : W →ₗ[k] W) (f : B →ₗ[k] B)
    (h : ∀ n x, get s n (b x) = a (get s n x))
    (hc : ∀ n x, get t n (f x) = c (get t n x))
    (he : ∀ x, value e (a x) = c.baseChange R (value e x)) (x : A) :
    value (parallelMap s t e) (b x) = f.baseChange R (value (parallelMap s t e) x) := by
  apply check t
  intro n
  have eq : (get t n).comp f = c.comp (get t n) := LinearMap.ext (hc n)
  rw [at_column,h,he,← LinearMap.comp_apply,← LinearMap.baseChange_comp,eq,
    LinearMap.baseChange_comp,LinearMap.comp_apply,at_column]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheExtendedComparisonColumnsAreGaloisFixed
section


/-! # The Galois action on the extended columns -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

omit [Fintype I] in
theorem ops (σ : R →ₐ[k] R) (g : W →ₗ[k] W) (g' : B →ₗ[k] B)
    (h : ∀ i x, get t i (g' x) = g (get t i x)) (x : R ⊗[k] B) (i : I) :
    (get t i).baseChange R (operate σ g' x) = operate σ g ((get t i).baseChange R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a b => rw [operate_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      operate_tmul,h]

theorem fixed (σ : R →ₐ[k] R) (g : W →ₗ[k] W) (g' : B →ₗ[k] B)
    (h : ∀ i x, get t i (g' x) = g (get t i x)) (he : ∀ x, operate σ g (value e x) = value e x)
    (x : A) : operate σ g' (value (parallelMap s t e) x) = value (parallelMap s t e) x := by
  apply check t
  intro i
  rw [ops t σ g g' h,at_column,he]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheBoundedCoordinateFiltrationAfterScalarExtension
section


/-! # The coordinate filtration and its endpoints -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

variable {L D : Type u} [Field L] [Algebra K L] [Field D] [Algebra K D] [Algebra k D]
    (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V))

def together (j : ℤ) : Submodule L (L ⊗[K] A) :=
  ⨅ i, (f j).comap ((get s i).baseChange L)

omit [Fintype I] in
theorem entries (j : ℤ) (x : L ⊗[K] A) :
    x ∈ together s f j ↔ ∀ i, (get s i).baseChange L x ∈ f j := by
  rw [together,Submodule.mem_iInf]
  rfl

omit [Fintype I] in
theorem insert_mem (j : ℤ) (x : L ⊗[K] V) (hx : x ∈ f j) (i : I) :
    (put s i).baseChange L x ∈ together s f j := by
  rw [entries]
  intro m
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
  by_cases h : m = i
  · subst m
    have he : (get s i).comp (put s i) = LinearMap.id := LinearMap.ext (get_put s i)
    rwa [he,LinearMap.baseChange_id,LinearMap.id_apply]
  · have he : (get s m).comp (put s i) = 0 := LinearMap.ext (get_other s h)
    rw [he,LinearMap.baseChange_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem bounds (hf : Antitone f) (hl : ∃ j, f j = ⊤) (hh : ∃ j, f j = ⊥) :
    Antitone (together s f) ∧ (∃ j, together s f j = ⊤) ∧ (∃ j, together s f j = ⊥) := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hh
  refine ⟨fun _ _ h ↦ iInf_mono fun _ ↦ Submodule.comap_mono (hf h),⟨a,?_⟩,⟨b,?_⟩⟩
  · simp [together,ha]
  · refine eq_bot_iff.mpr fun x hx ↦ ?_
    change x = 0
    rw [entries,hb] at hx
    exact check s (fun i ↦ (show (get s i).baseChange L x = 0 from hx i).trans (map_zero _).symm)

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.BothPeriodFiltrationsAreDetectedCoordinateByCoordinate
section


/-! # Coordinates detect all steps on both sides of the comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

variable {L D : Type u} [Field L] [Algebra K L] [Field D] [Algebra K D] [Algebra k D]
    (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V))

omit [Algebra k D] in
theorem filtered (l : L →ₐ[K] D) (j : ℤ) (x : D ⊗[K] A) :
    x ∈ periodStep l Λ (together s f) j ↔
    ∀ i, (get s i).baseChange D x ∈ periodStep l Λ f j := by
  constructor
  · intro hx i
    exact Induced.respects l ((get s i).baseChange L) Λ ((get s i).baseChange D)
      (fun y ↦ (push_base l (get s i) y).symm)
      (fun n y hy ↦ (entries s f n y).mp hy i) j hx
  · intro h
    rw [← rebuild s x]
    unfold periodStep
    apply Submodule.sum_mem
    intro i _
    rw [distribute_at]
    exact Induced.respects l ((put s i).baseChange L) Λ ((put s i).baseChange D)
      (fun y ↦ (push_base l (put s i) y).symm)
      (fun n y hy ↦ insert_mem s f n y hy i) j (h i)

omit [Algebra K D] in
theorem scalar_step (hz : ∀ j, 0 ∈ Λ j) (hp : ∀ j a b, a ∈ Λ j → b ∈ Λ j → a+b ∈ Λ j)
    (j : ℤ) (x : D ⊗[k] B) :
    step Λ j x ↔ ∀ i, step Λ j ((get t i).baseChange D x) := by
  constructor
  · intro h i q
    rw [component_map]
    exact h _
  · intro h q
    rw [← rebuild t x,map_sum]
    refine Finset.sum_induction _ (fun a ↦ a ∈ Λ j) (hp j) (hz j) ?_
    intro i _
    rw [distribute_at,component_map]
    exact h _ _

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.FullFilteredComparisonOnFinitelyManyCopies
section


/-! # The full filtered comparison after expansion in a coefficient basis -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

variable {L D : Type u} [Field L] [Algebra K L] [Field D] [Algebra K D] [Algebra k D]
    (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V))

variable [Algebra k K] {G : Type u} {δ : G → R ≃ₐ[K] R}
    {σ : K ≃ₐ[k] K} {v : K → ℚ} {P : Arithmetic L δ σ v} {ψ : V → V} {ψ' : A → A}

theorem geometric (h : P.geometric ψ f e)
    (hz : ∀ j, 0 ∈ P.Λ j) (hp : ∀ j a b, a ∈ P.Λ j → b ∈ P.Λ j → a+b ∈ P.Λ j)
    (hψ : ∀ n x, get s n (ψ' x) = ψ (get s n x)) :
    P.geometric ψ' (together s f) (parallelMap s t e) := by
  letI := scalarRing P.B.j k
  obtain ⟨hφ,d,hd,hf⟩ := h
  refine ⟨equivariant s t e P.φ ψ ψ' hψ hφ,parallelMap s t d,canonical_square s t e _ _ d hd,?_⟩
  intro j x
  rw [filtered s P.Λ f,scalar_step t P.Λ hz hp]
  exact forall_congr' fun i ↦ by rw [apply_at,hf]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ExtendingTheComparisonInThePresenceOfACoefficientMatrix
section



/-! # The same coefficient matrix on both rational coordinate systems -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K : Type u} [Field K] {V A R : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [CommRing R] [Algebra K R] {I : Type w} [Fintype I]
    (s : A ≃ₗ[K] (I → V))

variable {k : Type v} [Field k] [Algebra k R] {W B : Type u}
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    (t : B ≃ₗ[k] (I → W)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))

variable [Algebra k K] [IsScalarTower k K R]

theorem value_sum (c : I → k) (x : I → V) :
    value e (∑ i : I, algebraMap k K (c i) • x i) =
      ∑ i : I, algebraMap k R (c i) • value e (x i) := by
  unfold value
  rw [TensorProduct.tmul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsScalarTower.algebraMap_apply k K R]
  exact Twisting.value_smul e _ _

omit [IsScalarTower k K R] [Algebra K R] [Algebra k K] in
theorem rational_sum (c : I → k) (a : B →ₗ[k] B)
    (i : I) (h : ∀ y, get t i (a y) = ∑ j, c j • get t j y) (x : R ⊗[k] B) :
    (get t i).baseChange R (operate (AlgHom.id k R) a x) =
      ∑ j : I, algebraMap k R (c j) • (get t j).baseChange R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,smul_add,Finset.sum_add_distrib]
  | tmul r y =>
    rw [operate_tmul,LinearMap.baseChange_tmul,h,TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.baseChange_tmul,← TensorProduct.smul_tmul,Algebra.smul_def,
      TensorProduct.smul_tmul',smul_eq_mul]
    rfl

theorem matrices (c : I → I → k) (a : A → A) (b : B →ₗ[k] B)
    (ha : ∀ i x, get s i (a x) = ∑ j, algebraMap k K (c i j) • get s j x)
    (hb : ∀ i y, get t i (b y) = ∑ j, c i j • get t j y) (x : A) :
    operate (AlgHom.id k R) b (value (parallelMap s t e) x) =
      value (parallelMap s t e) (a x) := by
  apply check t
  intro i
  rw [rational_sum t (c i) b i (hb i),at_column,ha,value_sum]
  simp only [at_column]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ExpandingEachEntryOfAColumnInOneCoefficientBasis
section


/-! # Expanding each entry of a column in a fixed coefficient basis -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies

variable {k : Type v} [Field k] {E W : Type u} [Field E] [Algebra k E]
    {I : Type w} [Fintype I] {K : Type u} [Field K] [Algebra k K]
    (b : Basis I k E)

def arrange {k : Type v} [Field k] {A : Type u} [AddCommGroup A] [Module k A]
    (b : Basis I k A) (W : Type u) : (W → A) ≃ₗ[k] I → W → k where
  toFun x i j := b.equivFun (x j) i
  invFun y j := b.equivFun.symm fun i ↦ y i j
  left_inv x := funext fun j ↦ b.equivFun.symm_apply_apply (x j)
  right_inv y := funext fun i ↦ funext fun j ↦ congrFun
    (b.equivFun.apply_symm_apply fun l ↦ y l j) i
  map_add' x y := funext fun i ↦ funext fun j ↦ congrFun (map_add b.equivFun (x j) (y j)) i
  map_smul' c x := funext fun i ↦ funext fun j ↦ congrFun (map_smul b.equivFun c (x j)) i

theorem element {k : Type v} [Field k] {W A : Type (max u v)} [AddCommGroup A] [Module k A]
    (b : Basis I k A) (x : W → A) (i : I) (j : W) :
    get (arrange b W) i x j = b.repr (x j) i := rfl

theorem place {k : Type v} [Field k] {W A : Type (max u v)} [AddCommGroup A] [Module k A]
    (b : Basis I k A) (x : W → k) (i : I) (j : W) :
    put (arrange b W) i x j = x j • b i := by
  change b.equivFun.symm (fun m ↦ (Pi.single i x : I → W → k) m j) = _
  rw [Basis.equivFun_symm_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro l _ h
    rw [Pi.single_eq_of_ne h,Pi.zero_apply,zero_smul]
  · simp

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheMultiplicationMatrixOverBothGroundFields
section


/-! # One multiplication matrix on both sides of the comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies

variable {k : Type} [Field k] {E W : Type u} [Field E] [Algebra k E]
    {I : Type w} [Fintype I] {K : Type u} [Field K] [Algebra k K]
    (b : Basis I k E)

def coefficients (c : E) (i j : I) := b.repr (c * b j) i

theorem multiplication (c x : E) (i : I) :
    b.repr (c * x) i = ∑ j, coefficients b c i j * b.repr x j := by
  conv_lhs => rw [← b.sum_repr x,Finset.mul_sum,map_sum,Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem multiplicationK (c : E) (x : K ⊗[k] E) (i : I) :
    (b.baseChange K).repr ((1 ⊗ₜ[k] c)*x) i =
      ∑ j, algebraMap k K (coefficients b c i j) * (b.baseChange K).repr x j := by
  conv_lhs => rw [← (b.baseChange K).sum_repr x,Finset.mul_sum,map_sum,Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm,
    Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  rfl

theorem matrix (c : E) (i : I) (x : W → E) :
    get (arrange b W) i (c • x) = ∑ j, coefficients b c i j • get (arrange b W) j x := by
  funext l
  rw [Finset.sum_apply]
  exact multiplication b c (x l) i

theorem matrixK (c : E) (i : I) (x : W → K ⊗[k] E) :
    get (arrange (b.baseChange K) W) i (((1:K) ⊗ₜ[k] c) • x) =
      ∑ j, algebraMap k K (coefficients b c i j) • get (arrange (b.baseChange K) W) j x := by
  funext l
  rw [Finset.sum_apply]
  exact multiplicationK b c (x l) i

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.InvertingTheMatrixOfCoefficientEmbeddings
section



/-! # Coefficient extraction from the geometric embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies

variable {k : Type v} [Field k] {E W : Type u} [Field E] [Algebra k E]
    {I : Type w} [Fintype I] {K : Type u} [Field K] [Algebra k K]
    (b : Basis I k E)

open BUFM.Periods.LubinTate
variable {F J : Type u} [Field F] [Algebra k F] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [IsAlgClosed F] [Fintype J] (σ : J ≃ (E →ₐ[k] F))

def embeddingBasis : Basis I F (J → F) :=
  (b.baseChange F).map ((coordinates k E F).toLinearEquiv.trans
    (LinearEquiv.funCongrLeft F F σ))

omit [Fintype I] [Fintype J] in
theorem matrix_entry (i : I) (s : J) : embeddingBasis b σ i s = σ s (b i) := by
  rw [embeddingBasis,Basis.map_apply,Basis.baseChange_apply]
  change evaluate k E F (1 ⊗ₜ[k] b i) (σ s) = _
  rw [eval_tmul,one_mul]

omit [Fintype I] in
theorem extract (i : I) :
    ∃ c : J → F, ∀ j, ∑ s, c s * σ s (b j) = if j = i then 1 else 0 := by
  let t := embeddingBasis b σ
  refine ⟨fun s ↦ t.repr (Pi.single s 1) i,fun j ↦ ?_⟩
  have e : (∑ s : J, (σ s (b j)) • (Pi.single s 1 : J → F)) = t j := by
    funext a
    rw [Finset.sum_apply,Finset.sum_eq_single a]
    · simp [t,matrix_entry]
    · intro l _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  have hp := congrArg (fun y ↦ t.repr y i) e
  simp only [map_sum,Finsupp.finset_sum_apply,map_smul,Finsupp.smul_apply,
    smul_eq_mul,Basis.repr_self,Finsupp.single_apply] at hp
  simpa only [mul_comm] using hp

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.DetectingAnArbitrarySubspaceWithAllCoefficientEmbeddings
section


/-! # Testing a subspace after all coefficient embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies

variable {k : Type v} [Field k] {E W : Type u} [Field E] [Algebra k E]
    {I : Type w} [Fintype I] {K : Type u} [Field K] [Algebra k K]
    (b : Basis I k E)

open BUFM.Periods.LubinTate
variable {F J : Type u} [Field F] [Algebra k F] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [IsAlgClosed F] [Fintype J] (σ : J ≃ (E →ₐ[k] F))

variable {X : Type u} [AddCommGroup X] [Module F X]

theorem recover (P : Submodule F X) (x : I → X) :
    (∀ s, ∑ j, σ s (b j) • x j ∈ P) ↔ ∀ j, x j ∈ P := by
  constructor
  · intro hs i
    obtain ⟨c,hc⟩ := extract b σ i
    have he : ∑ s, c s • (∑ j, σ s (b j) • x j) = x i := by
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul,hc]
      simp
    rw [← he]
    exact P.sum_mem fun s _ ↦ P.smul_mem _ (hs s)
  · intro h s
    exact P.sum_mem fun j _ ↦ P.smul_mem _ (h j)

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RationalMatricesOperateOnTheOriginalSlotsOnly
section


/-! # A matrix over the ground field acts independently on each coefficient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 138000

namespace Copies

variable {k : Type} [Field k] {E W : Type u} [Field E] [Algebra k E]
    {I : Type w} [Fintype I] {K : Type u} [Field K] [Algebra k K]
    (b : Basis I k E)

open Matrix
variable [Fintype W] [DecidableEq W]
omit [Fintype I] in
theorem entry_action (M : Matrix W W k) (i : I) (x : W → E) (j : W) :
    b.repr (((algebraMap k E).mapMatrix M *ᵥ x) j) i =
      ∑ l, M j l * b.repr (x l) i := by
  change b.repr (∑ l, algebraMap k E (M j l) * x l) i = _
  rw [map_sum,Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem rational_action (M : Matrix W W k) (i : I) (x : W → E) :
    get (arrange b W) i ((algebraMap k E).mapMatrix M *ᵥ x) = M *ᵥ get (arrange b W) i x :=
  funext fun j ↦ entry_action b M i x j

theorem tensor_action (M : Matrix W W k) (i : I) (x : W → K ⊗[k] E) :
    get (arrange (b.baseChange K) W) i ((algebraMap k (K ⊗[k] E)).mapMatrix M *ᵥ x) =
      (algebraMap k K).mapMatrix M *ᵥ get (arrange (b.baseChange K) W) i x := by
  funext j
  change (b.baseChange K).repr (∑ l, algebraMap k (K ⊗[k] E) (M j l) * x l) i = _
  rw [map_sum,Finsupp.finset_sum_apply]
  change _ = ∑ l, algebraMap k K (M j l) * (b.baseChange K).repr (x l) i
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  rw [IsScalarTower.algebraMap_apply k K (K ⊗[k] E),← Algebra.smul_def,map_smul,
    Finsupp.smul_apply,smul_eq_mul]

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
