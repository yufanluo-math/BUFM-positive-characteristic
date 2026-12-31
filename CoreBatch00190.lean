import CoreBatch00128
import CoreBatch00122
import Positive.GenericDual
import BUFM.RealAndImaginary
import BUFM.RationalStart
import CoreBatch00127
import Mathlib.Topology.Instances.Matrix
import Positive.Goal
import BUFM.CayleyPeriods
import BUFM.RealizeWords
import BUFM.ReductionCurve
import BUFM.FiniteFibre


-- Positive.BeforeInduction
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
set_option maxHeartbeats 1100000
namespace InductionDomain
variable (D : InductionDomain V p) (P : IsolatingPrime U V)

open Polar HalfAction
open scoped Classical
variable {M₀ : Type u} [Field M₀] [NumberField M₀] [Algebra F M₀]
    {J₀ : FieldView F M₀} {η : D.A →* U.D.Dˣ}

/-- The two finite controls are chosen on the same lattice and
with the same embedding as will be used for the chosen extension. -/
structure LaunchAny (P : IsolatingPrime U V) (J₀ : FieldView F M₀) (c : GK F)
    (η : D.A →* U.D.Dˣ) (O : Type u) [Fintype O] [DecidableEq O] where
  dual : RichDual (D.modelAny P) D.HAny (D.conjugate c)
  factor : Multiplier D.HAny (D.conjugate c) η O
  lc : IsLocallyConstant η
  list : (Set.range η).Finite
  bound : Nat.card (Rows (D.JAny × Fin n) O) ≤ Nat.card (ResidueField U.D.D)
  lock : Whole.Lock p D.j (D.modelAny P) D.HAny (D.conjugate c) η O
  prior : P.Prior D.representativesAny D.j J₀ lock

theorem prepareAny (hc : c*c = 1)
    (h : 2 * Module.finrank F U.K * n + 1 ≤ Nat.card (ResidueField U.D.D))
    [Subsingleton O] (E : Multiplier D.HAny (D.conjugate c) η O) (hη : IsLocallyConstant η)
    (hf : (Set.range η).Finite) (hi : J₀.emb.range ≤ D.j.range)
    (hk : (epsilon F p).ker ≤ J₀.emb.range) : Nonempty (D.LaunchAny P J₀ c η O) := by
  haveI := top_group (K := F)
  obtain ⟨L⟩ := D.dualAny P hc
  obtain ⟨l,⟨A⟩⟩ := P.before D.representativesAny L E (J₀ := J₀)
    D.open_subgroup D.open_map (D.cont c) hη hi hk
  exact ⟨⟨L,E,hη,hf,D.rankAny h,l,A⟩⟩

end InductionDomain
end BUFM.Reduction

end
end


-- Positive.PriorCases
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
set_option maxHeartbeats 1100000
namespace InductionDomain
variable (D : InductionDomain V p) (P : IsolatingPrime U V)

open Polar HalfAction
open scoped Classical
variable {M₀ : Type u} [Field M₀] [NumberField M₀] [Algebra F M₀]
    {J₀ : FieldView F M₀} {η : D.A →* U.D.Dˣ}

variable (hc : c*c = 1)
    (h : 2 * Module.finrank F U.K * n + 1 ≤ Nat.card (ResidueField U.D.D))

abbrev oddRankAny (V : FieldView F U.K) :=
  Fintype.card (Rows ((full V p).JAny × Fin n) PEmpty.{u+1})

abbrev oddFactorAny (V : FieldView F U.K) :=
  oddChar p (oddRankAny V) U.D.D (full V p).j

omit [DecidableEq O] [Fintype O] in
include hc h in
theorem odd_startAny :
    Nonempty ((full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1}) := by
  apply prepareAny _ P hc h (odd_multiplier ((full V p).conj c) _)
    (odd_local (full V p).open_subgroup.continuous _) (odd_finite _ _ _ _)
  · exact fun x _ ↦ ⟨⟨x,Subgroup.mem_top x⟩,rfl⟩
  rw [FieldView.id_range]
  exact le_top

omit [DecidableEq O] [Fintype O] in
include hc h in
theorem dyadic_startAny :
    ∃ Z : Extension (cyclotomic V p).baseGroup,
      (∃ z : Z.E, IsPrimitiveRoot z (p^2)) ∧
      Nonempty ((cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1}) := by
  let B := cyclotomic V p
  obtain ⟨Z⟩ := B.base_field
  obtain ⟨hi,hk⟩ := B.base_avoid Z
  exact ⟨Z,B.base_root Z,B.prepareAny P hc h (trivial_multiplier _ _ _ _)
    (IsLocallyConstant.const 1) (Set.finite_singleton (1 : U.D.Dˣ) |>.subset
      (by rintro _ ⟨x,rfl⟩; exact rfl)) hi hk⟩

end InductionDomain
end BUFM.Reduction

end
end


-- Positive.LaunchReduction
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}

/-- Both choices have the original cyclotomic kernel and real lift;
in characteristic two the minor and the avoidance data are taken
relative to the level-four field. -/
inductive Started (P : IsolatingPrime U V) (c : GK F) : Type (u+1) where
  | odd (hp : p ≠ 2)
      (A : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
  | dyadic (hp : p = 2) (Z : Extension (InductionDomain.cyclotomic V p).baseGroup)
      (imaginary : Nonreal Z.E) (root : ∃ z : Z.E, IsPrimitiveRoot z (p^2))
      (A : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1})

theorem start_pair {φ : F →+* ℂ} {c : GK F} (hc : RealLift φ c)
    (h : 2 * Module.finrank F U.K * n + 1 ≤ Nat.card (ResidueField U.D.D))
    (P : IsolatingPrime U V) : Nonempty (Started P c) := by
  by_cases hp : p = 2
  · obtain ⟨Z,hr,⟨A⟩⟩ := dyadic_startAny P hc.square h
    have hi : Nonreal Z.E := by
      obtain ⟨z,hz⟩ := hr
      apply nonreal_of_four (z := z)
      exact (show p^2 = (2 : ℕ)^2 by rw [hp]) ▸ hz
    exact ⟨.dyadic hp Z hi hr A⟩
  obtain ⟨A⟩ := odd_startAny P hc.square h
  exact ⟨.odd hp A⟩

theorem torsion_of_launch (C : FieldLaws.{u,u}) (I : RationalInertia.{u})
    (stop : ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
      ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
      SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
      ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
        (P : IsolatingPrime U V), Started P c → False) : Torsion.{u,u} := by
  apply of_isolator C I
  intro p n _ hn F _ _ hF hI φ c hc U _ V h P
  obtain ⟨A⟩ := start_pair hc h P
  exact stop p n hn F hF hI φ c hc U V P A

end BUFM.PositiveBG

end
end


-- Positive.DualPair
section


/-! # Symmetric duality on a pair of conjugate-dual constituents -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

def conjugateDual (σ : G →* G) (μ : G →* Fˣ) (r : G →* Matrix ι ι F) :
    G →* Matrix ι ι F where
  toFun g := (μ g).val • (r (σ g⁻¹))ᵀ
  map_one' := by simp
  map_mul' g h := by
    rw [_root_.mul_inv_rev,map_mul,map_mul,map_mul,transpose_mul,Units.val_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm (μ h).val]

def hyperbolic (σ : G →* G) (μ : G →* Fˣ) (r : G →* Matrix ι ι F) :=
  string ![r,conjugateDual σ μ r]

theorem form_pair (hs : Function.Involutive σ) (hm : ∀ g, μ (σ g) = μ g)
    (r : G →* Matrix ι ι F) :
    Form σ (fun g ↦ (μ g).val) (hyperbolic σ μ r) := by
  apply Form.string (1 : GL ι F) transpose_one
  intro j g
  fin_cases j
  · change r (σ g) = 1 * ((μ g).val • ((μ g⁻¹).val • (r (σ (g⁻¹)⁻¹))ᵀ)ᵀ) * 1
    rw [one_mul,mul_one,transpose_smul,transpose_transpose,inv_inv,smul_smul,
      ← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,one_smul]
  change (μ (σ g)).val • (r (σ (σ g)⁻¹))ᵀ = 1 * ((μ g).val • (r g⁻¹)ᵀ) * 1
  rw [hm,← map_inv,hs,one_mul,mul_one]

end BUFM.Isobaric

end
end


-- Positive.IsobaricMultiplier
section


/-! # The multiplier after the fixed coefficient twist in both residue characteristics -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

variable {ν : G → F} {N m : ℕ} {ω : G →* Fˣ}

def MultiplierLaw (σ : G →* G) (ε ξ : G →* Fˣ) (N : ℕ) (ν : G → F) : Prop :=
  ∀ g, ν g = (ξ (σ g)*ξ g*ε g ^ ((1 : ℤ)-N)).val

theorem odd_law (hc : ∀ g, ξ (σ g) = ξ g)
    (h : ∀ g, ξ g ^ 2 = (ε g/ω g)^((N : ℤ)-1))
    (he : ∀ g, ν g = power ω (1-N) g) :
    MultiplierLaw σ ε ξ N ν := fun g ↦ (he g).trans (odd_identity hc h g)

theorem dyadic_law (hn : N = 2*m+1) (hc : ∀ g, ξ (σ g) = ξ g)
    (h : ∀ g, ξ g = ε g ^ m) (he : ∀ g, ν g = 1) :
    MultiplierLaw σ ε ξ N ν := fun g ↦ (he g).trans (two_identity hn hc h g)

theorem conjugation {Γ : Type u} [Group Γ] (δ : Γ →* ℤ) (c : Γ)
    (χ : Γ →* Fˣ) (g : δ.ker) :
    χ (Patch.across δ c g).val = χ g.val := by
  change χ (c*g.val*c⁻¹) = _
  rw [map_mul,map_mul,map_inv,mul_comm (χ c),mul_assoc,mul_inv_cancel,mul_one]

theorem rank_one {a : ℕ} (ha : a = 1) (s : G →* Matrix (Fin a) (Fin a) F)
    (h : ∀ g, s (σ g) = s g⁻¹) (ε : G →* Fˣ) :
    Form σ (power ε (1-a)) s := by
  subst a
  refine ⟨1,transpose_one,fun g ↦ ?_⟩
  have ht : (s g⁻¹)ᵀ = s g⁻¹ := by ext i j; rw [Subsingleton.elim j i]; rfl
  simp [power,ht,h]

end BUFM.Isobaric

end
end


-- Positive.ClassicalSpectrum
section


/-! # The individual discrete blocks and the global sign -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

/-- Twice the correcting exponent, in terms of the two parity changes. -/
def twiceShift (a b N : ℕ) : ℤ :=
  2*((a : ℤ)-a*b)+(a-1)*(b-1)+(a*b-N : ℤ)

lemma shift (a b N : ℕ) : twiceShift a b N = (a : ℤ)-N-b+1 := by
  unfold twiceShift
  ring

lemma weil_shift (a b N j : ℕ) :
    (1-(a : ℤ)) + twiceShift a b N + 2*j = (1-(N : ℤ)) + (2*j-(b-1)) := by
  rw [shift]
  ring

/-- Discrete classification and cuspidal Galois inputs, before passing to
the polarization of the entire representation. The character in each
block is the realization of the algebraic correcting character. -/
structure Spectrum (σ : G →* G) (ε ξ : G →* Fˣ) (r : G →* Matrix ι ι F) where
  A : Type w
  [finite : Fintype A]
  [dec : DecidableEq A]
  a : A → ℕ
  b : A → ℕ
  positive : ∀ i, 0 < a i
  length_pos : ∀ i, 0 < b i
  s : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) F
  ψ : A → G →* Fˣ
  rankOne : ∀ i, a i = 1 → ∀ g, s i (σ g) = s i g⁻¹
  sign : ∀ i, 1 < a i → Form σ (power ε (1-a i)) (s i)
  norm : ∀ i g, ψ i (σ g)*ψ i g = ε g ^ twiceShift (a i) (b i) (Fintype.card ι)
  e : ι ≃ Index (fun i ↦ a i*b i)
  U : GL ι F
  realization : r = tensor (values ξ) (basis U (discrete ε s ψ b e))

attribute [instance] Spectrum.finite Spectrum.dec

theorem Spectrum.polar (D : Spectrum σ ε ξ r) (hc : ∀ g, ε (σ g) = ε g)
    {ν : G → F} (hm : MultiplierLaw σ ε ξ (Fintype.card ι) ν) : Form σ ν r := by
  have ha : ∀ i, Form σ (power ε (1-D.a i)) (D.s i) := by
    intro i
    rcases (Nat.succ_le_of_lt (D.positive i)).eq_or_lt with h | h
    · exact rank_one h.symm (D.s i) (D.rankOne i h.symm) ε
    · exact D.sign i h
  have hn := D.norm
  simp only [shift] at hn
  rw [D.realization]
  exact Form.discrete hc ha hn D.e D.U hm

end BUFM.Isobaric

end
end


-- Positive.UnramifiedSpectrum
section


/-! # Inertia on a discrete packet with locally chosen parity corrections -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

theorem Spectrum.trivial_at (D : Spectrum σ ε ξ r) (g : G)
    (hc : ε g = 1) (ht : ξ g = 1)
    (h : ∀ i, D.s i g = 1) (hp : ∀ i, D.ψ i g = 1) : r g = 1 := by
  rw [← map_one r,D.realization]
  simp only [tensor,values,basis,discrete,orthogonal,reorder,speh,string,
    MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.comp_apply,MonoidHom.pow_apply,
    Units.coeHom_apply,hp,hc,ht,h,one_pow,Units.val_one,one_smul]
  simp only [map_one,one_pow,Units.val_one,one_smul]


end BUFM.Isobaric

end
end


-- Positive.SpectralContinuity
section



/-! # Continuity of the matrices of a discrete sum -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

variable [TopologicalSpace G] [TopologicalSpace F] [IsTopologicalRing F]

theorem cont_speh (b : ℕ) (he : Continuous (values ε)) (h : Continuous r) :
    Continuous (speh b ε r) := by
  apply continuous_matrix
  intro i j
  simp only [speh,string,MonoidHom.coe_mk,OneHom.coe_mk,blockDiagonal_apply]
  by_cases hc : i.2 = j.2
  · simp only [hc,if_true,tensor,values,MonoidHom.coe_mk,OneHom.coe_mk,smul_apply,
      smul_eq_mul,MonoidHom.comp_apply,MonoidHom.pow_apply,Units.coeHom_apply]
    exact (he.pow _).mul (h.matrix_elem _ _)
  · simp only [hc,if_false]
    exact continuous_const

variable {A : Type*} [Fintype A] [DecidableEq A] {d : A → ℕ}
    {s : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) F}

omit [IsTopologicalRing F] in
theorem cont_sum (e : ι ≃ Index d) (h : ∀ i, Continuous (s i)) :
    Continuous (orthogonal e s) := by
  apply Continuous.matrix_submatrix (A := fun g ↦ blockDiagonal' fun i ↦ s i g)
  apply continuous_matrix
  intro i j
  simp only [blockDiagonal'_apply]
  by_cases hc : i.fst = j.fst
  · simp only [dif_pos hc]
    exact (h _).matrix_elem _ _
  · simp only [dif_neg hc]
    exact continuous_const

theorem Spectrum.continuous (D : Spectrum σ ε ξ r)
    (he : Continuous (values ε)) (hx : Continuous (values ξ))
    (hc : ∀ i, Continuous (D.s i)) (hp : ∀ i, Continuous (values (D.ψ i))) :
    Continuous r := by
  rw [D.realization]
  apply hx.smul
  apply Continuous.matrix_mul _ continuous_const
  apply Continuous.matrix_mul continuous_const
  apply cont_sum
  intro i
  have ht : Continuous (tensor (values (D.ψ i)) (D.s i)) := (hp i).smul (hc i)
  exact (cont_speh (D.b i) he ht).matrix_submatrix finProdFinEquiv.symm finProdFinEquiv.symm

end BUFM.Isobaric

end
end


-- Positive.InertiaPolynomial
section



/-! # Finite order from characteristic coefficients in a finite field -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Polynomial

theorem from_coefficients [Finite k] [Nontrivial B] (j : k →+* B) (M : GLn n B)
    (h : ∀ i, M.val.charpoly.coeff i ∈ Set.range j) : IsOfFinOrder M := by
  letI := j.toAlgebra
  have ht : M.val.charpoly ∈ lifts (algebraMap k B) :=
    (lifts_iff_coeff_lifts _).mpr h
  obtain ⟨a,ha⟩ := ht
  change Polynomial.map (algebraMap k B) a = _ at ha
  have hi : IsIntegral k M.val := by
    refine ⟨a,monic_of_injective (algebraMap k B).injective (by rw [ha]; exact charpoly_monic _),?_⟩
    change aeval M.val a = 0
    rw [← aeval_map_algebraMap B M.val a,ha,aeval_self_charpoly]
  let V := Algebra.adjoin k ({M.val} : Set (Matrix (Fin n) (Fin n) B))
  haveI : Module.Finite k V.toSubmodule := Module.Finite.iff_fg.mpr hi.fg_adjoin_singleton
  haveI : Finite V.toSubmodule := Module.finite_of_finite k
  let f : ℕ → V.toSubmodule := fun i ↦ ⟨M.val^i,V.pow_mem (Algebra.subset_adjoin (by simp)) i⟩
  obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ht' : M ^ a = M ^ b := Units.ext (congrArg Subtype.val he)
  wlog hab : a < b generalizing a b
  · exact this b a hne.symm he.symm ht'.symm (lt_of_le_of_ne (le_of_not_gt hab) hne.symm)
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨b-a,Nat.sub_pos_of_lt hab,mul_left_cancel (a := M^a) ?_⟩
  rw [← pow_add,Nat.add_sub_of_le hab.le,mul_one,ht']

end BUFM.PositiveBG.Deformation

end
end


-- Positive.UniversalTraces
section




/-! # Trace rigidity for universal deformations -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch

/-- The uniqueness part of Mazur representability, restricted to complete
quotient algebras of the universal ring. The map q fixes the structure map
and identifies the residue field. -/
def UniqueLifts (w : W →+* R) (ρ : G →* GLn n R) : Prop :=
  ∀ (D : Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
     [IsAdicComplete (maximalIdeal D) D] [Finite (ResidueField D)]
     (q : R →+* D), Function.Surjective q →
  ∀ (f g : R →+* D) [IsLocalHom f] [IsLocalHom g],
    (∀ x, f (w x) = q (w x)) → (∀ x, g (w x) = q (w x)) →
    (∀ x, residue D (f x) = residue D (q x)) →
    (∀ x, residue D (g x) = residue D (q x)) →
    ∀ U : GLn n D, GeneralLinearGroup.map (residue D) U = 1 →
    (∀ t, change f ρ t * U = U * change g ρ t) → f = g

variable [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]
    [Finite (ResidueField B)] [IsLocalRing R] {w : W →+* R} {q f g : R →+* B}

theorem unique_of_traces [Nonempty (Fin n)] (C : Burnside.{v,u})
    (hi : ResiduallyAbsolutelyIrreducible ρ) (h : UniqueLifts w ρ)
    (hq : Function.Surjective q) [IsLocalHom f] [IsLocalHom g]
    (hf : ∀ x, f (w x) = q (w x)) (hg : ∀ x, g (w x) = q (w x))
    (hf' : ∀ x, residue B (f x) = residue B (q x))
    (hg' : ∀ x, residue B (g x) = residue B (q x))
    (ht : ∀ t, f (ρ t).val.trace = g (ρ t).val.trace) : f = g := by
  have hs : Spans (matrices (change g ρ)) :=
    change_full (residue B) (change_full g (full C hi))
  obtain ⟨U,hU,he⟩ := hs.intertwiner (q := residue B) (s := matrices (change f ρ))
    (fun t ↦ Matrix.ext fun i j ↦ (hf' _).trans (hg' _).symm)
    (fun t ↦ (change_trace f t).trans ((ht _).trans (change_trace g t).symm))
  exact h B q hq f g hf hg hf' hg' U hU (fun t ↦ Units.ext (he t))

end BUFM.PositiveBG.Deformation

end
end


-- Positive.IteratedTraces
section


/-! # A single Frobenius relation on every trace of a finite image -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open scoped Classical
variable [Fact p.Prime] [CharP B p] {q : R →+* B} [Nonempty (Fin n)]

theorem two_powers {M : Type*} [Monoid M] {r : G →* M} (h : (Set.range r).Finite)
    (a : ℕ) : ∃ i j : ℕ, i < j ∧ ∀ t, r t ^ (a^i) = r t ^ (a^j) := by
  haveI := h.to_subtype
  let P : ℕ → (Set.range r → Set.range r) := fun i x ↦
    ⟨x.val^(a^i),by obtain ⟨x,t,rfl⟩ := x; exact ⟨t^(a^i),map_pow _ _ _⟩⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite P
  have hs (t : G) : r t ^ (a^i) = r t ^ (a^j) :=
    congrArg Subtype.val (congrFun he (Set.rangeFactorization r t))
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact ⟨i,j,h',hs⟩
  exact ⟨j,i,h',fun t ↦ (hs t).symm⟩

theorem periodic_traces (h : (Set.range (change q ρ)).Finite)
    (s : ℕ) (hs : 0 < s) :
    ∃ i j : ℕ, i < j ∧ s ∣ i ∧ s ∣ j ∧ ∀ t,
      q (ρ t).val.trace ^ (p^i) = q (ρ t).val.trace ^ (p^j) := by
  obtain ⟨i,j,hij,he⟩ := two_powers h (p^s)
  refine ⟨s*i,s*j,Nat.mul_lt_mul_of_pos_left hij hs,dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
  intro t
  rw [← change_trace,← trace_power,← trace_power,pow_mul,pow_mul]
  exact congrArg (fun z : GLn n B ↦ z.val.trace) (he t)

end BUFM.PositiveBG.Deformation

end
end


-- Positive.FrobeniusEndomorphism
section


/-! # Frobenius iterates as maps of local deformation rings -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

variable [IsLocalRing B] [IsLocalRing R] [Fact p.Prime] [CharP B p]
    {q : R →+* B} {j : k →+* B} {w : W →+* R}

def raised (p i : ℕ) [Fact p.Prime] [CharP B p] (q : R →+* B) : R →+* B :=
  (frobenius B p ^ i).comp q

omit [IsLocalRing R] [IsLocalRing B] in
theorem raised_apply (p i : ℕ) [Fact p.Prime] [CharP B p] (q : R →+* B) (x : R) :
    raised p i q x = (q x)^(p^i) := by
  rw [raised,RingHom.comp_apply,RingHom.coe_pow,iterate_frobenius]

theorem preserves [Fintype (ResidueField B)] {s i : ℕ}
    (hs : Fintype.card (ResidueField B) = p ^ s) (hi : s ∣ i)
    (hq : Function.Surjective q) (hw : ∀ a, q (w a) ∈ Set.range j) :
    IsLocalHom (raised p i q) ∧ (∀ x, raised p i q (w x) = q (w x)) ∧
      ∀ x, residue B (raised p i q x) = residue B (q x) := by
  have he (x) : residue B (raised p i q x) = residue B (q x) := by
    obtain ⟨d,rfl⟩ := hi
    rw [raised_apply,map_pow,pow_mul,← hs,FiniteField.pow_card_pow]
  refine ⟨⟨?_⟩,?_,he⟩
  · haveI := hq.isLocalHom q
    intro a hu
    apply isUnit_of_map_unit q
    rw [← residue_ne_zero_iff_isUnit,← he]
    exact (residue_ne_zero_iff_isUnit _).mpr hu
  intro a
  have ht := he (w a)
  obtain ⟨b,hb⟩ := hw a
  rw [raised_apply,← hb,← map_pow] at ht ⊢
  exact congrArg j (((residue B).comp j).injective ht)

end BUFM.PositiveBG.Deformation

end
end


-- Positive.ArtinianClosedFibre
section



/-! # Finite image forces the universal quotient to be Artinian -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

variable [IsLocalRing B] [IsLocalRing R] [Fact p.Prime] [CharP k p] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]
    {q : R →+* B} {j : k →+* B} {w : W →+* R}

omit [CharP k p] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]
  [Finite (ResidueField B)] in
theorem nilpotent_power {i l : ℕ} (h : i < l) {z : B}
    (hz : z ∈ maximalIdeal B) (he : z^(p^i) = z^(p^l)) : z^(p^i) = 0 := by
  have hl : p^i < p^l := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mpr h
  have hu : IsUnit (1 - z^(p^l-p^i)) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_one,(residue_eq_zero_iff _).mpr
      (Ideal.pow_mem_of_mem _ hz _ (Nat.sub_pos_of_lt hl)),sub_zero]
    exact one_ne_zero
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hl.le,he,sub_self]

include p in
theorem closed_fibre [Nonempty (Fin n)] (C : Burnside.{v,u})
    (hi : ResiduallyAbsolutelyIrreducible ρ) (h : UniqueLifts w ρ)
    (hq : Function.Surjective q) (hw : ∀ a, q (w a) ∈ Set.range j)
    (hf : (Set.range (change q ρ)).Finite) :
    maximalIdeal R ≤ (RingHom.ker q).radical := by
  haveI := CharP.of_ringHom_of_ne_zero j p (Fact.out : p.Prime).ne_zero
  haveI := CharP.of_ringHom_of_ne_zero ((residue B).comp j) p (Fact.out : p.Prime).ne_zero
  letI := Fintype.ofFinite (ResidueField B)
  obtain ⟨⟨s,hs⟩,_,he⟩ := FiniteField.card (ResidueField B) p
  obtain ⟨i,l,hil,hi',hl',ht⟩ := periodic_traces (p := p) hf s hs
  obtain ⟨h₁,h₂,h₃⟩ := preserves he hi' hq hw
  obtain ⟨h₄,h₅,h₆⟩ := preserves he hl' hq hw
  have eq := unique_of_traces C hi h hq h₂ h₅ h₃ h₆
    (fun t ↦ by rw [raised_apply,raised_apply,ht])
  haveI := hq.isLocalHom q
  intro x hx
  have ex := DFunLike.congr_fun eq x
  rw [raised_apply,raised_apply] at ex
  exact ⟨p^i,RingHom.mem_ker.mpr ((map_pow q x _).trans
    (nilpotent_power hil (map_nonunit q x hx) ex))⟩

end BUFM.PositiveBG.Deformation

end
end


-- Positive.ClosedSubring
section


/-! # Finite spans over a closed coefficient subring -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Series Filter Polar Patch
variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] {S : Subring R}
theorem subring_span (hc' : ClosedAt S.toAddSubgroup) {m : ℕ} (v : Fin m → R) :
    ClosedAt (Submodule.span S (Set.range v)).toAddSubgroup := by
  intro x h
  choose y hy hxy using h
  choose c hc using fun n ↦ (Submodule.mem_span_range_iff_exists_fun S).mp
    (show y n ∈ Submodule.span S (Set.range v) from hy n)
  haveI : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  choose l hl using fun i ↦ scalar_limit (maximalIdeal R) (IsNoetherian.noetherian _)
    (fun n ↦ (c n i).val)
  have hm (i) : l i ∈ S := by
    apply hc'
    intro k
    obtain ⟨n,hn⟩ := (hl i k).exists
    exact ⟨_,(c n i).prop,Ideal.Quotient.eq.mp hn.symm⟩
  apply (Submodule.mem_span_range_iff_exists_fun S).mpr
  refine ⟨fun i ↦ ⟨l i,hm i⟩,eq_of_precisions (maximalIdeal R) fun k ↦ ?_⟩
  have he := eventually_all.mpr (fun i ↦ hl i k)
  obtain ⟨n,hn,hk⟩ := (he.and ((eventually_ge_atTop k).filter_mono track_le)).exists
  symm
  refine (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hk (hxy n))).trans ?_
  rw [← hc n,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul]
  exact congrArg (· * _) (hn i)


end BUFM.PositiveBG.Deformation

end
end


-- Positive.ExtendedIdeal
section


/-! # Adic generation using the contraction of the maximal ideal -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Series Filter Polar Patch
variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] {S : Subring R}
def centres (S : Subring R) := (maximalIdeal R).comap S.subtype
def extended (S : Subring R) := (centres S).map S.subtype

omit [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] in
theorem spans_ring (V : Submodule S R) (hc : ClosedAt V.toAddSubgroup)
    (h : ∀ x, ∃ y ∈ V, x-y ∈ (centres S).map (algebraMap S R)) : V = ⊤ := by
  let I := (centres S).map (algebraMap S R)
  have hi : I ≤ maximalIdeal R := Ideal.map_le_iff_le_comap.mpr le_rfl
  apply top_unique
  intro x hm
  clear hm
  apply hc
  intro n
  suffices ∃ y ∈ V, x-y ∈ I^n by
    obtain ⟨y,hy,he⟩ := this
    exact ⟨y,hy,Ideal.pow_right_mono hi n he⟩
  induction n generalizing x with
  | zero => exact ⟨0,V.zero_mem,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := h x
    have he' : x-v ∈ (centres S) • (⊤ : Submodule S R) := by
      rw [Ideal.smul_top_eq_map]
      exact he
    suffices ∃ y ∈ V, x-v-y ∈ I^(n+1) by
      obtain ⟨y,hy,hh⟩ := this
      exact ⟨v+y,V.add_mem hv hy,by rwa [← sub_sub]⟩
    refine Submodule.smul_induction_on he' ?_ ?_
    · intro a ha z _
      obtain ⟨y,hy,hh⟩ := @ih z
      refine ⟨a • y,V.smul_mem a hy,?_⟩
      rw [← smul_sub,Algebra.smul_def,pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) hh
    · rintro a b ⟨y,hy,he⟩ ⟨z,hz,hf⟩
      exact ⟨y+z,V.add_mem hy hz,by rw [add_sub_add_comm]; exact Submodule.add_mem _ he hf⟩
end BUFM.PositiveBG.Deformation

end
end


-- Positive.FiniteSubring
section


/-! # Finiteness over an arbitrary closed coefficient subring -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Series Filter Polar Patch
variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] {S : Subring R}
theorem finite_subring (hc : ClosedAt S.toAddSubgroup)
    (h : Finite (R ⧸ extended S)) : Module.Finite S R := by
  let I := extended S
  letI : Fintype (R ⧸ I) := Fintype.ofFinite _
  let e := Fintype.equivFin (R ⧸ I)
  let π := Ideal.Quotient.mk I
  obtain ⟨v,hv⟩ := (Ideal.Quotient.mk_surjective (I := I)).hasRightInverse
  let y := v ∘ e.symm
  refine Module.Finite.mk (Submodule.fg_iff_exists_fin_generating_family.mpr ⟨_,y,
    spans_ring _ (subring_span hc y) ?_⟩)
  intro x
  refine ⟨y (e (π x)),Submodule.subset_span (Set.mem_range_self _),Ideal.Quotient.eq.mp ?_⟩
  unfold y
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact (hv (π x)).symm

theorem finite_over_closed (hc : ClosedAt S.toAddSubgroup)
    (h : maximalIdeal R ≤ (extended S).radical) : Module.Finite S R := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  haveI : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  exact finite_subring hc (Finite.of_surjective _ (Ideal.Quotient.factor_surjective hn))

end BUFM.PositiveBG.Deformation

end
end
