import CoreBatch10425
import CoreBatch10419
import CoreBatch10369
import CoreBatch00741
import CoreBatch10025
import CoreBatch10294
import CoreBatch10358
import CoreBatch10314


-- Positive.BothDirectionsOfTheSemistableSubspaceTestForTheComparison
section




/-! # Matching is equivalent to the numerical test with monodromy -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
variable {W : Type u} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [FiniteDimensional K V]

def filtered (i : R →ₐ[K] D) (l : L →ₐ[K] D) (Λ : ℤ → Set D)
    (f : ℤ → Submodule L (L ⊗[K] V)) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) : Prop :=
  letI := scalarRing i k
  ∃ d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W),
    (∀ x, d (push i x) = push (overGround i k) (e x)) ∧
    ∀ a x, x ∈ periodStep l Λ f a ↔ step Λ a (d x)

theorem matched {p : ℕ} {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {i : R →ₐ[K] D}
    {l : L →ₐ[K] D} {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (hd : ∀ a b, δ (a*b) = δ a * b + a * δ b)
    (hc : letI := scalarRing i k; constants δ φ (overGround i k) Λ)
    (ht : tests p δ φ i l Λ σ v)
    (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V))
    (inj : Function.Injective ψ) (add : ∀ x y, ψ (x+y) = ψ x + ψ y)
    (semi : ∀ a x, ψ (a • x) = σ a • ψ x)
    (rel : ∀ x, A (ψ x) = (p:K) • ψ (A x))
    (mono : Antitone f) (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    (hφ : ∀ x, value e (ψ x) = push φ (value e x))
    (hN : ∀ x, value e (A x) = diff δ (value e x))
    (H : filtered i l Λ f e) (C : Submodule K V) :
    weak v ψ A f C ↔ ∃ U, Matched e C U := by
  letI := scalarRing i k
  obtain ⟨d,he,hf⟩ := H
  have hb : Compatible φ (overGround i k) i Λ (transfer φ e) (periodStep l Λ f) e d :=
    ⟨he,fun _ ↦ e.apply_symm_apply _,hf⟩
  refine (ht V ψ A f inj add semi rel mono lo hi (transfer φ e)
    (transfer_add _ _) (transfer_on_base φ e ψ hφ)
    (transported δ e) (transported_add δ e) (transported_pure δ hd e A hN) C).trans ?_
  exact frame_criterion hc hb (fun _ ↦ e.apply_symm_apply _)

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ContinuousIntegralActionsFromCompatibleFiniteMonodromy
section


/-! # Continuous integral monodromy from finite local systems -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction PadicInt
open SinglePlace.BaseChange.LocalComparison.WD
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime]

structure FiniteMonodromy (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (ι : Type v) [Fintype ι] [DecidableEq ι] (p : ℕ) where
  r : ∀ n : ℕ, Γ →* Matrix ι ι (ZMod (p^n))
  lc : ∀ n i j, IsLocallyConstant fun g ↦ r n g i j
  compat : ∀ a b (e : a ≤ b) g i j,
    ZMod.castHom (pow_dvd_pow p e) _ (r b g i j) = r a g i j

namespace FiniteMonodromy
variable (T : FiniteMonodromy Γ ι p)

theorem ext_integral {x y : Matrix ι ι ℤ_[p]}
    (h : ∀ n : ℕ, (toZModPow n).mapMatrix x = (toZModPow n).mapMatrix y) : x = y := by
  ext i j
  exact ext_of_toZModPow.mp fun n ↦ congrArg (fun A ↦ A i j) (h n)

def entry (g : Γ) (i j : ι) : ℤ_[p] :=
  (TameCoordinate.padic_value (p:=p) (fun n ↦ T.r n g i j)
    (fun a b e ↦ T.compat a b e g i j)).choose

theorem value (g : Γ) (i j : ι) (n : ℕ) :
    toZModPow n (T.entry g i j) = T.r n g i j :=
  (TameCoordinate.padic_value (p:=p) (fun n ↦ T.r n g i j)
    (fun a b e ↦ T.compat a b e g i j)).choose_spec n

def liftMat (g : Γ) := Matrix.of (T.entry g)

theorem lift_spec (g : Γ) (n : ℕ) :
    (toZModPow n).mapMatrix (T.liftMat g) = T.r n g := by
  ext i j
  exact T.value g i j n

def action : Γ →* Matrix ι ι ℤ_[p] where
  toFun := T.liftMat
  map_one' := ext_integral fun n ↦ by rw [T.lift_spec,map_one,map_one]
  map_mul' g h := ext_integral fun n ↦ by
    rw [T.lift_spec,map_mul,map_mul,T.lift_spec,T.lift_spec]

theorem reduce (g : Γ) (n : ℕ) : (toZModPow n).mapMatrix (T.action g) = T.r n g :=
  T.lift_spec g n

theorem continuous (i j : ι) : Continuous fun g ↦ T.action g i j := by
  apply TameCoordinate.continuous_limit
  intro n
  change IsLocallyConstant fun g ↦ toZModPow n (T.entry g i j)
  simp_rw [T.value]
  exact T.lc n i j

end FiniteMonodromy
end BUFM.PositiveBG

end
end


-- Positive.DetectingFiniteMonodromyOnCirclesAndASection
section



/-! # Local constancy and determination by loops and a section -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime]

def generates (c : I → π.ker) := DenseRange (Subgroup.closure (Set.range c)).subtype

omit [TopologicalSpace Γ] in
theorem factor_section (s : G →* Γ) (hs : ∀ h, π (s h) = h) (g : Γ) :
    ∃ x : π.ker, g = x.val * s (π g) := by
  refine ⟨⟨g * (s (π g))⁻¹,?_⟩,by simp⟩
  rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]

theorem closed_equation {X A : Type*} [TopologicalSpace X] {f g : X → A}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsClosed {x | f x = g x} := by
  have he := (hf.prodMk hg).comp (fun z ↦ z.1 = z.2)
  simpa only [Function.comp_apply,eq_iff_iff,iff_true] using he.isClosed_fiber True

theorem detect {M : Type*} [Monoid M] (hc : generates c)
    (s : G →* Γ) (hs : ∀ h, π (s h) = h)
    {f g : Γ →* M} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (ha : ∀ k, f (s k) = g (s k)) (hb : ∀ i, f (c i).val = g (c i).val) : f = g := by
  have he : Set.EqOn (f.comp π.ker.subtype) (g.comp π.ker.subtype) (Set.range c) := by
    rintro _ ⟨i,rfl⟩
    exact hb i
  have eq (x : π.ker) : f x.val = g x.val := by
    apply DenseRange.induction_on (p := fun x : π.ker ↦ f x.val = g x.val) hc x
    · exact closed_equation (hf.comp_continuous continuous_subtype_val)
        (hg.comp_continuous continuous_subtype_val)
    · exact fun i ↦ MonoidHom.eqOn_closure he i.property
  ext x
  obtain ⟨a,h⟩ := factor_section s hs x
  rw [h,map_mul,map_mul,eq,ha]

end BUFM.PositiveBG.Based

end
end


-- Positive.IndependentFiniteLevelsWithAssignedFermatAndLoopActions
section


/-! # A single finite coefficient system with two prescribed restrictions -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}
variable [TopologicalSpace G] {s : G →* Γ} {B : I → Matrix ι ι ℤ}
    {A : FiniteMonodromy G ι p} {n : ℕ}

/-- A finite level has no transition maps to any of the other levels. -/
structure Level (s : G →* Γ) (c : I → π.ker) (B : I → Matrix ι ι ℤ)
    (A : FiniteMonodromy G ι p) (n : ℕ) where
  r : Γ →* Matrix ι ι (ZMod (p^n))
  locally : IsLocallyConstant r
  zero : ∀ h, r (s h) = A.r n h
  circle : ∀ i, r (c i).val = (Int.castRingHom _).mapMatrix (B i)

theorem unique_level (hs : ∀ h, π (s h) = h) (hc : generates c) :
    Subsingleton (Level s c B A n) := by
  constructor
  rintro ⟨r,hr,ha,hb⟩ ⟨t,ht,hu,hv⟩
  have e := detect hc s hs hr ht
    (fun g ↦ (ha g).trans (hu g).symm) (fun i ↦ (hb i).trans (hv i).symm)
  subst t
  rfl

def Level.reduce {m : ℕ} (T : Level s c B A n) (h : m ≤ n) : Level s c B A m where
  r := (ZMod.castHom (pow_dvd_pow p h) _).mapMatrix.toMonoidHom.comp T.r
  locally := T.locally.comp ((ZMod.castHom (pow_dvd_pow p h) _ :
    ZMod (p^n) →+* ZMod (p^m)).mapMatrix : Matrix ι ι _ → Matrix ι ι _)
  zero g := by
    rw [MonoidHom.comp_apply,T.zero]
    ext i j
    exact A.compat m n h g i j
  circle i := by
    rw [MonoidHom.comp_apply,T.circle]
    ext k l
    change (ZMod.castHom (pow_dvd_pow p h) _ : ZMod (p^n) →+* ZMod (p^m))
      ((Int.castRingHom _) (B i k l)) = (Int.castRingHom _) (B i k l)
    simp

end BUFM.PositiveBG.Based

end
end


-- Positive.AssemblingCompatibleMonodromyFromIndependentFiniteLevels
section


/-! # Compatibility forced by uniqueness at every finite level -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}
variable [TopologicalSpace G] {s : G →* Γ} {B : I → Matrix ι ι ℤ}
    {A : FiniteMonodromy G ι p} {n : ℕ}

structure Levels (s : G →* Γ) (c : I → π.ker) (B : I → Matrix ι ι ℤ)
    (A : FiniteMonodromy G ι p) where
  fibre : ∀ n, Level s c B A n

theorem unique_levels (hs : ∀ h, π (s h) = h) (hc : generates c)
    (X Y : Levels s c B A) : X = Y := by
  cases X with | mk x =>
    cases Y with | mk y =>
      have he : x = y := funext fun n ↦ (unique_level hs hc).elim (x n) (y n)
      rw [he]

theorem Levels.compat (X : Levels s c B A) (hs : ∀ h, π (s h) = h)
    (hc : generates c) {a b : ℕ} (h : a ≤ b) (g : Γ) :
    (ZMod.castHom (pow_dvd_pow p h) _).mapMatrix ((X.fibre b).r g) = (X.fibre a).r g := by
  have he := (unique_level hs hc).elim ((X.fibre b).reduce h) (X.fibre a)
  exact congrArg (fun T ↦ T.r g) he

def Levels.assemble (X : Levels s c B A) (hs : ∀ h, π (s h) = h)
    (hc : generates c) : FiniteMonodromy Γ ι p where
  r n := (X.fibre n).r
  lc n i j := (X.fibre n).locally.comp (fun M ↦ M i j)
  compat _ _ h g i j := congrArg (fun M ↦ M i j) (X.compat hs hc h g)

end BUFM.PositiveBG.Based

end
end


-- Positive.CentralizersAndPairingsAlongADenseFamilyOfLoops
section


/-! # Extending the geometric symmetries and the pairing -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}

variable {R : Type*} [CommRing R] {r : Γ →* Matrix ι ι R}

theorem on_centralizer (hc : generates c) (hr : IsLocallyConstant r)
    {a : Matrix ι ι R} (ha : ∀ i, r (c i).val * a = a * r (c i).val)
    (x : π.ker) : r x.val * a = a * r x.val := by
  have hl : IsLocallyConstant (fun x : π.ker ↦ r x.val) := hr.comp_continuous continuous_subtype_val
  apply DenseRange.induction_on (p := fun t : π.ker ↦ r t.val * a = a * r t.val) hc x
  · exact closed_equation (hl.comp (· * a)) (hl.comp (a * ·))
  · rintro ⟨t,e⟩
    change r t.val * a = a * r t.val
    induction e using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ha i
    | one => simp
    | mul x y _ _ hx hy =>
      simp only [Subgroup.coe_mul,map_mul]
      rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]
    | inv x _ hx =>
      have h := congrArg (fun z ↦ r x.val⁻¹ * z * r x.val⁻¹) hx
      simp only at h
      rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,mul_assoc,mul_assoc a,
        ← map_mul,mul_inv_cancel,map_one,mul_one] at h
      exact h.symm

theorem on_pairing (hc : generates c) (hr : IsLocallyConstant r)
    {Q : Matrix ι ι R} (ha : ∀ i, (r (c i).val)ᵀ * Q * r (c i).val = Q)
    (x : π.ker) : (r x.val)ᵀ * Q * r x.val = Q := by
  have hl : IsLocallyConstant (fun x : π.ker ↦ r x.val) := hr.comp_continuous continuous_subtype_val
  apply DenseRange.induction_on (p := fun t : π.ker ↦ (r t.val)ᵀ * Q * r t.val = Q) hc x
  · exact (hl.comp (fun M ↦ Mᵀ * Q * M)).isClosed_fiber Q
  · rintro ⟨t,e⟩
    change (r t.val)ᵀ * Q * r t.val = Q
    induction e using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ha i
    | one => simp
    | mul x y _ _ hx hy =>
      simp only [Subgroup.coe_mul,map_mul,transpose_mul]
      rw [← mul_assoc _ (r x.val) (r y.val),mul_assoc (r y.val)ᵀ _ Q,
        mul_assoc (r y.val)ᵀ _ (r x.val),hx]
      exact hy
    | inv x _ hx =>
      have h := congrArg (fun z ↦ (r x.val⁻¹)ᵀ * z * r x.val⁻¹) hx
      simp only at h
      rw [← mul_assoc,← mul_assoc,← transpose_mul,← map_mul,mul_inv_cancel,map_one,
        transpose_one,one_mul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] at h
      exact h.symm

end BUFM.PositiveBG.Based

end
end


-- Positive.CupProductsAndSymmetriesInTheIntegralLimit
section


/-! # Integral cup products and naturality from finite level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction PadicInt
open SinglePlace.BaseChange.LocalComparison.WD
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime]

namespace FiniteMonodromy

theorem pair_matrix {R : Type w} [CommRing R] (A J : Matrix ι ι R) (b : R)
    (h : ∀ x y : ι → R, (A *ᵥ x) ⬝ᵥ (J *ᵥ (A *ᵥ y)) = b * (x ⬝ᵥ (J *ᵥ y))) :
    Aᵀ * J * A = b • J := by
  ext i j
  specialize h (Pi.single i 1) (Pi.single j 1)
  rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    single_one_dotProduct,mulVec_single_one,transpose_apply,
    single_one_dotProduct,mulVec_single_one,transpose_apply] at h
  exact h

theorem redInt (n : ℕ) (J : Matrix ι ι ℤ) :
    (toZModPow (p:=p) n).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix J) =
      (Int.castRingHom (ZMod (p^n))).mapMatrix J := by
  rw [← RingHom.comp_apply,RingHom.mapMatrix_comp]
  exact congrArg (fun f : ℤ →+* ZMod (p^n) ↦ f.mapMatrix J) (Subsingleton.elim _ _)

variable (T : FiniteMonodromy Γ ι p)
theorem pairing (g : Γ) (J : Matrix ι ι ℤ) (b : ℤ_[p])
    (h : ∀ n (x y : ι → ZMod (p^n)), (T.r n g *ᵥ x) ⬝ᵥ
      ((Int.castRingHom _).mapMatrix J *ᵥ (T.r n g *ᵥ y)) =
      toZModPow n b * (x ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ y))) :
    (T.action g)ᵀ * (Int.castRingHom ℤ_[p]).mapMatrix J * T.action g =
      b • (Int.castRingHom ℤ_[p]).mapMatrix J := by
  apply ext_integral
  intro n
  have ht : (toZModPow n).mapMatrix (T.action g)ᵀ = (T.r n g)ᵀ :=
    congrArg Matrix.transpose (T.reduce g n)
  rw [map_mul,map_mul,ht,T.reduce,redInt,pair_matrix _ _ _ (h n)]
  rw [← redInt (p:=p) n J]
  ext i j
  exact (map_mul (toZModPow n) b _).symm

theorem intertwines (g : Γ) (A B : Matrix ι ι ℤ)
    (h : ∀ n, T.r n g * (Int.castRingHom _).mapMatrix A =
      (Int.castRingHom _).mapMatrix B * T.r n g) :
    T.action g * (Int.castRingHom ℤ_[p]).mapMatrix A =
      (Int.castRingHom ℤ_[p]).mapMatrix B * T.action g := by
  apply ext_integral
  intro n
  rw [map_mul,map_mul,T.reduce,redInt,redInt,h]

theorem integral (g : Γ) (A : Matrix ι ι ℤ)
    (h : ∀ n, T.r n g = (Int.castRingHom _).mapMatrix A) :
    T.action g = (Int.castRingHom ℤ_[p]).mapMatrix A := by
  apply ext_integral
  intro n
  rw [T.reduce,redInt,h]

end FiniteMonodromy
end BUFM.PositiveBG

end
end


-- Positive.FiniteArithmeticTransportOfTheCupProductAndSymmetries
section


/-! # Computing the similitude and the arithmetic symmetry action -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}
variable [TopologicalSpace G] {s : G →* Γ} {B : I → Matrix ι ι ℤ}
    {A : FiniteMonodromy G ι p} {n : ℕ}

theorem Level.centralizes (T : Level s c B A n) (hs : ∀ h, π (s h) = h)
    (hc : generates c) (g : Γ) {X Y : Matrix ι ι ℤ}
    (hY : ∀ i, B i * Y = Y * B i)
    (hA : A.r n (π g) * (Int.castRingHom _).mapMatrix X =
      (Int.castRingHom _).mapMatrix Y * A.r n (π g)) :
    T.r g * (Int.castRingHom _).mapMatrix X =
      (Int.castRingHom _).mapMatrix Y * T.r g := by
  let f := (Int.castRingHom (ZMod (p^n))).mapMatrix (m := ι)
  obtain ⟨x,hx⟩ := factor_section s hs g
  have he : T.r x.val * f Y = f Y * T.r x.val := by
    apply on_centralizer hc T.locally
    intro i
    change T.r (c i).val * f Y = f Y * T.r (c i).val
    rw [T.circle]
    exact (map_mul f _ _).symm.trans ((congrArg f (hY i)).trans (map_mul f _ _))
  have h : T.r g = T.r x.val * A.r n (π g) :=
    (congrArg T.r hx).trans (by rw [map_mul,T.zero])
  rw [h,mul_assoc,hA,← mul_assoc,he,mul_assoc]

omit [TopologicalSpace Γ] [TopologicalSpace G] [DecidableEq ι] in
theorem preserves {R : Type*} [CommRing R] {X Q : Matrix ι ι R}
    (h : Xᵀ * Q * X = Q) (u v : ι → R) :
    (X *ᵥ u) ⬝ᵥ (Q *ᵥ (X *ᵥ v)) = u ⬝ᵥ (Q *ᵥ v) := by
  rw [← vecMul_transpose X u, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, h]

theorem Level.cup (T : Level s c B A n) (hs : ∀ h, π (s h) = h)
    (hc : generates c) (g : Γ) {Q : Matrix ι ι ℤ}
    (hQ : ∀ i, (B i)ᵀ * Q * B i = Q) (x y : ι → ZMod (p^n)) :
    (T.r g *ᵥ x) ⬝ᵥ ((Int.castRingHom _).mapMatrix Q *ᵥ (T.r g *ᵥ y)) =
      (A.r n (π g) *ᵥ x) ⬝ᵥ
        ((Int.castRingHom _).mapMatrix Q *ᵥ (A.r n (π g) *ᵥ y)) := by
  let f := (Int.castRingHom (ZMod (p^n))).mapMatrix (m := ι)
  obtain ⟨z,hz⟩ := factor_section s hs g
  have he : (T.r z.val)ᵀ * f Q * T.r z.val = f Q := by
    apply on_pairing hc T.locally
    intro i
    rw [T.circle]
    change (f (B i))ᵀ * f Q * f (B i) = f Q
    have aux : (f (B i))ᵀ = f (B i)ᵀ := rfl
    rw [aux,← map_mul,← map_mul,hQ]
  have h : T.r g = T.r z.val * A.r n (π g) :=
    (congrArg T.r hz).trans (by rw [map_mul,T.zero])
  rw [h,← mulVec_mulVec,← mulVec_mulVec]
  exact preserves he _ _

end BUFM.PositiveBG.Based

end
end


-- Positive.PermutationActionsWhichAreLinearOnTheGeometricGenerators
section


/-! # The linear permutations of a finite free module -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}
variable [TopologicalSpace G] {s : G →* Γ} {B : I → Matrix ι ι ℤ}
    {A : FiniteMonodromy G ι p} {n : ℕ}


namespace Recovered
variable {R : Type w} [CommRing R] 

def matrices (ι : Type a) [Fintype ι] [DecidableEq ι] (R : Type w) [CommRing R] :
    Subgroup (Equiv.Perm (ι → R)) where
  carrier := {f | ∃ X : Matrix ι ι R, ∀ v, f v = X *ᵥ v}
  one_mem' := ⟨1,fun v ↦ (Matrix.one_mulVec v).symm⟩
  mul_mem' := by
    rintro f g ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A*B,fun v ↦ ?_⟩
    rw [Equiv.Perm.mul_apply,hB,hA,Matrix.mulVec_mulVec]
  inv_mem' := by
    rintro f ⟨A,hA⟩
    have hs : Function.Surjective A.mulVec := by
      intro x
      obtain ⟨y,rfl⟩ := f.surjective x
      exact ⟨y,(hA _).symm⟩
    obtain ⟨U,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mp hs
    refine ⟨U.inv,fun v ↦ ?_⟩
    obtain ⟨x,rfl⟩ := f.surjective v
    rw [Equiv.Perm.inv_apply_self,hA,Matrix.mulVec_mulVec,U.inv_val,Matrix.one_mulVec]

end Recovered
end BUFM.PositiveBG.Based

end
end


-- Positive.LocalConstancyPropagatesLinearityToAllDeckTransformations
section


/-! # Linearity from one section and a dense family of geometric generators -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}
variable [TopologicalSpace G] {s : G →* Γ} {B : I → Matrix ι ι ℤ}
    {A : FiniteMonodromy G ι p} {n : ℕ}


namespace Recovered
variable {R : Type w} [CommRing R] 

omit [TopologicalSpace G] in
theorem everywhere {H : Type*} [Group H] (r : Γ →* H)
    (hr : IsLocallyConstant r) (D : Subgroup H)
    (hs : ∀ h, π (s h) = h) (hc : generates c)
    (ha : ∀ k, r (s k) ∈ D) (hb : ∀ i, r (c i).val ∈ D) :
    ∀ g, r g ∈ D := by
  have h : Subgroup.closure (Set.range c) ≤ D.comap (r.comp π.ker.subtype) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact hb i
  have h₁ (x : π.ker) : r x.val ∈ D := by
    apply DenseRange.induction_on (p:=fun x : π.ker ↦ r x.val ∈ D) hc x
    · have ht : IsLocallyConstant (fun x : π.ker ↦ r x.val ∈ D) := (hr.comp_continuous continuous_subtype_val).comp (fun g ↦ g ∈ D)
      simpa only [Function.comp_apply,eq_iff_iff,iff_true] using ht.isClosed_fiber True
    exact fun i ↦ h i.property
  intro g
  obtain ⟨x,hx⟩ := factor_section s hs g
  rw [hx,map_mul]
  exact D.mul_mem (h₁ _) (ha _)

end Recovered
end BUFM.PositiveBG.Based

end
end


-- Positive.TheFiniteMatrixRepresentationRecoveredFromItsPermutations
section


/-! # The action on one coordinate frame determines all finite matrices -/
noncomputable section
namespace BUFM.PositiveBG.Based
open Matrix Module Primes Reduction Filter
open scoped Classical
universe u v w a
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000

variable {G : Type u} [Group G] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* G} {I : Type w} {c : I → π.ker}
    {ι : Type a} [Fintype ι] [DecidableEq ι]
    {p : ℕ}
variable [TopologicalSpace G] {s : G →* Γ} {B : I → Matrix ι ι ℤ}
    {A : FiniteMonodromy G ι p} {n : ℕ}


namespace Recovered
variable {R : Type w} [CommRing R] 

def columns (f : Equiv.Perm (ι → R)) : Matrix ι ι R :=
  Matrix.of fun i j ↦ f (Pi.single j 1) i

theorem columns_of_matrix {f : Equiv.Perm (ι → R)} {X : Matrix ι ι R}
    (h : ∀ v, f v = X *ᵥ v) : columns f = X := by
  ext i j
  simp [columns,h,Matrix.mulVec_single_one]

theorem level (r : Γ →* Equiv.Perm (ι → ZMod (p^n))) (hr : IsLocallyConstant r)
    (hs : ∀ h, π (s h) = h) (hc : generates c)
    (ha : ∀ k v, r (s k) v = A.r n k *ᵥ v)
    (hb : ∀ i v, r (c i).val v = (Int.castRingHom (ZMod (p^n))).mapMatrix (B i) *ᵥ v) :
    ∃ Y : Level s c B A n, ∀ g v, r g v = Y.r g *ᵥ v := by
  have h := everywhere r hr (matrices ι _) hs hc
    (fun k ↦ ⟨_,ha k⟩) (fun i ↦ ⟨_,hb i⟩)
  have he (g : Γ) (v) : r g v = columns (r g) *ᵥ v := by
    obtain ⟨X,hX⟩ := h g
    rw [columns_of_matrix hX,hX]
  let Rₐ : Γ →* Matrix ι ι (ZMod (p^n)) := {
    toFun g := columns (r g)
    map_one' := columns_of_matrix (fun v ↦ by rw [map_one,Matrix.one_mulVec]; rfl)
    map_mul' g k := columns_of_matrix (fun v ↦ by
      rw [map_mul,Equiv.Perm.mul_apply,he k,he g,Matrix.mulVec_mulVec]) }
  exact ⟨⟨Rₐ,hr.comp columns,fun k ↦ columns_of_matrix (ha k),
    fun i ↦ columns_of_matrix (hb i)⟩,he⟩

end Recovered
end BUFM.PositiveBG.Based

end
end


-- Positive.TheLocallyConstantPermutationOnTheGenericFibreOfAnyCover
section




/-! # Locally constant permutations on a marked geometric fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix
variable {C : PointedLine L m} {Y : CoverOn (chosen L m)} {X : Type u}

def permutations (C : PointedLine L m) (j : X ≃ (fibre (chosen L m)).obj Y) :
    C.Γ →* Equiv.Perm X where
  toFun g := j.symm.permCongr (MulAction.toPerm (C.identify g))
  map_one' := by
    ext x
    change j.symm (C.identify 1 • j x) = x
    rw [map_one,one_smul,j.symm_apply_apply]
  map_mul' g h := by
    ext x
    change j.symm (C.identify (g*h) • j x) = j.symm (C.identify g • j (j.symm (C.identify h • j x)))
    rw [map_mul,MulAction.mul_smul,j.apply_symm_apply]

theorem permutations_apply (j : X ≃ (fibre (chosen L m)).obj Y) (g : C.Γ) (x : X) :
    j (permutations C j g x) = C.identify g • j x :=
  j.apply_symm_apply _

theorem permutations_lc [Finite X] (j : X ≃ (fibre (chosen L m)).obj Y) :
    IsLocallyConstant (permutations C j) := by
  apply Path.constant_if_separated _ (fun g : Equiv.Perm X ↦ fun x ↦ j (g x))
  · intro g h e
    exact Equiv.ext fun x ↦ j.injective (congrFun e x)
  intro x
  simp only [permutations_apply]
  apply (IsLocallyConstant.iff_continuous _).mpr
  exact C.identify.continuous.smul continuous_const

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E340
section


/-! # Scalar extension of the two integral identities -/
noncomputable section
namespace BUFM.PositiveBG.FiniteMonodromy
open Matrix
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 380000
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

variable {R : Type w} [CommRing R]

omit [DecidableEq ι] in
theorem form_on_vectors {M J : Matrix ι ι R} {b : R}
    (h : Mᵀ * J * M = b • J) (x y : ι → R) :
    (M *ᵥ x) ⬝ᵥ (J *ᵥ (M *ᵥ y)) = b * (x ⬝ᵥ (J *ᵥ y)) := by
  rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    h,smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]

theorem extend_integer (f : ℤ_[p] →+* R) (J : Matrix ι ι ℤ) :
    f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix J) =
      (Int.castRingHom R).mapMatrix J := by
  rw [← RingHom.comp_apply,RingHom.mapMatrix_comp]
  exact congrArg (fun g : ℤ →+* R ↦ g.mapMatrix J) (Subsingleton.elim _ _)

theorem extend_scale (f : ℤ_[p] →+* R) (b : ℤ_[p]) (J : Matrix ι ι ℤ_[p]) :
    f.mapMatrix (b • J) = f b • f.mapMatrix J := by
  ext i j
  exact map_mul f b (J i j)

theorem extend_transpose (f : ℤ_[p] →+* R) (M : Matrix ι ι ℤ_[p]) :
    f.mapMatrix Mᵀ = (f.mapMatrix M)ᵀ := rfl
end BUFM.PositiveBG.FiniteMonodromy
end
end


-- Extended755.E341
section


/-! # Detection and reduction of the two rational matrix identities -/
noncomputable section
namespace BUFM.PositiveBG.FiniteMonodromy
open Matrix
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 380000
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- The embedding of the lattice detects both matrix identities. -/
theorem rational_test {A B : Matrix ι ι ℤ_[p]} :
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A =
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix B ↔ A = B := by
  exact (Matrix.map_injective (m:=ι) (n:=ι)
    (IsFractionRing.injective ℤ_[p] ℚ_[p])).eq_iff

variable (T : FiniteMonodromy Γ ι p)

def rationalAction (g : Γ) : Matrix ι ι ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (T.action g)

theorem rational_intertwining (g : Γ) (A B : Matrix ι ι ℤ) :
    T.rationalAction g * (Int.castRingHom _).mapMatrix A =
      (Int.castRingHom _).mapMatrix B * T.rationalAction g ↔
    ∀ n, T.r n g * (Int.castRingHom _).mapMatrix A =
      (Int.castRingHom _).mapMatrix B * T.r n g := by
  have e := @rational_test ι _ _ p _
    (T.action g * (Int.castRingHom ℤ_[p]).mapMatrix A)
    ((Int.castRingHom ℤ_[p]).mapMatrix B * T.action g)
  rw [map_mul,map_mul,extend_integer,extend_integer] at e
  refine e.trans ⟨?_,T.intertwines g A B⟩
  intro h n
  have hn := congrArg (PadicInt.toZModPow n).mapMatrix h
  rw [map_mul,map_mul,T.reduce,extend_integer,extend_integer] at hn
  exact hn
end BUFM.PositiveBG.FiniteMonodromy
end

noncomputable section
namespace BUFM.PositiveBG.FiniteMonodromy
open Matrix
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 380000
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

variable (T : FiniteMonodromy Γ ι p)

theorem rational_pairing (g : Γ) (J : Matrix ι ι ℤ) (b : ℤ_[p]) :
    (T.rationalAction g)ᵀ * (Int.castRingHom _).mapMatrix J * T.rationalAction g =
      (algebraMap ℤ_[p] ℚ_[p] b) • (Int.castRingHom ℚ_[p]).mapMatrix J ↔
    ∀ n (x y : ι → ZMod (p^n)), (T.r n g *ᵥ x) ⬝ᵥ
      ((Int.castRingHom _).mapMatrix J *ᵥ (T.r n g *ᵥ y)) =
      PadicInt.toZModPow n b * (x ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ y)) := by
  have e := @rational_test ι _ _ p _
    ((T.action g)ᵀ * (Int.castRingHom ℤ_[p]).mapMatrix J * T.action g)
    (b • (Int.castRingHom ℤ_[p]).mapMatrix J)
  rw [map_mul,map_mul,extend_transpose,extend_scale,extend_integer] at e
  refine e.trans ⟨?_,T.pairing g J b⟩
  intro h n
  have hn := congrArg (PadicInt.toZModPow n).mapMatrix h
  rw [map_mul,map_mul,extend_transpose,extend_scale,T.reduce,extend_integer] at hn
  exact form_on_vectors hn
end BUFM.PositiveBG.FiniteMonodromy
end
end


-- Positive.TheTatePeriodOnEveryArithmeticDecompositionGroup
section




/-! # The rational cyclotomic period over every local decomposition group -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]


open OrderedFlag

def LocalTate (Φ : RationalTheory.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    (v : atPrime K p) (w : RootIdeal K) (hw : Above w v.val),
    let Z := Φ.atPlace v w hw
    ∃ t : Z.Rˣ, ∀ g : decomp w, Z.σ g t.val =
      algebraMap ℚ_[p] Z.R (algebraMap ℤ_[p] ℚ_[p] (epsilon K p g.val).val) * t.val

theorem localTate {B : Models} (h : Valid B) : LocalTate (theory.{u} B h) := by
  intro p _ K _ _ z w hw
  let v : PointAt K p := ⟨z.val,w,(not_iff_not.mp Primes.below_ne).mpr z.property,hw⟩
  let d := position v
  obtain ⟨t,ht⟩ := (h p).period
  let u := Units.map (copy.{u} ℚ_[p] (B p).R).symm.toAlgHom.toMonoidHom t
  refine ⟨u,fun g ↦ ?_⟩
  have hh := ht (d.lift g)
  rw [d.cyclotomic] at hh
  exact ULift.ext _ _ hh

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.WeakAdmissibilityOfTheWholeRationalPrimeFieldFibre
section


/-! # Transport of weak admissibility to the character lines before taking powers -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

open PositiveBG.AtCoefficient.Origin.PrimeFiltration
variable {p : ℕ} [Fact p.Prime] (q : E ≃+* ℚ_[p])

structure Admissible (h : ℕ) (T : ℤ → Submodule ℚ_[p] (W → ℚ_[p]))
    (Φ : (W → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p])) : Prop where
  total : degree h T LinearMap.id = (LinearMap.det Φ).valuation
  subobject : ∀ (J : Type u) [Fintype J]
    (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p]))
    (ψ : (J → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])),
    Function.Injective u → Φ.comp u = u.comp ψ →
      degree h T u ≤ (LinearMap.det ψ).valuation

variable {T : ℤ → Submodule ℚ_[p] (W → ℚ_[p])} {h : ℕ}
    {Φ : (W → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p])}
    {φ : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p])}

omit [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I] in
theorem Admissible.transport (hc : Admissible h T Φ)
    (e : (I → ℚ_[p]) ≃ₗ[ℚ_[p]] (W → ℚ_[p]))
    (hs : ∀ j, (T j).comap e.toLinearMap = step p w j)
    (he : Φ.comp e.toLinearMap = e.toLinearMap.comp φ) :
    Admissible h (step p w) φ := by
  constructor
  · have hdet : LinearMap.det Φ = LinearMap.det φ := by
      have hi := LinearMap.det_conj φ e
      rw [← LinearMap.comp_assoc,← he,LinearMap.comp_assoc,LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self] at hi
      exact hi
    change hodge (p:=p) h w LinearMap.id = _
    rw [← degree_whole e hs,hc.total,hdet]
  · intro J _ u ψ hinj hφ
    have ht : Φ.comp (e.toLinearMap.comp u) = (e.toLinearMap.comp u).comp ψ := by
      rw [← LinearMap.comp_assoc,he,LinearMap.comp_assoc,hφ,LinearMap.comp_assoc]
    have h' := hc.subobject J _ ψ (e.injective.comp hinj) ht
    rw [degree_embedding e hs] at h'
    exact h'

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end
