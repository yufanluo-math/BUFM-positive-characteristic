import CoreBatch10250
import CoreBatch00743
import CoreBatch00209
import CoreBatch10240
import CoreBatch00738
import Positive.HodgeFiniteness


-- Positive.DeterminantPrecision
section



/-! # Adic continuity of the determinant and of the finite determinant correction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

omit [NumberField K] in
theorem det_precision (h : ∀ n, IsLocallyConstant (modLevel s n)) :
    IntegralChar (GeneralLinearGroup.det.comp s) := by
  intro n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (h n) x] with y hy
  apply Units.ext
  let f := truncate R n
  change f (s y).val.det = f (s x).val.det
  rw [RingHom.map_det,RingHom.map_det]
  exact congrArg Matrix.det hy

omit [NumberField K] in
theorem correction_precision (h : ∀ n, IsLocallyConstant (modLevel s n)) (b : ℕ) :
    IntegralChar (repair s b) := by
  intro n
  simp only [repair_apply,map_inv,map_pow]
  exact (det_precision h n).comp fun x ↦ (x^b)⁻¹

theorem SeedConditions.repair_by (h : SeedConditions κ r₁)
    (hb : ∃ b, τ = repair r₁ b) (hf : (Set.range τ).Finite) :
    SeedConditions κ (twist r₁ τ) := by
  obtain ⟨b,rfl⟩ := hb
  exact h.twist_by (finite_suitable κ ((correction_precision h.model.reductions b).finite_lc hf))

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ProjectiveCorrection
section



/-! # Both dyadic corrections preserve the conditions on the auxiliary Galois representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

omit [NumberField K] [IsDomain R] [IsDiscreteValuationRing R] in
theorem quotient_twist (μ γ : GK K →* Rˣ) (s : GK K →* GL ι R) :
    twist s (μ / γ) = twist (twist s μ) γ⁻¹ := by
  ext x : 1
  apply Units.ext
  change ((μ / γ) x).val • (s x).val =
    (γ⁻¹ x).val • ((μ x).val • (s x).val)
  rw [MonoidHom.div_apply,div_eq_inv_mul,MonoidHom.inv_apply,Units.val_mul,smul_smul]

theorem SeedConditions.projective (h : SeedConditions κ r₁) (hμ : Suitable κ τ)
    {a : GK K →* (ResidueField V.D)ˣ} (ha : IsLocallyConstant a) :
    SeedConditions κ (twist r₁ (τ / corrector a τ)) := by
  rw [quotient_twist]
  have hc : IsLocallyConstant (corrector a τ)⁻¹ :=
    (corrector_lc ha hμ.adic.residue_lc).comp (fun x ↦ x⁻¹)
  exact (h.twist_by hμ).twist_by (finite_suitable _ hc)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CorrectedDyadicSeed
section


/-! # Transferring the Galois conditions from the Hodge-normalized dyadic representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

theorem normalized_seed {a : GK K →* (ResidueField V.D)ˣ} (ha : IsLocallyConstant a)
    (hμ : IntegralChar τ) (h : SeedConditions κ (twist r₁ τ))
    {χ : GK K →* V.Dˣ} (hb : ∃ b, χ = repair (twist r₁ (τ / corrector a τ)) b)
    (hf : (Set.range χ).Finite) (P : GL ι V.D) :
    SeedConditions κ (rebasis P (twist (twist r₁ (τ / corrector a τ)) χ)) ∧
    IsLocallyConstant (corrector a τ) ∧ IsLocallyConstant χ := by
  have hc := corrector_lc ha hμ.residue_lc
  have hi : IsLocallyConstant (corrector a τ)⁻¹ := hc.comp (fun x ↦ x⁻¹)
  have h₀ : SeedConditions κ (twist r₁ (τ / corrector a τ)) := by
    rw [quotient_twist]
    exact h.twist_by (finite_suitable _ hi)
  refine ⟨(h₀.repair_by hb hf).frame P,hc,?_⟩
  obtain ⟨b,rfl⟩ := hb
  exact (correction_precision h₀.model.reductions b).finite_lc hf

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FiniteChange
section


/-! # Keeping track of the finite order change in the automorphic parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

def FiniteChange (s r : GK K →* GL ι R) : Prop :=
  ∃ (P : GL ι R) (χ : GK K →* Rˣ), IsLocallyConstant χ ∧ r = rebasis P (twist s χ)

omit [NumberField K] [IsDomain R] [IsDiscreteValuationRing R] in
theorem finite_change {a : GK K →* Rˣ} (ha : IsLocallyConstant a)
    (ht : IsLocallyConstant θ) (s : GK K →* GL ι R) (μ : GK K →* Rˣ) (P : GL ι R) :
    FiniteChange (twist s μ) (rebasis P (twist (twist s (μ / a)) θ)) := by
  have hi : IsLocallyConstant a⁻¹ := ha.comp (fun x ↦ x⁻¹)
  refine ⟨P,θ * a⁻¹,ht.mul hi,?_⟩
  rw [quotient_twist]
  congr 1
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change (θ x).val • ((a⁻¹ x).val • (twist s μ x).val) = ((θ*a⁻¹) x).val • (twist s μ x).val
  rw [MonoidHom.mul_apply,Units.val_mul,smul_smul]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DyadicNormalized
section



/-! # Matching the dyadic lattice and retaining its local data -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Dwork.Matching
variable {Γ N : Type u} [Group Γ] [Field N] [NumberField N] (t : SignedSource Γ (D.conjugate c))
    {a : GK N →* Γ} {x : Γ} {j : GK N →* D.A} {σ : GK N →* GK N}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    (f : ResidueField U.D.D →+* ResidueField R.D)

open Dwork.Correction SinglePlace AtCoefficient
variable [CharP (ResidueField R.D) 2]
    {D₀ : System (component t) (Rows (D.JAny × Fin n) O) (ResidueField R.D)}
    {r₀ : GK N →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK N →* R.Dˣ}
set_option synthInstance.maxHeartbeats 240000

omit [NumberField M] in
theorem dyadic_normalized [Unique O]
    (d : Lift D₀ (Y.want t f) a x)
    (he : ∀ g, t.sign (a g) = 1) (hc : t.sign x = -1) (hh : t.part x = 1)
    (hp : ∀ g, t.part (a g) = j g)
    (hs : ∀ g, x * a g = a (σ g) * x)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) = D₀.mat (a g))
    (hJ : GeneralLinearGroup.map (residue R.D) q = D₀.mat x)
    (hJ' : q.valᵀ = q.val) (h : Equation σ r₀ q ν)
    (hw : ∀ g, μ (σ g) * μ g * ν g = θ g)
    (hf : (Set.range θ).Finite)
    (hd : (Set.range (GeneralLinearGroup.det.comp (Dwork.Correction.twist r₀ μ))).Finite)
    (hm : IntegralChar μ)
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions κ (Dwork.Correction.twist r₀ μ)) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∃ (r : GK N →* GL (Rows (D.JAny × Fin n) O) R.D)
      (B : GL (Rows (D.JAny × Fin n) O) R.D),
      OriginLattice (D.modelAny P) (D.conjugate c) 1 f j σ r B ∧
      SeedConditions κ r ∧ FiniteChange (Dwork.Correction.twist r₀ μ) r := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨L,χ,B,hb,hχ,ho⟩ := Y.dyadic_origin_with_det t f d he hc hh hp hs hW hJ hJ' h hw hf hd
  obtain ⟨hr,hl,hu⟩ := normalized_seed d.cont hm h₀ hb hχ L
  exact ⟨_,B,ho,hr,finite_change hl hu _ _ L⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.InitialPeriods
section




/-! # Initial Galois conditions from the local comparison at p and a single-block place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

open CutAt
variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {W : FieldView L K}

structure InitialPeriods (j : FractionRing V.D →+* E)
    (κ : ℤ_[p] →+* V.D) (r₁ : GK K →* GL ι V.D) : Prop where
  steinberg : SteinbergModel p r₁
  finite : FiniteRamification r₁
  periods : ∀ v : atPrime K p, ∀ w, Above w v.val →
    Nonempty (SteinbergInput j κ r₁ w 1)

theorem InitialPeriods.seed [Nonempty ι] [CharZero V.D]
    (a : InitialPeriods j κ r₁) (W : FieldView L K) (hf : SinglePrime.FullInertia L p) :
    SeedConditions κ r₁ := by
  have hc : IsLocallyConstant (1 : GK K →* V.Dˣ) := IsLocallyConstant.const _
  exact ⟨a.steinberg,a.finite,steinberg_ordinary W hf (Coefficient.injective κ) a.periods
    (finite_shift _ hc)⟩

omit [NumberField K] [Fact p.Prime] in
theorem twist_pair (T : GK K →* GL ι V.D) (μ τ : GK K →* V.Dˣ) :
    twist (twist T μ) τ = twist T (μ*τ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change (τ g).val • ((μ g).val • (T g).val) = ((μ*τ) g).val • _
  rw [smul_smul,MonoidHom.mul_apply,Units.val_mul,mul_comm]

theorem InitialPeriods.dyadic [Nonempty ι] [CharZero V.D] {μ : GK K →* V.Dˣ}
    (a : InitialPeriods j κ (twist r₁ μ)) (W : FieldView L K) (hf : SinglePrime.FullInertia L p)
    (hp : p = 2) (m : ℤ) :
    SeedConditions κ (twist r₁ (μ * cyclicPower K κ m)) := by
  rw [← twist_pair]
  exact (a.seed W hf).twist_by (dyadic_suitable hp κ m)


end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ShiftedLabels
section



/-! # The Tate correction on the normalized character -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


open PositiveBG.AtCoefficient IsLocalRing
variable {G R : Type u} [Group G] [TopologicalSpace G] [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {χ : G →* Rˣ}
    {S : Set G}

open Matrix Dwork.Correction
variable {X : Frobenius K G R Ω} {a b : (K →ₐ[ℚ] Ω) → ℤ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {T : G →* GL ι R}
    {μ ν θ : G →* Rˣ} {σ : G → G} {P : GL ι R}

open Reduction Fermat
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} 
    {κ : ℤ_[p] →+* V.D} {ξ₀ : GK K →* V.Dˣ}
    {Y : Frobenius K (GK K) V.D Ω}

omit [NumberField K] in
theorem corrected_precision (h : IntegralChar ξ₀) (b : ℕ) :
    IntegralChar (ξ₀ * cyclicPower K κ (-(b:ℤ))) := by
  intro n
  simp only [MonoidHom.mul_apply,map_mul]
  exact (h n).mul (cyclic_lc κ (-(b:ℤ)) n)

omit [IsAlgClosed Ω] [DecidableEq ι] in
theorem center_label {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {u : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ}
    (h : Label Y ξ₀ (fun φ ↦ shift (u φ) s))
    (hc : Label Y (cyclicPower K κ (-1)) (fun _ ↦ -1)) (b : ℕ) :
    Label Y (ξ₀ * cyclicPower K κ (-(b:ℤ))) (fun φ ↦ Fermat.center (u φ) s b) := by
  have ht : cyclicPower K κ (-(b:ℤ)) = (cyclicPower K κ (-1)) ^ b := by
    ext g : 1
    change weight κ g ^ (-(b:ℤ)) = (weight κ g ^ (-1:ℤ)) ^ b
    rw [zpow_neg,zpow_natCast,zpow_neg_one,inv_pow]
  rw [ht]
  have e : (fun φ ↦ Fermat.center (u φ) s b) =
      (fun φ ↦ shift (u φ) s) + b • (fun _ ↦ (-1:ℤ)) := by
    ext
    simp [Fermat.center,sub_eq_add_neg]
  rw [e]
  exact h.mul (hc.pow b)
end BUFM.Dwork.Hecke

end
end
