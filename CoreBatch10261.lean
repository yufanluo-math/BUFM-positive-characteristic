import CoreBatch10259
import CoreBatch10256
import CoreBatch10255
import CoreBatch00743
import BUFM.SplitFrobenius
import CoreBatch00741


-- Positive.DyadicFromPeriods
section



/-! # The dyadic fibre before the centering Tate twist -/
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

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000

variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

omit [NumberField M] [NumberField N] [NumberField H] in
theorem of_standard_periods [Unique O] (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    {Ω : Type u} [Field Ω] [CharZero Ω] {n₀ m₀ : ℕ} [NeZero n₀]
    {S : Rows (D.JAny × Fin n) O → ZMod n₀}
    {u : (K →ₐ[ℚ] Ω) → (ZMod n₀)ˣ}
    {X : Dwork.Hecke.Frobenius K (GK K) R.D Ω}
    (hz : ∑ i, S i = 0) (hin : Function.Injective S) (ho : Odd n₀)
    (hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*m₀+1)
    (ht : Dwork.Hecke.Label X (GeneralLinearGroup.det.comp r₀)
      (fun φ ↦ ∑ a, Dwork.Fermat.hodgeAt (u φ) S a))
    (hu : Dwork.Hecke.Label X μ (fun φ ↦ Dwork.Fermat.shift (u φ) S))
    (hε : Dwork.Hecke.Label X (cyclicPower K b.κ (-1)) (fun _ ↦ -1))
    (hp : p = 2) (hf : SinglePrime.FullInertia F p) (W : FieldView F K)
    (hm : IntegralChar μ)
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          InitialPeriods e b.κ (Dwork.Correction.twist r₀ μ)) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Fields Y I' Q' W' a'.enter σ' ∧
      ∃ (v : GK K →* GL (Rows (D.JAny × Fin n) O) R.D)
      (B : GL (Rows (D.JAny × Fin n) O) R.D),
      OriginLattice (D.modelAny P) (D.conjugate c) 1 b.f a'.enter σ' v B ∧
      SeedConditions b.κ v ∧ FiniteChange (Dwork.Correction.twist r₀ (μ * cyclicPower K b.κ (-(m₀:ℤ)))) v := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  letI : Nonempty (Rows (D.JAny × Fin n) O) := Fintype.card_pos_iff.mp (by omega)
  exact a.of_infinity_types a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht
    (Dwork.Hecke.center_label hu hε m₀) (Dwork.Hecke.corrected_precision hm m₀)
    (h₀.dyadic W hf hp (-(m₀:ℤ)))


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OddFromPeriods
section




/-! # Ordinary symplectic point after the half Tate shift -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]


variable [CharZero R.D] {E : Type u} [Field E] {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

theorem odd_from_periods (hp : p ≠ 2) (hn₀ : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p)
    (hr : RealBase L) (hn : Nonreal N) (hd : Module.finrank L N = 2)
    (ha : (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (ht : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x)
    (b : CoefficientsAt Y R) (m : OddIsometry P c W b.f b.κ w J)
    (h₀ : letI := matrixOrder (doubles V)
          InitialPeriods e b.κ (w.comp Q.emb)) :
    letI := matrixOrder (doubles V)
    ∃ (σ : GK N →* GK N) (B : GL (doubles V) R.D) (x : GK L)
      (t : Isobaric.PrincipalRoot
        (seedFactor b.f (oddFactorAny V) ((fullMap V).comp W.emb) / oddPower V L b.κ)),
      (∀ y, Q.emb (σ y) * x = x * Q.emb y) ∧
      Fields Y (W.tower Q) Q W (fromCM V W Q) σ ∧
      OriginLattice ((full V p).modelAny P) ((full V p).conjugate c) (oddFactorAny V) b.f
        (fromCM V W Q) σ ((twist (rebasis B w) t.r).comp Q.emb) (rebasis B w x * congruent B J) ∧
      SeedConditions b.κ ((twist (rebasis B w) t.r).comp Q.emb) := by
  letI := matrixOrder (doubles V)
  letI : Nonempty (doubles V) := ⟨Sum.inl (QuotientGroup.mk (1 : (full V p).A),⟨0,by omega⟩)⟩
  obtain ⟨x,ψ,σ,hx,he,hs,a⟩ := Y.odd_first_field hp hc hr hn hd ha ht
  obtain ⟨B,m'⟩ := m.integral
  obtain ⟨t,h₁,h₂⟩ := m'.normalized hp hx he hs ((h₀.seed (W.tower Q) hf).frame B)
  exact ⟨σ,B,x,t,hs,a,h₁,h₂⟩


end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.Centering
section



/-! # Removing the central twist and recovering conjugate self-duality -/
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

variable {L : Type u} [Field L] [NumberField L] [Algebra L K] 
    {Q : FieldView L K} {σ : GK K →* GK K} {x : GK L}
    {m n : ℕ} {δ ξ : GK K →* V.Dˣ} {r₂ : GK K →* GL ι V.D}
    {P : GL ι V.D}

structure Centering (κ : ℤ_[p] →+* V.D) (σ : GK K →* GK K)
    (n : ℕ) (δ ξ : GK K →* V.Dˣ) : Prop where
  fixed : ∀ g, ξ (σ g) = ξ g
  square : ∀ g, ξ g ^ 2 = δ g / cyclicPower K κ ((n:ℤ)-1) g
  odd : p ≠ 2 → ∀ g, residue V.D (ξ g).val = 1
  dyadic : p = 2 → ∃ m : ℕ, n = 2*m + 1 ∧ ξ = cyclicPower K κ (-(m:ℤ))

omit [NumberField K] in
theorem Centering.csd (h : Centering κ σ (Fintype.card ι) δ ξ)
    (hr : Equation σ r₁ P δ) :
    Equation σ (twist r₁ ξ⁻¹) P (cyclicPower K κ ((Fintype.card ι : ℤ)-1)) := by
  have he (g : GK K) : ξ⁻¹ (σ g) * ξ⁻¹ g * δ g = cyclicPower K κ ((Fintype.card ι : ℤ)-1) g := by
    rw [MonoidHom.inv_apply,MonoidHom.inv_apply,h.fixed,← pow_two,inv_pow,h.square,
      inv_div,div_mul_cancel]
  have hu : scale 1 P = P := Units.ext (show (1 : V.D) • P.val = P.val from one_smul _ _)
  simpa only [hu] using hr.twist he 1

omit [NumberField K] [Fact p.Prime] in
theorem uncenter (h : FiniteChange (twist r₁ ξ) r₂) :
    FiniteChange r₁ (twist r₂ ξ⁻¹) := by
  obtain ⟨B,θ,hθ,rfl⟩ := h
  refine ⟨B,θ,hθ,?_⟩
  rw [twist_re,twist_pair,twist_pair,show ξ * (θ * ξ⁻¹) = θ by
    ext g : 1
    simp [_root_.mul_left_comm (ξ g)]]


end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CentralPowers
section


/-! # The two normalized square roots on a CM group -/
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

variable {L : Type u} [Field L] [NumberField L] [Algebra L K] 
    {Q : FieldView L K} {σ : GK K →* GK K} {x : GK L}
    {m n : ℕ} {δ ξ : GK K →* V.Dˣ} {r₂ : GK K →* GL ι V.D}
    {P : GL ι V.D}

theorem power_pull (Q : FieldView L K) (κ : ℤ_[p] →+* V.D) (m : ℤ) (y : GK K) :
    cyclicPower L κ m (Q.emb y) = cyclicPower K κ m y := by
  change weight κ (Q.emb y) ^ m = weight κ y ^ m
  rw [weight,weight,Q.cyclotomic]

omit [Fact (Nat.Prime p)] [NumberField K] [NumberField L] in
theorem power_fixed (hs : ∀ y, Q.emb (σ y) * x = x * Q.emb y)
    (f : GK L →* V.Dˣ) (g : GK K) : f (Q.emb (σ g)) = f (Q.emb g) := by
  apply mul_right_cancel (b := f x)
  rw [← map_mul,hs,map_mul,mul_comm]

theorem dyadic_centering (hp : p = 2) (hs : ∀ y, Q.emb (σ y) * x = x * Q.emb y)
    (hc : n = 2*m + 1) :
    Centering κ σ n 1 (cyclicPower K κ (-(m:ℤ))) := by
  refine ⟨?_,?_,fun h ↦ (h hp).elim,fun _ ↦ ⟨m,hc,rfl⟩⟩
  · intro g
    rw [← power_pull Q,← power_pull Q]
    exact power_fixed hs _ _
  intro g
  rw [show (n:ℤ)-1 = (m:ℤ)*2 by omega,MonoidHom.one_apply,one_div]
  change (weight κ g ^ (-(m:ℤ))) ^ 2 = (weight κ g ^ ((m:ℤ)*2))⁻¹
  rw [zpow_mul,zpow_neg,zpow_ofNat,inv_pow]

theorem odd_centering {δ₀ : GK L →* V.Dˣ} (hp : p ≠ 2)
    (hs : ∀ y, Q.emb (σ y) * x = x * Q.emb y)
    (t : Isobaric.PrincipalRoot (δ₀ / cyclicPower L κ ((n:ℤ)-1))) :
    Centering κ σ n (δ₀.comp Q.emb) (t.r.comp Q.emb) := by
  refine ⟨power_fixed hs t.r,?_,fun _ y ↦ t.red _,fun h ↦ (hp h).elim⟩
  intro g
  rw [MonoidHom.comp_apply,t.square,MonoidHom.div_apply,power_pull]
  rfl

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.InitialSource
section


/-! # The representation supplied to the descent argument -/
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

variable {L : Type u} [Field L] [NumberField L] [Algebra L K] 
    {Q : FieldView L K} {σ : GK K →* GK K} {x : GK L}
    {m n : ℕ} {δ ξ : GK K →* V.Dˣ} {r₂ : GK K →* GL ι V.D}
    {P : GL ι V.D}

/-- Parameter for the Galois realizations of polarized regular algebraic
cuspidal representations of weight zero, Steinberg up to twist above p.
It carries no assertion of existence, descent or base change. -/
structure InitialSource.{a} where
  realizes : ∀ {p : ℕ} [Fact p.Prime] {L K : Type a} [Field L] [NumberField L]
      [Field K] [NumberField K] [Algebra L K] {V : Curves.Valuation.{a} p}
      {ι : Type a} [Fintype ι] [LinearOrder ι],
      FieldView L K → (ℤ_[p] →+* V.D) → (GK K →* GL ι V.D) → Prop

variable (A₀ : InitialSource.{u})

def InitialSource.related (Q : FieldView L K) (κ : ℤ_[p] →+* V.D)
    (σ : GK K →* GK K) (δ : GK K →* V.Dˣ)
    (v : GK K →* GL ι V.D) (B : GL ι V.D) : Prop :=
  ∃ (w : GK K →* GL ι V.D) (ξ : GK K →* V.Dˣ), A₀.realizes Q κ w ∧
    Centering κ σ (Fintype.card ι) δ ξ ∧
    FiniteChange w (twist v ξ⁻¹) ∧
    Equation σ (twist v ξ⁻¹) B (cyclicPower K κ ((Fintype.card ι : ℤ)-1))

theorem InitialSource.of_twist (hw : A₀.realizes Q κ r₁)
    (ht : Centering κ σ (Fintype.card ι) δ ξ)
    (hf : FiniteChange (twist r₁ ξ) r₂) (he : Equation σ r₂ P δ) :
    A₀.related Q κ σ δ r₂ P :=
  ⟨r₁,ξ,hw,ht,uncenter hf,ht.csd he⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AdelicObligation
section


/-! # Separating the automorphic tower from the construction of its initial representation -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}


variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})

/-- Open construction of the full spaces of definite unitary automorphic
forms, for a given class of initial automorphic representations. -/
def LevelObligation (Y : D.LaunchAny P J c η O) : Prop :=
  ∀ {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (b : PotentialCMData s I Q W₀),
    (letI := matrixOrder (Rows (D.JAny × Fin n) O)
     A₀.related Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q) → SuppliesLevels E₀ b

variable {R : Curves.Valuation.{u} p} [CharZero R.D]
    (a : Fields Y I Q W₀ j σ) (b : CoefficientsAt Y R)
    {r₀ : GK N →* GL (Rows (D.JAny × Fin n) O) R.D}
    {B : GL (Rows (D.JAny × Fin n) O) R.D}
    (hr : OriginLattice (D.modelAny P) (D.conjugate c) η b.f j σ r₀ B)
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ r₀)

include a hr ht in
omit [NumberField M] in
theorem Fields.from_source (G : LevelObligation A₀ E₀ Y)
    (h : letI := matrixOrder (Rows (D.JAny × Fin n) O)
         A₀.related Q b.κ σ (seedFactor b.f η j) r₀ B) : Supplied E₀ Y :=
  a.supply b hr ht E₀ (G (a.input b hr ht) h)


end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OddSupply
section


/-! # The odd branch from a weight-zero realization and the level problem -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]

variable [CharZero R.D] {E : Type u} [Field E] {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})
theorem odd_supply (hp : p ≠ 2) (hn₀ : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p)
    (hr : RealBase L) (hn : Nonreal N) (hd : Module.finrank L N = 2)
    (ha : (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (ht : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x)
    (b : CoefficientsAt Y R) (m : OddIsometry P c W b.f b.κ w J)
    (h₀ : letI := matrixOrder (doubles V)
          InitialPeriods e b.κ (w.comp Q.emb))
    (hw : letI := matrixOrder (doubles V)
          A₀.realizes Q b.κ (w.comp Q.emb))
    (G : LevelObligation A₀ E₀ Y) : Supplied E₀ Y := by
  letI := matrixOrder (doubles V)
  obtain ⟨σ,B,x,t,hs,a,h₁,h₂⟩ := Y.odd_from_periods hp hn₀ hc hf hr hn hd ha ht b m h₀
  apply a.from_source A₀ E₀ b h₁ h₂ G
  have h₃ := odd_centering (n := oddRankAny V) hp hs t
  rw [seedFactor_comp] at h₃
  apply A₀.of_twist hw h₃ _ h₁.pairing
  refine ⟨B,1,IsLocallyConstant.const _,?_⟩
  rw [twist_re]
  change rebasis B (twist (w.comp Q.emb) (t.r.comp Q.emb)) = _
  rw [twist_pair,show t.r.comp Q.emb * 1 = t.r.comp Q.emb by ext g : 1; simp]


end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.AssociatedSystem
section




/-! # Comparison of an integral cohomology system with a semisimple automorphic system -/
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

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag
abbrev scalarExtension (j : FractionRing V.D →+* E) (r₁ : GK K →* GL ι V.D) :=
  (GeneralLinearGroup.map (j.comp (inc V))).comp r₁

omit [NumberField K] [Fact p.Prime] [Field E] in
theorem dense_equality [CharZero K] [TopologicalSpace E] [T2Space E] (C : Chebotarev K)
    {f g : GK K → E} (hf : Continuous f) (hg : Continuous g)
    {A : Set (Place K)} (ha : A.Finite) (h : ∀ z : Frobenius K, z.v ∉ A → f z.φ⁻¹ = g z.φ⁻¹)
    (x : GK K) : f x = g x := by
  by_contra hx
  obtain ⟨z,hz,he⟩ := C.geometric ha (isClosed_eq hf hg).isOpen_compl ⟨x,hx⟩
  exact he (h _ hz)

variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]

structure AssociatedSystem (j : FractionRing V.D →+* E) (κ : ℤ_[p] →+* V.D)
    (r₁ : GK K →* GL ι V.D) (ρ : GK K →* GL ι E) : Prop where
  reduction : ∀ n, IsLocallyConstant (modLevel r₁ n)
  finite : FiniteRamification r₁
  integral : Continuous fun g ↦ (scalarExtension j r₁ g).val.trace
  associated : Continuous fun g ↦ (ρ g).val.trace
  match_at_good : ∃ A : Set (Place K), A.Finite ∧ ∀ z : Frobenius K, z.v ∉ A →
    (scalarExtension j r₁ z.φ⁻¹).val.trace = (ρ z.φ⁻¹).val.trace
  semisimple : Semisimple ρ.range
  auxiliary : Nonempty (Parameter ρ (epsilon K p).ker)
  local_compatibility : ∀ v : atPrime K p, ∀ w, Above w v.val →
    Nonempty (AtCoefficient.LocalParameters j κ ρ w)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OddFibre
section


/-! # The odd data before centering and the ordinary flag calculation -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]

variable [CharZero R.D] {E : Type u} [Field E] {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})

inductive OddFibre (A₀ : InitialSource.{u})
    (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1}) : Prop
  | point {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra F N] [IsScalarTower F L N]
    {W : FieldView F L} {Q : FieldView L N}
    {R : Curves.Valuation.{u} p} [CharZero R.D] {E : Type u} [Field E]
    {e : FractionRing R.D →+* E}
    {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}
    (hr : RealBase L) (hn : Nonreal N) (hd : Module.finrank L N = 2)
    (ha : (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (ht : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x)
    (b : CoefficientsAt Y R) (m : OddIsometry P c W b.f b.κ w J)
    (h₀ : letI := matrixOrder (doubles V)
          InitialPeriods e b.κ (w.comp Q.emb))
    (hw : letI := matrixOrder (doubles V)
          A₀.realizes Q b.κ (w.comp Q.emb))

theorem OddFibre.supply (hp : p ≠ 2) (hn₀ : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p)
    (G : LevelObligation A₀ E₀ Y) (H : OddFibre A₀ Y) : Supplied E₀ Y := by
  cases H with
  | point hr hn hd ha ht b m h₀ hw =>
    exact Y.odd_supply A₀ E₀ hp hn₀ hc hf hr hn hd ha ht b m h₀ hw G


end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.AttachedRealizations
section


/-! # Integral models of a given collection of Galois realizations -/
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

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag

/-- A parameter for the Galois representations attached to regular algebraic
polarized cuspidal representations of weight zero with Steinberg twists at p.
The existence and required local compatibilities are separate inputs. -/
structure Collection.{a} where
  attached : ∀ {p : ℕ} [Fact p.Prime] {L K E : Type a} [Field L] [NumberField L]
      [Field K] [NumberField K] [Algebra L K] [Field E] [CharZero E] [IsAlgClosed E]
      [TopologicalSpace E] [T2Space E] {ι : Type a} [Fintype ι] [LinearOrder ι],
    FieldView L K → (ℤ_[p] →+* E) → (GK K →* GL ι E) → Prop

variable (A₀ : Collection.{u})

def Collection.models : InitialSource.{u} where
  realizes := fun {_} _ {_ K} _ _ _ _ _ {V} {ι} _ _ Q κ r₁ ↦
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (_ : IsAlgClosed E)
      (_ : TopologicalSpace E) (_ : T2Space E) (j : FractionRing V.D →+* E)
      (ρ : GK K →* GL ι E) (_ : A₀.attached Q (j.comp ((inc V).comp κ)) ρ)
      (B : GL ι E), ∀ g, B * scalarExtension j r₁ g * B⁻¹ = ρ g

variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E] [Nonempty ι]

theorem AssociatedSystem.identify (h : AssociatedSystem j κ r₁ ρ) (A : Arithmetic.{u})
    (hh : A₀.attached Q (j.comp ((inc V).comp κ)) ρ) :
    InitialPeriods j κ r₁ ∧ A₀.models.realizes Q κ r₁ := by
  obtain ⟨M,hM,ht⟩ := h.match_at_good
  have hx := dense_equality (A.fields.split K) h.integral h.associated hM ht
  obtain ⟨Z⟩ := h.auxiliary
  obtain ⟨_,B,hB⟩ := Z.realize A.fields.endDensity h.semisimple (s := scalarExtension j r₁) hx
  refine ⟨⟨⟨h.reduction,⟨E,inferInstance,inferInstance,inferInstance,j.comp (inc V),ρ,h.semisimple,⟨Z⟩,hx⟩⟩,h.finite,?_⟩,
    ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,ρ,hh,B,hB⟩⟩
  intro v w hw
  obtain ⟨d⟩ := h.local_compatibility v w hw
  refine ⟨d.on_lattice B⁻¹ ?_⟩
  intro g
  change (B⁻¹ * ρ g).val = (scalarExtension j r₁ g * B⁻¹).val
  rw [← hB,← _root_.mul_assoc,inv_mul_cancel_left]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OddAvoidance
section



/-! # Simultaneous cyclotomic and finite control on passage to a CM field -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]


theorem odd_avoidance :
    ∃ B : AlgebraicField F, FiniteDimensional F B ∧ IsGalois F B ∧
      ∀ (L : Type u) [Field L] [NumberField L] [Algebra F L] (W : FieldView F L),
        W.subfield.fieldRange ⊓ B = ⊥ →
        ∃ (N : Type u) (_ : Field N) (_ : NumberField N) (_ : Algebra L N)
          (_ : Algebra F N) (_ : IsScalarTower F L N) (Q : FieldView L N),
          Nonreal N ∧ Module.finrank L N = 2 ∧
          (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥ ∧
          ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x := by
  obtain ⟨B,hB,hg,hh⟩ := FieldView.protect F p Y.prior.avoid Y.prior.finite
  refine ⟨B,hB,hg,?_⟩
  intro L _ _ _ W hw
  obtain ⟨C,hC,_,hc⟩ := next_avoidance W hB
  obtain ⟨N,i₁,i₂,i₃,i₄,i₅,Q,hn,hd,hq⟩ := FieldView.imaginary_avoid F hC
  exact ⟨N,i₁,i₂,i₃,i₄,i₅,Q,hn,hd,hh N (W.tower Q) (W.avoids_tower Q hw hq hc)⟩


end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CohomologyAndTrace
section



/-! # The good-place identity survives restriction to the CM field -/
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

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag

open RationalSet
variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    {W : GK L →* GL ι V.D} {T : GK L →* GL ι E}

omit [Fact p.Prime] in
theorem restrict_finite (Q : FieldView L K) (h : FiniteRamification W) :
    FiniteRamification (W.comp Q.emb) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨atField K (Primes.below '' S),finite K (hS.image _),?_⟩
  intro v hv w hw x hx
  have hne : Reduction.below L v ∉ S := fun hy ↦ hv ⟨_,hy,same L v⟩
  exact hs _ hne _ (Q.above_below hw) _ (Q.inert_down hx)

structure GoodTraces (j : FractionRing V.D →+* E)
    (W : GK L →* GL ι V.D) (T : GK L →* GL ι E) : Prop where
  reduction : ∀ n, IsLocallyConstant (modLevel W n)
  finite : FiniteRamification W
  integral : Continuous fun g ↦ (scalarExtension j W g).val.trace
  associated : Continuous fun g ↦ (T g).val.trace
  match_at_good : ∃ A : Set (Place L), A.Finite ∧ ∀ z : Frobenius L, z.v ∉ A →
    (scalarExtension j W z.φ⁻¹).val.trace = (T z.φ⁻¹).val.trace

omit [IsAlgClosed E] [CharZero E] in
theorem GoodTraces.transfer (h : GoodTraces j W T) (A : Arithmetic.{u})
    (Q : FieldView L K) (hs : Semisimple (T.comp Q.emb).range)
    (hm : Nonempty (Parameter (T.comp Q.emb) (epsilon K p).ker))
    (hl : ∀ v : atPrime K p, ∀ w, Above w v.val →
      Nonempty (AtCoefficient.LocalParameters j κ (T.comp Q.emb) w)) :
    AssociatedSystem j κ (W.comp Q.emb) (T.comp Q.emb) := by
  obtain ⟨S,hS,ht⟩ := h.match_at_good
  have he := dense_equality (A.fields.split L) h.integral h.associated hS ht
  exact ⟨fun n ↦ (h.reduction n).comp_continuous Q.continuous,restrict_finite Q h.finite,
    h.integral.comp Q.continuous,h.associated.comp Q.continuous,
    ⟨∅,Set.finite_empty,fun z _ ↦ he (Q.emb z.φ⁻¹)⟩,hs,hm,hl⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PowersOfFrobenius
section


/-! # Raising tame inertia and Frobenius to independent powers -/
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

theorem power_conjugation {a b : G} (n : ℕ) : b⁻¹ * a^n * b = (b⁻¹ * a * b)^n := by
  simpa only [inv_inv] using (conj_pow (a := b⁻¹) (b := a) (i := n)).symm

theorem two_powers {a b : G} {q : ℕ} (h : b⁻¹ * a * b = a^q) (n m : ℕ) :
    (b^m)⁻¹ * a^n * b^m = (a^n)^(q^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ b,_root_.mul_inv_rev,_root_.mul_assoc,_root_.mul_assoc,
      ← _root_.mul_assoc ((b^m)⁻¹),← _root_.mul_assoc ((b^m)⁻¹ * a ^ n),ih,← _root_.mul_assoc,
      power_conjugation,power_conjugation,h,← pow_mul,← pow_mul,← pow_mul,
      pow_succ' q,Nat.mul_left_comm q n]

variable [IsAlgClosed k]

omit [CharZero k] in
theorem roots_power {B : GL ι k} {a : k} {b : ι → ℕ} {q : ℕ}
    (h : B.val.charpoly = (diagonal fun i ↦ a * (q:k) ^ b i).charpoly) (m : ℕ) :
    (B ^ m).val.charpoly = (diagonal fun i ↦ a^m * ((q^m : ℕ):k) ^ b i).charpoly := by
  rw [Units.val_pow_eq_pow_val,Patch.spectral_powers h,diagonal_pow]
  have hfun : ((fun i ↦ a * (q:k) ^ b i) ^ m) = (fun i ↦ a^m * ((q^m : ℕ):k) ^ b i) := by
    funext i
    simp only [Pi.pow_apply,mul_pow,Nat.cast_pow,← pow_mul,Nat.mul_comm (b i) m]
  rw [hfun]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ParameterOnExtension
section


/-! # The Steinberg witness on every finite extension -/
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

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag

variable [CharZero E] [IsAlgClosed E] {T : GK L →* GL ι E} {W : GK L →* GL ι V.D}

omit [IsAlgClosed E] in
theorem simple_extension (Q : FieldView L K)
    (Z : Parameter T (epsilon L p).ker) (h : Semisimple T.range) :
    Simple (T.comp Q.emb).range := by
  haveI := Q.finite
  haveI : Q.emb.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  rw [MonoidHom.range_comp]
  exact simple_cover (Z.simple h) Z.kernel Z.inertia_block Q.emb.range inf_le_right

omit [IsAlgClosed E] [CharZero E] [NumberField K] in
theorem semisimple_simple (hs : Simple ρ.range) : Semisimple ρ.range := by
  intro W hw
  rcases hs W hw with rfl | rfl
  · exact ⟨⊤,fun _ _ _ _ ↦ Submodule.mem_top,isCompl_bot_top⟩
  refine ⟨⊥,?_,isCompl_top_bot⟩
  intro B _ v hv
  rw [show v = 0 from hv,map_zero]
  exact Submodule.zero_mem _

theorem parameter_extension (Q : FieldView L K)
    (Z : Parameter T (epsilon L p).ker) :
    Nonempty (Parameter (T.comp Q.emb) (epsilon K p).ker) := by
  haveI := Q.finite
  haveI : Q.emb.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  obtain ⟨d,hd,_,u,hu⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Q.emb.range)) Z.u
  obtain ⟨m,hm,_,φ,hφ⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Q.emb.range)) Z.φ
  let N := action ((T.comp Q.emb) u) - 1
  refine ⟨⟨u,φ,Z.q^m,Nat.one_lt_pow hm.ne' Z.large,?_,?_,N,?_,
    ⟨1,one_ne_zero,0,0,?_⟩,?_⟩⟩
  · rw [MonoidHom.mem_ker,← Q.cyclotomic,hu,map_pow,MonoidHom.mem_ker.mp Z.kernel,one_pow]
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hφ,hu,map_pow,map_pow]
    exact two_powers Z.tame d m
  · change Block ((T.comp Q.emb) u)
    rw [MonoidHom.comp_apply,hu,map_pow]
    exact Z.inertia_block.power hd
  · simp [N]
  obtain ⟨a,ha,b,hb,he⟩ := Z.roots
  refine ⟨a^m,pow_ne_zero _ ha,b,hb,?_⟩
  rw [MonoidHom.comp_apply,hφ,map_pow]
  exact roots_power he m

end SinglePlace

end BUFM.PositiveBG

end
end
