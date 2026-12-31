import CoreBatch00741
import CoreBatch00743
import BUFM.SplitFrobenius
import Positive.HodgeFiniteness
import CoreBatch00738
import CoreBatch00243
import CoreBatch00229
import CoreBatch00201


-- Positive.GeometricIdeals
section




/-! # A dense family of geometric Frobenii with chosen prime ideals -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Reduction FractionalIdeal
open scoped nonZeroDivisors
variable {v : Place K} {q : ℕ}

open PositiveBG.AtCoefficient
variable {S : Set (Place K)} {R : Type u} [CommRing R] {f : R →+* Ω}
    {a : (K →ₐ[ℚ] Ω) → ℤ} {χ : GK K →* Rˣ}

theorem finite_modulus (hq : q ≠ 0) (K : Type u) [Field K] [NumberField K] :
    (atPrime K q).Finite := by
  let I := Ideal.span {(q : 𝓞 K)}
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).preimage
    (f := fun x : Place K ↦ (show Ideal (𝓞 K) from x.val))
    (Set.injOn_of_injective Subtype.val_injective)).subset ?_
  intro x hx
  refine ⟨⟨x.prop.1,(Ideal.span_singleton_le_iff_mem _).mpr hx⟩,?_⟩
  intro Q hQ hle
  have hp : (q : 𝓞 K) ∈ Q := hQ.2 (Ideal.subset_span (Set.mem_singleton _))
  have hn : Q ≠ ⊥ := by
    rintro rfl
    exact Nat.cast_ne_zero.mpr hq (Ideal.mem_bot.mp hp)
  exact ((hQ.1.isMaximal hn).eq_of_le x.prop.1.ne_top hle).ge

def OverGood (S : Set (Place K)) (X : Frobenius K (GK K) R Ω) : Prop :=
  ∀ g ∈ X.good, ∃ z : Primes.Frobenius K,
    z.v ∉ S ∧ z.φ⁻¹ = g ∧ X.ideal g = primeIdeal z.v

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem geometric_ideals (C : Primes.Chebotarev K) (hf : Function.Injective f)
    (hq : q ≠ 0) (hS : S.Finite) :
    ∃ X : Frobenius K (GK K) R Ω, X.f = f ∧ X.q = q ∧ OverGood S X := by
  let T := S ∪ atPrime K q
  let A : Set (GK K) := {g | ∃ z : Primes.Frobenius K, z.v ∉ T ∧ z.φ⁻¹ = g}
  have hd : Dense A := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨z,hz,hu⟩ := C.geometric (hS.union (finite_modulus hq K)) hU hne
    exact ⟨_,hu,z,hz,rfl⟩
  have hv (g : GK K) : ∃ I : Ideals K, g ∈ A →
      ∃ z : Primes.Frobenius K, z.v ∉ T ∧ z.φ⁻¹ = g ∧ I = primeIdeal z.v := by
    by_cases hg : g ∈ A
    · obtain ⟨z,hz,he⟩ := hg
      exact ⟨_,fun _ ↦ ⟨z,hz,he,rfl⟩⟩
    exact ⟨1,fun h ↦ False.elim (hg h)⟩
  choose I hI using hv
  have hu (g) (hg : g ∈ A) : I g ∈ away K q := by
    obtain ⟨z,hz,_,he⟩ := hI g hg
    rw [he]
    exact prime_away fun h ↦ hz (Or.inr h)
  refine ⟨⟨f,hf,q,hq,A,hd,I,hu⟩,rfl,rfl,?_⟩
  intro g hg
  obtain ⟨z,hz,he,hg'⟩ := hI g hg
  exact ⟨z,fun h ↦ hz (Or.inl h),he,hg'⟩
end BUFM.Dwork.Hecke

end
end


-- Positive.FermatHeckeType
section



/-! # The prescribed algebraic character at a common auxiliary modulus -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

variable {m : ℕ} [NeZero m] {ζ : K} {ξ : Ω}
    {u : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ}

open Module Reduction PositiveBG.Completions Fermat
variable {H : Type u} [Field H] [NumberField H] [Algebra H K]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m} {a b : ℕ}

omit [NumberField K] in
theorem InRay.lower {x : Kˣ} (h : InRay b x) (ha : a ∣ b) : InRay a x := by
  obtain ⟨u,v,hu,hv,hu',hv',he⟩ := h
  have d : (a : 𝓞 K) ∣ (b : 𝓞 K) := Nat.cast_dvd_cast ha
  exact ⟨u,v,hu,hv,d.trans hu',d.trans hv',he⟩

omit [IsAlgClosed Ω] in
theorem InfinityType.enlarge {α : (K →ₐ[ℚ] Ω) → ℤ} {χ : Ideals K →* Ωˣ}
    (h : InfinityType a α χ) (ha : a ∣ b) : InfinityType b α χ :=
  fun x hx ↦ h x (hx.lower ha)

theorem fermat_character (hr : RealBase H) (hi : Nonreal K)
    (hd : finrank H K = 2) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (he : ∀ φ, φ ζ = ξ ^ (filtrationIndex (u φ)).val.val)
    (hs : ∑ i, s i = 0) (hn : ∀ i, s i ≠ 0) (ho : Odd m) (b : ℕ) :
    ∃ q : ℕ, q.Prime ∧ exponent K < q ∧ ∃ ψ : Ideals K →* Ωˣ,
      InfinityType (b*q) (fun φ ↦ shift (u φ) s) ψ := by
  obtain ⟨σ,hσ⟩ := cm_involution hr hi hd
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (exponent K + 1)
  obtain ⟨ψ,hψ⟩ := standard_character σ hσ hs hn ho (conjugate_filtration σ hσ hz hx he)
    hq' (by omega)
  exact ⟨q,hq',hq,ψ,hψ.enlarge (dvd_mul_left _ _)⟩
end BUFM.Dwork.Hecke

end
end


-- Positive.GeometricCharacter
section




/-! # Characters on good primes and the cyclotomic sign -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Reduction FractionalIdeal
open scoped nonZeroDivisors
variable {v : Place K} {q : ℕ}

open PositiveBG.AtCoefficient
variable {S : Set (Place K)} {R : Type u} [CommRing R] {f : R →+* Ω}
    {a : (K →ₐ[ℚ] Ω) → ℤ} {χ : GK K →* Rˣ}

variable {X : Frobenius K (GK K) R Ω} {ψ : Ideals K →* Ωˣ}
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}

def OnPrimes (f : R →+* Ω) (ψ : Ideals K →* Ωˣ) (χ : GK K →* Rˣ)
    (S : Set (Place K)) : Prop :=
  ∀ z : Primes.Frobenius K, z.v ∉ S →
    ψ (primeIdeal z.v) = Units.map f.toMonoidHom (χ z.φ⁻¹)

omit [IsAlgClosed Ω] in
theorem OnPrimes.label {T : Set (Place K)}
    (h : OnPrimes f ψ χ S) (ht : InfinityType q a ψ)
    (hf : X.f = f) (hq : q ∣ X.q) (hg : OverGood T X) (hd : S ⊆ T) :
    Label X χ a := by
  refine ⟨ψ,ht.enlarge hq,?_⟩
  intro g h₀
  obtain ⟨z,hz,he,hi⟩ := hg g h₀
  rw [hi,hf,← he]
  exact h z fun h ↦ hz (hd h)

omit [IsAlgClosed Ω] in
theorem epsilon_on_primes (f : V.D →+* Ω) (κ : ℤ_[p] →+* V.D) :
    OnPrimes f (inverseNorm K Ω) (cyclicPower K κ (-1)) (atPrime K p) := by
  intro z hz
  have hv := Primes.frobenius_law K p z (Primes.below_ne.mpr hz)
  apply Units.ext
  have he : cyclicPower K κ (-1) z.φ⁻¹ =
      (Units.map κ.toMonoidHom (epsilon K p z.φ))⁻¹ := by
    change (Units.map κ.toMonoidHom (epsilon K p z.φ⁻¹)⁻¹)^(-1:ℤ) = _
    rw [map_inv (epsilon K p),inv_inv,zpow_neg_one]
  rw [inverseNorm_prime,he,map_inv,Units.val_inv_eq_inv_val]
  change (Primes.norm z.v : Ω)⁻¹ = (f (κ (epsilon K p z.φ).val))⁻¹
  rw [hv,map_natCast,map_natCast]
end BUFM.Dwork.Hecke

end
end


-- Positive.CommonGeometricType
section


/-! # Comparison of arbitrary finite conductors with the cyclotomic character -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Reduction FractionalIdeal
open scoped nonZeroDivisors
variable {v : Place K} {q : ℕ}

open PositiveBG.AtCoefficient
variable {S : Set (Place K)} {R : Type u} [CommRing R] {f : R →+* Ω}
    {a : (K →ₐ[ℚ] Ω) → ℤ} {χ : GK K →* Rˣ}

variable {X : Frobenius K (GK K) R Ω} {ψ : Ideals K →* Ωˣ}
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}

variable {χ₁ χ₂ : GK K →* V.Dˣ} {b : (K →ₐ[ℚ] Ω) → ℤ}
    {j : V.D →+* Ω}

def HasType (f : R →+* Ω) (χ : GK K →* Rˣ) (a : (K →ₐ[ℚ] Ω) → ℤ) : Prop :=
  ∃ q : ℕ, q ≠ 0 ∧ ∃ ψ : Ideals K →* Ωˣ, InfinityType q a ψ ∧
    ∃ S : Set (Place K), S.Finite ∧ OnPrimes f ψ χ S

theorem common_type (C : Primes.Chebotarev K)
    (hc : ActsAsConjugation c) (hn : Nonreal K)
    (hj : Function.Injective j) (κ : ℤ_[p] →+* V.D)
    (h₁ : HasType j χ₁ a) (h₂ : HasType j χ₂ b) :
    ∃ X : Frobenius K (GK K) V.D Ω, X.f = j ∧ Label X χ₁ a ∧ Label X χ₂ b ∧
      Label X (cyclicPower K κ (-1)) (fun _ ↦ -1) := by
  obtain ⟨q,hq,ψ,hψ,S,hS,h⟩ := h₁
  obtain ⟨r,hr,θ,hθ,U,hU,h'⟩ := h₂
  obtain ⟨X,hf,hd,hg⟩ := geometric_ideals C hj (mul_ne_zero hq hr)
    ((hS.union hU).union (atPrime_finite K p))
  refine ⟨X,hf,h.label hψ hf (hd.symm ▸ dvd_mul_right q r) hg ?_,
    h'.label hθ hf (hd.symm ▸ dvd_mul_left r q) hg ?_,
    (epsilon_on_primes j κ).label (inverseNorm_type c hc hn X.q) hf (dvd_refl _) hg ?_⟩
  · exact fun _ hy ↦ Or.inl (Or.inl hy)
  · exact fun _ hy ↦ Or.inl (Or.inr hy)
  · exact Set.subset_union_right
end BUFM.Dwork.Hecke

end
end


-- Positive.LiftEtalePoint
section


/-! # Rational points and fixed vectors of a finite fundamental group set -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {Γ : Type v} [Group Γ]
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y} {m : ℕ}

variable {X : Specialization.Family K} {t : H} {j : GK H →* Γ}

theorem EtaleFibre.lift (Z : EtaleFibre ρ X j t) (P : X.A →ₐ[K] H) (ht : P X.t = t) :
    ∃ y : Y, ∀ g : GK H, ρ (j g) y = y := by
  let Q := (IsScalarTower.toAlgHom K H (AlgebraicClosure H)).comp P
  have he : Q X.t = algebraMap H (AlgebraicClosure H) t := by
    change algebraMap H _ (P X.t) = _
    rw [ht]
  obtain ⟨y,hy⟩ := Z.e.surjective ⟨Q,he⟩
  refine ⟨y,fun g ↦ Z.e.injective (Subtype.ext ?_)⟩
  apply AlgHom.ext
  intro a
  rw [← Z.equivariant,hy]
  exact (actOn g).commutes (P a)

theorem EtaleFibre.at_fixed (Z : EtaleFibre ρ X j t) {c : GK H} {x : Y} (hx : ρ (j c) x = x) :
    ∃ P : X.A →ₐ[K] AlgebraicClosure H, ∀ a, actOn c (P a) = P a := by
  refine ⟨(Z.e x).val,fun a ↦ ?_⟩
  rw [Z.equivariant,hx]

end BUFM.PositiveBG

end
end


-- Positive.FibreFunctor
section




/-! # The fibre functor of a finite étale cover along a geometric path -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

open PositiveBG PositiveBG.Specialization PositiveBG.Completions Primes Reduction
variable [TopologicalSpace Γ] {K H : Type u} [Field K] [Field H] [Algebra K H]
    {X : PositiveBG.Specialization.Family K} {pr : Γ →* GK K} {C : A.Cover pr.ker}
    {W : FieldView K H} {j : GK H →* Γ} {t : H}

namespace Cover

/-- A geometric path identifies the underlying finite set with the
fibre and intertwines the two Galois actions on this finite set. -/
abbrev Orbit (C : A.Cover pr.ker) (X : PositiveBG.Specialization.Family K)
    (j : GK H →* Γ) (t : H) :=
  EtaleFibre C.H.action X j t

structure Path (C : A.Cover pr.ker) (X : PositiveBG.Specialization.Family K)
    (W : FieldView K H) (t : H) where
  j : GK H →* Γ
  cont : Continuous j
  square : ∀ g, pr (j g) = W.emb g
  orbit : C.Orbit X j t

def Path.toPoint (D : C.Path X W t) (P : X.A →ₐ[K] H) (ht : P X.t = t) : C.Point W.emb :=
  let hz := D.orbit.lift P ht
  ⟨D.j,D.cont,D.square,hz.choose,hz.choose_spec⟩

end Cover

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.CoverParameter
section


/-! # The real section and the rational points of a comparison cover -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

open PositiveBG PositiveBG.Specialization PositiveBG.Completions Primes Reduction
variable [TopologicalSpace Γ] {K H : Type u} [Field K] [Field H] [Algebra K H]
    {X : PositiveBG.Specialization.Family K} {pr : Γ →* GK K} {C : A.Cover pr.ker}
    {W : FieldView K H} {j : GK H →* Γ} {t : H}

namespace Cover

structure Scheme (C : A.Cover pr.ker) (zero : GK K →* Γ) (m : ℕ) where
  X : PositiveBG.Specialization.Family K
  degree : X.degree = m
  origin : C.Orbit X zero (0 : K)
  paths : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H), t ^ X.degree ≠ 1 → C.Path X W t

variable {zero : GK K →* Γ} {m : ℕ}

theorem Scheme.real [NumberField K] (D : C.Scheme zero m) (hK : RealBase K)
    (hn : Odd (Fintype.card ι)) (hs : ∀ (σ : K →+* ℂ) (c : GK K), RealLift σ c → δ (zero c) = -1) :
    RealPoints K D.X.A := by
  apply real_points hK
  intro σ c hc
  obtain ⟨y,hy⟩ := C.involution hn (hs σ c hc) (by rw [← map_mul,hc.square,map_one])
  refine ⟨(D.origin.e y).val,fun a ↦ ?_⟩
  rw [D.origin.equivariant,hy]

def Scheme.sectionAt [NumberField H] (D : C.Scheme zero m) (W : FieldView K H)
    (P : D.X.A →ₐ[K] H) : C.Point W.emb :=
  (D.paths W (P D.X.t) (D.X.smooth_parameter P)).toPoint P rfl

end Cover

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.ComparisonScheme
section



/-! # Realizing a finite matching set by a geometrically connected curve -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK K}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y} {m : ℕ}

open Dwork.Matching
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {δ : Γ →* ℤ} {B : Dwork.Matching.Comparison δ ι k k₁} {P : LinePaths pr m}

namespace LinePaths.Classifies

def scheme (h : P.Classifies) (C : B.Cover pr.ker) : C.Scheme P.zero m := by
  haveI := C.finite
  haveI := C.inhabited
  let R := (h _ C.H.action C.cont C.geometric).some
  refine ⟨R.X,R.degree,R.zero,?_⟩
  intro H _ _ _ W t ht
  have ht' : t^m ≠ 1 := R.degree ▸ ht
  let f := R.fibre W t ht'
  exact ⟨P.path W t ht',P.continuous W t ht',P.square W t ht',f⟩

theorem at_point [NumberField H] (h : P.Classifies) (C : B.Cover pr.ker)
    (W : FieldView K H) (z : (h.scheme C).X.A →ₐ[K] H) :
    let T := h.scheme C
    ∃ ht : z T.X.t ^ m ≠ 1, (T.sectionAt W z).sectionMap = P.path W (z T.X.t) ht := by
  let T := h.scheme C
  have ht := T.X.smooth_parameter z
  rw [T.degree] at ht
  exact ⟨ht,rfl⟩

end LinePaths.Classifies

end BUFM.PositiveBG

end
end


-- Positive.DyadicParameter
section



/-! # A simultaneous signed point on the dyadic comparison cover -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

open PositiveBG PositiveBG.Specialization PositiveBG.Completions Primes Reduction
variable [TopologicalSpace Γ] {K H : Type u} [Field K] [Field H] [Algebra K H]
    {X : PositiveBG.Specialization.Family K} {pr : Γ →* GK K} {C : A.Cover pr.ker}
    {W : FieldView K H} {j : GK H →* Γ} {t : H}

namespace Cover
open Avoidance
variable [NumberField K] {zero : GK K →* Γ} {m ℓ : ℕ} {B : AlgebraicField K}

theorem Scheme.specialize (D : C.Scheme zero m)
    (M : Approximation.{u}) (hK : RealBase K)
    (hn : Odd (Fintype.card ι)) (hs : ∀ (σ : K →+* ℂ) (c : GK K), RealLift σ c → δ (zero c) = -1)
    (hℓ : ℓ.Prime) (hne : 2 < ℓ) (hf : FiniteDimensional K B) (hg : IsGalois K B)
    {bad : Set ℕ} (hb : bad.Finite) :
    ∃ (r : ℕ) (H : Type u) (_ : Field H) (_ : NumberField H) (_ : Algebra K H)
      (_ : IsGalois K H) (W : FieldView K H) (P : D.X.A →ₐ[K] H),
      RealBase H ∧ W.subfield.fieldRange ⊓ B = ⊥ ∧
        Further 2 ℓ m bad r ∧ Signs 2 ℓ r (P D.X.t) := by
  obtain ⟨r,hr⟩ := further 2 ℓ D.X.degree hb
  obtain ⟨H,f,n,a,g,W,P,hH,hd,ht⟩ :=
    D.X.specialize M hK (D.real hK hn hs) Nat.prime_two hℓ hne.ne hr hf hg
  rw [D.degree] at hr
  exact ⟨r,H,f,n,a,g,W,P,hH,hd,hr,ht⟩

end Cover

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.AvoidingSpecialization
section



/-! # Avoidance both over the ground field and over the field of definition of the cover -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

variable {F : Type u} [Field F] [NumberField F] [NumberField K] [Algebra F K]
    {X : Family K} {p ℓ r : ℕ} {bad : Set ℕ} {B : AlgebraicField K} {C : AlgebraicField F}

open IntermediateField

theorem specialize_above (M : Approximation.{u}) (W : FieldView F K)
    (hK : RealBase K) (hX : RealPoints K X.A)
    (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hr : Further p ℓ X.degree bad r)
    (hC : FiniteDimensional F C) (hW : W.subfield.fieldRange ⊓ C = ⊥)
    (hB : FiniteDimensional K B) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : Algebra F L) (_ : IsScalarTower F K L) (_ : IsGalois K L)
      (V : FieldView K L) (P : X.A →ₐ[K] L), RealBase L ∧
      V.subfield.fieldRange ⊓ B = ⊥ ∧ (W.tower V).subfield.fieldRange ⊓ C = ⊥ ∧
      Signs p ℓ r (P X.t) := by
  obtain ⟨D,hD,h⟩ := W.simultaneous_avoidance hW hC hB
  let D' := normalClosure K D (AlgebraicClosure K)
  haveI : FiniteDimensional K D' := by unfold D'; infer_instance
  haveI : IsGalois K D' := by unfold D'; infer_instance
  obtain ⟨L,f,n,a,g,V,P,hL,hd,hs⟩ :=
    X.specialize M hK hX hp hl hne hr (B := D') inferInstance inferInstance
  letI : Algebra F L := Algebra.compHom L (algebraMap F K)
  letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi : V.subfield.fieldRange ⊓ D = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ (le_normalClosure D)).trans hd.le)
  obtain ⟨h₁,h₂⟩ := h L V hi
  exact ⟨L,f,n,a,inferInstance,inferInstance,g,V,P,hL,h₁,h₂,hs⟩

end Specialization

end BUFM.PositiveBG

end
end
