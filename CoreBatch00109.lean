import CoreBatch00103
import CoreBatch00105
import BUFM.GoodCoefficients
import BUFM.DiscriminantChange
import BUFM.ResidualLocalization
import BUFM.ClassicalTranslations
import BUFM.JacquetNonzero
import BUFM.PresentedFibre
import BUFM.WordDeterminant
import BUFM.LocalizationMaps
import BUFM.SourcePolar
import BUFM.FrameAgreement
import BUFM.SignedAbsolute


-- BUFM.EigenLattice
section



/-! # Integral models of individual characteristic-zero eigensystems -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

variable {E : Type u} [Field E] {r : cmGroup ρ →* Matrix ι ι E} {V : Set (Place K)}

structure IntegralModelAt (p : ℕ) [Fact p.Prime] (r : cmGroup ρ →* Matrix ι ι E) where
  B : Type u
  [ring : CommRing B]
  [localRing : IsLocalRing B]
  [charP : CharP (ResidueField B) p]
  [sep : IsHausdorff (maximalIdeal B) B]
  b : B →+* E
  injective : Function.Injective b
  j : R →+* ResidueField B
  integral : cmGroup ρ →* Matrix ι ι B
  adic : IntegralForms integral
  U : GL ι E
  basis : ∀ g, r g = U.val * b.mapMatrix (integral g) * U.inv

attribute [instance] IntegralModelAt.ring IntegralModelAt.localRing IntegralModelAt.charP
  IntegralModelAt.sep

namespace IntegralModelAt
variable (Y : IntegralModelAt p r)

theorem trivial (g) : r g = 1 ↔ Y.integral g = 1 := by
  rw [Y.basis]
  constructor
  · intro he
    apply Matrix.map_injective Y.injective
    change Y.b.mapMatrix (Y.integral g) = Y.b.mapMatrix 1
    have ht := congrArg (fun M ↦ Y.U.inv * M * Y.U.val) he
    dsimp only at ht
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Y.U.inv_val,one_mul,Matrix.mul_assoc,
      Y.U.inv_val,mul_one,mul_one,Y.U.inv_val] at ht
    rw [map_one]
    exact ht
  intro he
  rw [he,map_one,mul_one,Y.U.val_inv]

theorem through [CharZero K] (M : Source V p (cut p ρ))
    (B : Primes.Ground L p ρ) (C : Chebotarev K) (h : S'.Finite)
    (hf : Agrees S' Y.integral Y.j) (hu : CMUnramified V r)
    (x : cmGroup ρ) (hx : M.π x.val = 1) : r x = 1 := by
  apply (Y.trivial x).mpr
  exact hf.killed M B C h Y.adic
    (fun v hv w hw g hg ↦ (Y.trivial _).mp (hu v hv w hw g hg)) x hx

end IntegralModelAt
end BUFM.Primes

end
end


-- BUFM.LocalizedEigenvalues
section




/-! # Compatibility between localization at all spherical coefficients and lattice reduction -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

variable {E : Type u} [Field E] {r : cmGroup ρ →* Matrix ι ι E} {V : Set (Place K)}

open Spherical
namespace IntegralModelAt
variable {B : Type u} [CommRing B] (Y : IntegralModelAt p r)

theorem model_poly (g : cmGroup ρ) :
    (r g).charpoly = (Y.integral g).charpoly.map Y.b := by
  rw [Y.basis,Discriminant.poly_conj,RingHom.mapMatrix_apply,charpoly_map]

/-- The eigenvalues at one good split place lie in the coefficient
ring of the lattice, after a finite extension. -/
def AtPrime (Y : IntegralModelAt p r) (g : cmGroup ρ) (q : ℕ)
    (f : B →+* Y.B) (u : B) (T : ℕ → B) :=
  let a := Y.b.comp f
  a u ≠ 0 ∧ Parameter q (r g) (a ∘ T) (a u) ∧
    ∀ i, residue Y.B (f (coefficient (Fintype.card ι) q u T i)) =
      (cmResidual ρ Y.j g).charpoly.coeff i

theorem reduced_at {g : cmGroup ρ} {q : ℕ} {f : B →+* Y.B} {u : B} {T : ℕ → B}
    (h : Y.AtPrime g q f u T) :
    (cmResidual ρ Y.j g).charpoly = ((residue Y.B).mapMatrix (Y.integral g)).charpoly := by
  rw [RingHom.mapMatrix_apply,charpoly_map]
  ext i
  have he := h.2.1.coeff h.1 i
  rw [Y.model_poly,Polynomial.coeff_map,RingHom.comp_apply] at he
  rw [Polynomial.coeff_map,← h.2.2 i,Y.injective he]

theorem agrees {f : B →+* Y.B}
    (h : ∀ z : Frobenius K, z.v ∉ S' → ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
      ∃ (u : B) (T : ℕ → B), Y.AtPrime g (norm z.v) f u T) :
    Agrees S' Y.integral Y.j := by
  intro z hz g hg
  obtain ⟨u,T,ht⟩ := h z hz g hg
  exact Y.reduced_at ht

end IntegralModelAt
end BUFM.Primes

end
end


-- BUFM.GoodLabels
section



/-! # Residual labels of spherical operators and finite omissions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

variable {E : Type u} [Field E] {r : cmGroup ρ →* Matrix ι ι E} {V : Set (Place K)}

open Spherical

open Control
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra O B]
    {s₀ : cmGroup ρ →* Matrix ι ι B} {j₀ : R →+* ResidueField B}

structure GoodIndex (ρ : GK K →* Point d ν) (S : Set (Place K)) where
  z : Frobenius K
  outside : z.v ∉ S
  g : cmGroup ρ
  lift : z.φ⁻¹ = g.val
  i : ℕ

def residualLabel (j : R →+* ResidueField B) (z : GoodIndex ρ V → O) :=
  ∀ i, residue B (algebraMap O B (z i)) = (cmResidual ρ j i.g).charpoly.coeff i.i

def integralLabel (s : cmGroup ρ →* Matrix ι ι B) (V : Set (Place K)) (i : GoodIndex ρ V) :=
  (s i.g).charpoly.coeff i.i

omit [IsLocalRing O] in
theorem matches_iff_agrees {z : GoodIndex ρ V → O} (hz : residualLabel j₀ z) :
    Matches (integralLabel s₀ V) z ↔ Agrees V s₀ j₀ := by
  constructor
  · intro h a ha g hg
    ext i
    let t : GoodIndex ρ V := ⟨a,ha,g,hg,i⟩
    rw [RingHom.mapMatrix_apply,charpoly_map,Polynomial.coeff_map]
    exact (hz t).symm.trans (h t).symm
  intro h t
  rw [hz,h t.z t.outside t.g t.lift,RingHom.mapMatrix_apply,charpoly_map,Polynomial.coeff_map]
  rfl

variable [CharZero K]
omit [IsLocalRing O] in
theorem Ground.omit_places (Y : Primes.Ground L p ρ) (C : Chebotarev K)
    (hv : V.Finite) (hs : S'.Finite)
    {z : GoodIndex ρ V → O} {y : GoodIndex ρ S' → O}
    (hz : residualLabel j₀ z) (hy : residualLabel j₀ y) (hr : IntegralForms s₀) :
    Matches (integralLabel s₀ V) z ↔ Matches (integralLabel s₀ S') y := by
  rw [matches_iff_agrees hz,matches_iff_agrees hy]
  exact ⟨fun h _ _ g _ ↦ h.everywhere Y C hv hr g,fun h _ _ g _ ↦ h.everywhere Y C hs hr g⟩

end BUFM.Primes

end
end


-- BUFM.OmitSpherical
section


/-! # Omitting finitely many spherical places does not change the integral projector -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

variable {E : Type u} [Field E] {r : cmGroup ρ →* Matrix ι ι E} {V : Set (Place K)}

open Spherical

open Control
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra O B]
    {s₀ : cmGroup ρ →* Matrix ι ι B} {j₀ : R →+* ResidueField B}

variable {M : Type u} [AddCommGroup M] [Module O M] {I₁ : Type u} [Fintype I₁] [DecidableEq I₁]
    {b₁ : Basis I₁ O M} {m : Ideal O} {X Y : Module.End O M}
    {a : GoodIndex ρ V → Module.End O M} {b : GoodIndex ρ S' → Module.End O M}
    {z : GoodIndex ρ V → O} {y : GoodIndex ρ S' → O}

omit [IsLocalRing O] in
theorem omit_row [CharZero K] [IsHausdorff (maximalIdeal B) B] (H : Primes.Ground L p ρ)
    (C : Chebotarev K) (hv : V.Finite) (hs : S'.Finite)
    (hx : SphericalCut m b₁ a z X) (hy : SphericalCut m b₁ b y Y)
    (hz : residualLabel j₀ z) (ht : residualLabel j₀ y) (hr : IntegralForms s₀)
    (hl : m ≤ Ideal.comap (algebraMap O B) (maximalIdeal B))
    (f : M →ₗ[O] B) (ha : ∀ i x, f (a i x) = integralLabel s₀ V i * f x)
    (hb : ∀ i x, f (b i x) = integralLabel s₀ S' i * f x) (x : M) :
    f (X x) = f (Y x) := by
  have he := H.omit_places C hv hs hz ht hr
  by_cases h : Matches (integralLabel s₀ V) z
  · exact ((hx.read hl ha x).1 h).trans ((hy.read hl hb x).1 (he.mp h)).symm
  exact ((hx.read hl ha x).2 h).trans ((hy.read hl hb x).2 (mt he.mpr h)).symm

/-- A separating family of integral coordinate rows. The field and the
finite extension used for a stable lattice may vary with the row. -/
def SeparatedBy (m : Ideal O) (a : GoodIndex ρ V → Module.End O M)
    (b : GoodIndex ρ S' → Module.End O M) (z : GoodIndex ρ V → O) (y : GoodIndex ρ S' → O) :=
  ∀ x : M, x ≠ 0 → ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B)
    (_ : IsHausdorff (maximalIdeal B) B) (_ : Algebra O B) (j : R →+* ResidueField B)
    (s : cmGroup ρ →* Matrix ι ι B) (f : M →ₗ[O] B),
    residualLabel j z ∧ residualLabel j y ∧ IntegralForms s ∧
    m ≤ Ideal.comap (algebraMap O B) (maximalIdeal B) ∧
    (∀ i x, f (a i x) = integralLabel s V i * f x) ∧
    (∀ i x, f (b i x) = integralLabel s S' i * f x) ∧ f x ≠ 0

omit [IsLocalRing O] in
theorem omit_spherical [CharZero K] (H : Primes.Ground L p ρ) (C : Chebotarev K)
    (hv : V.Finite) (hs : S'.Finite) (hx : SphericalCut m b₁ a z X)
    (hy : SphericalCut m b₁ b y Y) (h : SeparatedBy m a b z y) : X = Y := by
  apply LinearMap.ext
  intro x
  by_contra hn
  obtain ⟨B,_,_,_,_,j,s,f,hz,ht,hr,hl,ha,hb,hf⟩ := h _ (sub_ne_zero.mpr hn)
  exact hf (by rw [map_sub,omit_row H C hv hs hx hy hz ht hr hl f ha hb x,sub_self])

end BUFM.Primes

end
end


-- Positive.PositiveProducts
section


/-! # Multiplication of the positive sums on a common eigenvector -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Control Finset
universe u
variable {G F W V : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] {r : G →* Module.End F W} {v : W}
    {p : W →ₗ[F] V} {w : F} {n q j : ℕ} {N H : Subgroup G} {U ψ a : ℕ → F}


variable {s t : G} {I J : Type u} [Fintype I] [Fintype J]
    {x y : F}

theorem contracting_product (h : Contracts N s) (k : Contracts N t) :
    Contracts N (s*t) := by
  intro a
  have hh := h (k.image a)
  simpa only [Contracts.image,mul_inv_rev,mul_assoc] using hh

theorem positive_multiply (S : OrdinaryReps N s I) (T : OrdinaryReps N t J)
    (h : Contracts N s) (k : Contracts N t)
    (hx : positiveSum r S v = x • v) (hy : positiveSum r T v = y • v) :
    positiveSum r (S.product T h k) v = (x*y) • v := by
  have he : positiveSum r (S.product T h k) v = positiveSum r S (positiveSum r T v) := by
    rw [positiveSum,LinearMap.sum_apply,Fintype.sum_prod_type]
    rw [positiveSum,LinearMap.sum_apply,positiveSum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hh : (S.product T h k).line (i,j) = S.line i * T.line j := S.head_read T h _
    rw [hh,map_mul,Module.End.mul_apply]
  rw [he,hy,map_smul,hx,smul_smul,mul_comm x y]

def NonzeroPositive (N : Subgroup G) (r : G →* Module.End F W) (v : W) (s : G) : Prop :=
  Contracts N s ∧ ∃ (I : Type u) (_ : Fintype I) (S : OrdinaryReps N s I) (x : F),
    positiveSum r S v = x • v ∧ x ≠ 0

theorem NonzeroPositive.mul (h : NonzeroPositive N r v s) (k : NonzeroPositive N r v t) :
    NonzeroPositive N r v (s*t) := by
  obtain ⟨hs,I,i,S,x,hx,ex⟩ := h
  obtain ⟨ht,J,j,T,y,hy,ey⟩ := k
  exact ⟨contracting_product hs ht,I × J,inferInstance,S.product T hs ht,x*y,
    positive_multiply S T hs ht hx hy,mul_ne_zero ex ey⟩

end BUFM.Jacquet

end
end


-- Positive.PositiveRegular
section


/-! # From fundamental translations to a strictly contracting product -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Control Finset
universe u
variable {G F W V : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] {r : G →* Module.End F W} {v : W}
    {p : W →ₗ[F] V} {w : F} {n q j : ℕ} {N H : Subgroup G} {U ψ a : ℕ → F}


theorem positive_identity (N : Subgroup G) (r : G →* Module.End F W) (v : W) :
    NonzeroPositive N r v 1 := by
  let C : OrdinaryReps N 1 (ULift.{u} Unit) :=
    { c := fun _ ↦ 1
      cover := fun u ↦ ⟨⟨()⟩,u,by simp⟩
      unique := fun i j _ _ ↦ Subsingleton.elim i j }
  refine ⟨fun a ↦ by simp,_,inferInstance,C,1,?_,one_ne_zero⟩
  simp [positiveSum,C,OrdinaryReps.line]

theorem NonzeroPositive.list (l : List G) (h : ∀ s ∈ l, NonzeroPositive N r v s) :
    NonzeroPositive N r v l.prod := by
  induction l with
  | nil => exact positive_identity _ _ _
  | cons s t ih =>
    rw [List.prod_cons]
    exact (h s List.mem_cons_self).mul (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

def regularElement (s : ℕ → G) (n : ℕ) :=
  ((List.range n).map (fun i ↦ s (i+1))).prod

theorem positive_regular (s : ℕ → G) (h : ∀ j, 0 < j → j ≤ n → NonzeroPositive N r v (s j)) :
    NonzeroPositive N r v (regularElement s n) := by
  apply NonzeroPositive.list
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact h _ (Nat.succ_pos _) (List.mem_range.mp hi)

end BUFM.Jacquet

end
end


-- Positive.RegularProduct
section



/-! # The product of elementary translations on a space of invariant vectors -/
noncomputable section
namespace BUFM.Jacquet
open Module Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F W B : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] {r : G →* Module.End F W} {b : B →ₗ[F] W}
    {s t : G} {N H : Subgroup G} {n : ℕ}

def RegularOn (N : Subgroup G) (r : G →* Module.End F W) (b : B →ₗ[F] W) (s : G) : Prop :=
  Contracts N s ∧ ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps N s I)
    (T : Module.End F B), IsUnit T ∧ ∀ x, positiveSum r R (b x) = b (T x)

theorem RegularOn.one (N : Subgroup G) (r : G →* Module.End F W) (b : B →ₗ[F] W) :
    RegularOn N r b 1 := by
  let C : OrdinaryReps N 1 (ULift.{u} Unit) :=
    { c := fun _ ↦ 1
      cover := fun u ↦ ⟨⟨()⟩,u,by simp⟩
      unique := fun i j _ _ ↦ Subsingleton.elim i j }
  refine ⟨fun a ↦ by simp,_,inferInstance,C,1,isUnit_one,?_⟩
  intro x
  simp [positiveSum,C,OrdinaryReps.line]

theorem RegularOn.mul (hs : RegularOn N r b s) (ht : RegularOn N r b t) :
    RegularOn N r b (s*t) := by
  obtain ⟨h,I,fi,S,a,ha,h₁⟩ := hs
  obtain ⟨k,J,fj,T,c,hc,h₂⟩ := ht
  refine ⟨contracting_product h k,_,inferInstance,S.product T h k,a*c,ha.mul hc,?_⟩
  intro x
  let v := b x
  have he : positiveSum r (S.product T h k) v = positiveSum r S (positiveSum r T v) := by
    rw [positiveSum,LinearMap.sum_apply,Fintype.sum_prod_type]
    rw [positiveSum,LinearMap.sum_apply,positiveSum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hh : (S.product T h k).line (i,j) = S.line i * T.line j := S.head_read T h _
    rw [hh,map_mul,Module.End.mul_apply]
  rw [he,h₂,h₁,Module.End.mul_apply]

theorem RegularOn.list (l : List G) (h : ∀ s ∈ l, RegularOn N r b s) :
    RegularOn N r b l.prod := by
  induction l with
  | nil => exact RegularOn.one _ _ _
  | cons s t ih =>
    rw [List.prod_cons]
    exact (h s List.mem_cons_self).mul (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

theorem RegularOn.of_prefixes {g : ℕ → G}
    (h : ∀ j, 0 < j → j ≤ n → RegularOn N r b (g j)) :
    RegularOn N r b (regularElement g n) := by
  apply RegularOn.list
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact h _ (Nat.succ_pos _) (List.mem_range.mp hi)


end BUFM.Jacquet

end
end


-- Positive.RetainingNonzeroVectorsUnderProductsOfTranslations
section


/-! # Products of positive translations preserving nonzero vectors -/
noncomputable section
namespace BUFM.Jacquet
open Module Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F W B : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] {r : G →* Module.End F W} {b : B →ₗ[F] W}
    {s t : G} {N H : Subgroup G} {n : ℕ}

namespace Retained
variable {P : W → Prop}

def Stable (N : Subgroup G) (r : G →* Module.End F W) (P : W → Prop) (s : G) : Prop :=
  Contracts N s ∧ ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps N s I),
    ∀ x, P x → P (positiveSum r R x)

theorem one (N : Subgroup G) (r : G →* Module.End F W) (P : W → Prop) :
    Stable N r P 1 := by
  let C : OrdinaryReps N 1 (ULift.{u} Unit) :=
    { c := fun _ ↦ 1
      cover := fun u ↦ ⟨⟨()⟩,u,by simp⟩
      unique := fun i j _ _ ↦ Subsingleton.elim i j }
  refine ⟨fun a ↦ by simp,_,inferInstance,C,?_⟩
  intro x hx
  simpa [positiveSum,C,OrdinaryReps.line] using hx

theorem Stable.mul (hs : Stable N r P s) (ht : Stable N r P t) :
    Stable N r P (s*t) := by
  obtain ⟨h,I,fi,S,h₁⟩ := hs
  obtain ⟨k,J,fj,T,h₂⟩ := ht
  refine ⟨contracting_product h k,_,inferInstance,S.product T h k,?_⟩
  intro v hv
  have he : positiveSum r (S.product T h k) v = positiveSum r S (positiveSum r T v) := by
    rw [positiveSum,LinearMap.sum_apply,Fintype.sum_prod_type]
    rw [positiveSum,LinearMap.sum_apply,positiveSum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hh : (S.product T h k).line (i,j) = S.line i * T.line j := S.head_read T h _
    rw [hh,map_mul,Module.End.mul_apply]
  rw [he]
  exact h₁ _ (h₂ _ hv)

end Retained
end BUFM.Jacquet

end
end


-- Positive.SurvivalOfAnInvariantVectorInTheJacquetModule
section


/-! # Nonvanishing on coinvariants with no dimension restriction -/
noncomputable section
namespace BUFM.Jacquet
open Module Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F W B : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] {r : G →* Module.End F W} {b : B →ₗ[F] W}
    {s t : G} {N H : Subgroup G} {n : ℕ}

namespace Retained
variable {P : W → Prop}
theorem Stable.list (l : List G) (h : ∀ s ∈ l, Stable N r P s) :
    Stable N r P l.prod := by
  induction l with
  | nil => exact one _ _ _
  | cons s t ih =>
    rw [List.prod_cons]
    exact (h s List.mem_cons_self).mul (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

theorem Stable.of_prefixes {g : ℕ → G}
    (h : ∀ j, 0 < j → j ≤ n → Stable N r P (g j)) :
    Stable N r P (regularElement g n) := by
  apply Stable.list
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact h _ (Nat.succ_pos _) (List.mem_range.mp hi)



theorem Stable.survives [CharZero F] (hs : Stable N r P s)
    (hu : Exhausts N H s) (hr : Smooth (r.comp N.subtype))
    (hf : ∀ x, P x → x ≠ 0 ∧ ∀ n : N, r n.val x = x) {v : W} (hv : P v) :
    v ∉ coinvKer r H := by
  obtain ⟨hc,I,fi,R,h⟩ := hs
  apply Jacquet.survives (R:=R) hc hu hr
  intro m
  apply hf
  induction m with
  | zero => exact hv
  | succ m ih =>
    rw [pow_succ',End.mul_apply]
    exact h _ ih

end Retained
end BUFM.Jacquet

end
end


-- BUFM.EvaluatedMinor
section



/-! # The spanning determinant at an evaluated chart point -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Series Polynomial
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing Λ]
    {μ : Z →* Rˣ} {X₀ : LocalValues L d ν} {ρ : U →* Point d (induced (residue Λ) ν)}
    {t : U →* Point d μ} {Y : T → Point d μ} {g : J → R[X]} {f : Λ →+* R}
    {hf : ∀ z, f (ν z).val = (μ z).val}
namespace Presentation
variable {A : Presentation w d ν K m a}


variable [Fintype ξ] [Fintype T] [Fintype J]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
variable {q : MvPowerSeries (Position ξ ι T J) Λ →+* R}


variable [Fintype (Cells P)]

omit [Fintype ξ] [Fintype T] [Fintype J] [IsAdicComplete (maximalIdeal R) R] in
theorem Evaluates.minor (h : A.AtResidual X₀ ρ)
    (he : A.Evaluates f t Y g q) (hu : ∀ z, f (ν z).val = (μ z).val)
    (H : Global m K a t Y g) (ht : ∀ i, (ρ i).tag = (t i).tag) (ys : Cells P → U) :
    q (A.raw.basisElement ys) = basisDet P (fun j ↦ (t (ys j)).mat.val) := by
  haveI := toward_finite q
  have hh (z) : q (induced baseMap ν z).val = (μ z).val :=
    (DFunLike.congr_fun he.1 _).trans (hu _)
  obtain ⟨h₁,_,_⟩ := A.raw.recover_adic q hh A.dense t Y g H.cont
    (fun k ↦ (h.2 (w k)).1.trans (ht _)) H.tag (fun j ↦ (H.at_aux j).degree) he.2.2
  rw [Raw.basisElement,basisDet,basisDet,RingHom.map_det,← h₁]
  rfl

end Presentation
end BUFM.Polar

end
end


-- BUFM.IntegralRows
section


/-! # Clearing denominators of a characteristic-zero coordinate row -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Finset
universe u v w t
variable {O : Type u} [CommRing O] {M : Type v} [AddCommGroup M] [Module O M]
    {B : Type w} [CommRing B] [Algebra O B] {E : Type t} [Field E] [Algebra O E]
    {I : Type v} [Fintype I] [DecidableEq I] {b : Basis I O M}
    {f : B →+* E} {g : M →ₗ[O] E} {h : M →ₗ[O] B} {c : E}

def DefinedOver (f : B →+* E) (b : Basis I O M) (g : M →ₗ[O] E) :=
  ∀ i, ∃ x y, f y ≠ 0 ∧ g (b i)*f y = f x

theorem DefinedOver.clear (h : DefinedOver f b g)
    (ha : ∀ x, f (algebraMap O B x) = algebraMap O E x) :
    ∃ (c : E) (L : M →ₗ[O] B), c ≠ 0 ∧ ∀ x, f (L x) = c * g x := by
  choose x y hy he using h
  let z : I → B := fun i ↦ (∏ j ∈ univ.erase i, y j) * x i
  let c := ∏ j, f (y j)
  let L := b.constr O z
  have hl (i : I) : f (L (b i)) = c * g (b i) := by
    rw [show L (b i) = z i from b.constr_basis _ _ _,show c = _ from
      (Finset.prod_erase_mul univ (fun j ↦ f (y j)) (mem_univ i)).symm]
    unfold z
    rw [map_mul,map_prod,← he,mul_assoc,mul_comm (g _)]
  refine ⟨c,L,prod_ne_zero_iff.mpr (fun i _ ↦ hy i),fun v ↦ ?_⟩
  rw [← b.sum_repr v,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul L,map_smul g,Algebra.smul_def,Algebra.smul_def,map_mul,ha,hl,mul_left_comm]

theorem eigen_integral (hf : Function.Injective f) (he : ∀ x, f (h x) = c * g x)
    {T : Module.End O M} {a : B} (hv : ∀ x, g (T x) = f a * g x) (x) :
    h (T x) = a * h x := by
  apply hf
  rw [he,hv,map_mul,he,mul_left_comm]

theorem integral_nonzero (hc : c ≠ 0) (he : ∀ x, f (h x) = c*g x) {x} (hx : g x ≠ 0) :
    h x ≠ 0 := by
  intro hh
  exact mul_ne_zero hc hx (by rw [← he,hh,map_zero])

end BUFM.Control

end
end


-- BUFM.GaloisRows
section



/-! # Separation of the spherical lattice by Galois systems of eigenvalues -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

variable {E : Type u} [Field E] {r : cmGroup ρ →* Matrix ι ι E} {V : Set (Place K)}

open Spherical

open Control
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra O B]
    {s₀ : cmGroup ρ →* Matrix ι ι B} {j₀ : R →+* ResidueField B}

variable {M : Type u} [AddCommGroup M] [Module O M] {I₁ : Type u} [Fintype I₁] [DecidableEq I₁]
    {b₁ : Basis I₁ O M} {m : Ideal O} {X Y : Module.End O M}
    {a : GoodIndex ρ V → Module.End O M} {b : GoodIndex ρ S' → Module.End O M}
    {z : GoodIndex ρ V → O} {y : GoodIndex ρ S' → O}

variable [Algebra O E] {ℓ : M →ₗ[O] E}

def EigenRow (r : cmGroup ρ →* Matrix ι ι E)
    (a : GoodIndex ρ V → Module.End O M) (ℓ : M →ₗ[O] E) :=
  ∀ i x, ℓ (a i x) = (r i.g).charpoly.coeff i.i * ℓ x

omit [IsLocalRing O] in
theorem EigenRow.cleared (Y₀ : IntegralModelAt p r) [Algebra O Y₀.B] (h : EigenRow r a ℓ)
    {g : M →ₗ[O] Y₀.B} {d : E} (he : ∀ x, Y₀.b (g x) = d * ℓ x) (i : GoodIndex ρ V) (x) :
    g (a i x) = integralLabel Y₀.integral V i * g x := by
  apply eigen_integral Y₀.injective he
  intro v
  rw [h,Y₀.model_poly,Polynomial.coeff_map]
  rfl

def SplitRows (p : ℕ) [Fact p.Prime] (m : Ideal O) (b₁ : Basis I₁ O M)
    (a : GoodIndex ρ V → Module.End O M) (b : GoodIndex ρ S' → Module.End O M)
    (z : GoodIndex ρ V → O) (y : GoodIndex ρ S' → O) (E : Type u) [Field E] [Algebra O E] :=
  ∀ x : M, x ≠ 0 → ∃ (r : cmGroup ρ →* Matrix ι ι E) (Y : IntegralModelAt p r)
    (_ : Algebra O Y.B) (ℓ : M →ₗ[O] E),
    (∀ v, Y.b (algebraMap O Y.B v) = algebraMap O E v) ∧
    m ≤ Ideal.comap (algebraMap O Y.B) (maximalIdeal Y.B) ∧
    residualLabel Y.j z ∧ residualLabel Y.j y ∧ DefinedOver Y.b b₁ ℓ ∧
    EigenRow r a ℓ ∧ EigenRow r b ℓ ∧ ℓ x ≠ 0

omit [IsLocalRing O] in
theorem SplitRows.integral (h : SplitRows p m b₁ a b z y E) : SeparatedBy m a b z y := by
  intro x hx
  obtain ⟨r,D,hD,ℓ,he,hm,hz,hy,hℓ,ha,hb,hn⟩ := h x hx
  obtain ⟨d,g,hd,hg⟩ := hℓ.clear he
  exact ⟨D.B,D.ring,D.localRing,D.sep,hD,D.j,D.integral,g,hz,hy,D.adic,hm,
    ha.cleared D hg,hb.cleared D hg,integral_nonzero hd hg hn⟩

omit [IsLocalRing O] in
theorem SplitRows.projections [CharZero K] (H : Primes.Ground L p ρ) (C : Chebotarev K)
    (hv : V.Finite) (hs : S'.Finite) (hx : SphericalCut m b₁ a z X)
    (hy : SphericalCut m b₁ b y Y) (h : SplitRows p m b₁ a b z y E) : X = Y :=
  omit_spherical H C hv hs hx hy h.integral

end BUFM.Primes

end
end


-- BUFM.SurvivingRow
section


/-! # The Galois congruence on every component meeting the spherical localization -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

variable {E : Type u} [Field E] {r : cmGroup ρ →* Matrix ι ι E} {V : Set (Place K)}

open Spherical

open Control
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra O B]
    {s₀ : cmGroup ρ →* Matrix ι ι B} {j₀ : R →+* ResidueField B}

variable {M : Type u} [AddCommGroup M] [Module O M] {I₁ : Type u} [Fintype I₁] [DecidableEq I₁]
    {b₁ : Basis I₁ O M} {m : Ideal O} {X Y : Module.End O M}
    {a : GoodIndex ρ V → Module.End O M} {b : GoodIndex ρ S' → Module.End O M}
    {z : GoodIndex ρ V → O} {y : GoodIndex ρ S' → O}

variable [Algebra O E] {ℓ : M →ₗ[O] E}

omit [IsLocalRing O] in
theorem EigenRow.surviving (Y₀ : IntegralModelAt p r) [Algebra O Y₀.B]
    (h : EigenRow r a ℓ) (hc : SphericalCut m b₁ a z X)
    (he : ∀ v, Y₀.b (algebraMap O Y₀.B v) = algebraMap O E v)
    (hm : m ≤ Ideal.comap (algebraMap O Y₀.B) (maximalIdeal Y₀.B))
    (hz : residualLabel Y₀.j z) (hℓ : DefinedOver Y₀.b b₁ ℓ)
    (hx : ∃ x, ℓ (X x) ≠ 0) : Agrees V Y₀.integral Y₀.j := by
  obtain ⟨d,g,hd,hg⟩ := hℓ.clear he
  obtain ⟨x,hx⟩ := hx
  apply (matches_iff_agrees hz).mp
  intro i
  by_contra hi
  exact integral_nonzero hd hg hx ((hc.read hm (h.cleared Y₀ hg) x).2 (fun h' ↦ hi (h' i)))

/-- A surviving row is taken on the full, unlocalized space. -/
def Surviving {O : Type u} [CommRing O] [IsLocalRing O] [Algebra O E] (Y₀ : IntegralModelAt p r) (V : Set (Place K)) :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module O M) (I : Type u)
    (_ : Fintype I) (_ : DecidableEq I) (b : Basis I O M) (X : Module.End O M)
    (a : GoodIndex ρ V → Module.End O M) (z : GoodIndex ρ V → O)
    (f : M →ₗ[O] E) (_ : Algebra O Y₀.B),
    EigenRow r a f ∧ SphericalCut (maximalIdeal O) b a z X ∧
    (∀ v, Y₀.b (algebraMap O Y₀.B v) = algebraMap O E v) ∧
    maximalIdeal O ≤ Ideal.comap (algebraMap O Y₀.B) (maximalIdeal Y₀.B) ∧
    residualLabel Y₀.j z ∧ DefinedOver Y₀.b b f ∧ ∃ x, f (X x) ≠ 0

theorem Surviving.agrees {Y₀ : IntegralModelAt p r} (h : Surviving (O := O) Y₀ V) :
    Agrees V Y₀.integral Y₀.j := by
  obtain ⟨M,_,_,I,_,_,b,X,a,z,f,_,hh,hc,he,hm,hz,hf,hx⟩ := h
  exact hh.surviving Y₀ hc he hm hz hf hx

end BUFM.Primes

end
end


-- Positive.RecoverJacquet
section


/-! # Reconstructing the normalized torus character from positive eigenvalues -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Control Finset
universe u
variable {G F W V : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] {r : G →* Module.End F W} {v : W}
    {p : W →ₗ[F] V} {w : F} {n q j : ℕ} {N H : Subgroup G} {U ψ a : ℕ → F}


def partialValue (n : ℕ) (w : F) (U : ℕ → F) (j : ℕ) : F :=
  U j / w^(j*(n-j))

def recovered (n : ℕ) (w : F) (U : ℕ → F) (j : ℕ) : F :=
  partialValue n w U (j+1) / partialValue n w U j

theorem recovered_product (hw : w ≠ 0) (h0 : U 0 = 1) (hu : ∀ i ≤ n, U i ≠ 0)
    (j : ℕ) (hj : j ≤ n) :
    ∏ i ∈ range j, recovered n w U i = partialValue n w U j := by
  induction j with
  | zero => simp [partialValue,h0]
  | succ j ih =>
    have h : partialValue n w U j ≠ 0 :=
      div_ne_zero (hu j (Nat.le_of_succ_le hj)) (pow_ne_zero _ hw)
    rw [prod_range_succ,ih (Nat.le_of_succ_le hj),recovered,mul_div_cancel₀ _ h]

theorem recovered_nonzero (hw : w ≠ 0) (hu : ∀ i ≤ n, U i ≠ 0)
    (i : ℕ) (hi : i < n) : recovered n w U i ≠ 0 :=
  div_ne_zero (div_ne_zero (hu _ hi) (pow_ne_zero _ hw))
    (div_ne_zero (hu _ hi.le) (pow_ne_zero _ hw))

theorem recovered_scale (hs : w^2 = (q : F)) (hw : w ≠ 0)
    (h0 : U 0 = 1) (hu : ∀ i ≤ n, U i ≠ 0) (hj : j ≤ n) :
    U j / (q : F)^(j*(n-j)) =
      (w^(j*(n-j)))⁻¹ * ∏ i ∈ range j, recovered n w U i := by
  rw [recovered_product hw h0 hu j hj,partialValue,← hs,pow_right_comm,pow_two]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_inv,mul_assoc]

end BUFM.Jacquet

end
end


-- Positive.JacquetSystem
section



/-! # Recovery of the normalized Jacquet eigencharacter without a regular eigenvalue assumption -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Control Finset
universe u
variable {G F W V : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] {r : G →* Module.End F W} {v : W}
    {p : W →ₗ[F] V} {w : F} {n q j : ℕ} {N H : Subgroup G} {U ψ a : ℕ → F}


structure PositiveSystem (q n : ℕ) (N H : Subgroup G) (r : G →* Module.End F W)
    (v : W) (p : W →ₗ[F] V) (U : ℕ → F) (s : ℕ → G) : Prop where
  smooth : Smooth (r.comp N.subtype)
  fixed : ∀ g : N, r g.val v = v
  quotient : LinearMap.ker p ≤ coinvKer r H
  coinv : ∀ g : N, ∀ x, p (r g.val x) = p x
  empty : U 0 = 1
  exhausts : Exhausts N H (regularElement s n)
  step : ∀ j, 0 < j → j ≤ n → Contracts N (s j) ∧
    ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps N (s j) I),
      Fintype.card I = q^(j*(n-j)) ∧ positiveSum r R v = U j • v

variable {s : ℕ → G}

theorem PositiveSystem.joint [CharZero F] (D : PositiveSystem q n N H r v p U s)
    (hv : v ≠ 0) (hu : ∀ i ≤ n, U i ≠ 0) (hs : w^2 = (q : F)) (hw : w ≠ 0) :
    Joint q n N H r v p w U (recovered n w U) := by
  refine ⟨hs,hv,D.smooth,D.fixed,D.quotient,D.coinv,?_,D.empty,?_⟩
  · have h (i) (hi : 0 < i) (h : i ≤ n) : NonzeroPositive N r v (s i) := by
      obtain ⟨hc,I,f,R,_,he⟩ := D.step i hi h
      exact ⟨hc,I,f,R,_,he,hu i h⟩
    obtain ⟨hc,I,f,R,c,he,ne⟩ := positive_regular s h
    exact ⟨_,I,f,R,c,hc,D.exhausts,he,ne⟩
  intro i hi hj
  obtain ⟨_,I,f,R,hd,he⟩ := D.step i hi hj
  refine ⟨s i,I,f,R,hd,he,?_⟩
  rw [positive_torus D.coinv he,hd,Nat.cast_pow,recovered_scale hs hw D.empty hu hj]

end BUFM.Jacquet

end
end


-- BUFM.GaloisSpecialization
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000


structure IntegralLift (ρ : GK K →* Point d ν) (S : Set (Place K))
    (t : GK K →* Point e ω) : Prop where
  cont : AdicPoints t
  unram : ∀ v ∉ S, Unramified t v
  tags : ∀ x, (t x).tag = (ρ x).tag
  residual : ∀ x, ρ x = 1 → (residue Λ).mapMatrix (t x).mat.val = 1

theorem words_onto : Function.Surjective N.run.v :=
  (N.run.tower N.data.points).move.onto_limit N.words.B.free.dense

theorem limit_le : limit N.run.seq.kernels ≤ N.run.v.ker := by
  letI : Fintype N.letters := Fintype.ofFinite _
  have hc := (N.run.tower N.data.points).unmarked N.words.B.free.dense
  rw [hc]
  exact le_sup_left.trans (Subgroup.le_topologicalClosure _)

theorem kernel_pair :
    (paired p (tag ρ)).ker = (N.base.q.comp N.M.π).ker :=
  N.V.kernel_eq N.tags

theorem at_ker {x : N.M.G} (hx : N.base.q x = 1) : (N.point x).tag = 1 := by
  obtain ⟨y,rfl⟩ := N.M.onto.surjective x
  rw [N.recovers,← show tag ρ y = (ρ y).tag from rfl,← N.tags]
  exact (congrArg N.V.ζ hx).trans (map_one _)

theorem to_source [CharP (ResidueField Λ) p]
    [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ] (h : IntegralLift ρ S t) :
    ∃ v : N.M.G →* Point e ω, AdicPoints v ∧ v.comp N.M.π = t := by
  have hu (x) (hx : x ∈ (cut p ρ).ker) : ρ x = 1 :=
    congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
  exact N.M.polar h.cont h.unram (fun x hx ↦ (h.tags x).trans
    (congrArg Point.tag (hu x hx))) (fun x hx ↦ h.residual x (hu x hx))

theorem tag_at (h : IntegralLift ρ S t) (hv : v.comp N.M.π = t) (g : N.M.G) :
    (N.point g).tag = (v g).tag := by
  obtain ⟨x,rfl⟩ := N.M.onto.surjective g
  rw [N.recovers,← MonoidHom.comp_apply,hv,h.tags]

end Marking
end BUFM.Primes

end
end
