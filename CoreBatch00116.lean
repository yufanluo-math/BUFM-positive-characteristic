import CoreBatch00109
import BUFM.SubtagFine
import BUFM.DescendPoint
import BUFM.WordAdic
import BUFM.QuadraticBase
import CoreBatch00112
import BUFM.CoefficientAction
import CoreBatch00104


-- BUFM.LiftOnTags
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
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}


structure ExactLift (ρ : GK K →* Point d ν) (S : Set (Place K))
    (t : GK K →* Point e ω) (f : R →+* ResidueField Λ) : Prop where
  cont : AdicPoints t
  unram : ∀ v ∉ S, Unramified t v
  tags : ∀ x, (t x).tag = (ρ x).tag
  entries : ∀ x i j, residue Λ ((t x).mat.val i j) = f ((ρ x).mat.val i j)

namespace ExactLift
variable (h : ExactLift ρ S t f)

omit [NumberField K] in
theorem integral (h : ExactLift ρ S t f) : IntegralLift ρ S t := by
  refine ⟨h.cont,h.unram,h.tags,fun x hx ↦ Matrix.ext fun i j ↦ ?_⟩
  change residue Λ ((t x).mat.val i j) = (1 : Matrix _ _ _) i j
  rw [h.entries,hx,Point.mat_one,Units.val_one]
  exact congrArg (fun X ↦ X i j) (map_one f.mapMatrix)

omit [NumberField K] in
theorem push (h : ExactLift ρ S t f) [IsLocalHom g]
    (hg : ∀ z, g (ω z).val = (μ z).val) :
    ExactLift ρ S ((Point.map e g hg).comp t) ((ResidueField.map g).comp f) := by
  refine ⟨h.cont.push g hg,fun v hv w hw x hx ↦ ?_,h.tags,fun x i j ↦ ?_⟩
  · rw [MonoidHom.comp_apply,h.unram v hv w hw x hx,map_one]
  exact congrArg (ResidueField.map g) (h.entries x i j)

def narrow (h : ExactLift ρ S t f) :=
  Subtags.restrict t (tag ρ).range (fun x ↦ ⟨x,(h.tags x).symm⟩)

omit [NumberField K] in
theorem actual (h : ExactLift ρ S t f) :
    ExactLift (Subtags.actual ρ) S h.narrow f := by
  refine ⟨Subtags.adic _ h.cont,fun v hv w hw x hx ↦ ?_,fun x ↦ Subtype.ext (h.tags x),
    h.entries⟩
  exact (Subtags.one _).mpr (h.unram v hv w hw x hx)

omit [NumberField K] in
theorem recover (ht : (Set.range h.narrow).Finite) : (Set.range t).Finite := by
  refine (ht.image (Subtags.includePoint (tag ρ).range)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,Set.mem_range_self x,rfl⟩

end ExactLift

omit [NumberField K] [IsLocalRing Λ] [IsLocalRing B] in
theorem finite_of_mapped (hg : ∀ z, g (ω z).val = (μ z).val) (hi : Function.Injective g)
    (ht : (Set.range ((Point.map e g hg).comp t)).Finite) : (Set.range t).Finite := by
  apply Set.Finite.of_finite_image (f := Point.map e g hg) _ (Point.map_injective hg hi).injOn
  apply ht.subset
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

end Marking
end BUFM.Primes

end
end


-- BUFM.ResidueConvention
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
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}


def doubleResidue (R : Type u) [Field R] : R ≃+* ResidueField R :=
  RingEquiv.ofBijective (residue R) ⟨(residue R).injective,residue_surjective⟩

def embeddingOf (f : R →+* ResidueField Λ) : ResidueField R →+* ResidueField Λ :=
  f.comp (doubleResidue R).symm.toRingHom

omit [IsNoetherianRing Λ] in
theorem embedding_residue (f : R →+* ResidueField Λ) (x : R) :
    embeddingOf f (residue R x) = f x :=
  congrArg f ((doubleResidue R).symm_apply_apply x)

omit [IsNoetherianRing Λ] in
theorem identity_residue (x : ResidueField Λ) : ResidueField.map (RingHom.id Λ) x = x := by
  obtain ⟨x,rfl⟩ := residue_surjective x
  rfl

omit [NumberField K] in
theorem ExactLift.entries_at (h : ExactLift ρ S t f) (x : GK K) (i j : ι) :
    residue Λ ((t x).mat.val i j) =
      ResidueField.map (RingHom.id Λ) (embeddingOf f (residue R ((ρ x).mat.val i j))) := by
  rw [identity_residue,embedding_residue,h.entries]

end Marking
end BUFM.Primes

end
end


-- BUFM.QuadraticKernelTag
section


set_option autoImplicit false
noncomputable section
namespace BUFM.SingleBlock
open Polar Primes Primes.Marking Reduction Reduction.Avoidance IsLocalRing
open Matrix Catalogue Catalogue.FullSpace
universe u
variable {F K T : Type u} [Field F] [Field K] [Field T]
    [NumberField F] [NumberField K] [NumberField T] [Algebra F K] [Algebra T K]
    {V : FieldView F K} {Y : FieldView T K} {p : ℕ} [Fact p.Prime]
    {ι Z J : Type u} [Group Z] [Fintype ι] [LinearOrder ι]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {X : Catalogue S J}
    {R : Type u} [Field R] {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {s : GK T →* GL ι O}
set_option maxHeartbeats 1100000

/-- The positive coset of the real representation is precisely the
absolute group of the CM field, in the chosen geometric embedding. -/
def Positive (V : FieldView F K) (ρ : GK F →* Point d ν) : Prop :=
  ∀ g, d.δ (tag ρ g) = 1 ↔ g ∈ V.emb.range

omit [NumberField K] in
theorem positive_of_degree (h : Module.finrank F K = 2)
    (he : ∀ g, d.δ (tag ρ g) = (V.quadratic h g).val) : Positive V ρ := by
  intro g
  rw [he,← FieldView.quadratic_kernel (V' := V) h,MonoidHom.mem_ker]
  exact ⟨fun e ↦ Units.ext e,fun e ↦ congrArg Units.val e⟩

omit [NumberField K] [NumberField F] in
theorem Positive.contains (h : Positive V ρ) :
    (paired p (tag ρ)).ker ≤ V.emb.range := by
  intro g hg
  have ht : (epsilon F p g,tag ρ g) = (1,1) := hg
  apply (h g).mp
  rw [show tag ρ g = 1 from congrArg Prod.snd ht,map_one]

theorem Positive.over (h : Positive V ρ) (a : FinePoint X p ρ)
    {x : GK K} (hx : epsilon K p x = 1) : paired p (tag ρ) (V.emb x) = 1 := by
  have he : epsilon F p (V.emb x) = 1 := (V.cyclotomic p x).trans hx
  have hs : d.δ (tag ρ (V.emb x)) = 1 := (h _).mpr ⟨x,rfl⟩
  refine Prod.ext he ?_
  have hh : tag ρ (V.emb x) = tag ρ 1 :=
    a.joint _ 1 (by rw [map_one];exact congrArg Units.val he)
      (by rw [map_one];exact hs)
  exact hh.trans (map_one _)

end BUFM.SingleBlock

end
end


-- BUFM.PulledWords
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


abbrev pullWords (v : N.M.G →* Point e ω) := v.comp N.run.v

theorem pull_global (h : IntegralLift ρ S t) (ha : AdicPoints v)
    (hv : v.comp N.M.π = t) (i : T) :
    Global N.words.m N.run.seq.kernels i (N.pullWords v) 1 0 := by
  refine ⟨fun n ↦ (ha n).comp_continuous N.run.words.cont,fun _ ↦ rfl,
    fun z ↦ ?_,fun _ hx ↦ ?_,rfl⟩
  · have hi : N.pullWords v (N.words.m.inertia z) = 1 := by
      change v (N.run.v ((N.G.α N.J).m.inertia z)) = 1
      rw [N.run.words.at_inertia,map_one]
    have hf : (N.pullWords v (N.words.m.frob z)).tag = 1 := by
      change (v (N.run.v ((N.G.α N.J).m.frob z))).tag = 1
      rw [N.run.words.at_frob,← N.tag_at h hv]
      exact N.at_ker (N.run.unram z)
    rw [hi]
    refine ⟨hf,rfl,?_,Submodule.zero_mem _⟩
    change (1 : Matrix ι ι Λ) = 1 + Polynomial.aeval _ (0 : Polynomial Λ)
    rw [map_zero,add_zero]
  change v (N.run.v _) = 1
  rw [MonoidHom.mem_ker.mp (N.limit_le hx),map_one]

omit [IsLocalRing Λ] in
theorem pull_fitted (hv : v.comp N.M.π = t) {r : Reps L ι Λ}
    (hr : ∀ i (x : L.oldGroup i), r i x = (t x.val).mat) :
    N.fitted (N.pullWords v) 1 r := by
  intro i x
  have hm : N.run.v (N.words.m.localWord i x) = N.M.π x.val := N.run.on_old i x
  change ((1 : Point e ω)⁻¹ * v (N.run.v (N.words.m.localWord i x)) * 1).mat = r i x
  rw [inv_one,one_mul,mul_one,hm,← MonoidHom.comp_apply,hv,hr]

omit [IsLocalRing Λ] in
theorem pull_finite (hv : v.comp N.M.π = t) (h : (Set.range (N.pullWords v)).Finite) :
    (Set.range t).Finite := by
  apply h.subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := N.words_onto (N.M.π x)
  exact ⟨y,(congrArg v hy).trans (DFunLike.congr_fun hv x)⟩
end Marking
end BUFM.Primes

end
end


-- BUFM.SphericalSurvival
section




/-! # The residual Galois congruence from the actual localized spherical operators -/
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


open Control
variable {U : GoodIndex ρ V → ℕ → Module.End O M} {v : GoodIndex ρ V → Oˣ}
    {D : Module.End O M} {α : GoodIndex ρ V → ℕ → E} {ℓ₁ : LinearMap.range X →ₗ[O] E}
    [IsHausdorff (maximalIdeal O) O]
set_option maxHeartbeats 980000

def labelAction (U : GoodIndex ρ V → ℕ → Module.End O M) (v : GoodIndex ρ V → Oˣ) :=
  fun i : GoodIndex ρ V ↦ fullCoefficient (Fintype.card ι) (Primes.norm i.z.v) (v i) (U i) i.i

theorem survives (Y₀ : IntegralModelAt p r) [Algebra O Y₀.B]
    (h : Retained (maximalIdeal O) b₁ D (labelAction U v) z X)
    (hv : ∀ i j t, ℓ₁ (push X (U i j) t) = α i j * ℓ₁ t)
    (hs : ∀ i, Parameter (Primes.norm i.z.v) (r i.g) (α i) (algebraMap O E (v i).val))
    (he : ∀ t, Y₀.b (algebraMap O Y₀.B t) = algebraMap O E t)
    (hm : maximalIdeal O ≤ Ideal.comap (algebraMap O Y₀.B) (maximalIdeal Y₀.B))
    (hz : residualLabel Y₀.j z) (hℓ : DefinedOver Y₀.b b₁ (ℓ₁.comp X.rangeRestrict))
    (hn : ∃ x, ℓ₁ x ≠ 0) :
    Surviving (O := O) Y₀ V := by
  obtain ⟨P,hP,hx⟩ := h.retained_row hn
  refine ⟨M,_,_,I₁,_,_,b₁,P,labelAction U v,z,ℓ₁.comp X.rangeRestrict,_,?_,hP,he,hm,hz,hℓ,hx⟩
  intro i x
  exact h.extends_row (i := i) (V := ℓ₁) (parameter_value (hs i) (hv i) h.idem i.i) x

end BUFM.Primes

end
end


-- BUFM.CoordinateSurvival
section


/-! # A nonzero component supplies a coordinate witnessing the full residual congruence -/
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


open Control
variable {U : GoodIndex ρ V → ℕ → Module.End O M} {v : GoodIndex ρ V → Oˣ}
    {D : Module.End O M} {α : GoodIndex ρ V → ℕ → E} {ℓ₁ : LinearMap.range X →ₗ[O] E}
    [IsHausdorff (maximalIdeal O) O]
set_option maxHeartbeats 980000
variable {U₀ : Type u} {V₀ : LinearMap.range X →ₗ[O] (U₀ → E)}

def rowCoord (V₀ : LinearMap.range X →ₗ[O] (U₀ → E)) (k : U₀) :
    LinearMap.range X →ₗ[O] E :=
  (LinearMap.proj k).comp V₀

def IntegralCoordinates (p : ℕ) [Fact p.Prime] (r : cmGroup ρ →* Matrix ι ι E)
    (z : GoodIndex ρ V → O) (b₁ : Basis I₁ O M)
    (V₀ : LinearMap.range X →ₗ[O] (U₀ → E)) :=
  ∃ (Y₀ : IntegralModelAt p r) (_ : Algebra O Y₀.B),
    (∀ t, Y₀.b (algebraMap O Y₀.B t) = algebraMap O E t) ∧
    maximalIdeal O ≤ Ideal.comap (algebraMap O Y₀.B) (maximalIdeal Y₀.B) ∧
    residualLabel Y₀.j z ∧
    ∀ k, DefinedOver Y₀.b b₁ ((rowCoord V₀ k).comp X.rangeRestrict)

theorem IntegralCoordinates.survival
    (ht : IntegralCoordinates p r z b₁ V₀)
    (h : Retained (maximalIdeal O) b₁ D (labelAction U v) z X)
    (hv : ∀ i j t, V₀ (push X (U i j) t) = α i j • V₀ t)
    (hs : ∀ i, Parameter (Primes.norm i.z.v) (r i.g) (α i) (algebraMap O E (v i).val))
    (hn : ∃ x, V₀ x ≠ 0) :
    ∃ Y₀ : IntegralModelAt p r, Surviving (O := O) Y₀ V := by
  obtain ⟨Y₀,al,he,hm,hz,hℓ⟩ := ht
  obtain ⟨x,hx⟩ := hn
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  refine ⟨Y₀,survives (ℓ₁ := rowCoord V₀ k) Y₀ h ?_ hs he hm hz (hℓ k) ⟨x,hk⟩⟩
  exact fun i j t ↦ congrFun (hv i j t) k

end BUFM.Primes

end
end


-- Positive.GaussJacobi
section


/-! # Gauss and Jacobi sums with total multiplicative character one -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

variable [Nonempty ι]

omit [NeZero m] in
theorem jacobi_gauss (hc : Function.Injective χ) (hn : ∀ i, s i ≠ 0)
    (hs : ∑ i, s i = 0) (hψ : ψ.IsPrimitive) :
    ((Fintype.card F : L) - 1) * (∏ i, gaussSum (χ (s i)) ψ) =
      Fintype.card F * jacobi (fun i ↦ χ (s i)) := by
  rw [← fourier_sum _ hψ,← sum_erase_add _ _ (mem_univ (0 : F)),zero_frequency hc hn,
    add_zero, sum_congr (s₂ := univ.erase (0 : F)) rfl (fun a ha ↦ 
      same_frequency χ hs ψ (a := a) (mem_erase.mp ha).1),sum_const,card_erase_of_mem (mem_univ _),
    card_univ,nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos (α := F)),Nat.cast_one]

omit [NeZero m] in
theorem signed_product [CharZero L] (hc : Function.Injective χ) (hn : ∀ i, s i ≠ 0)
    (hs : ∑ i, s i = 0) (hψ : ψ.IsPrimitive) :
    (∏ i, gauss χ ψ (s i)) = (-1:L)^Fintype.card ι *
      (Fintype.card F * jacobi (fun i ↦ χ (s i)) / (Fintype.card F - 1)) := by
  have ht : (Fintype.card F : L) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := F)).ne')
  rw [← jacobi_gauss hc hn hs hψ,mul_div_cancel_left₀ _ ht]
  simp only [gauss,if_neg (hn _),prod_neg,card_univ]

end BUFM.Dwork.Fermat

end
end


-- Positive.JacobiDescent
section


/-! # Descent of the normalized sum to the coefficient field -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

variable {k : Type v} [Field k] {a : k →+* L} {χ₀ : ZMod m → F → k}
    [Nonempty ι]

def normalized (s : ι → ZMod m) (χ₀ : ZMod m → F → k) :=
  (-1:k)^Fintype.card ι * ((Fintype.card F : k) *
    (∑ x : ι → F, if ∑ i, x i = 0 then ∏ i, χ₀ (s i) (x i) else 0) /
    (Fintype.card F - 1))

omit [NeZero m] in
theorem coeff_product [CharZero L] (hc : Function.Injective χ) (hn : ∀ i, s i ≠ 0)
    (hs : ∑ i, s i = 0) (hψ : ψ.IsPrimitive) (ha : ∀ z y, a (χ₀ z y) = χ z y) :
    a (normalized s χ₀) = ∏ i, gauss χ ψ (s i) := by
  rw [signed_product hc hn hs hψ]
  simp only [normalized,jacobi,map_mul,map_pow,map_div₀,map_neg,map_one,map_natCast,
    map_sub,map_sum,map_prod,apply_ite a,map_zero,ha]

theorem line_value [CharZero L] (h : Function.Injective s)
    (hn : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0) (ho : Odd m)
    (hc : Function.Injective χ) (hψ : ψ.IsPrimitive) (i : ι) :
    (∏ x, gauss χ ψ (exponentAt s x + s i)) =
      (-1:L)^m * (Fintype.card F * jacobi (fun x ↦ χ (exponentAt s x + s i)) /
        (Fintype.card F - 1)) := by
  have hi := (surviving_iff s hn _).mpr (Set.mem_range_self i)
  rw [signed_product hc hi (character_sum h ho hs _) hψ,slot_count h]

end BUFM.Dwork.Fermat

end
end


-- Positive.FermatDeterminant
section


/-! # The determinant of Frobenius on the selected Fermat lines -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

variable {k : Type v} [Field k] {a : k →+* L} {χ₀ : ZMod m → F → k}
    [Nonempty ι] [CharZero L]

def eigenvalue (s : ι → ZMod m) (χ : AddChar (ZMod m) (MulChar F L)) (i : ι) :=
  (-1:L)^(m-2) * jacobi (fun x ↦ χ (exponentAt s x + s i)) / (Fintype.card F - 1)

theorem line_formula (h : Function.Injective s)
    (hn : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0) (ho : Odd m) (hm : 2 ≤ m)
    (hc : Function.Injective χ) (hψ : ψ.IsPrimitive) (i : ι) :
    eigenvalue s χ i * Fintype.card F = ∏ x, gauss χ ψ (exponentAt s x + s i) := by
  have he : (-1:L)^m = (-1:L)^(m-2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm,pow_add,neg_one_sq,mul_one]
  rw [line_value h hn hs ho hc hψ,he,eigenvalue]
  ring

theorem fermat_determinant (h : Function.Injective s)
    (hn : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0) (ho : Odd m) (hm : 2 ≤ m)
    (hN : Odd (Fintype.card ι)) (hc : Function.Injective χ) (hψ : ψ.IsPrimitive)
    (ha : ∀ z y, a (χ₀ z y) = χ z y) {d : k} (hd : d ≠ 0)
    (ht : a d = ∏ i, eigenvalue s χ i) :
    ∃ z : k, z^Fintype.card ι = d := by
  have hq : (Fintype.card F : k) ≠ 0 := by
    intro he
    have hz := congrArg a he
    rw [map_natCast,map_zero] at hz
    exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hz
  apply determinant_power (g := gauss χ ψ) h hN a (by simp [gauss]) _ hq hd _
    (coeff_product hc hn hs hψ ha)
  · intro z hz
    rw [map_natCast,opposite hc ho hψ z hz]
  · rw [ht,map_natCast,← card_univ (α := ι),← prod_const,← prod_mul_distrib,allLines]
    exact prod_congr rfl fun i _ ↦ line_formula h hn hs ho hm hc hψ i

end BUFM.Dwork.Fermat

end
end


-- Positive.CoordinateSum
section


/-! # A character sum over a twisted affine fibre -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}

variable {B : Type w} [Fintype B] {X : ZMod m → B → L} {π : F → B}

def multiplicity (π : F → B) (z : B) (y : F) : ℕ :=
  if y = 0 then 1 else if z = π y then Fintype.card B else 0

omit [NeZero m] [Fintype F] in
theorem sum_multiplicity {a : ZMod m} (h : ∑ z, X a z = 0)
    (hp : ∀ y, y ≠ 0 → X a (π y) = χ a y) (y : F) :
    ∑ z, X a z * (multiplicity π z y : L) = Fintype.card B * χ a y := by
  by_cases hy : y = 0
  · simp [hy,multiplicity,h,MulChar.map_zero]
  · simp [multiplicity,hy,mul_ite,hp y hy,mul_comm]

def weight (X : ZMod m → B → L) (u : ι → ZMod m) (z : ι → B) : L :=
  ∏ i, X (u i) (z i)

def countAffine (π : F → B) (z : ι → B) : ℕ :=
  ∑ y : ι → F, if ∑ i, y i = 0 then ∏ i, multiplicity π (z i) (y i) else 0

omit [NeZero m] in
theorem weighted_affine {u : ι → ZMod m} (h : ∀ i, ∑ z, X (u i) z = 0)
    (hp : ∀ i y, y ≠ 0 → X (u i) (π y) = χ (u i) y) :
    ∑ z, weight X u z * (countAffine π z : L) =
      (Fintype.card B:L)^Fintype.card ι * jacobi (fun i ↦ χ (u i)) := by
  simp only [countAffine,Nat.cast_sum,apply_ite (Nat.cast : ℕ → L),Nat.cast_prod,
    Nat.cast_zero,mul_sum,jacobi]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  by_cases hy : ∑ i, y i = 0
  · simp only [hy,if_true,weight,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i z ↦ X (u i) z * (multiplicity π z (y i):L))]
    simp only [fun i ↦ sum_multiplicity (h i) (hp i),prod_mul_distrib,prod_const,card_univ]
  · simp [hy]

end BUFM.Dwork.Fermat

end
end


-- Positive.FixedCoordinate
section


/-! # Twisted Frobenius on one affine coordinate -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

open Polynomial

theorem descends (f : F →+* E) {y : E} (hy : y ^ Fintype.card F = y) :
    ∃ b, f b = y := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let A := (X ^ Fintype.card F - X : E[X]).roots
  have ha : ∀ z, z ∈ A.toFinset ↔ z ^ Fintype.card F = z := by
    intro z
    rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_sub_X_ne_zero E hq)]
    simp [IsRoot.def,sub_eq_zero]
  have hb : univ.image f ⊆ A.toFinset := by
    intro t ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht
    rw [ha,← map_pow,FiniteField.pow_card]
  have hcard : A.toFinset.card ≤ (univ.image f).card := by
    rw [card_image_of_injective _ f.injective,card_univ]
    exact le_trans (Multiset.toFinset_card_le A)
      (le_trans (card_roots' _) (FiniteField.X_pow_card_sub_X_natDegree_eq E hq).le)
  have h : y ∈ univ.image f := by
    rw [eq_of_subset_of_card_le hb hcard,ha]
    exact hy
  simpa using h

def tag (f : F →+* E) (d : m ∣ Fintype.card F - 1) (y : F) : rootsOfUnity m E :=
  if h : y = 0 then 1 else
    (rootsOfUnity.mkOfPowEq (f y ^ ((Fintype.card F - 1) / m)) (by
      rw [← pow_mul,Nat.div_mul_cancel d,← map_pow,FiniteField.pow_card_sub_one_eq_one y h,
        map_one]))⁻¹

abbrev PointRoot (f : F →+* E) (z : rootsOfUnity m E) (y : F) :=
  {x : E // x ^ m = f y ∧ (z.val : E) * x ^ Fintype.card F = x}

theorem fixed_iff (d : m ∣ Fintype.card F - 1)
    {z : rootsOfUnity m E} {x : E} {y : F} (hy : y ≠ 0) (hx : x ^ m = f y) :
    (z.val : E) * x ^ Fintype.card F = x ↔ z = tag f d y := by
  have hx' : x ≠ 0 := fun h ↦ ((map_ne_zero f).mpr hy) (by rw [← hx,h,zero_pow (NeZero.ne m)])
  have hv : ((tag f d y).val : E) = (x ^ (Fintype.card F - 1))⁻¹ := by
    rw [tag,dif_neg hy,Subgroup.coe_inv,Units.val_inv_eq_inv_val]
    change ((f y)^((Fintype.card F-1)/m))⁻¹ = _
    rw [← hx,← pow_mul,Nat.mul_div_cancel' d]
  rw [← Subtype.val_inj,Units.ext_iff,hv]
  conv_lhs =>
    lhs; rhs; rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card F from Fintype.card_pos),pow_succ]
  rw [← mul_assoc,mul_eq_right₀ hx',← one_div (_ ^ _),eq_div_iff (pow_ne_zero _ hx')]

end BUFM.Dwork.Fermat

end
end


-- Positive.TwistFibre
section


/-! # Cardinality of each twisted power fibre -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

variable [IsAlgClosed E]

theorem twisting (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (z : rootsOfUnity m E) (y : F) :
    Finite (PointRoot f z y) ∧ Nat.card (PointRoot f z y) = multiplicity (tag f d) z y := by
  rw [multiplicity]
  by_cases hy : y = 0
  · rw [if_pos hy]
    have hz (x : PointRoot f z y) : x.val = 0 := pow_eq_zero (x.prop.1.trans (by rw [hy,map_zero]))
    haveI : Subsingleton (PointRoot f z y) := ⟨fun x t ↦ Subtype.ext ((hz x).trans (hz t).symm)⟩
    haveI : Nonempty (PointRoot f z y) :=
      ⟨⟨0,by simp [hy,zero_pow (NeZero.ne m),zero_pow (Fintype.card_pos (α := F)).ne']⟩⟩
    exact ⟨inferInstance,Nat.card_unique⟩
  rw [if_neg hy]
  by_cases he : z = tag f d y
  · rw [if_pos he]
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (f y) (NeZero.pos m)
    have hn : a ≠ 0 :=
      fun ha0 ↦ (map_ne_zero f).mpr hy (by rw [← ha,ha0,zero_pow (NeZero.ne m)])
    have hp (b : rootsOfUnity m E) : (b.val.val * a)^m = f y := by
      rw [mul_pow,(mem_rootsOfUnity' _ _).mp b.prop,one_mul,ha]
    let g : rootsOfUnity m E → PointRoot f z y := fun b ↦
      ⟨b.val.val * a,hp b,(fixed_iff d hy (hp b)).mpr he⟩
    have hg : Function.Bijective g := by
      constructor
      · intro b c h
        exact Subtype.ext (Units.ext (mul_right_cancel₀ hn (congrArg Subtype.val h)))
      · intro t
        have ht : (t.val / a)^m = 1 := by
          rw [div_pow,t.prop.1,ha,div_self ((map_ne_zero f).mpr hy)]
        refine ⟨rootsOfUnity.mkOfPowEq (t.val / a) ht,Subtype.ext ?_⟩
        exact div_mul_cancel₀ t.val hn
    exact ⟨Finite.of_surjective _ hg.2,
      (Nat.card_congr (Equiv.ofBijective g hg)).symm.trans Nat.card_eq_fintype_card⟩
  rw [if_neg he]
  haveI : IsEmpty (PointRoot f z y) := ⟨fun x ↦ he ((fixed_iff d hy x.prop.1).mp x.prop.2)⟩
  exact ⟨inferInstance,Nat.card_of_isEmpty⟩

end BUFM.Dwork.Fermat

end
end


-- Positive.ConePoints
section


/-! # The affine fixed-point count on the Fermat cone -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

def frob (q : ℕ) (z : ι → rootsOfUnity m E) (x : ι → E) : ι → E :=
  fun i ↦ (z i).val.val * (x i)^q

abbrev cone (q : ℕ) (z : ι → rootsOfUnity m E) :=
  {x : ι → E // ∑ i, (x i)^m = 0 ∧ frob q z x = x}

omit [NeZero m] [Fintype ι] in
theorem power_fixed {q : ℕ} {z : ι → rootsOfUnity m E} {x : ι → E}
    (h : frob q z x = x) (i : ι) : ((x i)^m)^q = (x i)^m := by
  have he := congrArg (fun t : E ↦ t^m) (congrFun h i)
  simpa only [frob,mul_pow,(mem_rootsOfUnity' _ _).mp (z i).prop,one_mul,← pow_mul,
    mul_comm q m] using he

abbrev Fibre (f : F →+* E) (z : ι → rootsOfUnity m E) :=
  Σ y : {t : ι → F // ∑ i, t i = 0}, ∀ i, PointRoot f (z i) (y.val i)

def fromFibre (f : F →+* E) (z : ι → rootsOfUnity m E) :
    Fibre f z → cone (Fintype.card F) z :=
  fun ⟨y,t⟩ ↦ ⟨fun i ↦ (t i).val, by
    simp only [fun i ↦ (t i).prop.1,← map_sum,y.prop,map_zero],
    funext fun i ↦ (t i).prop.2⟩

omit [NeZero m] in
theorem fibre_bijective (f : F →+* E) (z : ι → rootsOfUnity m E) :
    Function.Bijective (fromFibre f z) := by
  constructor
  · rintro ⟨y,t⟩ ⟨y',t'⟩ he
    have hh (i : ι) : (t i).val = (t' i).val := congrFun (congrArg Subtype.val he) i
    have hy : y = y' := by
      refine Subtype.ext (funext fun i ↦ f.injective ?_)
      rw [← (t i).prop.1,← (t' i).prop.1,hh i]
    subst y'
    have ht : t = t' := funext fun i ↦ Subtype.ext (hh i)
    rw [ht]
  · rintro ⟨x,hx,hz⟩
    choose y hy using fun i ↦ descends f (power_fixed hz i)
    have hs : ∑ i, y i = 0 := f.injective (by simp only [map_sum,hy,hx,map_zero])
    exact ⟨⟨⟨y,hs⟩,fun i ↦ ⟨x i,(hy i).symm,congrFun hz i⟩⟩,rfl⟩

end BUFM.Dwork.Fermat

end
end


-- Positive.ConeCount
section


/-! # Counting twisted points by the power coordinates -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

variable [IsAlgClosed E]

theorem count_cone (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (z : ι → rootsOfUnity m E) :
    Finite (cone (Fintype.card F) z) ∧ Nat.card (cone (Fintype.card F) z) =
      countAffine (tag f d) z := by
  haveI h : ∀ (b : rootsOfUnity m E) (y : F), Finite (PointRoot f b y) :=
    fun b y ↦ (twisting f d b y).1
  let e := Equiv.ofBijective _ (fibre_bijective f z)
  refine ⟨Finite.of_equiv _ e,?_⟩
  rw [← Nat.card_congr e,Fibre,Nat.card_sigma,countAffine,← sum_filter,
    sum_subtype _ (p := fun y : ι → F ↦ ∑ i, y i = 0) (by simp)]
  refine sum_congr rfl ?_
  intro y _
  rw [Nat.card_pi]
  exact prod_congr rfl fun i _ ↦ (twisting f d _ _).2

end BUFM.Dwork.Fermat

end
end


-- Positive.FixedLine
section


/-! # Fixed projective lines have fixed nonzero representatives -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

def ray (x : ι → E) := Submodule.span E {x}

abbrev FixedLine (q : ℕ) (z : ι → rootsOfUnity m E) :=
  {l : Submodule E (ι → E) // ∃ x : ι → E, x ≠ 0 ∧ ∑ i, (x i)^m = 0 ∧
    ray x = l ∧ ray (frob q z x) = l}

abbrev NonzeroPoint (q : ℕ) (z : ι → rootsOfUnity m E) :=
  {x : cone q z // x.val ≠ 0}

variable {q : ℕ} {z : ι → rootsOfUnity m E}

omit [NeZero m] [Fintype ι] in
theorem twist_scale (x : ι → E) (a : E) :
    frob q z (a • x) = a ^ q • frob q z x := by
  ext i
  simp only [frob,Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm]

omit [NeZero m] in
theorem cone_scale (a : E) {x : ι → E} (h : ∑ i, (x i)^m = 0) :
    ∑ i, ((a • x) i)^m = 0 := by
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,h,mul_zero]

def toLine (x : NonzeroPoint q z) : FixedLine q z :=
  ⟨ray x.val.val,x.val.val,x.prop,x.val.prop.1,rfl,by rw [x.val.prop.2]⟩

omit [NeZero m] in
theorem fixed_representative [IsAlgClosed E] (hq : 1 < q) :
    Function.Surjective (toLine (q := q) (z := z)) := by
  rintro ⟨l,x,hx,hs,hl,he⟩
  rw [← hl] at he
  obtain ⟨a,ha⟩ := Submodule.span_singleton_eq_span_singleton.mp he.symm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a.val⁻¹ (Nat.sub_pos_of_lt hq)
  have hn : b ≠ 0 := by
    intro hb0
    rw [hb0,zero_pow (Nat.sub_pos_of_lt hq).ne'] at hb
    exact (inv_ne_zero a.ne_zero) hb.symm
  have hv : frob q z (b • x) = b • x := by
    rw [twist_scale,← ha,Units.smul_def,smul_smul]
    conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hq.le,pow_succ,hb]
    rw [mul_right_comm,inv_mul_cancel₀ a.ne_zero,one_mul]
  refine ⟨⟨⟨b • x,cone_scale b hs,hv⟩,smul_ne_zero hn hx⟩,Subtype.ext ?_⟩
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) x).trans hl

end BUFM.Dwork.Fermat

end
end


-- Positive.LineFibre
section


/-! # Representatives of each line form a scalar torsor -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} 

variable {z : ι → rootsOfUnity m E}

def multiple (f : F →+* E) (x : NonzeroPoint (Fintype.card F) z) (a : Fˣ) :
    {y : NonzeroPoint (Fintype.card F) z // toLine y = toLine x} := by
  have hn : f a ≠ 0 := (map_ne_zero f).mpr a.ne_zero
  have ht : frob (Fintype.card F) z (f a • x.val.val) = f a • x.val.val := by
    rw [twist_scale,← map_pow,FiniteField.pow_card,x.val.prop.2]
  exact ⟨⟨⟨f a • x.val.val,cone_scale _ x.val.prop.1,ht⟩,smul_ne_zero hn x.prop⟩,
    Subtype.ext (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) _)⟩

omit [NeZero m] in
theorem multiples (f : F →+* E) (x : NonzeroPoint (Fintype.card F) z) :
    Function.Bijective (multiple f x) := by
  constructor
  · intro a b h
    have he : f a • x.val.val = f b • x.val.val :=
      congrArg (fun t ↦ t.val.val.val) h
    exact Units.ext (f.injective (smul_left_injective E x.prop he))
  · rintro ⟨y,hy⟩
    have hl : ray x.val.val = ray y.val.val := congrArg Subtype.val hy.symm
    obtain ⟨b,hb⟩ := Submodule.span_singleton_eq_span_singleton.mp hl
    rw [Units.smul_def] at hb
    have he : (b.val)^Fintype.card F = b.val := by
      apply smul_left_injective E x.prop
      have ht := congrArg (frob (Fintype.card F) z) hb
      rw [twist_scale,x.val.prop.2,y.val.prop.2] at ht
      exact ht.trans hb.symm
    obtain ⟨a,ha⟩ := descends f he
    have hn : a ≠ 0 := fun t ↦ b.ne_zero (by rw [← ha,t,map_zero])
    refine ⟨Units.mk0 a hn,Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    change f a • x.val.val = y.val.val
    rw [ha,hb]

end BUFM.Dwork.Fermat

end
end
