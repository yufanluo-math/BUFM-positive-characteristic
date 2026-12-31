import CoreBatch10314
import CoreBatch10321
import CoreBatch10311
import CoreBatch00295
import CoreBatch10012
import CoreBatch10336
import CoreBatch10375
import CoreBatch10433
import CoreBatch00496
import CoreBatch00504


-- Positive.WeakAdmissibilityBeforeTakingTheFermatCharacterSummands
section


/-! # Weak admissibility on the entire rational space at the Fermat point -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {I J : Type u} [Fintype I] [Fintype J]
    {w : I → ℤ} {a : I → ℚ_[p]} {h : ℕ}

/-- Weak admissibility in a basis splitting both the filtration and Frobenius.
The filtration is effective. A subspace is given by a basis over the prime field
and an injective map, and its filtration is the inverse image filtration. -/
structure Weak (a : I → ℚ_[p]) (w : I → ℤ) (h : ℕ) : Prop where
  invertible : ∀ i, a i ≠ 0
  lower : ∀ i, 0 ≤ w i
  upper : ∀ i, w i ≤ h
  total : hodge (p:=p) h w LinearMap.id = (LinearMap.det (frobenius a)).valuation
  subobject : ∀ (J : Type u) [Fintype J] (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (φ : (J → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])),
    Function.Injective u → (frobenius a).comp u = u.comp φ →
      hodge h w u ≤ (LinearMap.det φ).valuation

omit [Fintype I] in
theorem hodge_line (p : ℕ) [Fact p.Prime] (hl : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ h) (i : I) :
    hodge h w (line p i) = w i := by
  let z := fun _ : OneIndex.{u} ↦ w i
  have e : hodge h w (line p i) = hodge (p:=p) h z LinearMap.id := by
    unfold hodge
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [line_step]
    rfl
  rw [e,hodge_total p (fun _ ↦ hl i) (fun _ ↦ hu i)]
  simp [z,OneIndex]

theorem Weak.degree (H : Weak a w h) (i : I) : (a i).valuation = w i := by
  have le (j : I) : w j ≤ (a j).valuation := by
    have h' := H.subobject OneIndex (line p j) _ (line_inj p j) (line_stable a j)
    rw [hodge_line p H.lower H.upper,newton_total (fun _ ↦ H.invertible j)] at h'
    simpa only [OneIndex,Fintype.sum_unique] using h'
  have he := H.total
  rw [hodge_total p H.lower H.upper,newton_total H.invertible] at he
  exact ((sum_eq_sum_iff_of_le (fun j _ ↦ le j)).mp he i (mem_univ i)).symm

end BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration

end
end


-- Positive.TheFermatIsocrystalOverThePrimeFieldBeforeAnyProjection
section




/-! # The weakly admissible Fermat isocrystal over the prime field -/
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


open Origin.PrimeFiltration

structure PrimeSpace (p : ℕ) [Fact p.Prime] (ν : Slope E q) (F : FullFrobenius s E)
    (w : Characters (Slots s) m → ℤ) where
  K : Type u
  [field : Field K]
  [scalars : Algebra ℚ_[p] K]
  [finite : Module.Finite ℚ_[p] K]
  i : K →+* E
  σ : K ≃ₐ[ℚ_[p]] K
  f : ℕ
  dimension : Module.finrank ℚ_[p] K = f
  positive : 0 < f
  residue : q = p ^ f
  order : ∀ x, σ^[f] x = x
  units : ∀ u : ℚ_[p], ‖u‖ = 1 → ν.val (i (algebraMap ℚ_[p] K u)) = 0
  a : Characters (Slots s) m → ℚ_[p]
  iterate : F.Φ.val * F.X.U = F.X.U *
    (i.comp (algebraMap ℚ_[p] K)).mapMatrix ((diagonal a)^f)
  total : hodge (p:=p) (m-2) w LinearMap.id = (LinearMap.det (frobenius a)).valuation
  subobject : ∀ (J : Type u) [Fintype J]
    (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (Characters (Slots s) m → ℚ_[p]))
    (φ : (J → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])),
    Function.Injective u → (frobenius a).comp u = u.comp φ →
      hodge (m-2) w u ≤ (LinearMap.det φ).valuation

attribute [instance] PrimeSpace.field PrimeSpace.scalars PrimeSpace.finite

namespace PrimeSpace
variable {F : FullFrobenius s E} {w : Characters (Slots s) m → ℤ}
    (R : PrimeSpace p ν F w)

omit [DecidableEq ι] in
theorem extension (j : Characters (Slots s) m) :
    R.i (algebraMap ℚ_[p] R.K (R.a j ^ R.f)) = F.scalars j := by
  rw [FullFrobenius.scalars,Matrix.mul_assoc,R.iterate,← Matrix.mul_assoc,F.X.lu,one_mul,
    Matrix.diagonal_pow,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.diagonal_apply_eq]
  rfl

omit [DecidableEq ι] in
theorem nz {ξ : Eˣ} (hx : IsPrimitiveRoot ξ m) (j : Characters (Slots s) m) : R.a j ≠ 0 := by
  intro hz
  apply F.nonzero hx j
  rw [← R.extension,hz,zero_pow R.positive.ne',map_zero,map_zero]

end PrimeSpace

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.IndividualFermatSlopesFromWeakAdmissibilityOfTheFullCrystal
section



/-! # Deducing all individual slopes without any admissibility hypothesis on a line -/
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

structure WholeFermat (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (E : Type u) [Field E] where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : Eˣ
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  q : ℕ
  ν : Slope E q
  full : FullFrobenius (labels D e) E
  hodge : ∀ x, Variation (labels D e) (RingHom.id E) (f x ζ) ξ.val
  origin : PrimeSpace p ν full (hodge base).origin
  lift : ∀ x, Eigenframe (full.a.comp (symmetry (labels D e) E).subtype) (RingHom.id E)
    (hodge x).b

attribute [instance] WholeFermat.field WholeFermat.fin

namespace WholeFermat
variable (X : WholeFermat p e E)


omit [DecidableEq ι] in
theorem weak :
    Origin.PrimeFiltration.Weak X.origin.a (X.hodge X.base).origin (D.m-2) := by
  have he (j : Characters (Slots (labels D e)) D.m) :=
    degree_bounds (Dwork.Matching.admissible D e).injective
      (X.hz.map_of_injective (X.f X.base).injective)
      (IsPrimitiveRoot.coe_units_iff.mpr X.hx) ((X.hodge X.base).degree j)
  refine ⟨X.origin.nz X.hx,fun j ↦ (he j).1,?_,X.origin.total,X.origin.subobject⟩
  intro j
  have := (he j).2
  omega

def lines : PrimeFibre p e E where
  L := X.L
  S := X.S
  base := X.base
  κ := X.κ
  inj := X.inj
  f := X.f
  over := X.over
  ζ := X.ζ
  ξ := X.ξ
  hz := X.hz
  hx := X.hx
  q := X.q
  ν := X.ν
  full := X.full
  hodge := X.hodge
  origin := {
    K := X.origin.K
    i := X.origin.i
    σ := X.origin.σ
    f := X.origin.f
    dimension := X.origin.dimension
    positive := X.origin.positive
    residue := X.origin.residue
    order := X.origin.order
    units := X.origin.units
    a := X.origin.a
    nz := X.weak.invertible
    degree := X.weak.degree
    extension := X.origin.extension }
  lift := X.lift

end WholeFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheTwoKummerTorsorsForASectionAtInfinity
section



/-! # The inverse parameter of a section on the punctured base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}



open Specialization
variable {A : Generators pr} {T : Middle δ pr e k p}


namespace IntegralModel
variable (M : IntegralModel δ pr)
def pullbacks (A : Generators pr) (m p : ℕ) (ha : A.w (A.a^m) = 1)
    (J : Path δ pr Q') (t : K) : Prop :=
  ∀ v : Place K, ¬ Primes.below v ∣ m → Primes.below v ≠ p → Small v 1 t →
    ∀ w, Above w v → RadicalCover.Generic.AtDisc w t (M.sectionMap J) (M.infinity A m ha)

omit [NumberField L] [NumberField H] [Algebra L H] in
theorem pullbacks.charts {M : IntegralModel δ pr}
    {A : Generators pr} {m p : ℕ} {ha : A.w (A.a^m) = 1} {J : Path δ pr Q'} {t : K}
    (h : M.pullbacks A m p ha J t) : M.charts A m p ha J t :=
  fun v hm hp ht w hw ↦ (h v hm hp ht w hw).diagram hw ht

end IntegralModel
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.KummerPullbacksWithTheOriginalConstantField
section



/-! # The finite torsors over the given constant field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

def torsorsOnConstants (hn : Nonreal N) (P : LinePaths pr D.m) (p : ℕ)
    (M : IntegralModel (quadraticSign Q d) pr) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      M.pullbacks A D.m p ha J (algebraMap H K t)

namespace IntegralStalk

def torsorsAtInfinity {X : Betti A e hz} (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∃ M : IntegralModel (quadraticSign Q d) pr, Nonempty (T.OnModel M) ∧
    torsorsOnConstants hn P p M ha

omit [NumberField N] in
theorem torsorsAtInfinity.model {X : Betti A e hz} {T : IntegralStalk X (quadraticSign Q d) p}
    {ha : A.w (A.a^D.m) = 1} (h : T.torsorsAtInfinity hn P ha) : T.modelOnConstants hn P ha := by
  obtain ⟨M,hM,hs⟩ := h
  refine ⟨M,hM,?_⟩
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hd h₀ t ht
  exact (hs w Q' hr hd h₀ t ht).charts

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.RationalCoordinatesOfTheFilteredFermatEigenbasis
section


/-! # Rational coordinates induced by the filtered graded comparison over the prime field -/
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

variable {U : Matrix W I E} {L : Matrix I W E}
    {T : ℤ → Submodule E (W → E)} {φ : Matrix W W E} {c : I → E}

def toRational (hp : U * L = 1) (hq : L * U = 1) :
    (I → ℚ_[p]) ≃ₗ[ℚ_[p]] (W → ℚ_[p]) :=
  LinearEquiv.ofLinear (U.map q.toRingHom).mulVecLin (L.map q.toRingHom).mulVecLin
    (by
      ext x y
      simp only [LinearMap.comp_apply,mulVecLin_apply,mulVec_mulVec,← Matrix.map_mul,hp,
        Matrix.map_one _ (map_zero q.toRingHom) (map_one q.toRingHom),one_mulVec,LinearMap.id_apply])
    (by
      ext x y
      simp only [LinearMap.comp_apply,mulVecLin_apply,mulVec_mulVec,← Matrix.map_mul,hq,
        Matrix.map_one _ (map_zero q.toRingHom) (map_one q.toRingHom),one_mulVec,LinearMap.id_apply])

theorem rational_admissible {h : ℕ} (hc : Admissible h (fun j ↦ rational q (T j))
    (q.toRingHom.mapMatrix φ).mulVecLin)
    (hp : U * L = 1) (hq : L * U = 1) (hf : ∀ j, Graded.slice L w j = T j)
    (he : φ * U = U * diagonal c) :
    Admissible h (step p w) (frobenius (q ∘ c)) := by
  apply hc.transport (toRational q hp hq)
  · intro j
    rw [← hf j]
    exact restrict_step q U L hq w j
  · have he' := congrArg (fun M ↦ M.map q.toRingHom) he
    simp only [Matrix.map_mul,Matrix.diagonal_map (map_zero q.toRingHom)] at he'
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,PositiveBG.AtCoefficient.Origin.PrimeFiltration.frobenius,Matrix.toLin'_apply]
    have hD : @Matrix.diagonal I ℚ_[p] (Classical.typeDecidableEq I) _ (q ∘ c) =
        diagonal (fun i ↦ q.toRingHom (c i)) := by
      rw [Subsingleton.elim (Classical.typeDecidableEq I) (inferInstance : DecidableEq I)]
      rfl
    rw [hD]
    change φ.map q.toRingHom *ᵥ U.map q.toRingHom *ᵥ x =
      U.map q.toRingHom *ᵥ diagonal (fun i ↦ q.toRingHom (c i)) *ᵥ x
    rw [mulVec_mulVec,mulVec_mulVec,he']

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.ThePrimeFieldComparisonWithAnArbitraryRationalFrobenius
section




/-! # Primitive rational cohomology at zero before diagonalizing either operator -/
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


open Origin.PrimeFiltration

/-- R is a copy of the prime field of coefficients in the universe of
the indexing sets. Transport to the usual p-adic field uses the isomorphism τ. -/
structure RationalOrigin (p : ℕ) [Fact p.Prime] (ν : Slope E q) (F : FullFrobenius s E)
    (w : Characters (Slots s) m → ℤ) where
  K : Type u
  [field : Field K]
  [scalars : Algebra ℚ_[p] K]
  [finite : Module.Finite ℚ_[p] K]
  i : K →+* E
  σ : K ≃ₐ[ℚ_[p]] K
  f : ℕ
  dimension : Module.finrank ℚ_[p] K = f
  positive : 0 < f
  residue : q = p ^ f
  order : ∀ x, σ^[f] x = x
  units : ∀ u : ℚ_[p], ‖u‖ = 1 → ν.val (i (algebraMap ℚ_[p] K u)) = 0
  R : Type u
  [rational : Field R]
  [zero : CharZero R]
  τ : R ≃+* ℚ_[p]
  a : (Slots s → rootsOfUnity m E) →* Matrix F.W F.W R
  b : Characters (Slots s) m → (Slots s → rootsOfUnity m E) →* Rˣ
  symmetry_action : ∀ z, (i.comp ((algebraMap ℚ_[p] K).comp τ.toRingHom)).mapMatrix (a z) = F.a z
  character : ∀ t z, i (algebraMap ℚ_[p] K (τ (b t z).val)) =
    tupleChar (eigenvalue (RingHom.id E)) t.val z
  φ : Matrix F.W F.W R
  commute : ∀ z, φ * a z = a z * φ
  comparison : Filtered.Comparison a (Filtered.Origin.action b w) (RingHom.id R)
  weak : Filtered.Origin.Admissible (m-2)
    (fun j ↦ Filtered.Origin.rational τ (comparison.fil j)) (τ.toRingHom.mapMatrix φ).mulVecLin
  special : ∀ x : F.W → K, F.Φ.val *ᵥ (i ∘ x) = i ∘
    (Filtered.Origin.semilinear ((algebraMap ℚ_[p] K).comp τ.toRingHom)
      σ.toAlgHom.toRingHom φ)^[f] x

attribute [instance] RationalOrigin.field RationalOrigin.scalars RationalOrigin.finite
  RationalOrigin.rational RationalOrigin.zero

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.SeparationOfTheRationalCharactersInTheFermatComparison
section


/-! # Distinguishing the full character labels over both coefficient fields -/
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


open Origin.PrimeFiltration

namespace RationalOrigin
variable {F : FullFrobenius s E} {w : Characters (Slots s) m → ℤ}
  (Z : RationalOrigin p ν F w) {ξ : Eˣ} (hξ : IsPrimitiveRoot ξ m)

abbrev j := (algebraMap ℚ_[p] Z.K).comp Z.τ.toRingHom
abbrev embed := Z.i.comp Z.j

omit [DecidableEq ι] in
include hξ in
theorem distinguished : Filtered.Origin.distinguished (fun z t ↦ Z.embed (Z.b t z).val) := by
  intro i k h
  apply Characters.ext
  apply tuple_injective (injective_of_differences (separates (RingHom.id E).injective hξ))
  intro z
  exact (Z.character i z).symm.trans ((h z).trans (Z.character k z))

omit [DecidableEq ι] in
include hξ in
theorem rational_characters : Filtered.Origin.distinguished (fun z t ↦ (Z.b t z).val) :=
  fun i k h ↦ Z.distinguished hξ i k fun z ↦ congrArg Z.embed (h z)

omit [DecidableEq ι] in
theorem action : ∀ z, Z.embed.mapMatrix (Z.a z) * F.X.U =
    F.X.U * diagonal fun t ↦ Z.embed (Z.b t z).val := by
  intro z
  rw [Z.symmetry_action,F.right]
  congr 1
  apply congrArg diagonal
  funext t
  exact (Z.character t z).symm

omit [DecidableEq ι] in
theorem power : F.Φ.val = Z.embed.mapMatrix Z.φ ^ Z.f := by
  exact Filtered.Origin.matrix_power Z.j Z.σ.toAlgHom.toRingHom Z.φ
    (fun x ↦ Z.σ.commutes (Z.τ x)) Z.f Z.order Z.i Z.special

end RationalOrigin

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ComputingBothFermatOperatorsWithTheSameCharacterLabels
section


/-! # One rational computation for the special fibre and the unramified iterate -/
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
variable {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration

namespace RationalOrigin
variable {F : FullFrobenius s E} {w : Characters (Slots s) m → ℤ}
  (Z : RationalOrigin p ν F w) {ξ : Eˣ} (hξ : IsPrimitiveRoot ξ m)

def frame : Eigenframe Z.a (RingHom.id Z.R) Z.b :=
  (Filtered.Origin.splitAtZero Z.comparison F.X.ul F.X.lu).choose

def coeff (t : Characters (Slots s) m) :=
  (Z.frame.L * (Z.φ * Z.frame.U)) t t

def values := Z.τ ∘ Z.coeff

include hξ in
theorem initial : Z.φ * Z.frame.U = Z.frame.U * diagonal Z.coeff :=
  Filtered.Origin.preserved (r:=Z.a) (Z.rational_characters hξ)
    Z.frame.ul Z.frame.lu Z.frame.eigen Z.commute

include hξ in
theorem overClosure : Z.embed.mapMatrix Z.φ * F.X.U =
    F.X.U * Z.embed.mapMatrix (diagonal Z.coeff) :=
  Filtered.Origin.change_scalars (r:=Z.a) Z.embed (Z.distinguished hξ)
    Z.frame.ul Z.frame.lu Z.frame.eigen Z.commute Z.action

include hξ in
theorem iterate :
    F.Φ.val * F.X.U = F.X.U * (Z.i.comp (algebraMap ℚ_[p] Z.K)).mapMatrix
      ((diagonal Z.values)^Z.f) := by
  rw [Z.power,Filtered.Origin.iterate (Z.overClosure hξ),map_pow]
  have he : Z.embed.mapMatrix (diagonal Z.coeff) =
      (Z.i.comp (algebraMap ℚ_[p] Z.K)).mapMatrix (diagonal Z.values) := by
    simp only [RingHom.mapMatrix_apply,Matrix.diagonal_map (map_zero _)]
    rfl
  rw [he]

include hξ in
theorem admissible :
    Filtered.Origin.Admissible (m-2) (step p w) (Origin.PrimeFiltration.frobenius Z.values) :=
  Filtered.Origin.rational_admissible Z.τ Z.weak Z.frame.ul Z.frame.lu
    (Filtered.Origin.splitAtZero Z.comparison F.X.ul F.X.lu).choose_spec (Z.initial hξ)

end RationalOrigin

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheDiagonalComparisonFromTheRationalPrimeFieldCrystal
section


/-! # Recovering the prime field comparison from the unprojected module -/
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
variable {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration

namespace RationalOrigin
variable {F : FullFrobenius s E} {w : Characters (Slots s) m → ℤ}
  (Z : RationalOrigin p ν F w) {ξ : Eˣ} (hξ : IsPrimitiveRoot ξ m)

def prime : PrimeSpace p ν F w where
  K := Z.K
  i := Z.i
  σ := Z.σ
  f := Z.f
  dimension := Z.dimension
  positive := Z.positive
  residue := Z.residue
  order := Z.order
  units := Z.units
  a := Z.values
  iterate := Z.iterate hξ
  total := (Z.admissible hξ).total
  subobject := (Z.admissible hξ).subobject

end RationalOrigin

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.AChangeOfCoordinatesByTheRationalFrobenius
section


/-! # Invertibility and equivariance of every power of the prime field operator -/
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
variable {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration

namespace RationalOrigin
variable {F : FullFrobenius s E} {w : Characters (Slots s) m → ℤ}
  (Z : RationalOrigin p ν F w) {ξ : Eˣ} (hξ : IsPrimitiveRoot ξ m)


def step := Z.embed.mapMatrix Z.φ

theorem unit_step : IsUnit Z.step :=
  (isUnit_pow_iff Z.positive.ne').mp (Z.power ▸ F.Φ.isUnit)

theorem comm_step (h : Slots s → rootsOfUnity m E) : Commute Z.step (F.a h) := by
  rw [← Z.symmetry_action]
  unfold step
  exact (show Commute Z.φ (Z.a h) from Z.commute h).map Z.embed.mapMatrix

def shift (a : ℕ) : (F.W → E) ≃ₗ[E] (F.W → E) :=
  Matrix.toLinearEquiv' (Z.step ^ a) (Z.unit_step.pow a).invertible

theorem shift_apply (a : ℕ) (x : F.W → E) : Z.shift a x = Z.step ^ a *ᵥ x := rfl

theorem shift_comm (a : ℕ) (h : Slots s → rootsOfUnity m E) (x : F.W → E) :
    Z.shift a (F.a h *ᵥ x) = F.a h *ᵥ Z.shift a x := by
  rw [shift_apply,shift_apply,mulVec_mulVec,mulVec_mulVec,((Z.comm_step h).pow_left a).eq]

theorem shift_symm_comm (a : ℕ) (h : Slots s → rootsOfUnity m E) (x : F.W → E) :
    (Z.shift a).symm (F.a h *ᵥ x) = F.a h *ᵥ (Z.shift a).symm x := by
  apply (Z.shift a).injective
  rw [LinearEquiv.apply_symm_apply,shift_comm,LinearEquiv.apply_symm_apply]


end RationalOrigin

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.OneFilteredCrystalAtZeroOverTheRationalPrimeField
section



/-! # The graded comparison and the commuting rational isocrystal at zero -/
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


open Origin.PrimeFiltration

structure SpecialCrystal (p : ℕ) [Fact p.Prime] (ν : Slope E q) (s : ι → ZMod m)
    (w : Characters (Slots s) m → ℤ) where
  K : Type u
  [field : Field K]
  [scalars : Algebra ℚ_[p] K]
  [finite : Module.Finite ℚ_[p] K]
  i : K →+* E
  σ : K ≃ₐ[ℚ_[p]] K
  f : ℕ
  dimension : Module.finrank ℚ_[p] K = f
  positive : 0 < f
  residue : q = p ^ f
  order : ∀ x, σ^[f] x = x
  units : ∀ u : ℚ_[p], ‖u‖ = 1 → ν.val (i (algebraMap ℚ_[p] K u)) = 0
  R : Type u
  [rational : Field R]
  [zero : CharZero R]
  τ : R ≃+* ℚ_[p]
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  a : (Slots s → rootsOfUnity m E) →* Matrix W W R
  b : Characters (Slots s) m → (Slots s → rootsOfUnity m E) →* Rˣ
  character : ∀ t z, i (algebraMap ℚ_[p] K (τ (b t z).val)) =
    tupleChar (eigenvalue (RingHom.id E)) t.val z
  φ : Matrix W W R
  invertible : IsUnit φ
  commute : ∀ z, φ * a z = a z * φ
  comparison : Filtered.Comparison a (Filtered.Origin.action b w) (RingHom.id R)
  bottom : comparison.fil 0 = ⊤
  top : comparison.fil ((↑(m-2:ℕ):ℤ)+1) = ⊥
  weak : Filtered.Origin.Admissible (m-2)
    (fun j ↦ Filtered.Origin.rational τ (comparison.fil j)) (τ.toRingHom.mapMatrix φ).mulVecLin

attribute [instance] SpecialCrystal.field SpecialCrystal.scalars SpecialCrystal.finite
    SpecialCrystal.rational SpecialCrystal.zero SpecialCrystal.fin SpecialCrystal.dec

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.AFullDiagonalFrameFromTheBoundedPrimeFieldFiltration
section


/-! # Lifting and extending the rational eigenbasis from the graded Fermat comparison -/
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


open Origin.PrimeFiltration


namespace SpecialCrystal
variable {w : Characters (Slots s) m → ℤ} (Z : SpecialCrystal p ν s w)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (m:ℤ)-2)

abbrev j := (algebraMap ℚ_[p] Z.K).comp Z.τ.toRingHom
abbrev embed := Z.i.comp Z.j

def action : (Slots s → rootsOfUnity m E) →* Matrix Z.W Z.W E :=
  Z.embed.mapMatrix.toMonoidHom.comp Z.a

def frame : Eigenframe Z.a (RingHom.id Z.R) Z.b :=
  (Filtered.Origin.frameFromGrades Z.comparison (m-2+1) Z.bottom
    (by rw [Nat.cast_succ]; exact Z.top) (fun i ↦ by have := hw i; omega)).choose

def geometric : Decomposition s (RingHom.id E) Z.action where
  U := (Z.frame hw).U.map Z.embed
  L := (Z.frame hw).L.map Z.embed
  ul := by rw [← Matrix.map_mul, (Z.frame hw).ul,Matrix.map_one] <;> simp
  lu := by rw [← Matrix.map_mul, (Z.frame hw).lu,Matrix.map_one] <;> simp
  eigen z := by
    have h := congrArg (fun P ↦ Matrix.map P Z.embed) ((Z.frame hw).eigen z)
    change (Z.a z * (Z.frame hw).U).map Z.embed =
      ((Z.frame hw).U * diagonal (fun i ↦ (Z.b i z).val)).map Z.embed at h
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero _)] at h
    refine h.trans ?_
    apply congrArg (_ * ·)
    exact congrArg diagonal (funext fun i ↦ Z.character i z)

end SpecialCrystal

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheResidueFieldOperatorFromOnePrimeFieldFrobenius
section


/-! # The residue field operator and its action on the unramified scalar extension -/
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


open Origin.PrimeFiltration


namespace SpecialCrystal
variable {w : Characters (Slots s) m → ℤ} (Z : SpecialCrystal p ν s w)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (m:ℤ)-2)

def iterate : GL Z.W E := ((Z.invertible.map Z.embed.mapMatrix).pow Z.f).unit

def full : FullFrobenius s E where
  W := Z.W
  a := Z.action
  X := Z.geometric hw
  Φ := Z.iterate
  comm z := by
    have h : Commute Z.φ (Z.a z) := Z.commute z
    exact ((h.map Z.embed.mapMatrix).pow_left Z.f).eq

omit [DecidableEq ι] in
theorem onVectors (x : Z.W → Z.K) :
    Z.iterate.val *ᵥ (Z.i ∘ x) = Z.i ∘
      (Filtered.Origin.semilinear Z.j Z.σ.toAlgHom.toRingHom Z.φ)^[Z.f] x := by
  have h (a : Z.R) : Z.σ.toAlgHom.toRingHom (Z.j a) = Z.j a := Z.σ.commutes (Z.τ a)
  have hσ : Z.σ.toAlgHom.toRingHom^[Z.f] ∘ x = x := funext fun i ↦ Z.order (x i)
  rw [Filtered.Origin.semilinear_power _ _ _ h,hσ]
  funext t
  rw [Function.comp_apply,Z.i.map_mulVec,← RingHom.mapMatrix_apply,map_pow,
    ← RingHom.comp_apply,RingHom.mapMatrix_comp]
  rfl

end SpecialCrystal

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ObtainingThePrimeFieldComparisonWithoutASecondCrystal
section


/-! # Obtaining both comparison records from the same prime field crystal -/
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


open Origin.PrimeFiltration


namespace SpecialCrystal
variable {w : Characters (Slots s) m → ℤ} (Z : SpecialCrystal p ν s w)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (m:ℤ)-2)

def origin : RationalOrigin p ν (Z.full hw) w where
  K := Z.K
  scalars := Z.scalars
  finite := Z.finite
  i := Z.i
  σ := Z.σ
  f := Z.f
  dimension := Z.dimension
  positive := Z.positive
  residue := Z.residue
  order := Z.order
  units := Z.units
  R := Z.R
  rational := Z.rational
  zero := Z.zero
  τ := Z.τ
  a := Z.a
  b := Z.b
  symmetry_action _ := rfl
  character := Z.character
  φ := Z.φ
  commute := Z.commute
  comparison := Z.comparison
  weak := Z.weak
  special := Z.onVectors

end SpecialCrystal

end AtCoefficient
end BUFM.PositiveBG

end
end
