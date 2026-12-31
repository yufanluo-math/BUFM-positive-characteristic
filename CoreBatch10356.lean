import CoreBatch10318
import CoreBatch10341
import CoreBatch10304
import CoreBatch10351
import CoreBatch10344
import CoreBatch10313
import CoreBatch00464
import CoreBatch10349
import CoreBatch10350
import CoreBatch10345
import CoreBatch00402
import CoreBatch10272


-- Positive.CanonicalChartTopology
section




/-! # The local matrix topologies chosen by the definite quotient -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 850000

structure Canonical : Prop where
  original : ∀ i, (D.chosen i).t = placeTopology (L.primes i).val
  outside : ∀ z h hs, (D.away z h hs).t = placeTopology z.v

attribute [local instance] act actOld

variable (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)

variable {m : ℕ} (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)

variable {D}
open scoped Classical

omit [Fintype T] in
theorem canonical (E : Arithmetic.{u}) (h : PlaceRing.Definite.BorelTheorem E)
    (L : Catalogue S T) [Fintype T] (A : Admissible J S ℓ) (ι : Type u)
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [NumberField K'] :
    (PlaceRing.Definite.standard h L A ι).Canonical :=
  ⟨fun _ ↦ rfl,fun _ _ _ ↦ rfl⟩

theorem Canonical.primary (t : D.Canonical) (k : X.t) :
    letI := (placeTopology (L.primes k).val).top
    Continuous (localFactor (D.c X) k).inl :=
  (D.source X).coordinate_eq k _ (t.original k)

theorem Canonical.old (t : D.Canonical) (k : X.s) :
    letI := (placeTopology (L.primes k).val).top
    Continuous ((D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k)) :=
  (D.previous X).coordinate_eq k _ (t.original k)

theorem Canonical.auxiliary [DecidableEq N.J] (t : D.Canonical) (k : N.J) :
    letI : TopologicalSpace (markedFamily u k).F := (placeTopology (marked N m k)).top
    Continuous ((D.fresh sp u).sel.inl.comp (Panel.enter (markedFamily u) ι k)) := by
  have he : ((D.fresh sp u).unit k).t =
      (placeTopology (marked N m k)).scale (u k) :=
    congrArg (fun v : PanelTopology (panel (marked N m k)) ↦ PanelTopology.scale v (u k))
      (t.outside (N.run.y m k) (marked_outside m k) (sp (markedFixed N m k)))
  exact (D.fresh sp u).coordinate_eq k ((placeTopology (marked N m k)).scale (u k)) he

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RationalMatricesForCharacterPairs
section




/-! # The rational action on the entire odd-rank pencil before scalar choices -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

omit [NumberField L] [NumberField N] [Algebra L N]

def coeffMap : ℚ_[p] →+* Closure C.V.D :=
  intoClosure (V := C.V) (canonical p C.V.D).exists.choose

def matrixAt (g : Γ) := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (T.s g)

theorem matrix_image (g : Γ) :
    (coeffMap C).mapMatrix (T.matrixAt g) =
      (T.specialize C).middle.scalars.mapMatrix ((T.specialize C).middle.s g) :=
  Matrix.ext fun i j ↦ scalar_apply (V := C.V) (canonical p C.V.D).exists.choose (T.s g i j)

variable {F : Type u} [Field F] {β : F} (hb : IsPrimitiveRoot β D.m)

def symAt (X : Betti A e hz) (p : ℕ) [Fact p.Prime]
    (hb : IsPrimitiveRoot β D.m) (z : Slots (labels D e) → rootsOfUnity D.m F) :=
  (Int.castRingHom ℚ_[p]).mapMatrix (X.a (matchRoots hb (anchor_primitive hz) ∘ z))

theorem sym_image (z : Slots (labels D e) → rootsOfUnity D.m F) :
    (coeffMap C).mapMatrix (symAt X p hb z) =
      diagonalAt hb C.primitive (Coefficient.base C.V) (inc C.V) (T.specialize C).middle.a z :=
  rational_square hb hz C.primitive X.a (coeffMap C) ((Coefficient.base C.V).comp (inc C.V)) z

theorem moving_sym_image (z : Diagonal.symmetry (labels D e) F) :
    (coeffMap C).mapMatrix (symAt X p hb z.val) =
      scalarAction (matchGroup (labels D e) hb C.primitive) (T.specialize C).middle.scalars
        (T.specialize C).middle.integralAction z :=
  T.sym_image C hb z.val

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.MovingRationalComparison
section



/-! # Change of coefficients in the moving pencil on the product-one subgroup -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.movingResidue

def rationalMoving (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (q : ℕ) (g : GK K) :
    Prop := by
  haveI := res_max v
  exact Nonempty (RationalFibre D.m q r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val)
    (T.matrixAt (J.inside g)) (fun z ↦ symAt X p (PositiveBG.Orientation.tag_primitive hb r.good) z.val))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem moving_change (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (q : ℕ) (g : GK K)
    (h : T.rationalMoving J hb r q g) : (T.specialize C).middle.fibreAt J hb r q g := by
  haveI := res_max v
  obtain ⟨R⟩ := h
  have e₁ := R.push (coeffMap C)
  rw [T.matrix_image C, show (fun z : Diagonal.symmetry (labels D e) _ ↦ (coeffMap C).mapMatrix
    (symAt X p (PositiveBG.Orientation.tag_primitive hb r.good) z.val)) = _
      from funext (T.moving_sym_image C (PositiveBG.Orientation.tag_primitive hb r.good))] at e₁
  exact ⟨e₁⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.RationalFermatComparison
section



/-! # Fermat comparison over the prime field and extension to every coefficient choice -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

variable {v : Place N}
attribute [local instance] Middle.fullResidue

def rationalOrigin (g : Γ) (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact Nonempty (RationalFibre D.m (Primes.norm v) (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) (T.matrixAt g)
    (symAt X p (PositiveBG.Orientation.tag_primitive hz hv)))

omit [NumberField L] [Algebra L N] in
theorem origin_change (g : Γ) (hv : v ∉ atPrime N D.m) (h : T.rationalOrigin g hv) :
    (T.specialize C).middle.originFibre g hz hv := by
  haveI := res_max v
  obtain ⟨R⟩ := h
  have e₁ := R.push (coeffMap C)
  rw [T.matrix_image C, show (fun z ↦ (coeffMap C).mapMatrix
    (symAt X p (PositiveBG.Orientation.tag_primitive hz hv) z)) = _
      from funext (T.sym_image C (PositiveBG.Orientation.tag_primitive hz hv))] at e₁
  exact ⟨e₁⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.MovingComparisonBeforeScalars
section


/-! # Good places and inertia on a section after extension of coefficients -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.movingResidue

def along (hb : IsPrimitiveRoot β D.m) (t : K) : Prop :=
  AtGood fun z : Frobenius K ↦
    (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.s (J.inside g) = 1) ∧
      ∀ r : ReductionAt z.v t D.m, T.rationalMoving J hb r (Primes.norm z.v) z.φ⁻¹

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem along.change (hb : IsPrimitiveRoot β D.m) (h : T.along J hb t) :
    (T.specialize C).middle.allAtSection J hb t := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun z hv ↦ ⟨?_,fun r ↦ T.moving_change C J hb r _ _ ((hs z hv).2 r)⟩⟩
  intro w hw g hg
  change (canonical p C.V.D).exists.choose.mapMatrix (T.s (J.inside g)) = 1
  rw [(hs z hv).1 w hw g hg,map_one]

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OriginComparisonBeforeScalars
section


/-! # Base change for all diagonal symmetries at the zero section -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

def atZero (Q : FieldView L N) (P : LinePaths pr D.m) : Prop :=
  (∀ y : GK N, ∀ z, (Int.castRingHom ℤ_[p]).mapMatrix (X.a z) * T.s (P.zero (Q.emb y)) =
    T.s (P.zero (Q.emb y)) * (Int.castRingHom ℤ_[p]).mapMatrix (X.a z)) ∧
  AtGood fun z : Frobenius N ↦
    ∀ hv : z.v ∉ atPrime N D.m, T.rationalOrigin (P.zero (Q.emb z.φ⁻¹)) hv

omit [NumberField L] [NumberField N] [Algebra L N] in
theorem commute_change (g : Γ) (h : ∀ z, (Int.castRingHom ℤ_[p]).mapMatrix (X.a z) * T.s g =
    T.s g * (Int.castRingHom ℤ_[p]).mapMatrix (X.a z)) :
    ∀ z, (T.specialize C).middle.a z * (T.specialize C).middle.s g =
      (T.specialize C).middle.s g * (T.specialize C).middle.a z := by
  intro z
  obtain ⟨w,rfl⟩ := (Diagonal.relabel (labels D e) hz C.primitive).surjective z
  let κ := (canonical p C.V.D).exists.choose
  have h₁ := congrArg κ.mapMatrix (h w)
  have h₂ : κ.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (X.a w)) =
      bettiAt C.V.D X.a w := Matrix.ext fun i j ↦ map_intCast κ (X.a w i j)
  rw [map_mul,map_mul,h₂,← labelled hz C.primitive] at h₁
  exact h₁

omit [NumberField L] in
theorem atZero.change (h : T.atZero Q P) : (T.specialize C).middle.allAtOrigin Q P hz := by
  obtain ⟨hc,S,hS,hs⟩ := h
  exact ⟨fun y ↦ T.commute_change C _ (hc y),S,hS,fun z hv hw ↦
    T.origin_change C _ hw (hs z hv hw)⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OddPencilRationalTraces
section



/-! # The trace input at a prime uses only the rational cohomology of the pencil -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

def rationalTraces (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  T.atZero Q P ∧
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.along J ht' (algebraMap H K t)

theorem rationalTraces.traces {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.rationalTraces hn P) : T.Traces hn P := by
  intro k _ _ _ C
  refine ⟨atZero.change T C h.1,?_⟩
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht
  letI := matrixOrder ι
  exact along.change T C _ _ (h.2 w z Q' hr hd hs t ht)

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TracesWithTheGivenEmbeddingOfTheCMField
section



/-! # The trace comparisons with the image of every constant specified -/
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

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

def tracesOnConstants (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  T.atZero Q P ∧
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.along J ht' (algebraMap H K t)

theorem tracesOnConstants.all {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.tracesOnConstants hn P) : T.rationalTraces hn P := by
  refine ⟨h.1,?_⟩
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht
  exact h.2 w Q' hr hd (FieldView.Rigidity.constants_of_square hs) t ht

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TwistingOnClasses
section



/-! # A single twisting law on labelled complex isomorphism classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


/-- The local formula at good primes and the usual compatibility of
monodromy with twists, expressed for classes. -/
structure TwistBy (e : Y.C ≃+* ℂ) (R U : Data N n) (ψ : Ideals N →* Y.Cˣ) : Prop where
  satake : AtGood fun z : Frobenius N ↦ (U.good z.v).val.charpoly =
    (e (IdealValues ψ z.v) • (R.good z.v).val).charpoly
  inertia : ∀ v, Transport (R.monodromy v) (U.monodromy v)

structure Twisting (Y : Classes.{u}) : Prop extends Weights Y where
  labels : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.classes N (Fintype.card ι)).Rep), (Y.classes N _).weightZero π →
    ∃ a : (N →ₐ[ℚ] Y.C) → ι → ℤ, Y.labels π a ∧ weightZero a
  twist : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep) (a : (N →ₐ[ℚ] Y.C) → ι → ℤ)
    (b : (N →ₐ[ℚ] Y.C) → ℤ) (q : ℕ) (ψ : Ideals N →* Y.Cˣ), CM Q →
    Y.polar Q π → Y.labels π a → q ≠ 0 → InfinityType q b ψ →
    ∃ σ : (Y.classes N (Fintype.card ι)).Rep, Y.polar Q σ ∧ Y.labels σ (translate a b) ∧
      Y.TwistBy Y.complex ((Y.classes N _).parameter π) ((Y.classes N _).parameter σ) ψ

theorem compose {R S T : Matrix (Fin n) (Fin n) ℂ}
    (h : Transport R S) (g : Transport S T) : Transport R T := by
  obtain ⟨a,P,rfl⟩ := h
  obtain ⟨b,Q,rfl⟩ := g
  refine ⟨b*a,Q*P,?_⟩
  rw [Units.val_mul,Units.val_mul,_root_.mul_inv_rev,Units.val_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul]
  simp only [Matrix.mul_assoc]

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TwistOfLabelledForms
section


/-! # Reading the trace and monodromy of a twisted form -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


variable {Y}
theorem twisted_describes {R S : Data N (Fintype.card ι)}
    {P : ParameterData N ι Y.C} {ψ : Ideals N →* Y.Cˣ}
    (h : Y.TwistBy Y.complex R S ψ) (hp : Describes Y.complex R P) :
    Describes Y.complex S (P.twisted (IdealValues ψ)) := by
  refine ⟨?_,fun v ↦ compose (hp.monodromy v) (h.inertia v)⟩
  obtain ⟨D,hD,hd⟩ := AtGood.pair h.satake hp.values
  refine ⟨D,hD,?_⟩
  intro z hz
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
  obtain ⟨he,hv⟩ := hd z hz
  have ht : (S.good z.v).val.trace = (Y.complex (IdealValues ψ z.v) • (R.good z.v).val).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff,Matrix.trace_eq_neg_charpoly_coeff,he]
  change (S.good z.v).val.trace = Y.complex (IdealValues ψ z.v * P.value z.v)
  rw [ht,Matrix.trace_smul,smul_eq_mul,hv,map_mul]

theorem Twisting.forms (T : Twisting Y) : Y.forms.Twist := by
  rintro H K ι _ _ _ _ _ _ _ Q P a b q ψ ⟨hc,π,hπ,hw,hp⟩ hq hψ
  obtain ⟨σ,hσ,hb,ht⟩ := T.twist Q π a b q ψ hc hπ hw hq hψ
  exact ⟨hc,σ,hσ,hb,twisted_describes ht hp⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FiniteTwistsOnClasses
section



/-! # Finite twists at weight zero from the algebraic twisting law -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


open LocalComparison.Common
variable {Y}

theorem class_character (h : RayAvatar.ClassFieldTheorem.{u}) (hi : Nonreal N)
    {χ : GK N →* ℂˣ} (hχ : IsLocallyConstant χ) (Y : Classes.{u}) :
    ∃ q : ℕ, q ≠ 0 ∧ ∃ ψ : Ideals N →* Y.Cˣ, InfinityType q 0 ψ ∧
      AtGood fun z : Frobenius N ↦ Y.complex (IdealValues ψ z.v) = (χ z.φ⁻¹).val := by
  let d := (Units.map Y.complex.symm.toRingHom.toMonoidHom).comp χ
  have hd : IsLocallyConstant d := hχ.comp (Units.map Y.complex.symm.toRingHom.toMonoidHom)
  obtain ⟨q,hq,ψ,hψ,D,hD,hv⟩ := RayAvatar.to_ideals h hi hd
  refine ⟨q,hq,ψ,hψ,D,hD,fun z hz ↦ ?_⟩
  change Y.complex (IdealValues ψ z.v) = _
  rw [hv z hz]
  exact Y.complex.apply_symm_apply _

theorem Twisting.finite (T : Twisting Y) (h : RayAvatar.ClassFieldTheorem.{u})
    {R : Data N n} (hR : Y.packets.polarized Q R) {χ : GK N →* ℂˣ} (hχ : IsLocallyConstant χ) :
    ∃ S, Y.packets.polarized Q S ∧ FromGood.TwistGood R S χ := by
  obtain ⟨ι,_,_,hι⟩ := Catalogue.index_type.{u} n
  subst n
  obtain ⟨hc,π,hπ,hw,rfl⟩ := hR
  obtain ⟨q,hq,ψ,hψ,hd⟩ := class_character h hc.imaginary hχ Y
  obtain ⟨a,ha,h₀⟩ := T.labels (ι:=ι) π hw
  obtain ⟨σ,hσ,hs,ht⟩ := T.twist Q π a 0 q ψ hc hπ ha hq hψ
  have he : translate a 0 = a := by ext; simp [translate]
  rw [he] at hs
  obtain ⟨D,hD,hv⟩ := AtGood.pair ht.satake hd
  refine ⟨_,⟨hc,σ,hσ,T.zero σ a hs h₀,rfl⟩,D,hD,fun z hz ↦ ?_⟩
  obtain ⟨he₁,he₂⟩ := hv z hz
  rw [he₂] at he₁
  exact he₁

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CyclicOnClasses
section


/-! # Weak cyclic base change on complex cuspidal isomorphism classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


/-- The cuspidal case of weak prime cyclic base change and the infinity
type of the lift. No relation is imposed on inertia or monodromy. -/
structure Cyclic (Y : Classes.{u}) : Prop where
  quadratic : ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    {n : ℕ} (Z : FieldView N K) (π : (Y.classes N n).Rep),
    CM Z → (Y.classes N n).weightZero π → π = (Y.classes N n).dual π →
    Data.NoTwist Z ((Y.classes N n).parameter π) →
    ∃ σ : (Y.classes K n).Rep, Y.polar Z σ ∧ (Y.classes K n).weightZero σ ∧
      ((Y.classes N n).parameter π).transfer ((Y.classes K n).parameter σ)
  cyclic : ∀ {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K]
    [Algebra A K] [IsGalois N K] {n : ℕ} (Q : FieldView L N)
    (W : FieldView A K) (Z : FieldView N K) (π : (Y.classes N n).Rep),
    CM Q → CM W → Y.polar Q π → (Y.classes N n).weightZero π →
    (∀ s, ActsAsConjugation s → (Y.classes N n).move s π = (Y.classes N n).dual π) →
    (finrank N K = 1 ∨ ((finrank N K).Prime ∧ Data.NoTwist Z ((Y.classes N n).parameter π))) →
    ∃ σ : (Y.classes K n).Rep, Y.polar W σ ∧ (Y.classes K n).weightZero σ ∧
      ((Y.classes N n).parameter π).transfer ((Y.classes K n).parameter σ)

theorem operations (a : Theorems Y.space) (c : Cyclic Y) (T : Twisting Y)
    (h : RayAvatar.ClassFieldTheorem.{u}) : Y.packets.WeakOperations where
  twist _ _ _ hr hχ := T.finite h hr hχ
  quadratic := by
    rintro N K _ _ _ _ _ n Z R hc ⟨_,π,hw,hd,rfl⟩ hn
    obtain ⟨σ,hσ,hs,hg⟩ := c.quadratic Z π hc hw hd hn
    exact ⟨_,⟨hc,σ,hσ,hs,rfl⟩,hg⟩
  cyclic := by
    rintro K L N A _ _ _ _ _ _ _ _ _ _ _ _ n Q W Z R hQ hW ⟨_,π,hπ,hw,rfl⟩ ⟨τ,he,hd⟩ hn
    have e : τ = π := Cuspidal.unique (a.strong N n)
      (R:=(Y.classes N n).parameter π)
      (he ▸ (Y.classes N n).records τ) ((Y.classes N n).records π)
    subst τ
    obtain ⟨σ,hσ,hs,hg⟩ := c.cyclic Q W Z π hQ hW hπ hw hd hn
    exact ⟨_,⟨hW,σ,hσ,hs,rfl⟩,hg⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.DegreeZeroWeilCharacter
section



/-! # The unramified line at geometric Frobenius and the Lubin–Tate lines -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.LocalWeil
open Primes Reduction Isobaric Periods.LocalComparison
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 310000

variable {K F S : Type u} [Field K] [NumberField K] [Field F] [TopologicalSpace F] [Fintype S]
    {R : ReciprocitySystem.{u}} {W : Reciprocity R} {z : Frobenius K}
    {A : Theory (decomp z.w) (inertia z.w) S F} {D : S → (panel z.v).Fˣ →* Fˣ}

def tests (W : Reciprocity R) (z : Frobenius K) (D : S → (panel z.v).Fˣ →* Fˣ)
    (g : decomp z.w) (n : ℤ) (x : S → Fˣ) : Prop :=
  ∃ b : group z, Subgroup.inclusion (inside z) b = g ∧
    (panelVal z.v).order ((W.atFrob z).toUnits b) = n ∧
    (fun i ↦ D i ((W.atFrob z).toUnits b)) = x

structure Generators (W : Reciprocity R) (z : Frobenius K)
    (A : Theory (decomp z.w) (inertia z.w) S F)
    (D : S → (panel z.v).Fˣ →* Fˣ) : Prop where
  unramified : ∀ ξ : decomp z.w →* Fˣ, Continuous (values ξ) →
    (∀ g : inertia z.w, ξ (Subgroup.inclusion (inertia_le z.w) g) = 1) →
    A.character ξ (Lines.line 0 (ξ (⟨z.φ,frob_decomp z.frob⟩ : decomp z.w)⁻¹))
  lubinTate : ∀ i, Lines.Basic A (tests W z D) i (D i (panel z.v).uniformizer)

theorem Generators.zero (h : Generators W z A D)
    (ξ : decomp z.w →* Fˣ) (c : Fˣ) (hx : Lines.law (tests W z D) ξ 0 c) :
    A.character ξ (Lines.line 0 c) := by
  have hv (g : group z) :
      ξ (Subgroup.inclusion (inside z) g) = c ^ (panelVal z.v).order ((W.atFrob z).toUnits g) := by
    have he := hx.2 _ _ _ ⟨g,rfl,rfl,rfl⟩
    simpa using he
  have hi (g : inertia z.w) : ξ (Subgroup.inclusion (inertia_le z.w) g) = 1 := by
    have he := hv (incl z g)
    rw [ArtinMap.restriction,Control.Panel.Place.Valuation.zero_units,zpow_zero] at he
    exact he
  have hu : ξ (⟨z.φ,frob_decomp z.frob⟩ : decomp z.w)⁻¹ = c := by
    change ξ (Subgroup.inclusion (inside z) (frob z))⁻¹ = c
    rw [map_inv,hv,ArtinMap.valuation,zpow_neg_one,inv_inv]
  have ht := h.unramified ξ hx.1 hi
  rwa [hu] at ht

end BUFM.PositiveBG.PlaceRing.LocalWeil

end
end
