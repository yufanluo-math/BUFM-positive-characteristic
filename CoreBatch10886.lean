import Lean
import Verify
import CoreBatch10884


-- RegularSurface
section





/-! # The regular surface and the one-divisor extension -/

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

def parameters (π : A) : Fin 2 → PowerSeries A :=
  ![PowerSeries.X, PowerSeries.C A π]

theorem parameterIdeal (A : Type u) [CommRing A] :
    RingHom.ker (PowerSeries.constantCoeff A) =
      Ideal.span ({PowerSeries.X} : Set (PowerSeries A)) := by
  ext f
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]

def specialFibre (A : Type u) [CommRing A] :
    (PowerSeries A ⧸ Ideal.span ({PowerSeries.X} : Set (PowerSeries A))) ≃+* A := by
  rw [← parameterIdeal]
  exact RingHom.quotientKerEquivOfSurjective (f:=PowerSeries.constantCoeff A)
    (fun x ↦ ⟨PowerSeries.C A x,PowerSeries.constantCoeff_C x⟩)

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

theorem constant_residue [IsLocalRing A] :
    Function.Surjective ((residue A).comp (PowerSeries.constantCoeff A)) := by
  intro x
  obtain ⟨a,rfl⟩ := residue_surjective (R:=A) x
  exact ⟨PowerSeries.C A a,by simp⟩

theorem member [IsLocalRing A] (x : PowerSeries A) :
    x ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff A x ∈ maximalIdeal A := by
  rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ constant_residue),
    RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff]

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

theorem generated [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hπ : Irreducible π) :
    equations (parameters π) = maximalIdeal (PowerSeries A) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,member]
    fin_cases i
    · simp [parameters]
    · simpa [parameters] using (show π ∈ maximalIdeal A from hπ.not_isUnit)
  · intro f hf
    rw [member,hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hf
    obtain ⟨a,ha⟩ := hf
    let g := PowerSeries.C A π * PowerSeries.C A a
    have hg : g ∈ equations (parameters π) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1,rfl⟩)
    have hd : PowerSeries.X ∣ f - g := by
      rw [PowerSeries.X_dvd_iff,map_sub,sub_eq_zero]
      simpa [g] using ha
    have hs : f - g ∈ equations (parameters π) :=
      ((Ideal.span_singleton_le_iff_mem _).mpr
        (show PowerSeries.X ∈ equations (parameters π) from Ideal.subset_span ⟨0,rfl⟩))
        (Ideal.mem_span_singleton.mpr hd)
    simpa only [sub_add_cancel] using (equations (parameters π)).add_mem hs hg

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

theorem regularParameters [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hπ : Irreducible π) :
    Sequence (parameters π) := by
  refine ⟨by rw [generated hπ]; exact (maximalIdeal.isMaximal _).ne_top,?_⟩
  intro i f hf
  fin_cases i
  · have he : Set.Iio (0 : Fin 2) = ∅ := by
      ext k
      fin_cases k <;> simp
    change f * PowerSeries.X ∈ Ideal.span (parameters π '' Set.Iio 0) at hf
    change f ∈ Ideal.span (parameters π '' Set.Iio 0)
    rw [he,Set.image_empty,Ideal.span_empty,Ideal.mem_bot] at hf ⊢
    exact (mul_eq_zero.mp hf).resolve_right PowerSeries.X_ne_zero
  · have he : Set.Iio (1 : Fin 2) = {0} := by
      ext k
      fin_cases k <;> simp
    change f * PowerSeries.C A π ∈ Ideal.span (parameters π '' Set.Iio 1) at hf
    change f ∈ Ideal.span (parameters π '' Set.Iio 1)
    rw [he,Set.image_singleton,show parameters π 0 = PowerSeries.X from rfl,
      Ideal.mem_span_singleton,PowerSeries.X_dvd_iff] at hf ⊢
    rw [map_mul,PowerSeries.constantCoeff_C] at hf
    exact (mul_eq_zero.mp hf).resolve_right hπ.ne_zero

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

theorem smoothPair [IsDomain A] [IsDiscreteValuationRing A]
    [IsNoetherianRing (PowerSeries A)] (H : LocalCohomology.{u}) :
    RegularLocal (PowerSeries A) ∧ ringKrullDim (PowerSeries A) = ↑(2 : ℕ) ∧
    ∃ y : Fin 2 → PowerSeries A, y 0 = PowerSeries.X ∧
      maximalIdeal (PowerSeries A) = equations y := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨d,hd,hd'⟩ := FlatCut.dimension (HeightBound.dimensions H) (regularParameters hπ)
  rw [generated hπ,residue_dimension] at hd
  have he : d = 0 := by exact_mod_cast hd.symm
  rw [he,zero_add] at hd'
  exact ⟨⟨inferInstance,inferInstance,2,hd',parameters π,(generated hπ).symm⟩,hd',
    parameters π,rfl,(generated hπ).symm⟩

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

theorem residueTest [IsLocalRing A] (n : ℕ) :
    (n : ResidueField (PowerSeries A)) = 0 ↔ (n : ResidueField A) = 0 := by
  rw [← map_natCast (residue (PowerSeries A)),residue_eq_zero_iff,member,
    map_natCast,← residue_eq_zero_iff,map_natCast]

theorem divisorChar (A : Type u) [CommRing A] [CharZero A] :
    CharZero (PowerSeries A ⧸ Ideal.span ({PowerSeries.X} : Set (PowerSeries A))) := by
  constructor
  intro i j h
  have he := congrArg (specialFibre A) h
  rw [map_natCast,map_natCast] at he
  exact Nat.cast_injective (R:=A) he

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U]

def changeBase (V : Type u) [CommRing V] [Algebra R V] (e : T ≃ₐ[R] U) :
    (T ⊗[R] V) ≃+* (U ⊗[R] V) :=
  (Algebra.TensorProduct.congr e (AlgEquiv.refl (R:=R) (A₁:=V))).toRingEquiv

theorem changeBase_scalar (V : Type u) [CommRing V] [Algebra R V] (e : T ≃ₐ[R] U) (t : T) :
    changeBase V e (algebraMap T (T ⊗[R] V) t) = algebraMap U (U ⊗[R] V) (e t) := by
  rfl

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U]

def transport {V B : Type u} [CommRing V] [CommRing B] [Algebra R V] [Algebra S B]
    (e : T ≃ₐ[R] U) (f : T ≃ₐ[S] U) (he : ∀ t, e t = f t)
    (a : (U ⊗[R] V) ≃ₐ[U] (U ⊗[S] B)) :
    (T ⊗[R] V) ≃ₐ[T] (T ⊗[S] B) := by
  let p := ((changeBase V e).trans a.toRingEquiv).trans (changeBase B f.symm)
  refine AlgEquiv.ofRingEquiv (f:=p) ?_
  intro t
  change changeBase B f.symm (a (changeBase V e (algebraMap T (T ⊗[R] V) t))) = _
  rw [changeBase_scalar,a.commutes,changeBase_scalar,he,f.symm_apply_apply]

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U]

theorem arbitraryModel {V B : Type u} [CommRing V] [CommRing B] [Algebra R V] [Algebra S B]
    {D : Type u} [CommRing D] [Algebra D R] [Algebra D S]
    {x : D} [IsLocalization.Away x R]
    [IsLocalization.Away (algebraMap D S x) T] [IsLocalization.Away (algebraMap D S x) U]
    (ht : ∀ r : D, algebraMap S T (algebraMap D S r) = algebraMap R T (algebraMap D R r))
    (hu : ∀ r : D, algebraMap S U (algebraMap D S r) = algebraMap R U (algebraMap D R r))
    (a : (U ⊗[R] V) ≃ₐ[U] (U ⊗[S] B)) :
    Nonempty ((T ⊗[R] V) ≃ₐ[T] (T ⊗[S] B)) := by
  let f := IsLocalization.algEquiv (Submonoid.powers (algebraMap D S x)) T U
  have hp : f.toRingEquiv.toRingHom.comp (algebraMap R T) = algebraMap R U := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    ext r
    change f (algebraMap R T (algebraMap D R r)) = algebraMap R U (algebraMap D R r)
    rw [← ht,f.commutes,hu]
  let e : T ≃ₐ[R] U := AlgEquiv.ofRingEquiv (f:=f.toRingEquiv)
    (fun t ↦ DFunLike.congr_fun hp t)
  exact ⟨transport e f (fun _ ↦ rfl) a⟩

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U]

abbrev Open (x : A) (d : ℕ) :=
  Localization.Away (algebraMap A (RootRing d x) x)

def fromBase (x : A) (d : ℕ) : Localization.Away x →+* Open x d :=
  IsLocalization.Away.lift x
    (g:=(algebraMap (RootRing d x) (Open x d)).comp (algebraMap A (RootRing d x)))
    (IsLocalization.Away.algebraMap_isUnit (S:=Open x d) (algebraMap A (RootRing d x) x))

theorem fromBase_scalar (x : A) (d : ℕ) (r : A) :
    algebraMap (RootRing d x) (Open x d) (algebraMap A (RootRing d x) r) =
      fromBase x d (algebraMap A (Localization.Away x) r) :=
  (IsLocalization.Away.lift_eq x
    (g:=(algebraMap (RootRing d x) (Open x d)).comp (algebraMap A (RootRing d x)))
    (IsLocalization.Away.algebraMap_isUnit (S:=Open x d) (algebraMap A (RootRing d x) x)) r).symm

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U]

/-- SGA 1, Exposé XIII, Proposition 5.2 for one parameter on a regular local
surface. The residue field of the generic point of the divisor has
characteristic zero. The extension is read on the canonical principal open. -/
def AbhyankarSurface : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R],
    RegularLocal R → ringKrullDim R = ↑(2 : ℕ) →
    ∀ (x : R), (∃ y : Fin 2 → R, y 0 = x ∧ maximalIdeal R = equations y) →
    ∀ [_h : (Ideal.span ({x} : Set R)).IsPrime],
    CharZero (FractionRing (R ⧸ Ideal.span ({x} : Set R))) →
    ∀ (V : Type u) [CommRing V] [Algebra (Localization.Away x) V]
      [Module.Finite (Localization.Away x) V] [Module.Flat (Localization.Away x) V]
      [Algebra.Etale (Localization.Away x) V],
    ∃ d : ℕ, (d : ResidueField R) ≠ 0 ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (RootRing d x) B)
        (_ : Module.Finite (RootRing d x) B) (_ : Module.Flat (RootRing d x) B)
        (_ : Algebra.Etale (RootRing d x) B),
        letI := (fromBase x d).toAlgebra
        Nonempty ((Open x d ⊗[Localization.Away x] V) ≃ₐ[Open x d]
          (Open x d ⊗[RootRing d x] B))

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open IsLocalRing
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 112000
namespace RegularDisc
variable {A : Type u} [CommRing A]

theorem extension (H : LocalCohomology.{u}) (h : AbhyankarSurface.{u}) :
    DiscExtension.{u} := by
  intro A _ _ _ _ _ _ _ V _ _ _ _ _
  obtain ⟨h₁,_,_,_⟩ := disc_properties (R:=A)
  letI := h₁
  obtain ⟨hr,hdim,hx⟩ := smoothPair (A:=A) H
  let x := (PowerSeries.X : PowerSeries A)
  letI : (Ideal.span ({x} : Set (PowerSeries A))).IsPrime := PowerSeries.span_X_isPrime
  letI := divisorChar A
  have hc : CharZero (FractionRing (PowerSeries A ⧸ Ideal.span ({x} : Set (PowerSeries A)))) :=
    inferInstance
  obtain ⟨d,hd,B,b,i,hf,hflat,he,hb⟩ := h (PowerSeries A) hr hdim x hx hc V
  refine ⟨d,mt (residueTest d).mpr hd,B,b,i,hf,hflat,he,?_⟩
  intro T _ _ _ _ ht
  letI := (fromBase x d).toAlgebra
  obtain ⟨a⟩ := hb
  exact arbitraryModel (x:=x) (U:=Open x d) ht (fromBase_scalar x d) a

end RegularDisc
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : LocalDictionaries d.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ.flags W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_regular_surfaces : Boston.Inertial.{u,u} :=
  torsion_from_normalized_sums d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨Specialization.RadicalCover.Generic.Splitting.RegularDisc.extension
      E₁.cohomology.localGroups g.1, g.2⟩ c' a₀ r e M

theorem away_from_regular_surfaces : Boston.FiniteImage.{u,u} :=
  away_from_normalized_sums d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨Specialization.RadicalCover.Generic.Splitting.RegularDisc.extension
      E₁.cohomology.localGroups g.1, g.2⟩ c' a₀ r e M

theorem statements_from_regular_surfaces : Boston.FullResults.{u} :=
  statements_from_normalized_sums d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨Specialization.RadicalCover.Generic.Splitting.RegularDisc.extension
      E₁.cohomology.localGroups g.1, g.2⟩ c' a₀ r e M

theorem witt_from_regular_surfaces : Deformation.FullWittCorollary.{u} :=
  witt_from_normalized_sums d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨Specialization.RadicalCover.Generic.Splitting.RegularDisc.extension
      E₁.cohomology.localGroups g.1, g.2⟩ c' a₀ r e M

end BUFM.PositiveBG

end


end


-- CrystallineResidues
section





/-! # Crystalline residue representatives from the first-order Witt comparison -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace



theorem unscale {R : Type v} [CommRing R] {k : Type w} [Field k] {Y : Type u} [Field Y]
    [Algebra k Y] (j : R →+* Y) (O : Subalgebra k Y)
    {n : ℕ} (hR : IsUnit (n : R)) (hO : IsUnit (n : O))
    (a : R) (ha : j a ∈ O) :
    ∃ b : R, ∃ hb : j b ∈ O, (n:O) * (⟨j b,hb⟩ : O) = ⟨j a,ha⟩ := by
  obtain ⟨r,hr⟩ := hR.exists_right_inv
  obtain ⟨s,hs⟩ := hO.exists_right_inv
  let y := s * (⟨j a,ha⟩ : O)
  have hy : (n:O) * y = (⟨j a,ha⟩ : O) := by
    unfold y
    rw [← mul_assoc,hs,one_mul]
  have he : j (r*a) = O.val y := by
    apply (hO.map O.val).mul_right_inj.mp
    rw [← map_mul,hy,map_natCast,← map_natCast j,← map_mul,← mul_assoc,hr,one_mul]
    rfl
  refine ⟨r*a,he.symm ▸ y.property,?_⟩
  exact (congrArg ((n:O) * ·) (Subtype.ext he)).trans hy

end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace



omit [Fact p.Prime] in
theorem first_order_lift {R : Type v} [CommRing R] {k : Type w} [Field k]
    {Y : Type u} [Field Y] [Algebra k Y] {F : Type*} [Field F] [Algebra k F]
    (j : R →+* Y) (O : Subalgebra k Y) (θ : O →ₐ[k] F) (onto : Function.Surjective θ)
    (hR : IsUnit (p : R)) (hO : IsUnit (p : O))
    (approx : ∀ x : O, ∃ (m : ℕ) (a : R) (ha : j a ∈ O),
      (p:O)^m * x - (⟨j a,ha⟩ : O) ∈ (RingHom.ker θ.toRingHom)^2) :
    ScalarApproximation.representsResidues j O θ := by
  intro c
  obtain ⟨x,rfl⟩ := onto c
  obtain ⟨m,a,ha,h⟩ := approx x
  have hr : IsUnit ((p^m : ℕ) : R) := by rw [Nat.cast_pow]; exact hR.pow m
  have ho : IsUnit ((p^m : ℕ) : O) := by rw [Nat.cast_pow]; exact hO.pow m
  obtain ⟨b,hb,he⟩ := unscale j O hr ho a ha
  refine ⟨b,hb,?_⟩
  rw [pow_two,← Nat.cast_pow,← he] at h
  have hk := (Ideal.mul_le_left (I:=RingHom.ker θ.toRingHom) (J:=RingHom.ker θ.toRingHom)) h
  rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_mul] at hk
  exact (ho.map θ).mul_right_inj.mp hk.symm

end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace



theorem FirstOrder.residues {C : Package.{u}} {h : integralAt C p} (H : FirstOrder C h) :
    ScalarApproximation.representsResidues (C.atPrime p).V.ι (C.atPrime p).O (C.atPrime p).θ := by
  have hu : IsUnit (p : ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine first_order_lift (p:=p) (C.atPrime p).V.ι (C.atPrime p).O
    (C.atPrime p).θ (C.atPrime p).onto ?_ ?_ ?_
  · rw [← map_natCast (algebraMap ℚ_[p] _)]
    exact hu.map _
  · rw [← map_natCast (algebraMap ℚ_[p] _)]
    exact hu.map _
  · intro x
    obtain ⟨m,a,ha⟩ := H.dense x
    exact ⟨m,(C.F.crystal p).j a,h a,ha⟩

end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace



def filteredSurjective (C : Package.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ a : (C.F.crystal p).R, ∃ b : (C.F.crystal p).R,
    (C.atPrime p).V.ι b ∈ (C.atPrime p).O ∧ (C.F.crystal p).φ b - b = a

theorem filteredExact_iff (C : Package.{u}) (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (H : density C) :
    (full C hs hf (recover H)).filteredExact ↔ filteredSurjective C := by
  constructor
  · intro h p hp
    exact (h p).onto
  · intro h p hp
    obtain ⟨_,H₁,_⟩ := H p
    exact ⟨H₁.residues,h p⟩

end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : LocalDictionaries d.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ.flags W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_crystalline_residues : Boston.Inertial.{u,u} :=
  torsion_from_regular_surfaces d Λ W E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1,(Tilt.Division.filteredExact_iff P
      (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx).mpr hΦ.2⟩ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_crystalline_residues : Boston.FiniteImage.{u,u} :=
  away_from_regular_surfaces d Λ W E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1,(Tilt.Division.filteredExact_iff P
      (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx).mpr hΦ.2⟩ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_crystalline_residues : Boston.FullResults.{u} :=
  statements_from_regular_surfaces d Λ W E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1,(Tilt.Division.filteredExact_iff P
      (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx).mpr hΦ.2⟩ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_crystalline_residues : Deformation.FullWittCorollary.{u} :=
  witt_from_regular_surfaces d Λ W E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1,(Tilt.Division.filteredExact_iff P
      (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx).mpr hΦ.2⟩ hP hL
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
