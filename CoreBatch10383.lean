import CoreBatch10376
import BUFM.FiniteInertiaSupport
import CoreBatch10377
import CoreBatch00498


-- Positive.DensityWithInertiaErrors
section



/-! # Density with two independently chosen inertia errors -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace ConjugateArtin
/-- A pair of inertia errors at conjugate primes can be made small
simultaneously while the geometric Frobenius approximates any given
element. No compatible lift of the collection of Frobenii is needed. -/
theorem with_errors (C : Chebotarev L)
    (U : Set (GK L × GK L × GK L)) (hu : IsClosed U)
    (h : ∀ z : Frobenius L, ∃ a b, InertiaAt z.w a ∧
      (∃ l, Above l (moved J.toRingEquiv z.v) ∧ InertiaAt l b) ∧ (z.φ⁻¹,a,b) ∈ U)
    (x : GK L) : (x,1,1) ∈ U := by
  haveI := compact_galois (K:=L)
  haveI : TotallyDisconnectedSpace (GK L) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  rw [← hu.closure_eq]
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨V,hV,B,hB,hp⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨V₀,hV₀,h₀,hx⟩ := mem_nhds_iff.mp hV
  obtain ⟨A,hA,D,hD,he⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨T,hT,ht,h₁⟩ := mem_nhds_iff.mp (inter_mem hA hD)
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ht h₁
  obtain ⟨S,hS,hs⟩ := InertialSupport.support N
  obtain ⟨z,hz,hg⟩ := C.geometric
    (hS.union (hS.preimage (moved_injective J.toRingEquiv).injOn)) h₀ ⟨x,hx⟩
  obtain ⟨a,b,ha,⟨l,hl,hb⟩,hu⟩ := h z
  have hm := hT (hN (hs _ (fun e ↦ hz (.inl e)) _ z.frob.1 _ ha))
  have hn := hT (hN (hs _ (fun e ↦ hz (.inr e)) _ hl _ hb))
  exact ⟨_,hp ⟨hV₀ hg,he ⟨hm.1,hn.2⟩⟩,hu⟩

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMFrobeniusWithErrors
section



/-! # Compatibility of the two Artin images on Frobenius up to inertia -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace ConjugateArtin

variable {s : AlgebraicClosure L ≃+* AlgebraicClosure L}
  (hs : ∀ a, s (algebraMap L _ a) = algebraMap L _ (J a))

variable {B : ArtinCompatibility W L}
    {χ : GK L →* TopologicalAbelianization (GK L)}
    (hχ : ∀ t g, B.ρ t = NormSymbol.projection _ g → χ g = B.ρ (D.action t))

include hχ in
theorem frob_errors (hr : ActsAsConjugation J) (hd : SplitPlace.LocalAction D)
    (z : Frobenius L) :
    ∃ a b, InertiaAt z.w a ∧ (∃ l, Above l (moved J.toRingEquiv z.v) ∧ InertiaAt l b) ∧
      χ (a * z.φ⁻¹) = NormSymbol.projection _ (b * onGroup hs z.φ⁻¹) := by
  let z' : Frobenius L := ⟨_,_,_,frobenius hs hr z⟩
  obtain ⟨a,ha,ea⟩ := B.field.geometric z
  obtain ⟨b,hb,eb⟩ := B.field.geometric z'
  obtain ⟨u,hu⟩ := move_prime hd B (over_moved J z.v)
  obtain ⟨c,hc,ec⟩ := B.field.units _ _ z'.frob.1 u
  refine ⟨a,c*b,ha,⟨_,z'.frob.1,(inertia _).mul_mem hc hb⟩,?_⟩
  rw [hχ _ _ ea,hu,map_mul]
  change B.field.ρ (B.field.uniform z'.v) * B.field.ρ (single z'.v u) = _
  rw [ec,eb,mul_comm,← map_mul,map_inv,← mul_assoc]

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.EquivariantGlobalArtin
section



/-! # Equivariance of the global Artin map under the CM automorphism -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace ConjugateArtin

variable {s : AlgebraicClosure L ≃+* AlgebraicClosure L}
  (hs : ∀ a, s (algebraMap L _ a) = algebraMap L _ (J a))

variable {B : ArtinCompatibility W L}
    {χ : GK L →* TopologicalAbelianization (GK L)}
    (hχ : ∀ t g, B.ρ t = NormSymbol.projection _ g → χ g = B.ρ (D.action t))

theorem separated (L : Type u) [Field L] : T2Space (TopologicalAbelianization (GK L)) := by
  haveI := Subgroup.isClosed_topologicalClosure (commutator (GK L))
  exact inferInstanceAs (T2Space (GK L ⧸ (commutator (GK L)).topologicalClosure))

include hχ in
theorem by_density (hr : ActsAsConjugation J) (hd : SplitPlace.LocalAction D)
    (C : Chebotarev L) (hc : Continuous χ) (g : GK L) :
    χ g = NormSymbol.projection _ (onGroup hs g) := by
  let U := {x : GK L × GK L × GK L |
    χ (x.2.1 * x.1) = NormSymbol.projection _ (x.2.2 * onGroup hs x.1)}
  haveI := separated L
  have ha : Continuous (NormSymbol.projection (GK L)) := QuotientGroup.continuous_mk
  have hu : IsClosed U :=
    isClosed_eq (hc.comp (continuous_snd.fst.mul continuous_fst))
      (ha.comp (continuous_snd.snd.mul ((continuous_group hs).comp continuous_fst)))
  have he : χ (1*g) = NormSymbol.projection _ (1*onGroup hs g) :=
    with_errors C U hu (frob_errors hs hχ hr hd) g
  rwa [one_mul,one_mul] at he

include hs in
theorem natural (hr : ActsAsConjugation J) (hd : SplitPlace.LocalAction D)
    (I : GlobalSymbol.Integral D) (C : Chebotarev L)
    (t : Ideles L) (g : GK L) (hg : B.ρ t = NormSymbol.projection _ g)
    (y : GK L) (hy : ∀ x, actOn g (s x) = s (actOn y x)) :
    B.ρ (D.action t) = NormSymbol.projection _ y := by
  haveI := separated L
  obtain ⟨χ,hc,hχ⟩ := (SplitPlace.absolute B.field I).descend
    (B.ρ.comp D.action) (B.continuous.comp (continuous_action hd)) (fun x ↦ by
      rw [MonoidHom.comp_apply,D.equiv]
      exact (B.kernel _).mpr (subset_closure ⟨_,rfl⟩))
  have he : onGroup hs g = y := by
    apply AlgEquiv.ext
    intro x
    exact s.injective ((commutes hs g x).trans (hy x))
  exact (hχ t g hg).symm.trans ((by_density hs (B:=B) hχ hr hd C hc g).trans
    (congrArg (NormSymbol.projection _) he))

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMModulus
section


/-! # Quadratic idele input independent of the global Artin map -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

/-- The quadratic extension and the local values of the finite
modulus. There is no choice of a global reciprocity homomorphism
in this input. -/
def CMModulus.{a} : Prop :=
  ∀ {F L : Type a} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) (_ : RealPart F J),
    ∃ (D : QuadraticData F J), GlobalSymbol.Integral D ∧ SplitPlace.LocalAction D ∧
      (∀ (v : Place L) (a : (integers v)ˣ), D.upstairs (single v a) = 1) ∧
      ∀ v : Place L, (D.upstairs (slot v (panel v).uniformizer)).val = (Primes.norm v : ℚ)⁻¹

theorem CMModulus.laws (I : CMModulus.{u}) (E : SerreInputs.{u})
    (G : GlobalReciprocity W) : ModulusLaws G.fields := by
  intro F L _ _ _ _ _ J h
  obtain ⟨D,hi,hd,hu,hf⟩ := I J h
  refine ⟨D,⟨hi,hu,?_⟩,hd,hf⟩
  intro s hs
  exact ConjugateArtin.natural (B:=G.symbol L h.imaginary) hs h.conjugate hd hi (E.split L)

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TheRangeOfARationalMapAfterExtensionToAPeriodAlgebra
section


/-! # Comparison maps on images over the rational period algebra -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}


namespace ComparisonMaps
variable {D M : Type u} [AddCommGroup D] [Module K D]
  [AddCommGroup M] [Module k M]
  (a : D →ₗ[K] V) (b : M →ₗ[k] W) (s : (R ⊗[K] D) ≃ₗ[R] (R ⊗[k] M))

theorem rangeChange (R : Type u) [CommRing R] [Algebra k R] (b : M →ₗ[k] W) :
    LinearMap.range (b.baseChange R) = (LinearMap.range b).baseChange R := by
  rw [← Submodule.map_top, ← Submodule.baseChange_top (R := k) (M := M) R,
    generators,generators,Submodule.map_span,Set.image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨m,_,rfl⟩
    exact ⟨b m,⟨m,rfl⟩,(LinearMap.baseChange_tmul b (1 : R) m).symm⟩
  · rintro ⟨_,⟨m,rfl⟩,rfl⟩
    exact ⟨m,Submodule.mem_top,LinearMap.baseChange_tmul b (1 : R) m⟩

def natural (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (s : (R ⊗[K] D) ≃ₗ[R] (R ⊗[k] M)) (a : D →ₗ[K] V) (b : M →ₗ[k] W) : Prop :=
  ∀ x, value e (a x) = b.baseChange R (value s x)

theorem square (h : natural e s a b) :
    e.toLinearMap.comp (a.baseChange R) = (b.baseChange R).comp s.toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c d =>
    rw [show c ⊗ₜ[K] d = c • (1 ⊗ₜ[K] d) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul]
    congr 1
    rw [LinearMap.comp_apply,LinearMap.baseChange_tmul]
    exact h d

theorem images (h : natural e s a b) : Matched e (LinearMap.range a) (LinearMap.range b) := by
  have he := congrArg LinearMap.range (square a b s h)
  rw [LinearMap.range_comp,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,
    rangeChange,rangeChange] at he
  exact he

end ComparisonMaps
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ImagesOfRationalSubrepresentationsAndAdmissibleInclusions
section


/-! # Applying functoriality to admissible inclusions and to subrepresentations -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}


namespace ComparisonMaps
variable {D M : Type u} [AddCommGroup D] [Module K D]
  [AddCommGroup M] [Module k M]
  (a : D →ₗ[K] V) (b : M →ₗ[k] W) (s : (R ⊗[K] D) ≃ₗ[R] (R ⊗[k] M))

/-- A rational realization and the morphism induced by the inclusion of C.
The comparison identity is required only on the original vector space. -/
def realized (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M)
    (s : (R ⊗[K] C) ≃ₗ[R] (R ⊗[k] M)) (b : M →ₗ[k] W), natural e s C.subtype b

/-- On a rational subrepresentation use the induced map of period modules.
The image has the induced filtration by strictness. -/
def strictImage (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (weak : Submodule K V → Prop) (U : Submodule k W) : Prop :=
  ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module K D)
    (s : (R ⊗[K] D) ≃ₗ[R] (R ⊗[k] U)) (a : D →ₗ[K] V),
    weak (LinearMap.range a) ∧ natural e s a U.subtype

theorem realized.matching (h : realized e C) :
    ∃ U : Submodule k W, Matched e C U := by
  obtain ⟨M,_,_,s,b,hb⟩ := h
  have t := images _ _ _ hb
  rw [Submodule.range_subtype] at t
  exact ⟨_,t⟩

theorem strictImage.matching {weak : Submodule K V → Prop} (h : strictImage e weak U) :
    ∃ C, weak C ∧ Matched e C U := by
  obtain ⟨D,_,_,s,a,ha,hs⟩ := h
  have t := images _ _ _ hs
  rw [Submodule.range_subtype] at t
  exact ⟨_,ha,t⟩

end ComparisonMaps
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheCanonicalPeriodSubspaceOfARationalSubrepresentation
section


/-! # Identify the period module of a rational subrepresentation inside the ambient module -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}


namespace ComparisonMaps
variable {D M : Type u} [AddCommGroup D] [Module K D]
  [AddCommGroup M] [Module k M]
  (a : D →ₗ[K] V) (b : M →ₗ[k] W) (s : (R ⊗[K] D) ≃ₗ[R] (R ⊗[k] M))

def periods (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (U : Submodule k W) :
    Submodule K V where
  carrier := {x | value e x ∈ U.baseChange R}
  zero_mem' := by simp [value]
  add_mem' := by
    intro x y hx hy
    change value e x ∈ U.baseChange R at hx
    change value e y ∈ U.baseChange R at hy
    change value e (x+y) ∈ U.baseChange R
    rw [value,tmul_add,map_add]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro c x hx
    change value e x ∈ U.baseChange R at hx
    change value e (c • x) ∈ U.baseChange R
    rw [value,← smul_tmul,Algebra.smul_def,← smul_eq_mul,← smul_tmul',map_smul]
    exact Submodule.smul_mem _ _ hx

variable [Nontrivial R]

theorem canonical (h : Matched e C U) : periods e U = C := by
  ext x
  exact h.left x

theorem image_is_periods (h : natural e s a b) :
    LinearMap.range a = periods e (LinearMap.range b) :=
  (canonical (images _ _ _ h)).symm

theorem on_subrepresentations {weak : Submodule K V → Prop} (h : strictImage e weak U) :
    weak (periods e U) ∧ Matched e (periods e U) U := by
  obtain ⟨C,hw,hm⟩ := h.matching
  rw [canonical hm]
  exact ⟨hw,hm⟩

end ComparisonMaps
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ComparisonOnRationalMorphismsBeforeFiniteDescent
section



/-! # Morphisms between rational objects over the field of semistability -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

open ComparisonMaps

structure Morphisms (k : Type v) [Field k] [Algebra k E]
    (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    (f : E → V → V) (d : H → V → V)
    (r : G →* Matrix ι ι E) (weak : Submodule K V → Prop) where
  π : G →* H
  onto : Function.Surjective π
  σ : G → R →ₐ[k] R
  e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))
  coefficients : ∀ a x, operate (AlgHom.id k R) (scalarOp k ι a) (value e x) = value e (f a x)
  descent : ∀ g x, operate (σ g) (matrixOp k r g) (value e x) = value e (d (π g) x)
  admissible : ∀ C, weak C → realized e C
  subrepresentation : ∀ U : Submodule k (ι → E), overKernel π r U →
    strictImage e weak U


namespace Morphisms

variable {f : E → V → V} {d : H → V → V}
    {r : G →* Matrix ι ι E} {weak : Submodule K V → Prop}
    (Y : Morphisms k R f d r weak)

def rational : Rational k R f d r weak where
  π := Y.π
  onto := Y.onto
  σ := Y.σ
  e := Y.e
  coefficients := Y.coefficients
  descent := Y.descent
  admissible := fun C h ↦ (Y.admissible C h).matching
  subrepresentation := fun U h ↦ (Y.subrepresentation U h).matching

include Y in
theorem ambient [Nontrivial R] : weak ⊤ := by
  have w := Y.subrepresentation ⊤ (fun _ _ _ _ ↦ Submodule.mem_top)
  have h := (on_subrepresentations w).1
  have ht : periods Y.e ⊤ = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    change value Y.e x ∈ (⊤ : Submodule k (ι → E)).baseChange R
    rw [Submodule.baseChange_top]
    exact Submodule.mem_top
  rwa [ht] at h

end Morphisms
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ReadingARationalComparisonInTheChosenCoefficientEmbedding
section


/-! # Projection of the rational comparison to the given embedding -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}

def coords : (ι → E) →ₗ[k] (Fin n → C) :=
  LinearMap.pi fun b ↦ i.toLinearMap.comp (LinearMap.proj (d b))

def project : (R ⊗[k] (ι → E)) →ₗ[k] (Fin n → C) :=
  TensorProduct.lift
    ((LinearMap.lsmul C ((ι → E) →ₗ[k] (Fin n → C))).restrictScalars k
      |>.flip (coords d i) |>.comp j.toLinearMap)

theorem project_pure (b : R) (v : ι → E) :
    project d i j (b ⊗ₜ[k] v) = j b • (fun t ↦ i (v (d t))) := by
  rw [project,lift.tmul]
  rfl

theorem project_scale (b : R) (x : R ⊗[k] (ι → E)) :
    project d i j (b • x) = j b • project d i j x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul a y => rw [smul_tmul',smul_eq_mul,project_pure,project_pure,map_mul,MulAction.mul_smul]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ExtendingTheCoordinateMapThroughTheRationalComparison
section


/-! # Extending the chosen coordinate map through the comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}

variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

def extended : V →ₗ[K] (Fin n → D) :=
  LinearMap.pi fun b ↦ (IsScalarTower.toAlgHom K F D).toLinearMap.comp
    ((LinearMap.proj b).comp Y)

def through : R ⊗[k] (ι → E) →ₗ[R] (Fin n → D) :=
  ((extended (D:=D) Y).liftBaseChange R).comp Z.symm.toLinearMap

theorem through_apply (x : V) :
    through (D:=D) Z Y (value Z x) = algebraMap F D ∘ Y x := by
  unfold through value
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.liftBaseChange_tmul,one_smul]
  rfl

theorem transport_induction {P : (R ⊗[k] (ι → E)) → Prop} (h₀ : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (b : R) (x : V), P (b • value Z x)) (w : R ⊗[k] (ι → E)) : P w := by
  obtain ⟨y,rfl⟩ := Z.surjective w
  induction y using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul b x =>
    have h := hs b x
    rw [value,← map_smul,smul_tmul',smul_eq_mul,mul_one] at h
    exact h
  | add x y hx hy => rw [map_add];exact ha _ _ hx hy

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.AUnitMatrixFromTheSpanningPropertyAfterScalarExtension
section


/-! # An invertible square matrix from the spanning property -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}

variable [Algebra F D] {f : V → Fin n → F} {U : Matrix (Fin n) (Fin n) D}

omit [AddCommGroup V] in
theorem unit_of_spanning (hs : Submodule.span F (Set.range f) = ⊤)
    (hu : ∀ x, ∃ y, U *ᵥ y = algebraMap F D ∘ f x) :
    ∃ W : GL (Fin n) D, W.val = U := by
  have h (v : Fin n → F) : ∃ y, U *ᵥ y = algebraMap F D ∘ v := by
    have hv : v ∈ Submodule.span F (Set.range f) := by rw [hs]; trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      exact hu y
    | zero =>
      refine ⟨0,?_⟩
      rw [Matrix.mulVec_zero]
      exact funext fun _ ↦ (map_zero _).symm
    | add x y _ _ hx hy =>
      obtain ⟨u,hu'⟩ := hx
      obtain ⟨v,hv'⟩ := hy
      exact ⟨u+v,by rw [Matrix.mulVec_add,hu',hv'];exact funext fun _ ↦ (map_add _ _ _).symm⟩
    | smul b x _ hx =>
      obtain ⟨y,hy⟩ := hx
      refine ⟨algebraMap F D b • y,?_⟩
      rw [Matrix.mulVec_smul,hy]
      exact funext fun _ ↦ (map_mul _ _ _).symm
  choose y hy using fun t ↦ h (Pi.single t 1)
  let A : Matrix (Fin n) (Fin n) D := Matrix.of fun i j ↦ y j i
  have ht : U * A = 1 := by
    ext i j
    change (U *ᵥ y j) i = _
    rw [hy,Function.comp_apply,Matrix.one_apply]
    by_cases he : i = j
    · subst j;simp
    rw [Pi.single_eq_of_ne he,map_zero,if_neg he]
  exact ⟨⟨U,A,ht,Matrix.mul_eq_one_comm.mp ht⟩,rfl⟩

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheTransportedCoordinateMapRespectsTheCoefficientAction
section


/-! # Coefficient linearity on the whole rational tensor product -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

include hc hy in
theorem through_scalar (b : E) (w : R ⊗[k] (ι → E)) :
    through (D:=D) Z Y (operate (AlgHom.id k R) (scalarOp k ι b) w) =
      algebraMap F D (algebraMap E F b) • through Z Y w := by
  induction w using transport_induction Z with
  | h₀ => rw [map_zero,map_zero,smul_zero]
  | ha x y hx hy' => rw [map_add,map_add,hx,hy',map_add,smul_add]
  | hs r x =>
    rw [operate_semi,hc,AlgHom.id_apply,map_smul,map_smul,through_apply,through_apply,hy]
    ext l
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
    rw [Algebra.smul_def r,Algebra.smul_def r,mul_left_comm]

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.VectorCoordinatesInAnOpenInvariantBasis
section



/-! # Locally fixed coordinates for an arbitrary invariant family -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000

open Filter Topology LocalComparison.PeriodEquation
variable {F C D V H : Type u} [Field F] [CommRing C] [CommRing D]
    [Algebra F D] [Group H] [TopologicalSpace H]
    {n : ℕ} {ι : F →+* C} {p : C →+* D}
    {T : H → C →+* C} {s : H →* Matrix (Fin n) (Fin n) F}
    {X : GL (Fin n) C} {U : GL (Fin n) D}
    {Y : V → Fin n → F} {w : V → Fin n → C}
    {B : C →+* C} {M N A : Matrix (Fin n) (Fin n) F} {l : V → V}
namespace CoordinateComparison


theorem apply_matrix {A E : Type u} [CommRing A] [CommRing E] (i : A →+* E)
    (P : Matrix (Fin n) (Fin n) A) (v : Fin n → A) :
    i ∘ (P *ᵥ v) = i.mapMatrix P *ᵥ (i ∘ v) := by
  ext j
  change i (∑ k, P j k * v k) = ∑ k, i (P j k) * i (v k)
  rw [map_sum]
  simp only [map_mul]

def vector (X : GL (Fin n) C) (w : V → Fin n → C) (x : V) : Fin n → C :=
  (X⁻¹).val *ᵥ w x

theorem vector_spec (X : GL (Fin n) C) (w : V → Fin n → C) (x : V) :
    X.val *ᵥ vector X w x = w x := by
  rw [vector,Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]

theorem unit_inj {A : Type u} [CommRing A] (P : GL (Fin n) A) :
    Function.Injective P.val.mulVec := by
  intro x y h
  have he := congrArg (P⁻¹).val.mulVec h
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Units.inv_mul,
    Matrix.one_mulVec,Matrix.one_mulVec] at he

theorem fixed_vector
    (hx : ∀ᶠ g in 𝓝 (1 : H), comparison ι (T g) (s g) 1 X)
    (hw : ∀ᶠ g in 𝓝 (1 : H), ∀ x, ι.mapMatrix (s g) *ᵥ (T g ∘ w x) = w x)
    (x : V) (a : Fin n) :
    ∀ᶠ g in 𝓝 (1 : H), T g (vector X w x a) = vector X w x a := by
  filter_upwards [hx,hw] with g hg hg'
  suffices T g ∘ vector X w x = vector X w x from congrFun this a
  apply unit_inj X
  unfold comparison at hg
  rw [mul_one] at hg
  rw [vector_spec,← hg,← Matrix.mulVec_mulVec,← apply_matrix,vector_spec,hg']

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheMatrixOfTheCoordinateMapOnElementaryVectors
section


/-! # A single matrix describes the map on the coefficient space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

variable [DecidableEq ι]

def frame : Matrix (Fin n) (Fin n) D :=
  Matrix.of fun l m ↦ through (D:=D) Z Y (1 ⊗ₜ[k] (Pi.single (d m) 1)) l

include hc hy in
theorem through_single (t : Fin n) (b : E) :
    through (D:=D) Z Y (1 ⊗ₜ[k] (Pi.single (d t) b)) =
      algebraMap F D (algebraMap E F b) •
        through Z Y (1 ⊗ₜ[k] (Pi.single (d t) 1)) := by
  have he := through_scalar (D:=D) Z Y hc hy b (1 ⊗ₜ[k] (Pi.single (d t) 1))
  have hs : scalarOp k ι b (Pi.single (d t) 1) = Pi.single (d t) b := by
    change b • (Pi.single (d t) 1 : ι → E) = _
    ext j
    by_cases hj : j = d t
    · subst j;rw [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same,smul_eq_mul,mul_one]
    rw [Pi.smul_apply,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,smul_zero]
  rwa [operate_tmul,hs,map_one] at he

include hc hy in
theorem through_one [Fintype ι] (v : ι → E) :
    through (D:=D) Z Y (1 ⊗ₜ[k] v) =
      frame d Z Y *ᵥ (fun m ↦ algebraMap F D (algebraMap E F (v (d m)))) := by
  have hv : v = ∑ m, Pi.single (d m) (v (d m)) :=
    ((d.sum_comp (fun l ↦ Pi.single l (v l))).trans (Finset.univ_sum_single v)).symm
  conv_lhs => rw [hv,TensorProduct.tmul_sum,map_sum]
  ext l
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  rw [through_single d Z Y hc hy,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.FactorizationThroughTheSemistableCoefficientProjection
section


/-! # Factorization of the comparison on every tensor -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

variable [DecidableEq ι] [Fintype ι]
    (hi : ∀ b, p (i b) = algebraMap F D (algebraMap E F b))
    (hj : ∀ r, p (j r) = algebraMap R D r)

include hc hy hi hj in
theorem through_project (w : R ⊗[k] (ι → E)) :
    through (D:=D) Z Y w = frame d Z Y *ᵥ (p ∘ project d i j w) := by
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero,Pi.comp_zero]
    exact (Matrix.mulVec_zero _).symm
  | add x y hx hy' =>
    rw [map_add,hx,hy',map_add]
    have he : p ∘ (project d i j x + project d i j y) =
        p ∘ project d i j x + p ∘ project d i j y :=
      funext fun _ ↦ map_add p _ _
    rw [he,Matrix.mulVec_add]
  | tmul r v =>
    have he : p ∘ (j r • fun t ↦ i (v (d t))) =
        algebraMap R D r • (fun t ↦ algebraMap F D (algebraMap E F (v (d t)))) := by
      ext t
      simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,hi,hj]
    have hr : r ⊗ₜ[k] v = r • ((1:R) ⊗ₜ[k] v) := by
      rw [smul_tmul',smul_eq_mul,mul_one]
    rw [project_pure,he,Matrix.mulVec_smul,← through_one d Z Y hc hy,hr,map_smul]
    ext t
    rw [Pi.smul_apply,Pi.smul_apply,Algebra.smul_def r,smul_eq_mul]

include hc hy hi hj in
theorem frame_projection (x : V) :
    algebraMap F D ∘ Y x =
      frame d Z Y *ᵥ (p ∘ project d i j (value Z x)) :=
  (through_apply Z Y x).symm.trans (through_project d i j Z Y p hc hy hi hj _)

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ComparisonOfAnOperatorOnLocallyFixedCoordinates
section


/-! # The action on locally invariant vectors -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000

open Filter Topology LocalComparison.PeriodEquation
variable {F C D V H : Type u} [Field F] [CommRing C] [CommRing D]
    [Algebra F D] [Group H] [TopologicalSpace H]
    {n : ℕ} {ι : F →+* C} {p : C →+* D}
    {T : H → C →+* C} {s : H →* Matrix (Fin n) (Fin n) F}
    {X : GL (Fin n) C} {U : GL (Fin n) D}
    {Y : V → Fin n → F} {w : V → Fin n → C}
    {B : C →+* C} {M N A : Matrix (Fin n) (Fin n) F} {l : V → V}
namespace CoordinateComparison


theorem vector_operator
    (hx : ∀ᶠ g in 𝓝 (1 : H), comparison ι (T g) (s g) 1 X)
    (hw : ∀ᶠ g in 𝓝 (1 : H), ∀ x, ι.mapMatrix (s g) *ᵥ (T g ∘ w x) = w x)
    (hb : ∀ z, (∀ᶠ g in 𝓝 (1 : H), T g z = z) → B z = z)
    (hs : comparison ι B M (ι.mapMatrix N) X)
    (he : ∀ x, ι.mapMatrix M *ᵥ (B ∘ w x) = w (l x)) (x : V) :
    ι.mapMatrix N *ᵥ vector X w x = vector X w (l x) := by
  have ht : B ∘ vector X w x = vector X w x :=
    funext fun a ↦ hb _ (fixed_vector hx hw x a)
  unfold comparison at hs
  apply unit_inj X
  rw [vector_spec,Matrix.mulVec_mulVec,← hs,← Matrix.mulVec_mulVec,
    ← ht,← apply_matrix,vector_spec,he]

def change (p : C →+* D) (U : GL (Fin n) D) (X : GL (Fin n) C) :
    GL (Fin n) D := U * Units.map p.mapMatrix.toMonoidHom X

theorem change_spec (hU : ∀ x, algebraMap F D ∘ Y x = U.val *ᵥ (p ∘ w x))
    (X : GL (Fin n) C) (x : V) :
    (change p U X).val *ᵥ (p ∘ vector X w x) = algebraMap F D ∘ Y x := by
  change (U.val * p.mapMatrix X.val) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec,← apply_matrix,vector_spec,hU]

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end
