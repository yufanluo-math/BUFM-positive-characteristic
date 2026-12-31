import CoreBatch10415
import CoreBatch10272
import CoreBatch10421
import CoreBatch10412
import CoreBatch10364
import CoreBatch10399
import CoreBatch10419
import CoreBatch00285


-- Positive.ContentAndThePositiveSquareRoot
section



/-! # Transporting idele content through the chosen positive square root -/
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
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

variable {u₀ : Place F} (hy : Reduction.below F y.val = u₀)

open CMNorm IdeleBase IdeleOrder ConjugateArtin
variable (E : Arithmetic.{u}) {Q : FieldView F L} {z : Frobenius F}

open Primes.Marking.Ambient.Projection

omit [Algebra ℤ_[p] C] in
theorem square_content (α : ℚˣ) (j : ℂ →+* C) (k : ℤ)
    (h : (α⁻¹).val = (Primes.norm u₀ : ℚ)⁻¹ ^ k) :
    (rationalUnits C α)⁻¹ = ((ComplexRoots.root j u₀ ^ 2)⁻¹) ^ k := by
  rw [← map_inv]
  apply Units.ext
  change algebraMap ℚ C (α⁻¹).val = _
  rw [h,map_zpow₀,map_inv₀,map_natCast,Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,ComplexRoots.square]

theorem inverse_product {D : Type u} [CommGroup D] [Fintype Λ]
    (b : Λ → D) (a : D) : (∏ i, b i) / a = a⁻¹ / (∏ i, b i ^ (-1:ℤ)) := by
  simp only [zpow_neg_one,Finset.prod_inv_distrib,div_eq_mul_inv,inv_inv]
  rw [mul_comm]

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CorrectionAtASplitPlace
section






/-! # The inverse residue cardinality in the p-adic correction -/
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
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

variable {u₀ : Place F} (hy : Reduction.below F y.val = u₀)

open CMNorm IdeleBase IdeleOrder ConjugateArtin
variable (E : Arithmetic.{u}) {Q : FieldView F L} {z : Frobenius F}

open GlobalArtin GlobalArtin.Cyclotomy LocalWeil
variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C] [Fintype Λ]
    [TopologicalSpace C] [IsTopologicalRing C] [T2Space C]
    {A : AdicField (algebraMap ℤ_[p] C)}
open Primes.Marking.Ambient.Projection

include E hy in
omit [TopologicalSpace C] [IsTopologicalRing C] [T2Space C] in
theorem correction_split (hs : SplitAt Q u₀) (hd : finrank F L = 2)
    (hB : Chosen P B) (d : Λ ≃ LocalEmb (atPlace y) C)
    (j : ℂ →+* C) (x : (panel u₀).Fˣ) :
    correction B (putAt u₀ y.val x) =
      ((ComplexRoots.root j u₀ ^ 2)⁻¹) ^ (panelVal u₀).order x /
        ∏ i, localValue hy (d i) x ^ (-1:ℤ) := by
  have he : (rationalUnits C (content L (putAt u₀ y.val x)))⁻¹ =
      ((ComplexRoots.root j u₀ ^ 2)⁻¹) ^ (panelVal u₀).order x :=
    square_content _ _ _ (content_split hy E hs hd x)
  rw [Cyclotomy.value,factors_split hy hB d,← he]
  exact inverse_product _ _

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CyclotomicActionAtSplitWeilElements
section




/-! # Cyclotomic reciprocity at every Weil element of a split place -/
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
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

variable {u₀ : Place F} (hy : Reduction.below F y.val = u₀)

open CMNorm IdeleBase IdeleOrder ConjugateArtin
variable (E : Arithmetic.{u}) {Q : FieldView F L} {z : Frobenius F}

open GlobalArtin GlobalArtin.Cyclotomy LocalWeil
variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C] [Fintype Λ]
    [TopologicalSpace C] [IsTopologicalRing C] [T2Space C]
    {A : AdicField (algebraMap ℤ_[p] C)}
open Primes.Marking.Ambient.Projection

include E in
theorem split_epsilon (X : Symbol W L) (hD : Chebotarev L)
    (hW : CMNorm.Transport W) (hs : SplitAt Q z.v) (hd : finrank F L = 2)
    (hn : Nonreal L) (hc : y.val = Split.overRoot z.frob.1 Q)
    (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)
    (d : Λ ≃ LocalEmb (atPlace y) C) (j : ℂ →+* C) (g : group z) :
    includeUnits p C (epsilon F p g.val) =
      let x := (W.atFrob z).toUnits g
      ((ComplexRoots.root j z.v ^ 2)⁻¹) ^ (panelVal z.v).order x /
        ∏ i, localValue (y:=y) ((congrArg (Reduction.below F) hc).trans (Split.is_over z.frob.1 Q))
          (d i) x ^ (-1:ℤ) := by
  letI : Algebra.IsQuadraticExtension F L := ⟨hd⟩
  obtain ⟨a,he,ha⟩ := frobenius_lifts z hs E
  obtain ⟨b,hb,hg⟩ := (le_of_eq (weil_lifts z hs he ha).symm) g.property
  have hu : Reduction.below F y.val = z.v := (congrArg (Reduction.below F) hc).trans (Split.is_over z.frob.1 Q)
  have heq : X.ρ (putAt z.v y.val ((W.atFrob z).toUnits g)) = NormSymbol.projection _ b := by
    rw [hc]
    exact split_artin E hW (X.imaginary hn) z hs g hg
  rw [← hg,Q.cyclotomic,Cyclotomy.full B A hA hB X hD _ _ heq]
  exact correction_split hu E hs hd hB d j _

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinIndependentOfProlongation
section




/-! # Independence of the local contribution from the embedding of the algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w w' : RootIdeal K}

namespace AlgebraicUnits.Chart
variable (C : Chart v w) (C' : Chart v w')

theorem conjugating :
    ∃ g : GK K, ∀ α : Loc v, g * C.ρ α = C'.ρ α * g := by
  obtain ⟨g,hg⟩ := Tower.compare C.i C'.i (RingHom.id (Ω v))
    (fun x ↦ (C.onK x).trans (C'.onK x).symm)
  refine ⟨g,fun α ↦ ?_⟩
  apply AlgEquiv.ext
  intro x
  apply C'.i.injective
  change C'.i (g (actOn (C.ρ α) x)) = C'.i (actOn (C'.ρ α) (g x))
  have he (y) : C.i y = C'.i (g y) := hg y
  rw [← he,← C.ρ_apply,he,C'.ρ_apply]

theorem projected (α : Loc v) :
    projection (GK K) (C.ρ α) = projection (GK K) (C'.ρ α) := by
  obtain ⟨g,h⟩ := C.conjugating C'
  have e := congrArg (projection (GK K)) (h α)
  rw [map_mul,map_mul,mul_comm _ (projection (GK K) g)] at e
  exact mul_left_cancel e

theorem transport (hw : Above w v) (x : TopologicalAbelianization (Loc v)) :
    inclusion w (abEquiv (C.onto hw) x) = mapAb C'.ρ C'.cont x := by
  obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective (commutator (Loc v)).topologicalClosure x
  exact C.projected C' α

end AlgebraicUnits.Chart
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.FiniteReciprocityForCharacters
section


/-! # Local contributions to finite abelian reciprocity via a single embedding -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w w' : RootIdeal K}

namespace LocalSymbols
variable (P : LocalSymbols.{u})

def chart (v : Place K) : Σ w : RootIdeal K, Chart v w := by
  letI := (ground v).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] Ω v := IsAlgClosed.lift
  exact ⟨AlgebraicUnits.prime i.toRingHom,i.toRingHom,i.commutes,fun _ ↦ Iff.rfl⟩

def contribution (v : Place K) (x : (panel v).Fˣ) : TopologicalAbelianization (GK K) :=
  mapAb (chart v).2.ρ (chart v).2.cont ((P.localMap (O v)).art x)

theorem contribution_at (h : Above w v) (x : (panel v).Fˣ) :
    P.contribution v x = inclusion w ((P.family.atPlace v w h).recMap x) :=
  ((chart_exists h).some.transport (chart v).2 h ((P.localMap (O v)).art x)).symm

theorem on_weil (z : Frobenius K) (x : LocalWeil.group z) :
    P.contribution z.v ((P.family.weilSystem.atFrob z).toUnits x) =
      projection (GK K) x.val := by
  rw [P.contribution_at z.frob.1,P.family.formula]
  rfl

/-- Finite abelian reciprocity with local compatibility and the existence theorem.
The local restriction uses the same embedding for every finite character. -/
structure FiniteLaw (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  artin : ∀ {H : Type u} [CommGroup H] [Finite H]
    (g : TopologicalAbelianization (GK K) →* H), IsLocallyConstant g →
    ∃ f : Ideles K →* H, IsLocallyConstant f ∧ (∀ t ∈ GlobalArtin.narrow K, f t = 1) ∧
      ∀ (v : Place K) (x : (panel v).Fˣ), f (slot v x) = g (P.contribution v x)
  existence : ∀ {H : Type u} [CommGroup H] [Finite H]
    (f : Ideles K →* H), IsLocallyConstant f → (∀ t ∈ GlobalArtin.narrow K, f t = 1) →
    ∃ g : TopologicalAbelianization (GK K) →* H, IsLocallyConstant g ∧
      ∀ (v : Place K) (x : (panel v).Fˣ), f (slot v x) = g (P.contribution v x)

end LocalSymbols
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.FiniteAbelianGaloisTests
section


/-! # Separation on the maximal Hausdorff abelian Galois quotient -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w w' : RootIdeal K}

theorem detect_global (y : TopologicalAbelianization (GK K))
    (h : ∀ {H : Type u} [CommGroup H] [Finite H] (g : TopologicalAbelianization (GK K) →* H),
      IsLocallyConstant g → g y = 1) : y = 1 := by
  haveI := compact_galois (K:=K)
  haveI := ConjugateArtin.separated K
  haveI := IdeleOrder.compact_target K
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  by_contra hn
  have hc : Continuous (projection (GK K)) := QuotientGroup.continuous_mk
  have ho := (isOpen_compl_singleton (x:=y)).preimage hc
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho
    (by change projection (GK K) 1 ≠ y; rw [map_one]; exact Ne.symm hn)
  let V := U.toSubgroup.map (projection (GK K))
  have hv : IsOpen (V : Set (TopologicalAbelianization (GK K))) :=
    QuotientGroup.isOpenMap_coe (N:=(commutator (GK K)).topologicalClosure) _ U.isOpen
  let g := QuotientGroup.mk' V
  have hg : IsLocallyConstant g := by
    apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro a
    have e : g ⁻¹' {g a} = (fun z ↦ a⁻¹ * z) ⁻¹' (V : Set _) := by
      ext z
      change g z = g a ↔ _
      rw [eq_comm]
      exact QuotientGroup.eq
    rw [e]
    exact hv.preimage (continuous_mul_left _)
  have hf := hg.range_finite
  rw [(QuotientGroup.mk'_surjective V).range_eq,Set.finite_univ_iff] at hf
  haveI := hf
  obtain ⟨x,hx,e⟩ := (show y ∈ V from (QuotientGroup.eq_one_iff _).mp (h g hg))
  exact hU hx e

end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ArtinGraphOfFinitePairs
section





/-! # The local and principal generators define the graph of the Artin homomorphism -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 270000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w w' : RootIdeal K}

open FiniteComparison GlobalArtin.RationalModulus
open scoped SinglePlace.Induction.QuadraticData
local instance idele_top (F : Type u) [Field F] [NumberField F] :
    IsTopologicalGroup (Ideles F) := top_ideles F

namespace LocalSymbols
variable (P : LocalSymbols.{u})

def pairs (K : Type u) [Field K] [NumberField K] :
    Set (Ideles K × TopologicalAbelianization (GK K)) :=
  {z | (z.1 ∈ GlobalArtin.narrow K ∧ z.2 = 1) ∨
    ∃ (v : Place K) (x : (panel v).Fˣ), z = (slot v x,P.contribution v x)}

theorem compatible {H : Type u} [CommGroup H] (f : Ideles K →* H)
    (g : TopologicalAbelianization (GK K) →* H)
    (hp : ∀ t ∈ GlobalArtin.narrow K, f t = 1)
    (hs : ∀ (v : Place K) (x : (panel v).Fˣ), f (slot v x) = g (P.contribution v x))
    (t : Ideles K) (a : TopologicalAbelianization (GK K)) (h : (t,a) ∈ P.pairs K) :
    f t = g a := by
  rcases h with ⟨ht,ha⟩|⟨v,x,e⟩
  · change a = 1 at ha
    rw [ha,map_one,hp _ ht]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact hs v x

theorem global_graph (B : P.FiniteLaw K) :
    ∃ r : Ideles K →* TopologicalAbelianization (GK K),
      Continuous r ∧ ∀ t a, (t,a) ∈ graph (P.pairs K) ↔ r t = a := by
  haveI := IdeleOrder.compact_target K
  apply realize
  · apply FiniteComparison.onto
    intro U hc h
    exact generated U hc fun v x ↦ h _ _ (Or.inr ⟨v,x,rfl⟩)
  intro y hy
  apply detect_global
  intro H _ _ g hg
  obtain ⟨f,hf,hp,hs⟩ := B.artin g hg
  exact (FiniteComparison.test f g hf hg (P.compatible f g hp hs) hy).symm.trans (map_one f)

end LocalSymbols
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.KernelAndImageOfArtin
section




/-! # The kernel and surjectivity of the Artin homomorphism from finite reciprocity -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 270000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w w' : RootIdeal K}

open FiniteComparison GlobalArtin.RationalModulus
open scoped SinglePlace.Induction.QuadraticData
attribute [local instance] idele_top

namespace LocalSymbols
variable (P : LocalSymbols.{u})

variable (r : Ideles K →* TopologicalAbelianization (GK K))
    (hc : Continuous r) (he : ∀ t a, (t,a) ∈ graph (P.pairs K) ↔ r t = a)

include he in
theorem on_principals (t : Ideles K) (ht : t ∈ GlobalArtin.narrow K) : r t = 1 :=
  (he t _).mp (member (S:=P.pairs K) (Or.inl ⟨ht,rfl⟩))

include he in
theorem on_slot (v : Place K) (x : (panel v).Fˣ) :
    r (slot v x) = P.contribution v x := (he _ _).mp (member (S:=P.pairs K) (Or.inr ⟨v,x,rfl⟩))

include hc he in
theorem identifies_kernel (B : P.FiniteLaw K) (t : Ideles K) :
    r t = 1 ↔ t ∈ closure (GlobalArtin.narrow K) := by
  haveI := ConjugateArtin.separated K
  constructor
  · intro ht
    apply detect_narrow
    intro H _ _ f hf hp
    obtain ⟨g,hg,hs⟩ := B.existence f hf hp
    exact (FiniteComparison.test f g hf hg (P.compatible f g hp hs)
      ((he t 1).mpr ht)).trans (map_one g)
  exact fun h ↦ closure_minimal (s:=GlobalArtin.narrow K)
    (t:={x | r x = 1}) (fun x hx ↦ P.on_principals r he x hx)
    (isClosed_eq hc continuous_const) h

include hc he in
theorem surjective (C : Chebotarev K) : Function.Surjective r := by
  haveI := ConjugateArtin.separated K
  have h := (compact_image r hc (P.on_principals r he)).isClosed
  have ha : Continuous (projection (GK K)) := QuotientGroup.continuous_mk
  have hs : geometricOutside (∅ : Set (Place K)) ⊆ projection (GK K) ⁻¹' Set.range r := by
    rintro _ ⟨z,_,rfl⟩
    refine ⟨slot z.v ((P.family.weilSystem.atFrob z).toUnits (LocalWeil.frob z)⁻¹),?_⟩
    rw [P.on_slot r he,P.on_weil]
    rfl
  intro y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (GK K)).topologicalClosure y
  exact closure_minimal hs (h.preimage ha) (C.dense_outside Set.finite_empty a)

end LocalSymbols
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.GlobalSymbolFromFiniteCharacters
section


/-! # Reconstruction of the compatible global symbol from reciprocity for finite characters -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w w' : RootIdeal K}

namespace LocalSymbols
variable {P : LocalSymbols.{u}}

def FiniteLaw.symbol (B : P.FiniteLaw K) (C : Chebotarev K) : FiniteIdeles P.family K := by
  let r := (P.global_graph B).choose
  have hc : Continuous r := (P.global_graph B).choose_spec.1
  have he := (P.global_graph B).choose_spec.2
  refine ⟨r,hc,P.surjective r hc he C,P.identifies_kernel r hc he B,?_⟩
  intro v w h x
  exact (P.on_slot r he v x).trans (P.contribution_at h x)

def assembled (B : ∀ (F : Type u) [Field F] [NumberField F], P.FiniteLaw F)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    (F : Type u) [Field F] [NumberField F] : FiniteIdeles P.family F :=
  (B F).symbol (C F)

end LocalSymbols
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end
