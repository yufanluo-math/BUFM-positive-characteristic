import CoreBatch00744
import CoreBatch00306
import CoreBatch00248
import CoreBatch00735
import CoreBatch00351
import CoreBatch00290
import CoreBatch00755
import Mathlib.RingTheory.PolynomialAlgebra


-- Positive.FamilyOfCharts
section


/-! # The matrix blocks acting on a common adelic quotient -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing Filter Topology
variable {ι V W : Type u} [Fintype ι] [LinearOrder ι] [Finite V] [Finite W]
    {i : I} {L : Panel.Place.{u}} {P}

namespace Family
variable {a : V ↪ I} {R : V → Panel.Place.{u}} (f : P.Family ι a R) (D : P.Uniform)

abbrev r (v : V) := (f.unit v).e
abbrev sel := P.block a f.r
abbrev action := D.action f.sel
abbrev part : @Part _ D.model (Panel.ProductGroup R ι) _ (f.action D) := D.part f.sel

def factorTop (v : V) : TopologicalSpace (GL ι (R v).F) :=
  letI := (f.unit v).t.top
  inferInstance

def top : TopologicalSpace (Panel.ProductGroup R ι) :=
  letI := f.factorTop
  inferInstanceAs (TopologicalSpace (∀ v, GL ι (R v).F))

omit [Finite V] in
theorem tg : letI := f.top; IsTopologicalGroup (Panel.ProductGroup R ι) := by
  letI := f.factorTop
  letI : ∀ v, IsTopologicalGroup (GL ι (R v).F) :=
    fun v ↦ (@NonarchimedeanGroup.toIsTopologicalGroup _ _ _
      ((f.unit v).t.nonarch_gl ι))
  exact inferInstanceAs (IsTopologicalGroup (∀ v, GL ι (R v).F))

theorem cont : letI := f.top; Continuous f.sel.inl := by
  letI := f.factorTop
  exact P.inl_cont a f.r (fun v ↦ (f.unit v).bwd)

theorem cont_out : letI := f.top; Continuous f.sel.out := by
  letI := f.factorTop
  exact P.out_cont a f.r (fun v ↦ (f.unit v).fwd)

theorem applied : Continuous f.sel.applied := by
  letI := f.top
  exact f.cont.comp f.cont_out

theorem near : letI := f.action D; OrdinaryGroup.EntryTopology (f.part D) :=
  fun v ↦ (f.unit v).near

theorem level (H : ∀ v, Subgroup (GL ι (R v).F)) (hl : ∀ v, (f.unit v).Preserves (H v)) :
    f.sel.Isolates P.base (Subgroup.pi Set.univ H) := P.isolates a f.r H hl

end Family

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.DisjointMatrixBlocks
section


/-! # Disjointness and faithfulness of the blocks of split local factors -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing Filter Topology
variable {ι V W : Type u} [Fintype ι] [LinearOrder ι] [Finite V] [Finite W]
    {i : I} {L : Panel.Place.{u}} {P}

namespace Family
variable {a : V ↪ I} {R : V → Panel.Place.{u}} (f : P.Family ι a R) (D : P.Uniform)

theorem avoid {i : I} (hi : i ∉ Set.range a) :
    letI := f.action D
    avoids (f.part D) i :=
  P.other_kernel a f.r hi

theorem apart {b : W ↪ I} {L' : W → Panel.Place.{u}} (g : P.Family ι b L')
    (h : ∀ v w, a v ≠ b w) :
    letI := f.action D
    letI := g.action D
    (f.part D).Apart (g.part D) :=
  P.independent a f.r b g.r h

theorem faithful (v : V) (g : P.H) (hg : g ∈ D.Γ)
    (h : f.sel.out g v = 1) : g = 1 :=
  D.faithful a f.r v g hg h

theorem faithful_all (hn : Nonempty V) (g : P.H) (hg : g ∈ D.Γ)
    (h : f.sel.out g = 1) : g = 1 :=
  D.faithful_block a f.r hn g hg h

theorem full_iw (h : ∀ v, (f.unit v).Preserves (OrdinaryGroup.full (R v) ι 1)) :
    f.sel.Isolates P.base (Panel.iw R ι) := by
  rw [iw_prod]
  exact f.level _ h

theorem maximal (h : ∀ v, (f.unit v).Preserves ((R v).hyp ι)) :
    f.sel.Isolates P.base (Panel.hyperspecial R ι) :=
  f.level _ h

end Family

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.SingleInFamily
section




/-! # Isolating the local action in a finite product of matrix charts -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing
variable {ι V : Type u} [Fintype ι] [LinearOrder ι] [Finite V] 
    {P}
namespace Family
variable {a : V ↪ I} {R : V → Panel.Place.{u}} (f : P.Family ι a R)

theorem single_inl [DecidableEq V] (v : V) :
    f.sel.inl.comp (Panel.enter R ι v) = (P.atOne (f.unit v).e).inl := by
  apply MonoidHom.ext
  intro g
  change f.sel.inl (Panel.enter R ι v g) = P.insertOne (a v) ((f.unit v).e.symm g)
  apply P.eq
  intro i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨k,rfl⟩ := hi
    rw [sel,P.inl_at]
    by_cases h : k = v
    · subst k
      rw [P.same]
      exact congrArg _ (Panel.project_enter g)
    rw [P.diff (fun e ↦ h (a.injective e))]
    change (f.r k).symm (Pi.mulSingle (f:=Panel.localGL R ι) v g k) = 1
    rw [Pi.mulSingle_eq_of_ne h,map_one]
  rw [sel,P.inl_off a f.r _ i hi, P.diff (fun e ↦ hi ⟨v,e.symm⟩)]

end Family
end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.OldResidueFamily
section




/-! # Local characters at the old places, including the empty product -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Control Reduction
variable {ι R T K : Type u} [Field K] [NumberField K] {S : Set (Place K)} {L : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b l j : ℕ} [Fact p.Prime] {X : FullSpace L p b ι R}
open scoped Classical

namespace PlaceRing
open Diagonal

abbrev oldFamily (X : FullSpace L p b ι R) (k : X.s) := panel (L.primes k).val

omit [Fintype T] in
theorem old_residue (A : LocalClassFieldTheory.{u}) (h : OldDepth X j) :
    Nonempty (Panel.ResidueMaps (OldDepth.sites X) h.params (oldFamily X)) := by
  haveI : NumberField (OldDepth.sites X).K := inferInstanceAs (NumberField K)
  exact normalized A (OldDepth.sites X) h.params (fun _ ↦ rfl)

omit [Fintype T] [NumberField K] in
theorem old_prime (X : FullSpace L p b ι R) (j : ℕ) : IsPGroup p (GroupOf (X.s × ι) (p^j)) :=
  fun x ↦ ⟨j,Panel.Characters.powers x⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SeparatedMatrixPowers
section




/-! # Separation by the principal matrix congruences -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
namespace PanelTopology
variable (D : PanelTopology P)

open TriangularLevel Adeles.IwahoriFixed OrdinaryGroup
variable {x : P.F} {g : GL ι P.F}
set_option maxHeartbeats 2250000

theorem divisible_zero (d : P.Valuation)
    (h : ∀ n, TriangularLevel.congruent P.O P.π n x) : x = 0 := by
  by_contra hx
  let u := Units.mk0 x hx
  let n := (d.order u).toNat+1
  obtain ⟨y,hy,he⟩ := h n
  have hn : y ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact hx he
  let v := Units.mk0 y hn
  have hu : u = P.uniformizer ^ n * v := Units.ext (by
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    exact he)
  have hp (m : ℕ) : d.order (P.uniformizer ^ m) = m := by
    induction m with
    | zero => rw [pow_zero,d.toDiscrete.one,Nat.cast_zero]
    | succ m ih => rw [pow_succ,d.mul,ih,d.uniformizer,Nat.cast_succ]
  have ho := (d.integral_iff v).mp hy
  have hi : d.order u = n + d.order v := by rw [hu,d.mul,hp]
  unfold n at hi
  omega

theorem separated (d : P.Valuation) (h : ∀ m, NearOne P.O P.π m g) : g = 1 := by
  apply Units.ext
  ext i j
  exact sub_eq_zero.mp (divisible_zero d (fun m ↦ h m i j))

theorem weaker (h : m ≤ n) (hx : NearOne P.O P.π n g) : NearOne P.O P.π m g := by
  intro i j
  obtain ⟨y,hy,he⟩ := hx i j
  exact ⟨P.π^(n-m)*y,P.O.mul_mem (P.O.pow_mem P.integral _) hy,
    by rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le h]⟩

end PanelTopology

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ClosedMatrixPowers
section


/-! # Closedness and integrality of the congruence neighborhoods -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
namespace PanelTopology
variable (D : PanelTopology P)

open TriangularLevel Adeles.IwahoriFixed OrdinaryGroup
variable {x : P.F} {g : GL ι P.F}
set_option maxHeartbeats 2250000

theorem closed_entry (i j : ι) (n : ℕ) :
    letI := D.top
    IsClosed {g : GL ι P.F | TriangularLevel.congruent P.O P.π n
      (g.val i j - (1 : Matrix ι ι P.F) i j)} := by
  letI := D.top
  haveI := D.ring
  haveI := D.sep
  have hc : IsClosed ((fun a ↦ P.π^n*a) '' (P.O : Set P.F)) :=
    (D.cp.image (continuous_const.mul continuous_id)).isClosed
  have he : Continuous (fun g : GL ι P.F ↦ g.val i j - (1 : Matrix ι ι P.F) i j) :=
    (Units.continuous_val.matrix_elem i j).sub continuous_const
  convert hc.preimage he using 1
  ext x
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ eq_comm

theorem closed_near (n : ℕ) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    letI := D.top
    IsClosed {g : GL ι P.F | NearOne P.O P.π n g} := by
  letI := D.top
  simp only [NearOne,Set.setOf_forall]
  exact isClosed_iInter (fun i ↦ isClosed_iInter fun j ↦ D.closed_entry i j n)

theorem near_hyp (h : NearOne P.O P.π (n+1) g) : g ∈ P.hyp ι := by
  apply OrdinaryGroup.below (b:=n) (S:=fun _ ↦ ⊤)
  apply Principal.matrix
  apply close_to_identity
  intro i j
  obtain ⟨y,hy,he⟩ := h i j
  exact ⟨⟨y,hy⟩,he⟩

end PanelTopology

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CofinalMatrixPowers
section


/-! # Every open subgroup contains a principal matrix neighborhood -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
namespace PanelTopology
variable (D : PanelTopology P)

open TriangularLevel Adeles.IwahoriFixed OrdinaryGroup
variable {x : P.F} {g : GL ι P.F}
set_option maxHeartbeats 2250000

theorem cofinal (d : P.Valuation) :
    letI := D.top
    ∀ U : OpenSubgroup (GL ι P.F), ∃ m, ∀ x, NearOne P.O P.π m x → x ∈ U := by
  letI := D.top
  intro U
  let C := (P.hyp ι : Set (GL ι P.F)) \ (U : Set (GL ι P.F))
  have hc : IsCompact C := (D.compact_gl ι).diff U.isOpen
  let B (n : ℕ) := {g : GL ι P.F | NearOne P.O P.π n g}ᶜ
  have ho : ∀ n, IsOpen (B n) := fun n ↦ (D.closed_near n ι).isOpen_compl
  have hm : Monotone B := by
    intro m n h g hg hn
    exact hg (weaker h hn)
  have hC : C ⊆ ⋃ n, B n := by
    intro g hg
    by_contra h
    have he : g = 1 := separated d (fun n ↦
      Classical.byContradiction fun hn ↦ h (Set.mem_iUnion.mpr ⟨n,hn⟩))
    exact hg.2 (he.symm ▸ U.one_mem)
  obtain ⟨n,hn⟩ := hc.elim_directed_cover B ho hC hm.directed_le
  refine ⟨n+1,fun g h ↦ ?_⟩
  by_contra hg
  exact hn ⟨near_hyp h,hg⟩ (weaker (Nat.le_succ n) h)

end PanelTopology

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ClearingDenominatorsOnTheGeometricAffineLine
section



/-! # Clearing denominators after extension of the constant field -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricLine
variable {K F : Type u} [Field K] [Field F] [Algebra K F]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S]

open Algebra.TensorProduct

def tensorIn (K F R S : Type u) [Field K] [Field F] [Algebra K F]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] : R ⊗[K] F →ₐ[K] S ⊗[K] F :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R S) (AlgHom.id K F)

theorem injective [IsDomain R] {x : R} [IsLocalization.Away x S] (hx : x ≠ 0) :
    Function.Injective (tensorIn K F R S) := by
  have hin : Function.Injective (IsScalarTower.toAlgHom K R S).toLinearMap :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := F) _ hin

theorem clear (x : R) [IsLocalization.Away x S] (z : S ⊗[K] F) :
    ∃ a b : R ⊗[K] F, z * tensorIn K F R S b = tensorIn K F R S a ∧
      IsUnit (tensorIn K F R S b) := by
  let f := tensorIn K F R S
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,1,by rw [zero_mul,map_zero],by rw [map_one];exact isUnit_one⟩
  | tmul s t =>
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x s
    refine ⟨a ⊗ₜ[K] t,(x^n) ⊗ₜ[K] (1 : F),?_,?_⟩
    · change s ⊗ₜ[K] t * (algebraMap R S (x^n) ⊗ₜ[K] (1 : F)) =
        algebraMap R S a ⊗ₜ[K] t
      rw [tmul_mul_tmul,map_pow,ha,mul_one]
    · have hu : IsUnit (algebraMap R S (x^n)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit x).pow n
      exact hu.map (includeLeft : S →ₐ[K] S ⊗[K] F)
  | add v w hv hw =>
    obtain ⟨a,b,ha,hb⟩ := hv
    obtain ⟨c,d,hc,hd⟩ := hw
    refine ⟨a*d+c*b,b*d,?_,by rw [map_mul];exact hb.mul hd⟩
    rw [map_mul,map_add,map_mul,map_mul,← ha,← hc]
    ring

theorem remainsDomain [IsDomain R] [IsDomain (R ⊗[K] F)] {x : R}
    [IsLocalization.Away x S] (hx : x ≠ 0) : IsDomain (S ⊗[K] F) := by
  let f := tensorIn K F R S
  have hin : Function.Injective f := injective hx
  letI : Nontrivial (S ⊗[K] F) := hin.nontrivial
  suffices NoZeroDivisors (S ⊗[K] F) from NoZeroDivisors.to_isDomain _
  constructor
  intro v w hw
  obtain ⟨a,b,ha,hb⟩ := clear x v
  obtain ⟨c,d,hc,hd⟩ := clear x w
  have he : a*c = 0 := by
    apply hin
    rw [map_zero,map_mul]
    change tensorIn K F R S a * tensorIn K F R S c = 0
    rw [← ha,← hc,mul_mul_mul_comm,hw,zero_mul]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (hb.mul_left_eq_zero.mp (ha.trans (by rw [h,map_zero])))
  · exact Or.inr (hd.mul_left_eq_zero.mp (hc.trans (by rw [h,map_zero])))
end GeometricLine
end BUFM.PositiveBG.LinePaths

end
end


-- Positive.TheFunctionFieldOfTheGeometricPuncturedLine
section


/-! # The geometric function field of the open line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricLine
variable {K : Type u} [Field K] {m : ℕ} [NeZero m]

abbrev coord (K : Type u) [Field K] (m : ℕ) :=
  Localization.Away ((Polynomial.X : K[X])^m - 1)

abbrev extended (K : Type u) [Field K] (m : ℕ) :=
  coord K m ⊗[K] AlgebraicClosure K

theorem polynomial_nonzero (K : Type u) [Field K] (m : ℕ) [NeZero m] :
    (Polynomial.X : K[X])^m - 1 ≠ 0 := by
  simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (NeZero.pos m) (1 : K)

theorem geometricDomain (K : Type u) [Field K] (m : ℕ) [NeZero m] :
    IsDomain (extended K m) := by
  let F := AlgebraicClosure K
  let e := (Algebra.TensorProduct.comm K K[X] F).trans (polyEquivTensor K F).symm
  letI : IsDomain (K[X] ⊗[K] AlgebraicClosure K) := e.injective.isDomain e
  exact remainsDomain (K:=K) (R:=K[X]) (S:=coord K m) (F:=AlgebraicClosure K)
    (polynomial_nonzero K m)

attribute [local instance] geometricDomain

abbrev genericField (K : Type u) [Field K] (m : ℕ) [NeZero m] :=
  AlgebraicClosure (FractionRing (extended K m))

def constants (K : Type u) [Field K] (m : ℕ) [NeZero m] :
    AlgebraicClosure K →+* genericField K m :=
  (algebraMap (extended K m) (genericField K m)).comp
    (Algebra.TensorProduct.includeRight : AlgebraicClosure K →ₐ[K] extended K m).toRingHom

theorem generic_faithful (K : Type u) [Field K] (m : ℕ) [NeZero m] :
    FaithfulSMul (extended K m) (genericField K m) := by
  let A := extended K m
  let F := FractionRing A
  apply (faithfulSMul_iff_algebraMap_injective A (genericField K m)).mpr
  rw [IsScalarTower.algebraMap_eq A F (genericField K m)]
  exact (algebraMap F (genericField K m)).injective.comp (IsFractionRing.injective A F)

end GeometricLine
end BUFM.PositiveBG.LinePaths

end
end


-- Positive.ACommonGeometricGenericPointForTheOpenLine
section


/-! # A common geometric generic point over the arithmetic and geometric line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricLine
variable {K : Type u} [Field K] {m : ℕ} [NeZero m]

structure Base (K : Type u) [Field K] (m : ℕ) where
  R : Type u
  [ring : CommRing R]
  [ka : Algebra K R]
  [pol : Algebra K[X] R]
  [tower : IsScalarTower K K[X] R]
  [away : IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]
  [domain : IsDomain R]
  Ω : Type u
  [field : Field Ω]
  [closed : IsAlgClosed Ω]
  [ra : Algebra R Ω]
  [base : Algebra (R ⊗[K] AlgebraicClosure K) Ω]
  [scalar : IsScalarTower R (R ⊗[K] AlgebraicClosure K) Ω]
  [faithful : FaithfulSMul (R ⊗[K] AlgebraicClosure K) Ω]
  [alg : Algebra.IsAlgebraic R Ω]

attribute [instance] Base.ring Base.ka Base.pol Base.tower Base.away Base.domain Base.field
  Base.closed Base.ra Base.base Base.scalar Base.faithful Base.alg

theorem integralConstants (R : Type u) [CommRing R] [Algebra K R] :
    Algebra.IsIntegral R (R ⊗[K] AlgebraicClosure K) := by
  constructor
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | tmul r y => exact IsIntegral.tmul r (Algebra.IsIntegral.isIntegral y)
  | add _ _ ha hb => exact ha.add hb

theorem algebraicClosureOverDomain (A : Type u) [CommRing A] [IsDomain A] :
    Algebra.IsAlgebraic A (AlgebraicClosure (FractionRing A)) := by
  constructor
  intro x
  rw [IsFractionRing.isAlgebraic_iff A (FractionRing A) _]
  exact Algebra.IsAlgebraic.isAlgebraic x

def fromClosure (K : Type u) [Field K] (m : ℕ)
    (R : Type u) [CommRing R] [Algebra K R] [Algebra K[X] R]
    [IsScalarTower K K[X] R] [IsLocalization.Away ((Polynomial.X : K[X])^m - 1) R]
    [IsDomain R] [IsDomain (R ⊗[K] AlgebraicClosure K)]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra (R ⊗[K] AlgebraicClosure K) Ω]
    [FaithfulSMul (R ⊗[K] AlgebraicClosure K) Ω]
    [Algebra.IsAlgebraic (R ⊗[K] AlgebraicClosure K) Ω] : Base K m := by
  let D := R ⊗[K] AlgebraicClosure K
  letI : Algebra R Ω := ((algebraMap D Ω).comp (algebraMap R D)).toAlgebra
  letI : IsScalarTower R D Ω := IsScalarTower.of_algebraMap_eq' (R:=R) (S:=D) (A:=Ω) rfl
  letI : Algebra.IsIntegral R D := integralConstants (K := K) R
  letI : Algebra.IsAlgebraic R Ω := Algebra.IsAlgebraic.trans R D Ω
  exact { R := R, Ω := Ω }

attribute [local instance] geometricDomain

def chosen (K : Type u) [Field K] (m : ℕ) [NeZero m] : Base K m := by
  let R := coord K m
  let D := extended K m
  let Ω := genericField K m
  letI hr : IsDomain R :=
    IsLocalization.isDomain_of_le_nonZeroDivisors K[X]
      (powers_le_nonZeroDivisors_of_noZeroDivisors (polynomial_nonzero K m))
  letI : FaithfulSMul D Ω := generic_faithful K m
  letI : Algebra.IsAlgebraic D Ω := algebraicClosureOverDomain D
  exact fromClosure K m R Ω
end GeometricLine
end BUFM.PositiveBG.LinePaths

end
end


-- Positive.TheGeometricKernelAtTheChosenGenericPoint
section


/-! # The geometric kernel over the field of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricLine
variable {K : Type u} [Field K] {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
namespace Base
variable (U : Base K m)

abbrev overConstants := U.R ⊗[K] AlgebraicClosure K

def embed : AlgebraicClosure K →+* U.Ω :=
  (algebraMap U.overConstants U.Ω).comp
    (Algebra.TensorProduct.includeRight : AlgebraicClosure K →ₐ[K] U.overConstants).toRingHom

def forget : (U.Ω ≃ₐ[U.overConstants] U.Ω) →* (U.Ω ≃ₐ[U.R] U.Ω) where
  toFun s := s.restrictScalars U.R
  map_one' := rfl
  map_mul' _ _ := rfl

theorem overConstants_iff (g : U.Ω ≃ₐ[U.R] U.Ω) :
    g ∈ U.forget.range ↔ ∀ c, g (U.embed c) = U.embed c := by
  constructor
  · rintro ⟨s,rfl⟩ c
    exact s.commutes (1 ⊗ₜ[K] c)
  intro h
  have he (x : U.overConstants) :
      g (algebraMap U.overConstants U.Ω x) = algebraMap U.overConstants U.Ω x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add v w hv hw => rw [map_add,map_add,hv,hw]
    | tmul a c =>
      have ht : a ⊗ₜ[K] c = algebraMap U.R U.overConstants a *
          (1 ⊗ₜ[K] c) := by
        change _ = (a ⊗ₜ[K] (1 : AlgebraicClosure K)) * (1 ⊗ₜ[K] c)
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [ht,map_mul,map_mul,← IsScalarTower.algebraMap_apply,g.commutes]
      exact congrArg (algebraMap U.R U.Ω a * ·) (h c)
  exact ⟨AlgEquiv.ofRingEquiv (f:=g.toRingEquiv) he,rfl⟩

structure GenericSurjection (pr : Γ →* GK K) where
  η : (U.Ω ≃ₐ[U.R] U.Ω) →* Γ
  onto : Function.Surjective η
  constants : ∀ (s : U.Ω ≃ₐ[U.R] U.Ω) (c : AlgebraicClosure K),
    s (U.embed c) = U.embed (actOn (pr (η s)) c)

variable {U}

theorem GenericSurjection.geometricRange (q : U.GenericSurjection pr) :
    (q.η.comp U.forget).range = pr.ker := by
  ext g
  constructor
  · rintro ⟨s,rfl⟩
    have he := (U.overConstants_iff (U.forget s)).mp ⟨s,rfl⟩
    change actOn (pr (q.η (U.forget s))) = (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    apply AlgEquiv.ext
    intro c
    exact U.embed.injective ((q.constants _ c).symm.trans (he c))
  · intro hg
    obtain ⟨s,rfl⟩ := q.onto g
    have he : ∀ c, s (U.embed c) = U.embed c := by
      intro c
      rw [q.constants,show pr (q.η s) = 1 from hg]
      rfl
    obtain ⟨t,rfl⟩ := (U.overConstants_iff s).mpr he
    exact ⟨t,rfl⟩
end Base
end GeometricLine
end BUFM.PositiveBG.LinePaths

end
end


-- Positive.ARealizationByGeometricFibresOfFiniteEtaleAlgebras
section


/-! # Realizing a finite set by the geometric points of an étale algebra -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricLine
variable {K : Type u} [Field K] {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
variable [TopologicalSpace Γ] {Y : Type u} {ρ : Γ →* Equiv.Perm Y} {P : LinePaths pr m}
namespace Base
variable {U : Base K m} (q : U.GenericSurjection pr)

abbrev GenericSurjection.point : GenericPoint pr m where
  R := U.R
  Ω := U.Ω
  monodromy := q.η.comp U.forget
  range_eq := q.geometricRange

/-- The generic comparison identifies sets of geometric points.
The copies of the ground coordinate ring and its geometric point are fixed. -/
structure FibreData (P : LinePaths pr m) (ρ : Γ →* Equiv.Perm Y) where
  A : Type u
  [ring : CommRing A]
  [base : Algebra K A]
  [alg : Algebra U.R A]
  [tower : IsScalarTower K U.R A]
  [finite : Module.Finite U.R A]
  [flat : Module.Flat U.R A]
  [etale : Algebra.Etale U.R A]
  generic : Y ≃ (A →ₐ[U.R] U.Ω)
  act : ∀ (s : U.Ω ≃ₐ[U.R] U.Ω) (a : A) y,
    s (generic y a) = generic (ρ (q.η s) y) a
  zero : Transport (K := K) ρ (q.point.parameter A) P.zero (0 : K)
  fibre : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1),
    Transport (K := K) ρ (q.point.parameter A) (P.path W t ht) t

attribute [instance] FibreData.ring FibreData.base FibreData.alg FibreData.tower
  FibreData.finite FibreData.flat FibreData.etale

open GeometricPoints

def FibreData.cover [Finite Y] (V : FibreData q P ρ) :
    q.point.Cover P ρ where
  A := V.A
  generic := functions V.generic
  act := by
    intro s a y
    change s (functions V.generic (1 ⊗ₜ[U.R] a) y) =
      functions V.generic (1 ⊗ₜ[U.R] a) (ρ (q.η (U.forget s)) y)
    rw [eval_on_section,eval_on_section]
    exact V.act (U.forget s) a y
  zero := V.zero
  fibre := V.fibre
end Base
end GeometricLine
end BUFM.PositiveBG.LinePaths

end
end


-- Positive.TheGenericPointOverTheOriginalNumberField
section


/-! # The generic point above the original number field -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricLine
variable {K : Type u} [Field K] {m : ℕ} [NeZero m]

end GeometricLine

open GeometricLine
variable {K Γ : Type u} [Field K] [Group Γ] [TopologicalSpace Γ]
    {pr : Γ →* GK K} {m : ℕ} [NeZero m]

def GeometricFibres (P : LinePaths pr m) : Prop :=
  ∃ q : (chosen K m).GenericSurjection pr, ∀ (Y : Type u) [Finite Y] [Nonempty Y]
    (ρ : Γ →* Equiv.Perm Y), IsLocallyConstant ρ → Nonempty (Base.FibreData q P ρ)

theorem GeometricFibres.finiteEtale {P : LinePaths pr m} (h : P.GeometricFibres) :
    P.FiniteEtale := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q.point,fun Y _ _ ρ hc ↦ ?_⟩
  obtain ⟨V⟩ := hq Y ρ hc
  exact ⟨V.cover q⟩

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.EvaluationAtAnyGeometricPointOfThePuncturedLine
section


/-! # The geometric point of the open line at an arbitrary smooth parameter -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

open Polynomial
variable (U) {t : H}

theorem allowed (ht : t^m ≠ 1) :
    IsUnit ((aeval (R:=K) (algebraMap H (AlgebraicClosure H) t)).toRingHom
      ((X : K[X])^m-1)) := by
  rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub,map_pow,aeval_X,map_one,
    ← map_pow,← map_one (algebraMap H _),← map_sub,isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (algebraMap H _).injective).mpr (sub_ne_zero.mpr ht)

def evaluate (ht : t^m ≠ 1) : U.R →ₐ[K] AlgebraicClosure H where
  __ := IsLocalization.Away.lift (S:=U.R) ((X : K[X])^m-1) (allowed (K:=K) ht)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply K K[X] U.R]
    exact (IsLocalization.Away.lift_eq (S:=U.R) ((X : K[X])^m-1) (allowed (K:=K) ht)
      (algebraMap K K[X] c)).trans ((aeval _).commutes c)

theorem evaluate_X (ht : t^m ≠ 1) :
    U.evaluate ht (algebraMap K[X] U.R X) = algebraMap H (AlgebraicClosure H) t := by
  unfold evaluate
  change IsLocalization.Away.lift (S:=U.R) ((X : K[X])^m-1) (allowed (K:=K) ht)
    (algebraMap K[X] U.R X) = _
  rw [IsLocalization.Away.lift_eq]
  exact aeval_X _

end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheFibreOfAnEtaleAlgebraAtASpecifiedValueOfTheCoordinate
section


/-! # A geometric point above evaluation is characterized by one coordinate -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

open Polynomial
variable {t : H} {A : Type u} [CommRing A] [Algebra K A] [Algebra U.R A] [IsScalarTower K U.R A]

theorem determined_by_X {f g : U.R →ₐ[K] AlgebraicClosure H}
    (h : f (algebraMap K[X] U.R X) = g (algebraMap K[X] U.R X)) : f = g := by
  have e : f.comp (IsScalarTower.toAlgHom K K[X] U.R) =
      g.comp (IsScalarTower.toAlgHom K K[X] U.R) := Polynomial.algHom_ext h
  have he : f.toRingHom = g.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers ((X : K[X])^m-1)) (congrArg AlgHom.toRingHom e)
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun he x

theorem above_iff (ht : t^m ≠ 1) (f : A →ₐ[K] AlgebraicClosure H) :
    f.comp (IsScalarTower.toAlgHom K U.R A) = U.evaluate ht ↔
      f (algebraMap U.R A (algebraMap K[X] U.R X)) = algebraMap H (AlgebraicClosure H) t := by
  rw [← U.evaluate_X ht]
  exact ⟨fun h ↦ DFunLike.congr_fun h _,fun h ↦ determined_by_X h⟩

end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.GeometricFibresOfFiniteEtaleCoversAsHomomorphismsOverTheOpenLine
section


/-! # Geometric fibres of a finite étale cover over the open line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

structure CoverOn (U : Base K m) where
  A : Type u
  [ring : CommRing A]
  [alg : Algebra U.R A]
  [finite : Module.Finite U.R A]
  [flat : Module.Flat U.R A]
  [etale : Algebra.Etale U.R A]

attribute [instance] CoverOn.ring CoverOn.alg CoverOn.finite CoverOn.flat CoverOn.etale

namespace CoverOn
variable (C : CoverOn U) {t : H}

instance baseField : Algebra K C.A := Algebra.compHom C.A (algebraMap K U.R)

instance tower : IsScalarTower K U.R C.A := IsScalarTower.of_algebraMap_eq' rfl

abbrev fibre (ht : t^m ≠ 1) :=
  letI := (U.evaluate ht).toRingHom.toAlgebra
  C.A →ₐ[U.R] AlgebraicClosure H

def coordinate (ht : t^m ≠ 1) : C.fibre ht ≃
    {f : C.A →ₐ[K] AlgebraicClosure H //
      f (algebraMap U.R C.A (algebraMap K[X] U.R Polynomial.X)) = algebraMap H _ t} := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=U.R) (A:=AlgebraicClosure H)
    fun c ↦ ((U.evaluate ht).commutes c).symm
  refine {
    toFun := fun f ↦ ⟨f.restrictScalars K,(above_iff ht _).mp (AlgHom.ext fun a ↦ f.commutes a)⟩
    invFun := fun f ↦ ⟨f.val.toRingHom,fun a ↦ DFunLike.congr_fun ((above_iff ht f.val).mpr f.prop) a⟩
    left_inv := fun f ↦ rfl
    right_inv := fun f ↦ rfl }

theorem coordinate_apply (ht : t^m ≠ 1) (f : C.fibre ht) (a : C.A) :
    ((C.coordinate ht) f).val a = f a := rfl

end CoverOn

end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end
