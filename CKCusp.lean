import BUFM.GramBasis
import CIPotential
import CoreBatch00118
import CoreBatch00136
import CoreBatch00190
import CoreBatch00566
import CoreBatch10917

/- Source CKCenter.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

theorem trivial_twist {M : Type u} (Z : Published.CuspidalModel.Space M K n)
    {χ : Ideles K →* ℂˣ} (hχ : ∀ x, χ x = 1) : Z.byTwist Z χ := by
  refine ⟨fun _ ↦ 1,fun f hf ↦ ?_⟩
  simpa only [Published.CuspidalModel.weight,hχ,map_one,mul_one,
    Units.val_one,one_mul,id_eq,MulEquiv.refl_apply] using hf

theorem of_csd (I : QuadraticReciprocity.{u}) (h : RealPart F j)
    {π : (Y.factors.all K n).Rep} (hc : ConjugateDual A π j) :
    CMFunctions A π := by
  obtain ⟨μ,hm,hμ⟩ := quadratic I h n
  obtain ⟨χ,hχ,hp⟩ := polar_iff.mp hm
  obtain ⟨τ,hτ,hπ⟩ := hc
  refine ⟨F,_,_,_,j,h,χ,hp.signs_and_weights h.real,τ,τ,hπ,hτ,?_⟩
  rw [hχ]
  exact trivial_twist _ hμ

theorem on_centre (I : QuadraticReciprocity.{u}) (h : RealPart F j)
    (A : Published.CuspidalModel.Family Y.factors)
    (l : LocalCompatibility Y) (m : SatakeChoice.Independence Y.system)
    (E : ArtinInputs.{u}) (d : DiscreteCenter Y.packets.spectrum.catalogue K) :
    CMFunctions A d.center :=
  of_csd I h (A.center_of_block l m E d j h.conjugate)

#print axioms on_centre

end Precision
end Attach
end BUFM.LLC
end


/- Source CKGram.lean -/




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Blocks
open Matrix Patch SingleBlock
variable {G K ι E : Type u} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : G →* GL ι K} {d : E → ℕ}

theorem minor [IsAlgClosed K] (hs : Simple r.range) :
    ∃ X Y : ι × ι → G, IsUnit (gram (fun g ↦ (r g).val.trace) X Y).det := by
  apply spanning_gram (r:=values r)
  apply Submodule.eq_top_iff'.mpr
  intro A
  obtain ⟨a,rfl⟩ := Simple.full Reduction.Density.image_spanning hs A
  induction a using MonoidAlgebra.induction_on with
  | hM x =>
    rw [mat,MonoidAlgebra.lift_of]
    exact Submodule.subset_span ⟨x,rfl⟩
  | hadd _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable [Fintype E]

omit [DecidableEq ι] in
theorem bound {t : G → K} (a : ∀ e, G →* Matrix (Fin (d e)) (Fin (d e)) K)
    (ht : ∀ g, t g = ∑ e, (a e g).trace) (X Y : ι × ι → G) :
    (gram t X Y).rank ≤ ∑ e, d e ^ 2 := by
  let F := Σ e, Fin (d e) × Fin (d e)
  let B : Matrix (ι × ι) F K := Matrix.of fun i k ↦ rows (a k.1 (X i)) k.2
  let C : Matrix F (ι × ι) K := Matrix.of fun k i ↦ cols (a k.1 (Y i)) k.2
  have he : gram t X Y = B * C := by
    ext i j
    change t (X i * Y j) = _
    rw [ht,Matrix.mul_apply]
    simp only [map_mul,trace_pair,dotProduct]
    exact (Fintype.sum_sigma (fun k : F ↦ B i k * C k j)).symm
  have hc : Fintype.card F = ∑ e, d e ^ 2 := by
    simp [F,Fintype.card_sigma,sq]
  rw [he,←hc]
  exact (rank_mul_le_left B C).trans (rank_le_card_width B)

#print axioms minor
#print axioms bound

end Attach.Blocks
end BUFM.LLC
end


/- Source CKSingle.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Blocks
open Matrix Patch SingleBlock
variable {G K ι E : Type u} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : G →* GL ι K} {d : E → ℕ}

variable [Fintype E]

theorem one_of_squares (hd : ∀ e, 0 < d e)
    (h : (∑ e, d e)^2 ≤ ∑ e, (d e)^2) : Subsingleton E := by
  refine ⟨fun i j ↦ ?_⟩
  by_contra hn
  apply (not_lt.mpr h)
  rw [sq,Finset.sum_mul]
  apply Finset.sum_lt_sum
  · intro e _
    rw [sq]
    exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f:=d)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e))
  refine ⟨i,Finset.mem_univ _,?_⟩
  have hj : d j ≤ ∑ e ∈ Finset.univ.erase i, d e :=
    Finset.single_le_sum (f:=d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr
      ⟨Ne.symm hn,Finset.mem_univ _⟩)
  rw [sq,←Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right ((hd j).trans_le hj)) (hd i)

/-- In any characteristic the trace of an absolutely simple representation
of dimension n cannot be a sum of traces of smaller pieces of total
dimension at most n, whether or not those pieces are semisimple. -/
theorem single [IsAlgClosed K] (hs : Simple r.range)
    (a : ∀ e, G →* Matrix (Fin (d e)) (Fin (d e)) K)
    (hd : ∀ e, 0 < d e)
    (hn : (∑ e, d e) ≤ Fintype.card ι)
    (ht : ∀ g, (r g).val.trace = ∑ e, (a e g).trace) :
    Subsingleton E := by
  obtain ⟨X,Y,h⟩ := minor hs
  have h' := bound a ht X Y
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr h),Fintype.card_prod,←sq] at h'
  exact one_of_squares hd ((Nat.pow_le_pow_left hn 2).trans h')

#print axioms single

end Attach.Blocks
end BUFM.LLC
end


/- Source CKLength.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Blocks
open Matrix Patch SingleBlock
variable {G K ι E : Type u} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : G →* GL ι K} {d : E → ℕ}

variable {b : E → ℕ}

theorem collapse (hd : ∀ e, 0 < b e)
    (h : Subsingleton (Σ e, Fin (b e))) :
    Subsingleton E ∧ ∀ e, b e = 1 := by
  let p : E → Σ e, Fin (b e) := fun i ↦ ⟨i,⟨0,hd i⟩⟩
  refine ⟨⟨fun x y ↦ congrArg Sigma.fst (h.elim (p x) (p y))⟩,fun e ↦ ?_⟩
  have h' : Subsingleton (Fin (b e)) :=
    ⟨fun x y ↦ eq_of_heq (Sigma.mk.inj (h.elim ⟨e,x⟩ ⟨e,y⟩)).2⟩
  have hc := Fintype.card_le_one_iff_subsingleton.mpr h'
  rw [Fintype.card_fin] at hc
  exact hc.antisymm (hd e)

variable [Fintype E] [IsAlgClosed K]

theorem one_position (hd : ∀ e, 0 < d e) (hb : ∀ e, 0 < b e)
    (hn : (∑ e, d e * b e) = Fintype.card ι) (hs : Simple r.range)
    (A : ∀ e, Fin (b e) → G →* Matrix (Fin (d e)) (Fin (d e)) K)
    (ht : ∀ g, (r g).val.trace = ∑ e, ∑ j, (A e j g).trace) :
    Subsingleton E ∧ ∀ e, b e = 1 := by
  apply collapse hb
  apply single (d:=fun e : Σ i, Fin (b i) ↦ d e.1) hs (fun i ↦ A i.1 i.2)
    (fun i ↦ hd i.1)
  · rw [Fintype.sum_sigma,←hn]
    simp [mul_comm]
  intro g
  rw [ht,Fintype.sum_sigma]

#print axioms one_position

end Attach.Blocks
end BUFM.LLC
end


/- Source CKWhole.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Blocks
open Matrix Patch SingleBlock
variable {G K ι E : Type u} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : G →* GL ι K} {d : E → ℕ}

open Isobaric
variable {H : Type u} [Group H] [IsAlgClosed K]
    {σ : H →* H} {ε ξ : H →* Kˣ} {a : H →* Matrix ι ι K}

/-- A match after arbitrary restriction and a scalar twist forces
a single cuspidal term of full rank and excludes every proper string. -/
theorem single_centre (D : Isobaric.Spectrum σ ε ξ a)
    (w : G →* H) (η : G →* K) (hs : Simple r.range)
    (ht : ∀ g, (r g).val.trace = η g * (a (w g)).trace) :
    Subsingleton D.A ∧ (∀ i, D.b i = 1) ∧ (∀ i, D.a i = Fintype.card ι) := by
  have hn : (∑ i, D.a i * D.b i) = Fintype.card ι := by
    simpa only [Isobaric.Index,Fintype.card_sigma,Fintype.card_fin] using
      Fintype.card_congr D.e.symm
  let B : ∀ i, Fin (D.b i) → G →* Matrix (Fin (D.a i)) (Fin (D.a i)) K :=
    fun i j ↦ tensor η ((tensor (Isobaric.values ξ)
      (tensor ((Isobaric.values ε)^j.val) (tensor (Isobaric.values (D.ψ i)) (D.s i)))).comp w)
  have he : ∀ g, (r g).val.trace = ∑ i, ∑ j, (B i j g).trace := by
    intro g
    rw [ht,DFunLike.congr_fun D.realization (w g)]
    change η g * ((ξ (w g)).val •
      basis D.U (discrete ε D.s D.ψ D.b D.e) (w g)).trace = _
    rw [trace_smul,smul_eq_mul,trace_basis,trace_discrete]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = (η g • ((ξ (w g)).val • ((ε (w g)).val ^ j.val •
      ((D.ψ i (w g)).val • D.s i (w g))))).trace
    simp only [trace_smul,smul_eq_mul]
  obtain ⟨h,hb⟩ := one_position D.positive D.length_pos hn hs B he
  refine ⟨h,hb,fun i ↦ ?_⟩
  rw [←hn,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),hb,mul_one]
  exact fun j _ he ↦ (he (h.elim j i)).elim

#print axioms single_centre

end Attach.Blocks
end BUFM.LLC
end


/- Source CKWeight.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

theorem total_rank (h : L.matchesWeight a) :
    ∑ i, (L.block i).a * (L.block i).b = n := by
  obtain ⟨e,_⟩ := h (IsAlgClosed.lift : K →ₐ[ℚ] ℂ)
  simpa only [DiscreteFamily.entries,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fin] using Fintype.card_congr e

def contra (a : Highest.Weight K n) : Highest.Weight K n :=
  fun s k ↦ -(a s k.rev)

theorem contra_antitone (ha : ∀ s, Antitone (a s)) (s) : Antitone (contra a s) :=
  fun _ _ e ↦ neg_le_neg (ha s (Fin.rev_le_rev.mpr e))

theorem centre_weight (h : L.matchesWeight a) (ha : ∀ s, Antitone (a s))
    (i : L.I) (he : (L.block i).a = n) (hb : (L.block i).b = 1) :
    let p : (Y.factors.all K n).Rep := he ▸ (L.block i).center
    Highest.OfWeight (Y.packets.spectrum.systems K n).classes p (contra a) := by
  subst n
  refine ⟨contra_antitone ha,fun s ↦ ?_⟩
  obtain ⟨e,he⟩ := h s
  let b : Fin (L.block i).b := ⟨0,(L.block i).length⟩
  let p : Fin (L.block i).a → L.entries := fun k ↦ ⟨i,k,b⟩
  have hp : Function.Injective p := by
    intro x y h
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)
  let u := Equiv.ofBijective (e ∘ p)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨e.injective.comp hp,rfl⟩)
  refine ⟨u.symm,fun k ↦ ?_⟩
  have h' := he (p (u.symm k))
  have hx : e (p (u.symm k)) = k := u.apply_symm_apply k
  have hz : Isobaric.Ranks.exponent (L.block i).b b = 0 := by
    simp [Isobaric.Ranks.exponent,b,hb]
  rw [hx,DiscreteFamily.inf] at h'
  change _ + Isobaric.Ranks.exponent (L.block i).b b = _ at h'
  rw [hz,add_zero] at h'
  simpa only [Highest.infinitesimal,contra,Fin.rev_rev,Int.cast_neg,neg_neg,
    Isobaric.Ranks.exponent,←add_sub_assoc] using h'

#print axioms centre_weight

end Precision
end Attach
end BUFM.LLC
end


/- Source CKValue.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

def atBlocks (L : DiscreteFamily Y.packets.spectrum.catalogue K) (v : Place K) :=
  ∑ i : L.I, ∑ k : Fin (L.block i).b,
    (LocalWD.normPower v (StringLabel.shift (L.block i).b k)).val *
    ((L.dataAt i).raw v).val.trace

theorem single_value (v : Place K) (i : L.I) (h : Subsingleton L.I)
    (hb : (L.block i).b = 1) :
    atBlocks L v = ((L.dataAt i).raw v).val.trace := by
  let k : Fin (L.block i).b := ⟨0,(L.block i).length⟩
  have hk : Subsingleton (Fin (L.block i).b) := by rw [hb]; infer_instance
  have h' : StringLabel.shift (L.block i).b k = 0 := by
    simp [StringLabel.shift,k,hb]
  rw [atBlocks,Fintype.sum_eq_single i (fun j hj ↦ (hj (h.elim j i)).elim),
    Fintype.sum_eq_single k (fun l hl ↦ (hl (hk.elim l k)).elim),h']
  simp [LocalWD.normPower]

theorem data_cast (v : Place K) (i : L.I) (he : (L.block i).a = n) :
    let p : (Y.factors.all K n).Rep := he ▸ (L.block i).center
    ((L.dataAt i).raw v).val.trace = (((Y.packets.spectrum.systems K n).finitePart p).raw v).val.trace := by
  subst n
  rfl

theorem centre_cm (I : QuadraticReciprocity.{u}) (h : RealPart F j)
    (A : Published.CuspidalModel.Family Y.factors)
    (l : LocalCompatibility Y) (m : SatakeChoice.Independence Y.system)
    (E : ArtinInputs.{u}) (i : L.I) (he : (L.block i).a = n) :
    let p : (Y.factors.all K n).Rep := he ▸ (L.block i).center
    CMFunctions A p := by
  subst n
  exact on_centre I h A l m E (L.block i)

end Precision
end Attach
end BUFM.LLC
end


/- Source CKCusp.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

/-- Recover a single polarized cuspidal class from the discrete block sum.
The Galois summands need not themselves be irreducible. -/
theorem cusp [Nonempty ι]
    (I : QuadraticReciprocity.{u}) (h : RealPart F j)
    (A : Published.CuspidalModel.Family Y.factors)
    (l : LocalCompatibility Y) (m : SatakeChoice.Independence Y.system)
    (E : ArtinInputs.{u})
    {a : Highest.Weight K (Fintype.card ι)}
    (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (hs : SingleBlock.Simple σ.range)
    (B : ∀ i, Fin (L.block i).b → GK K →*
      Matrix (Fin (L.block i).a) (Fin (L.block i).a) (Closure V.D))
    (ht : ∀ g, (σ g).val.trace = ∑ i, ∑ j, (B i j g).trace)
    (hf : ∀ᶠ v : Place K in cofinite,
      (σ (reference v).φ⁻¹).val.trace =
      D.j (Potential.normPower v (Fintype.card ι) * atBlocks L v)) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      frobeniusTrace Y D π σ := by
  have hn := total_rank hw
  obtain ⟨hI,hb⟩ := Blocks.one_position (fun i ↦ (L.block i).pos)
    (fun i ↦ (L.block i).length) hn hs B ht
  have hi : Nonempty L.I := by
    by_contra he
    have h' := Fintype.card_pos (α:=ι)
    rw [←hn] at h'
    rw [Finset.sum_eq_zero (fun i _ ↦ (he ⟨i⟩).elim)] at h'
    exact lt_irrefl _ h'
  let i := hi.some
  have he : (L.block i).a = Fintype.card ι := by
    rw [←hn,Fintype.sum_eq_single i (fun k hk ↦ (hk (hI.elim k i)).elim),hb,mul_one]
  refine ⟨_,centre_cm (L:=L) I h A l m E i he,centre_weight hw ha i he (hb i),?_⟩
  filter_upwards [hf] with v hv
  rw [hv,single_value v i hI (hb i),data_cast v i he]
 
#print axioms cusp

end Precision
end Attach
end BUFM.LLC
end

