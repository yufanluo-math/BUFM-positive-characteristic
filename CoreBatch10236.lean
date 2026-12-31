import Mathlib.RingTheory.Invariant
import CoreBatch00154
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Quotient
import CoreBatch00200
import CoreBatch00108
import CoreBatch00322
import CoreBatch00314
import CoreBatch00286
import CoreBatch10186
import CoreBatch00497
import BUFM.ClosedSeries
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
import BUFM.RestrictedSeries
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import BUFM.WordSpecialization
import Mathlib.Topology.Algebra.Group.Quotient
import BUFM.WordRingLift
import BUFM.DiskEvaluation
import BUFM.WordDeterminant
import BUFM.TowerRegular
import BUFM.TwoLegs


-- OrbitPolynomials
section


/-! # Simultaneous conjugacy of specializations into a domain
The coefficients of the orbit polynomial are invariant. Apply this
to a polynomial with one distinct slot for every group element, to
obtain the same conjugating element on the entire source ring. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Polynomial
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Orbit
variable {B : Type u} {D : Type v} [CommRing B] [CommRing D] [IsDomain D]
    (G : Type w) [Group G] [MulSemiringAction G B] (f j : B →+* D)

theorem point [Fintype G] (h : ∀ b : B, (∀ g : G, g • b = b) → f b = j b)
    (x : B) : ∃ g : G, f (g • x) = j x := by
  have he : (MulSemiringAction.charpoly G x).map f =
      (MulSemiringAction.charpoly G x).map j := by
    ext n
    rw [coeff_map,coeff_map,h _ (MulSemiringAction.smul_coeff_charpoly x n)]
  have hz : ((MulSemiringAction.charpoly G x).map f).eval (j x) = 0 := by
    rw [he,eval_map,eval₂_hom,MulSemiringAction.eval_charpoly,map_zero]
  rw [MulSemiringAction.charpoly_eq,← coe_mapRingHom,map_prod,eval_prod,Finset.prod_eq_zero_iff] at hz
  obtain ⟨g,_,hg⟩ := hz
  exact ⟨g,(sub_eq_zero.mp (show j x - f (g • x) = 0 by simpa using hg)).symm⟩

theorem simultaneous [Finite G] (h : ∀ b : B, (∀ g : G, g • b = b) → f b = j b) :
    ∃ g : G, ∀ x : B, f (g • x) = j x := by
  classical
  letI := Fintype.ofFinite G
  by_contra! hn
  choose x hx using hn
  let e : G ↪ ℕ := (Fintype.equivFin G).toEmbedding.trans Fin.valEmbedding
  let p : B[X] := ∑ g, monomial (e g) (x g)
  have hp (g : G) : p.coeff (e g) = x g := by
    simp [p,finset_sum_coeff,coeff_monomial,e.injective.eq_iff]
  have hi (q : B[X]) (hq : ∀ g : G, g • q = q) :
      (mapRingHom f) q = (mapRingHom j) q := by
    change q.map f = q.map j
    ext n
    rw [coeff_map,coeff_map]
    apply h
    intro g
    rw [← coeff_smul,hq]
  obtain ⟨g,hg⟩ := point G _ _ hi p
  apply hx g
  change (g • p).map f = p.map j at hg
  have he := congrArg (fun q : D[X] ↦ q.coeff (e g)) hg
  simpa only [coeff_map,coeff_smul,hp] using he

end Orbit

end BUFM.Primes.GaloisModel
end

end


-- FiniteInertiaOrder
section




/-! # Residue automorphisms and the inertia kernel at one prime
Count the orbit of the prime in the extension ring, the stabilizer and
its action on the finite residue field. The ramification index enters
only through the numerical fundamental identity. -/

noncomputable section
namespace BUFM.Primes.GaloisModel
open Module MulAction
open scoped Pointwise
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 340000

section
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type w) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

theorem orbit_eq [Finite G] [Algebra.IsInvariant A B G] :
    orbit G P = p.primesOver B := by
  ext Q
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨inferInstance,⟨?_⟩⟩
    rw [Ideal.under_smul,← Ideal.over_def P p]
  · rintro ⟨hQ,h⟩
    obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G P Q
      ((Ideal.over_def P p).symm.trans h.over)
    exact ⟨g,hg.symm⟩

theorem stabilizer_order [Finite G] [Algebra.IsInvariant A B G] :
    (p.primesOver B).ncard * Nat.card (stabilizer G P) = Nat.card G := by
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup G P)
  rw [Nat.card_prod,orbit_eq p P G] at h
  exact h

theorem acting_trivially (g : stabilizer G P) :
    Ideal.Quotient.stabilizerHom P p G g = 1 ↔ ∀ x : B, g.val • x - x ∈ P := by
  constructor
  · intro hg x
    have h := DFunLike.congr_fun hg (Ideal.Quotient.mk P x)
    exact Ideal.Quotient.eq.mp h
  · intro hg
    apply AlgEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr (hg x)

theorem kernel_test :
    Function.Injective (Ideal.Quotient.stabilizerHom P p G) ↔
    ∀ g : G, (∀ x : B, g • x - x ∈ P) → g = 1 := by
  rw [injective_iff_map_eq_one]
  constructor
  · intro h g hg
    have hm : g ∈ stabilizer G P := by
      apply inv_mem_iff.mp
      rw [mem_stabilizer_iff]
      ext x
      rw [Ideal.mem_inv_pointwise_smul_iff,← Ideal.Quotient.eq_zero_iff_mem,
        Ideal.Quotient.eq.mpr (hg x),Ideal.Quotient.eq_zero_iff_mem]
    exact congrArg Subtype.val (h ⟨g,hm⟩ ((acting_trivially p P G ⟨g,hm⟩).mpr hg))
  · intro h g hg
    exact Subtype.ext (h _ ((acting_trivially p P G g).mp hg))

theorem residue_order [p.IsMaximal] [Finite (B ⧸ P)] :
    Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) = p.inertiaDeg P := by
  haveI := Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain _)
  letI := Ideal.Quotient.field P
  letI := Ideal.Quotient.field p
  rw [Ideal.inertiaDeg_algebraMap,Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

theorem kernel_iff_one [Finite G] [Algebra.IsInvariant A B G]
    [p.IsMaximal] [Finite (B ⧸ P)] {e : ℕ}
    (hh : (p.primesOver B).ncard * (e * p.inertiaDeg P) = Nat.card G) :
    (∀ g : G, (∀ x : B, g • x - x ∈ P) → g = 1) ↔ e = 1 := by
  let f := Ideal.Quotient.stabilizerHom P p G
  have hf : Function.Surjective f := Ideal.Quotient.stabilizerHom_surjective G p P
  have hp : 0 < (p.primesOver B).ncard :=
    Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ hh) (Nat.card_pos (α:=G))
  have he := Nat.eq_of_mul_eq_mul_left hp ((stabilizer_order p P G).trans hh.symm)
  have hi : 0 < p.inertiaDeg P := by
    rw [← residue_order p P]
    haveI := Finite.of_surjective _ hf
    exact Nat.card_pos
  rw [← kernel_test p P G]
  change Function.Injective f ↔ _
  rw [show Function.Injective f ↔ Function.Bijective f from
    ⟨fun h ↦ ⟨h,hf⟩,fun h ↦ h.1⟩,Nat.bijective_iff_surjective_and_card,
    and_iff_right hf,he,residue_order p P]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hi (h.trans (one_mul _).symm),
    fun h ↦ by rw [h,one_mul]⟩

end

end BUFM.Primes.GaloisModel
end

end


-- AnyWeightLocal
section



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open IsLocalRing
universe u

namespace UnitLevel
variable {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ}

/-- Each p-th power gains one step, including when p is two. -/
theorem principal_pow [CharP (ResidueField R) p] {x : R} (hx : residue R x = 1) (c : ℕ) :
    x^(p^c) - 1 ∈ maximalIdeal R ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ p,pow_mul,← mul_geom_sum,pow_succ]
    apply Ideal.mul_mem_mul ih
    rw [← residue_eq_zero_iff]
    simp only [map_sum,map_pow,hx,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,CharP.cast_eq_zero]

def reduce (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) :
    Rˣ →* (R ⧸ maximalIdeal R ^ c)ˣ :=
  Units.map (Ideal.Quotient.mk (maximalIdeal R ^ c)).toMonoidHom

theorem reduce_eq {x y : Rˣ} {c : ℕ} :
    reduce R c x = reduce R c y ↔ x.val - y.val ∈ maximalIdeal R ^ c :=
  Units.ext_iff.trans Ideal.Quotient.eq

/-- The whole torsion subgroup is removed, including all p-power roots. -/
def denominator (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) : Subgroup Rˣ :=
  CommGroup.torsion Rˣ ⊔ (reduce R c).ker

abbrev Delta (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) := Rˣ ⧸ denominator R c

scoped instance delta_group (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) :
    CommGroup (Delta R c) :=
  inferInstanceAs (CommGroup (Rˣ ⧸ denominator R c))

abbrev project (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) : Rˣ →* Delta R c :=
  QuotientGroup.mk' (denominator R c)

theorem kills {x : Rˣ} (hx : IsOfFinOrder x) (c : ℕ) :
    project R c x = 1 :=
  (QuotientGroup.eq_one_iff x).mpr (show x ∈ denominator R c from
    (le_sup_left : CommGroup.torsion Rˣ ≤ denominator R c) ((CommGroup.mem_torsion _ _).mpr hx))

theorem project_one {x : Rˣ} {c : ℕ} :
    project R c x = 1 ↔ ∃ t : Rˣ, IsOfFinOrder t ∧ x.val - t.val ∈ maximalIdeal R ^ c := by
  rw [project,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,denominator,Subgroup.mem_sup]
  constructor
  · rintro ⟨t,ht,y,hy,rfl⟩
    exact ⟨t,(CommGroup.mem_torsion _ _).mp ht,reduce_eq.mp
      (by rw [map_mul,MonoidHom.mem_ker.mp hy,mul_one])⟩
  rintro ⟨t,ht,he⟩
  refine ⟨t,(CommGroup.mem_torsion _ _).mpr ht,x/t,MonoidHom.mem_ker.mpr ?_,mul_div_cancel _ _⟩
  rw [map_div,reduce_eq.mpr he,div_self']

variable [Finite (ResidueField R)]

theorem finite_delta [IsNoetherianRing R] (c : ℕ) : Finite (Delta R c) := by
  haveI := KernelSize.finite_pow R c
  let f := reduce R c
  have h : f.rangeRestrict.ker ≤ (project R c).ker := by
    intro x hx
    have he : f x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact (QuotientGroup.eq_one_iff _).mpr ((le_sup_right :
      (reduce R c).ker ≤ denominator R c) he)
  let e := MonoidHom.liftOfSurjective (G₃:=Delta R c) f.rangeRestrict
    f.rangeRestrict_surjective
  let b := (⟨project R c,h⟩ : {g : Rˣ →* Delta R c // f.rangeRestrict.ker ≤ g.ker})
  apply Finite.of_surjective (e b)
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (denominator R c) y
  exact ⟨_,DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply b)) x⟩

theorem project_pow [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
    (c : ℕ) (u : Rˣ) : project R c (u^(p^c)) = 1 := by
  let g := Units.map (residue R).toMonoidHom
  obtain ⟨t,ht,he⟩ := tame_unit (R:=R) (unit_number (R:=R) (RingHom.id (ResidueField R)))
    (g u) pow_card_eq_one'
  have h : g t = g u := Units.ext he
  have h₀ : residue R (u/t).val = 1 := by
    change (g (u/t)).val = 1
    rw [map_div,h,div_self',Units.val_one]
  have h₁ : project R c ((u/t)^(p^c)) = 1 := by
    apply project_one.mpr
    refine ⟨1,isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩,?_⟩
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact principal_pow h₀ c
  have h₂ : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.card_pos,ht⟩
  rw [map_pow,map_div,kills h₂,div_one,← map_pow] at h₁
  exact h₁

/-- Before killing roots of unity, the (q−1)-st powers in every finite
reduction are a finite p-group. These tests separate modulo actual torsion. -/
def test (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) :=
  (reduce R c).comp (powMonoidHom (α:=Rˣ) (Nat.card (ResidueField R)ˣ))

omit [Finite (ResidueField R)] in
theorem test_primary [CharP (ResidueField R) p] (c : ℕ) :
    IsPGroup p (test R c).range := by
  intro u
  obtain ⟨x,rfl⟩ := (test R c).rangeRestrict_surjective u
  refine ⟨c,Subtype.ext ?_⟩
  change (reduce R c (x^Nat.card (ResidueField R)ˣ))^(p^c) = 1
  rw [← map_pow,← map_one (reduce R c),reduce_eq,Units.val_pow_eq_pow_val,Units.val_one]
  apply principal_pow
  let g := Units.map (residue R).toMonoidHom
  change (g (x^Nat.card (ResidueField R)ˣ)).val = 1
  rw [map_pow,pow_card_eq_one',Units.val_one]

theorem test_lc [TopologicalSpace R] [T2Space R] [CompactSpace R] [IsTopologicalRing R]
    [IsDomain R] [IsDiscreteValuationRing R] (c : ℕ) :
    IsLocallyConstant (test R c).rangeRestrict := by
  let f : (test R c).range → (R ⧸ maximalIdeal R ^ c) := fun y ↦ y.val.val
  have h : Function.Injective f := fun _ _ he ↦ Subtype.ext (Units.ext he)
  have he : IsLocallyConstant (f ∘ (test R c).rangeRestrict) :=
    (Patch.Coefficients.local_mod (O:=R) c).comp_continuous
      (Units.continuous_val.comp (continuous_id.pow (Nat.card (ResidueField R)ˣ)))
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro y
  convert he {f y} using 1
  ext x
  exact (h.eq_iff).symm

theorem torsion_of_tests [IsNoetherianRing R] {x : Rˣ}
    (hx : ∀ c, (test R c).rangeRestrict x = 1) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card (ResidueField R)ˣ,Nat.card_pos,Units.ext ?_⟩
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing _
    (maximalIdeal.isMaximal R).ne_top]
  apply Ideal.mem_iInf.mpr
  intro c
  apply reduce_eq.mp
  rw [map_one]
  exact congrArg Subtype.val (hx c)

theorem torsion_if_primary [TopologicalSpace R] [T2Space R] [CompactSpace R]
    [IsTopologicalRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharP (ResidueField R) p] (x : Rˣ)
    (hx : ∀ {C : Type u} [CommGroup C] [Finite C], IsPGroup p C →
      ∀ f : Rˣ →* C, IsLocallyConstant f → f x = 1) : IsOfFinOrder x := by
  apply torsion_of_tests
  intro c
  haveI := KernelSize.finite_pow R c
  exact hx (test_primary c) _ (test_lc c)

end UnitLevel
end BUFM.PositiveBG.PlaceRing
end
#print axioms BUFM.PositiveBG.PlaceRing.UnitLevel.project_pow
#print axioms BUFM.PositiveBG.PlaceRing.UnitLevel.torsion_of_tests


end


-- FixedDepthSpectrum
section




/-! # Retaining the given realization when taking the spherical spectrum -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 640000
noncomputable section
namespace BUFM.Control.Cover.AuxiliarySubgroups
open Diagonal Patch.Coefficients Iwahori.Alcove Adeles Panel CompactPoints Common
universe u
variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}
    {X₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
variable {B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω}
variable [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    {G K J₀ : Type u} [Group G] [Field K] [Algebra O K] [CharZero K] [IsAlgClosed K]
    {W : T₀.SmoothPieces K}
    {U : J₀ → Translates M₀}
    {At : J → G → G → Prop}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}

omit [Fintype J] in
theorem Realization.spectrum (F : B.Realization)
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (hu : C₀.Columns U)
    (j₀ : ℂ ≃+* K) (hw : ∀ i, T₀.AutomorphicPart (W.space i))
    (hr : Adeles.Restriction c b) (hb : PanelQuotient.Restricts b)
    (ht : ActsAtGood R₀ b) (h : B.AtOrder U c At) :
    ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (J' : E → Type u)
        (α : I → E → ℕ → K) (Z : FiniteSpectrum F.Y E J' K), Z.Good F.QY R₀ α := by
  haveI := F.ordinaryY.level.finite
  have hs := (h.transfer F).split (hp:=hp) j₀ hr hw hu hb
  obtain ⟨E,f,g,T,_,_,Z,α,_,ha⟩ := hs.finite
  exact ⟨E,f,g,T,α,Z,ha.good ht⟩

end BUFM.Control.Cover.AuxiliarySubgroups
end
#print axioms BUFM.Control.Cover.AuxiliarySubgroups.Realization.spectrum

end


-- ClosedCoefficientGenerators
section




/-! # Closed subalgebras generated by finitely many elements
The generators are adjusted by scalars before evaluating a power series.
All closures use the ambient maximal ideal topology. -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction Series
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {W R : Type u} [CommRing W] [CommRing R] [IsLocalRing R]

theorem closed_le {s t : Set R} (h : s ⊆ closedSubring t) :
    closedSubring s ≤ closedSubring t := by
  letI := (maximalIdeal R).adicTopology
  letI := (maximalIdeal R).nonarchimedean
  exact closure_minimal
    (show (↑(Subring.closure s) : Set R) ⊆ closedSubring t from Subring.closure_le.mpr h)
    (Subring.closure t).isClosed_topologicalClosure

theorem closed_mono {s t : Set R} (h : s ⊆ t) :
    closedSubring s ≤ closedSubring t :=
  closed_le (h.trans (in_closedSubring (s:=t)))

theorem closed_to_range {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [IsHausdorff (maximalIdeal R) R] (f : A →+* R) [IsLocalHom f]
    {s : Set R} (h : s ⊆ f.range) : closedSubring s ≤ f.range := by
  letI := (maximalIdeal A).adicTopology
  letI := (maximalIdeal R).adicTopology
  letI := (maximalIdeal R).nonarchimedean
  haveI : CompactSpace A := compact (A:=A)
  haveI : T2Space R := separated (A:=R)
  have hc : IsClosed (Set.range f) := (isCompact_range (local_map f)).isClosed
  exact closure_minimal (show (↑(Subring.closure s) : Set R) ⊆ f.range from
    Subring.closure_le.mpr h) hc

open MvPowerSeries
variable [IsLocalRing W] [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W]
    [Finite (ResidueField W)] {w : W →+* R} [IsLocalHom w] {ι : Type u} [Fintype ι]

theorem finite_series_image (hw : TameGeometry.OverRing w) (x : ι → R) :
    ∃ f : MvPowerSeries ι W →+* R,
      f.range = closedSubring (Set.range w ∪ Set.range x) := by
  haveI := hw.complete
  haveI := hw.finite
  haveI := Filtration.series_noetherian (A:=W) (σ:=ι)
  haveI := Filtration.series_complete (A:=W) (σ:=ι)
  haveI := Polar.residue_series (Λ:=W) (τ:=ι)
  have lift (i : ι) : ∃ a : W, x i - w a ∈ maximalIdeal R := by
    obtain ⟨a,ha⟩ := hw.onto (residue R (x i))
    exact ⟨a,Ideal.Quotient.eq.mp ha.symm⟩
  choose a ha using lift
  obtain ⟨f,fc,fx⟩ := at_complete (maximalIdeal R) w (fun i ↦ x i - w (a i)) ha
  haveI := toward_finite f
  let T := Set.range w ∪ Set.range x
  refine ⟨f,le_antisymm ?_ (closed_to_range f ?_)⟩
  · rintro _ ⟨y,rfl⟩
    refine series_values _ (closed_at_m T) (g:=f) ?_ ?_ y
    · intro b
      rw [fc]
      exact in_closedSubring (s:=T) (Or.inl ⟨b,rfl⟩)
    · intro i z hz
      rw [fx]
      exact (closedSubring T).mul_mem ((closedSubring T).sub_mem
        (in_closedSubring (s:=T) (Or.inr ⟨i,rfl⟩))
        (in_closedSubring (s:=T) (Or.inl ⟨a i,rfl⟩))) hz
  · rintro _ (⟨b,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨C ι W b,fc b⟩
    exact ⟨X i + C ι W (a i),by rw [map_add,fx,fc,sub_add_cancel]⟩

theorem closed_noetherian (hw : TameGeometry.OverRing w) (x : ι → R) :
    IsNoetherianRing (closedSubring (Set.range w ∪ Set.range x)) := by
  haveI := Filtration.series_noetherian (A:=W) (σ:=ι)
  obtain ⟨f,hf⟩ := finite_series_image hw x
  rw [← hf]
  exact isNoetherianRing_of_surjective _ _ f.rangeRestrict f.rangeRestrict_surjective

end BUFM.PositiveBG.Deformation.Mazur
end

end


-- StabilizeSubrings
section




/-! # Stabilization of finite sets of generators
Only one starting set has to give a Noetherian ring over which the ambient
ring is finite. Larger subrings are submodules over this one ring. -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Module
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {W R : Type u} [CommRing W] [CommRing R]

def underRing (A B : Subring R) (h : A ≤ B) : Submodule A R where
  carrier := B
  zero_mem' := B.zero_mem
  add_mem' hx hy := B.add_mem hx hy
  smul_mem' a _ hx := B.mul_mem (h a.property) hx

variable {ι : Type u}

/-- A directed family of subrings indexed by the finite subsets of T
has a largest member if one initial term gives a finite module over a
Noetherian subring. -/
theorem stabilize (C : Set ι → Subring R) (hm : Monotone C)
    {T : Set ι} {s : Finset ι} (hs : (s : Set ι) ⊆ T)
    (hn : IsNoetherianRing (C s)) (hf : Module.Finite (C s) R) :
    ∃ t : Finset ι, (s : Set ι) ⊆ t ∧ (t : Set ι) ⊆ T ∧
      ∀ x ∈ T, C {x} ≤ C (t : Set ι) := by
  let J := {t : Finset ι // (s : Set ι) ⊆ t ∧ (t : Set ι) ⊆ T}
  let M (j : J) : Submodule (C s) R :=
    underRing (C s) (C j.val) (hm j.property.1)
  have hN : IsNoetherian (C s) R := inferInstance
  have he : (Set.range M).Nonempty := ⟨_,⟨⟨s,Set.Subset.rfl,hs⟩,rfl⟩⟩
  obtain ⟨_,⟨t,rfl⟩,hmax⟩ := set_has_maximal_iff_noetherian.mpr hN (Set.range M) he
  refine ⟨t.val,t.property.1,t.property.2,fun x hx ↦ ?_⟩
  have h₁ : (t.val : Set ι) ⊆ (↑(insert x t.val : Finset ι) : Set ι) :=
    fun _ h ↦ Finset.mem_insert_of_mem h
  have h₂ : (↑(insert x t.val : Finset ι) : Set ι) ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    exact t.property.2 hz
  let j : J := ⟨insert x t.val,t.property.1.trans h₁,h₂⟩
  have ht : M t ≤ M j := fun _ hy ↦ hm h₁ hy
  have hj : M j ≤ M t := by
    by_contra h
    exact hmax _ (Set.mem_range_self j) (lt_of_le_of_ne ht (fun eq ↦ h (le_of_eq eq.symm)))
  have hx' : ({x} : Set ι) ⊆ j.val := Set.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  exact fun _ hz ↦ hj (hm hx' hz)

end BUFM.PositiveBG.Deformation.Mazur
end

end


-- TopExteriorDeterminant
section



/-! # The top exterior line of a based vector space
The determinant evaluates the universal alternating map, including
in characteristic two. The construction is natural for endomorphisms. -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve.Plane
open Matrix Module
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 390000
universe u v w
variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
    {n : ℕ} (b : Basis (Fin n) k M)

theorem alt_ext {N : Type w} [AddCommGroup N] [Module k N]
    (f g : M [⋀^Fin n]→ₗ[k] N) (h : f b = g b) : f = g := by
  refine b.ext_alternating fun j hj ↦ ?_
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
  change f (b ∘ σ) = g (b ∘ σ)
  rw [AlternatingMap.map_perm,AlternatingMap.map_perm,h]

noncomputable def evaluate : (⋀[k]^n M) →ₗ[k] k :=
  exteriorPower.alternatingMapLinearEquiv b.det

theorem evaluate_basis : evaluate b (exteriorPower.ιMulti k n b) = 1 := by
  rw [evaluate,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,b.det_self]

theorem line_ext {N : Type w} [AddCommGroup N] [Module k N]
    (f g : (⋀[k]^n M) →ₗ[k] N)
    (h : f (exteriorPower.ιMulti k n b) = g (exteriorPower.ιMulti k n b)) : f = g := by
  apply exteriorPower.linearMap_ext
  exact alt_ext b _ _ h

theorem expansion (x : ⋀[k]^n M) :
    evaluate b x • exteriorPower.ιMulti k n b = x := by
  let f := (LinearMap.id (R:=k) (M:=k)).smulRight (exteriorPower.ιMulti k n b)
  have he : f.comp (evaluate b) = LinearMap.id := by
    apply line_ext b
    change evaluate b (exteriorPower.ιMulti k n b) • exteriorPower.ιMulti k n b =
      exteriorPower.ιMulti k n b
    rw [evaluate_basis,one_smul]
  exact LinearMap.congr_fun he x

noncomputable def orientation : (⋀[k]^n M) ≃ₗ[k] k :=
  LinearEquiv.ofBijective (evaluate b) (by
    constructor
    · intro x y h
      exact (expansion b x).symm.trans ((congrArg (· • exteriorPower.ιMulti k n b) h).trans
        (expansion b y))
    · intro a
      exact ⟨a • exteriorPower.ιMulti k n b, by
        rw [map_smul,evaluate_basis,smul_eq_mul,mul_one]⟩)

theorem top_action (f : M →ₗ[k] M) (x : ⋀[k]^n M) :
    orientation b (exteriorPower.map n f x) = LinearMap.det f * orientation b x := by
  have he : (evaluate b).comp (exteriorPower.map n f) =
      LinearMap.det f • evaluate b := by
    apply line_ext b
    rw [LinearMap.comp_apply,exteriorPower.map_apply_ιMulti,LinearMap.smul_apply,
      evaluate_basis,smul_eq_mul,mul_one,evaluate,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,b.det_comp,b.det_self,mul_one]
  exact LinearMap.congr_fun he x

end BUFM.Dwork.Binary.Elliptic.Curve.Plane
end

end


-- TransportUniversal
section


/-! # Universal deformations along a topological group isomorphism
The coefficient ring, its maps, and the conjugating matrices are unchanged. -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {H : Type u} [Group H]
  {π : W →+* k} {r₀ : G →* GLn n k} {s₀ : H →* GLn n k}

theorem absolute_of_onto {φ : H →* G} (hs : Function.Surjective φ)
    (hi : Absolute r₀) : Absolute (r₀.comp φ) := by
  intro V hv
  apply hi
  intro g
  obtain ⟨h,rfl⟩ := hs g
  exact hv h

variable [TopologicalSpace G] [TopologicalSpace H]

namespace Lift

/-- Reindex the representation, allowing a specified residual representation
which agrees pointwise with the reindexed one. -/
def transport (X : Lift π r₀) (e : H ≃ₜ* G) (h : ∀ x, r₀ (e x) = s₀ x) :
    Lift π s₀ where
  R := X.R
  base := X.base
  red := X.red
  over := X.over
  triangle := X.triangle
  rep := X.rep.comp e.toMulEquiv.toMonoidHom
  continuous := by
    letI := (maximalIdeal X.R).adicTopology
    exact X.continuous.comp e.continuous
  reduces := by
    apply MonoidHom.ext
    intro x
    exact (DFunLike.congr_fun X.reduces (e x)).trans (h x)

variable {X : Lift π r₀}

theorem Universal.transport (hx : X.Universal) (e : H ≃ₜ* G) (h : ∀ x, r₀ (e x) = s₀ x) :
    (X.transport e h).Universal := by
  intro Y
  have hk (g : G) : s₀ (e.symm g) = r₀ g := by
    rw [← h, e.apply_symm_apply]
  let Y' := Y.transport e.symm hk
  obtain ⟨f,⟨hf,U,hU,he⟩,unique⟩ := hx Y'
  refine ⟨f,⟨hf,U,hU,?_⟩,?_⟩
  · intro x
    let U₀ : GLn n Y.R := U
    let f₀ : X.R →+* Y.R := f
    have hx' : change f₀ X.rep (e x) * U₀ = U₀ * Y.rep (e.symm (e x)) := he (e x)
    rw [e.symm_apply_apply] at hx'
    exact hx'
  · rintro j ⟨hj,V,hV,hj'⟩
    apply unique
    refine ⟨hj,V,hV,?_⟩
    intro g
    have h' : change j X.rep (e (e.symm g)) * V = V * Y.rep (e.symm g) := hj' (e.symm g)
    rw [e.apply_symm_apply] at h'
    exact h'

end Lift

end BUFM.PositiveBG.Deformation.Mazur
end

end


-- PrincipalFinite
section





/-! # Finite generation over a principal completion

The leading ideals are formed after division by each possible power of the
parameter. Once they stabilize, a convergent expansion in the fixed leading
generators works simultaneously for all the remaining ideals.
-/
namespace BUFM.Path.Principal
set_option autoImplicit false
noncomputable section
open Finset
universe u v
variable {R : Type u} [CommRing R] {k : Type v} [CommRing k]

def divide (I : Ideal R) (t : R) (n : ℕ) : Ideal R where
  carrier := {x | t^n * x ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change t^n * (x+y) ∈ I
    rw [mul_add]
    exact I.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change t^n * (a*x) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left _ hx

lemma divide_le (I : Ideal R) (t : R) : Monotone (divide I t) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change t^(n+1) * x ∈ I
  rw [pow_succ', mul_assoc]
  exact I.mul_mem_left _ hx

lemma shift (I : Ideal R) (t : R) (n : ℕ) (x : R) :
    t * x ∈ divide I t n ↔ x ∈ divide I t (n+1) := by
  change t^n * (t*x) ∈ I ↔ t^(n+1)*x ∈ I
  rw [pow_succ, mul_assoc]

variable [IsNoetherianRing k] (f : R →+* k) (hf : Function.Surjective f)
    (t : R) (ht : ∀ x, f x = 0 ↔ t ∣ x)

include hf ht in
theorem lifts (J : Ideal R) :
    ∃ (d : ℕ) (g : Fin d → R), (∀ i, g i ∈ J) ∧
    ∀ x, f x ∈ J.map f → ∃ (a : Fin d → R) (y : R),
      x = ∑ i, a i * g i + t*y := by
  obtain ⟨d,u,hu⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (J.map f))
  have hh (i : Fin d) : ∃ x ∈ J, f x = u i :=
    (Ideal.mem_map_iff_of_surjective f hf).mp (by
      rw [← hu]
      exact Submodule.subset_span (Set.mem_range_self i))
  choose g hg he using hh
  refine ⟨d,g,hg,?_⟩
  intro x hx
  have hv : Ideal.span (Set.range u) = J.map f := hu
  rw [← hv] at hx
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  choose a ha using fun i ↦ hf (b i)
  obtain ⟨y,hy⟩ := (ht (x - ∑ i, a i * g i)).mp (by
    simp only [map_sub, map_sum, map_mul, ha, he, hb, sub_self])
  exact ⟨a,y,by rw [← hy, add_sub_cancel]⟩

/-- A vanishing criterion and a summation criterion, both in recurrence form. -/
structure Complete (t : R) : Prop where
  sep : ∀ d : ℕ → R, (∀ n, d n = t*d (n+1)) → d 0 = 0
  sum : ∀ a : ℕ → R, ∃ b : ℕ → R, ∀ n, b n = a n + t*b (n+1)

theorem expand {t : R} (H : Complete t) (S : Set R) {d : ℕ} (g : Fin d → R)
    (step : ∀ x : S, ∃ (a : Fin d → R) (y : S), x.val = ∑ i, a i * g i + t*y.val) :
    S ⊆ Ideal.span (Set.range g) := by
  choose a y he using step
  intro x hx
  let z : ℕ → S := fun n ↦ y^[n] ⟨x,hx⟩
  choose b hb using fun i ↦ H.sum (fun n ↦ a (z n) i)
  let err := fun n ↦ (z n).val - ∑ i, b i n * g i
  have hstep (n : ℕ) : err n = t * err (n+1) := by
    have hz : y (z n) = z (n+1) := (Function.iterate_succ_apply' y n _).symm
    have eq : ∑ i, b i n * g i = (∑ i, a (z n) i * g i) + t * ∑ i, b i (n+1) * g i := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hb i n,add_mul,mul_assoc]
    unfold err
    rw [eq,he (z n),hz]
    ring
  have h0 : x - ∑ i, b i 0 * g i = 0 := H.sep err hstep
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i ↦ b i 0,(sub_eq_zero.mp h0).symm⟩

lemma range_le {d : ℕ} {g : Fin d → R} {J : Ideal R} (hg : ∀ i, g i ∈ J) :
    Ideal.span (Set.range g) ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hg i

include hf ht in
theorem previous (I : Ideal R) (n : ℕ) (h : (divide I t (n+1)).FG) :
    (divide I t n).FG := by
  obtain ⟨d,g,hg,hl⟩ := lifts f hf t ht (divide I t n)
  let F := LinearMap.mul R R t
  have he : divide I t n =
      Ideal.span (Set.range g) ⊔ Submodule.map F (divide I t (n+1)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a,y,hy⟩ := hl x (Ideal.mem_map_of_mem f hx)
      apply Submodule.mem_sup.mpr
      have ha : (∑ i, a i * g i) ∈ Ideal.span (Set.range g) :=
        Ideal.mem_span_range_iff_exists_fun.mpr ⟨a,rfl⟩
      have ht' : t*y ∈ divide I t n := by
        rw [hy] at hx
        simpa using (divide I t n).sub_mem hx (range_le hg ha)
      exact ⟨_,ha,_,Submodule.mem_map.mpr ⟨y,(shift I t n y).mp ht',rfl⟩,hy.symm⟩
    refine sup_le (range_le hg) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact (shift I t n y).mpr hy
  rw [he]
  exact (Submodule.fg_iff_exists_fin_generating_family.mpr ⟨d,g,rfl⟩).sup (Submodule.FG.map F h)

include hf ht in
theorem noetherian (H : Complete t) : IsNoetherianRing R := by
  apply (isNoetherianRing_iff_ideal_fg R).mpr
  intro I
  let B : ℕ →o Ideal k := ⟨fun n ↦ (divide I t n).map f,fun _ _ h ↦
    Ideal.map_mono (divide_le I t h)⟩
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian k k from inferInstance) B
  obtain ⟨d,g,hg,hl⟩ := lifts f hf t ht (divide I t m)
  let S : Set R := {x | ∃ n, m ≤ n ∧ x ∈ divide I t n}
  have gen : S ⊆ Ideal.span (Set.range g) := by
    apply expand H S g
    rintro ⟨x,n,hn,hx⟩
    have hm' : f x ∈ B m := by
      rw [hm n hn]
      exact Ideal.mem_map_of_mem f hx
    obtain ⟨a,y,hy⟩ := hl x hm'
    have hs : (∑ i, a i * g i) ∈ divide I t n := divide_le I t hn
      (range_le hg (Ideal.mem_span_range_iff_exists_fun.mpr ⟨a,rfl⟩))
    have ht' : t*y ∈ divide I t n := by
      rw [hy] at hx
      simpa using (divide I t n).sub_mem hx hs
    exact ⟨a,⟨y,n+1,Nat.le_succ_of_le hn,(shift I t n y).mp ht'⟩,hy⟩
  have he : Ideal.span (Set.range g) = divide I t m :=
    le_antisymm (range_le hg) (fun _ hx ↦ gen ⟨m,le_rfl,hx⟩)
  have base : (divide I t m).FG :=
    Submodule.fg_iff_exists_fin_generating_family.mpr ⟨d,g,he⟩
  have hz := Nat.decreasingInduction (n:=m) (motive:=fun i _ ↦ (divide I t i).FG)
    (fun n _ h ↦ previous f hf t ht I n h) base (Nat.zero_le m)
  have h₀ : divide I t 0 = I := by
    ext x
    change t^0 * x ∈ I ↔ _
    rw [pow_zero,one_mul]
  rwa [h₀] at hz

end
end BUFM.Path.Principal


end


-- DiskFinite
section


/-! # The restricted series ring over a Noetherian domain

For the inverse limit of the polynomial rings modulo powers of π,
the projection in degree one is surjective. We construct convergent
expansions directly at every level and apply the principal-ideal criterion.
-/
namespace BUFM.Path
set_option autoImplicit false
noncomputable section
open Polynomial Finset
universe u v
variable {D : Type u} [CommRing D] {π : D}

def polynomial (π : D) (x : D[X]) : Disk π :=
  ⟨fun n ↦ pol π n x,fun h ↦ drop_pol h x⟩

theorem level_surjective (π : D) (n : ℕ) : Function.Surjective (level π n) := by
  intro y
  obtain ⟨x,rfl⟩ := pol_surj π n y
  exact ⟨polynomial π x,rfl⟩

section
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

def partialSum (t : R) (a : ℕ → R) (n m : ℕ) : R :=
  ∑ i ∈ range m, t^i * a (n+i)

theorem partialSum_stable (f : R →+* S) (t : R) (a : ℕ → R) (n : ℕ)
    {m k : ℕ} (h : f t ^ m = 0) (hm : m ≤ k) :
    f (partialSum t a n k) = f (partialSum t a n m) := by
  induction k, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hz : f t ^ k = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add,h,zero_mul]
    unfold partialSum at *
    rw [sum_range_succ,map_add,map_mul,map_pow,hz,zero_mul,add_zero,ih]

theorem partialSum_succ (t : R) (a : ℕ → R) (n m : ℕ) :
    partialSum t a n (m+1) = a n + t * partialSum t a (n+1) m := by
  unfold partialSum
  rw [sum_range_succ',Finset.mul_sum,pow_zero,one_mul,add_zero,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc,show n+(i+1) = n+1+i by omega]
end

variable [IsDomain D]

theorem level_zero_power (hp : π ≠ 0) (n : ℕ) :
    (level π n (scalar π π))^n = 0 := by
  rw [← map_pow]
  exact (level_kernel hp _ _).mpr dvd_rfl

theorem disk_complete (hp : π ≠ 0) : Principal.Complete (scalar π π) where
  sep := by
    intro d hd
    have eq : ∀ m, d 0 = scalar π π ^ m * d m := by
      intro m
      induction m with
      | zero => rw [pow_zero,one_mul]
      | succ m ih => rw [ih,hd m,pow_succ,mul_assoc]
    apply Path.ext
    intro m
    rw [map_zero]
    exact (level_kernel hp _ m).mpr ⟨d m,eq m⟩
  sum := by
    intro a
    let t := scalar π π
    let b : ℕ → Disk π := fun n ↦
      ⟨fun m ↦ level π m (partialSum t a n m), by
        intro m k h
        rw [lower]
        exact partialSum_stable _ t a n (level_zero_power hp m) h⟩
    refine ⟨b,fun n ↦ ?_⟩
    apply Path.ext
    intro m
    rw [map_add,map_mul]
    change level π m (partialSum t a n m) = level π m (a n) +
        level π m t * level π m (partialSum t a (n+1) m)
    rw [← partialSum_stable _ t a n (level_zero_power hp m) (Nat.le_succ m),
      partialSum_succ,map_add,map_mul]

theorem disk_noetherian [IsNoetherianRing D] (hp : π ≠ 0) :
    IsNoetherianRing (Disk π) :=
  letI : IsNoetherianRing (Poly π 1) := isNoetherianRing_of_surjective D[X] _ _ (pol_surj π 1)
  Principal.noetherian (level π 1) (level_surjective π 1) (scalar π π)
    (fun x ↦ by simpa only [pow_one] using level_kernel hp x 1) (disk_complete hp)

end
end BUFM.Path


end


-- RingWords
section



/-! # Equations and descent over a possibly nonlocal coefficient ring -/
noncomputable section
namespace BUFM.Polar
open CompactSupport Dual Matrix Pattern IsLocalRing Marked Patch
universe u
variable {ι Z ξ U : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {R S : Type u} [CommRing R] [CommRing S]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ}
open Polynomial
variable {T J : Type u} {L : T → Type u} {μ : Z →* Sˣ}
variable [IsNoetherianRing R] [IsNoetherianRing S]

namespace Raw
variable [IsLocalRing R] {z : Position ξ ι T J → R} (A : Raw w d ν z)
    (q : R →+* S) (hq : ∀ a, q (ν a).val = (μ a).val)
variable (H : Subgroup U) (m : Words U L J) (a : T) (X₀ : LocalValues L d ν)

structure OverRing (A : Raw w d ν z) (q : R →+* S) (hq : ∀ a, q (ν a).val = (μ a).val)
    (H : Subgroup U) (m : Words U L J) (a : T) (X₀ : LocalValues L d ν) : Prop where
  tag : ∀ i, (A.frames q hq i).tag = 1
  at_old : ∀ i x, A.repr q hq (m.localWord i x) =
    A.frames q hq i * changeValues q hq X₀ i x * (A.frames q hq i)⁻¹
  at_aux : ∀ j, MarkedAt (A.repr q hq (m.frob j)) (A.repr q hq (m.inertia j)) (A.marks q j)
  kernel : H ≤ (A.repr q hq).ker
  anchor : A.frames q hq a = 1
  coordinates : ∀ s, q (z s) = record w (A.repr q hq) (A.frames q hq) (A.marks q) s

theorem equations_of_ideal (ht : A.Tags H m X₀)
    (hi : A.ideal H m a X₀ ≤ RingHom.ker q) :
    A.OverRing q hq H m a X₀ := by
  obtain ⟨hz,he⟩ := (A.kill_ideal q H m a X₀).mp hi
  refine ⟨A.tag,fun i x ↦ ?_,fun j ↦ ?_,?_,?_,fun s ↦
    (hz s).trans (record_map w A.t A.Y A.f q hq s).symm⟩
  · change Point.map d q hq _ = Point.map d q hq _ * Point.map d q hq _ *
      (Point.map d q hq _)⁻¹
    rw [← map_inv,← map_mul,← map_mul]
    apply Point.ext _ (Units.ext (he _ _ (.prescribed i x)))
    simp only [Point.map_tag,Point.tag_mul,Point.tag_inv,A.tag,one_mul,inv_one,mul_one]
    exact ht.prescribed i x
  · refine ⟨ht.frob j,ht.inertia j,?_,A.mark_degree q j⟩
    have e := he _ _ (.marked j)
    rw [map_add,map_one,map_eval] at e
    exact e
  · intro g hg
    have e := he _ _ (.kill g hg)
    rw [map_one] at e
    exact Point.ext (ht.kill g hg) (Units.ext e)
  · have e := he _ _ .anchor
    rw [map_one] at e
    exact Point.ext (A.tag a) (Units.ext e)

variable {A q H m a X₀ hq}
variable [H.Normal]

theorem OverRing.descends (h : A.OverRing q hq H m a X₀) :
    ∃ ρ : U ⧸ H →* Point d μ,
      (∀ x : U, ρ (QuotientGroup.mk' H x) = A.repr q hq x) ∧
      (∀ i x, ρ (QuotientGroup.mk' H (m.localWord i x)) =
        A.frames q hq i * changeValues q hq X₀ i x * (A.frames q hq i)⁻¹) ∧
      ∀ j, MarkedAt (ρ (QuotientGroup.mk' H (m.frob j)))
        (ρ (QuotientGroup.mk' H (m.inertia j))) (A.marks q j) :=
  ⟨QuotientGroup.lift H (A.repr q hq) h.kernel,fun _ ↦ rfl,h.at_old,h.at_aux⟩
end Raw

variable [IsLocalRing R]

theorem AdicPoints.reduce {t : U →* Point d ν} (ht : AdicPoints t)
    (q : R →+* S) (hq : ∀ z, q (ν z).val = (μ z).val)
    (k : ℕ) (hk : maximalIdeal R ^ k ≤ RingHom.ker q) :
    IsLocallyConstant ((Point.map d q hq).comp t) := by
  let u := Ideal.Quotient.lift _ q (fun x hx ↦ hk hx)
  have hu (z : Z) : u ((low (maximalIdeal R) ν k) z).val = (μ z).val := by
    exact (Ideal.Quotient.lift_mk _ q (fun x hx ↦ hk hx)).trans (hq z)
  have he : (Point.map d q hq).comp t = (Point.map d u hu).comp
      ((descend (maximalIdeal R) d ν k).comp t) := by
    refine MonoidHom.ext fun g ↦ Point.ext rfl (Units.ext (Matrix.ext fun i j ↦ ?_))
    exact (Ideal.Quotient.lift_mk _ (a := (t g).mat.val i j) q (fun x hx ↦ hk hx)).symm
  rw [he]
  exact (ht k).comp (Point.map d u hu)

theorem quotient_lc (H : Subgroup U) [H.Normal] {β : Type*} {f : U ⧸ H → β}
    (hf : IsLocallyConstant (fun x : U ↦ f (QuotientGroup.mk' H x))) :
    IsLocallyConstant f :=
  fun s ↦ (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.mp (hf s)

end BUFM.Polar

end
end


-- DiskContinuity
section



/-! # Continuity over a restricted series ring

The residue at each power of the parameter is polynomial-valued. Local
constancy is checked on the quotient group and includes the group tag.
-/
noncomputable section
namespace BUFM.Polar
set_option autoImplicit false
open Matrix Pattern IsLocalRing Path
universe u
variable {R D : Type u} [CommRing R] [IsLocalRing R] [CommRing D] [IsDomain D]
    {π : D} {s : R →+* D} {g : R →+* Disk π} {r : ℕ}

theorem path_power [IsLocalRing D] (hp : π ≠ 0) (hm : maximalIdeal D = Path.ideal π)
    (hs : Ideal.map s (maximalIdeal R) ≤ maximalIdeal D)
    (hr : 0 < r) (hg : ∀ x, Path.scalar π π ^ r ∣ g x - Path.scalar π (s x)) (n : ℕ) :
    maximalIdeal R ^ n ≤ RingHom.ker ((level π n).comp g) := by
  have hi : Ideal.map g (maximalIdeal R) ≤ Ideal.span {Path.scalar π π} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have he : π ∣ s x := by
      rw [hm] at hs
      exact Ideal.mem_span_singleton.mp (hs (Ideal.mem_map_of_mem s hx))
    apply Ideal.mem_span_singleton.mpr
    have h₁ : Path.scalar π π ∣ g x - Path.scalar π (s x) :=
      (dvd_pow_self _ hr.ne').trans (hg x)
    simpa only [sub_add_cancel] using dvd_add h₁ (map_dvd (Path.scalar π) he)
  intro x hx
  have h' := Ideal.mem_map_of_mem g hx
  rw [Ideal.map_pow] at h'
  have he := Ideal.pow_right_mono hi n h'
  rw [Ideal.span_singleton_pow] at he
  exact (level_kernel hp _ _).mpr (Ideal.mem_span_singleton.mp he)

variable {ι Z U : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ}
    {μ : Z →* (Disk π)ˣ} [IsNoetherianRing (Disk π)] [IsNoetherianRing R]

def DiskContinuous (ρ : U →* Point d μ) : Prop :=
  ∀ n, IsLocallyConstant (fun x : U ↦ ((ρ x).tag,(level π n).mapMatrix (ρ x).mat.val))

omit [IsDomain D] in
theorem disk_continuous [IsNoetherianRing D] {t : U →* Point d ν}
    (ht : AdicPoints t) (hg : ∀ z, g (ν z).val = (μ z).val)
    (hk : ∀ n, maximalIdeal R ^ n ≤ RingHom.ker ((level π n).comp g))
    (H : Subgroup U) [H.Normal] (ρ : U ⧸ H →* Point d μ)
    (hρ : ∀ x : U, ρ (QuotientGroup.mk' H x) = Point.map d g hg (t x)) :
    DiskContinuous ρ := by
  intro n
  letI : IsNoetherianRing (Poly π n) :=
    isNoetherianRing_of_surjective _ _ _ (pol_surj π n)
  let κ := induced (level π n) μ
  have hp (z) : (level π n).comp g (ν z).val = (κ z).val :=
    congrArg (level π n) (hg z)
  have lc := ht.reduce ((level π n).comp g) hp n (hk n)
  apply quotient_lc H
  simp only [hρ]
  exact lc.comp (fun a : Point d κ ↦ (a.tag,a.mat.val))

end BUFM.Polar



end
end


-- DiskRealization
section




/-! # Prescribed local values and their global realization on a disk

The local values are determined entry by entry by the base map. The
congruences are on all words, all frames, and all polynomial coefficients.
-/
noncomputable section
namespace BUFM.Polar
set_option autoImplicit false
open Matrix Polynomial Pattern IsLocalRing Path
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {P : ι → ι → Prop} {d : Symmetry P Z}
    {L : T → Type u} {w : ξ → U} {m : Words U L J}
    {R Λ D : Type u} [CommRing R] [CommRing Λ] [CommRing D]
    [IsLocalRing R] [IsNoetherianRing R] {ν : Z →* Λˣ} {l : Λ →+* R}
    {π : D} [IsNoetherianRing (Disk π)]
    {X₀ : LocalValues L d (induced l ν)} {z : Position ξ ι T J → R}
    {s : R →+* D} {b : Λ →+* Disk π}

structure LocalOver (l : Λ →+* R) (X₀ : LocalValues L d (induced l ν))
    (b : Λ →+* Disk π) (X : LocalValues L d (induced b ν)) : Prop where
  tag : ∀ i x, (X i x).tag = (X₀ i x).tag
  entry : ∀ i x j k y, l y = (X₀ i x).mat.val j k → (X i x).mat.val j k = b y

theorem LocalOver.unique (h : Raw.Relative l X₀) {X X' : LocalValues L d (induced b ν)}
    (hx : LocalOver l X₀ b X) (hx' : LocalOver l X₀ b X') : X = X' := by
  funext i x
  apply Point.ext ((hx.tag i x).trans (hx'.tag i x).symm)
  apply Units.ext
  apply Matrix.ext
  intro j k
  obtain ⟨y,hy⟩ := h.prescribed i x j k
  exact (hx.entry i x j k y hy).trans (hx'.entry i x j k y hy).symm

variable [IsAdicComplete (Path.ideal π) D]

def Follows (π : D) [IsAdicComplete (Path.ideal π) D] (r : ℕ)
    (x : Disk π) (y : D) : Prop :=
  evaluate π 0 x = y ∧ Path.scalar π π ^ r ∣ x - Path.scalar π y

namespace Raw

variable {H : Subgroup U} [H.Normal] {a : T}

structure Realizes (A : Raw w d (induced l ν) z) (H : Subgroup U) [H.Normal]
    (m : Words U L J) (a : T) (X₀ : LocalValues L d (induced l ν))
    (s : R →+* D) (b : Λ →+* Disk π) (r : ℕ)
    (ρ : U ⧸ H →* Point d (induced b ν)) (Y : T → Point d (induced b ν))
    (f : J → (Disk π)[X]) : Prop where
  continuous : DiskContinuous ρ
  tag : ∀ x, (ρ (QuotientGroup.mk' H x)).tag = (A.t x).tag
  anchored : Y a = 1
  frames : ∀ i, (Y i).tag = 1
  prescribed : ∃! X, LocalOver l X₀ b X
  at_old : ∀ X, LocalOver l X₀ b X → ∀ i x,
    ρ (QuotientGroup.mk' H (m.localWord i x)) = Y i * X i x * (Y i)⁻¹
  at_aux : ∀ j, MarkedAt (ρ (QuotientGroup.mk' H (m.frob j)))
    (ρ (QuotientGroup.mk' H (m.inertia j))) (f j)
  small : ∀ j k, Path.scalar π π ∣ (f j).coeff k
  words : ∀ x i j, Follows π r ((ρ (QuotientGroup.mk' H x)).mat.val i j) (s ((A.t x).mat.val i j))
  frame_values : ∀ t i j, Follows π r ((Y t).mat.val i j) (s ((A.Y t).mat.val i j))
  mark_values : ∀ j k, Follows π r ((f j).coeff k) (s ((A.f j).coeff k))

variable [IsDomain D] [IsNoetherianRing D]

theorem realize_disk (A : Raw w d (induced l ν) z) (ht : A.Tags H m X₀)
    (hl : Relative l X₀) (hp : π ≠ 0)
    {g : R →+* Disk π} (hi : A.ideal H m a X₀ ≤ RingHom.ker g)
    (hg : ∀ y, g (l y) = b y) (hk : ∀ n, maximalIdeal R ^ n ≤ RingHom.ker ((level π n).comp g))
    {r : ℕ} (hfollow : ∀ x, Follows π r (g x) (s x)) :
    ∃ ρ Y f, A.Realizes H m a X₀ s b r ρ Y f ∧
      ∀ x, (ρ (QuotientGroup.mk' H x)).mat.val = g.mapMatrix (A.t x).mat.val := by
  have hm (z) : g ((induced l ν) z).val = ((induced b ν) z).val := hg (ν z).val
  have V := A.equations_of_ideal g hm H m a X₀ ht hi
  obtain ⟨ρ,hρ,ho,ha⟩ := V.descends
  let X := changeValues g hm X₀
  have hx : LocalOver l X₀ b X := by
    refine ⟨fun _ _ ↦ rfl,fun i x j k y hy ↦ ?_⟩
    change g ((X₀ i x).mat.val j k) = b y
    rw [← hy,hg]
  refine ⟨ρ,A.frames g hm,A.marks g,⟨disk_continuous A.adic hm hk H ρ hρ,?_,V.anchor,V.tag,
    ⟨X,hx,fun _ h ↦ h.unique hl hx⟩,?_,ha,?_,?_,?_,?_⟩,?_⟩
  · intro x
    rw [hρ]
    rfl
  · intro X' hx'
    rw [hx'.unique hl hx]
    exact ho
  · intro j k
    rw [marks,coeff_map]
    have hu : (A.f j).coeff k ∈ maximalIdeal R ^ 1 := by
      rw [pow_one]
      exact A.small j k
    simpa only [pow_one] using (level_kernel hp _ 1).mp (hk 1 hu)
  · intro x i j
    rw [hρ]
    exact hfollow _
  · exact fun _ _ _ ↦ hfollow _
  · intro j k
    rw [marks,coeff_map]
    exact hfollow _
  · intro x
    rw [hρ]
    rfl

end Raw
end BUFM.Polar


end
end


-- DiskSpan
section



/-! # The same basis on the entire open where the parameter is invertible -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern Dual IsLocalRing
set_option autoImplicit false
universe u
variable {ι Z ξ U : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing S]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ}
    [Fintype (Cells P)] {T J : Type u} {μ : Z →* Sˣ} {z : Position ξ ι T J → R}
    {H N : Subgroup U} [N.Normal] {ys : Cells P → U}

def imagesOver {B : Type u} [CommRing B] (ρ : U ⧸ N →* Point d μ) (H : Subgroup U)
    (f : S →+* B) : Submodule B (Mat ι B) :=
  Submodule.span B (Set.range fun g : H.map (QuotientGroup.mk' N) ↦
    f.mapMatrix (ρ g.val).mat.val)

namespace Raw
variable (A : Raw w d ν z) (q : R →+* S) (hq : ∀ a, q (ν a).val = (μ a).val)
    (ρ : U ⧸ N →* Point d μ)

theorem spans_after_inversion (hρ : ∀ x : U, ρ (QuotientGroup.mk' N x) = A.repr q hq x)
    (ht : ∀ x ∈ H, (A.t x).tag = 1) (hy : ∀ i, ys i ∈ H)
    {t b : S} {a : ℕ} (hb : IsUnit b) (he : q (A.basisElement ys) = t^a * b)
    {B : Type u} [CommRing B] (f : S →+* B) (hf : IsUnit (f t)) :
    imagesOver ρ H f = supported P B := by
  let G := H.map (QuotientGroup.mk' N)
  let r := fun x : G ↦ f.mapMatrix (ρ x.val).mat.val
  have hzero (x : G) : On P (r x) := by
    have htag : (ρ x.val).tag = 1 := by
      obtain ⟨u,hu,hm⟩ := x.property
      rw [← hm,hρ]
      exact ht u hu
    intro i j hij
    exact (congrArg f (support_at ρ htag i j hij)).trans (map_zero f)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hzero x
  have ha : Denominator P r (f (q (A.basisElement ys))) := by
    apply basis_transfer (f.comp q) (fun i ↦ (A.t (ys i)).mat.val) r hzero
    intro i
    refine ⟨⟨QuotientGroup.mk' N (ys i),Subgroup.mem_map_of_mem _ (hy i)⟩,?_⟩
    change _ = f.mapMatrix (ρ (QuotientGroup.mk' N (ys i))).mat.val
    rw [hρ]
    rfl
  have hu : IsUnit (f (q (A.basisElement ys))) := by
    rw [he,map_mul,map_pow]
    exact (hf.pow a).mul (hb.map f)
  intro X hX
  have h := (imagesOver ρ H f).smul_mem (↑(hu.unit⁻¹) : B) (ha X hX)
  rw [smul_smul,show (↑(hu.unit⁻¹) : B) * f (q (A.basisElement ys)) = 1 from
    hu.unit.inv_val,one_smul] at h
  exact h

end Raw

theorem outside_prime {t b : S} {a : ℕ} (hb : IsUnit b)
    (Q : Ideal S) [hQ : Q.IsPrime] (ht : t ∉ Q) : t^a * b ∉ Q := by
  intro h
  rcases hQ.mem_or_mem h with h|h
  · exact ht (hQ.mem_of_pow_mem a h)
  · exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h hb)

end BUFM.Polar

end
end


-- DiskLift
section




/-! # The global path with fixed origin, including its actual group and frames

The arithmetic inputs are the tower, its residual origin and the orbit
configuration. Normality of the limiting subgroup follows from the finite
level kernels. The statement uses the three inequalities of Lemma 8.3.
-/
noncomputable section
set_option autoImplicit false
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

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open Characters CompactSupport
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {k : ℕ}
    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ)
    (B₀ : Configuration F A.raw A.old root e)
    {E : Type u} [Field E]
    [Finite (ResidueField Λ)]

open Path IsDiscreteValuationRing
variable {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Finite (ResidueField D)] [CharP (ResidueField D) p] {π : D}
    [IsAdicComplete (Path.ideal π) D]
    {s : MvPowerSeries (Position ξ ι T J) Λ →+* D}

local notation "x₀" => A.raw.basisElement ys

include D₀ in
omit [Fintype (Cells P)] [Finite Z] [Fintype ξ] [IsAlgClosed C] [CharZero C] [Finite (ResidueField Λ)] in
theorem normal_limit : (limit K).Normal := by
  haveI : ∀ n, (K n).Normal := fun n ↦ by
    rw [← (D₀.levels n).kernel]
    infer_instance
  infer_instance

structure Lifted (A : Presentation w d ν K m a) [(limit K).Normal]
    [IsNoetherianRing (Disk π)] {Δ : Type u} [Group Δ] (q : U →* Δ)
    (ys : Cells P → U) (s : SeriesRing →+* D) (b : Λ →+* Disk π)
    (a₀ r : ℕ) (g : SeriesRing →+* Disk π) : Prop where
  ideal : A.ideal ≤ RingHom.ker g
  base : ∀ y, g (baseMap y) = b y
  close : ∀ x, Follows π r (g x) (s x)
  continuous : ∀ n, maximalIdeal _ ^ n ≤ RingHom.ker ((level π n).comp g)
  leading : ∃ t, IsUnit t ∧ g (A.raw.basisElement ys) = Path.scalar π π ^ a₀ * t
  prime : (RingHom.ker g).IsPrime
  specializes : ∀ x, RingHom.ker g ≤ RingHom.ker ((evaluate π x).comp g)
  open_set : ∀ Q : Ideal (Disk π), Q.IsPrime → Path.scalar π π ∉ Q →
    A.SpansAt q (Q.comap g)
  family : ∃ ρ Y f, A.raw.Realizes (limit K) m a A.old s b r ρ Y f ∧
    (∀ x, (ρ (QuotientGroup.mk' (limit K) x)).mat.val = g.mapMatrix (A.raw.t x).mat.val) ∧
    ∀ (B : Type u) [CommRing B] (φ : Disk π →+* B), IsUnit (φ (Path.scalar π π)) →
      imagesOver ρ q.ker φ = supported P B

include D₀ Y hd B₀ in
theorem precise_path (hp : Irreducible π) (hy : ∀ i, F.q (v (ys i)) = 1)
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal D)
    (ht : A.ideal ≤ RingHom.ker s)
    {a₀ : ℕ} {j : Dˣ} (hv : s x₀ = j.val * π^a₀)
    {r n₀ : ℕ} (hl' : a₀*4 < r) (hn : r+a₀*4 ≤ n₀)
    (b : Λ →+* Disk π) (hb : ∀ y, Follows π n₀ (b y) (s (baseMap y))) :
    letI := normal_limit D₀
    letI := disk_noetherian hp.ne_zero
    ∃ g, A.Lifted (F.q.comp v) ys s b a₀ r g := by
  letI := normal_limit D₀
  letI := disk_noetherian hp.ne_zero
  haveI := residue_series (τ := Vars) (Λ := Λ)
  have co := D₀.cofinal Y A.dense hd hy (sharp := true) (fun _ ↦ ⟨B₀⟩)
  have hr : a₀ < r := by omega
  have hdv := pow_dvd_pow (Path.scalar π π) hn
  obtain ⟨g,hi,hg,he,hr',hu,hprime,hsp⟩ :=
    path_at co hd rfl hp hs ht hv hl' b (fun y ↦ (hb y).1) (fun y ↦ hdv.trans (hb y).2)
  have hi' : A.ideal ≤ RingHom.ker g := fun x hx ↦ hi ⟨x,hx⟩
  have hcl : ∀ x, Follows π r (g x) (s x) := fun x ↦ ⟨he x,hr' x⟩
  have hk := path_power hp.ne_zero hp.maximalIdeal_eq hs (by omega : 0 < r) hr'
  obtain ⟨t,ht',hdet⟩ := hu x₀ a₀ j.val hr j.isUnit (hv.trans (mul_comm _ _))
  refine ⟨g,hi',hg,hcl,hk,⟨t,ht',hdet⟩,hprime,hsp,?_,?_⟩
  · intro Q hQ hπ
    refine ⟨ys,hy,?_⟩
    change g x₀ ∉ Q
    rw [hdet]
    exact outside_prime (a := a₀) ht' Q hπ
  obtain ⟨ρ,W,f,hW,hM⟩ := A.raw.realize_disk A.tags A.relative hp.ne_zero hi' hg hk hcl
  refine ⟨ρ,W,f,hW,hM,?_⟩
  have hm (z) : g ((induced baseMap ν) z).val = ((induced b ν) z).val := hg (ν z).val
  have hρ (x : U) : ρ (QuotientGroup.mk' (limit K) x) = A.raw.repr g hm x :=
    Point.ext (hW.tag x) (Units.ext (hM x))
  have htag (x : U) (hx : x ∈ (F.q.comp v).ker) : (A.raw.t x).tag = 1 := by
    have ht₁ : (A.raw.t x).tag = (Y.bar (v x)).tag := congrArg Point.tag (Y.match_orig x)
    rw [ht₁,Y.tags,show F.q (v x) = 1 from hx,map_one]
  exact fun _ _ φ hφ ↦ A.raw.spans_after_inversion g hm ρ hρ htag hy ht' hdet φ hφ

include D₀ Y hd B₀ in
theorem global_path (hp : Irreducible π) (hy : ∀ i, F.q (v (ys i)) = 1)
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal D)
    (ht : A.ideal ≤ RingHom.ker s)
    {a₀ : ℕ} {j : Dˣ} (hv : s x₀ = j.val * π^a₀)
    {cost l n₀ : ℕ} (hc : 4*a₀ ≤ cost)
    (hl : 2*cost < l) (hn : l+cost ≤ n₀) (hr : a₀ < n₀-cost)
    (b : Λ →+* Disk π) (hb : ∀ y, Follows π n₀ (b y) (s (baseMap y))) :
    letI := normal_limit D₀
    letI := disk_noetherian hp.ne_zero
    ∃ g, A.Lifted (F.q.comp v) ys s b a₀ (n₀-cost) g := by
  exact precise_path D₀ Y hd B₀ hp hy hs ht hv
    (show a₀*4 < n₀-cost by omega) (show n₀-cost+a₀*4 ≤ n₀ by omega) b hb

end Presentation
end BUFM.Polar

end
end


-- ConsecutiveDisks
section



/-! # Two consecutive global disks with the entire intermediate point fixed -/
noncomputable section
set_option autoImplicit false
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

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open Characters CompactSupport
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {k : ℕ}
    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ)
    (B₀ : Configuration F A.raw A.old root e)
    {E : Type u} [Field E]
    [Finite (ResidueField Λ)]

open Path IsDiscreteValuationRing
variable {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Finite (ResidueField D)] [CharP (ResidueField D) p] {π : D}
    [IsAdicComplete (Path.ideal π) D]
    {s : MvPowerSeries (Position ξ ι T J) Λ →+* D}

local notation "x₀" => A.raw.basisElement ys

open Incidence
variable {X : Type u} [TopologicalSpace X] {x : X}
    (N : Neighborhood x A.ideal) (hp : Irreducible π)
    (hn : ∀ Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ), ∀ [_h : Q.IsPrime], A.ideal ≤ Q →
      A.raw.basisElement ys ∉ Q → IsDomain (Geometry.layer A.ideal Q))
    {a₀ r : ℕ} (hr : a₀*4 < r)
    (hy : ∀ i, F.q (v (ys i)) = 1)
include D₀ Y hd B₀ N hy hp hn hr

set_option maxHeartbeats 1800000 in
theorem leg_with_family
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal D)
    (ht : A.ideal ≤ RingHom.ker s) {j : Dˣ} (hv : s x₀ = j.val * π^a₀)
    (b : Λ →+* Disk π)
    (hb : ∀ y, Follows π (r+a₀*4) (b y) (s (baseMap y))) :
    letI := normal_limit D₀
    letI := disk_noetherian hp.ne_zero
    ∃ g, A.Lifted (F.q.comp v) ys s b a₀ r g ∧
    ∃ ht' : A.ideal ≤ RingHom.ker (endValue g),
      Ideal.map (endValue g) (maximalIdeal _) ≤ maximalIdeal D ∧
      (∃ w : Dˣ, endValue g x₀ = w.val * π ^ a₀) ∧
      (∀ y, endValue g (baseMap y) = evaluate π 1 (b y)) ∧
      Move (Formal.image N s ht) (Formal.image N (endValue g) ht') := by
  letI := normal_limit D₀
  letI := disk_noetherian hp.ne_zero
  obtain ⟨g,hg⟩ := precise_path D₀ Y hd B₀ hp hy hs ht hv hr le_rfl b hb
  have hx : s x₀ ≠ 0 := hv.symm ▸ mul_ne_zero j.ne_zero (pow_ne_zero _ hp.ne_zero)
  have hn' (Q : Ideal SeriesRing) [Q.IsPrime] (hq : Q = RingHom.ker s) :
      IsDomain (Geometry.layer A.ideal Q) :=
    hn Q (hq.symm ▸ ht) (fun h ↦ hx (show x₀ ∈ RingHom.ker s from hq ▸ h))
  obtain ⟨ht',hm⟩ := endpoint N ht hn' (fun i ↦ hg.ideal i.property)
    (fun x ↦ (hg.close x).1) hg.prime
  obtain ⟨w,hw,hw'⟩ := hg.leading
  exact ⟨g,hg,ht',end_local hp hs (by omega : 0 < r) (fun x ↦ (hg.close x).2),
    end_order hw hw',fun y ↦ congrArg (evaluate π 1) (hg.base y),hm⟩

set_option maxHeartbeats 2200000 in
theorem consecutive_paths
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal D)
    (ht : A.ideal ≤ RingHom.ker s) {j : Dˣ} (hv : s x₀ = j.val * π^a₀)
    {t : Λ →+* D} (b : Two π (r+a₀*4) (s.comp baseMap) t) :
    letI := normal_limit D₀
    letI := disk_noetherian hp.ne_zero
    ∃ g₁ g₂, A.Lifted (F.q.comp v) ys s b.first a₀ r g₁ ∧
      A.Lifted (F.q.comp v) ys (endValue g₁) b.second a₀ r g₂ ∧
      (∀ y, evaluate π 0 (g₂ y) = evaluate π 1 (g₁ y)) ∧
      (∀ y, π^r ∣ endValue g₂ y - s y) ∧
      (∃ w : Dˣ, endValue g₂ x₀ = w.val * π ^ a₀) ∧
      ∃ hf : A.ideal ≤ RingHom.ker (endValue g₂),
        Ideal.map (endValue g₂) (maximalIdeal _) ≤ maximalIdeal D ∧
        (∀ y, endValue g₂ (baseMap y) = t y) ∧
        Move (Formal.image N s ht) (Formal.image N (endValue g₂) hf) ∧
        UniqueAt (Formal.image N (endValue g₂) hf) := by
  letI := normal_limit D₀
  letI := disk_noetherian hp.ne_zero
  have h₁ (y) : Path.scalar π π ^ (r+a₀*4) ∣ b.first y - Path.scalar π (s (baseMap y)) := by
    apply (level_kernel hp.ne_zero _ _).mp
    rw [map_sub,b.near,level_scalar]
    exact sub_self _
  obtain ⟨g₁,c₁,hg,hg',⟨w₁,hu⟩,he,hm⟩ :=
    leg_with_family D₀ Y hd B₀ N hp hn hr hy hs ht hv b.first (fun y ↦ ⟨b.start y,h₁ y⟩)
  have h₂ (y) : Path.scalar π π ^ (r+a₀*4) ∣ b.second y - Path.scalar π (endValue g₁ (baseMap y)) := by
    have heq := Path.end_close (s := s.comp baseMap) (g := b.first) (h₁ y)
    have hdv : Path.scalar π π ^ (r+a₀*4) ∣ Path.scalar π (evaluate π 1 (b.first y)) -
        Path.scalar π (s (baseMap y)) := by
      have hh := map_dvd (Path.scalar π) heq
      rwa [map_pow,map_sub] at hh
    rw [he,← sub_sub_sub_cancel_right _ _ (Path.scalar π (s (baseMap y)))]
    refine dvd_sub ?_ hdv
    apply (level_kernel hp.ne_zero _ _).mp
    rw [map_sub,b.near',level_scalar]
    exact sub_self _
  obtain ⟨g₂,c₂,hf,hf',⟨w,hw⟩,he',hm'⟩ :=
    leg_with_family D₀ Y hd B₀ N hp hn hr hy hg' hg hu b.second
      (fun y ↦ ⟨(b.join y).trans (he y).symm,h₂ y⟩)
  refine ⟨g₁,g₂,c₁,c₂,fun y ↦ (c₂.close y).1,?_,⟨w,hw⟩,hf,hf',
    fun y ↦ (he' y).trans (b.finish y),.trans hm hm',?_⟩
  · intro y
    rw [← sub_add_sub_cancel (endValue g₂ y) (endValue g₁ y) (s y)]
    exact dvd_add (end_close (c₂.close y).2) (end_close (c₁.close y).2)
  apply Formal.unique
  intro Q hQ eq
  apply hn Q (eq.symm ▸ hf)
  intro h
  have hh : endValue g₂ x₀ = 0 := show x₀ ∈ RingHom.ker (endValue g₂) from eq ▸ h
  exact mul_ne_zero w.ne_zero (pow_ne_zero _ hp.ne_zero) (hw.symm.trans hh)

end Presentation
end BUFM.Polar

end
end
