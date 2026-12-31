import Positive.NoChangeOfJordanLabelsFromTheHorizontalComponentsAtTheVertex
import CoreBatch00566
import CoreBatch00345
import BUFM.TowerRoute
import BUFM.OrdinaryPrecision
import Positive.Annihilated
import BUFM.FrameConditions
import CoreBatch00246
import BUFM.SharpObstruction


-- Positive.BothPartitionBijectionsFromTheUnlabelledUnipotentInput
section



/-! # Comparing the labels at all completed horizontal and vertical primes -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
open Series
theorem partition_comparison_from_unlabelled_components [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Nonempty ι]
    [Fact p.Prime] [CharP (ResidueField A) p]
    (CA : CommutativeAlgebra.{u}) (C : Incidence.LocalDimensions.{u})
    (ha : maximalIdeal A = Ideal.span {a}) (hi : Irreducible a)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (D : UnipotentInput ι a q) :
    ∃ e : Nat.Partition (Fintype.card ι) ≃ (closedType ι a q).minimalPrimes,
    ∃ l : Nat.Partition (Fintype.card ι) ≃ (unitType ι A q).minimalPrimes,
      (e (ones _)).val = unr ι A ⊔ Ideal.span {base ι A a} ∧
      (∀ d, Pattern (e d).val (mat MvPowerSeries.X true) d) ∧
      (∀ d, Pattern (l d).val (mat MvPowerSeries.X true) d) ∧
      (∀ b d, (l b).val ≤ (e d).val ↔ b = d) := by
  haveI := (CA.complete A (Cells ι)).2
  obtain ⟨hd,hm⟩ := match_unipotent CA C ha hn hq D
  obtain ⟨t,ht⟩ := hm.correspondence
  have V : Strata (closed ι a q) := closed_strata ha hi hn hq
  obtain ⟨u,hu⟩ := V.through_identity ha hi hn hq
  have hj := matrix_jets (Cells ι) ha
  have hf : Flat (incl ι A) := hj.flat hj.maximal C
  have H := all_branches hf (unipotent_no_split (ι:=ι) CA ha hn hq) (fun w hw ↦ by
    change w ≤ Ideal.comap (includePolys _ _) _
    rw [hj.center]
    exact at_identity ha hn hq hw)
  rw [extends_closed] at H
  obtain ⟨s,_,hs⟩ := H
  let e := u.trans s
  let l := e.trans t.symm
  have he (d) : (e d).val.comap (incl ι A) = (u d).val := by
    rw [← hs]
    exact congrArg Subtype.val (s.symm_apply_apply _)
  have hl (b d) : (l b).val ≤ (e d).val ↔ b = d := by
    rw [← ht]
    change t (t.symm (e b)) = e d ↔ _
    rw [t.apply_symm_apply,e.injective.eq_iff]
  have hP (d) : ((l d).val.comap (incl ι A)) ∈ (alg ι A q).minimalPrimes :=
    contract hf (by rw [extends_type]; exact (l d).property)
  let w (d) : (alg ι A q).minimalPrimes := ⟨_,hP d⟩
  have hw (d) : (w d).val ≤ (u d).val := by
    rw [← he]
    exact Ideal.comap_mono ((hl d d).mpr rfl)
  have hJ : (incl ι A).mapMatrix (raw ι A true) = mat MvPowerSeries.X true := by
    refine Matrix.ext fun i j ↦ ?_
    exact include_var (A:=A) (true,i,j)
  have hE (d) : Pattern (e d).val (mat MvPowerSeries.X true) d := by
    rw [← hJ, ← pattern_comap, he]
    exact hu d
  refine ⟨e,l,unramified_label (e _).property (hE _) (unramified_special CA ha hd),hE,?_,hl⟩
  intro d
  rw [← hJ, ← pattern_comap]
  have hw' (b) : MvPolynomial.C a ∉ (w b).val := by
    intro hh
    change (incl ι A) (scalar (Cells ι) a) ∈ (l b).val at hh
    rw [incl,include_scalar] at hh
    exact D.whole.nz _ (l b).property hh
  exact preserve_without_generic_labels ha hi hn hq D.alg_sep u hu w hw hw' d

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.AllTheLabelledTameComponentsWithoutAnyStratificationInput
section




/-! # The three conclusions of the local component proposition over every extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
open Series
/-- All the Jordan labels and incidence relations follow from the unlabelled inputs. -/
theorem labelled_components_at_every_extension {R : Type u} [CommRing R] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Nonempty ι]
    [Fact p.Prime] [CharP (ResidueField A) p] {α : ι → R}
    (CA : CommutativeAlgebra.{u}) (C : Incidence.LocalDimensions.{u})
    (T : OldInputs.{u} p) (H : OldType p q h α) {t : R →+* A} (ht : Function.Injective t)
    (hi : Irreducible a) :
    BasedTypes (base ι A) a (unitType ι A q) (splitType q (t ∘ α)) (closedType ι a q)
      (unr ι A) (Fintype.card ι ^ 2) ∧
    (∀ P ∈ (unitType ι A q).minimalPrimes, Flat (induced (base ι A) P)) ∧
    (∀ P ∈ (splitType q (t ∘ α)).minimalPrimes, Flat (induced (base ι A) P)) ∧
    ∃ e : Nat.Partition (Fintype.card ι) ≃ (closedType ι a q).minimalPrimes,
    ∃ l : Nat.Partition (Fintype.card ι) ≃ (unitType ι A q).minimalPrimes,
      (e (ones _)).val = unr ι A ⊔ Ideal.span {base ι A a} ∧
      (l (ones _)).val = unr ι A ∧
      (∀ d, Pattern (e d).val (mat MvPowerSeries.X true) d) ∧
      (∀ d, Pattern (l d).val (mat MvPowerSeries.X true) d) ∧
      (∀ b d, (l b).val ≤ (e d).val ↔ b = d) := by
  have X := H.extend ht
  have Y := based_place CA C Arc.Nilpotent.form T hi X
  obtain ⟨e,l,he,hE,hL,hl⟩ := partition_comparison_from_unlabelled_components CA C hi.maximalIdeal_eq hi H.bound
    H.tame (T hi X).1
  refine ⟨Y,fun _ ↦ branch_flat Y.left,fun _ ↦ branch_flat Y.right,e,l,he,?_,hE,hL,hl⟩
  exact (Y.bijective.unique _ (e (ones _)).property).unique
    ⟨(l _).property,(hl _ _).mpr rfl⟩ ⟨Y.distinguished,he.symm ▸ le_sup_left⟩

end BUFM.TameGeometry.JordanLabel

end
end


-- BUFM.TowerIdentity
section



/-! # Lifting the entire ordinary contraction in the incidence space -/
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

open Flags Series Curves
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField Λ) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    [Fintype (Cells P)] {X₀ : LocalValues L d ν}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)}
    (M : Tower F K m X₀ e H₀ v u root E loss)
    (hu : M.UniformReal z deg)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hpair : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (B : BlockPlan F X₀ root z)
    {A : Presentation w d ν K m a} (hA : A.AtResidual X₀ (ρ.comp v))
open Geometry
namespace Tower
include M hu CA norm D hpair B hA

open Incidence Path
variable {X : Type u} [TopologicalSpace X] {x : X}
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Finite (ResidueField W)] [CharP (ResidueField W) p] {π : W}
    [IsAdicComplete (Path.ideal π) W]
    {s : MvPowerSeries (Position ξ ι T J) Λ →+* W}
    {ys : Cells P → U} {a₀ r : ℕ}

variable {τ H Y : Type u} [CommRing Y] [Fintype τ]
    {I G : H → Type u} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {height : τ → ℕ} [IsNoetherianRing (MvPowerSeries τ Y)]

set_option maxHeartbeats 1550000 in
theorem to_identity (N : Neighborhood x A.ideal) (hloc : NormalLocal Λ)
    {dim j : ℕ} (hj : ringKrullDim Λ = j)
    (hb : dim + loss = j + Fintype.card ι * Fintype.card J)
    (hy : ∀ i, F.q (v (ys i)) = 1)
    (hp : Irreducible π) (hr : a₀*4 < r)
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal W)
    (ht : A.ideal ≤ RingHom.ker s) {w₀ : Wˣ}
    (hv : s (A.raw.basisElement ys) = w₀.val * π^a₀)
    (R : ∀ i, Ordinary.Tuple (I i) (G i) Y height)
    {q : MvPowerSeries τ Y →+* Λ} (hq : Function.Surjective q)
    (hk : RingHom.ker q = Ordinary.equations R) (he : Ordinary.Covers R)
    {n₀ : ℕ} (hn : r + a₀ * 4 ≤ n₀)
    (V : ∀ i, GL (I i) W)
    (hclose : ∀ i g, (Path.red π n₀).mapMatrix
      ((V i).val * ((s.comp baseMap).comp q).mapMatrix ((R i).gen g).val * (V i).inv) = 1) :
    ∃ f : SeriesRing →+* W, ∃ hf : A.ideal ≤ RingHom.ker f,
      Ideal.map f (maximalIdeal _) ≤ maximalIdeal W ∧
      (∀ y, f (baseMap (q (MvPowerSeries.C τ Y y))) = s (baseMap (q (MvPowerSeries.C τ Y y)))) ∧
      (∀ i g, ((f.comp baseMap).comp q).mapMatrix ((R i).gen g).val = 1) ∧
      Move (Formal.image N s ht) (Formal.image N f hf) ∧ UniqueAt (Formal.image N f hf) := by
  obtain ⟨t,⟨b⟩,hc,_,hg⟩ :=
    Ordinary.path R hq hk he (s.comp baseMap) (by omega) hn V hclose
  obtain ⟨f,hf,hg',hl,hmove,huniq⟩ :=
    M.route hu CA norm D hpair B hA N hloc hj hb hy hp hr hs ht hv b
  have hh : f.comp baseMap = t := RingHom.ext hl
  refine ⟨f,hf,hg',fun y ↦ (hl _).trans (hc y),?_,hmove,huniq⟩
  intro i g
  rw [hh,hg]

end Tower
end BUFM.Polar

end
end


-- Positive.MarkedBound
section


/-! # Uniform upper bound from marked cochains along a curve -/
noncomputable section
namespace BUFM.Lattice.Tests
open Matrix Module IsLocalRing CompactSupport Characters SubDual KernelSize Induction Polynomial
universe u v w
set_option maxHeartbeats 320000

variable {Δ Γ J : Type*} [Group Δ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] {ι G V Z S Q R F ξ : Type u} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [Field F] [Algebra R F] [IsFractionRing R F] {B : Subalgebra F (Matrix ι ι F)}
    [CommRing S] [Finite S] [IsLocalRing S] {l : R →+* S} (sl : Function.Surjective l)
    [Group Q] [AddCommGroup Z] {p b : ℕ} [Fact p.Prime] [CharP (ResidueField S) p]
    {P : Projector ι S} {D : G →* Module.End S (Dual.Mat ι S)}
    {e : G →* ℤ_[p]} {Ω : Places G V} {tr : Trace (W := Tors p b Z) Ω}
    {χ : S →+ Tors p b Z} {K : Subgroup G} {π : S} {O : OpenSubgroup Γ}
    {q : G →* Δ} {q₀ : Γ →* Δ} {β : G →* Γ} {σ : O →* Γ} {r : q.ker →* Dual.Mat ι S}
    {τ : J → q.ker} {φ : J → G} {f : J → S[X]} [CompactSpace q.ker]
    {δ : G →* ℤ} {c g : G} [Finite ξ] {v : ξ → G}
    {x : q.ker → Matrix ι ι R} (I : Tests B x)

variable {A : Action G ↥(quotientAlgebra B sl)} {d : Detected A Q} {L : Choices Ω ↥(quotientAlgebra B sl)}
    (t : SubDual.Coordinates P A D (red e b)) (h : PerfectCharacter χ)
    {ρ : q.ker →* ↥(quotientAlgebra B sl)}

include h in
theorem marked (m : SubDual.Comparison d t tr L K q β q₀ σ r φ τ f)
    (hb : Precision p b π) (hd : IsLocallyConstant (red e b)) (hL : Allowed A Ω L)
    (hr : ∀ u, t.read (ρ u) = r u) (he : ∀ u, (ρ u).val = l.mapMatrix (x u))
    (T₀ : CyclicLevels (signedChar e δ).ker g p) (hc : e c = -1) (hs : δ c = -1)
    (hj : (e.prod δ).ker ≤ q.ker)
    (hf : Equivariant A A (times ↥(quotientAlgebra B sl) (l I.a))) (ha : IsLocallyConstant (dual A (cyclo Z e b)))
    (hi : Detects (dual A (cyclo Z e b)) v) :
    Nat.card (dualClasses A (cyclo Z e b) Ω tr L) ≤
      Nat.card S ^ (rank B * (rank B + 2)) * index I.a ^ (rank B * Nat.card ξ) :=
  I.estimate sl he T₀ hc hs hj hf ha hi (m.annihilated t h hb hd hL hr) h

end BUFM.Lattice.Tests

end
end


-- Positive.StabilityOfTheLocalLiftingConditionsUnderAllScalars
section


/-! # Scalar stability of the three actual local conditions -/

noncomputable section
namespace BUFM.Polar
open CompactSupport Polynomial
universe u
variable {ι Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    {B : Type u} [CommRing B] [IsNoetherianRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {κ : Z →* Bˣ}
    {G : Type u} [Group G] [TopologicalSpace G] {T J W : Type u}
    {Ω : Places G (T ⊕ J ⊕ W)}

theorem scale_localChoices (s : Markers Ω) (ρ : G →* Point d κ) (f : J → B[X]) (w : B) :
    ∀ v z, z ∈ localChoices s ρ f v → (fun g ↦ w • z g) ∈ localChoices s ρ f v := by
  intro v z hz
  rcases v with i|j|a
  · have h : z = 0 := hz
    rw [h]
    simpa only [Pi.zero_apply,smul_zero] using (localChoices s ρ f (.inl i)).zero_mem
  · exact direction_scale (fun g ↦ linear (ρ := ρ) (Ω.i (aux j) g)) hz w
  · exact ((allowed s ρ f) (infinity a) z hz).scale
      (fun g ↦ linear (ρ := ρ) (Ω.i (infinity a) g)) w

end BUFM.Polar

end
end


-- Positive.TheFlagInequalityForSubspacesWithoutAnIdentity
section


/-! # The selected flag gap for all multiplicatively closed subspaces -/

noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Lattice
variable [Fintype T] (t : T → Option (Tag ι ω)) (d : T → ℕ)

/-- The selected flags over an arbitrary extension, allowing a
multiplicatively closed linear subspace without an identity. -/
theorem selected_subspace_gap (ht : Thick β) (hm : Mass t d) (f : k →+* L)
    (V : Submodule L (Mat L (Node ι ω))) (hprod : Products V)
    (hV : V < ambient L β full) :
    (∑ i, (d i : ℤ) * net (skew L swap) V
      (stabilizer (selected p β full k (t i)) f)) + weight t d none ≤
    ∑ i, (d i : ℤ) * net (skew L swap) (ambient L β full)
      (stabilizer (selected p β full k (t i)) f) := by
  simp only [selected_space,regroup_flags]
  exact p.flag_gap full ht _ _ (Finset.sum_nonneg fun _ _ ↦ Int.ofNat_nonneg _) hm hV hprod

end BUFM.SectionTen

end
end


-- Positive.ValuationsInTheMarkedObstructionBound
section


/-! # Obstruction estimates for the two characteristics at any finite precision -/

noncomputable section
namespace BUFM.Characters
open CompactSupport Dual Pattern Induction IsLocalRing Polynomial
universe u
variable {Δ Γ J K I : Type*} [Group Δ] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [T2Space Γ] [Fintype K] [DecidableEq K] [Fintype I]
    {ι G V M C R T Q : Type u} [Fintype ι] [DecidableEq ι] [Group G] [Group T] [Group Q]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype V]
    [CommRing R] [Finite R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Field C] [IsAlgClosed C] [CharZero C] {p b : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    {P : ι → ι → Prop} {A : Action G M} {D : G →* Module.End R (Mat ι R)}
    {e : G →* ℤ_[p]} {S : Places G V} {tr : Trace (W := Tors p b (Additive Cˣ)) S}
    {E : Extension M T Q} {d : Lifts A S E} {H : Subgroup G} {δ : Q →* ℤ}
    {L : Choices S M} {a π : R} {O : OpenSubgroup Γ} {q : G →* Δ} {q₀ : Γ →* Δ}
    {β : G →* Γ} {σ : O →* Γ} {r : q.ker →* Mat ι R} {τ : J → q.ker}
    {φ : J → G} {f : J → R[X]} [CompactSpace q.ker] {t : Coordinates P A D (red e b)}
    {c : G} {X : I → Type u} [∀ j, AddCommGroup (X j)]
    {U : ∀ j, M →+ X j} {s : ∀ j, X j →+ M} {l : ι → K}

/-- Both exponents in the obstruction bound. At a fixed precision the
orbit pairings of `Sharp` already apply to mixed characteristic
kernels. Stability under the extra scalar gives the estimate with
any additional valuation in the exponent. -/
theorem Sharp.valuation_bound (sh : Sharp d t tr L δ q c l U s)
    (n : ℕ) (m : Comparison d t tr L H q β q₀ σ r φ τ f (π ^ n)) (hb : Precision p b π) :
    push (times M (π ^ (4*n))) d.error ∈ relative A S L ∧
    ∀ w : ℕ, (∀ v z, z ∈ L v → (fun g ↦ π^w • z g) ∈ L v) →
      push (times M (π ^ (4*n+w))) d.error ∈ relative A S L := by
  have h := sh.kill m hb
  rw [← pow_mul,Nat.mul_comm n 4] at h
  refine ⟨h,fun w hw ↦ ?_⟩
  have k := push_relative (L' := L) (linear_times sh.linear (π^w)) h hw
  rw [Nat.add_comm,pow_add]
  simpa only [push,times,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_smul] using k

end BUFM.Characters

end
end
