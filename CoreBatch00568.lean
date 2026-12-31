import CoreBatch00562
import CoreBatch00296
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import CoreBatch00299
import CoreBatch00272
import CoreBatch00263
import CoreBatch00446
import BUFM.RelativePoint
import BUFM.BeforeCM
import CoreBatch00264
import BUFM.RetainedHalf
import BUFM.PairOld
import CoreBatch00400
import CoreBatch00374


-- Positive.CharacteristicPolynomialsOnTheJointAlgebra
section




/-! # From all group elements to the algebra of the diagonal action -/

noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Module Submodule
universe u
set_option maxHeartbeats 1900000
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V}
    {Z : Module.End k V × Module.End k V}
def generators (r s : G →* Module.End k V) (g : G) : joint r s :=
  ⟨(r g,s g), pair_mem r s g⟩

theorem generators_span (r s : G →* Module.End k V) :
    Submodule.span k (Set.range (generators r s)) = ⊤ := by
  let E := Submodule.span k (Set.range (generators r s))
  apply top_unique
  intro z _
  have h : ∃ x ∈ E, x.val = z.val := by
    refine by_span (P := fun y ↦ ∃ x ∈ E, x.val = y) z.property
      (fun g ↦ ⟨_,Submodule.subset_span (Set.mem_range_self g),rfl⟩)
      ⟨0,E.zero_mem,rfl⟩ ?_ ?_
    · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,E.add_mem hx hy,rfl⟩
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨a • x,E.smul_mem a hx,rfl⟩
  obtain ⟨x,hx,he⟩ := h
  exact (show x = z from Subtype.ext he) ▸ hx

variable [FiniteDimensional k V]

theorem same_charpoly (he : ∀ g, (r g).charpoly = (s g).charpoly)
    (h : Z ∈ joint r s) : Z.1.charpoly = Z.2.charpoly := by
  classical
  let B := Module.Free.chooseBasis k V
  let t := (LinearMap.toMatrixAlgEquiv B).toAlgHom
  let u := t.comp ((AlgHom.fst k _ _).comp (joint r s).val)
  let v := t.comp ((AlgHom.snd k _ _).comp (joint r s).val)
  have hu (z : joint r s) : (u z).charpoly = z.val.1.charpoly :=
    LinearMap.charpoly_toMatrix z.val.1 B
  have hv (z : joint r s) : (v z).charpoly = z.val.2.charpoly :=
    LinearMap.charpoly_toMatrix z.val.2 B
  let z : joint r s := ⟨Z,h⟩
  rw [← show (u z).charpoly = Z.1.charpoly from hu z,
    ← show (v z).charpoly = Z.2.charpoly from hv z]
  refine charpoly_on_span (u:=u) (v:=v) (generators_span r s) ?_ z
  rintro _ ⟨g,rfl⟩
  rw [hu,hv]
  exact he g

end BUFM.PositiveBG.TraceCriterion

end
end


-- Positive.CancellingTheCommonSummandWithoutTakingTraces
section


/-! # Characteristic polynomials of split subspaces and cancellation of the common summand -/

noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Module Submodule
universe u
set_option maxHeartbeats 1900000
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V}
    {Z : Module.End k V × Module.End k V}
variable [FiniteDimensional k V]
theorem charpoly_split {A : Module.End k V} (h : IsCompl U W)
    (a : Module.End k U) (b : Module.End k W)
    (ha : ∀ x : U, A x = (a x : V)) (hb : ∀ y : W, A y = (b y : V)) :
    A.charpoly = a.charpoly * b.charpoly := by
  let e := U.prodEquivOfIsCompl W h
  have he : e.conj (a.prodMap b) = A := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
    change (a x : V) + (b y : V) = A ((x : V) + y)
    rw [map_add,ha,hb]
  rw [← he,LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]

theorem range_charpoly {A B T : Module.End k V} (h : IsCompl (LinearMap.ker T) U)
    (ha : ∀ x ∈ U, A x ∈ U) (hb : ∀ x ∈ LinearMap.range T, B x ∈ LinearMap.range T)
    (he : ∀ v, T (A v) = B (T v)) :
    (A.restrict ha).charpoly = (B.restrict hb).charpoly := by
  let e := ((LinearMap.ker T).quotientEquivOfIsCompl U h).symm.trans T.quotKerEquivRange
  have h₀ : e.conj (A.restrict ha) = B.restrict hb := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
    apply Subtype.ext
    exact he x
  rw [← h₀,LinearEquiv.charpoly_conj]

end BUFM.PositiveBG.TraceCriterion

end


noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Module Submodule
universe u
set_option maxHeartbeats 1900000
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V}
    {Z : Module.End k V × Module.End k V}
variable [FiniteDimensional k V]
open Polynomial

theorem zero_id {D : Type u} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (h : (0 : Module.End k D).charpoly = (1 : Module.End k V).charpoly) :
    (1 : Module.End k V) = 0 := by
  have hz : (0 : Module.End k D).charpoly = X ^ finrank k D := by
    rw [← LinearMap.charpoly_toMatrix _ (Module.finBasis k D), map_zero,
      Matrix.charpoly_of_upperTriangular _ (by intro i j _; rfl)]
    simp
  have he := LinearMap.aeval_self_charpoly (1 : Module.End k V)
  rwa [← h,hz,map_pow,aeval_X,one_pow] at he

theorem complement_trivial {A B T : Module.End k V} (h : IsCompl (LinearMap.ker T) U)
    (h' : IsCompl (LinearMap.range T) W)
    (ha : ∀ x ∈ U, A x ∈ U) (hb : ∀ x ∈ LinearMap.range T, B x ∈ LinearMap.range T)
    (he : ∀ v, T (A v) = B (T v))
    (hk : ∀ x ∈ LinearMap.ker T, A x = 0) (hw : ∀ x ∈ W, B x = x)
    (hAB : A.charpoly = B.charpoly) : W = ⊥ := by
  have heq := range_charpoly h ha hb he
  rw [charpoly_split h 0 (A.restrict ha) (fun x ↦ hk _ x.property) (fun _ ↦ rfl),
    charpoly_split h'.symm 1 (B.restrict hb) (fun x ↦ hw _ x.property) (fun _ ↦ rfl),
    heq] at hAB
  have H := zero_id (mul_right_cancel₀ (LinearMap.charpoly_monic _).ne_zero hAB)
  refine bot_unique fun x hx ↦ ?_
  exact congrArg Subtype.val (DFunLike.congr_fun H (⟨x,hx⟩ : W))

end BUFM.PositiveBG.TraceCriterion

end
end


-- Positive.ThePolynomialCriterionInArbitraryCharacteristic
section



/-! # The characteristic polynomial criterion for semisimple group actions over any field -/

noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Module Submodule
universe u
set_option maxHeartbeats 1900000
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V}
    {Z : Module.End k V × Module.End k V}
variable [FiniteDimensional k V]

/-- Brauer–Nesbitt for group representations over an arbitrary field, using
the full characteristic polynomial at every element. No bound on the
characteristic or on the rank is required. -/
theorem polynomial_criterion (hr : Split r) (hs : Split s)
    (he : ∀ g, (r g).charpoly = (s g).charpoly) :
    ∃ T : V ≃ₗ[k] V, ∀ g v, T (r g v) = s g (T v) := by
  obtain ⟨T,hT,hm⟩ := maximal r s
  obtain ⟨U,hu,h⟩ := hr _ hT.ker
  obtain ⟨W,hw,h'⟩ := hs _ hT.range
  obtain ⟨Z,hZ,h₁,h₂⟩ := separate_all hr hs hT.ker hw (hT.separated hm hr h')
  have ha : ∀ x ∈ U, Z.1 x ∈ U :=
    fun x hx ↦ (preserves hu hT.range hZ hx (LinearMap.range T).zero_mem).1
  have hb : ∀ x ∈ LinearMap.range T, Z.2 x ∈ LinearMap.range T :=
    fun x hx ↦ (preserves hu hT.range hZ U.zero_mem hx).2
  have hw' := complement_trivial h h' ha hb (hT.joint hZ) h₁ h₂ (same_charpoly he hZ)
  have ht := h'.sup_eq_top
  rw [hw',sup_bot_eq] at ht
  have hon := LinearMap.range_eq_top.mp ht
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hon,hon⟩,hT⟩

end BUFM.PositiveBG.TraceCriterion

end
end


-- BUFM.MiddleRows
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace PairedModel
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : DualHalf M H τ) (E : Multiplier H τ η O)

open Flags

def rowLevel : Rows ι O → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

omit [DecidableEq ι] [DecidableEq O] [Fintype O] in
theorem edge_card : Nat.card {i : Rows ι O // rowLevel i = 0} = Fintype.card ι ∧
    Nat.card {i : Rows ι O // rowLevel i = 2} = Fintype.card ι := by
  let l : ι → {i : Rows ι O // rowLevel i = 0} := fun i ↦ ⟨left i,rfl⟩
  let r : ι → {i : Rows ι O // rowLevel i = 2} := fun i ↦ ⟨right i,rfl⟩
  have hl : Function.Bijective l := by
    refine ⟨fun _ _ e ↦ Sum.inl.inj (congrArg Subtype.val e),?_⟩
    rintro ⟨i|o|i,h⟩ <;> first | exact ⟨i,rfl⟩ | simp [rowLevel] at h
  have hr : Function.Bijective r := by
    refine ⟨fun _ _ e ↦ Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val e)),?_⟩
    rintro ⟨i|o|i,h⟩ <;> first | exact ⟨i,rfl⟩ | simp [rowLevel] at h
  rw [← Nat.card_eq_fintype_card]
  exact ⟨(Nat.card_congr (Equiv.ofBijective _ hl)).symm,
    (Nat.card_congr (Equiv.ofBijective _ hr)).symm⟩

variable [Unique O]

def layout {s : Equiv.Perm (Rows ι O)} (hs : s = flip) : Three s (Fintype.card ι) where
  level := rowLevel
  z := mid default
  middle := by
    rintro (i|o|i) <;> simp [rowLevel,mid]
    exact Subsingleton.elim _ _
  mirror := by
    rintro (i|o|i) <;> rw [hs] <;> rfl
  invol := by rw [hs];exact twice
  card := by simp [Rows,Fintype.card_sum]; omega
  left := edge_card.1
  right := edge_card.2

variable {s : Equiv.Perm (Rows ι O)} (hs : s = flip)
omit [DecidableEq ι] [DecidableEq O] in
theorem directions : (layout hs).sign = direction := by
  funext i
  rcases i with i|o|i <;> rfl

omit [IsDomain R] [DecidableEq O] in
include E in
theorem layout_sides :
    Sides (fineShape L η O) (over L η (residue R)) (layout hs).sign := by
  rw [directions]
  exact three_sides L E

omit [DecidableEq O] [DecidableEq ι] in
theorem horizontal_eq {P : ι → ι → Prop} (h : ∀ i j, P i j) :
    parts P = (layout hs).coarse := by
  funext i j
  apply propext
  change parts P i j ↔ rowLevel i = rowLevel j
  rcases i with i|o|i <;> rcases j with j|q|j <;> simp [parts,rowLevel,h]
  exact Subsingleton.elim _ _

end PairedModel
end BUFM.Reduction

end
end


-- BUFM.OddDivision
section


/-! # A division with only the two moving quarters variable -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
open Flags
variable [Fintype T] {X : FullSpace L p b ι O}


open Pattern
variable {V B Z k : Type u} [Group Z] [Field k]
    {P : ι → ι → Prop} {l : ι → Bool} {e : Symmetry Q Z} {d : Symmetry P Z}
    (M : Quartering X.deg V B) (h : OddHalves d e l)


def blockSetoid (h : OddHalves d e l) : Setoid ι :=
  ⟨Q, e.order.refl, fun u ↦ h.equiv u, fun u v ↦ e.order.trans u v⟩

def representative (h : OddHalves d e l) (i : ι) : ι :=
  (Quotient.mk (blockSetoid h) i).out

omit [Fintype ι] [DecidableEq ι] in
theorem same_block (i j : ι) : representative h i = representative h j ↔ Q i j := by
  constructor
  · intro he
    apply @Quotient.exact _ (blockSetoid h)
    exact (Quotient.out_eq _).symm.trans ((congrArg (Quotient.mk (blockSetoid h)) he).trans
      (Quotient.out_eq _))
  exact fun he ↦ congrArg Quotient.out (@Quotient.sound _ (blockSetoid h) i j he)

def oddDivision : X.Division Q ι where
  order := e.order
  mov := Finset.univ.filter (fun i : X.t ↦ M.mobile i = true)
  label _ := representative h
  inside _ i j he _ := (same_block h i j).mp he

omit [Fintype T] in
theorem mobile_iff (k : X.t) : k ∈ (oddDivision M h).mov ↔ M.mobile k = true :=
  (Finset.mem_filter).trans (and_iff_right (Finset.mem_univ _))

omit [Fintype T] in
theorem odd_support (F : T → Chart ι k) (a : ∀ b, HalfOrder l b) :
    (oddDivision M h).supported (fun j : X.t ↦ (M.charts F a Q j).U) := by
  intro i
  change On Q (M.charts F a Q i.val).U.val
  rw [Quartering.charts,if_pos ((mobile_iff M h _).mp i.property)]
  exact HeadColumn.blocks Q k _ e.order.refl


end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.OddPassage
section



/-! # The specialization using the two moving quarters at odd primes -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}

open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ}
open Presentation
variable {t : N.words.B.U →* Point e ω} {Y₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    [IsLocalRing O] {u₀ : N.coords → O} {j : ResidueField R →+* ResidueField O}
    {a₁ : O →+* Λ} {χ : Z →* Oˣ}

open Ambient Ambient.Projection Ambient.Projection.Subchart
variable {π : O} {V₀ : X.ProductAt π} {S₀ : X.Directions}
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} [IsNoetherianRing (MvPowerSeries N.coords O)]
    {A₀ : N.Ambient e₀ χ j i} {W : A₀.Projection V₀}
    {G : T → Flags.Chart ι (ResidueField O)} {U₁ : X.Frames Λ}

variable {u : Space N X →+* Λ} {G₁ : T → Flags.Chart ι (ResidueField O)} {gap : ℕ}
open Incidence.FlagFamily.Display

variable {V' B' : Type u} {M : Quartering X.deg V' B'}
    {l : ι → Bool} (h : OddHalves d e l)
    {F' : T → Flags.Chart ι (ResidueField O)} {a' : ∀ b, HalfOrder l b}


set_option maxHeartbeats 2100000 in
theorem odd_passage (hc : N.CloseBlock (oddDivision M h) t H)
    (z : W.Recorded S₀ u t Y₀ g₀ H U)
    (hπ : maximalIdeal O = Ideal.span {π}) (hu : (u.comp W.base) π = 0)
    (hU : ∀ k : X.t, M.mobile k = true → On Q (U k).val)
    (hf : ∀ k : X.t, M.mobile k = false → ∃ Y : GL ι O,
      GeneralLinearGroup.map (residue O) Y = (F' k).U ∧
      GeneralLinearGroup.map (residue Λ) (U k) =
        GeneralLinearGroup.map ((residue Λ).comp (u.comp W.base)) Y)
    (H₀ : N.FullHypotheses X e₀ χ (M.charts F' a' Q) gap)
    (hj : H₀.j = j)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (LD : LocalDimensions.{u}) (hO : Coefficient p O) :
    (W.family S₀).Leads W.old V₀.first.val
      (selectedBasis V₀ (M.charts F' a' Q)) (RingHom.ker u) := by
  have ht : FixedTarget (oddDivision M h) (u.comp W.base) U (M.charts F' a' Q) := by
    intro k hk
    rw [mobile_iff] at hk
    rw [Quartering.charts,if_neg hk]
    exact hf k (Bool.eq_false_iff.mpr hk)
  exact (hc.towards z hπ hu (fun _ i j ↦ (same_block h i j).mpr)
    (fun k ↦ hU k.val ((mobile_iff M h _).mp k.property)) H₀ hj h.compatible
    (h.block_sign ω) DP CA norm LD hO ht (odd_support M h F' a')).1


end Marking
end BUFM.Primes

end
end


-- BUFM.OddLabelRange
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
open Flags

include E in
omit [NumberField F] [Fintype O] [DecidableEq O] in
theorem label_lift (hH : H = (epsilon F p).ker.comap j)
    (x y : G) (h : epsilon F p (j x) = epsilon F p (j y)) :
    label L η x = label L η y := by
  have ht : x⁻¹*y ∈ H := by
    rw [hH,Subgroup.mem_comap,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,h,inv_mul_cancel]
  have hg := MonoidHom.mem_ker.mp (label_kernel L E.kernel ht)
  rwa [map_mul,map_inv,inv_mul_eq_one] at hg

theorem positive_labels (hH : H = (epsilon F p).ker.comap j)
    (hr : ∀ x, ∃ y, epsilon K p y = epsilon F p (j x)) (a : Labels L η) :
    ∃ y, tag (reduced L E B.source) (V'.emb y) = (a,1) := by
  obtain ⟨x,rfl⟩ := (coordinates L η).rangeRestrict_surjective a
  obtain ⟨y,hy⟩ := hr x
  have he : epsilon F p (j (B.source.part (V'.emb y))) = epsilon F p (j x) := by
    rw [(B.value y).2,FieldView.cyclotomic,hy]
  refine ⟨y,?_⟩
  change (reduced L E B.source (V'.emb y)).tag = _
  rw [tag_of,(B.value y).1,P.label_lift T L E hH _ _ he]

theorem all_labels (hH : H = (epsilon F p).ker.comap j)
    (hr : ∀ x, ∃ y, epsilon K p y = epsilon F p (j x)) :
    Function.Surjective (tag (reduced L E B.source)) := by
  rintro ⟨a,s⟩
  obtain ⟨y,hy⟩ := P.positive_labels T L E B hH hr a
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact ⟨V'.emb y,hy⟩
  have hc : tag (reduced L E B.source) (arch X) = (1,-1) :=
    (at_involution L E B.source (B.arch_sign _) B.split.real).1
  exact ⟨V'.emb y * arch X,by rw [map_mul,hy,hc];simp⟩

end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.AfterCM
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Lock p j (P.model T) H τ η O)

variable {M₀ : Type u} [Field M₀] [NumberField M₀] [Algebra F M₀] [Algebra M₀ K]
    {J₀ : FieldView F M₀} {V₀ : FieldView M₀ K}
    (Y : Prior P T j J₀ D)

omit [NumberField F] [H.Normal] [NumberField A] [NumberField M₀] in
theorem covered (hd : V₀.subfield.fieldRange ⊓ Y.avoid = ⊥)
    (hc : ∀ y, J₀.emb (V₀.emb y) = (W.tower V').emb y) :
    P.Retains T B D := Y.kept _ _ _ hd hc

omit [NumberField M₀] in
theorem actual_point [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton O]
    (hj : Topology.IsEmbedding j) (he : IsOpenMap e) (hη : IsLocallyConstant η)
    (hf : ∀ d, j (e d) = V.emb d)
    (hH : H = (epsilon F p).ker.comap j)
    (hd : V₀.subfield.fieldRange ⊓ Y.avoid = ⊥)
    (hc : ∀ y, J₀.emb (V₀.emb y) = (W.tower V').emb y)
    (hu : LocalChoice W B.sign Y.N Y.bad S)
    (h₂ : p = 2 → ∃ z : K, IsPrimitiveRoot z (p^2)) :
    FinePoint X p (Subtags.actual (reduced L E B.source)) :=
  P.kept_point T L E B D hj he hη hf hH (P.covered T B D Y hd hc)
    Y.small Y.places hu h₂

omit [NumberField F] [NumberField K] [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))] in
include E in
theorem actual_sides [Subsingleton O] :
    Sides (Subtags.shape (fineShape L η O) (tag (reduced L E B.source)).range)
      ((over L η (residue U.D.D)).comp (tag (reduced L E B.source)).range.subtype)
      direction :=
  Subtags.sides _ (three_sides L E)

end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.PairedBound
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace PairedModel
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : DualHalf M H τ) (E : Multiplier H τ η O)


open Primes Catalogue Catalogue.FullSpace
variable {A T : Type u} [Field A] {S : Set (Place A)} {X : Catalogue S T}
    {p n : ℕ} [Fact p.Prime] (C : SignedSource (GK A) τ)
    [Fintype (Cells (parts (O := O) (coarse M H)))]

theorem bound_at_places
    (hd : Retained (parts (coarse M H)) (subgroupValues M τ η O H) n)
    (hh : PrecisionHit M H τ η O C (paired p (tag (reduced L E C))) n)
    (ho : ∀ i (x : X.oldGroup i), level L E C n x.val = 1)
    {r : Reps X (Rows ι O) R} (hr : ∀ i (x : X.oldGroup i), r i x = (lattice L E C x.val).mat) :
    MinorBound p X (lattice L E C) r := by
  refine MinorBound.with_pair (a := tag (reduced L E C)) (m := n)
    (shared_tag L E C) (spreading L E C (q := paired p (tag (reduced L E C))) hd hh) ?_
  intro i x a b
  rw [hr i x]
  exact level_entry L E C (ho i x) a b

end PairedModel
end BUFM.Reduction

end
end


-- BUFM.TestOnTriangle
section



/-! # A specialization from the block diagonal chart factors through the triangular one -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    [Fintype J] [DecidableEq J] {D₁ : X.Division P₁ J}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {V₁ : D₁.Chart (ResidueField O) 0}
    {R₁ : Reps L ι (ResidueField O)} {Y₁ : Division.Data V₁}
    [Finite Z] [Fintype (Polar.Cells P₁)]
    [IsNoetherianRing (D₁.Ring V₁)] [IsNoetherianRing (MvPowerSeries N.coords (D₁.Ring V₁))]
    {μ₁ : Z →* (D₁.Ring V₁)ˣ}
    {M₁ : Presentation N.words.B.w e₁ μ₁ N.run.seq.kernels N.words.m i}
    {E₁ : N.Compatible (LocalDatum.old Y₁ e₁ μ₁)}


include Z₁ in
set_option maxHeartbeats 2200000 in
theorem on_chart (hπ : maximalIdeal O = Ideal.span {π})
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hk : ∀ (k : D₁.mov) i j, P₀ i j → D₁.label k i = D₁.label k j)
    (B : Division.Model V₁ (fun k : X.t ↦ (G k).U) R₁ Y₁)
    (F : W.Subchart S₀ M₁ ((D₁.base V₁).comp (residue O)) (Division.repr Y₁) (Division.frames V₁ (fun k : X.t ↦ (G k).U)))
    (he : E₁.Over ((D₁.base V₁).comp (residue O)) j)
    (hM : M₁.AtResidual (LocalDatum.old Y₁ e₁ μ₁).values (E₁.bar.comp N.run.v))
    (h₀ : ∀ s, residue _ (M₁.c s) = seed N.words.B.w (E₁.bar.comp N.run.v) s) :
    ∃ q : (MvPowerSeries N.coords (D₁.Ring V₁)) →+* Z₁.B, M₁.ideal ≤ RingHom.ker q ∧ q.comp F.pull = Z₁.map := by
  haveI := Z₁.coeff.prime
  obtain ⟨a,ha⟩ := Z₁.through_residue hπ
  obtain ⟨t',Y',g',v',z,hv⟩ := Z₁.support.read F.refines hl F.full Z₁.flags
    (ω := Polar.induced (Z₁.map.comp W.base) χ) (fun _ ↦ rfl)
  have hI := Z₁.enters ha hl hm hk (z.on_special (first_test Z₁.flags).2.2.1) hv
  obtain ⟨f,hf,hb,hh⟩ := B.realize hI (fun k he ↦ (he (hm k)).elim)
  have hu : f.comp ((D₁.base V₁).comp (residue O)) = Z₁.map.comp W.base := by
    rw [← RingHom.comp_assoc,hf,ha]
  exact z.chart F he hM h₀ hu hb hh

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TriangularCenter
section



/-! # Specialization of the unique component to the final triangular flags -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    [Fintype J] [DecidableEq J] {D₁ : X.Division P₁ J}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {V₁ : D₁.Chart (ResidueField O) 0}
    {R₁ : Reps L ι (ResidueField O)} {Y₁ : Division.Data V₁}
    [Finite Z] [Fintype (Polar.Cells P₁)]
    [IsNoetherianRing (D₁.Ring V₁)] [IsNoetherianRing (MvPowerSeries N.coords (D₁.Ring V₁))]
    {μ₁ : Z →* (D₁.Ring V₁)ˣ}
    {M₁ : Presentation N.words.B.w e₁ μ₁ N.run.seq.kernels N.words.m i}
    {E₁ : N.Compatible (LocalDatum.old Y₁ e₁ μ₁)}

variable {G₁ : T → Flags.Chart ι (ResidueField O)}
    {I₁ : Ideal (MvPowerSeries N.coords (D₁.Ring V₁))}


omit [Finite Z] [IsNoetherianRing (D₁.Ring V₁)] in
set_option maxHeartbeats 2000000 in
theorem second_center (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hv : D₁.supported (fun k : X.t ↦ (G₁ k).U))
    (B : Division.Model V₁ (fun k : X.t ↦ (G k).U) R₁ Y₁)
    (F : W.Subchart S₀ M₁ ((D₁.base V₁).comp (residue O)) (Division.repr Y₁) (Division.frames V₁ (fun k : X.t ↦ (G k).U)))
    (hu : ∀ H ∈ M₁.ideal.minimalPrimes, H = I₁) : F.Centered I₁ G₁ := by
  haveI := hO.residue
  haveI := hO.prime
  haveI := field_complete (ResidueField O)
  haveI : Finite (ResidueField (ResidueField O)) := Finite.of_surjective _ residue_surjective
  obtain ⟨β,hβ,g,hg⟩ := B.residue_line CA (residue O) hm hv
  let f := β.comp (MvPowerSeries.constantCoeff N.coords (D₁.Ring V₁))
  have hf : f.comp (MvPowerSeries.C N.coords (D₁.Ring V₁)) = β :=
    RingHom.ext fun a ↦ by rw [RingHom.comp_apply,show f = _ from rfl,
      RingHom.comp_apply,MvPowerSeries.constantCoeff_C]
  have hi : M₁.ideal ≤ RingHom.ker f := by rw [finite_ker]; exact M₁.proper
  refine F.endpoint CA hO hi (b₁ := g) (B₁ := fun k : X.t ↦ (G₁ k).U)
    (by rw [hf]; exact hg) ?_ ?_
  · rw [hf,← RingHom.comp_assoc,hβ,RingHom.id_comp]
    intro k
    obtain ⟨Y,hY⟩ := lift_matrix (G₁ k).U
    exact ⟨Y,hY,congrArg (GeneralLinearGroup.map (residue (ResidueField O))) hY.symm⟩
  intro I hI h _
  obtain ⟨P,hP,hPI⟩ := Ideal.exists_minimalPrimes_le h
  exact hu P hP ▸ hPI

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ThroughTriangle
section


/-! # Passage through the triangular branch between the two prescribed flags -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    [Fintype J] [DecidableEq J] {D₁ : X.Division P₁ J}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {V₁ : D₁.Chart (ResidueField O) 0}
    {R₁ : Reps L ι (ResidueField O)} {Y₁ : Division.Data V₁}
    [Finite Z] [Fintype (Polar.Cells P₁)]
    [IsNoetherianRing (D₁.Ring V₁)] [IsNoetherianRing (MvPowerSeries N.coords (D₁.Ring V₁))]
    {μ₁ : Z →* (D₁.Ring V₁)ˣ}
    {M₁ : Presentation N.words.B.w e₁ μ₁ N.run.seq.kernels N.words.m i}
    {E₁ : N.Compatible (LocalDatum.old Y₁ e₁ μ₁)}

variable {G₁ : T → Flags.Chart ι (ResidueField O)}
    {I₁ : Ideal (MvPowerSeries N.coords (D₁.Ring V₁))}


variable [Finite (ResidueField (D₁.Ring V₁))]
include Z₁ in
set_option maxHeartbeats 1650000 in
theorem through (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (hπ : maximalIdeal O = Ideal.span {π})
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hk : ∀ (k : D₁.mov) i j, P₀ i j → D₁.label k i = D₁.label k j)
    (hv : D₁.supported (fun k : X.t ↦ (G₁ k).U))
    (B : Division.Model V₁ (fun k : X.t ↦ (G k).U) R₁ Y₁)
    (F : W.Subchart S₀ M₁ ((D₁.base V₁).comp (residue O)) (Division.repr Y₁) (Division.frames V₁ (fun k : X.t ↦ (G k).U)))
    (he : E₁.Over ((D₁.base V₁).comp (residue O)) j)
    (hM : M₁.AtResidual (LocalDatum.old Y₁ e₁ μ₁).values (E₁.bar.comp N.run.v))
    (h₀ : ∀ s, residue _ (M₁.c s) = seed N.words.B.w (E₁.bar.comp N.run.v) s)
    (hJ : I₁ ∈ M₁.ideal.minimalPrimes)
    (hu : ∀ I ∈ M₁.ideal.minimalPrimes, I = I₁) :
    (W.family S₀).Leads W.old V.first.val (selectedBasis V G₁) w₁ := by
  obtain ⟨q,hq,heq⟩ := Z₁.on_chart hπ hl hm hk B F he hM h₀
  haveI := RingHom.ker_isPrime q
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hq
  have hle : I₁ ≤ RingHom.ker q := (hu _ hP).symm.le.trans hPQ
  refine F.leads hJ.1.1 hJ.1.2 ?_ (second_center hO CA hm hv B F hu)
  apply le_trans (Ideal.comap_mono hle)
  rw [RingHom.comap_ker,heq]
  exact Z₁.size

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
