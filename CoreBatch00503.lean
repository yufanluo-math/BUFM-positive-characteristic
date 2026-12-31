import CoreBatch00122
import CoreBatch00352
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import BUFM.TameCharpoly
import CoreBatch00499
import CoreBatch00256
import Mathlib.LinearAlgebra.Semisimple
import CoreBatch00312


-- Positive.TheSingleBlockAfterAPowerOfAnEndomorphism
section




/-! # The determinant removes the ambiguity of a root of unity -/
noncomputable section
namespace BUFM.Dwork
open Matrix Module SingleBlock Polynomial
universe u v
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m n : ℕ} {A : Module.End k V}

theorem block_before_the_power [IsAlgClosed k] {ι : Type u} [Fintype ι] (hcι : Fintype.card ι = n) (h : Long (A^m - 1)) (hd : A.det = 1)
    (hr : finrank k V = n) (hn : 0 < n) (hc : m.Coprime n) :
    A.charpoly = (X - 1)^n := by
  classical
  let b := (Module.finBasis k V).reindex (Fintype.equivFinOfCardEq (hcι.trans hr.symm)).symm
  let f := LinearMap.toMatrixAlgEquiv b
  let M := f A
  have he (i : ℕ) : (Matrix.toLin' M ^ m - 1)^i = 0 ↔ (A^m - 1)^i = 0 := by
    rw [order_matrix]
    dsimp only [M]
    rw [← map_pow,← map_one f,← map_sub,← map_pow,map_eq_zero_iff _ f.injective]
  have hs : Long (Matrix.toLin' M ^ m - 1) := by
    constructor
    · rw [he,finrank_pi,hcι,← hr]
      exact h.zero
    · intro i hi
      rw [finrank_pi,hcι,← hr] at hi
      exact mt (he i).mp (h.lower i hi)
  have hd' : M.det = 1 := (LinearMap.det_toMatrix b A).trans hd
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (hcι.symm ▸ hn)
  have hu := unipotent_charpoly hs hd' (by rw [hcι]; exact hc)
  rw [← LinearMap.charpoly_toMatrix A b]
  change M.charpoly = _
  rw [hu,one_poly,hcι]

end BUFM.Dwork

end

noncomputable section
namespace BUFM.Dwork
open Matrix Module SingleBlock Polynomial
universe u v
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m n : ℕ} {A : Module.End k V}

theorem det_from_the_single_root {ι : Type u} [Fintype ι] (hcι : Fintype.card ι = n)
    (hr : finrank k V = n)
    (h : A.charpoly = (X - 1)^n) : LinearMap.det A = 1 := by
  classical
  let b := (Module.finBasis k V).reindex (Fintype.equivFinOfCardEq (hcι.trans hr.symm)).symm
  have he : (LinearMap.toMatrix b b A).charpoly =
      (1 : Matrix ι ι k).charpoly := by
    rw [LinearMap.charpoly_toMatrix,one_poly,hcι,h]
  rw [← LinearMap.det_toMatrix b A,same_det he,Matrix.det_one]

end BUFM.Dwork

end
end


-- Positive.DeterminantInAnInjectiveFrameOfFullRank
section


/-! # Computing a determinant in a full frame -/
noncomputable section
namespace BUFM.Dwork
open Matrix Module SingleBlock Polynomial
universe u v
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m n : ℕ} {A : Module.End k V}

theorem det_via_a_frame {ι : Type u} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι k) (f : (ι → k) →ₗ[k] V) (hf : Function.Injective f)
    (hr : finrank k V = Fintype.card ι) (he : ∀ x, A (f x) = f (B *ᵥ x)) :
    LinearMap.det A = B.det := by
  let g := LinearEquiv.ofBijective f ⟨hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_pi k).trans hr.symm)).mp hf⟩
  have h : A = g.conj B.toLin' := by
    ext x
    obtain ⟨x,rfl⟩ := g.surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,toLin'_apply]
    exact he x
  rw [h]
  exact (LinearMap.det_conj _ g).trans (LinearMap.det_toLin' B)

end BUFM.Dwork

end
end


-- Positive.CharacteristicPolynomialOfAPicardLefschetzTurn
section



/-! # The unipotent characteristic polynomial -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.Pieces.Diamond
open Module
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
variable {Δ K V : Type u} [CommGroup Δ] [Fintype Δ] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {ρ : Δ →* Module.End K V}
    {χ : Δ →* Kˣ} {T : Module.End K V}
omit [CharZero K] in
/-- Characteristic polynomial of a unipotent operator on a specified
finite dimensional space. -/
theorem charpoly_of_deviation {J : Type u} [Fintype J] {n : ℕ}
    (hc : Fintype.card J = n) [FiniteDimensional K V]
    (hd : finrank K V = n) (hs : IsNilpotent (T-1)) :
    T.charpoly = (Polynomial.X - 1)^n := by
  classical
  let b := (Module.finBasis K V).reindex (Fintype.equivFinOfCardEq (hc.trans hd.symm)).symm
  let f := LinearMap.toMatrixAlgEquiv b
  have h : IsNilpotent (f T - 1) := by
    rw [← map_one f,← map_sub]
    exact hs.map f
  have hu := TameGeometry.unipotent h
  rw [add_sub_cancel,hc] at hu
  rw [← LinearMap.charpoly_toMatrix T b]
  exact hu
end BUFM.Control.Adeles.Pieces.Diamond

end
end


-- Positive.EquivalentSimpleRepresentationsHaveTheSameCopies
section


/-! # Images of intertwiners do not depend on a choice of model -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000
variable {A F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {T : CompactPoints A}
    {r : T.H →* Module.End F V} {s : T.H →* Module.End F W}
namespace Periods

variable {X Y Z : Irrep T.H F}

theorem Irrep.Equivalent.copies_le (h : X.Equivalent Y) : copies T Y ⊆ copies T X := by
  obtain ⟨u,hu⟩ := h
  rintro P ⟨f,hf,rfl⟩
  let g : maps (T:=T) X.r := ⟨f.val.comp u.toLinearMap,by
    intro a x
    exact (congrArg f.val (hu a x)).trans (f.prop a (u x))⟩
  refine ⟨g,?_,?_⟩
  · intro he
    apply hf
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := u.surjective x
    exact DFunLike.congr_fun he y
  · change LinearMap.range (f.val.comp u.toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr u.surjective)]

theorem Irrep.Equivalent.copies_eq (h : X.Equivalent Y) : copies T X = copies T Y :=
  Set.Subset.antisymm h.symm.copies_le h.copies_le

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.OneCommonAutomorphicImageDeterminesTheSimpleRepresentation
section


/-! # A common image in functions gives an intertwining isomorphism -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000
variable {A F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {T : CompactPoints A}
    {r : T.H →* Module.End F V} {s : T.H →* Module.End F W}
namespace Periods

variable {X Y Z : Irrep T.H F}

theorem common_copy {P : Submodule F (A → F)}
    (hx : P ∈ copies T X) (hy : P ∈ copies T Y) : X.Equivalent Y := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,he⟩ := hy
  let u := (LinearEquiv.ofInjective f.val (injective_map f hf)).trans
    ((LinearEquiv.ofEq _ _ he.symm).trans (LinearEquiv.ofInjective g.val (injective_map g hg)).symm)
  have hu (x : X.space) : g.val (u x) = f.val x := by
    let y : LinearMap.range g.val := (LinearEquiv.ofEq _ _ he.symm)
      (LinearEquiv.ofInjective f.val (injective_map f hf) x)
    exact congrArg Subtype.val ((LinearEquiv.ofInjective g.val (injective_map g hg)).apply_symm_apply y)
  refine ⟨u,fun a x ↦ injective_map g hg ?_⟩
  rw [hu,g.prop,f.prop,hu]

theorem copies_eq_iff (hx : distinguished T X) : copies T X = copies T Y ↔ X.Equivalent Y := by
  obtain ⟨P,hP⟩ := (copies_nonempty X).mpr hx
  exact ⟨fun h ↦ common_copy hP (h ▸ hP),fun h ↦ h.copies_eq⟩

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.AnIntrinsicSmallSetOfDistinguishedIsomorphismClasses
section


/-! # Smallness of the distinguished spectrum and enumeration by concrete subspaces -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000
variable {A F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {T : CompactPoints A}
    {r : T.H →* Module.End F V} {s : T.H →* Module.End F W}
namespace Periods

variable {X Y Z : Irrep T.H F}

/-- Each index records the whole set of copies of one simple representation.
No finiteness of multiplicities or of the set of indices is used. -/
def ClassesOn (T : CompactPoints A) (F : Type u) [Field F] : Type u :=
  {S : Set (Submodule F (A → F)) // ∃ X : Irrep T.H F, distinguished T X ∧ copies T X = S}

namespace ClassesOn

def index (h : distinguished T X) : ClassesOn T F := ⟨copies T X,X,h,rfl⟩

def models (T : CompactPoints A) (F : Type u) [Field F] : Catalogue T F (ClassesOn T F) where
  representation i := i.property.choose
  period i := i.property.choose_spec.1
  separate i j h := Subtype.ext
    (i.property.choose_spec.2.symm.trans (h.copies_eq.trans j.property.choose_spec.2))
  complete _ h := ⟨index h,
    (copies_eq_iff (index h).property.choose_spec.1).mp (index h).property.choose_spec.2⟩

theorem eq_iff (h : distinguished T X) (k : distinguished T Y) :
    index h = index k ↔ X.Equivalent Y :=
  Subtype.ext_iff.trans (copies_eq_iff h)

end ClassesOn

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.IsolatingThePivotRowAndMovingItsColumnIntoPosition
section


/-! # Make the pivot row diagonal and preserve the pivot column -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem clear_pivot_row (hs : isolatedAway s I) (hi : i ∈ I) (hl : l ∈ I)
    (hd : ∀ m ∈ I, ∃ x : P.O, s.val i m = s.val i l * x.val) :
    ∃ g : P.hyp ι, isolatedAway (s*g.val) I ∧
      (∀ b, b ≠ i → (s*g.val).val i b = 0) ∧
      (∀ a, (s*g.val).val a i = s.val a l) := by
  have ex (m : ι) : ∃ x : P.O, (m = l → x = 0) ∧ (m ∉ I → x = 0) ∧
      (m ∈ I → m ≠ l → s.val i m = s.val i l * x.val) := by
    by_cases hm : m ∈ I ∧ m ≠ l
    · obtain ⟨x,h⟩ := hd m hm.1
      exact ⟨x,fun e ↦ (hm.2 e).elim,fun e ↦ (e hm.1).elim,fun _ _ ↦ h⟩
    exact ⟨0,fun _ ↦ rfl,fun _ ↦ rfl,fun h hn ↦ (hm ⟨h,hn⟩).elim⟩
  choose c hc using ex
  let σ := Equiv.swap i l
  have hz : c l = 0 := (hc l).1 rfl
  refine ⟨clearColumns l c hz * flip P σ,hs.clear hi hl c hz (fun m ↦ (hc m).2.1),?_,?_⟩
  · intro b hb
    by_cases he : b ∈ I
    · have hn : σ b ≠ l := fun e ↦ hb (σ.injective (e.trans (Equiv.swap_apply_left i l).symm))
      rw [cleared_entry,sub_eq_zero]
      exact (hc _).2.2 (swap_in_set hi hl he) hn
    have e : σ b = b := Equiv.swap_apply_of_ne_of_ne hb (fun h ↦ he (h.symm ▸ hl))
    rw [cleared_entry,e,(hs b he i hb).2,(hc b).2.1 he]
    simp
  intro a
  rw [cleared_entry,show σ i = l from Equiv.swap_apply_left i l,hz]
  simp

end BUFM.Isobaric.Chamber

end
end


-- Positive.SimultaneousIntegralEliminationAtOnePivot
section



/-! # A single pivot separates both its row and its column -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem isolate_pivot (d : P.Valuation) (hs : isolatedAway s I) (hI : I.Nonempty) :
    ∃ i ∈ I, ∃ g h : P.hyp ι, isolatedAway (g.val * s * h.val) (I.erase i) := by
  obtain ⟨i,hi,l,hl,hp⟩ := rectangle_pivot d s hI
  obtain ⟨g,hg,hr,hc⟩ := clear_pivot_row hs hi hl (hp i hi)
  have he : ∀ a ∈ I, ∃ x : P.O,
      (trUnit (s*g.val)).val i a = (trUnit (s*g.val)).val i i * x.val := by
    intro a ha
    change ∃ x : P.O, (s*g.val).val a i = (s*g.val).val i i * x.val
    rw [hc,hc]
    exact hp a ha l hl
  obtain ⟨h,hh,hc',hr'⟩ := clear_pivot_row hg.tr hi hi he
  have hm := hh.shrink hc' (fun a ha ↦ (hr' a).trans (hr a ha))
  refine ⟨i,hi,trHyp h,g,?_⟩
  have ht := hm.tr
  rw [trUnit_mul,trUnit_twice,← mul_assoc] at ht
  exact ht

end BUFM.Isobaric.Chamber

end
end


-- Positive.IntegralDiagonalReductionByInductionOnTheRemainingIndices
section


/-! # Diagonal reduction by two changes of integral basis -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem integral_diagonal_reduction (d : P.Valuation) (hs : isolatedAway s I) :
    ∃ g h : P.hyp ι, isolatedAway (g.val * s * h.val) ∅ := by
  induction I using Finset.strongInductionOn generalizing s with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hI
    · exact ⟨1,1,by simpa using hs⟩
    obtain ⟨i,hi,a,b,ht⟩ := isolate_pivot d hs hI
    obtain ⟨g,h,hh⟩ := ih _ (Finset.erase_ssubset hi) ht
    exact ⟨g*a,b*h,by simpa only [Subgroup.coe_mul,mul_assoc] using hh⟩

end BUFM.Isobaric.Chamber

end
end


-- Positive.EveryLinearDoubleCosetContainsASymmetricMatrix
section


/-! # Transposition fixes every integral double coset -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem integral_symmetric_representative (d : P.Valuation) (s : GL ι P.F) :
    ∃ g h : P.hyp ι, trUnit (g.val * s * h.val) = g.val * s * h.val := by
  have he : isolatedAway s univ := fun a ha ↦ (ha (mem_univ _)).elim
  obtain ⟨g,h,ht⟩ := integral_diagonal_reduction d he
  refine ⟨g,h,Units.ext ?_⟩
  ext a b
  change (g.val * s * h.val).val b a = _
  by_cases hab : a = b
  · subst a
    rfl
  have haz := ht a (by simp) b hab
  exact haz.2.trans haz.1.symm

theorem transpose_preserves_double_cosets (d : P.Valuation) (s : GL ι P.F) :
    ∃ k l : P.hyp ι, trUnit s = k.val * s * l.val := by
  obtain ⟨g,h,he⟩ := integral_symmetric_representative d s
  rw [trUnit_mul,trUnit_mul] at he
  refine ⟨(trHyp h)⁻¹ * g,h * (trHyp g)⁻¹,?_⟩
  change trUnit s = ((trUnit h.val)⁻¹ * g.val) * s * (h.val * (trUnit g.val)⁻¹)
  rw [mul_assoc,mul_assoc,← mul_assoc s,← mul_assoc g.val,← mul_assoc g.val,← he]
  group

end BUFM.Isobaric.Chamber

end
end


-- Positive.PullingBackASmoothIrreducibleThroughAnIsomorphism
section


/-! # Invariance of smooth irreducibility under a topological group isomorphism -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000
variable {A F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {T : CompactPoints A}
    {r : T.H →* Module.End F V} {s : T.H →* Module.End F W}
namespace Periods

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace Irrep
variable (e : G ≃ₜ* H)

def pull (X : Irrep H F) : Irrep G F where
  space := X.space
  r := X.r.comp e.toMonoidHom
  simple N h := by
    apply X.simple N
    intro g
    obtain ⟨g,rfl⟩ := e.surjective g
    exact h g
  smooth x := by
    obtain ⟨U,hU⟩ := X.smooth x
    refine ⟨⟨U.toSubgroup.comap e.toMonoidHom,U.isOpen.preimage e.continuous⟩,?_⟩
    exact fun g h ↦ hU (e g) h

theorem pull_iff (X Y : Irrep H F) :
    (pull e X).Equivalent (pull e Y) ↔ X.Equivalent Y := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun g ↦ ?_⟩
    obtain ⟨g,rfl⟩ := e.surjective g
    exact hf g
  · rintro ⟨f,hf⟩
    exact ⟨f,fun g ↦ hf (e g)⟩

theorem double_pull (X : Irrep G F) :
    (pull e (pull e.symm X)).Equivalent X := by
  refine ⟨LinearEquiv.refl F X.space,fun g x ↦ ?_⟩
  change X.r (e.symm (e g)) x = X.r g x
  rw [e.symm_apply_apply]

end Irrep

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.TransportingTheCatalogueOfDistinguishedRepresentations
section



/-! # Invariant functionals and isomorphism classes under a change of presentation -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000
variable {A F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {T : CompactPoints A}
    {r : T.H →* Module.End F V} {s : T.H →* Module.End F W}
namespace Periods

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {B I : Type u} {S : CompactPoints B} (e : T.H ≃ₜ* S.H)
    (he : ∀ g, e g ∈ S.Γ ↔ g ∈ T.Γ)
include he in
theorem distinguished_pull (X : Irrep S.H F) (hx : distinguished S X) :
    distinguished T (Irrep.pull e X) := by
  obtain ⟨l,hl⟩ := hx
  exact ⟨⟨l.val,fun g hg x ↦ l.prop (e g) ((he g).mpr hg) x⟩,hl⟩

def Catalogue.pull (e : T.H ≃ₜ* S.H) (he : ∀ g, e g ∈ S.Γ ↔ g ∈ T.Γ)
    (D : Catalogue S F I) : Catalogue T F I where
  representation i := Irrep.pull e (D.representation i)
  period i := distinguished_pull e he _ (D.period i)
  separate i j h := D.separate i j ((Irrep.pull_iff e _ _).mp h)
  complete X hx := by
    have h' : ∀ g, e.symm g ∈ T.Γ ↔ g ∈ S.Γ := by
      intro g
      rw [← he,e.apply_symm_apply]
    obtain ⟨i,hi⟩ := D.complete _ (distinguished_pull e.symm h' X hx)
    exact ⟨i,((Irrep.pull_iff e _ _).mpr hi).trans (Irrep.double_pull e X)⟩

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.RelabellingTheSameCatalogueOfPeriodRepresentations
section


/-! # Change of the index type without changing any representative -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000
variable {A F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {T : CompactPoints A}
    {r : T.H →* Module.End F V} {s : T.H →* Module.End F W}
namespace Periods

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

def Catalogue.reindex {I J : Type u} (D : Catalogue T F J) (e : I ≃ J) : Catalogue T F I where
  representation i := D.representation (e i)
  period i := D.period (e i)
  separate i j h := e.injective (D.separate _ _ h)
  complete X hx := by
    obtain ⟨j,hj⟩ := D.complete X hx
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,hj⟩

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.InvariantComplementsInProductsOfTwoSemisimpleOperators
section


/-! # Semisimple endomorphisms on finite products -/
noncomputable section
namespace BUFM.LinearOperators
open Module
universe u v w
set_option maxHeartbeats 430000

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

theorem product {f : Module.End K V} {g : Module.End K W}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    Module.End.IsSemisimple (LinearMap.prodMap f g) := by
  rw [Module.End.isSemisimple_iff] at hf hg ⊢
  intro M hM
  let A := M.comap (LinearMap.inl K V W)
  let B := M.map (LinearMap.snd K V W)
  have ha : A ∈ f.invtSubmodule := by
    apply (Module.End.mem_invtSubmodule _).mpr
    intro x hx
    have hu : (f x, g 0) ∈ M := hM (show (x, (0:W)) ∈ M from hx)
    rw [map_zero] at hu
    exact hu
  have hb : B ∈ g.invtSubmodule := by
    apply (Module.End.mem_invtSubmodule _).mpr
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hM hz,rfl⟩
  obtain ⟨S,hS,hs⟩ := hf A ha
  obtain ⟨T,hT,ht⟩ := hg B hb
  refine ⟨S.prod T,?_,isCompl_iff.mpr ⟨?_,?_⟩⟩
  · apply (Module.End.mem_invtSubmodule _).mpr
    exact fun _ hx ↦ ⟨hS hx.1,hT hx.2⟩
  · apply Submodule.disjoint_def.mpr
    rintro ⟨x,y⟩ hx hy
    have he : y = 0 := Submodule.disjoint_def.mp ht.disjoint y ⟨_,hx,rfl⟩ hy.2
    subst y
    exact Prod.ext (Submodule.disjoint_def.mp hs.disjoint x hx hy.1) rfl
  rw [codisjoint_iff,eq_top_iff]
  rintro ⟨x,y⟩ _
  obtain ⟨b,⟨z,hz,rfl⟩,t,h₁,he⟩ := Submodule.mem_sup.mp
    (show y ∈ B ⊔ T from ht.sup_eq_top.symm ▸ Submodule.mem_top)
  obtain ⟨a,h₂,s,h₃,hd⟩ := Submodule.mem_sup.mp
    (show x - z.1 ∈ A ⊔ S from hs.sup_eq_top.symm ▸ Submodule.mem_top)
  refine Submodule.mem_sup.mpr ⟨z + (a,0),M.add_mem hz h₂,(s,t),⟨h₃,h₁⟩,Prod.ext ?_ ?_⟩
  · change z.1 + a + s = x
    rw [add_assoc,hd,add_sub_cancel]
  · change z.2 + 0 + t = y
    rw [add_zero]
    exact he

end BUFM.LinearOperators

end
end


-- Positive.TwistingSmoothSectionsByACharacterOfTheWholeGroup
section


/-! # Twisting an induced function by a character of the ambient group -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} 

variable (χ : G →* Fˣ) (hχ : IsOpen (χ.ker : Set G))
    (σ : P →* Module.End F V)
    (h : ∀ p : P, ∀ y, σ p y = (χ p.val).val • ρ p y)

def twistSection (hχ : IsOpen (χ.ker : Set G))
    (h : ∀ p : P, ∀ y, σ p y = (χ p.val).val • ρ p y) :
    smoothVectors ρ →ₗ[F] smoothVectors σ where
  toFun f := ⟨fun g ↦ (χ g).val • f.val g,by
    intro p g
    dsimp only
    rw [map_mul,Units.val_mul,f.prop.1, h,map_smul,smul_smul],by
    filter_upwards [f.prop.2,hχ.mem_nhds χ.ker.one_mem] with t ht h₁
    intro g
    rw [map_mul,show χ t = 1 from h₁,mul_one,ht]⟩
  map_add' f g := Subtype.ext (funext fun t ↦ smul_add (χ t).val (f.val t) (g.val t))
  map_smul' a f := Subtype.ext (funext fun t ↦ smul_comm (χ t).val a (f.val t))

include hχ h
omit [IsTopologicalGroup G] in
theorem twistSection_injective : Function.Injective (twistSection χ σ hχ h) := by
  intro f g he
  apply Subtype.ext
  apply funext
  intro t
  have H := congrFun (congrArg Subtype.val he) t
  exact smul_right_injective _ (χ t).ne_zero H

theorem twistSection_equivariant (g : G) (f : smoothVectors ρ) :
    twistSection χ σ hχ h ((χ g).val • translate ρ g f) =
      translate σ g (twistSection χ σ hχ h f) := by
  apply Subtype.ext
  apply funext
  intro t
  change (χ t).val • (χ g).val • f.val (t*g) = (χ (t*g)).val • f.val (t*g)
  rw [map_mul,Units.val_mul,smul_smul]

end BUFM.Jacquet.Parabolic

end
end


-- Positive.AGroupEmbeddingIntoInductionAfterAScalarTwist
section


/-! # Twisting an intertwining injection when the two actions are specified separately -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} 

theorem twist_injection (r r' : G →* Module.End F W)
    (χ : G →* Fˣ) (hχ : IsOpen (χ.ker : Set G))
    (σ : P →* Module.End F V)
    (he : ∀ g x, r' g x = (χ g).val • r g x)
    (h : ∀ p : P, ∀ y, σ p y = (χ p.val).val • ρ p y)
    (f : W →ₗ[F] smoothVectors ρ) (hf : Function.Injective f)
    (ht : ∀ g x, f (r g x) = translate ρ g (f x)) :
    ∃ j : W →ₗ[F] smoothVectors σ, Function.Injective j ∧
      ∀ g x, j (r' g x) = translate σ g (j x) := by
  let u := twistSection (ρ:=ρ) χ σ hχ h
  have hu : Function.Injective u := twistSection_injective (ρ:=ρ) χ hχ σ h
  refine ⟨u.comp f,hu.comp hf,?_⟩
  intro g x
  rw [he,LinearMap.comp_apply,map_smul,ht,LinearMap.comp_apply]
  exact twistSection_equivariant (ρ:=ρ) χ hχ σ h g (f x)

end BUFM.Jacquet.Parabolic

end
end
