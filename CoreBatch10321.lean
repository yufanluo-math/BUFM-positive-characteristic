import CoreBatch10311
import CoreBatch10315
import CoreBatch10282
import CoreBatch10314
import CoreBatch10307
import CoreBatch10304
import CoreBatch10274
import CoreBatch10269


-- Positive.FermatComparisonData
section




/-! # Comparison with a common Fermat isocrystal before ordering or Tate twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000

/-- The full Fermat isocrystal, its rank-one comparisons and the
filtered comparison of the lift in arbitrary Frobenius coordinates.
No ordering of the slopes or of the Hodge degrees is specified. -/
structure SpecialComparison (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (T : G →* GL ι E) where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : Eˣ
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  q : ℕ
  ν : Slope E q
  phi : FermatPhi (labels D e) E
  hodge : ∀ x, Variation (labels D e) (RingHom.id E) (f x ζ) ξ.val
  lines : ∀ t, LineComparison S ν (phi.α t) (fun x ↦ (hodge x).origin t)
  compare : ∀ (F : Dwork.DualPair.Integral.Frame phi.projector ι) (a : ι → E),
    phi.Φ * F.U = F.U * diagonal a →
    ∀ d : ι ≃ Fin (Fintype.card ι),
      ∃ B : TwistedComparison S ν (a ∘ d.symm) T,
        ∀ x j, finrank E ((B.F x).D j) = (hodge x).dimensionAt j

attribute [instance] SpecialComparison.field SpecialComparison.fin

namespace SpecialComparison
variable (X : SpecialComparison p e T)

theorem label_exists (x : X.S) :
    ∃ a : (ZMod D.m)ˣ, X.f x X.ζ = X.ξ.val ^ a.val.val := by
  have hx := IsPrimitiveRoot.coe_units_iff.mpr X.hx
  have hp := X.hz.map_of_injective (X.f x).injective
  obtain ⟨i,hi,he⟩ := hx.eq_pow_of_pow_eq_one hp.pow_eq_one
  have hd := (hx.pow_iff_coprime D.positive i).mp (he.symm ▸ hp)
  exact ⟨ZMod.unitOfCoprime i hd,by rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hi,he]⟩

def index (x : X.S) := (X.label_exists x).choose

theorem relative (x : X.S) : X.f x X.ζ = X.ξ.val ^ (X.index x).val.val :=
  (X.label_exists x).choose_spec

end SpecialComparison

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.SmoothCrystallineFibre
section






/-! # One smooth comparison and the common special fibre before taking projector images -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

/-- A single special-fibre isocrystal with the two filtrations at zero
and at the lift. The splitting of the latter need not preserve Frobenius. -/
structure CommonFibre (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (E : Type u) [Field E] where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : Eˣ
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  q : ℕ
  ν : Slope E q
  residue : ∃ f : ℕ, f ≠ 0 ∧ q = p ^ f
  full : FullFrobenius (labels D e) E
  hodge : ∀ x, Variation (labels D e) (RingHom.id E) (f x ζ) ξ.val
  origin : Origin.Whole p ν full.scalars (fun x ↦ (hodge x).origin)
  lift : ∀ x, Eigenframe (full.a.comp (symmetry (labels D e) E).subtype) (RingHom.id E)
    (hodge x).b

attribute [instance] CommonFibre.field CommonFibre.fin

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ProjectorsInCrystallineComparison
section


/-! # Functoriality of crystalline comparison for equivariant summands -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

abbrev onCrystal := X.full.a.comp (symmetry (labels D e) E).subtype

/-- The action of an element of the group algebra in either realization. -/
def combination {H : Type u} [CommGroup H] [Fintype H]
    (a : H →* Matrix W W E) (c : E) (l : H → E) := c • ∑ z, l z • a z

/-- Comparison with the Tate twist in split coordinates, for the image
of any common projector. Both frames, the representation on the image
and the Frobenius coordinates are universally quantified. -/
def comparison (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ U : UnderlyingComparison B X.ν (Periods.diag _ a) 0 (fun _ (_ : PUnit.{u+1}) ↦ 1),
      Nonempty (ExactPeriods U
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V))
        (fun _ _ _ ↦ True))

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.EquivariantCrystalInAnEigenbasis
section



/-! # Equivariant crystalline comparison in one rational eigenbasis -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
/-- The projected, twisted period module with its full comparison,
its coefficients and the inverse functor on crystalline subobjects. -/
def crystalline (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ (C : Period B X.ν) (D₀ : C.Compatible (Periods.diag _ a))
      (Y : CrystalBasis C D₀), C.forget.WeaklyAdmissible ⊤ ∧
      Nonempty (Y.Inverse
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V)))

theorem crystalline.comparison {X : CommonFibre p e E} (h : X.crystalline u r ε) :
    X.comparison u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  obtain ⟨C,D₀,Y,hw,⟨Z⟩⟩ := h c l P F V hV d k a ha B hB
  exact ⟨Y.comparison hw,⟨Y.periods hw Z rfl⟩⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ComparingOneCrystallineComponent
section



/-! # Projected crystalline comparison on a single component -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
/-- Choose a component of the unramified splitting and use the
crystalline equivalence over a sufficiently large finite field extension. -/
def component (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ (C : Period B X.ν) (D₀ : C.Compatible (Periods.diag _ a))
      (Y : Weil.Splitting.Component C D₀), C.forget.WeaklyAdmissible ⊤ ∧
      Nonempty (Y.Correspondence
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V)))

theorem component.crystalline {X : CommonFibre p e E} (h : X.component u r ε) :
    X.crystalline u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  obtain ⟨C,D₀,Y,hw,⟨Z⟩⟩ := h c l P F V hV d k a ha B hB
  exact ⟨C,D₀,Y.crystal,hw,⟨Z.inverse.crystal⟩⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheUsualDegreeTestAtTheFermatReduction
section



/-! # The crystalline component at the actual residue degree -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
/-- Choose a component of the unramified splitting and use the
crystalline equivalence over a sufficiently large finite field extension. -/
def gradedAtFermat (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ (C : Period B X.ν) (D₀ : C.Compatible (Periods.diag _ a))
      (Y : Weil.Splitting.Component C D₀), X.q = p ^ C.f ∧ C.weakAt p ⊤ ∧
      Nonempty (Y.Graded p
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V)))

theorem gradedAtFermat.component {X : CommonFibre p e E} (h : X.gradedAtFermat u r ε) :
    X.component u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  obtain ⟨C,D₀,Y,hq,hw,⟨Z⟩⟩ := h c l P F V hV d k a ha B hB
  exact ⟨C,D₀,Y,(C.weakAt_iff hq ⊤).mp hw,⟨Z.comparison hq⟩⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.FullFermatToOrdered
section


/-! # Putting Frobenius scalars and the filtration in one order -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000

namespace SpecialComparison
variable (X : SpecialComparison p e T)

def scalar (i : ι) : E := X.phi.α ((admissible D e).row i)

theorem origin_weight (x : X.S) (i : ι) :
    (X.hodge x).origin ((admissible D e).row i) = katzWeight (X.index x) (labels D e) i :=
  first_degree_eq (admissible D e) i (X.hz.map_of_injective (X.f x).injective)
    (IsPrimitiveRoot.coe_units_iff.mpr X.hx) (X.relative x) ((X.hodge x).degree _)

def on_line (i : ι) : LineComparison X.S X.ν (X.scalar i)
    (fun x ↦ katzWeight (X.index x) (labels D e) i) := by
  have he := funext fun x ↦ X.origin_weight x i
  rw [← he]
  exact X.lines _

variable [CharZero E]

theorem ordered (d : ι ≃ Fin (Fintype.card ι)) (k : ℤ)
    (hd : ∀ x i, katzWeight (X.index x) (labels D e) i + k = (d i).val) :
    ∃ B : TwistedComparison X.S X.ν (X.scalar ∘ d.symm) T,
      ∀ x (j : ℕ), finrank E ((B.F x).D (j - k)) = Fintype.card ι - j := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [rank_eq e];have := D.n_pos;omega)
  obtain ⟨F,hF⟩ := X.phi.frame_ordered (admissible D e) X.hx
  obtain ⟨B,hB⟩ := X.compare F X.scalar hF d
  refine ⟨B,fun x j ↦ ?_⟩
  rw [hB]
  exact (X.hodge x).shifted (admissible D e) (RingHom.id E).injective X.hx
    (FermatPhi.denominator_spec (labels D e) E) (X.hz.map_of_injective (X.f x).injective)
    (IsPrimitiveRoot.coe_units_iff.mpr X.hx) (X.relative x) d k (hd x) j

end SpecialComparison

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.FilteredFermatDescent
section


/-! # Comparison after the common Tate shift on a split local field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000

namespace SpecialComparison
variable (X : SpecialComparison p e T) [CharZero E]

def normalized : FermatReduction p e T where
  L := X.L
  S := X.S
  base := X.base
  κ := X.κ
  inj := X.inj
  f := X.f
  over := X.over
  ζ := X.ζ
  ξ := X.ξ.val
  hz := X.hz
  hx := IsPrimitiveRoot.coe_units_iff.mpr X.hx
  χ := X.index
  indices := X.relative
  q := X.q
  ν := X.ν
  α := X.scalar
  nonzero _ := X.phi.nonzero _
  lines := X.on_line
  crystal d hd := by
    let k := shift (filtrationIndex (X.index X.base)) (labels D e)
    obtain ⟨B,hB⟩ := X.ordered d k hd
    let U := fun x ↦ (B.F x).shifted k (hB x)
    refine ⟨U,B.comparison k _ ?_ U (fun _ _ ↦ rfl)⟩
    intro i
    rw [byIndex,dif_pos i.isLt]
    rfl

end SpecialComparison

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.FilteredImageOfComparison
section


/-! # Recovering filtered comparison in the prescribed character and twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}
open Dwork.DualPair

abbrev etalePart (u : symmetry (labels D e) E →* Matrix W W E) :=
  part u (select (labels D e) E) (FermatPhi.denominator (labels D e) E)

def adapted (h : X.comparison u r ε) (P : Integral.Frame (etalePart u) ι)
    (hv : ∀ g, r g * P.U = P.U * (T g).val)
    (F : Integral.Frame (etalePart X.onCrystal) ι) (z : ι → E)
    (he : X.full.Φ.val * F.U = F.U * diagonal z) (d : ι ≃ Fin (Fintype.card ι)) :
    TwistedComparison X.S X.ν (z ∘ d.symm) T where
  F x := Graded.filtration (X.lift x) (X.hodge x).w F.U d
  comparison k a ha B hB := by
    have hf : ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) := by
      rw [Matrix.smul_mul,he]
      ext i j
      rw [Matrix.smul_apply,mul_diagonal,mul_diagonal,ha,Function.comp_apply,
        d.symm_apply_apply,smul_eq_mul,mul_comm,mul_assoc]
    obtain ⟨U,⟨V⟩⟩ := h (FermatPhi.denominator (labels D e) E)
      (fun g ↦ (select (labels D e) E g⁻¹).val) P F T hv d k a hf B hB
    exact ⟨⟨ε ^ (-k),U,V⟩⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ComparisonOnMovingPart
section


/-! # The comparison required by ordinarity from the full special fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}
open Dwork.DualPair

def projected [CharZero E] (h : X.comparison u r ε) (P : Integral.Frame (etalePart u) ι)
    (hv : ∀ g, r g * P.U = P.U * (T g).val) : SpecialComparison p e T where
  L := X.L
  S := X.S
  base := X.base
  κ := X.κ
  inj := X.inj
  f := X.f
  over := X.over
  ζ := X.ζ
  ξ := X.ξ
  hz := X.hz
  hx := X.hx
  q := X.q
  ν := X.ν
  phi := X.full.isocrystal X.hx
  hodge := X.hodge
  lines := X.origin.blocks.line (X.full.nonzero X.hx)
  compare F a ha d := by
    refine ⟨X.adapted h P hv F a ha d,fun x j ↦ ?_⟩
    exact Graded.filtered_dimension (X.lift x) (X.hodge x).w
      (FermatPhi.denominator_spec (labels D e) E)
      (χ := select (labels D e) E) F d j

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CoefficientProjectorTransport
section



/-! # Base change of the diagonal projector to the crystalline coefficient field -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

variable {r : symmetry s O →* Matrix W W O}

def overField (r : symmetry s O →* Matrix W W O) (f : O →+* E)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) :=
  scalarAction (matchGroup s (fraction_root f hf hx) hx) f r

theorem projector_field [CharZero E] (f : O →+* E) (hf : Function.Injective f)
    {c : O} (hc : c * (Fintype.card (symmetry s O) : O) = 1) :
    part (overField r f hf hx) (select s E) (FermatPhi.denominator s E) =
      f.mapMatrix (part r (select s O) c) := by
  let a := overField r f hf hx
  have he := change_projector (MulEquiv.refl (symmetry s E)) (RingHom.id E)
    a (select s E) (FermatPhi.denominator_spec s E)
  rw [RingHom.mapMatrix_id,RingHom.id_apply] at he
  rw [← change_projector (matchGroup s (fraction_root f hf hx) hx) f _ _ hc,
    character_match (fraction_root f hf hx) hx (j := RingHom.id E) (f := f) rfl]
  exact he.symm

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TheSameFermatDegreesAtAllEmbeddingsOfASplitPrime
section



/-! # The Hodge degrees of every Fermat character at a split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

/-- A single special-fibre isocrystal with the two filtrations at zero
and at the lift. The splitting of the latter need not preserve Frobenius. -/
structure PrimeFibre (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (E : Type u) [Field E] where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : Eˣ
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  q : ℕ
  ν : Slope E q
  full : FullFrobenius (labels D e) E
  hodge : ∀ x, Variation (labels D e) (RingHom.id E) (f x ζ) ξ.val
  origin : Origin.PrimeLines p ν full.scalars (hodge base).origin
  lift : ∀ x, Eigenframe (full.a.comp (symmetry (labels D e) E).subtype) (RingHom.id E)
    (hodge x).b

attribute [instance] PrimeFibre.field PrimeFibre.fin

namespace PrimeFibre
variable (X : PrimeFibre p e E)

omit [DecidableEq ι] in
theorem degrees (hd : D.m ∣ p-1) (s : X.S)
    (j : Characters (Slots (labels D e)) D.m) :
    (X.hodge X.base).origin j = (X.hodge s).origin j := by
  obtain ⟨α,hα,eα⟩ := (X.hodge X.base).degree j
  obtain ⟨β,hβ,eβ⟩ := (X.hodge s).degree j
  have h := X.hz.map_of_injective (X.f X.base).injective
  have he : α = β := by
    funext i
    apply ZMod.val_injective
    apply h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hα,split_images hd X.inj X.hz (X.over X.base s),hβ]
  rw [eα,eβ,he]

def common (hd : D.m ∣ p-1) : CommonFibre p e E where
  L := X.L
  S := X.S
  base := X.base
  κ := X.κ
  inj := X.inj
  f := X.f
  over := X.over
  ζ := X.ζ
  ξ := X.ξ
  hz := X.hz
  hx := X.hx
  q := X.q
  ν := X.ν
  residue := ⟨X.origin.f,X.origin.positive.ne',X.origin.residue⟩
  full := X.full
  hodge := X.hodge
  origin := X.origin.whole (X.degrees hd)
  lift := X.lift

end PrimeFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.BoundsAndDivisibilityForEachRelabelledFermatCharacter
section


/-! # Degrees of relabelled Fermat characters before projection -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


variable {ω η : E} {t : Characters (Slots s) m} {d : Slots s → ZMod m}

omit [DecidableEq ι] in
theorem geometric_labels (hω : IsPrimitiveRoot ω m) (hη : IsPrimitiveRoot η m)
    (hd : ∀ j, ω ^ (d j).val = η ^ (t.val j).val) :
    (∀ j, d j ≠ 0) ∧ m ∣ ∑ j, (d j).val := by
  have hm : 0 < m := NeZero.pos m
  constructor
  · intro j hj
    have he := hd j
    rw [hj,ZMod.val_zero] at he
    exact (ZMod.val_ne_zero _).mpr (t.prop.1 j) (hη.pow_inj (ZMod.val_lt _) hm (by simpa using he.symm))
  have eq : m ∣ ∑ j, (t.val j).val := by
    rw [← CharP.cast_eq_zero_iff (ZMod m) m]
    simpa only [Nat.cast_sum,ZMod.natCast_zmod_val] using t.prop.2
  rw [← hω.pow_eq_one_iff_dvd]
  rw [← hη.pow_eq_one_iff_dvd] at eq
  rw [← Finset.prod_pow_eq_pow_sum] at eq ⊢
  exact (Finset.prod_congr rfl (fun i _ ↦ hd i)).trans eq

omit [DecidableEq ι] in
theorem degree_bounds (hs : Function.Injective s) (hω : IsPrimitiveRoot ω m)
    (hη : IsPrimitiveRoot η m) {b : ℤ} (he : first_degree ω η t b) :
    0 ≤ b ∧ b ≤ (m:ℤ)-2 := by
  obtain ⟨d,hd,rfl⟩ := he
  obtain ⟨hn,_⟩ := geometric_labels hω hη hd
  have hm : 0 < (m:ℤ) := by exact_mod_cast NeZero.pos m
  have h₁ : 1 ≤ (∑ j, ((d j).val : ℤ)) / m := by
    rw [Int.le_ediv_iff_mul_le hm,one_mul]
    calc
      _ = ∑ _ : Slots s, (1:ℤ) := by simp [slot_count hs]
      _ ≤ _ := Finset.sum_le_sum (fun j _ ↦ by
        have := (ZMod.val_ne_zero _).mpr (hn j)
        omega)
  have h₂ : (∑ j, ((d j).val : ℤ)) / m ≤ (m:ℤ)-1 := by
    apply Int.ediv_le_of_le_mul hm
    calc
      _ ≤ ∑ _ : Slots s, ((m:ℤ)-1) := Finset.sum_le_sum (fun j _ ↦ by
        have := ZMod.val_lt (d j)
        omega)
      _ = _ := by simp [slot_count hs, mul_comm,mul_sub]
  omega

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.OddFromReal
section



/-! # From the symplectic point over a totally real field to the odd case -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]


open OrderedFlag
variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

include E₀ in
theorem odd_from_real (G : Correspondence A₀) (D₀ : SymplecticSpecialization A₀)
    (hp : p ≠ 2) (hn : 2 ≤ n) (hc : RealLift φ c) (hF : Module.finrank ℚ F = 1) :
    OddFibre A₀.polarized.models Y := by
  letI := matrixOrder (doubles V)
  obtain ⟨a,b⟩ := rational_rank (V := V) hn
  have h₂ : 2 ≤ Fintype.card (doubles V) := by obtain ⟨i,hi⟩ := b; omega
  obtain ⟨hl,hm,hJ,hd⟩ := Y.rational_target hc hp
  rw [rational_multiplier] at hm
  obtain ⟨B,hB,hg,hb⟩ := Y.odd_avoidance
  have H := D₀ p hp F hF (doubles V) (ResidueField U.D.D) a b (rationalBar P c)
    (rationalForm P c) hl hm hJ hd B hB hg
  cases H with
  | point W hr hw κ f h roots large w J u he ha hrep hform j T ht hs Z hT =>
    obtain ⟨N,_,_,_,_,_,Q,hi,hD,hQ,heps⟩ := hb _ W hw
    obtain ⟨hcm,E,_,e,h₀⟩ := ht.over_CM E₀ G hT hs Z h₂ Q hr hi hD
    exact .point (e := e) (w := w) (J := J) hr hi hD hQ heps
      ⟨f,large,κ,h,roots⟩ ⟨he,ha,u,hrep,hform⟩ h₀ hcm


end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.JointTraceSystems
section



/-! # Joint reduction with odd symplectic and dyadic Frobenius inputs -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization

def DyadicTraceFibres (A₀ : Spectra.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        DyadicTraceFibre A₀ Y



variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (A : SymplecticSpecialization A₀) (B : DyadicTraceFibres A₀)
    (G : OddLevels A₀.polarized.models E) (H : DyadicLevels A₀.polarized.models E)

include C E A in
theorem odd_of_traces : OddFibres A₀.polarized.models := by
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
  exact Y.odd_from_real A₀ E C A hp hn hc hF

include L T C A B G H

theorem torsion_of_systems : Torsion.{u,u} := by
  have ho := odd_of_traces E A₀ C A
  apply torsion_of_points E L T
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact OddFibre.supply Y A₀.polarized.models E hp hn hc hf (G p n hp hn F hF hf φ c hc U V P Y)
      (ho p n hp hn F hF hf φ c hc U V P Y)
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact DyadicTraceFibre.supply A₀ E hp hf C (H p n hp hn F hF hf φ c hc U V P Z hi hr Y)
    (B p n hp hn F hF hf φ c hc U V P Z hi hr Y)

theorem away_of_systems : Unramified.{u,u} :=
  away (torsion_of_systems E L T A₀ C A B G H)

end BUFM.PositiveBG

end
end
