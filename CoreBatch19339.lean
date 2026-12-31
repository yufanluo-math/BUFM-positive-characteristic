import CoreBatch19338


-- CofinalMatch
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open OrdinaryDual OrdinaryDual.OrdinaryPair PlaceRing Cuspidal Cuspidal.LocalWD
open BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential
variable {E₀ : BUFM.FrameAll.BUFM.PositiveBG.ArtinInputs.{u}}
    {W : LocalWD.Polar.Spectra.{u}} {Φ₁ : RationalTheory.{u}}
    {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁} {H₁ : BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.OrdinaryAttachment E₀ W U D₀}

theorem extends_imaginary [Algebra N K] (h : Nonreal N) : Nonreal K := by
  intro z
  obtain ⟨x,hx⟩ := h (z.comp (algebraMap N K))
  exact ⟨algebraMap N K x,hx⟩

theorem readWith (t : BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential.CMTheorem Φ₁ H₁)
    (m : W.catalogue.Spherical) :
    Precise Φ₁.rings (BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Catalogue.intrinsic W.catalogue E₀).data.forms := by
  intro p hp L N E ι fL nL fN nN u fE zE cE fi li V zV Q κ j r d h C hf hg e
  let F := BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Catalogue.intrinsic W.catalogue E₀
  have h' := t h.cm.real h.cm.imaginary h.cm.degree h.pos h.odd h.rank h.root h.lc
    h.finite (local_coefficients κ j h.alg) h.sign h.dual h.simple h.periods
    h.regular h.lines C hf hg e
  cases h' with
  | over K hz π a hp hw X hx =>
    obtain ⟨J,hJ⟩ := paired_conjugation hp
    have hg := good_from_isomorphism (BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential.attachedCM.local_comparison H₁ e hp hw) X hx
    let Z := FieldView.fromSubfield K
    obtain ⟨A,_,_,_,_,Y,T,ha,hd,hs⟩ := Q.cm_square Z h.cm.real h.cm.imaginary hJ
    have hz' : Z.subfield.fieldRange ⊓ C = ⊥ := by rw [FieldView.natural_range,hz]
    refine .extend Y Z T ⟨ha,extends_imaginary h.cm.imaginary,hd⟩ hs hz' ?_
    intro H _ _ _ Q' h₁
    exact ⟨_,_,(F.cm_iff Q' _ _).mpr ⟨h₁,BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential.paired_read hp hw E₀ m⟩,
      BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential.good_read hg E₀⟩

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open OrdinaryDual OrdinaryDual.OrdinaryPair PlaceRing Cuspidal Cuspidal.LocalWD
open BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential
variable {E₀ : BUFM.FrameAll.BUFM.PositiveBG.ArtinInputs.{u}}
    {W : LocalWD.Polar.Spectra.{u}} {Φ₁ : RationalTheory.{u}}
    {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁} {H₁ : BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.OrdinaryAttachment E₀ W U D₀}

def Reindex (B : Form.Catalogue.{u}) : Prop :=
  ∀ {N L ι : Type u} [Field N] [NumberField N] [Field L] [NumberField L]
    [Algebra L N] [Fintype ι] [LinearOrder ι] {Q : FieldView L N} {π : ParameterData N ι B.C}
    {a b : (N →ₐ[ℚ] B.C) → ι → ℤ}, B.cm Q π a → Hodge.SameWeights a b → B.cm Q π b

theorem labels_permute {X : Cusps K n} {π : X.Rep}
    {a b : (K →ₐ[ℚ] Cplx.{u}) → ι → ℤ} (ha : X.labels π a) (hs : Hodge.SameWeights a b) :
    X.labels π b := by
  intro s
  obtain ⟨σ,hσ⟩ := hs s
  obtain ⟨hi,e,he⟩ := ha s
  refine ⟨fun x y h ↦ σ.injective (hi ((hσ x).trans (h.trans (hσ y).symm))),σ.trans e,?_⟩
  intro i
  rw [Equiv.trans_apply,he,hσ]

theorem reindex (X : LocalWD.Catalogue.{u}) (E₀ : BUFM.FrameAll.BUFM.PositiveBG.ArtinInputs.{u}) :
    Reindex (BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Catalogue.intrinsic X E₀).data.forms := by
  let F := BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Catalogue.intrinsic X E₀
  intro N L ι _ _ _ _ _ _ _ Q π a b h hs
  obtain ⟨T,t,u,v,w⟩ := (F.cm_iff Q _ _).mp h
  exact (F.cm_iff Q _ _).mpr ⟨T,t,u,labels_permute (X:=X.cusps N _) v hs,w⟩

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

variable [Algebra N K] [Algebra A K] {T₁ : FieldView A K}

theorem Input.matching (h : Input Φ Q κ j r d₀) (Z : FieldView N K)
    (c : ∀ (H : Type u) [Field H] [NumberField H], Chebotarev H)
    (van : Hodge.TateVanishing.{u}) (w : Potential.Attachment B) (hr : Reindex B)
    (hp : B.cm Q π a) (hm : Seed.MatchesAtGood (B := B) π e r)
    (g : Input Φ T₁ κ j (r.comp Z.emb) d₀ ∧
      ∃ τ b, B.cm T₁ τ b ∧ Seed.MatchesAtGood (B:=B) τ e (r.comp Z.emb)) :
    ∃ τ, B.cm T₁ τ (a ∘ Relative.lower N) ∧ seed Φ B T₁ τ (a ∘ Relative.lower N) ∧
      ExtendsValues π τ := by
  obtain ⟨gg,τ,b,ht,ht'⟩ := g
  exact ⟨τ,hr ht (h.both gg c van w hp hm ht ht'),gg.tagged ht' _,h.first Z hm ht'⟩

end AfterPotential
end BUFM.PositiveBG
end



end


-- CofinalTwice
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

theorem lift_real (h : RealBase A) : ∃ (φ : A →+* ℂ) (x : GK A), RealLift φ x := by
  have hw : 0 < Fintype.card (A →+* ℂ) := by
    rw [NumberField.Embeddings.card]
    exact finrank_pos
  obtain ⟨φ⟩ := Fintype.card_pos_iff.mp hw
  exact ⟨φ,real_at (h φ)⟩

theorem one_of_two [Algebra L A] (h : CM Q) (Y : FieldView L A) (hr : RealBase A)
    (g : GK L) : ∃ (x : GK A) (y : GK N), Y.emb x * Q.emb y = g := by
  obtain ⟨φ,c,hc⟩ := lift_real hr
  have he := FieldView.negative (V':=Q) h.degree h.imaginary (Y.descends_real hc)
  let δ := Q.quadratic h.degree
  suffices ∃ x, δ ((Y.emb x)⁻¹ * g) = 1 by
    obtain ⟨x,hx⟩ := this
    have hy : (Y.emb x)⁻¹ * g ∈ Q.emb.range := by
      rw [← FieldView.quadratic_kernel (V':=Q) h.degree]
      exact hx
    obtain ⟨y,hy⟩ := hy
    exact ⟨x,y,by rw [hy,mul_inv_cancel_left]⟩
  rcases Int.units_eq_one_or (δ g) with hu | hu
  · exact ⟨1,by simpa using hu⟩
  · change δ (Y.emb c) = -1 at he
    exact ⟨c,by rw [map_mul,map_inv,he,hu];simp⟩

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

theorem disjoint_real (h : CM Q) (hf : FiniteDimensional L C) (hg : IsGalois L C) :
    ∃ D : AlgebraicField N, FiniteDimensional N D ∧ IsGalois N D ∧
      ∀ {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
        [Algebra L A] [Algebra N K] [Algebra A K]
        (Y : FieldView L A) (Z : FieldView N K) (T : FieldView A K),
        RealBase A → (∀ g, Q.emb (Z.emb g) = Y.emb (T.emb g)) →
        Z.subfield.fieldRange ⊓ D = ⊥ → Y.subfield.fieldRange ⊓ C = ⊥ := by
  let R := C.fixingSubgroup.comap Q.emb
  have hn : C.fixingSubgroup.Normal := by infer_instance
  haveI hr : R.Normal := by unfold R;infer_instance
  have ho : IsOpen (R : Set (GK N)) := ((isOpen_iff_finite C).mpr hf).preimage Q.continuous
  obtain ⟨hd,hg'⟩ := finite_galois ho hr
  refine ⟨_,hd,hg',?_⟩
  intro A K _ _ _ _ _ _ _ Y Z T ha hs hz
  apply Y.field_intersection
  intro g
  obtain ⟨x,y,rfl⟩ := one_of_two h Y ha g
  have hy : y ∈ (Z.emb.range : Set (GK N)) * (R : Set (GK N)) := by
    rw [← Subgroup.mul_normal, sup_top ho Z hz]
    exact Subgroup.mem_top _
  obtain ⟨_,⟨a,rfl⟩,z,hm,rfl⟩ := hy
  exact ⟨x * T.emb a,Q.emb z,hm,by rw [map_mul,map_mul,hs,mul_assoc]⟩

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

variable [Algebra L A] [Algebra A M] [Algebra N M] {Y₁ : FieldView L A} {T₀ : FieldView A M}

def AtLater (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) (κ : ℤ_[p] →+* V.D)
    (j : FractionRing V.D →+* E) (r : GK N →* GL ι V.D) (d : ℤ) (e : Closure V.D ≃+* B.C) :
    GoalOver N :=
  fun {_ _} _ _ _ _ _ _ T Z ↦ Input Φ T κ j (r.comp Z.emb) d ∧
    ∃ τ b, B.cm T τ b ∧ Seed.MatchesAtGood (B:=B) τ e (r.comp Z.emb)

theorem Precise.final_field (t : Precise Φ B) (c : Crossing Φ)
    (hf : FiniteDimensional L C) (hy : Y₁.subfield.fieldRange ⊓ C = ⊥)
    (Z₀ : FieldView N M) (hs : ∀ g, Q.emb (Z₀.emb g) = Y₁.emb (T₀.emb g))
    (h : Input Φ T₀ κ j (r.comp Z₀.emb) d₀) (e : Closure V.D ≃+* B.C) :
    BeyondCM Q C Y₁ (AtLater Φ B κ j r d₀ e) := by
  obtain ⟨U,hU,hu,h₀⟩ := next_avoidance Y₁ hf
  obtain ⟨D,hD,hd,h₁⟩ := disjoint_real h.cm hU hu
  cases t.safeguard c h D hD hd e with
  | @extend F K _ _ _ _ _ _ _ _ W Z T ht sq hz hm =>
    letI : Algebra L F := Algebra.compHom F (algebraMap L A)
    letI : IsScalarTower L A F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    letI : Algebra N K := Algebra.compHom K (algebraMap N M)
    letI : IsScalarTower N M K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine .over W T (Z₀.tower Z) ht
      (Y₁.avoids_tower W hy (h₁ W Z T ht.real sq hz) h₀) ?_ ?_
    · intro g
      rw [← Z₀.tower_emb,hs,sq,Y₁.tower_emb]
    · have hp : r.comp (Z₀.tower Z).emb = (r.comp Z₀.emb).comp Z.emb := by
        apply MonoidHom.ext
        intro g
        exact congrArg r (Z₀.tower_emb Z g).symm
      unfold AtLater
      rw [hp]
      exact hm T ht

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

theorem Precise.next (t : Precise Φ B) (c : Crossing Φ) (h : Input Φ Q κ j r d₀)
    (e : Closure V.D ≃+* B.C) : Next Q (AtLater Φ B κ j r d₀ e) := by
  intro C hf hg
  obtain ⟨H,hH,_,hh⟩ := h.avoidance
  obtain ⟨D,hD,hd,ha⟩ := Q.avoid_over_real hH h.cm.degree h.cm.imaginary
  haveI := IntermediateField.finiteDimensional_sup C D
  haveI := IntermediateField.normal_sup L _ C D
  haveI : IsGalois L (C ⊔ D : AlgebraicField L) := ⟨⟩
  refine ⟨C ⊔ D,inferInstance,inferInstance,?_⟩
  intro A _ _ _ Y hr hy
  obtain ⟨φ,x,hx⟩ := lift_real hr
  obtain ⟨M,_,_,_,_,_,_,_,T₀,Z₀,hm,hs⟩ := Q.cm_join Y h.cm.degree h.cm.imaginary hx
  rw [← le_bot_iff] at hy
  have h₀ := ha A M Z₀ Y T₀ hs hm (Y.descends_real hx)
    (le_bot_iff.mp ((inf_le_inf_left _ le_sup_right).trans hy))
  have he : CM T₀ := ⟨hr,extends_imaginary h.cm.imaginary,hm⟩
  exact t.final_field c hf (le_bot_iff.mp ((inf_le_inf_left _ le_sup_left).trans hy))
    Z₀ hs (h.later c Z₀ he (hh _ Z₀ h₀)) e

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

def Reusable (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) : Prop :=
  Arith.{u} → Hodge.TateVanishing.{u} → Potential.Attachment B → PersistentPotential Φ B

theorem Precise.twice (t : Precise Φ B) (c : Arith.{u} → Crossing Φ)
    (hr : Reindex B) : Reusable Φ B := by
  intro s van w
  refine ⟨seed Φ B,?_,t.first (c s)⟩
  intro L N ι _ _ _ _ _ _ _ Q π a _ hp g
  obtain ⟨p,hp',V,hV,E,fE,zE,cE,κ,j,r,d,e,h,hm⟩ := g
  apply (t.next (c s) h e).map
  intro F K _ _ _ _ _ _ T Z _ hx
  exact h.matching Z (fun H _ _ ↦ (BUFM.Theorem13.chebotarev H).quotients) van w hr hp hm hx


end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open OrdinaryDual OrdinaryDual.OrdinaryPair PlaceRing Cuspidal Cuspidal.LocalWD
open BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential
variable {E₀ : BUFM.FrameAll.BUFM.PositiveBG.ArtinInputs.{u}}
    {W : LocalWD.Polar.Spectra.{u}} {Φ₁ : RationalTheory.{u}}
    {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁} {H₁ : BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.OrdinaryAttachment E₀ W U D₀}

theorem use_again (t : BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential.CMTheorem Φ₁ H₁)
    (m : W.catalogue.Spherical) (hc : Arith.{u} → Crossing Φ₁.rings) :
    Reusable Φ₁.rings (BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Catalogue.intrinsic W.catalogue E₀).data.forms :=
  Precise.twice (readWith t m) hc (reindex W.catalogue E₀)

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

open Cuspidal
theorem from_reusable (E : BUFM.FrameAll.BUFM.PositiveBG.SerreInputs.{u})
    (L : AtCoefficient.DemushkinTheorem.{u}) (T : SolubleLaws.{u}) (Y : Classes.{u})
    (m₁ : Theorems Y.space) (hB : Y.Twisting) (D : DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u})
    (B₁ : BUFM.FrameFull.BUFM.PositiveBG.PlaceRing.Definite.BorelTheorem (arithmetic_of_inputs E))
    (R₂ : PlaceRing.LocalWeil.Reciprocity R₁) (hZ : PlaceRing.BZ.{u})
    (hL : BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.idelicFactors
      D R₁ R₂ B₁) (hd : D.classical) (hr : AmbientFamilies Y.packets D) (Φ : Crystalline.Rings.{u})
    (w : Potential.Attachment Y.forms) (A : Reusable Φ Y.forms)
    (S : SignedAux.Split.{u}) (T₀ : Dwork.Pencils.Dyad.Direct.{u})
    (hT : Hodge.TateVanishing.{u}) (hc : RayAvatar.ClassFieldTheorem.{u})
    (g : CharacterPair.IntegralFamilies Φ) (Z : Induction.CyclicTransfer.Catalogue Y.forms)
    (I : Induction.ReciprocityLaws.{u}) (M : Specialization.Approximation.{u})
    (localFamilies : PotentialCM.RingStage Φ) : Torsion.{u,u} := by
  exact from_persistent E L T Y m₁ hB D R₁ B₁ R₂ hZ hL hd hr Φ w
    (A (arithmetic_of_inputs E) hT w) S T₀ hT hc g Z I M localFamilies

end AfterPotential
end BUFM.PositiveBG
end





end
