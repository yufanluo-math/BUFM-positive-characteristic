import Packed743.B0085
import CoreBatch10515
import CoreBatch10253


-- ChosenBaseChange
section





/-! # A single realization over the selected field

Use the packet of the prescribed cusp as input to the local splitting
conditions. All the invariants at the output, including the two orders,
use this one selection of the real field and its CM extension.
-/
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
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {Xaux : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)


open SinglePlace SinglePlace.BaseChange
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open SinglePlace.BaseChange.LocalComparison.Common
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
set_option maxHeartbeats 8400000
open Primes.Marking.Ambient.Projection
open CyclicTower Completions
variable {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
    {T₀ : WeilInertia N (Fintype.card (Rows (D.JAny × Fin n) O))}
    {U₀ : OpenNormalSubgroup (GK L)} {H₀ : OpenNormalSubgroup (GK N)}
    {l j t m b : ℕ}
open SinglePlace.BaseChange.Satake.Cuspidal
open SingleBlock Dwork.Correction
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1020000

variable {X : Classes.{u}} {W : X.WeilTable}

/-- Both images and both orders, before any application to automorphic forms. -/
def OnSelection (e : Selected a R V' Z X₁) : Prop :=
    (Set.range (fun y : GK K ↦ (epsilon K p y,
      (residue s.R.D).mapMatrix (s.r (Z.emb y)).val,
      (residue U.D.D).mapMatrix
        (Whole.lattice Y.dual Y.factor e.base.source (V'.emb y)).mat.val)) =
    Set.range (fun x : GK N ↦ (epsilon N p x,
      (residue s.R.D).mapMatrix (s.r x).val,
      reductionOf (PairedModel.matrix O (D.modelAny P) (D.conjugate c) η) (s.j x)))) ∧
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Avoidance.Preserves (fun _ _ : Rows (D.JAny × Fin n) O ↦ True)
      (fun x : (epsilon N p).ker ↦ (s.r x.val).val) C.n
      (fun y : (epsilon K p).ker ↦ (s.r (Z.emb y.val)).val) ∧
    Avoidance.Preserves (parts (coarse (D.modelAny P) D.HAny))
      (subgroupValues (D.modelAny P) (D.conjugate c) η O D.HAny) Y.lock.n
      (fun y : (epsilon K p).ker ↦
        (Whole.lattice Y.dual Y.factor e.base.source (V'.emb y.val)).mat.val)

omit [NumberField M] in
include e in
theorem on_selection : e.OnSelection := ⟨e.joint_image,e.both_orders⟩

/-- The local conditions in Lemma 3.8 are read on the very same class
that ends the chain of base changes of the given packet. -/
def OverPacket (e : Selected a R V' Z X₁) (r : Centered X.packets.initialSpectra b₁)
    (W : X.WeilTable) (J₁ : DefiniteCatalogue.{u})
    (P₀ : Packet N (Fintype.card (Rows (D.JAny × Fin n) O)))
    (c₀ : Coefficient.Comparison s.R.D) : Prop :=
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  e.OnSelection ∧
  (∀ v ∈ atField A a.d, Primes.below v ≠ p →
    ∀ w, Above w v → ∀ y : GK K, InertiaAt w (V'.emb y) →
      ((s.r (Z.emb y)).val - 1) ^ Fintype.card (Rows (D.JAny × Fin n) O) = 0) ∧
  (∀ (v : Place A), Primes.below v = p → ∀ w, Above w v →
    ∀ o : Index (Rows (D.JAny × Fin n) O),
      ∃ B : GL (Rows (D.JAny × Fin n) O) U.D.D,
        On (parts (HalfAction.coarse (D.modelAny P) D.HAny)) B.val ∧
        ∀ g ∈ decomp w, Supports o B (Whole.lattice Y.dual Y.factor e.base.source g).mat.val ∧
          (InertiaAt w g → Inert B (Whole.lattice Y.dual Y.factor e.base.source g).mat.val)) ∧
  (∃ H : Primes.Ground X₁ p (result Y e.base),
    ∀ [Fintype T], ∀ i : overPrime X₁ p,
      ∃ o, AtCoefficient.Ordered (w := X₁.w i) b₁.ring (e.restriction H i) o) ∧
  let D₀ := J₁.group V' (Fintype.card (Rows (D.JAny × Fin n) O))
  ∃ π : (X.classes K (Fintype.card (Rows (D.JAny × Fin n) O))).Rep,
    X.polar V' π ∧ (X.classes K _).weightZero π ∧ X.ConjugateSelfDual π ∧
    let B := (X.classes K _).parameter π
    B.full p ∧ PacketChain X.packets.cmForms p P₀ Z.emb B.packet ∧
    Matches c₀ B.packet ((twist s.r r.ξ⁻¹).comp Z.emb) ∧
    ∃ σ : D₀.linear,
      Classes.LinearComponents W π (J₁.components V' (Rows (D.JAny × Fin n) O)) σ ∧
      D₀.RACSDC σ ∧ D₀.weightAt σ = D₀.unit ∧
      (J₁.components V' (Rows (D.JAny × Fin n) O)).Attached c₀.j
        (linearAt r Z) B.finitePart σ ∧
      (∀ v : Place A, Primes.below v = p →
        (J₁.components V' (Rows (D.JAny × Fin n) O)).steinberg v (D₀.atPlace σ v)) ∧
      (∀ v ∉ atField A a.d, D₀.unramified v (D₀.atPlace σ v)) ∧
      ∀ v ∈ atField A a.d,
        WeilSpectrum.TrivialAt (ι:=Rows (D.JAny × Fin n) O) B.finitePart V' v

variable {P₀ : Packet N (Fintype.card (Rows (D.JAny × Fin n) O))}
    {c₀ : Coefficient.Comparison s.R.D}

omit [NumberField M] in
include e in
theorem over_packet [Subsingleton O] (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2)
    (hI : FullInertia F p) (hy : Y.Standard) (r : Centered X.packets.initialSpectra b₁)
    (E : Arithmetic.{u}) (h : X.packets.cmForms.fullLanglands J₁)
    (hX : Theorems X.space) (hW : X.Comparisons W) (hD : X.LinearSide W J₁)
    (hc : X.packets.cmForms.strongChange)
    (hP : X.packets.cmForms.cusp Q p P₀)
    (hr : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          Matches c₀ P₀ (twist s.r r.ξ⁻¹))
    (hU : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup ∧ P₀.finitePart.clean x)
    (hs : Outcome a.B U₀ a.d p t m j b l R)
    (hd : ∀ v : atPrime N p, ∀ w, Above w v.val → AtCoefficient.OrdinaryOn b₁.ring s.r w H₀) :
    e.OverPacket r W J₁ P₀ c₀ := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  have H := (Y.lattice e.base hn ho hI e.prior).point
  have hr' : (X.packets.cmForms.spectrum X.packets.initialSpectra).occurs
      Q b₁.ring (twist s.r r.ξ⁻¹) P₀.finitePart := ⟨c₀,P₀,hP,hr,rfl⟩
  refine ⟨e.on_selection,fun _ hv hp _ hw _ hg ↦ e.old_from_packet hy r E h hr' hU hs.small hv hp hw hg,
    fun _ hv _ hw ↦ e.second_flags hI hv hw,⟨H,?_⟩,?_⟩
  · intro _
    exact e.orders H hd (fun x hx ↦ (hU x hx).1) hs.small
  obtain ⟨T',ht,hu,hM⟩ := PacketChain.soluble E hc s.steinberg
    ⟨b₁.real,b₁.first.nonreal,b₁.first.degree⟩
    ⟨hs.totally,e.base.complex,e.base.degree⟩ hs.steps e.commutes hP hr
  obtain ⟨R₀,⟨hcm,π,hpol,hw,rfl⟩,hcsd,hp,rfl⟩ := ht
  have hdual := (X.class_csd hX V' π).mp hcsd
  obtain ⟨σ,hsig⟩ := hD (ι:=Rows (D.JAny × Fin n) O) V' π hcm hw hdual
  obtain ⟨u,hu'⟩ := hW.cm (ι:=Rows (D.JAny × Fin n) O) V' π hcm hw hpol s.R c₀
  have hg := hu'.galois E
  have hf : ∀ y : Place K, Primes.below y = p → (ops (W.values π)).full y :=
    fun _ hy ↦ index (W.values π) hp hy
  have ha := (hg.data hsig.local_tests hsig.cusp hsig.weight hf).lattice hM (E.fields.split K)
  have ht₁ (v : Place A) (hv : v ∈ atField A a.d) :
      WeilSpectrum.TrivialAt (ι:=Rows (D.JAny × Fin n) O)
        ((X.classes K _).parameter π).finitePart V' v := by
    intro w hw x hx
    exact hu.clean x (e.local_image hU hs.small hv hw (inertia_le w hx)).2
  refine ⟨π,hpol,hw,hdual,hp,hu,hM,σ,hsig,hsig.cusp,hsig.weight,ha,?_,?_,ht₁⟩
  · intro v hv
    apply ha.special v hv
    exact ht₁ v (Selected.covers (a:=a) v ((not_iff_not.mp below_ne).mp hv))
  obtain ⟨χ,hn',he⟩ := e.compatible hy r
  intro v hv
  refine ha.good v ?_ (e.outside hn' he v hv)
  exact below_ne.mpr fun hp ↦ hv (Selected.covers (a:=a) v hp)

end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny


end
end


-- PrescribedTower
section


/-! # Quantitative field choice from the given initial parameter -/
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
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000
open SinglePlace.BaseChange.Satake.Cuspidal SingleBlock Dwork.Correction
variable {X : Classes.{u}} {W : X.WeilTable}
set_option maxHeartbeats 22300000
set_option synthInstance.maxHeartbeats 1180000

/-- The bounds are prescribed after the packet and the comparison have
been fixed. The extension and the integer controlling the orders may then vary. -/
def Prescriptions.TowerAt (a : s.Prescriptions I Q W₀ C)
    (r : Centered X.packets.initialSpectra b₁) (W : X.WeilTable) (J₁ : DefiniteCatalogue.{u})
    (P₀ : Packet N (Fintype.card (Rows (D.JAny × Fin n) O)))
    (c₀ : Coefficient.Comparison s.R.D) (b₀ : ℕ) : Prop :=
    ∀ k t d h m : ℕ, 2 ≤ m →
    ∃ (U₀ : OpenNormalSubgroup (GK L)) (A : Type u) (_ : Field A)
      (_ : NumberField A) (_ : Algebra L A) (R : FieldView L A) (j b : ℕ),
      max d b₀ ≤ b ∧
      Outcome a.B U₀ a.d p (max t ((active a.finitely).card * k)) (2^m) j b h R ∧
      4 ∣ Module.finrank ℚ A ∧ k * Nat.card (atField A a.d) ≤ Module.finrank ℚ A ∧
      (∀ v : Place A, Primes.below v = p →
        t ≤ Sites.degree v ∧
        Nat.card (Matrix (Rows (D.JAny × Fin n) O) (Rows (D.JAny × Fin n) O)
          (PlaceRing.O v ⧸ Control.modulus p (PlaceRing.O v)^2)) ≤ b) ∧
      (∀ v ∈ atField A a.d, Primes.below v ≠ p →
        Primes.norm v ≡ 1 [MOD p^(b+h)]) ∧
      ∃ (_ : Algebra F A) (_ : IsScalarTower F L A)
        (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra A K)
        (_ : Algebra F K) (_ : IsScalarTower F A K)
        (_ : Algebra N K) (_ : Algebra M K) (_ : IsScalarTower M N K)
        (V' : FieldView A K) (Z : FieldView N K)
        (X : Catalogue (atField A a.d) (atField A a.d))
        (e : Selected a R V' Z X), e.OverPacket r W J₁ P₀ c₀

omit [NumberField M] in
theorem Prescriptions.tower_at [Subsingleton O] (a : s.Prescriptions I Q W₀ C)
    (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2) (hI : FullInertia F p)
    (hy : Y.Standard) (r : Centered X.packets.initialSpectra b₁) (E : Arithmetic.{u})
    (Z₀ : SolubleLaws.{u}) {φ : F →+* ℂ} (hc : RealLift φ c)
    (h : X.packets.cmForms.fullLanglands J₁)
    (hX : Theorems X.space) (hW : X.Comparisons W) (hD : X.LinearSide W J₁)
    (hb : X.packets.cmForms.strongChange)
    {P₀ : Packet N (Fintype.card (Rows (D.JAny × Fin n) O))}
    {c₀ : Coefficient.Comparison s.R.D}
    (hP : X.packets.cmForms.cusp Q p P₀)
    (hr : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          Matches c₀ P₀ (twist s.r r.ξ⁻¹)) (b₀ : ℕ) :
    a.TowerAt r W J₁ P₀ c₀ b₀ := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨H,hH⟩ := b₁.potential.uniform (E.fields.conjugate N)
  intro k t d l m hm
  obtain ⟨U₀,A,_,_,_,R,j,b,hU,hb₀,hs,h₄,hd,hp,hq,_,_,K,_,_,_,_,_,_,_,_,V',Z,X₁,e⟩ :=
    a.quantified_clean E Z₀ b₁.real hc H P₀.finitePart k t (max d b₀) l m hm
  refine ⟨U₀,A,inferInstance,inferInstance,inferInstance,R,j,b,hb₀,hs,h₄,hd,hp,hq,
    inferInstance,inferInstance,K,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,V',Z,X₁,e,?_⟩
  exact e.over_packet hn ho hI hy r E h hX hW hD hb hP hr hU hs hH

end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny


end
end
