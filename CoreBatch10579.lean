import CoreBatch10519
import CoreBatch10247
import CoreBatch10534
import CoreBatch10249
import CoreBatch10530


-- AnyGlobalAux
section




/-! # The auxiliary diamond quotient at arbitrary unit depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open IsLocalRing Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Λ Y Z : Type u} [CommGroup Ω] [CommGroup Λ] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω × Λ) Z]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {Sz : Site R O (GroupOf X.WeightIndex (p^a) × Ω × Λ) Z}

    {χ : V →* Ω × Λ}
    {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v} {J : Ray D c Sy} {E : Ray D c Sz}
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]

    [Finite Ω] [Finite Λ] [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

theorem CartanAt.aux_transfer (d : CartanAt ψ h ht J) (f : CartanAt χ h ht E)
    (reps : Lists (allFactors (primary X).N) (primary X).s R.positive)
    (hc : ∀ y, ψ y = (χ y).1) : Sy.AuxTransfer Sz := by
  constructor
  · exact d.transfer f (J.uncut reps) (E.uncut reps) (dropAux _ _ _)
      Function.surjective_id (fun _ y ↦ Prod.ext rfl (hc y))
  intro Ξ Ψ _ _ _ _ σ τ q hτ he U W
  apply d.transfer f U W q hτ
  intro x y
  rw [hc y]
  exact he _ _ _

open InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel

local instance finiteAtAux (t : X.t → ℕ) : Finite (UnitDelta X t) := finite_unitDelta t

omit [MulAction (primary X).GroupAt A] in
theorem transfer_at_units (H : Sy.AuxTransfer Sz) {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)
    (U : Cut Sy (toLocal D₁ r Ω hc hp ha))
    (W : Cut Sz (toLocal D₁ r (Ω × Λ) hc hp ha)) :
    U.site.IntegralTransfer W.site (dropAux (UnitDelta X m) Ω Λ) :=
  H.2 (dropAux (UnitDelta X m) Ω Λ) (toLocal_onto hc hp ha) (fun _ _ _ ↦ rfl) U W

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.aux_transfer
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.transfer_at_units

end


-- AnyAuxShallow
section



/-! # Geometric flag sum and pullback at every ordinary sublevel -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}

open Shallow MonoidAlgebra
variable {Δ M N : Type u} [CommGroup Δ] [Finite Δ] [Finite Γ] [Fintype Z]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] {L : GoodLabels I O}
    {P' : Level A M} {Q' : Level A N}

/-- Realization of the localized ordinary module on the stated cosets,
including the action of the retained group algebra. -/
def Realized (R : Representatives A I) (P' : Level A M) (L : GoodLabels I O)
    (Δ : Type u) [CommGroup Δ] [Fintype M] [DecidableEq M] [MulAction Δ M]
    (H : RawHecke I O (M → O)) [Module (MonoidAlgebra O Δ) (functions H L)] : Prop :=
  Formulas R P' H ∧ IsScalarTower O (MonoidAlgebra O Δ) (functions H L) ∧
  (∀ (g : Δ) (x : functions H L), (of O Δ g • x).val = shift g x.val) ∧
  Module.Finite (MonoidAlgebra O Δ) (functions H L) ∧
  Module.Free (MonoidAlgebra O Δ) (functions H L)

/-- Both maps on localized ordinary functions at prescribed depths.
The trace counts one term per residual flag, with multiplicities. -/
def LocalizedFlags (Δ : Type u) [CommGroup Δ] (R : Representatives A I)
    (L : GoodLabels I O) (P' : Level A M) (Q' : Level A N) (s : Z → G) : Prop :=
  ∃ (_ : Fintype M) (_ : DecidableEq M) (_ : MulAction Δ M)
    (_ : Fintype N) (_ : DecidableEq N) (_ : MulAction Δ N)
    (H : RawHecke I O (M → O)) (K : RawHecke I O (N → O))
    (_ : Module (MonoidAlgebra O Δ) (functions H L))
    (_ : Module (MonoidAlgebra O Δ) (functions K L)),
    Realized R P' L Δ H ∧ Realized R Q' L Δ K ∧
    ∃ (pull : functions H L →ₗ[MonoidAlgebra O Δ] functions K L)
      (left : functions K L →ₗ[MonoidAlgebra O Δ] functions H L)
      (sum : functions K L →ₗ[MonoidAlgebra O Δ] functions H L)
      (right : functions H L →ₗ[MonoidAlgebra O Δ] functions K L),
      (∀ f a, (pull f).val (Q'.π a) = f.val (P'.π a)) ∧
      (∀ f a, (sum f).val (P'.π a) = ∑ z, f.val (Q'.π (s z • a))) ∧
      Function.LeftInverse left pull ∧ Function.RightInverse right sum ∧
      Function.Injective pull ∧ Function.Surjective sum

variable {F : Fibres Γ X Y Z} {q : Γ →* Δ} {U : Cut S q} {V : Cut D q}

theorem descend_flags {s : Z → G}
    (h : FlagsOver p G S.P D.P F)
    (hs : ∀ a : A, ∃ σ : Equiv.Perm Z, ∀ z, F.b (S.P.π a) (σ z) = D.P.π (s z • a))
    (d : Cut.AcrossQuotient L U V F)
    (u : AtShallow L U.site P') (v : AtShallow L V.site Q') :
    LocalizedFlags Δ R L P' Q' s := by
  obtain ⟨_,_,_,H,r,i,hi,_,_,k,c,m,e,T,hT⟩ := u
  obtain ⟨_,_,_,K,r',j,hj,_,_,k',c',m',e',W,hW⟩ := v
  obtain ⟨P₀,J,D₀,B,hp,hd,_,_,hj₀,hb,_,_⟩ := d
  let pull := W.symm.toLinearMap.comp (P₀.comp T.toLinearMap)
  let left := T.symm.toLinearMap.comp (J.comp W.toLinearMap)
  let sum := T.symm.toLinearMap.comp (D₀.comp W.toLinearMap)
  let right := W.symm.toLinearMap.comp (B.comp T.toLinearMap)
  have lm : Function.LeftInverse left pull := by
    intro x
    simp only [left,pull,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,hj₀ _,LinearEquiv.symm_apply_apply]
  have rm : Function.RightInverse right sum := by
    intro x
    simp only [right,sum,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,hb _,LinearEquiv.symm_apply_apply]
  have lt (x : functions H L) (a : A) :
      U.site.values L (T x) (U.orbit.π (S.P.π a)) = x.val (P'.π a) := by
    rw [hT,U.compatible]
    change x.val (i _) = _
    rw [hi]
  have rt (x : functions K L) (a : A) :
      V.site.values L (W x) (V.orbit.π (D.P.π a)) = x.val (Q'.π a) := by
    rw [hW,V.compatible]
    change x.val (j _) = _
    rw [hj]
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    H,K,inferInstance,inferInstance,⟨r,k,c,m,e⟩,⟨r',k',c',m',e'⟩,
    pull,left,sum,right,?_,?_,lm,rm,lm.injective,rm.surjective⟩
  · intro f a
    rw [← rt]
    change V.site.values L (W (W.symm (P₀ (T f)))) _ = _
    rw [LinearEquiv.apply_symm_apply,hp,h.projection,lt]
  · intro f a
    rw [← lt]
    change U.site.values L (T (T.symm (D₀ (W f)))) _ = _
    rw [LinearEquiv.apply_symm_apply,hd]
    obtain ⟨σ,hσ⟩ := hs a
    apply Fintype.sum_equiv σ.symm
    intro z
    rw [← rt,← hσ,σ.apply_symm_apply]

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.descend_flags

end


-- AnyDepthUnitWindow
section


/-! # Stability at an arbitrary fixed local unit level -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Y Z : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {J : Ray D c Sy} {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}
open Common InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
variable {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)

theorem toLocal_change (hab : a ≤ b) (g : GroupOf X.WeightIndex (p^b) × Ω) :
    toLocal D₁ r Ω hc hp ha
      (((BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p hab)).prodMap
        (MonoidHom.id Ω)) g) =
    toLocal D₁ r Ω hc hp (fun v ↦ (ha v).trans hab) g :=
  Prod.ext (weightToUnits_change D₁ r hc hp ha hab g.1) rfl

variable [Finite Ω]
    {H : ℕ → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (H i)]
    (Q : ∀ i, Site R O (GroupOf X.WeightIndex (p^i) × Ω) (H i))
    (B : ∀ i, Link (Q i) (Q (i+1))
      ((BUFM.Diagonal.reductionMap X.WeightIndex
        (pow_dvd_pow p (Nat.le_succ i))).prodMap (MonoidHom.id Ω)))
    (J₀ : ∀ i, Ray D c (Q i))

omit [∀ i, DecidableEq (H i)] in
include B J₀ in
theorem unit_cuts :
    ∃ C : ∀ i, ∀ h : a ≤ i, Cut (Q i)
      (toLocal D₁ r Ω hc hp (fun v ↦ (ha v).trans h)),
      ∀ i h, D.At (C i h).site.P
        (kernelGroup ((toLocal D₁ r Ω hc hp (fun v ↦ (ha v).trans h)).comp (J₀ i).η)) := by
  let C := fun i (h : a ≤ i) ↦ Classical.choice
    ((J₀ i).cut_from_link (B i) (toLocal D₁ r Ω hc hp (fun v ↦ (ha v).trans h))
      (toLocal_onto hc hp _))
  exact ⟨C,fun i h ↦ (C i h).at_kernel (J₀ i)⟩

variable [IsLocalRing O] [IsNoetherianRing O] [Finite (IsLocalRing.ResidueField O)]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (L₀ : GoodLabels I O)

attribute [local instance] finite_unitDelta

omit [MulAction (primary X).GroupAt A] in
theorem unit_window
    (C : ∀ i, ∀ h : a ≤ i, Cut (Q i)
      (toLocal D₁ r Ω hc hp (fun v ↦ (ha v).trans h)))
    {i j : ℕ} (hi : a ≤ i) (hij : i ≤ j) :
    let U := C i hi
    let V' := C j (hi.trans hij)
    ∃ (f : V'.X → U.X) (e : V'.site.M L₀ ≃ₗ[MonoidAlgebra O (UnitDelta X m × Ω)] U.site.M L₀),
      U.site.P.Compatible V'.site.P f ∧
      (∀ g : UnitDelta X m × Ω, ∀ y, f (g • y) = g • f y) ∧
      (∀ x, V'.site.values L₀ (e.symm x) = pull O f (U.site.values L₀ x)) ∧
      (∀ x : ∀ k, (Q k).M L₀, (∀ k, (B k).transition L₀ (x (k+1)) = x k) →
        e (V'.sum L₀ (x j)) = U.sum L₀ (x i)) := by
  let π := fun k : ℕ ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ k))).prodMap (MonoidHom.id Ω)
  let ρ := fun i (h : a ≤ i) ↦ toLocal D₁ r Ω hc hp (fun v ↦ (ha v).trans h)
  exact Cut.window (G:=fun i ↦ GroupOf X.WeightIndex (p^i) × Ω)
    (Y:=H) (S:=Q) π B L₀ ρ C hi hij
    (fun k ↦ fixed_surjective (reduces_onto D₁ (Nat.le_succ k)))
    (fun _ h ↦ toLocal_onto hc hp (fun v ↦ (ha v).trans h))
    (fun k h d ↦ toLocal_change hc hp (fun v ↦ (ha v).trans h) (Nat.le_succ k) d)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_cuts
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_window

end


-- AnyShallowFlags
section




/-! # The geometric formulas and both splittings on shallow functions -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth.Cut
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Δ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Δ X} {T : Site R O Δ Y}
    [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)


variable {U : Cut S q} {V : Cut T q} {Z : Type u} [Fintype Z] {F : Fibres Δ X Y Z}
    {G M N : Type u} [Group G] [MulAction G A] {p : ℕ}
    {P : Level A M} {Q : Level A N} {π : U.X → M} {τ : V.X → N}
    {H : RawHecke I O (M → O)} {K : RawHecke I O (N → O)}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Module (MonoidAlgebra O Γ) (Shallow.functions H L)]
    [Module (MonoidAlgebra O Γ) (Shallow.functions K L)]

theorem AcrossQuotient.shallow (h : AcrossQuotient L U V F)
    (a : AnyAux.FlagsOver p G S.P T.P F)
    (b : P.Compatible U.site.P π) (d : Q.Compatible V.site.P τ)
    (E : Shallow.functions H L ≃ₗ[MonoidAlgebra O Γ] U.site.M L)
    (E' : Shallow.functions K L ≃ₗ[MonoidAlgebra O Γ] V.site.M L)
    (hE : ∀ x, U.site.values L (E x) = pull O π x.val)
    (hF : ∀ x, V.site.values L (E' x) = pull O τ x.val) :
    ∃ (s : Z → G) (u : Shallow.functions H L →ₗ[MonoidAlgebra O Γ] Shallow.functions K L)
      (j : Shallow.functions K L →ₗ[MonoidAlgebra O Γ] Shallow.functions H L)
      (t : Shallow.functions K L →ₗ[MonoidAlgebra O Γ] Shallow.functions H L)
      (k : Shallow.functions H L →ₗ[MonoidAlgebra O Γ] Shallow.functions K L),
      (∀ x, ∃ σ : Equiv.Perm Z, ∀ z, F.b (S.P.π x) (σ z) = T.P.π (s z • x)) ∧
      (∀ f x, (u f).val (Q.π x) = f.val (P.π x)) ∧
      (∀ g x, (t g).val (P.π x) = ∑ z, g.val (Q.π (s z • x))) ∧
      Function.LeftInverse j u ∧ Function.RightInverse k t ∧
      Function.Injective u ∧ Function.Surjective t := by
  obtain ⟨u,j,t,k,hp,ht,_,_,hl,hr,_,_⟩ := h
  obtain ⟨s,hs⟩ := a.translated
  have l : Function.LeftInverse (down E' E j) (down E E' u) := by
    intro x
    apply E.injective
    rw [down_apply,down_apply,hl _]
  have r : Function.RightInverse (down E E' k) (down E' E t) := by
    intro x
    apply E.injective
    rw [down_apply,down_apply,hr _]
  have first (f : Shallow.functions H L) (x : A) :
      U.site.values L (E f) (U.orbit.π (S.P.π x)) = f.val (P.π x) := by
    rw [hE,U.compatible]
    exact congrArg f.val (b x)
  have second (g : Shallow.functions K L) (x : A) :
      V.site.values L (E' g) (V.orbit.π (T.P.π x)) = g.val (Q.π x) := by
    rw [hF,V.compatible]
    exact congrArg g.val (d x)
  refine ⟨s,down E E' u,down E' E j,down E' E t,down E E' k,hs,?_,?_,l,r,l.injective,r.surjective⟩
  · intro f x
    rw [← second,down_apply,hp,a.projection]
    exact first f x
  intro g x
  rw [← first,down_apply,ht]
  obtain ⟨σ,hσ⟩ := hs x
  symm
  exact Fintype.sum_equiv σ _ _ fun z ↦ by rw [hσ]; exact (second g (s z • x)).symm

end BUFM.Control.FixedDepth.Cut
end
#print axioms BUFM.Control.FixedDepth.Cut.AcrossQuotient.shallow

end


-- AnySplitFirst
section


/-! # The unrestricted diagonal at the first congruence level -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 430000
noncomputable section

namespace BUFM.PositiveBG.PlaceRing.UnitLevel
open IsLocalRing
universe u

/-- Every unit is congruent to a root of unity modulo the maximal ideal. -/
theorem project_first {R : Type u} [CommRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    (x : Rˣ) : project R 1 x = 1 := by
  obtain ⟨t,ht,he⟩ := tame_unit (R:=R) (unit_number (R:=R) (RingHom.id (ResidueField R)))
    (Units.map (residue R).toMonoidHom x) pow_card_eq_one'
  refine project_one.mpr ⟨t,isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.card_pos,ht⟩,?_⟩
  rw [pow_one,← residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact he.symm

end BUFM.PositiveBG.PlaceRing.UnitLevel

namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
namespace UnitScalars.DeepAxes

omit [DecidableEq X.WeightIndex] in
theorem unrestricted_first (u : DiagonalUnits (panels X) ι) :
    reduceUnits X (fun _ ↦ 1) u = 1 := by
  funext v i
  exact project_first ((unitsCopy (L.primes v).val).symm (u v i))

omit [DecidableEq X.WeightIndex] in
theorem first_unitDelta (X : Catalogue.FullSpace L p b₀ ι O) :
    Subsingleton (UnitDelta X (fun _ ↦ 1)) := by
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := reduceUnits_onto (X:=X) _ x
  obtain ⟨v,rfl⟩ := reduceUnits_onto (X:=X) _ y
  exact (unrestricted_first u).trans (unrestricted_first v).symm

/-- The remaining group at c = 1 is precisely the group away from p. -/
def first_away (X : Catalogue.FullSpace L p b₀ ι O) (Ω : Type u) [CommGroup Ω] :
    UnitDelta X (fun _ ↦ 1) × Ω ≃* Ω where
  toFun := Prod.snd
  invFun y := (1,y)
  left_inv y := Prod.ext ((first_unitDelta X).elim 1 y.1) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem first_action (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X)
    (Ω : Type u) [CommGroup Ω] (hc : ∀ v, Compared X v)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p) {i : ℕ} (hi : 1 ≤ i)
    (g : GroupOf X.WeightIndex (p^i) × Ω) :
    first_away X Ω (toLocal (m:=fun _ ↦ 1) D₁ r Ω hc hp (fun _ ↦ hi) g) = g.2 := rfl

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.first_unitDelta
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.first_action

end
