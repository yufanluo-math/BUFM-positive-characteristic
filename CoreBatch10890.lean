import CoreBatch10515
import CoreBatch10886


-- SurfRootChange
section



/-! # Kummer exponents for a finite product of covers

The map from the d-th root algebra to the (d*k)-th root algebra
sends the chosen root to the k-th power. Both squares needed to
transport an extension across this map are checked on the given
localizations.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc
open IsLocalRing BUFM.ConnectedCovers
open scoped TensorProduct
universe u
/-- Form the scalar towers before specializing to a localization, so
that the actions used in the tensor products are precisely the actions
of the displayed ring maps. -/
theorem change_of_square {P A B U V X : Type u} [CommRing P] [CommRing A] [CommRing B]
    [CommRing U] [CommRing V] [CommRing X] [Algebra A U] [Algebra B V] [Algebra P X]
    (p : P →+* U) (q : P →+* V) (f : A →+* B) (j : U →+* V)
    (hp : q = j.comp p)
    (hf : ∀ y, j (algebraMap A U y) = algebraMap B V (f y)) :
    letI := p.toAlgebra
    letI := q.toAlgebra
    HasModel P A U X → HasModel P B V X := by
  letI := p.toAlgebra
  letI := q.toAlgebra
  letI := f.toAlgebra
  letI := ((algebraMap B V).comp f).toAlgebra
  letI := j.toAlgebra
  haveI : IsScalarTower P U V := IsScalarTower.of_algebraMap_eq' hp
  haveI : IsScalarTower A U V := IsScalarTower.of_algebraMap_eq fun y ↦ (hf y).symm
  haveI : IsScalarTower A B V := IsScalarTower.of_algebraMap_eq' rfl
  exact fun h ↦ HasModel.change B V (A:=A) (U:=U) h

variable {R : Type u} [CommRing R] {x : R} {d n : ℕ}
    {X : Type u} [CommRing X] [Algebra (Localization.Away x) X]

def ExtendsAt (x : R) (d : ℕ) (X : Type u) [CommRing X] [Algebra (Localization.Away x) X] : Prop :=
  letI := (fromBase x d).toAlgebra
  HasModel (Localization.Away x) (RootRing d x) (Open x d) X

theorem ExtendsAt.multiple (h : ExtendsAt x d X) (hd : d ∣ n) : ExtendsAt x n X := by
  obtain ⟨k,rfl⟩ := hd
  let p := algebraMap R (RootRing d x) x
  let f : RootRing d x →ₐ[R] RootRing (d*k) x :=
    evaluate (radical (d*k) x ^ k) (by rw [← pow_mul,Nat.mul_comm k,satisfies])
  let g := (algebraMap (RootRing (d*k) x) (Open x (d*k))).comp f.toRingHom
  have hg : IsUnit (g p) := by
    change IsUnit (algebraMap _ (Open x (d*k)) (f (algebraMap R _ x)))
    rw [f.commutes]
    exact IsLocalization.Away.algebraMap_isUnit (S:=Open x (d*k)) _
  let j : Open x d →+* Open x (d*k) := IsLocalization.Away.lift p (g:=g) hg
  have hj (y : RootRing d x) :
      j (algebraMap (RootRing d x) (Open x d) y) = g y :=
    IsLocalization.Away.lift_eq p (g:=g) hg y
  have hsq : fromBase x (d*k) = j.comp (fromBase x d) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    ext r
    change fromBase x (d*k) (algebraMap R (Localization.Away x) r) =
      j (fromBase x d (algebraMap R (Localization.Away x) r))
    rw [← fromBase_scalar,← fromBase_scalar,hj]
    change _ = algebraMap _ (Open x (d*k)) (f (algebraMap R _ r))
    rw [f.commutes]
  exact change_of_square (X:=X) (fromBase x d) (fromBase x (d*k))
    f.toRingHom j hsq hj h

variable [IsLocalRing R] [IsNoetherianRing R]

def TameExtension (x : R) (X : Type u) [CommRing X] [Algebra (Localization.Away x) X] : Prop :=
  ∃ d : ℕ, (d : ResidueField R) ≠ 0 ∧ ExtendsAt x d X

theorem TameExtension.product {I : Type} [Fintype I]
    {W : I → Type u} [∀ i, CommRing (W i)] [∀ i, Algebra (Localization.Away x) (W i)]
    (e : X ≃ₐ[Localization.Away x] (∀ i, W i))
    (h : ∀ i, TameExtension x (W i)) : TameExtension x X := by
  classical
  choose m hm he using h
  let n := ∏ i, m i
  have hn : (n : ResidueField R) ≠ 0 := by
    rw [show n = ∏ i, m i from rfl,Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hm i)
  have hz : n ≠ 0 := fun eq ↦ hn (eq ▸ Nat.cast_zero)
  haveI : Module.Finite R (RootRing n x) :=
    (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C x hz)).finite
  haveI := IsNoetherianRing.of_finite R (RootRing n x)
  letI := (fromBase x n).toAlgebra
  refine ⟨n,hn,?_⟩
  exact HasModel.product (A:=RootRing n x) (U:=Open x n) e
    (fun i ↦ (he i).multiple (Finset.dvd_prod_of_mem m (Finset.mem_univ i)))

end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc

#print axioms BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.ExtendsAt.multiple
#print axioms BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.TameExtension.product

end
end


-- SurfReduction
section


/-! # From the connected case of SGA 1 XIII 5.2 to the full surface assertion

The divisor has a characteristic-zero generic residue field. Its
tameness condition is automatic. The exponent in the conclusion is
tested in the residue field at the closed point.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc
open IsLocalRing BUFM.ConnectedCovers
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u

/-- Only nonempty connected covers are supplied externally. -/
def ConnectedSurface : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R],
    RegularLocal R → ringKrullDim R = ↑(2 : ℕ) →
    ∀ (x : R), (∃ y : Fin 2 → R, y 0 = x ∧ maximalIdeal R = equations y) →
    ∀ [_h : (Ideal.span ({x} : Set R)).IsPrime],
    CharZero (FractionRing (R ⧸ Ideal.span ({x} : Set R))) →
    ∀ (V : Type u) [CommRing V] [Algebra (Localization.Away x) V]
      [Module.Finite (Localization.Away x) V] [Module.Flat (Localization.Away x) V]
      [Algebra.Etale (Localization.Away x) V] [Nontrivial V],
      (∀ e : V, IsIdempotentElem e → e = 0 ∨ e = 1) → TameExtension x V

theorem ConnectedSurface.all (h : ConnectedSurface.{u}) : AbhyankarSurface.{u} := by
  intro R _ _ _ _ hreg hdim x hx _ hchar V _ _ _ _ _
  haveI := IsLocalization.isNoetherianRing (Submonoid.powers x)
    (Localization.Away x) (inferInstance : IsNoetherianRing R)
  change TameExtension x V
  apply connected_induction (R:=Localization.Away x) (P:=fun A _ _ ↦ TameExtension x A)
  · intro B _ _ _ _ _ _ hc
    exact h R hreg hdim x hx hchar B hc
  · intro B _ _ I _ W _ _ e hp
    exact TameExtension.product e hp

theorem ConnectedSurface.disc (h : ConnectedSurface.{u}) (H : LocalCohomology.{u}) :
    DiscExtension.{u} := extension H h.all

theorem ConnectedSurface.raynaud (h : ConnectedSurface.{u}) (H : LocalCohomology.{u}) :
    Raynaud.{u} := (h.disc H).raynaud

end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc

#print axioms BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.ConnectedSurface.all
#print axioms BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.ConnectedSurface.raynaud

end
end


-- SurfSectionless
section



/-! # Removing the components admitting a section from the external input -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc
open IsLocalRing BUFM.ConnectedCovers
open BUFM.Geometry BUFM.Geometry.Parameters BUFM.Geometry.Parameters.Punctured BUFM.TameGeometry
open scoped TensorProduct
universe u

def SectionlessSurface : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R],
    RegularLocal R → ringKrullDim R = ↑(2 : ℕ) →
    ∀ (x : R), (∃ y : Fin 2 → R, y 0 = x ∧ maximalIdeal R = equations y) →
    ∀ [_h : (Ideal.span ({x} : Set R)).IsPrime],
    CharZero (FractionRing (R ⧸ Ideal.span ({x} : Set R))) →
    ∀ (V : Type u) [CommRing V] [Algebra (Localization.Away x) V]
      [Module.Finite (Localization.Away x) V] [Module.Flat (Localization.Away x) V]
      [Algebra.Etale (Localization.Away x) V] [Nontrivial V],
      (∀ e : V, IsIdempotentElem e → e = 0 ∨ e = 1) →
      IsEmpty (V →ₐ[Localization.Away x] Localization.Away x) → TameExtension x V


theorem at_one_of_section {R : Type u} [CommRing R]
    {x : R} {V : Type u} [CommRing V] [Algebra (Localization.Away x) V]
    [Algebra.Etale (Localization.Away x) V] [Nontrivial V]
    (hc : ∀ e : V, IsIdempotentElem e → e = 0 ∨ e = 1)
    (s : V →ₐ[Localization.Away x] Localization.Away x) :
    ExtendsAt x 1 V := by
  letI := (fromBase x 1).toAlgebra
  exact section_model (A:=RootRing 1 x) (U:=Open x 1) hc s

theorem SectionlessSurface.connected (h : SectionlessSurface.{u}) : ConnectedSurface.{u} := by
  intro R _ _ _ _ hr hd x hx _ hchar V _ _ _ _ _ _ conn
  cases isEmpty_or_nonempty (V →ₐ[Localization.Away x] Localization.Away x) with
  | inl hs => exact h R hr hd x hx hchar V conn hs
  | inr hs =>
    obtain ⟨s⟩ := hs
    exact ⟨1,by rw [Nat.cast_one];exact one_ne_zero,at_one_of_section (x:=x) conn s⟩

theorem SectionlessSurface.all (h : SectionlessSurface.{u}) : AbhyankarSurface.{u} :=
  h.connected.all

theorem SectionlessSurface.raynaud (h : SectionlessSurface.{u}) (H : LocalCohomology.{u}) :
    Raynaud.{u} := h.connected.raynaud H

end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc

#print axioms BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.SectionlessSurface.all
#print axioms BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.SectionlessSurface.raynaud

end
end
