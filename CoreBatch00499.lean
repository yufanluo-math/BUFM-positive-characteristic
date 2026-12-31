import CoreBatch00282
import CoreBatch00351
import CoreBatch00299
import CoreBatch00287
import CoreBatch00456


-- Positive.CoordinatesOnAnOrthogonalFamilyIndexedByLabels
section


/-! # Assembling frames for an orthogonal family with repetitions -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Assemble
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {B : Type u} [DecidableEq B] (tag : I → B) (P : B → Matrix V V F)
    (D : ∀ t, Frame (P t) {i // tag i = t})

def columns : Matrix V I F :=
  Matrix.of fun v i ↦ (D (tag i)).U v ⟨i,rfl⟩

def rows : Matrix I V F :=
  Matrix.of fun i v ↦ (D (tag i)).L ⟨i,rfl⟩ v

omit [DecidableEq V] in
theorem cross (t u : B) (h : P t * P u = 0) : (D t).L * (D u).U = 0 := by
  have he := congrArg (fun M ↦ (D t).L * M * (D u).U)
    ((congrArg₂ (· * ·) (D t).ul (D u).ul).trans h)
  dsimp only at he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (D t).L (D t).U,
    (D t).lu,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc (D u).U,
    (D u).lu,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at he
  exact he

omit [DecidableEq V] in
theorem product (h : ∀ t u : B, t ≠ u → P t * P u = 0)
    {t u : B} (x : {i // tag i = t}) (y : {i // tag i = u}) :
    ((D t).L * (D u).U) x y = if x.val = y.val then 1 else 0 := by
  by_cases he : t = u
  · subst u
    simp only [(D t).lu,Matrix.one_apply,Subtype.val_inj]
  · have hne : x.val ≠ y.val := fun heq ↦ he (x.property.symm.trans ((congrArg tag heq).trans y.property))
    rw [cross tag P D t u (h t u he),Matrix.zero_apply,if_neg hne]

omit [DecidableEq V] in
theorem left_inverse (h : ∀ t u : B, t ≠ u → P t * P u = 0) :
    rows tag P D * columns tag P D = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact product tag P D h (t:=tag i) (u:=tag j) ⟨i,rfl⟩ ⟨j,rfl⟩

end Assemble
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.ACompleteDecompositionFromTheReferenceFibre
section


/-! # Completeness of the assembled frame using the reference fibre -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Assemble
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {B : Type u} [DecidableEq B] (tag : I → B) (P : B → Matrix V V F)
    (D : ∀ t, Frame (P t) {i // tag i = t})

theorem right_inverse (hu : U * L = 1)
    (h : ∀ t u : B, t ≠ u → P t * P u = 0) :
    columns tag P D * rows tag P D = 1 := by
  have hh : rows tag P D * U * (L * columns tag P D) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,hu,Matrix.one_mul,left_inverse tag P D h]
  have h₁ := Matrix.mul_eq_one_comm.mp hh
  have h₂ := congrArg (fun M ↦ U * M * L) h₁
  dsimp only at h₂
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc U L,hu,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ U,hu,Matrix.mul_one,Matrix.mul_one,hu] at h₂
  exact h₂

omit [DecidableEq V] in
theorem intertwine (M : Matrix V V F) (z : B → F)
    (h : ∀ t, M * P t = z t • P t) :
    M * columns tag P D = columns tag P D * diagonal (fun i ↦ z (tag i)) := by
  have he (t : B) : M * (D t).U = z t • (D t).U := by
    have hp : P t * (D t).U = (D t).U := by
      simpa only [Matrix.mul_assoc,(D t).lu,Matrix.mul_one] using
        congrArg (fun N ↦ N * (D t).U) (D t).ul.symm
    have hx := congrArg (fun N ↦ N * (D t).U) (h t)
    simpa only [Matrix.mul_assoc,hp,Matrix.smul_mul] using hx
  ext v i
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (congrFun (he (tag i)) v) ⟨i,rfl⟩

end Assemble
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.OrthogonalityOfTheJoinedCharacterAndDegreeProjectors
section



/-! # Orthogonality in the equivariant Hodge bundle -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Specialization
variable {A E O H V I : Type u} [CommRing A] [Field E] [CommRing O] [CommGroup H] [Fintype H]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {B : HodgeAction H V A} {g g₀ : A →+* E} {f : O →+* E}
    {b : I → H →* Oˣ} {w : I → ℤ} {i : O →+* A} {c : O}

def separate (B : HodgeAction H V A) : Prop :=
  ∀ j k, j ≠ k → B.d j * B.d k = 0

theorem commute (B : HodgeAction H V A) (j : ℤ) (i : O →+* A) (c : O) (χ : H →* Oˣ) :
    B.d j * part B.a (lift i χ) (i c) = part B.a (lift i χ) (i c) * B.d j := by
  simp only [part,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,B.comm]

theorem orthogonal [IsDomain A] (hs : separate B) (hi : Function.Injective i)
    (c : O) (t u : (H →* Oˣ) × ℤ) (hne : t ≠ u) :
    B.piece i t.1 c t.2 * B.piece i u.1 c u.2 = 0 := by
  rw [HodgeAction.piece,HodgeAction.piece,Matrix.mul_assoc,← Matrix.mul_assoc (B.d t.2),
    commute B,Matrix.mul_assoc _ (B.d t.2),← Matrix.mul_assoc]
  by_cases he : t.2 = u.2
  · have hl : lift i t.1 ≠ lift i u.1 := by
      intro hl
      exact hne (Prod.ext (MonoidHom.ext fun z ↦ Units.ext
        (hi (congrArg Units.val (DFunLike.congr_fun hl z)))) he)
    rw [off _ _ hl,Matrix.zero_mul]
  · rw [hs _ _ he,Matrix.mul_zero]

end Specialization
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.SymmetryAndDegreeOnEverySpecializedSummand
section


/-! # The joint projectors after specialization to a field -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Specialization
variable {A E O H V I : Type u} [CommRing A] [Field E] [CommRing O] [CommGroup H] [Fintype H]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {B : HodgeAction H V A} {g g₀ : A →+* E} {f : O →+* E}
    {b : I → H →* Oˣ} {w : I → ℤ} {i : O →+* A} {c : O}

def projection (B : HodgeAction H V A) (g : A →+* E) (i : O →+* A) (c : O)
    (t : (H →* Oˣ) × ℤ) := g.mapMatrix (B.piece i t.1 c t.2)

theorem eigen (hg : g.comp i = f) (z : H) (t : (H →* Oˣ) × ℤ) :
    g.mapMatrix (B.a z) * projection B g i c t =
      f (t.1 z).val • projection B g i c t := by
  rw [projection,← map_mul,HodgeAction.piece,← Matrix.mul_assoc,left,Matrix.smul_mul]
  ext v y
  simp only [RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply,smul_eq_mul]
  rw [map_mul,← hg]
  rfl

theorem grade (hs : separate B) (j : ℤ) (t : (H →* Oˣ) × ℤ) :
    g.mapMatrix (B.d j) * projection B g i c t =
      (if t.2 = j then (1:E) else 0) • projection B g i c t := by
  rw [projection,← map_mul,HodgeAction.piece,← Matrix.mul_assoc,commute,Matrix.mul_assoc]
  by_cases h : t.2 = j
  · rw [← h,B.square,if_pos rfl,one_smul]
  · rw [hs _ _ (Ne.symm h),Matrix.mul_zero,map_zero,if_neg h,zero_smul]

theorem projected_off [IsDomain A] (hs : separate B) (hi : Function.Injective i)
    (g : A →+* E) (c : O) (t u : (H →* Oˣ) × ℤ) (hne : t ≠ u) :
    projection B g i c t * projection B g i c u = 0 := by
  rw [projection,projection,← map_mul,orthogonal hs hi _ t u hne,map_zero]

end Specialization
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.AReferenceSplittingSuppliesEverySpecializedMultiplicity
section


/-! # Multiplicity after specialization from the reference Hodge fibre -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Specialization
variable {A E O H V I : Type u} [CommRing A] [Field E] [CommRing O] [CommGroup H] [Fintype H]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {B : HodgeAction H V A} {g g₀ : A →+* E} {f : O →+* E}
    {b : I → H →* Oˣ} {w : I → ℤ} {i : O →+* A} {c : O}

variable [IsDomain A] [IsDomain O] [CharZero E] (X : Split B g₀ f b w)
include X

omit [CharZero E] in
theorem multiplicity (hg₀ : g₀.comp i = f) (hc : c * (Fintype.card H : O) = 1)
    (t : (H →* Oˣ) × ℤ) :
    (projection B g i c t).trace =
      (Fintype.card {k : I // (b k,w k) = t} : E) := by
  rw [projection,B.constant_piece i t.1 hc t.2 g g₀,X.trace_piece hg₀ _ hc,occurs,
    Fintype.card_subtype]
  rcases t with ⟨χ,j⟩
  simp only [Prod.mk.injEq]

theorem blocks (hg₀ : g₀.comp i = f) (hc : c * (Fintype.card H : O) = 1)
    (t : (H →* Oˣ) × ℤ) :
    Nonempty (Frame (projection B g i c t) {k : I // (b k,w k) = t}) := by
  refine frame ?_ (multiplicity X hg₀ hc t)
  rw [projection,← map_mul,B.idempotent i _ hc]

end Specialization
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.SpecializationOfTheEntireSimultaneousDecomposition
section


/-! # Specializing a splitting with its character and degree labels unchanged -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Specialization
variable {A E O H V I : Type u} [CommRing A] [Field E] [CommRing O] [CommGroup H] [Fintype H]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {B : HodgeAction H V A} {g g₀ : A →+* E} {f : O →+* E}
    {b : I → H →* Oˣ} {w : I → ℤ} {i : O →+* A} {c : O}

variable [IsDomain A] [IsDomain O] [CharZero E]

theorem split (X : Split B g₀ f b w) (hg₀ : g₀.comp i = f) (hg : g.comp i = f)
    (hc : c * (Fintype.card H : O) = 1) (hi : Function.Injective f)
    (hs : separate B) : Nonempty (Split B g f b w) := by
  let label := fun j ↦ (b j,w j)
  let P := projection B g i c
  let D := fun t ↦ (blocks (g:=g) X hg₀ hc t).some
  have hinj : Function.Injective i := by
    intro x y h
    apply hi
    rw [← hg,RingHom.comp_apply,RingHom.comp_apply,h]
  have ho := projected_off hs hinj g c
  refine ⟨⟨⟨Assemble.columns label P D,Assemble.rows label P D,
    Assemble.right_inverse label P D X.ul ho,
    Assemble.left_inverse label P D ho,?_⟩,?_⟩⟩
  · intro z
    exact Assemble.intertwine label P D _ (fun t ↦ f (t.1 z).val) (eigen hg z)
  · intro j
    exact Assemble.intertwine label P D _ (fun t ↦ if t.2 = j then (1:E) else 0) (grade hs j)

end Specialization
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.TransportingAnExactSequenceOfWeilModulesAcrossAnIsomorphism
section


/-! # Transport of a sequence along an isomorphism of its middle term -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]

variable {A B C D : Object G F} {n : ℕ}
    {r s : G →* Matrix (Fin n) (Fin n) F}

def Iso.chain (e : Iso A B) (f : Iso B C) : Iso A C where
  e := e.e.trans f.e
  comm g x := (congrArg f.e (e.comm g x)).trans (f.comm g _)

def Sequence.pull (S : Sequence A B C) (f : Iso D B) : Sequence A D C where
  incl := f.e.symm.toLinearMap.comp S.incl
  quot := S.quot.comp f.e.toLinearMap
  inj := f.e.symm.injective.comp S.inj
  onto := S.onto.comp f.e.surjective
  exact y := by
    change S.quot (f.e y) = 0 ↔ ∃ x, f.e.symm (S.incl x) = y
    rw [S.exact]
    exact exists_congr fun x ↦ (f.e.symm_apply_eq).symm
  sub g := by
    ext x
    apply f.e.injective
    change f.e (D.act g (f.e.symm (S.incl x))) = f.e (f.e.symm (S.incl (A.act g x)))
    rw [f.comm,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (S.sub g) x
  lift g := by
    ext x
    change S.quot (f.e (D.act g x)) = C.act g (S.quot (f.e x))
    rw [f.comm]
    exact DFunLike.congr_fun (S.lift g) (f.e x)

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.TheMarkedPointOfACompactAdelicQuotient
section



/-! # The orbit of the marked point and inverse right translation -/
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

def atCoset (T : CompactPoints A) (g : T.H) := T.point (QuotientGroup.mk g)

theorem onto (T : CompactPoints A) : Function.Surjective (atCoset T) := by
  intro a
  obtain ⟨x,rfl⟩ := T.point.surjective a
  induction x using QuotientGroup.induction_on with
  | H g => exact ⟨g,rfl⟩

theorem translate_coset (g h : T.H) : T.translate g (atCoset T h) = atCoset T (g*h) := by
  unfold translate atCoset
  rw [Equiv.symm_apply_apply]
  rfl

theorem fixed_origin (g : T.H) (hg : g ∈ T.Γ) :
    atCoset T g = atCoset T 1 := by
  apply congrArg T.point
  rw [QuotientGroup.eq,mul_one]
  exact T.Γ.inv_mem hg

theorem translate_apply (g h : T.H) (f : A → F) :
    T.regularAction F g f (atCoset T h) = f (atCoset T (g⁻¹ * h)) := by
  rw [regular_apply,translate_coset]

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.RationalPointPeriodsAndTheSpaceOfAutomorphicMaps
section


/-! # Invariant linear forms and equivariant maps into functions on the quotient -/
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

def invariants (r : T.H →* Module.End F V) : Submodule F (V →ₗ[F] F) where
  carrier := {l | ∀ g ∈ T.Γ, ∀ x, l (r g x) = l x}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' {l l'} hl hl' g hg x := by rw [LinearMap.add_apply,hl g hg,hl' g hg]; rfl
  smul_mem' c l hl g hg x := by rw [LinearMap.smul_apply,hl g hg]; rfl

def maps (r : T.H →* Module.End F V) : Submodule F (V →ₗ[F] A → F) where
  carrier := {f | ∀ g x, f (r g x) = T.regularAction F g (f x)}
  zero_mem' g x := (map_zero (T.regularAction F g)).symm
  add_mem' {f f'} h h' g x := by
    rw [LinearMap.add_apply,LinearMap.add_apply,h,h',map_add]
  smul_mem' c f h g x := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,h,map_smul]

def value (f : maps r) : invariants r := by
  let l : V →ₗ[F] F := (LinearMap.proj (atCoset T 1)).comp f.val
  refine ⟨l,fun g hg x ↦ ?_⟩
  change f.val (r g x) (atCoset T 1) = f.val x (atCoset T 1)
  rw [f.prop,translate_apply,mul_one,fixed_origin _ (T.Γ.inv_mem hg)]

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.TheInvariantPeriodAsALinearMapIntoTheTranslationModule
section


/-! # Descent of matrix coefficients to the right coset space -/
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

def coefficient (l : invariants r) (v : V) (a : A) : F :=
  Quotient.liftOn (T.point.symm a) (fun g ↦ l.val (r g⁻¹ v)) (by
    intro g h he
    have h₁ : g⁻¹*h ∈ T.Γ := QuotientGroup.leftRel_apply.mp he
    have hh := l.prop _ h₁ (r h⁻¹ v)
    rwa [← Module.End.mul_apply,← map_mul,mul_assoc,mul_inv_cancel,mul_one] at hh)

theorem at_coset (l : invariants r) (x : V) (g : T.H) :
    coefficient l x (atCoset T g) = l.val (r g⁻¹ x) := by
  unfold coefficient atCoset
  rw [Equiv.symm_apply_apply]
  rfl

def realize (l : invariants r) : maps r := by
  let f : V →ₗ[F] A → F := {
    toFun := coefficient l
    map_add' := by
      intro x y
      funext a
      obtain ⟨g,rfl⟩ := onto T a
      rw [Pi.add_apply,at_coset,at_coset,at_coset,map_add,map_add]
    map_smul' := by
      intro c x
      funext a
      obtain ⟨g,rfl⟩ := onto T a
      rw [Pi.smul_apply,at_coset,at_coset,map_smul,map_smul]
      rfl }
  refine ⟨f,fun g x ↦ ?_⟩
  funext a
  obtain ⟨h,rfl⟩ := onto T a
  change coefficient l (r g x) _ = T.regularAction F g (coefficient l x) _
  rw [translate_apply,at_coset,at_coset,mul_inv_rev,inv_inv,map_mul,Module.End.mul_apply]

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.FrobeniusReciprocityForTheCompactAdelicQuotient
section


/-! # Frobenius reciprocity for all multiplicities -/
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

theorem value_realize (l : invariants r) : value (realize l) = l := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change coefficient l x (atCoset T 1) = l.val x
  rw [at_coset,inv_one,map_one,Module.End.one_apply]

theorem realize_value (f : maps r) : realize (value f) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  funext a
  obtain ⟨g,rfl⟩ := onto T a
  change coefficient (value f) x (atCoset T g) = _
  rw [at_coset]
  change f.val (r g⁻¹ x) (atCoset T 1) = _
  rw [f.prop,translate_apply,inv_inv,mul_one]

def reciprocity (r : T.H →* Module.End F V) : maps r ≃ₗ[F] invariants r where
  toFun := value
  invFun := realize
  left_inv := realize_value
  right_inv := value_realize
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem occurs :
    (∃ l : invariants r, l.val ≠ 0) ↔ ∃ f : maps r, f.val ≠ 0 := by
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨realize l,fun he ↦ hl (Subtype.ext_iff.mp ((value_realize l).symm.trans
      (show value (realize l) = 0 from congrArg value (show realize l = 0 from Subtype.ext he))))⟩
  · rintro ⟨f,hf⟩
    exact ⟨value f,fun he ↦ hf (congrArg Subtype.val
      ((reciprocity r).injective ((show reciprocity r f = 0 from Subtype.ext he).trans
        (map_zero (reciprocity r)).symm)))⟩

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.SmoothSimpleRepresentationsBeforeChoosingAnAutomorphicCopy
section


/-! # Abstract smooth irreducible representations and their invariant functionals -/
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

structure Irrep (G F : Type u) [Group G] [TopologicalSpace G] [Field F] where
  space : Type u
  [add : AddCommGroup space]
  [vector : Module F space]
  [nonzero : Nontrivial space]
  r : G →* Module.End F space
  simple : ∀ N, Preserved r N → N = ⊥ ∨ N = ⊤
  smooth : ∀ x, ∃ U : OpenSubgroup G, ∀ g ∈ U, r g x = x

attribute [instance] Irrep.add Irrep.vector Irrep.nonzero

namespace Irrep
variable {G : Type u} [Group G] [TopologicalSpace G] {X Y Z : Irrep G F}

def Equivalent (X Y : Irrep G F) :=
  ∃ f : X.space ≃ₗ[F] Y.space, ∀ g x, f (X.r g x) = Y.r g (f x)

theorem Equivalent.refl (X : Irrep G F) : Equivalent X X :=
  ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩

theorem Equivalent.symm (h : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.symm,fun g y ↦ f.injective (by
    rw [f.apply_symm_apply,hf,f.apply_symm_apply])⟩

theorem Equivalent.trans (h : X.Equivalent Y) (k : Y.Equivalent Z) : X.Equivalent Z := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨f.trans g,fun a x ↦ (congrArg g (hf a x)).trans (hg a (f x))⟩

end Irrep

def distinguished (T : CompactPoints A) (X : Irrep T.H F) :=
  ∃ l : invariants (T:=T) X.r, l.val ≠ 0

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.EveryAutomorphicSubspaceDefinesADistinguishedRepresentation
section


/-! # An invariant functional on each simple smooth subspace -/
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

variable {P : Submodule F (A → F)} (a : T.AutomorphicPart P)

def constituent : Irrep T.H F where
  space := P
  nonzero := Submodule.nontrivial_iff_ne_bot.mpr a.simple.1
  r := a.whole
  simple := a.irreducible
  smooth x := by
    obtain ⟨D,hD⟩ := a.smooth x.val x.prop
    refine ⟨⟨D.sub,D.opn⟩,fun g hg ↦ Subtype.ext ?_⟩
    exact funext (hD _ (D.sub.inv_mem hg))

theorem has_period : distinguished T (constituent a) := by
  apply occurs.mpr
  refine ⟨⟨P.subtype,fun _ _ ↦ rfl⟩,?_⟩
  intro h
  apply a.simple.1
  refine eq_bot_iff.mpr (fun x hx ↦ ?_)
  exact LinearMap.congr_fun h ⟨x,hx⟩

theorem period_image [Nonempty T.FreeOpen] {X : Irrep T.H F}
    (f : maps (T:=T) X.r) (x : X.space) :
    ∃ D : T.FreeOpen, D.Fixed (f.val x) := by
  obtain ⟨U,hu⟩ := X.smooth x
  obtain ⟨D⟩ := ‹Nonempty T.FreeOpen›
  refine ⟨D.small U.toSubgroup U.isOpen,fun g hg a ↦ ?_⟩
  have h : T.regularAction F g⁻¹ (f.val x) = f.val x := by
    rw [← f.prop,hu g⁻¹ (U.inv_mem hg.2)]
  simpa only [regular_apply,inv_inv] using congrFun h a

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.EveryDistinguishedSimpleModuleOccursInTheSmoothFunctions
section


/-! # A nonzero rational invariant realizes the entire irreducible module -/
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

variable {X : Irrep T.H F}

theorem injective_map (f : maps (T:=T) X.r) (h : f.val ≠ 0) : Function.Injective f.val := by
  have hi : Preserved X.r (LinearMap.ker f.val) := by
    intro g x hx
    rw [LinearMap.mem_ker,f.prop,LinearMap.mem_ker.mp hx,map_zero]
  exact LinearMap.ker_eq_bot.mp ((X.simple _ hi).resolve_right
    (fun h' ↦ h (LinearMap.ker_eq_top.mp h')))

theorem realizes [Nonempty T.FreeOpen] (h : distinguished T X) :
    ∃ (P : Submodule F (A → F)) (a : T.AutomorphicPart P), X.Equivalent (constituent a) := by
  obtain ⟨f,hf⟩ := occurs.mp h
  have hin := injective_map f hf
  have htop : SimplePart X.r ⊤ :=
    ⟨top_ne_bot,fun _ _ _ ↦ trivial,fun N _ ↦ X.simple N⟩
  have ha : T.AutomorphicPart (LinearMap.range f.val) := by
    constructor
    · rw [← Submodule.map_top]
      exact htop.embed hin f.prop
    · rintro _ ⟨v,rfl⟩
      exact period_image f v
  exact ⟨_,ha,LinearEquiv.ofInjective f.val hin,fun g x ↦ Subtype.ext (f.prop g x)⟩

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.AnEnumerationOfTheDistinguishedIsomorphismClasses
section


/-! # An enumeration by abstract representations, independent of their multiplicities -/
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

structure Catalogue (T : CompactPoints A) (F I : Type u) [Field F] where
  representation : I → Irrep T.H F
  period : ∀ i, distinguished T (representation i)
  separate : ∀ i j, (representation i).Equivalent (representation j) → i = j
  complete : ∀ X, distinguished T X → ∃ i, (representation i).Equivalent X

namespace Catalogue
variable {I : Type u} (D : Catalogue T F I)
    {P Q : Submodule F (A → F)} (a : T.AutomorphicPart P) (b : T.AutomorphicPart Q)

def label : I := (D.complete _ (has_period a)).choose

theorem equivalent : (D.representation (D.label a)).Equivalent (constituent a) :=
  (D.complete _ (has_period a)).choose_spec

theorem label_eq_iff : D.label a = D.label b ↔
    (constituent a).Equivalent (constituent b) := by
  constructor
  · intro he
    have h := D.equivalent b
    rw [← he] at h
    exact (D.equivalent a).symm.trans h
  · exact fun h ↦ D.separate _ _ (((D.equivalent a).trans h).trans (D.equivalent b).symm)

theorem exhaust [Nonempty T.FreeOpen] (i : I) :
    ∃ (P : Submodule F (A → F)) (a : T.AutomorphicPart P), D.label a = i := by
  obtain ⟨P,h,q⟩ := realizes (D.period i)
  exact ⟨P,h,D.separate _ _ ((D.equivalent h).trans q.symm)⟩

end Catalogue

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.AllImagesOfASmoothSimpleRepresentationOnTheUnmarkedQuotient
section


/-! # Distinguished representations detected on the space of functions -/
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

/-- Keep all the embedded copies, counting no multiplicity. -/
def copies (T : CompactPoints A) (X : Irrep T.H F) : Set (Submodule F (A → F)) :=
  {P | ∃ f : maps (T:=T) X.r, f.val ≠ 0 ∧ LinearMap.range f.val = P}

theorem copies_nonempty (X : Irrep T.H F) : (copies T X).Nonempty ↔ distinguished T X := by
  rw [distinguished,occurs]
  constructor
  · rintro ⟨_,f,hf,_⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨_,f,hf,rfl⟩

end Periods
end BUFM.Control.Adeles.CompactPoints

end
end
