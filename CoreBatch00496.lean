import CoreBatch00487
import CoreBatch00351
import CoreBatch00345


-- Positive.CyclesInTheTwoGlobalDegreesAndTheirUniformAnnihilators
section


/-! # Exactness at the cycles and the exponent of the global cochains -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

theorem zero_kernel (ha : IsLocallyConstant A) (x : M) :
    zeroDiff ha x = 0 ↔ ∃ z, (invariants A).subtype z = x := by
  constructor
  · intro h
    exact ⟨⟨x,congrArg Subtype.val h⟩,rfl⟩
  rintro ⟨z,rfl⟩
  exact Subtype.ext z.property

theorem one_kernel [IsTopologicalGroup G] (ha : IsLocallyConstant A) (x : one G M) :
    oneDiff ha x = 0 ↔ ∃ z, insert A z = x := by
  constructor
  · intro h
    have hx : Z₁ A x.val := ⟨x.property,fun g k ↦
      congrArg (fun f : two G M ↦ f.val g k) h⟩
    exact ⟨⟨x.val,hx⟩,rfl⟩
  rintro ⟨z,rfl⟩
  exact Subtype.ext (funext fun g ↦ funext fun k ↦ (show Z₁ A z.val from z.property).2 g k)

omit [Group G] [Fact p.Prime] in
theorem one_killed (h : ∀ m : M, p^b • m = 0) (x : one G M) : p^b • x = 0 :=
  Subtype.ext (funext fun g ↦ h (x.val g))

omit [Group G] [Fact p.Prime] in
theorem two_killed (h : ∀ m : M, p^b • m = 0) (x : two G M) : p^b • x = 0 :=
  Subtype.ext (funext fun g ↦ funext fun k ↦ h (x.val g k))

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.CohomologyOfTheShiftedDualOfTheGlobalContinuousComplex
section


/-! # Degrees two and three of the global character complex shifted by minus three -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

abbrev second [IsTopologicalGroup G] (ha : IsLocallyConstant A) (p : ℕ) [Fact p.Prime] :=
  atDegree (insert A) (qOne A) (oneDiff ha) p

abbrev third (ha : IsLocallyConstant A) (p : ℕ) [Fact p.Prime] :=
  atDegree (invariants A).subtype (AddMonoidHom.id _) (zeroDiff ha) p

theorem insert_inj (A : Action G M) : Function.Injective (insert A) :=
  fun _ _ he ↦ Subtype.ext (congrArg (fun x : one G M ↦ x.val) he)

def secondEquiv [IsTopologicalGroup G] (ha : IsLocallyConstant A)
    (h : ∀ m : M, p^b • m = 0) :
    second ha p ≃+ Char p (Segment.HOne A) :=
  characters _ _ _ (insert_inj A)
    (onto _ _) (one_kernel ha) (one_killed h) (two_killed h)

def thirdEquiv (ha : IsLocallyConstant A) (h : ∀ m : M, p^b • m = 0) :
    third ha p ≃+ Char p (invariants A) :=
  characters _ _ _ Subtype.val_injective Function.surjective_id
    (zero_kernel ha) h (one_killed h)

omit [Fact p.Prime] in
theorem dual_killed {N : Type u} [AddCommGroup N] (h : ∀ m : M, p^b • m = 0)
    (x : M →+ N) : p^b • x = 0 := by
  apply AddMonoidHom.ext
  intro m
  change p^b • x m = 0
  rw [← map_nsmul,h,map_zero]

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.EvaluationOfTheShiftedCharacterClassesOnGlobalCocycles
section


/-! # The two isomorphisms evaluate on the original global cocycles -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

theorem second_eval [IsTopologicalGroup G] (ha : IsLocallyConstant A)
    (h : ∀ m : M, p^b • m = 0)
    (f : cycles (insert A) (qOne A) p) (z : cocycles A) :
    secondEquiv ha h (classOf _ _ (oneDiff ha) p f) (qOne A z) =
      f.val (insert A z) :=
  characters_apply _ _ _ (insert_inj A) (onto _ _)
    (one_kernel ha) (one_killed h) (two_killed h) f z

theorem third_eval (ha : IsLocallyConstant A) (h : ∀ m : M, p^b • m = 0)
    (f : cycles (invariants A).subtype (AddMonoidHom.id _) p) (z : invariants A) :
    thirdEquiv ha h (classOf _ _ (zeroDiff ha) p f) z = f.val z.val :=
  characters_apply _ _ _ Subtype.val_injective Function.surjective_id
    (zero_kernel ha) h (one_killed h) f z

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.AnIsomorphismOnClassesGivenByAQuasiIsomorphismOnCycles
section


/-! # Passing a quasi-isomorphism on representatives to cohomology -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {B C : AddSubgroup X} {D E : AddSubgroup Y}

structure Quasi (B : AddSubgroup X) (D : AddSubgroup Y) (f : C →+ E) : Prop where
  exact : ∀ x, (f x).val ∈ D ↔ x.val ∈ B
  onto : ∀ y : E, ∃ x, y.val - (f x).val ∈ D

variable {f : C →+ E}

def Quasi.induced (h : Quasi B D f) : coho B C →+ coho D E :=
  descent (cl B C) (Segment.onto _ _) ((cl D E).comp f) fun _ hx ↦
    (zero_iff _).mpr ((h.exact _).mpr ((zero_iff _).mp hx))

theorem Quasi.induced_apply (h : Quasi B D f) (x : C) :
    h.induced (cl B C x) = cl D E (f x) := by
  rw [induced,descent_apply]
  rfl

def Quasi.iso (h : Quasi B D f) : coho B C ≃+ coho D E :=
  AddEquiv.ofBijective h.induced (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨a,rfl⟩ := Segment.onto _ _ x
      rwa [h.induced_apply,zero_iff,h.exact,← zero_iff] at hx
    intro x
    obtain ⟨y,rfl⟩ := Segment.onto _ _ x
    obtain ⟨a,ha⟩ := h.onto y
    exact ⟨cl B C a,(h.induced_apply a).trans ((same_iff _ _).mpr ha).symm⟩)

theorem Quasi.iso_apply (h : Quasi B D f) (x : C) :
    h.iso (cl B C x) = cl D E (f x) := h.induced_apply x

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.AnEigenframeForTheWholeDeRhamFiltration
section



/-! # From independent lifts to a basis using the dimension at zero -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Columns
variable {T : Comparison a B g} {X : Split B g (RingHom.id E) b w} (C : Columns T X)

theorem invert (P : Matrix W I E) (Q : Matrix I W E) (h : P * Q = 1) :
    ∃ L : Matrix I W E, C.U * L = 1 ∧ L * C.U = 1 := by
  have hi : Function.Injective (Q * C.U).mulVec := by
    intro x y e
    have he := congrArg P.mulVec e
    rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,h,Matrix.one_mul] at he
    exact C.injective he
  obtain ⟨R,hR⟩ := Matrix.mulVec_injective_iff_isUnit.mp hi
  refine ⟨R.inv * Q,?_,?_⟩
  · have he : P * R.val = C.U := by
      rw [hR,← Matrix.mul_assoc,h,Matrix.one_mul]
    rw [← he,← Matrix.mul_assoc,Matrix.mul_assoc P R.val R.inv,R.val_inv,Matrix.mul_one,h]
  · rw [Matrix.mul_assoc,← hR,R.inv_val]

theorem filtration (L : Matrix I W E) (h : C.U * L = 1) (j : ℤ) :
    Graded.slice L w j = T.fil j := by
  ext y
  have he := C.strict (L *ᵥ y) j
  rw [mulVec_mulVec,h,one_mulVec] at he
  exact he.symm

end Columns

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.RecoveringTheFilteredComparisonFromItsGradedQuotients
section


/-! # Equivariant splitting and simultaneous recovery of all filtration steps -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

variable [Fintype H] {c : E}

theorem Comparison.splitting (T : Comparison a B g) (X : Split B g (RingHom.id E) b w)
    (P : Matrix W I E) (Q : Matrix I W E) (h : P * Q = 1)
    (hc : c * (Fintype.card H : E) = 1) :
    ∃ Y : Eigenframe a (RingHom.id E) b, ∀ j, Graded.slice Y.L w j = T.fil j := by
  choose U hU hE hF using T.equivariant X hc
  have he : ∀ h, a h * (Matrix.of fun x i ↦ U i x) =
      (Matrix.of fun x i ↦ U i x) * diagonal fun t ↦ (b t h).val := by
    intro z
    ext x i
    rw [mul_diagonal,of_apply,mul_comm]
    exact congrFun (hF i z) x
  let C : Columns T X := ⟨Matrix.of fun x i ↦ U i x,hU,hE,he⟩
  obtain ⟨L,hl,hr⟩ := C.invert P Q h
  exact ⟨⟨C.U,L,hl,hr,C.eigen⟩,C.filtration L hl⟩

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.TheGradedFermatActionOnAllRationalCharacters
section


/-! # Rational diagonal characters on the graded fibre at zero -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

def action (b : I → H →* Eˣ) (w : I → ℤ) : HodgeAction H I E where
  a := {
    toFun := fun z ↦ diagonal fun i ↦ (b i z).val
    map_one' := by simp only [map_one,Units.val_one,diagonal_one]
    map_mul' := by
      intro x y
      simp only [map_mul,Units.val_mul,diagonal_mul_diagonal] }
  d := fun j ↦ diagonal fun i ↦ if w i = j then 1 else 0
  square j := by
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split <;> simp
  comm j z := by
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]

def standard (b : I → H →* Eˣ) (w : I → ℤ) :
    Split (action b w) (RingHom.id E) (RingHom.id E) b w where
  U := 1
  L := 1
  ul := Matrix.one_mul _
  lu := Matrix.one_mul _
  eigen z := by
    rw [Matrix.one_mul,Matrix.mul_one]
    rfl
  degrees d := by
    rw [Matrix.one_mul,Matrix.mul_one]
    rfl

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.TheCommutantOfTheFullCharacterActionAtZero
section


/-! # The commutant of a family of diagonal characters of multiplicity one -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

def distinguished (d : H → I → E) : Prop :=
  ∀ i j, (∀ z, d z i = d z j) → i = j

variable {d : H → I → E}

omit [Fintype W] [DecidableEq W] [CommGroup H] in
theorem centralizer (hd : distinguished d) {M : Matrix I I E}
    (hc : ∀ z, diagonal (d z) * M = M * diagonal (d z)) :
    M = diagonal fun i ↦ M i i := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ hij]
  by_contra h
  apply hij
  refine hd i j fun z ↦ ?_
  have hm := congrArg (fun A ↦ A i j) (hc z)
  simp only [diagonal_mul,mul_diagonal] at hm
  exact mul_right_cancel₀ h (hm.trans (mul_comm _ _))

omit [CommGroup H] in
theorem diagonal_transport (hd : distinguished d)
    {U V : Matrix W I E} {L : Matrix I W E} (hu : U * L = 1)
    {r : H → Matrix W W E} (hl : ∀ z, r z * U = U * diagonal (d z))
    (hr : ∀ z, r z * V = V * diagonal (d z)) (hL : L * U = 1) :
    L * V = diagonal fun i ↦ (L * V) i i := by
  apply centralizer hd
  intro z
  have hh : diagonal (d z) * L = L * r z := by
    calc
      _ = L * (U * diagonal (d z)) * L := by rw [← Matrix.mul_assoc L U,hL,Matrix.one_mul]
      _ = _ := by rw [← hl,Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [← Matrix.mul_assoc,hh,Matrix.mul_assoc,hr,Matrix.mul_assoc]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.ACommutingFrobeniusInEveryFullFermatEigenbasis
section


/-! # A commuting operator and transport between two eigenbases -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

variable {d : H → I → E}
omit [CommGroup H] in
theorem preserved (hd : distinguished d)
    {U : Matrix W I E} {L : Matrix I W E} (hu : U * L = 1) (hL : L * U = 1)
    {r : H → Matrix W W E} (he : ∀ z, r z * U = U * diagonal (d z))
    {φ : Matrix W W E} (hc : ∀ z, φ * r z = r z * φ) :
    φ * U = U * diagonal fun i ↦ (L * (φ * U)) i i := by
  have h : ∀ z, r z * (φ * U) = φ * U * diagonal (d z) := by
    intro z
    rw [← Matrix.mul_assoc,← hc,Matrix.mul_assoc,he,Matrix.mul_assoc]
  rw [← diagonal_transport hd hu he h hL,← Matrix.mul_assoc,hu,Matrix.one_mul]

omit [CommGroup H] in
theorem move (hd : distinguished d)
    {U V : Matrix W I E} {L : Matrix I W E} (hu : U * L = 1) (hL : L * U = 1)
    {r : H → Matrix W W E} (he : ∀ z, r z * U = U * diagonal (d z))
    (hv : ∀ z, r z * V = V * diagonal (d z))
    {φ : Matrix W W E} {c : I → E} (hp : φ * U = U * diagonal c) :
    φ * V = V * diagonal c := by
  have h := diagonal_transport hd hu he hv hL
  have hcomm : diagonal c * (L * V) = L * V * diagonal c := by
    rw [h,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  calc
    _ = φ * (U * (L * V)) := by rw [← Matrix.mul_assoc U,hu,Matrix.one_mul]
    _ = _ := by
      rw [← Matrix.mul_assoc,hp,Matrix.mul_assoc,hcomm,← Matrix.mul_assoc,
        ← Matrix.mul_assoc U L,hu,Matrix.one_mul]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.TheReferenceDimensionBeforeAChangeOfCoefficientField
section


/-! # Using an invertible rectangular pair to transfer the dimension count -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

def coordinates {P : Matrix W I E} {Q : Matrix I W E} (hp : P * Q = 1)
    (hq : Q * P = 1) : (I → E) ≃ₗ[E] (W → E) :=
  LinearEquiv.ofLinear P.mulVecLin Q.mulVecLin (by
    ext x y
    simp only [LinearMap.comp_apply,mulVecLin_apply,mulVec_mulVec,hp,one_mulVec,LinearMap.id_apply])
    (by
      ext x y
      simp only [LinearMap.comp_apply,mulVecLin_apply,mulVec_mulVec,hq,one_mulVec,LinearMap.id_apply])

theorem same_dimension {P : Matrix W I F} {Q : Matrix I W F} (hp : P * Q = 1)
    (hq : Q * P = 1) : ∃ (U : Matrix W I E) (L : Matrix I W E), U * L = 1 := by
  have he : Fintype.card I = Fintype.card W := by
    simpa only [Module.finrank_pi] using (coordinates hp hq).finrank_eq
  let R : (I → E) ≃ₗ[E] (W → E) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa only [Module.finrank_pi] using he)
  refine ⟨LinearMap.toMatrix' R.toLinearMap,LinearMap.toMatrix' R.symm.toLinearMap,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_one]
  simp only [Matrix.toLin'_toMatrix',LinearEquiv.comp_coe,LinearEquiv.symm_trans_self]
  rfl

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.ThePrimeFieldOperatorUnderExtensionOfRationalScalars
section


/-! # Extending the eigenvalue computation before forming a power of Frobenius -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

variable {d : H → I → E} {r : H → Matrix W W E} {U : Matrix W I E}
    {L : Matrix I W E} {φ : Matrix W W E}

omit [CommGroup H] in
theorem change_scalars (j : E →+* F) (hd : distinguished fun z i ↦ j (d z i))
    (hu : U * L = 1) (hL : L * U = 1)
    (he : ∀ z, r z * U = U * diagonal (d z))
    (hc : ∀ z, φ * r z = r z * φ)
    {V : Matrix W I F}
    (hv : ∀ z, j.mapMatrix (r z) * V = V * diagonal (fun i ↦ j (d z i))) :
    j.mapMatrix φ * V = V * j.mapMatrix (diagonal fun i ↦ (L * (φ * U)) i i) := by
  have hd' : distinguished d := by
    intro i k h
    exact hd i k fun z ↦ congrArg j (h z)
  have hu' := congrArg (fun M ↦ M.map j) hu
  have hL' := congrArg (fun M ↦ M.map j) hL
  have he' (z : H) := congrArg (fun M ↦ M.map j) (he z)
  have hf := congrArg (fun M ↦ M.map j) (preserved hd' hu hL he hc)
  simp only [Matrix.map_mul,Matrix.map_one _ (map_zero j) (map_one j),
    Matrix.diagonal_map (map_zero j)] at hu' hL' he' hf
  simp only [RingHom.mapMatrix_apply,Matrix.diagonal_map (map_zero j)]
  exact move hd hu' hL' (r:=fun z ↦ j.mapMatrix (r z)) he' hv hf

omit [CommGroup H] in
theorem iterate {M : Matrix I I E} (h : φ * U = U * M) (n : ℕ) :
    φ ^ n * U = U * M ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.LiftingThePrimeFieldCharactersAndTheirHodgeDegrees
section



/-! # An eigenbasis compatible with the filtration on the prime field fibre -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

variable [Fintype H] [CharZero E]
theorem splitAtZero (T : Comparison a (action b w) (RingHom.id E))
    {P : Matrix W I F} {Q : Matrix I W F} (hp : P * Q = 1) (hq : Q * P = 1) :
    ∃ Y : Eigenframe a (RingHom.id E) b, ∀ j, Graded.slice Y.L w j = T.fil j := by
  obtain ⟨U,L,hu⟩ := same_dimension (E:=E) hp hq
  have h : IsUnit (Fintype.card H : E) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  exact T.splitting (standard b w) U L hu h.val_inv_mul

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.BaseChangeOfAPrimeFieldCrystalToAnUnramifiedField
section


/-! # Computing the entire semilinear iterate before choosing a character summand -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

variable {K : Type u} [Field K] (j : E →+* K) (σ : K →+* K) (φ : Matrix W W E)

def semilinear (x : W → K) := j.mapMatrix φ *ᵥ (σ ∘ x)

theorem semilinear_power (h : ∀ a, σ (j a) = j a) (n : ℕ) (x : W → K) :
    (semilinear j σ φ)^[n] x = j.mapMatrix φ ^ n *ᵥ (σ^[n] ∘ x) := by
  induction n with
  | zero => rw [pow_zero,one_mulVec]; rfl
  | succ n ih =>
    have h₀ : σ.mapMatrix (j.mapMatrix φ ^ n) = j.mapMatrix φ ^ n := by
      rw [map_pow,← RingHom.comp_apply,RingHom.mapMatrix_comp]
      have he : σ.comp j = j := RingHom.ext h
      rw [he]
    rw [Function.iterate_succ_apply',ih,semilinear]
    have he : (σ ∘ (j.mapMatrix φ ^ n *ᵥ (σ^[n] ∘ x))) =
        j.mapMatrix φ ^ n *ᵥ (σ^[n.succ] ∘ x) := by
      funext i
      rw [Function.comp_apply,σ.map_mulVec,← RingHom.mapMatrix_apply,h₀,Function.iterate_succ']
      rfl
    rw [he,mulVec_mulVec,pow_succ']

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.RecoveringTheLinearMatrixOfTheFermatIterate
section


/-! # The matrix over the coefficient closure from the arithmetic Frobenius action -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

variable {K : Type u} [Field K] (j : E →+* K) (σ : K →+* K) (φ : Matrix W W E)

theorem matrix_power (h : ∀ a, σ (j a) = j a) (n : ℕ) (hn : ∀ z, σ^[n] z = z)
    (i : K →+* F) {B : Matrix W W F}
    (he : ∀ x : W → K, B *ᵥ (i ∘ x) = i ∘ (semilinear j σ φ)^[n] x) :
    B = (i.comp j).mapMatrix φ ^ n := by
  have ht (x : W → K) :
      B *ᵥ (i ∘ x) = ((i.comp j).mapMatrix φ ^ n) *ᵥ (i ∘ x) := by
    rw [he,semilinear_power j σ φ h,show σ^[n] ∘ x = x from funext fun y ↦ hn (x y)]
    funext t
    rw [Function.comp_apply,i.map_mulVec,← RingHom.mapMatrix_apply,map_pow,
      ← RingHom.comp_apply,RingHom.mapMatrix_comp]
  ext s t
  have hx : i ∘ (Pi.single t 1 : W → K) = Pi.single t 1 := by
    funext k
    by_cases hk : k = t
    · subst k
      simp
    · simp [hk]
  have H := ht (Pi.single t 1)
  rw [hx,mulVec_single_one,mulVec_single_one] at H
  exact congrFun H s

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.TheSizeOfEachGradeOfTheUnsplitFermatModule
section


/-! # Dimension of a successive quotient from the graded comparison -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

theorem countDegree (T : Comparison a (action b w) (RingHom.id E)) (j : ℤ) :
    (∑ i, if w i = j then 1 else 0) + finrank E (T.fil (j+1)) = finrank E (T.fil j) := by
  have h := (nextPart T.fil j).finrank_quotient_add_finrank
  have e : finrank E (nextPart T.fil j) = finrank E (T.fil (j+1)) :=
    (Submodule.comapSubtypeEquivOfLe (T.decreasing (show j ≤ j+1 by omega))).finrank_eq
  rw [(T.graded j).finrank_eq,e] at h
  refine Eq.trans (congrArg (· + finrank E (T.fil (j+1))) ?_) h
  change _ = (diagonal (fun i ↦ if w i = j then (1:E) else 0)).rank
  rw [rank_diagonal,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  congr 1
  ext x
  by_cases hx : w x = j <;> simp [hx]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.RecoveringTheFullFermatDimensionFromTheHodgeBounds
section


/-! # Recovering the size of the ambient space from the Hodge bounds -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

theorem sizeFromGrades (T : Comparison a (action b w) (RingHom.id E)) (n : ℕ)
    (hl : T.fil 0 = ⊤) (hu : T.fil n = ⊥) (hw : ∀ i, 0 ≤ w i ∧ w i < (n:ℤ)) :
    Fintype.card W = Fintype.card I := by
  have h (m : ℕ) : (∑ i, if w i < (m:ℤ) then 1 else 0) + finrank E (T.fil m) =
      Fintype.card W := by
    induction m with
    | zero =>
      have hz (i : I) : ¬ w i < 0 := not_lt.mpr (hw i).1
      rw [Nat.cast_zero,hl]
      simp [hz,finrank_pi]
    | succ m ih =>
      have eh : (∑ i, if w i < (m:ℤ)+1 then (1:ℕ) else 0) =
          (∑ i, if w i < (m:ℤ) then (1:ℕ) else 0) +
          (∑ i, if w i = (m:ℤ) then (1:ℕ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> omega
      rw [Nat.cast_succ,eh,add_assoc,countDegree T,ih]
  have hn := (h n).symm
  rw [hu] at hn
  simpa [show ∀ i, w i < (n:ℤ) from fun i ↦ (hw i).2] using hn

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end
