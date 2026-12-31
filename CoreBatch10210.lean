import BUFM.SubgroupHull
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.FiniteStability
import BUFM.SingleDiagonal
import CoreBatch00195
import Mathlib.RingTheory.PowerSeries.Inverse


-- BlkPoints
section






/-! # Common specializations over an algebraically closed field -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open scoped TensorProduct
variable {k : Type u} [Field k] [IsAlgClosed k] {R B C : Type u}
  [CommRing R] [CommRing B] [CommRing C]
  [Algebra k R] [Algebra k B] [Algebra k C]

theorem closedPoint (B : Type u) [CommRing B] [Nontrivial B]
    [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  letI := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let f : B ⧸ m →ₐ[k] k := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ k m)⟩

theorem commonDomain [IsDomain B] [IsDomain C] [Algebra.FiniteType k B]
    [Algebra.FiniteType k C] (f : R →ₐ[k] B) (g : R →ₐ[k] C)
    (hf : Injective f) (hg : Injective g) :
    ∃ (a : B →ₐ[k] k) (b : C →ₐ[k] k), ∀ r, a (f r) = b (g r) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  haveI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  haveI := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R B C hf hg
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k R C
  haveI : Algebra.FiniteType k (B ⊗[R] C) :=
    Algebra.FiniteType.trans (S:=B) inferInstance inferInstance
  obtain ⟨e⟩ := closedPoint (k:=k) (B ⊗[R] C)
  let l : B →ₐ[k] B ⊗[R] C := Algebra.TensorProduct.includeLeft
  let t : C →ₐ[k] B ⊗[R] C := Algebra.TensorProduct.includeRight.restrictScalars k
  exact ⟨e.comp l,e.comp t,fun r ↦ congrArg e (by
    let l' : B →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeLeft
    let t' : C →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeRight
    exact (l'.commutes r).trans (t'.commutes r).symm)⟩



theorem commonPoint [Nontrivial B] [Algebra.FiniteType k B]
    [Algebra.FiniteType k C] (f : R →ₐ[k] B) (g : R →ₐ[k] C)
    (eq : RingHom.ker f = RingHom.ker g) :
    ∃ (a : B →ₐ[k] k) (b : C →ₐ[k] k), ∀ r, a (f r) = b (g r) := by
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes (RingHom.ker_ne_top f)
  obtain ⟨u,hu,_,eu⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes
    (I:=⊥) f.toRingHom p hp
  rw [eq] at hp
  obtain ⟨v,hv,_,ev⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes
    (I:=⊥) g.toRingHom p hp
  have eu := eu.trans ev.symm
  let h := u.quotientMapₐ (I:=u.comap f.toRingHom) f le_rfl
  let t := Ideal.quotientMapₐ v g (le_of_eq eu)
  have hv' : Injective t := by
    suffices ∀ (P : Ideal R) (e : P = v.comap g.toRingHom),
        Injective (Ideal.quotientMapₐ v g (le_of_eq e)) from this _ eu
    rintro _ rfl
    exact Ideal.quotientMap_injective (I:=v) (f:=g.toRingHom)
  obtain ⟨a,b,he⟩ := commonDomain h t (Ideal.quotientMap_injective (I:=u) (f:=f.toRingHom)) hv'
  exact ⟨a.comp (Ideal.Quotient.mkₐ k u),b.comp (Ideal.Quotient.mkₐ k v),
    fun r ↦ he (Ideal.Quotient.mk _ r)⟩

end BUFM.SingleBlock.Direct
end

end


-- BlkCoordinates
section



/-! # Coordinates of matrices over an auxiliary algebra -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

abbrev gl {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : GL ι A →* GL ι B :=
  GeneralLinearGroup.map f

abbrev base (R : Type u) [CommRing R] [Algebra k R] : GL ι k →* GL ι R :=
  gl (algebraMap k R)

theorem gl_id (A : GL ι R) : gl (RingHom.id R) A = A := by
  apply Units.ext
  ext i j
  rfl

theorem gl_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (P : GL ι A) :
    gl g (gl f P) = gl (g.comp f) P := by
  apply Units.ext
  ext i j
  rfl

theorem gl_base (φ : R →ₐ[k] S) (P : GL ι k) :
    gl φ.toRingHom (base R P) = base S P := by
  apply Units.ext
  ext i j
  exact φ.commutes _

@[simp] theorem specialize (φ : R →ₐ[k] k) (P : GL ι k) :
    gl φ.toRingHom (base R P) = P := by
  apply Units.ext
  ext i j
  exact φ.commutes _

abbrev evalGL (P : GL ι R) : Pol ι k →ₐ[k] R :=
  aeval fun s : Bool × ι × ι ↦ if s.1 then P.inv s.2.1 s.2.2 else P.val s.2.1 s.2.2


theorem comp_eval (φ : R →ₐ[k] S) (P : GL ι R) (p : Pol ι k) :
    φ (evalGL P p) = evalGL (gl φ.toRingHom P) p := by
  change (φ.comp (evalGL P)) p = _
  unfold evalGL
  rw [comp_aeval]
  apply congrArg (fun f : Bool × ι × ι → S ↦ aeval f p)
  funext ⟨b,i,j⟩
  cases b <;> rfl

theorem comp_plug (φ : R →ₐ[k] k) (P : GL ι R) (p : Pol ι k) :
    φ (evalGL P p) = plug (gl φ.toRingHom P) p := comp_eval φ P p

theorem eval_entry (P : GL ι R) (i j : ι) :
    evalGL P (X (R:=k) (false,i,j)) = P.val i j := aeval_X _ _

theorem specializeEqual (φ : R →ₐ[k] k) (ψ : S →ₐ[k] k) (P : GL ι R) (Q : GL ι S)
    (e : ∀ p : Pol ι k, φ (evalGL P p) = ψ (evalGL Q p)) :
    gl φ.toRingHom P = gl ψ.toRingHom Q := by
  apply Units.ext
  ext i j
  simpa only [eval_entry,gl,GeneralLinearGroup.map_apply] using e (X (false,i,j))


end BUFM.SingleBlock.Direct
end

end


-- BlkFamily
section


/-! # Finite-type coordinate algebra of a family of tuples -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

variable {Y : Type u} {J : Type v} [Finite J]
  (a : J → Y → GL ι k)

def generators (s : J × Bool × ι × ι) (y : Y) : k := coords (a s.1 y) s.2

abbrev Functions := Algebra.adjoin k (Set.range (generators a))

theorem functionsFinite : Algebra.FiniteType k (Functions a) := by
  rw [← Subalgebra.fg_iff_finiteType]
  let h := Set.finite_range (generators a)
  exact ⟨h.toFinset,by rw [Set.Finite.coe_toFinset]⟩

def sample (y : Y) : Functions a →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : Y ↦ k) y).comp (Functions a).val

theorem sample_ext {r s : Functions a} (h : ∀ y : Y, sample a y r = sample a y s) : r = s :=
  Subtype.ext (funext h)

def forward (j : J) : Matrix ι ι (Functions a) :=
  Matrix.of fun i l ↦ ⟨generators a (j,false,i,l),Algebra.subset_adjoin (Set.mem_range_self _)⟩

def backward (j : J) : Matrix ι ι (Functions a) :=
  Matrix.of fun i l ↦ ⟨generators a (j,true,i,l),Algebra.subset_adjoin (Set.mem_range_self _)⟩

theorem map_forward (y : Y) (j : J) :
    (sample a y).toRingHom.mapMatrix (forward a j) = (a j y).val := by ext; rfl

theorem map_backward (y : Y) (j : J) :
    (sample a y).toRingHom.mapMatrix (backward a j) = (a j y).inv := by ext; rfl

theorem matrix_ext {P Q : Matrix ι ι (Functions a)}
    (h : ∀ y : Y, (sample a y).toRingHom.mapMatrix P = (sample a y).toRingHom.mapMatrix Q) :
    P = Q := by
  apply Matrix.ext
  intro i j
  exact sample_ext a fun y ↦ congrArg (fun Z : Matrix ι ι k ↦ Z i j) (h y)

def universal (j : J) : GL ι (Functions a) :=
  ⟨forward a j,backward a j, matrix_ext a (fun y ↦ by
    rw [map_mul,map_forward,map_backward,Units.val_inv,map_one]),
    matrix_ext a (fun y ↦ by rw [map_mul,map_forward,map_backward,Units.inv_val,map_one])⟩

@[simp] theorem sample_universal (y : Y) (j : J) :
    gl (sample a y).toRingHom (universal a j) = a j y := Units.ext (map_forward a y j)

theorem zero_iff (r : Functions a) : r = 0 ↔ ∀ y, sample a y r = 0 :=
  ⟨fun h y ↦ by rw [h,map_zero],fun h ↦ sample_ext a (fun y ↦ (h y).trans (map_zero _).symm)⟩

theorem special_hull (j : J) (φ : Functions a →ₐ[k] k)
    {H : Subgroup (GL ι k)} (h : ∀ y, a j y ∈ H) :
    gl φ.toRingHom (universal a j) ∈ hull H := by
  intro p hp
  rw [← comp_plug]
  have hz : evalGL (universal a j) p = 0 := (zero_iff a _).mpr fun y ↦ by
    rw [comp_plug,sample_universal]
    exact hp _ (h y)
  rw [hz,map_zero]


end BUFM.SingleBlock.Direct
end

end


-- BlkCoset
section


/-! # Coordinate rings of double cosets -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

open MvPolynomial
variable {x y z : GL ι k}

/-- Membership in the affine closure of a double coset within GL. -/
def Near (H S : Subgroup (GL ι k)) (x y : GL ι k) : Prop :=
  ∀ p : Pol ι k, (∀ a ∈ H, ∀ b ∈ S, plug (a*x*b) p = 0) → plug y p = 0

theorem nearSelf (H S : Subgroup (GL ι k)) (x : GL ι k) : Near H S x x := by
  intro p hp
  simpa using hp 1 H.one_mem 1 S.one_mem

theorem Near.move (h : Near H S x y) {a b : GL ι k} (ha : a ∈ H) (hb : b ∈ S) :
    Near H S x (a*y*b) := by
  intro p hp
  obtain ⟨q,hq⟩ := (((morph_const a).mul morph_id).mul (morph_const b)).pull p
  refine (hq y).symm.trans (h q ?_)
  intro u hu v hv
  refine (hq _).trans ?_
  change plug (a * (u*x*v) * b) p = 0
  simpa only [mul_assoc] using hp _ (H.mul_mem ha hu) _ (S.mul_mem hv hb)

theorem Near.trans (h : Near H S x y) (l : Near H S y z) : Near H S x z :=
  fun p hp ↦ l p (fun _ ha _ hb ↦ h.move ha hb p hp)

def pair (H S : Subgroup (GL ι k)) (b : Bool) (z : H × S) : GL ι k :=
  if b then z.1.val else z.2.val

abbrev orbit (H S : Subgroup (GL ι k)) (x : GL ι k) : GL ι (Functions (pair H S)) :=
  universal (pair H S) true * base _ x * universal (pair H S) false

theorem vanishOrbit (H S : Subgroup (GL ι k)) (x : GL ι k) (p : Pol ι k) :
    evalGL (orbit H S x) p = 0 ↔ ∀ a ∈ H, ∀ b ∈ S, plug (a*x*b) p = 0 := by
  rw [zero_iff (pair H S)]
  simp only [comp_plug,orbit,map_mul,sample_universal,specialize,pair,if_true,Bool.false_eq_true,if_false]
  exact ⟨fun h a ha b hb ↦ h (⟨a,ha⟩,⟨b,hb⟩),fun h t ↦ h _ t.1.property _ t.2.property⟩

theorem Near.ker_le (h : Near H S x y) :
    RingHom.ker (evalGL (k:=k) (orbit H S x)) ≤ RingHom.ker (evalGL (k:=k) (orbit H S y)) := by
  intro p hp
  exact (vanishOrbit _ _ _ _).mpr fun _ ha _ hb ↦
    h.move ha hb p ((vanishOrbit _ _ _ _).mp hp)

theorem meet [IsAlgClosed k] (hH : hull H = H) (hS : hull S = S)
    (hx : Near H S x y) (hy : Near H S y x) :
    ∃ a ∈ H, ∃ b ∈ S, a*x = y*b := by
  haveI := functionsFinite (pair H S)
  obtain ⟨f,g,h⟩ := commonPoint _ _ (le_antisymm hx.ker_le hy.ker_le)
  have hm := specializeEqual f g (orbit H S x) (orbit H S y) h
  simp only [orbit,map_mul,specialize] at hm
  have a (φ : Functions (pair H S) →ₐ[k] k) :
      gl φ.toRingHom (universal (pair H S) true) ∈ H := by
    exact (le_of_eq hH) (special_hull (pair H S) true φ (H:=H) (fun z ↦ z.1.property))
  have b (φ : Functions (pair H S) →ₐ[k] k) :
      gl φ.toRingHom (universal (pair H S) false) ∈ S := by
    exact (le_of_eq hS) (special_hull (pair H S) false φ (H:=S) (fun z ↦ z.2.property))
  refine ⟨_,H.mul_mem (H.inv_mem (a g)) (a f),_,S.mul_mem (b g) (S.inv_mem (b f)),?_⟩
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc y,← mul_assoc,eq_mul_inv_iff_mul_eq]
  simpa only [mul_assoc] using hm


end BUFM.SingleBlock.Direct
end

end


-- BlkUpper
section


/-! # Closed upper block subgroups for flags and lines -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

variable {β : Type v} [LinearOrder β]

def par (k : Type u) [Field k] (r : ι → β) : Subgroup (GL ι k) where
  carrier := {g | g.val.BlockTriangular r}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb
  inv_mem' {x} h := by
    change (x⁻¹).val.BlockTriangular r
    haveI := x.invertible
    rw [GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h

theorem par_closed (k : Type u) [Field k] (r : ι → β) :
    hull (par k r) = par k r := by
  refine le_antisymm ?_ (le_hull _)
  intro x hx i j hij
  refine (eval_entry (k:=k) x i j).symm.trans (hx _ ?_)
  intro a ha
  exact (eval_entry (k:=k) a i j).trans (ha hij)

abbrev trig (ι k : Type u) [Field k] [Fintype ι] [LinearOrder ι] :=
  par k (id : ι → ι)

def code (j : ι) (i : ι) : ℕ := if i = j then 0 else 1

abbrev line (k : Type u) [Field k] (j : ι) := par k (code j)

theorem inLine (j : ι) : A ∈ line k j ↔ ∀ i, i ≠ j → A.val i j = 0 := by
  refine ⟨fun h i hi ↦ h (by simp [code, hi]),?_⟩
  intro h a b hab
  by_cases e : b = j
  · subst b; exact h a (fun ha ↦ by subst a; exact lt_irrefl _ hab)
  · simp [code,e] at hab
    split at hab <;> omega


end BUFM.SingleBlock.Direct
end

end


-- BlkFinite
section


/-! # Specialization inside finite-type subalgebras -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
  {H S : Subgroup (GL ι k)}

def entries (A : GL ι F) : Set F :=
  Set.range (coords A)
theorem finEntries (A : GL ι F) : (entries A).Finite := Set.finite_range _

theorem finiteModel (k : Type u) [Field k] [Algebra k F] {s : Set F}
    (hs : s.Finite) : ∃ V : Subalgebra k F, Algebra.FiniteType k V ∧ s ⊆ V := by
  refine ⟨Algebra.adjoin k s,?_,Algebra.subset_adjoin⟩
  rw [← Subalgebra.fg_iff_finiteType]
  exact ⟨hs.toFinset,by rw [Set.Finite.coe_toFinset]⟩

theorem liftUnit (x : Fˣ) (hx : x.val ∈ U) (hy : x.inv ∈ U) :
    ∃ v : Uˣ, Units.map U.val.toMonoidHom v = x := by
  refine ⟨⟨⟨x.val,hx⟩,⟨x.inv,hy⟩,?_,?_⟩,Units.ext rfl⟩
  · exact Subtype.ext x.val_inv
  · exact Subtype.ext x.inv_val

theorem liftMatrix {A : GL ι F} (h : entries A ⊆ U) :
    ∃ P : GL ι U, gl U.val.toRingHom P = A := by
  let X : Matrix ι ι U := Matrix.of fun i j ↦
    ⟨A.val i j, h (Set.mem_range_self (f:=coords A) (false,i,j))⟩
  let Y : Matrix ι ι U := Matrix.of fun i j ↦
    ⟨A.inv i j, h (Set.mem_range_self (f:=coords A) (true,i,j))⟩

  let f : Matrix ι ι U →+* Matrix ι ι F := U.val.toRingHom.mapMatrix
  have hx : f X = A.val := by ext; rfl
  have hy : f Y = A.inv := by ext; rfl
  have hi : Injective f := by
    intro P Q e
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun M : Matrix ι ι F ↦ M i j) e)
  exact ⟨⟨X,Y,hi (by rw [map_mul,map_one,hx,hy,A.val_inv]),
    hi (by rw [map_mul,map_one,hx,hy,A.inv_val])⟩,Units.ext hx⟩

def Over (H : Subgroup (GL ι k)) (A : GL ι R) : Prop :=
  ∀ p ∈ equations H, evalGL A p = 0

theorem Over.point {A : GL ι R} (h : Over H A) (φ : R →ₐ[k] k) :
    gl φ.toRingHom A ∈ hull H := by
  intro p hp
  rw [← comp_plug,h p hp,map_zero]

theorem Over.descend {A : GL ι F} {P : GL ι U} (h : Over H A)
    (e : gl U.val.toRingHom P = A) : Over H P := by
  intro p hp
  apply (show Injective U.val from fun _ _ h ↦ Subtype.ext h)
  rw [map_zero,comp_eval,e,h p hp]


end BUFM.SingleBlock.Direct
end

end


-- BlkExtend
section


/-! # Extension of orbit identities to larger coefficient fields -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {x y : GL ι k}

theorem testZero [IsAlgClosed k] {s : Set F} (hs : s.Finite) {q : F}
    (h : ∀ (U : Subalgebra k F), s ⊆ U →
      ∀ (r : U), U.val r = q → ∀ φ : U →ₐ[k] k, φ r = 0) : q = 0 := by
  by_contra hq
  obtain ⟨B,hB,i⟩ := finiteModel k ((hs.insert q).insert q⁻¹)
  let r : B := ⟨q,i (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let t : B := ⟨q⁻¹,i (Set.mem_insert _ _)⟩
  have ht : r * t = 1 := Subtype.ext (mul_inv_cancel₀ hq)
  obtain ⟨φ⟩ := closedPoint (k:=k) B
  have he := congrArg φ ht
  rw [map_mul,map_one,h B (fun _ a ↦ i (.inr (.inr a))) r rfl φ,zero_mul] at he
  exact zero_ne_one he

theorem overBy [IsAlgClosed k] {s : Set F} (hs : s.Finite) {A : GL ι F}
    (h : ∀ (U : Subalgebra k F), s ⊆ U → ∀ P : GL ι U,
      gl U.val.toRingHom P = A → ∀ φ : U →ₐ[k] k, gl φ.toRingHom P ∈ H) :
    Over H A := by
  intro p hp
  apply testZero (k:=k) (hs.union (finEntries A))
  intro U hu r er φ
  obtain ⟨P,eP⟩ := liftMatrix (A:=A) ((Set.subset_union_right).trans hu)
  have he : r = evalGL P p := by
    apply Subtype.ext
    exact er.trans ((comp_eval U.val P p).trans (congrArg (fun Z ↦ evalGL Z p) eP)).symm
  rw [he,comp_plug]
  exact hp _ (h U (Set.subset_union_left.trans hu) P eP φ)

theorem Near.extend [IsAlgClosed k] (hH : hull H = H) (hT : hull T = T)
    (h : Near H T x y) {A B : GL ι F} (ha : Over H A) (hb : Over T B)
    (p : Pol ι k) (hp : ∀ a ∈ H, ∀ b ∈ T, plug (a*x*b) p = 0) :
    evalGL (A * base F y * B) p = 0 := by
  apply testZero (k:=k) ((finEntries A).union (finEntries B))
  intro U hu r er φ
  obtain ⟨P,eP⟩ := liftMatrix (A:=A) (Set.subset_union_left.trans hu)
  obtain ⟨Q,eQ⟩ := liftMatrix (A:=B) (Set.subset_union_right.trans hu)
  have he : r = evalGL (P * base U y * Q) p := by
    apply Subtype.ext
    change U.val r = U.val _
    rw [er,comp_eval,map_mul,map_mul,gl_base,eP,eQ]
  rw [he,comp_plug,map_mul,map_mul,specialize]
  exact h.move ((le_of_eq hH) ((ha.descend eP).point φ))
    ((le_of_eq hT) ((hb.descend eQ).point φ)) p hp


end BUFM.SingleBlock.Direct
end

end


-- BlkLimit
section



/-! # Integral specialization of flags -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {x y : GL ι k}

variable {β : Type v} [LinearOrder β] {r : ι → β}

theorem overPar [IsAlgClosed k] {B : GL ι F} (h : B ∈ par F r) :
    Over (par k r) B := by
  refine overBy Set.finite_empty ?_
  intro U _ P e φ i j h₀
  have hj : P.val i j = 0 := by
    have hb := show B.val i j = 0 from h h₀
    rw [← e] at hb
    exact Subtype.ext hb
  change φ (P.val i j) = 0
  rw [hj,map_zero]

theorem Near.specializeAt [IsAlgClosed k] (hH : hull H = H)
    (h : Near H (par k r) x y) {A : GL ι F} (ha : Over H A)
    (f : R →ₐ[k] F) (hf : Injective f) (π : R →ₐ[k] k) {P : GL ι R}
    {B : GL ι F} (hb : B ∈ par F r)
    (e : gl f.toRingHom P = A * base F y * B) :
    Near H (par k r) x (gl π.toRingHom P) := by
  intro p hp
  have he : evalGL P p = 0 := by
    apply hf
    rw [map_zero,comp_eval,e]
    exact h.extend hH (par_closed k r) ha (overPar hb) p hp
  rw [← comp_plug,he,map_zero]

theorem Near.limit [IsAlgClosed k] [IsDomain R] [ValuationRing R]
    [Algebra R F] [IsFractionRing R F] [IsScalarTower k R F]
    (hH : hull H = H) (h : Near H (par k r) x y) (hr : Monotone r)
    {A : GL ι F} (ha : Over H A) (π : R →ₐ[k] k) :
    ∃ (P : GL ι R) (b : GL ι F), Upper b ∧ gl (algebraMap R F) P = A * base F y * b ∧
      Near H (par k r) x (gl π.toRingHom P) := by
  obtain ⟨g,hg⟩ := Reduction.IntegralFlags.triangularize R (A * base F y) Finset.univ
  let q := gl (algebraMap R F) g * (A * base F y)
  have hq : q ∈ trig ι F := fun {_ j} hj ↦ hg j (Finset.mem_univ j) _ hj
  have hb := (trig ι F).inv_mem hq
  have e : gl (algebraMap R F) (g⁻¹) = A * base F y * q⁻¹ := by
    unfold q
    rw [map_inv,_root_.mul_inv_rev,mul_inv_cancel_left]
  have hr' : q⁻¹ ∈ par F r := by
    intro i j hji
    exact hb (hr.reflect_lt hji)
  exact ⟨g⁻¹,q⁻¹,hb,e,h.specializeAt hH ha (IsScalarTower.toAlgHom k R F)
    (IsFractionRing.injective R F) π hr' e⟩


end BUFM.SingleBlock.Direct
end

end


-- BlkRay
section


/-! # Diagonal one-parameter subgroups -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {x y : GL ι k}

def dia (a : ι → Rˣ) : GL ι R :=
  ⟨diagonal (fun i ↦ (a i).val),diagonal (fun i ↦ (a i).inv),
    by rw [diagonal_mul_diagonal]; simp,by rw [diagonal_mul_diagonal]; simp⟩

@[simp] theorem dia_val (a : ι → Rˣ) : (dia a).val = diagonal (fun i ↦ (a i).val) := rfl

theorem dia_mul (a b : ι → Rˣ) :
    dia (fun i ↦ a i * b i) = dia a * dia b := by
  apply Units.ext
  rw [Units.val_mul,dia_val,dia_val,dia_val,diagonal_mul_diagonal]
  rfl

theorem dia_inv (a : ι → Rˣ) :
    dia (fun i ↦ (a i)⁻¹) = (dia a)⁻¹ := by apply Units.ext; rfl

theorem dia_gl (f : R →+* S) (a : ι → Rˣ) :
    gl f (dia a) = dia (fun i ↦ Units.map f.toMonoidHom (a i)) := by
  apply Units.ext
  ext i j
  by_cases e : i = j
  · subst j; simp [gl,GeneralLinearGroup.map_apply]
  · simp [gl,GeneralLinearGroup.map_apply,diagonal_apply_ne _ e]

def ray (a : ι → ℤ) (z : Rˣ) := dia (fun i ↦ z ^ a i)

theorem ray_add (a b : ι → ℤ) (z : Rˣ) :
    ray (fun i ↦ a i + b i) z = ray a z * ray b z := by
  simp only [ray,zpow_add,dia_mul]

theorem ray_neg (a : ι → ℤ) (z : Rˣ) :
    ray (fun i ↦ -a i) z = (ray a z)⁻¹ := by
  simp only [ray,zpow_neg,dia_inv]

theorem ray_gl (f : R →+* S) (a : ι → ℤ) (z : Rˣ) :
    gl f (ray a z) = ray a (Units.map f.toMonoidHom z) := by
  simp only [ray,dia_gl,map_zpow]

@[simp] theorem ray_one (a : ι → ℤ) : ray a (1 : Rˣ) = 1 := by
  apply Units.ext
  simp [ray]

theorem ray_entry (a : ι → ℤ) (z : Rˣ) (X : GL ι R) (i j : ι) :
    (ray a z * X * (ray a z)⁻¹).val i j = (z ^ (a i - a j)).val * X.val i j := by
  rw [← ray_neg,Units.val_mul,Units.val_mul,ray,ray,dia_val,dia_val,
    Matrix.mul_diagonal,diagonal_mul,sub_eq_add_neg,zpow_add,Units.val_mul]
  ring

def Supported (D : Subgroup (GL ι k)) (a : ι → ℤ) : Prop :=
  ∀ z : kˣ, ray a z ∈ D

theorem Supported.neg {a : ι → ℤ} (h : Supported H a) : Supported H fun i ↦ -a i :=
  fun z ↦ by rw [ray_neg]; exact H.inv_mem (h z)


end BUFM.SingleBlock.Direct
end

end


-- BlkPole
section



/-! # Poles in a column and reduction of its pivot -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

open PowerSeries
abbrev PS (k : Type u) [Field k] := PowerSeries k
abbrev FF (k : Type u) [Field k] := FractionRing (PS k)
abbrev emb (k : Type u) [Field k] := algebraMap (PS k) (FF k)

def zeroAt (k : Type u) [Field k] : PS k →ₐ[k] k :=
  { constantCoeff k with commutes' := fun t ↦ constantCoeff_C t }

def unif (k : Type u) [Field k] : (FF k)ˣ :=
  Units.mk0 (emb k PowerSeries.X)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero)

@[simp] theorem zeroAt_X : zeroAt k PowerSeries.X = 0 := constantCoeff_X

theorem pole {a b : PS k} {t : ℤ} (ht : t < 0) {c : k} (hc : c ≠ 0) (d : k)
    (h : emb k a = ((unif k ^ t).val * algebraMap k (FF k) c + algebraMap k (FF k) d) *
      emb k b) : zeroAt k b = 0 := by
  let n := (-t).toNat
  have hn : 0 < n := by dsimp [n];omega
  have he : emb k (PowerSeries.X^n) * (unif k ^ t).val = 1 := by
    rw [map_pow]
    change (unif k).val ^ n * (unif k ^ t).val = 1
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,← zpow_add]
    rw [show (n : ℤ) + t = 0 by dsimp [n]; omega,zpow_zero,Units.val_one]

  have e : PowerSeries.X^n * a =
      (algebraMap k (PS k) c + PowerSeries.X^n * algebraMap k (PS k) d) * b := by
    apply IsFractionRing.injective (PS k) (FF k)
    rw [map_mul,show algebraMap (PS k) (FF k) a = _ from h,
      ← mul_assoc,mul_add,← mul_assoc,he,one_mul,map_mul,map_add,map_mul,
      IsScalarTower.algebraMap_apply k (PS k) (FF k) c,
      IsScalarTower.algebraMap_apply k (PS k) (FF k) d]
  have hh := congrArg (zeroAt k) e
  rw [map_mul,map_pow,zeroAt_X,zero_pow hn.ne',zero_mul,map_mul,map_add,map_mul,map_pow,
    zeroAt_X,zero_pow hn.ne',zero_mul,add_zero,AlgHom.commutes,Algebra.id.map_eq_id] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hc


end BUFM.SingleBlock.Direct
end

end


-- BlkTail
section


/-! # Partial triangularity of columns -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

variable {i j r : ι}

/-- All earlier columns are in echelon position. -/
def Clear (A : GL ι k) (i : ι) : Prop := ∀ a < i, ∀ b > a, A.val b a = 0
def Bound (A : GL ι k) (i j : ι) : Prop := ∀ b > j, A.val b i = 0

theorem Clear.left {X : GL ι k} (h : Clear A i) (hx : Upper X) :
    Clear (X*A) i := by
  intro a ha b hb
  rw [Units.val_mul,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_ge l b with hl|hl
  · rw [hx hl,zero_mul]
  rw [h a ha l (lt_of_lt_of_le hb hl),mul_zero]

theorem Clear.right {X : GL ι k} (h : Clear A i) (hx : Upper X) :
    Clear (A*X) i := by
  intro a ha b hb
  rw [Units.val_mul,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_ge a l with hl|hl
  · rw [hx hl,mul_zero]
  rw [h l (lt_of_le_of_lt hl ha) b (lt_of_le_of_lt hl hb),zero_mul]

theorem Clear.scale {X : GL ι k} (h : Clear A i) (hx : Upper X) (hr : i ≤ r) :
    (A*X).val r i = A.val r i * X.val i i := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · intro l _ hi
    rcases lt_or_gt_of_ne hi with hl|hl
    · rw [h l hl r (lt_of_lt_of_le hl hr),zero_mul]
    rw [hx hl,mul_zero]
  simp

theorem Bound.left {X : GL ι k} (h : Bound A i j) (hx : Upper X) :
    Bound (X*A) i j := by
  intro b hb
  rw [Units.val_mul,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_ge l b with hl|hl
  · rw [hx hl,zero_mul]
  rw [h l (lt_of_lt_of_le hb hl),mul_zero]

theorem Bound.last {X : GL ι k} (h : Bound A i j) (hx : Upper X) :
    (X*A).val j i = X.val j j * A.val j i := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single j]
  · intro b _ he
    rcases lt_or_gt_of_ne he with hb|hb
    · rw [hx hb,zero_mul]
    rw [h b hb,mul_zero]
  simp

theorem Clear.baseField (h : Clear A i) (F : Type u) [Field F] [Algebra k F] :
    Clear (base F A) i := by
  intro a ha b hb
  rw [base,gl,GeneralLinearGroup.map_apply,h _ ha _ hb,map_zero]

theorem Bound.baseField (h : Bound A i j) (F : Type u) [Field F] [Algebra k F] :
    Bound (base F A) i j := by
  intro b hb
  rw [base,gl,GeneralLinearGroup.map_apply,h _ hb,map_zero]


end BUFM.SingleBlock.Direct
end

end


-- BlkUniversal
section


/-! # Conjugation curves inside the derived group -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 30000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {x y : GL ι k}

variable {w : ι → ℤ}

theorem gl_injective {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Injective f) : Injective (gl (ι:=ι) f) := by
  intro X Y h
  apply Units.ext
  ext i j
  exact hf (congrArg (fun Z : GL ι B ↦ Z.val i j) h)

theorem extendWord [IsAlgClosed k] (z : Fˣ)
    (f : ∀ (R : Type u) [CommRing R] [Algebra k R], Rˣ → GL ι R)
    (hf : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (ρ : A →ₐ[k] B) (x : Aˣ), gl ρ.toRingHom (f A x) =
        f B (Units.map ρ.toRingHom.toMonoidHom x))
    (h : ∀ x : kˣ, f k x ∈ H) : Over H (f F z) := by
  apply overBy ((Set.finite_singleton z.inv).insert z.val)
  intro V hv P hp φ
  obtain ⟨u,hu⟩ := liftUnit (U:=V) z (hv (.inl rfl)) (hv (.inr rfl))
  have e : P = f V u := by
    apply gl_injective V.val.toRingHom (fun _ _ h ↦ Subtype.ext h)
    rw [hp,hf V.val u]
    exact congrArg (f F) hu.symm
  rw [e,hf φ u]
  exact h _

theorem Supported.over [IsAlgClosed k] (h : Supported H w) (z : Fˣ) :
    Over H (ray w z) :=
  extendWord z (fun _ _ _ ↦ ray w) (fun ρ x ↦ ray_gl ρ.toRingHom w x) h

theorem Supported.commutator [IsAlgClosed k] (h : Supported H w)
    {A : GL ι k} (ha : A ∈ H) (z : Fˣ) :
    Over (hull ⁅H,H⁆) (⁅ray w z,base F A⁆) := by
  refine extendWord (H:=hull ⁅H,H⁆) (F:=F) z (fun R _ _ (y : Rˣ) ↦ ⁅ray w y,base R A⁆) ?_ ?_
  · intro R S _ _ _ _ ρ x
    rw [map_commutatorElement,ray_gl,gl_base]
  · intro x
    have he : base k A = A := by apply Units.ext; ext; rfl
    change ⁅ray w x,base k A⁆ ∈ hull ⁅H,H⁆
    rw [he]
    exact le_hull _ (Subgroup.commutator_mem_commutator (h x) ha)


end BUFM.SingleBlock.Direct
end

end


-- BlkAdjacent
section



/-! # The first two surviving entries of a column -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}

variable {i j r : ι} {w : ι → ℤ}

theorem Bound.previous (h : Bound B i j) (hc : r ⋖ j) (ha : Upper A) :
    (A*B).val r i = A.val r r * B.val r i + A.val r j * B.val j i := by
  rw [Units.val_mul,Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ ({r,j} : Finset ι)) (f:=fun l ↦ A.val r l * B.val l i)]
  · rw [Finset.sum_pair hc.1.ne]
  intro b _ hb
  rcases lt_or_ge b r with h₁|h₁
  · rw [ha h₁,zero_mul]
  rcases lt_or_ge j b with h₂|h₂
  · rw [h b h₂,mul_zero]
  exact (hb (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hc.eq_or_eq h₁ h₂)).elim

theorem upperConj (ha : Upper A) (w : ι → ℤ) (z : Fˣ) :
    Upper (ray w z * base F A * (ray w z)⁻¹) := by
  intro i j h
  rw [ray_entry,base,gl,GeneralLinearGroup.map_apply,ha h,map_zero,mul_zero]

theorem upperBase (ha : Upper A) (F : Type u) [Field F] [Algebra k F] :
    Upper (base F A) := by
  intro i j h
  rw [base,gl,GeneralLinearGroup.map_apply,ha h,map_zero]

def twist (w : ι → ℤ) (z : Fˣ) (A B : GL ι k) : GL ι F :=
  ray w z * base F A * (ray w z)⁻¹ * base F B

theorem twist_diag (w : ι → ℤ) (z : Fˣ) (i : ι) :
    (ray w z * base F A * (ray w z)⁻¹).val i i = algebraMap k F (A.val i i) := by
  rw [ray_entry,sub_self,zpow_zero,Units.val_one,one_mul]; rfl

theorem twist_ratio (ha : Upper A) (h : Bound B i j) (hc : r ⋖ j)
    (hx : B.val j i ≠ 0) (hu : A.val r j ≠ 0) (w : ι → ℤ) (z : Fˣ) :
    ∃ c : k, c ≠ 0 ∧ ∃ d : k, (twist w z A B).val r i =
       ((z ^ (w r - w j)).val * algebraMap k F c + algebraMap k F d) *
        (twist w z A B).val j i := by
  let a := A.val r j * B.val j i
  let b := A.val r r * B.val r i
  let t := A.val j j * B.val j i
  have ht : t ≠ 0 := mul_ne_zero (upper_nonzero ha _) hx
  refine ⟨a/t,div_ne_zero (mul_ne_zero hu hx) ht,b/t,?_⟩
  have ht' : algebraMap k F t ≠ 0 := (map_ne_zero _).mpr ht
  have hn := h.baseField F
  unfold twist
  rw [hn.previous hc (upperConj ha w z),hn.last (upperConj ha w z),twist_diag,twist_diag,ray_entry,
    map_div₀,map_div₀]
  simp only [base,gl,GeneralLinearGroup.map_apply,← map_mul, mul_assoc]
  change algebraMap k F b + _ * algebraMap k F a = _ * algebraMap k F t
  field_simp
  <;> ring


end BUFM.SingleBlock.Direct
end

end


-- BlkReduce
section


/-! # Reduction decreases the final nonzero row of the selected column -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}

variable {i j r : ι} {w : ι → ℤ} {Q : GL ι (PS k)}

theorem reduceZero (h : (gl (emb k) Q).val i j = 0) :
    (gl (zeroAt k).toRingHom Q).val i j = 0 := by
  have e : Q.val i j = 0 :=
    (IsFractionRing.injective (PS k) (FF k)) (h.trans (map_zero _).symm)
  rw [gl,GeneralLinearGroup.map_apply,e,map_zero]

theorem reduceClear (h : Clear (gl (emb k) Q) i) :
    Clear (gl (zeroAt k).toRingHom Q) i :=
  fun _ ha _ hb ↦ reduceZero (h _ ha _ hb)

theorem reducePole (h : Clear (gl (emb k) Q) i) (e : Bound (gl (emb k) Q) i j)
    (hc : r ⋖ j) {t : ℤ} (ht : t < 0) {c : k} (hn : c ≠ 0) (d : k)
    (hr : (gl (emb k) Q).val r i =
      ((unif k ^ t).val * algebraMap k (FF k) c + algebraMap k (FF k) d) *
         (gl (emb k) Q).val j i) :
    Clear (gl (zeroAt k).toRingHom Q) i ∧ Bound (gl (zeroAt k).toRingHom Q) i r := by
  refine ⟨reduceClear h,fun b hb ↦ ?_⟩
  rcases lt_or_ge j b with hj|hj
  · exact reduceZero (e b hj)
  rcases hc.eq_or_eq hb.le hj with h'|he
  · exact (hb.ne h'.symm).elim
  subst b
  exact pole (a:=Q.val r i) (b:=Q.val j i) ht hn d hr

theorem drop (ha : Upper A) (h : Bound B i j) (hu : A.val r j ≠ 0)
    (hc : r ⋖ j) (hi : i ≤ r) (hx : B.val j i ≠ 0) (hB : Clear B i)
    (hw : w r < w j) {b : GL ι (FF k)} (hb : Upper b)
    (e : gl (emb k) Q = twist w (unif k) A B * b) :
    Clear (gl (zeroAt k).toRingHom Q) i ∧ Bound (gl (zeroAt k).toRingHom Q) i r := by
  have ht : Clear (twist w (unif k) A B) i := (hB.baseField (FF k)).left (upperConj ha w (unif k))
  have hn : Bound (twist w (unif k) A B) i j := (h.baseField (FF k)).left (upperConj ha w (unif k))
  obtain ⟨c,hc',d,hd⟩ := twist_ratio ha h hc hx hu w (unif k)
  refine reducePole (by rw [e]; exact ht.right hb) ?_ hc (sub_neg.mpr hw) hc' d ?_
  · intro l hl
    rw [e,ht.scale hb (hi.trans (hc.1.le.trans hl.le)),hn _ hl,zero_mul]
  · rw [e,ht.scale hb hi,ht.scale hb (hi.trans hc.1.le),hd,mul_assoc]


end BUFM.SingleBlock.Direct
end

end


-- BlkDecrease
section


/-! # Strict descent of a nontriangular pivot -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}

variable [IsAlgClosed k] {i j r : ι} {w : ι → ℤ}

abbrev derived (H : Subgroup (GL ι k)) := hull ⁅H,H⁆

theorem decrease (ha : A ∈ H) (hu : Upper A)
    (hw : Supported H w) (hn : w r < w j)
    (hr : r ⋖ j) (hi : i ≤ r) (hb : Clear B i) (hj : Bound B i j)
    (hji : B.val j i ≠ 0) (hadj : A.val r j ≠ 0) :
    ∃ Y : GL ι k, Near (derived H) (trig ι k) B Y ∧ Clear Y i ∧ Bound Y i r := by
  let D := derived H
  let X := A⁻¹ * B
  have hv : Upper (A⁻¹) := (trig ι k).inv_mem hu
  have hn' : X.val j i ≠ 0 := by
    unfold X
    rw [hj.last hv]
    exact mul_ne_zero (upper_nonzero hv j) hji
  have h := hw.commutator ha (unif k)
  obtain ⟨Q,b,ht,e,hQ⟩ := (nearSelf D (trig ι k) B).limit
    (hull_closed _) monotone_id h (zeroAt k)
  have e' : gl (emb k) Q = twist w (unif k) A X * b := by
    rw [e]
    unfold twist X
    rw [map_mul,map_inv,commutatorElement_def,← mul_assoc]
  exact ⟨_,hQ,drop hu (hj.left hv) hadj hr hi hn' (hb.left hv) hn ht e'⟩

omit [IsAlgClosed k] in
theorem prev_of_lt (hi : i < j) : ∃ r, i ≤ r ∧ r ⋖ j := by
  let b := Finset.univ.filter fun t ↦ t < j
  have h (a : ι) : a ∈ b ↔ a < j := by simp [b]
  obtain ⟨r,hr,hm⟩ := b.exists_max_image id ⟨i,(h _).mpr hi⟩
  exact ⟨r,hm _ ((h _).mpr hi),(h _).mp hr,fun c hc hc' ↦
    (not_le_of_gt hc) (hm c ((h _).mpr hc'))⟩

theorem current (ha : A ∈ H) (hu : Upper A)
    (hw : Supported H w) (hin : Injective w)
    (hadj : ∀ r j, r ⋖ j → A.val r j ≠ 0)
    (hb : Clear B i) (hj : Bound B i j) (hij : i ≤ j) :
    ∃ Y : GL ι k, Near (derived H) (trig ι k) B Y ∧ Clear Y i ∧ Bound Y i i := by
  have wj : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
  induction j using wj.induction generalizing B with
  | h j ih =>
    rcases hij.eq_or_lt with e|e
    · subst j; exact ⟨B,nearSelf _ _ _,hb,hj⟩
    obtain ⟨r,hr,hc⟩ := prev_of_lt e
    by_cases ht : B.val j i = 0
    · refine ih r hc.1 hb ?_ hr
      intro b hb
      rcases lt_or_ge j b with h|h
      · exact hj b h
      rcases hc.eq_or_eq hb.le h with h'|h'
      · exact (hb.ne h'.symm).elim
      rwa [h']
    have step : ∃ Y : GL ι k, Near (derived H) (trig ι k) B Y ∧ Clear Y i ∧ Bound Y i r := by
      rcases lt_or_gt_of_ne (hin.ne hc.1.ne) with h|h
      · exact decrease ha hu hw h hc hr hb hj ht (hadj r j hc)
      · exact decrease ha hu hw.neg (neg_lt_neg h) hc hr hb hj ht (hadj r j hc)
    obtain ⟨Y,hY,hy,hb'⟩ := step
    obtain ⟨Z,hZ,hz⟩ := ih r hc.1 hy hb' hr
    exact ⟨Z,hY.trans hZ,hz⟩


end BUFM.SingleBlock.Direct
end

end


-- BlkFlag
section


/-! # From triangular commutators to adjustment of the full flag -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

variable [IsAlgClosed k] {w : ι → ℤ}

theorem nearIdentity (ha : A ∈ H) (hu : Upper A)
    (hw : Supported H w) (hin : Injective w)
    (hadj : ∀ r j, r ⋖ j → A.val r j ≠ 0) (x : GL ι k) :
    Near (derived H) (trig ι k) x 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have he : x = 1 := by apply Units.ext; ext i; exact isEmptyElim i
    rw [he]
    exact nearSelf _ _ _
  | inr h =>
    obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image (fun a : ι ↦ a) Finset.univ_nonempty
    have bound (y : GL ι k) (i : ι) : Bound y i t :=
      fun b hb ↦ (not_le_of_gt hb (ht b (Finset.mem_univ _))).elim
    have claim (i : ι) : ∃ y, Near (derived H) (trig ι k) x y ∧ Clear y i ∧ Bound y i i := by
      have wi : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
      induction i using wi.induction with
      | h i ih =>
        have ex : ∃ y, Near (derived H) (trig ι k) x y ∧ Clear y i := by
          by_cases hm : ∃ j, j < i
          · obtain ⟨j,hj⟩ := hm
            obtain ⟨r,_,hr⟩ := prev_of_lt hj
            obtain ⟨y,hy,hz,hb⟩ := ih r hr.1
            refine ⟨y,hy,fun a h₁ b h₂ ↦ ?_⟩
            rcases lt_or_ge a r with e|e
            · exact hz _ e _ h₂
            rcases hr.eq_or_eq e h₁.le with rfl|e'
            · exact hb b h₂
            · exact (h₁.ne e').elim
          · exact ⟨x,nearSelf _ _ _,fun a ha ↦ (hm ⟨a,ha⟩).elim⟩
        obtain ⟨y,hy,hc⟩ := ex
        obtain ⟨z,hz,hz'⟩ := current ha hu hw hin hadj hc (bound y i) (ht i (Finset.mem_univ _))
        exact ⟨z,hy.trans hz,hz'⟩
    obtain ⟨y,hy,hc,hb⟩ := claim t
    have e : y ∈ trig ι k := by
      intro i j hj
      change j < i at hj
      exact hc j (hj.trans_le (ht i (Finset.mem_univ _))) i hj
    simpa using hy.move (derived H).one_mem ((trig ι k).inv_mem e)

theorem Near.normalLeft {x y : GL ι k} {D : Subgroup (GL ι k)} (h : Near H D x y)
    {g : GL ι k} (hg : g ∈ H.normalizer) : Near H D (g*x) (g*y) := by
  intro p hp
  obtain ⟨q,hq⟩ := ((morph_const g).mul morph_id).pull p
  refine (hq y).symm.trans (h q ?_)
  intro a ha b hb
  refine (hq _).trans ?_
  change plug (g * (a*x*b)) p = 0
  have he : g*a*g⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hg a).mp ha
  simpa only [mul_assoc,inv_mul_cancel_left] using hp _ he _ hb


end BUFM.SingleBlock.Direct
end

end
