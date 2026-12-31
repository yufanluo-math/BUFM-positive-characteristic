import CoreBatch10454
import CoreBatch10060
import CoreBatch10447
import CoreBatch10433


-- Positive.TensorProductsRealizeAllFiniteTuplesOfGeometricPoints
section


/-! # Every finite power of a finite flat étale model is finite flat étale -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
variable [Module.Finite B V] [Module.Flat B V] [Algebra.Etale B V]

theorem power.add (h : power B V E I) : power B V E (Option I) := by
  obtain ⟨A,r,a,f,l,t,s,hs⟩ := h
  let U := V ⊗[B] A
  letI : Module.Finite B U := Module.Finite.trans V U
  letI : Module.Flat B U := Module.Flat.trans B V U
  letI : Algebra.Etale B U := Algebra.Etale.comp B V U
  let v : V →ₐ[B] U := Algebra.TensorProduct.includeLeft
  let w : A →ₐ[B] U := Algebra.TensorProduct.includeRight
  let u : Option I → (V →ₐ[B] U) := fun j ↦ j.elim v (fun i ↦ w.comp (s i))
  refine ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,u,?_,?_⟩
  · intro x y he
    apply Algebra.TensorProduct.ext
    · exact congrFun he none
    · exact hs.1 (funext fun i ↦ congrFun he (some i))
  · intro y
    obtain ⟨z,hz⟩ := hs.2 (fun i ↦ y (some i))
    let x := Algebra.TensorProduct.lift (y none) z (fun _ _ ↦ Commute.all _ _)
    refine ⟨x,?_⟩
    funext j
    cases j with
    | none => exact Algebra.TensorProduct.lift_comp_includeLeft (y none) z (fun _ _ ↦ Commute.all _ _)
    | some i =>
      have e : x.comp w = z := Algebra.TensorProduct.lift_comp_includeRight (y none) z (fun _ _ ↦ Commute.all _ _)
      change (x.comp w).comp (s i) = y (some i)
      rw [e]
      exact congrFun hz i

theorem finite_power (I : Type u) [Finite I] : power B V E I :=
  Finite.induction_empty_option (P:=fun J : Type u ↦ power B V E J) (fun e h ↦ h.reindex e)
    (power.empty B V E) (fun {_} _ h ↦ h.add) I


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AnIntegralModelOfAnyInvariantSetOfTuplesOfGeometricPoints
section



/-! # The geometric tuples of an invariant finite set have a common integral model -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
variable [Module.Finite B V] [Module.Flat B V] [Algebra.Etale B V]
    [IsIntegrallyClosed B] [FaithfulSMul B E] [IsAlgClosed E] [Finite G] [Finite I]
    {j : G → I → (V →ₐ[B] E)}

def model (j : G → I → (V →ₐ[B] E)) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Module.Finite B D)
    (_ : Module.Flat B D) (_ : Algebra.Etale B D)
    (f : I → (V →ₐ[B] D)) (e : G ≃ (D →ₐ[B] E)),
    (∀ x y : D →ₐ[B] E, (∀ i, x.comp (f i) = y.comp (f i)) → x = y) ∧
      ∀ g i, (e g).comp (f i) = j g i

omit [Group G] in
theorem assemble (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra L E] [IsScalarTower B L E] [IsGalois L E]
    (hj : Function.Injective j) (hs : ∀ (σ : E ≃ₐ[B] E) (g : G),
      ∃ k : G, ∀ i, j k i = σ.toAlgHom.comp (j g i)) : model j := by
  obtain ⟨A,r,a,f,l,t,s,ht⟩ := finite_power (B:=B) (V:=V) (E:=E) I
  let u := Equiv.ofBijective _ ht
  let w : G → (A →ₐ[B] E) := fun g ↦ u.symm (j g)
  have hv : ∀ g i, (w g).comp (s i) = j g i :=
    fun g i ↦ congrFun (u.apply_symm_apply (j g)) i
  have hw : Function.Injective w := u.symm.injective.comp hj
  have ho : ∀ (σ : E ≃ₐ[B] E) (g : G), ∃ k : G, w k = σ.toAlgHom.comp (w g) := by
    intro σ g
    obtain ⟨k,hk⟩ := hs σ g
    refine ⟨k,ht.1 ?_⟩
    funext i
    change (w k).comp (s i) = σ.toAlgHom.comp ((w g).comp (s i))
    rw [hv,hv,hk]
  obtain ⟨D,r',a',f',l',t',q,e,hq,he⟩ := select L hw ho
  refine ⟨D,r',a',f',l',t',fun i ↦ q.comp (s i),e,?_,?_⟩
  · intro x y h
    have hu : x.comp q = y.comp q := ht.1 (funext h)
    apply AlgHom.ext
    intro z
    obtain ⟨b,rfl⟩ := hq z
    exact DFunLike.congr_fun hu b
  · intro g i
    change ((e g).comp q).comp (s i) = j g i
    rw [he,hv]


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AnInvariantFamilyOfTuplesAboveThePrescribedGeometricPoint
section



/-! # Selecting the integral model at the chosen algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

theorem assemble_generic (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p]
    {V G I : Type u} [CommRing V] [Finite G] [Finite I] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] :
    letI := (atBase U Q p).toAlgebra
    ∀ {j : G → I → (V →ₐ[OpenLine.Base (OK N) m p] U.Ω)}, Function.Injective j →
      (∀ (σ : U.Ω ≃ₐ[OpenLine.Base (OK N) m p] U.Ω) (g : G),
        ∃ k : G, ∀ i, j k i = σ.toAlgHom.comp (j g i)) → Frames.model j := by
  let B := OpenLine.Base (OK N) m p
  letI := (atBase U Q p).toAlgebra
  letI := NumberField.of_module_finite L N
  letI := base_normal N m p
  letI : IsDomain B := (faithful U Q p).isDomain _
  letI : FaithfulSMul B U.Ω := (faithfulSMul_iff_algebraMap_injective B U.Ω).mpr (faithful U Q p)
  letI := algebraic U Q p
  intro e he h
  obtain ⟨a,t,w⟩ := Orbits.fraction (R:=B) (Ω:=U.Ω)
  letI : CharZero U.Ω := (RingHom.charZero_iff (ϕ:=U.embed)
    U.embed.injective).mp inferInstance
  letI : CharZero (FractionRing B) := (RingHom.charZero_iff
    (algebraMap (FractionRing B) U.Ω).injective).mpr inferInstance
  letI := IsAlgClosure.isGalois (FractionRing B) U.Ω
  exact Frames.assemble (FractionRing B) he h


end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.FieldAutomorphismsPreserveTheSpecifiedTuplesOfGeometricPoints
section



/-! # Equivariance over the CM subgroup implies stability under the field action -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}
variable {G V : Type u} [Group G] [CommRing V] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] {P : PointedLine L m}
    {d : Module.finrank L N = 2} {ρ : ((quadraticSign Q d).comp P.pr).ker →* G}
variable {I : Type u}
local notation "U₂" => chosen L m
local notation "B₂" => OpenLine.Base (OK N) m p
local notation "D₂" => constant (chosen L m) N

def movingTuples (P : PointedLine L m) (Q : FieldView L N)
    (d : Module.finrank L N = 2) (ρ : ((quadraticSign Q d).comp P.pr).ker →* G) :
    letI := (atBase (chosen L m) Q p).toAlgebra
    (G → I → (V →ₐ[OpenLine.Base (OK N) m p] (chosen L m).Ω)) → Prop := by
  letI := (scalarMap (chosen L m) N p).toAlgebra
  letI := (atBase (chosen L m) Q p).toAlgebra
  exact fun e ↦ ∀ (g : ((quadraticSign Q d).comp P.pr).ker) (i : G) (a : I), P.identify g.val • pairPoint (common (chosen L m) Q.subfield)
    (R:=OpenLine.Base (OK N) m p) (fun _ ↦ rfl) (e i a) =
    pairPoint (common (chosen L m) Q.subfield) (fun _ ↦ rfl) (e (ρ g*i) a)

theorem movingTuples.left :
    letI := (atBase U₂ Q p).toAlgebra
    ∀ {e : G → I → (V →ₐ[B₂] (chosen L m).Ω)}, movingTuples (p:=p) P Q d ρ e →
      ∀ (σ : (chosen L m).Ω ≃ₐ[B₂] (chosen L m).Ω) (i : G),
        ∃ k : G, ∀ a, e k a = σ.toAlgHom.comp (e i a) := by
  letI := (scalarMap U₂ N p).toAlgebra
  letI := (atBase U₂ Q p).toAlgebra
  intro e he σ i
  have hs : fixes U₂ Q p σ.toRingEquiv := σ.commutes
  obtain ⟨g,hg⟩ := hs.lift P d
  refine ⟨ρ g*i,fun a ↦ AlgHom.ext fun b ↦ ?_⟩
  have hl := he g i a
  rw [hg] at hl
  let φ := common U₂ Q.subfield
  have hφ : ∀ a : B₂, φ (algebraMap B₂ (D₂).A a) = algebraMap B₂ (chosen L m).Ω a :=
    fun _ ↦ rfl
  have hv := congrArg (fun z : ULift.{u+1} ((onLine B₂ V D₂).A →ₐ[(chosen L m).R]
    (chosen L m).Ω) ↦ z.down (along B₂ V D₂ b)) hl
  change σ ((ULift.down (pairPoint φ hφ (e i a))) (along B₂ V D₂ b)) =
    (ULift.down (pairPoint φ hφ (e (ρ g*i) a))) (along B₂ V D₂ b) at hv
  rw [pair_along,pair_along] at hv
  exact hv.symm


end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ARegularGenericCoverFromAnEquivariantFamilyOfDistinctTuples
section



/-! # The integral orbit model has exactly the prescribed arithmetic monodromy -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}
variable {G V : Type u} [Group G] [CommRing V] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] {P : PointedLine L m}
    {d : Module.finrank L N = 2} {ρ : ((quadraticSign Q d).comp P.pr).ker →* G}
variable {I : Type u}
local notation "U₃" => chosen L m
local notation "B₃" => OpenLine.Base (OK N) m p
local notation "D₃" => constant (chosen L m) N

theorem movingTuples.realize [Nonempty I] [Finite I] [Finite G] :
    letI := (atBase U₃ Q p).toAlgebra
    ∀ {j : G → I → (V →ₐ[B₃] (chosen L m).Ω)}, Function.Injective j →
      movingTuples (p:=p) P Q d ρ j →
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra B₃ A)
        (_ : Module.Finite B₃ A) (_ : Module.Flat B₃ A) (_ : Algebra.Etale B₃ A)
        (e : G ≃ (A →ₐ[B₃] (chosen L m).Ω)), labelled (p:=p) P Q d ρ e := by
  letI := (scalarMap U₃ N p).toAlgebra
  letI := (atBase U₃ Q p).toAlgebra
  intro j hj h
  obtain ⟨A,r,a,b,c,t,f,e,hf,he⟩ := assemble_generic U₃ Q p hj (movingTuples.left h)
  refine ⟨A,r,a,b,c,t,e,?_⟩
  intro g x
  apply transported (common U₃ Q.subfield) (R:=B₃) (fun _ ↦ rfl) f hf
  intro i
  rw [he,he]
  exact h g x i

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheEffectiveMatrixImageIsFaithfulOnTheTupleOfBasisVectors
section


/-! # The quotient by the matrix kernel is detected on the zero vector and the standard basis -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
open Matrix
variable {W : Type u} {Z : Type} [Fintype W] [DecidableEq W] [CommRing Z]
    (r : G →* Matrix W W Z)

def effective : (G ⧸ r.ker) →* Matrix W W Z :=
  QuotientGroup.lift r.ker (φ:=r) le_rfl

theorem effective_injective : Function.Injective (effective r) := by
  intro g h
  induction g using QuotientGroup.induction_on with
  | _ x =>
    induction h using QuotientGroup.induction_on with
    | _ y =>
      intro he
      change r x = r y at he
      apply QuotientGroup.eq.mpr
      rw [MonoidHom.mem_ker,map_mul,← he,← map_mul,inv_mul_cancel,map_one]

def basisTuple (i : Option W) : W → Z := i.elim 0 (fun j ↦ Pi.single j 1)

def tuple {D : Type u} (e : (W → Z) ≃ D) (g : G ⧸ r.ker) (i : Option W) :=
  e (effective r g *ᵥ basisTuple i)

theorem tuple_injective {D : Type u} (e : (W → Z) ≃ D) : Function.Injective (tuple r e) := by
  intro g h he
  apply effective_injective r
  exact Matrix.ext_of_mulVec_single fun j ↦ e.injective (congrFun he (some j))

theorem translate (a : G) (g : G ⧸ r.ker) (v : W → Z) :
    r a *ᵥ (effective r g *ᵥ v) = effective r (QuotientGroup.mk' r.ker a * g) *ᵥ v := by
  rw [mulVec_mulVec,map_mul]
  rfl


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EquivariantVectorsGiveAnEquivariantFamilyOfDistinctTuples
section



/-! # The orbit of the basis of a finite sheaf with its prescribed matrix action -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] {P : PointedLine L m}
    {W : Type u} {Z : Type} [Fintype W] [DecidableEq W] [CommRing Z]
    {d : Module.finrank L N = 2}
    {r : ((quadraticSign Q d).comp P.pr).ker →* Matrix W W Z}
open Matrix Frames
local notation "U₄" => chosen L m
local notation "B₄" => OpenLine.Base (OK N) m p
local notation "D₄" => constant (chosen L m) N

def vectors (P : PointedLine L m) (Q : FieldView L N)
    (d : Module.finrank L N = 2) (r : ((quadraticSign Q d).comp P.pr).ker →* Matrix W W Z) :
    letI := (atBase (chosen L m) Q p).toAlgebra
    ((W → Z) ≃ (V →ₐ[OpenLine.Base (OK N) m p] (chosen L m).Ω)) → Prop := by
  letI := (scalarMap (chosen L m) N p).toAlgebra
  letI := (atBase (chosen L m) Q p).toAlgebra
  exact fun e ↦ ∀ (g : ((quadraticSign Q d).comp P.pr).ker) (i : W → Z), P.identify g.val • pairPoint (common (chosen L m) Q.subfield)
    (R:=OpenLine.Base (OK N) m p) (fun _ ↦ rfl) (e i) =
    pairPoint (common (chosen L m) Q.subfield) (fun _ ↦ rfl) (e (r g *ᵥ i))


theorem vectors.frames :
    letI := (atBase U₄ Q p).toAlgebra
    ∀ {e : (W → Z) ≃ (V →ₐ[B₄] (chosen L m).Ω)}, vectors (p:=p) P Q d r e →
      movingTuples (p:=p) P Q d (QuotientGroup.mk' r.ker) (tuple r e) := by
  letI := (scalarMap U₄ N p).toAlgebra
  letI := (atBase U₄ Q p).toAlgebra
  intro e h a g i
  have hv := h a (effective r g *ᵥ basisTuple i)
  rw [Frames.translate] at hv
  exact hv

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheGenericDescentDiagramForAnIntegralEtaleAlgebra
section



/-! # Base change of an integral model at the generic point -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)


variable {Y : CoverOn U}

def leftMap (R V : Type u) [CommRing R] [CommRing V] [Algebra R V]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V] (D : CoverOn U) [Algebra R D.A] :
    D.A →ₐ[U.R] (onLine R V D).A := toConstant R V D

def changeMap (f : Y.A →ₐ[U.R] (onLine R V D).A) :
    (D.A ⊗[U.R] Y.A) →ₐ[U.R] (onLine R V D).A :=
  Algebra.TensorProduct.lift (leftMap R V D) f (fun _ _ ↦ Commute.all _ _)

structure ModelOf (R V : Type u) [CommRing R] [CommRing V] [Algebra R V]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    (D Y : CoverOn U) [Algebra R D.A] where
  j : Y.A →ₐ[U.R] (onLine R V D).A
  baseChange : Function.Bijective (changeMap j)

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.EachGenericPointIsDeterminedByItsTwoProjections
section


/-! # Uniqueness of a geometric point of the tensor product -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)


variable {Y : CoverOn U}

namespace ModelOf
variable (M : ModelOf R V D Y)

def forget : onLine R V D ⟶ Y := M.j

omit [Algebra R U.Ω] in
theorem equal {x y : (fibre U).obj (onLine R V D)}
    (h₁ : (fibre U).map (toConstant R V D) x = (fibre U).map (toConstant R V D) y)
    (h₂ : (fibre U).map M.forget x = (fibre U).map M.forget y) : x = y := by
  have hx : x.down.comp (leftMap R V D) = y.down.comp (leftMap R V D) :=
    congrArg ULift.down h₁
  have hy : x.down.comp M.j = y.down.comp M.j := congrArg ULift.down h₂
  have he : x.down.comp (changeMap M.j) = y.down.comp (changeMap M.j) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [AlgHom.comp_apply,AlgHom.comp_apply,changeMap,Algebra.TensorProduct.lift_tmul,
      map_mul,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hx a) (DFunLike.congr_fun hy b)
  apply ULift.ext
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := M.baseChange.surjective z
  exact DFunLike.congr_fun he a

end ModelOf
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.LiftingEachPointWithOnePrescribedEmbeddingOfConstants
section


/-! # The fibre above fixed constants under change of fields -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)


variable {Y : CoverOn U}

namespace ModelOf
variable (M : ModelOf R V D Y)

omit [Algebra R U.Ω] in
theorem lift (x : (fibre U).obj Y) :
    ∃ z : (fibre U).obj (onLine R V D),
      (fibre U).map (toConstant R V D) z = ULift.up φ ∧
      (fibre U).map M.forget z = x := by
  let e := AlgEquiv.ofBijective (changeMap M.j) M.baseChange
  let f := Algebra.TensorProduct.lift φ x.down (fun _ _ ↦ Commute.all _ _)
  let z := f.comp e.symm.toAlgHom
  have hz : z.comp (changeMap M.j) = f := by
    change (f.comp e.symm.toAlgHom).comp e.toAlgHom = _
    exact AlgHom.ext fun b ↦ congrArg f (e.symm_apply_apply b)
  refine ⟨ULift.up z,?_,?_⟩
  · apply ULift.ext
    change z.comp (leftMap R V D) = φ
    have h := congrArg (fun t ↦ AlgHom.comp t
      (Algebra.TensorProduct.includeLeft : D.A →ₐ[U.R] D.A ⊗[U.R] Y.A)) hz
    dsimp only [f,changeMap] at h
    rwa [AlgHom.comp_assoc,Algebra.TensorProduct.lift_comp_includeLeft,
      Algebra.TensorProduct.lift_comp_includeLeft] at h
  apply ULift.ext
  change z.comp M.j = x.down
  apply AlgHom.ext
  intro b
  have h := DFunLike.congr_fun hz ((1:D.A) ⊗ₜ[U.R] b)
  simp only [f,changeMap,AlgHom.comp_apply,Algebra.TensorProduct.lift_tmul,
    map_one,one_mul] at h
  exact h

end ModelOf
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.GeometricPointsOfTheIntegralBaseChangeAndTheOriginalCover
section



/-! # Restriction identifies the fibre with prescribed constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)


variable {Y : CoverOn U}

namespace ModelOf
variable (M : ModelOf R V D Y)

def atPoint (y : V →ₐ[R] U.Ω) : (fibre U).obj Y :=
  (fibre U).map M.forget (pairPoint φ hφ y)

theorem bijective : Function.Bijective (M.atPoint φ hφ) := by
  constructor
  · intro x y h
    have he := M.equal ((pair_constant φ hφ x).trans (pair_constant φ hφ y).symm) h
    apply AlgHom.ext
    intro b
    rw [← pair_along φ hφ x b, he,pair_along]
  intro x
  obtain ⟨z,hz,hy⟩ := M.lift φ x
  have he : ∀ a : D.A, z.down (a ⊗ₜ[R] (1:V)) = φ a := by
    have he' : z.down.comp (leftMap R V D) = φ := congrArg ULift.down hz
    exact fun a ↦ DFunLike.congr_fun he' a
  obtain ⟨y,rfl⟩ := factor_point φ z he hφ
  exact ⟨y,hy⟩

def over : (V →ₐ[R] U.Ω) ≃ (fibre U).obj Y :=
  Equiv.ofBijective _ (M.bijective φ hφ)

end ModelOf
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.EquivarianceOfTheLiftForAutomorphismsFixingTheConstants
section


/-! # Equivariance above a specified embedding of the constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)


variable {Y : CoverOn U}

namespace ModelOf
variable (M : ModelOf R V D Y)

omit [Algebra R U.Ω] in
theorem restrict_smul {Y Z : CoverOn U} (f : Y ⟶ Z) (x : (fibre U).obj Y)
    (g : Aut (fibre U)) :
    (fibre U).map f (g • x) = g • (fibre U).map f x :=
  (FunctorToFintypeCat.naturality (fibre U) (fibre U) g.hom f x).symm

def marked (D : CoverOn U) (f : D.A →ₐ[U.R] U.Ω) : (fibre U).obj D := ULift.up f

theorem smul_lift (g : Aut (fibre U))
    (hg : g • marked D φ = marked D φ) (x : (fibre U).obj Y) :
    g • pairPoint φ hφ ((M.over φ hφ).symm x) =
      pairPoint φ hφ ((M.over φ hφ).symm (g • x)) := by
  apply M.equal
  · rw [restrict_smul,pair_constant,pair_constant]
    exact hg
  have he (a : (fibre U).obj Y) :
      (fibre U).map M.forget (pairPoint φ hφ ((M.over φ hφ).symm a)) = a :=
    (M.over φ hφ).apply_symm_apply a
  rw [restrict_smul,he,he]

end ModelOf
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ConstructingTheIntegralDiagramFromAnIsomorphismAfterScalarExtension
section


/-! # An isomorphism after extension of constants gives a model -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)


variable {Y : CoverOn U}

namespace ModelOf
variable (M : ModelOf R V D Y)

def ofTensor (q : D.A ⊗[U.R] Y.A ≃ₐ[D.A] D.A ⊗[R] V) : ModelOf R V D Y := by
  let J : D.A ⊗[U.R] Y.A →ₐ[U.R] (onLine R V D).A :=
    ⟨q.toRingEquiv.toRingHom,fun r ↦ by
      change q (algebraMap U.R _ r) = _
      rw [IsScalarTower.algebraMap_apply U.R D.A _,q.commutes]
      rfl⟩
  let j : Y.A →ₐ[U.R] (onLine R V D).A := J.comp Algebra.TensorProduct.includeRight
  have he : changeMap j = J := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [changeMap,Algebra.TensorProduct.lift_tmul]
    change algebraMap D.A (D.A ⊗[R] V) a * q ((1:D.A) ⊗ₜ[U.R] b) = q (a ⊗ₜ[U.R] b)
    rw [← q.commutes,← map_mul]
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  exact ⟨j,by rw [he]; exact q.bijective⟩

end ModelOf
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheCMSubgroupFixesThePrescribedPointOnTheConstantCover
section




/-! # The subgroup fixing the quadratic constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix
variable {C : PointedLine L m} {Y : CoverOn (chosen L m)} {X : Type u}

variable {d : Module.finrank L N = 2}
local notation "U₅" => chosen L m
local notation "D₅" => GeometricPoint.constant (chosen L m) N

theorem fixed_chart (g : ((quadraticSign Q d).comp C.pr).ker) :
    C.identify g.val • ModelOf.marked D₅ (common U₅ Q.subfield) =
      ModelOf.marked D₅ (common U₅ Q.subfield) := by
  have hg : C.pr g.val ∈ (quadraticSign Q d).ker := g.prop
  rw [quadraticSign_ker,Q.range_eq] at hg
  change C.identify g.val • chart U₅ N Q.subfield = chart U₅ N Q.subfield
  rw [← chart_action]
  apply congrArg (chart U₅ N)
  apply AlgHom.ext
  intro a
  rw [← projection_on]
  exact hg ⟨Q.subfield a,a,rfl⟩

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.BaseChangeAlongEitherSideOfACommutativeSquare
section


/-! # Comparing iterated scalar extensions -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

variable [NumberField N] [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

def acrossSquare (R S A D V : Type u) [CommRing R] [CommRing S] [CommRing A]
    [CommRing D] [CommRing V] [Algebra R V] [Algebra R A] [Algebra R S]
    [Algebra A D] [Algebra S D] [Algebra R D] [IsScalarTower R A D] [IsScalarTower R S D] :
    D ⊗[A] (A ⊗[R] V) ≃ₐ[D] D ⊗[S] (S ⊗[R] V) :=
  (Algebra.TensorProduct.cancelBaseChange R A D D V).trans
    (Algebra.TensorProduct.cancelBaseChange R S D D V).symm

def tensorIso {D Y Z : CoverOn U} (e : Y ≅ Z) :
    D.A ⊗[U.R] Y.A ≃ₐ[D.A] D.A ⊗[U.R] Z.A :=
  Algebra.TensorProduct.congr (AlgEquiv.refl (R:=D.A) (A₁:=D.A))
    (AlgEquiv.ofAlgHom (show Y.A →ₐ[U.R] Z.A from e.inv)
      (show Z.A →ₐ[U.R] Y.A from e.hom) e.inv_hom_id e.hom_inv_id)

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheLinearActionOnTheGenericFibreAfterExtensionOfConstants
section


/-! # The same vectors on the integral model after change of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix
variable {C : PointedLine L m} {Y : CoverOn (chosen L m)} {X : Type u}

variable {d : Module.finrank L N = 2}

open Specialization.RadicalCover.Generic.Splitting
local notation "B₅" => OpenLine.Base (OK N) m p
variable {W : Type u} {Z : Type} [Fintype W] [DecidableEq W] [CommRing Z]

def extendsIntegrally (N : Type u) [Field N] [Algebra L N] [FiniteDimensional L N]
    (p : ℕ) [NeZero p] (Y : CoverOn (chosen L m)) : Prop :=
  let B := OpenLine.Base (OK N) m p
  letI := (scalarMap (chosen L m) N p).toAlgebra
  ∃ (V : Type u) (_ : CommRing V) (_ : Algebra B V)
    (_ : Module.Finite B V) (_ : Module.Flat B V) (_ : Algebra.Etale B V),
      Nonempty (ModelOf B V (GeometricPoint.constant (chosen L m) N) Y)

theorem extendsIntegrally.vectors (h : extendsIntegrally N p Y)
    (j : (W → Z) ≃ (fibre (chosen L m)).obj Y)
    (r : C.Γ →* Matrix W W Z) (hr : ∀ g v, C.identify g • j v = j (r g *ᵥ v)) :
    letI := (atBase (chosen L m) Q p).toAlgebra
    ∃ (V : Type u) (_ : CommRing V) (_ : Algebra B₅ V)
      (_ : Module.Finite B₅ V) (_ : Module.Flat B₅ V) (_ : Algebra.Etale B₅ V)
      (e : (W → Z) ≃ (V →ₐ[B₅] (chosen L m).Ω)), IntegralLine.vectors (p:=p) C Q d
        (r.comp ((quadraticSign Q d).comp C.pr).ker.subtype) e := by
  letI := (scalarMap (chosen L m) N p).toAlgebra
  letI := (atBase (chosen L m) Q p).toAlgebra
  obtain ⟨V,i,a,t,f,b,⟨M⟩⟩ := h
  let φ := common (chosen L m) Q.subfield
  have hφ : ∀ a : B₅, φ (algebraMap B₅ ((GeometricPoint.constant (chosen L m) N)).A a) = algebraMap B₅ (chosen L m).Ω a := fun _ ↦ rfl
  refine ⟨V,i,a,t,f,b,j.trans (M.over φ hφ).symm,?_⟩
  intro g v
  have hv := M.smul_lift φ hφ (C.identify g.val) (fixed_chart g) (j v)
  rw [hr] at hv
  exact hv

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end
