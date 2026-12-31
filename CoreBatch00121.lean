import CoreBatch00112
import CoreBatch00113
import CoreBatch00110
import BUFM.DiscriminantChange
import BUFM.LinkedOperators
import BUFM.AffineBraid
import BUFM.DiagonalGroup
import CoreBatch00103
import Positive.RawFromSpectrum


-- BUFM.RealizedOperators
section




/-! # Obtaining the matrix system and all Hecke comparisons from four levels -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}
variable {A L₀ : Type u} [CommGroup A] [MulAction A L] [MulAction A L₀]
    {R : Cover A (Factors ιw Ω p a) L₀ L} {c₀ : Module.End O (L₀ → O)}
    {B₀ : Basis κ O (LinearMap.range c₀)}
    {ρ : E → G →* Matrix ι ι K}
    {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
    {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
open Spherical


def Unramified (Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y) (F : Fibres (Factors ιw Ω p a) L X Z)
    (R : Cover A (Factors ιw Ω p a) L₀ L)
    (d : Module.End O (X → O)) (c : Module.End O (L → O))
    (V : ∀ e, LinearMap.range b →ₗ[O] (T e → K))
    (ρ : E → G →* Matrix ι ι K) (B₀ : Basis κ O (LinearMap.range c₀))
    (g : G) (q₀ : ℕ) (u : Oˣ) (M : Matrix κ κ O) :=
  ∃ (φ : ℕ → commuting (Factors ιw Ω p a) b) (α₁ : E → ℕ → K)
    (v : Module.End O (X → O)) (y : Module.End O (L → O)) (y₀ : Module.End O (L₀ → O)),
    (∀ i n x, V i (push b (φ n).val x) = α₁ i n • V i x) ∧
    (∀ i, Parameter q₀ (ρ i g) (α₁ i) (algebraMap O K u.val)) ∧
    Equivariant (Factors ιw Ω p a) v ∧ Equivariant (Factors ιw Ω p a) y ∧
    Linked Q d v b (φ 1).val ∧
    (∀ x, c (y x) = y (c x)) ∧ (∀ x, v (F.pull x) = F.pull (y x)) ∧
    (∀ x, c₀ (y₀ x) = y₀ (c₀ x)) ∧
    (∀ x, y (R.fibres.pull x) = R.fibres.pull (y₀ x)) ∧
    toMatrix B₀ B₀ (push c₀ y₀) = M

def Realized (B₃ : SplitMatrices p j a O G κ ι K J ιw Ω)
    (P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop)
    (GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop) (At : J → G → G → Prop) :=
  (∀ i, (B₃.w₀ i).comp (constants ιw Ω O p a) = algebraMap O K) ∧
  (∀ i, P (B₃.w₀ i) (B₃.r i)) ∧
  (∀ g q₀ u M, GoodAt g q₀ u M → B₃.Comparison g q₀ (u.val • M)) ∧
  ∀ z₀ i φ τ, At z₀ φ τ → AuxiliaryAt (B₃.w₀ i) (B₃.P i) (fun v ↦ B₃.C.X (z₀,v))
    (fun v ↦ B₃.δ (Diagonal.generator _ (z₀,v))) (B₃.r i) φ τ

set_option maxHeartbeats 3500000
variable [Finite Y] [Finite L]

theorem realize (hΩ : ∀ ω : Ω, ∃ m : ℕ, ω^(p^m) = 1) (h : Free (Factors ιw Ω p a) X)
    (r : Pair Q d b) (s₀ : Pair R c₀ c)
    (hd : Equivariant (Factors ιw Ω p a) d) (hb : Equivariant (Factors ιw Ω p a) b) (hc : Equivariant (Factors ιw Ω p a) c)
    (q : Position F (WeylGroup J ι)) (z : Z) (B₀ : Basis κ O (LinearMap.range c₀))
    (o : Operators r C t r₁ w V) (s : Flags r t r₁ q c)
    (hp : ∀ i, P (w i) (ρ i))
    (hg : ∀ g q₀ u M, GoodAt g q₀ u M → Unramified Q F R d c V ρ B₀ g q₀ u M)
    (ha : ∀ z₀ i φ τ, At z₀ φ τ → LocalAction r C t V ρ i z₀ φ τ) :
    ∃ B₃ : SplitMatrices p j a O G κ ι K J ιw Ω, Realized B₃ P GoodAt At := by
  have hw : ∀ δ : Factors ιw Ω p a, ∃ n : ℕ, δ^(p^n) = 1 :=
    power_product power_diagonal hΩ
  obtain ⟨B₁,hB⟩ := R.prescribed_basis hc hw s₀ B₀
  obtain ⟨U,fU,dU,B,H⟩ := Q.regular_choice h hb r hw power_diagonal
  refine ⟨top H r h hd q s₀.second z B₁ ρ o s,fun i ↦ RingHom.ext (o.scalar i),hp,?_,?_⟩
  · intro g q₀ u M hM
    obtain ⟨φ,α₁,v,y,y₀,he,hs,hv,hy,h₀,ho,hy',el,ep,rfl⟩ := hg g q₀ u M hM
    exact comparison H r h hd q z ρ o s s₀ B₁ hB he hs hv hy h₀ ho hy' el ep
  · intro z₀ i φ τ hτ
    exact auxiliary H r h hd q s₀.second z B₁ ρ o s (ha z₀ i φ τ hτ)

end Cover
end BUFM.Control

end
end


-- BUFM.FunctionSpaces
section


/-! # Existence of four spaces with the required actions before taking matrices -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000


namespace Cover
variable {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
    {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 2700000

def InSpaces (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u) [CommGroup Ω]
    [Fintype Ω] [Fintype ιw] [DecidableEq ιw]
    (P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop)
    (GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop) (At : J → G → G → Prop) :=
  ∃ (A L₀ L X Y Z W E : Type u) (_ : CommGroup A) (_ : Group W)
    (_ : MulAction A L₀) (_ : MulAction A L) (_ : MulAction (Factors ιw Ω p a) L)
    (_ : MulAction (Factors ιw Ω p a) X) (_ : MulAction (Factors ιw Ω p a) Y) (_ : MulAction (GroupOf (J × ι) (p^(2*j))) Y)
    (_ : Finite L) (_ : Finite Y) (_ : Fintype Z)
    (T : E → Type u) (_ : ∀ e, Fintype (T e)) (_ : ∀ e, DecidableEq (T e))
    (Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y) (F : Fibres (Factors ιw Ω p a) L X Z)
    (R : Cover A (Factors ιw Ω p a) L₀ L)
    (c₀ : Module.End O (L₀ → O)) (c : Module.End O (L → O))
    (d : Module.End O (X → O)) (b : Module.End O (Y → O))
    (B₀ : Basis κ O (LinearMap.range c₀))
    (w : E → (Full ιw Ω O p a) →+* K) (V : ∀ e, LinearMap.range b →ₗ[O] (T e → K))
    (ρ : E → G →* Matrix ι ι K) (l : Length W) (C : Coweights p j l (J × ι) O)
    (t : W → commuting (Factors ιw Ω p a) b) (r₁ : WeylGroup J ι →* W)
    (r : Pair Q d b) (q : Position F (WeylGroup J ι)),
    Free (Factors ιw Ω p a) X ∧ Pair R c₀ c ∧ Equivariant (Factors ιw Ω p a) d ∧ Equivariant (Factors ιw Ω p a) b ∧ Equivariant (Factors ιw Ω p a) c ∧
    Nonempty Z ∧ Operators r C t r₁ w V ∧ Flags r t r₁ q c ∧
    (∀ i, P (w i) (ρ i)) ∧
    (∀ g q₀ u M, GoodAt g q₀ u M → Unramified Q F R d c V ρ B₀ g q₀ u M) ∧
    (∀ z₀ i φ τ, At z₀ φ τ → LocalAction r C t V ρ i z₀ φ τ)

theorem InSpaces.realize (hΩ : ∀ ω : Ω, ∃ m : ℕ, ω^(p^m) = 1)
    (h : InSpaces p j a ιw Ω P GoodAt At) :
    ∃ B₃ : SplitMatrices p j a O G κ ι K J ιw Ω, Realized B₃ P GoodAt At := by
  obtain ⟨A,L₀,L,X,Y,Z,W,E,a₀,gW,hA,hA',hL,hX,hY,hD,l₀,y₀,fZ,T,fT,dT,
    Q,F,R,c₀,c,d,b,B₀,w,V,ρ,l,C,t,r₁,r,q,hf,s₀,hd,hb,hc,⟨z⟩,o,s,hp,hg,ha⟩ := h
  exact Cover.realize hΩ hf r s₀ hd hb hc q z B₀ o s hp hg ha


end Cover
end BUFM.Control

end
end


-- Positive.RowImplication
section


/-! # Changing the predicate tested on the classical constituents -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000


namespace Cover
variable {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
    {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 2700000


omit [IsLocalRing O] [CharP (ResidueField O) p] in
theorem InSpaces.imp {P' : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
    (h : InSpaces p j a ιw Ω P GoodAt At) (he : ∀ w r, P w r → P' w r) :
    InSpaces p j a ιw Ω P' GoodAt At := by
  obtain ⟨A,L₀,L,X,Y,Z,W,E,a₀,gW,hA,hA',hL,hX,hY,hD,l₀,y₀,fZ,T,fT,dT,
    Q,F,R,c₀,c,d,b,B₀,w,V,ρ,l,C,t,r₁,r,q,hf,s₀,hd,hb,hc,hz,o,s,hp,hg,ha⟩ := h
  exact ⟨A,L₀,L,X,Y,Z,W,E,a₀,gW,hA,hA',hL,hX,hY,hD,l₀,y₀,fZ,T,fT,dT,
    Q,F,R,c₀,c,d,b,B₀,w,V,ρ,l,C,t,r₁,r,q,hf,s₀,hd,hb,hc,hz,o,s,
    fun i ↦ he _ _ (hp i),hg,ha⟩

end Cover
end BUFM.Control

end
end


-- Positive.ColumnConjugate
section



/-! # Preservation of the special linear conclusion under a change of basis -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


abbrev change (P A : GL ι k) := MulAut.conj P A

theorem charpoly_change (P A : GL ι k) : (change P A).val.charpoly = A.val.charpoly :=
  Discriminant.poly_conj _ _

theorem common_column [Nonempty ι] (h : all_minors (B.val - A.val)) :
    ∃ (P : GL ι k) (j : ι), Column (change P A) (change P B) j := by
  obtain ⟨j,Q,hQ⟩ := compress h
  refine ⟨Q⁻¹,j,fun i s hs ↦ ?_⟩
  have he : (Q.inv * ((B.val - A.val) * Q.val)) i s = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hQ x s hs,mul_zero]
  rw [← mul_assoc,mul_sub,sub_mul,Matrix.sub_apply,sub_eq_zero] at he
  rw [change,change,MulAut.conj_apply,MulAut.conj_apply,inv_inv]
  exact he

theorem undo_change (P : GL ι k) (h : both (change P A) (change P B) = special ι k) :
    both A B = special ι k := by
  let φ := (MulAut.conj P).toMonoidHom
  have he : Subgroup.map φ (both A B) = special ι k := by
    rw [both,MonoidHom.map_closure,Set.image_pair]
    exact h
  apply le_antisymm
  · intro X hX
    have hz : φ X ∈ special ι k := he ▸ (show φ X ∈ (both A B).map φ from ⟨X,hX,rfl⟩)
    exact (det_conjugate P X).symm.trans (special_iff.mp hz)
  intro X hX
  have hz : φ X ∈ (both A B).map φ := by
    rw [he,special_iff]
    exact (det_conjugate P X).trans (special_iff.mp hX)
  obtain ⟨Y,hY,hXY⟩ := hz
  exact (MulAut.conj P).injective hXY ▸ hY

end BUFM.Dwork

end
end


-- Positive.OddTransvections
section


/-! # Transvection generation for the second coefficient prime -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


/-- Eberhard, J. Algebra 653, Theorem 1.4, odd prime field and odd rank.
The only proper alternatives in odd characteristic require a proper subfield,
a field of square order, or even rank. -/
def PrimeKantor (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] (p : ℕ) : Prop :=
  p.Prime → 2 < p → Nat.card k = p → 5 ≤ Fintype.card ι → Odd (Fintype.card ι) →
    ∀ H : Subgroup (GL ι k), H ≤ special ι k → Simple H →
      H = Subgroup.closure {g | g ∈ H ∧ Transvection g} → H = special ι k

theorem Pair.primary (p : ℕ) [Fact p.Prime] [CharP k p] (h : Pair A B j b m) :
    A ^ (p ^ Fintype.card ι) = 1 := by
  haveI : Nonempty ι := ⟨j⟩
  haveI : CharP (Matrix ι ι k) p := charP_of_injective_algebraMap' k _ p
  have hl := Nat.lt_two_pow_self (n := Fintype.card ι)
  have he := pow_eq_zero_of_le (hl.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _))
    h.unipotent
  rw [sub_pow_char_pow_of_commute p _ (Commute.one_right _),one_pow,sub_eq_zero] at he
  apply Units.ext
  simpa using he

theorem Pair.generated_any [Fact p.Prime] [CharP k p] (h : Pair A B j b m) (hc : m.Coprime p) :
    both A B = Subgroup.closure {g | g ∈ both A B ∧ Transvection g} := by
  let U := Subgroup.closure {g | g ∈ both A B ∧ Transvection g}
  have ht (i : ℕ) : B^i * (B*A⁻¹) * (B^i)⁻¹ ∈ U := by
    apply Subgroup.subset_closure
    refine ⟨?_, h.transvection.conjugate _⟩
    have ha := first_mem A B
    have hb := second_mem A B
    have hp := (both A B).pow_mem hb i
    exact (both A B).mul_mem ((both A B).mul_mem hp
      ((both A B).mul_mem hb ((both A B).inv_mem ha))) ((both A B).inv_mem hp)
  have he := normal_generates ht (h.primary p) h.odd_power
    (hc.pow_right _)
  refine le_antisymm ((Subgroup.closure_le U).mpr ?_) ((Subgroup.closure_le _).mpr fun _ hg ↦ hg.1)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · exact he.1
  · exact Set.mem_singleton_iff.mp hx ▸ he.2


end BUFM.Dwork

end
end


-- Positive.ReducedGeometric
section


/-! # The two geometric image calculations over the residue fields -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


namespace Numbers
variable (D : Numbers) (e : ι ≃ Index D.r) {ζ : kˣ}

def classification (D : Numbers) (e : ι ≃ Index D.r) (ζ : kˣ) : Prop :=
  ∀ (A B : GL ι k) (j : ι), Pair A B j (D.list e ζ) D.m → both A B = special ι k

theorem odd_image [Fact p.Prime] [CharP k p] (h : 2 < p) (hk : Nat.card k = p)
    (hc : D.m.Coprime p) (K : PrimeKantor ι k p) :
    D.classification e ζ := by
  have hn := D.n_pos
  have ho := D.rank_odd
  rw [← D.dim e] at hn ho
  intro A B j H
  exact K Fact.out h hk hn ho _ (fun x hx ↦ H.special x hx) H.irreducible (H.generated_any hc)

theorem even_image [CharP k 2] (h : IsPrimitiveRoot ζ D.m)
    (hk : Nat.card k = 2^(2*D.d)) (K : Kantor ι k) :
    D.classification e ζ :=
  fun _ _ _ g ↦ D.classify e h g hk K

theorem reduced_image (h : IsPrimitiveRoot ζ D.m) (hc : D.classification e ζ)
    (ha : A.val.charpoly = (1 : Matrix ι ι k).charpoly)
    (hb : B.val.charpoly = (diagonal (D.list e ζ)).charpoly)
    (hr : all_minors (B.val - A.val)) : both A B = special ι k := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [D.dim e]; have := D.n_pos; omega)
  obtain ⟨P,j,hP⟩ := common_column hr
  exact undo_change P (hc _ _ _ (D.companion e h ((charpoly_change _ _).trans ha)
    ((charpoly_change _ _).trans hb) hP))

end Numbers

end BUFM.Dwork

end
end


-- Positive.CosetProduct
section


/-! # Products of equal total degree on the kernel of a diagonal quotient -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

namespace Common
variable (a : Common χ s I) (b : Common χ t J) (c : Common χ (s*t) K)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem factor (k : K) : ∃ p : I × J, ∃ v : U, χ v = 1 ∧
    c.reps k = a.reps p.1 * b.reps p.2 * v.val := by
  obtain ⟨i,u,hu,hei⟩ := a.cover_kernel (c.c k) (c.rep k)
  obtain ⟨j,v,hv,hej⟩ := b.cover_kernel u hu
  exact ⟨(i,j),v,hv,by
    change (c.c k).val * (s*t) = a.reps i * b.reps j * v.val
    rw [← mul_assoc,hei,mul_assoc,hej,mul_assoc]⟩

theorem reindex_product (hd : Fintype.card K = Fintype.card I * Fintype.card J) :
    ∃ e : K ≃ I × J, ∀ k, ∃ v : U, χ v = 1 ∧
      c.reps k = a.reps (e k).1 * b.reps (e k).2 * v.val := by
  choose f v hv he using factor a b c
  have hi : Function.Injective f := by
    intro k l h
    apply c.unique k l ((v l)⁻¹ * v k)
    change c.reps k = c.reps l * _
    rw [he,he,h,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc _ (v l).val,
      mul_inv_cancel_left]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Fintype.card_prod,hd]⟩),fun k ↦ ⟨v k,hv k,he k⟩⟩
end Common

end BUFM.Control

end
end


-- Positive.CosetConvolution
section


/-! # Length-additive multiplication of the operators on integral functions -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

namespace Common
variable {a : Common χ s I} {b : Common χ t J} {c : Common χ (s*t) K}
    (hp : Function.Surjective π)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)

include hp ha
theorem Formula.mult (h : Formula a π A) (h' : Formula b π B) (h'' : Formula c π C)
    (hd : Fintype.card K = Fintype.card I * Fintype.card J) : C = A * B := by
  obtain ⟨e,he⟩ := reindex_product a b c hd
  apply LinearMap.ext
  intro f
  funext y
  obtain ⟨m,rfl⟩ := hp y
  change C f (π m) = A (B f) (π m)
  rw [h'',h]
  simp_rw [h' f]
  let t' := fun p : I × J ↦ f (π ((b.reps p.2)⁻¹ • (a.reps p.1)⁻¹ • m))
  refine Eq.trans (b := ∑ p, t' p) ?_ (Fintype.sum_prod_type t')
  apply Fintype.sum_equiv e
  intro k
  obtain ⟨v,hv,hk⟩ := he k
  rw [hk,mul_inv_rev,mul_smul,ha,hv,one_smul,mul_inv_rev,mul_smul]

omit [Fintype J] [Fintype K] in
theorem Formula.identity {a : Common χ 1 I} (h : Formula a π A)
    (hd : Fintype.card I = 1) : A = 1 := by
  apply LinearMap.ext
  intro f
  funext y
  obtain ⟨m,rfl⟩ := hp y
  rw [h]
  simp [reps,ha,a.rep,hd]
end Common

end BUFM.Control

end
end


-- Positive.ReflectionTerms
section


/-! # The zero and nonzero terms of the rank-one convolution -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

variable {T : Type u} [Fintype T] {R : Common χ s (Option T)}
    (hp : Function.Surjective π) (hc : Function.Surjective χ)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    (h : R.Formula π A)

namespace Common
include ha
omit [CommRing O] [Fintype T] in
theorem zero_term (hs : s*s = 1) (hz : R.c none = 1)
    (f : Y → O) (m : M) (i : Option T) :
    f (π ((R.reps none)⁻¹ • (R.reps i)⁻¹ • m)) = f (π m) := by
  rw [← mul_smul,← mul_inv_rev,show R.reps none = s by simp [reps,hz],
    show R.reps i * s = (R.c i).val by rw [reps,mul_assoc,hs,mul_one],
    ha,R.rep,one_smul]

include h hp hc
theorem cross_term (y : T) (a v : U) (hu : χ a = 1)
    (hcomm : ∀ i, Commute (R.c i) a)
    (he : s * (R.c (some y)).val * s = a.val * s * v.val)
    (f : Y → O) (m : M) :
    ∑ i, f (π ((R.reps (some y))⁻¹ • (R.reps i)⁻¹ • m)) =
      Control.shift (R.σ (χ v)) (A f) (π m) := by
  have eq (i : Option T) : R.reps i * R.reps (some y) = a.val * R.reps i * v.val := by
    have ht : (R.c i).val * a.val = a.val * (R.c i).val :=
      congrArg Subtype.val (hcomm i).eq
    unfold reps
    rw [mul_assoc,← mul_assoc s,he,← mul_assoc,← mul_assoc,ht]
    simp only [mul_assoc]
  rw [← h.shift hp hc ha]
  conv_rhs => rw [← show π (a.val⁻¹ • m) = π m by rw [ha,hu,one_smul],h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul,← mul_inv_rev,eq,mul_inv_rev,mul_smul,ha,mul_inv_rev,mul_smul]
  rfl
end Common

end BUFM.Control

end
end


-- Positive.ReflectionConvolution
section


/-! # Integral rank-one convolution before division by any group order -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

variable {T : Type u} [Fintype T] {R : Common χ s (Option T)}
    (hp : Function.Surjective π) (hc : Function.Surjective χ)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    (h : R.Formula π A)

namespace Common
def Reflection (R : Common χ s (Option T)) (δ : T → D) :=
  s*s = 1 ∧ R.c none = 1 ∧ ∀ y : T, ∃ a v : U, χ a = 1 ∧ (∀ i, Commute (R.c i) a) ∧
    s * (R.c (some y)).val * s = a.val * s * v.val ∧ R.σ (χ v) = δ y

include h hp hc ha
theorem quadratic {δ : T → D} (e : R.Reflection δ) :
    A*A = (Fintype.card (Option T) : Module.End O (Y → O)) +
      (∑ t, Control.shift (δ t)) * A := by
  obtain ⟨hs,hz,ht⟩ := e
  apply LinearMap.ext
  intro f
  funext y
  obtain ⟨m,rfl⟩ := hp y
  rw [Module.End.mul_apply,h]
  simp_rw [h f]
  rw [Finset.sum_comm,Fintype.sum_option,LinearMap.add_apply,Pi.add_apply,
    Module.End.natCast_apply,Pi.smul_apply,Module.End.mul_apply,LinearMap.sum_apply,
    Finset.sum_apply]
  congr 1
  · simp_rw [zero_term ha hs hz f m]
    simp
  · apply Finset.sum_congr rfl
    intro t _
    obtain ⟨a,v,hu,hm,he,hv⟩ := ht t
    rw [← hv]
    exact cross_term hp hc ha h t a v hu hm he f m
end Common

end BUFM.Control

end
end


-- Positive.CosetBraid
section




/-! # The braid relations and the action of diagonal units -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open Iwahori Diagonal
variable {W : Type u} [Group W] {L : Length W} {p j : ℕ}
    {w : W →* G} {t₀ : W → Module.End O (Y → O)}

def OnCoset (χ : U →* D) (π : M → Y) (s : G) (q : ℕ)
    (σ : Equiv.Perm D) (A : Module.End O (Y → O)) :=
  ∃ (I : Type u) (_ : Fintype I) (C : Common χ s I),
    Fintype.card I = q ∧ C.σ = σ ∧ C.Formula π A

structure IwahoriAction (χ : U →* D) (π : M → Y) (w : W →* G) (L : Length W)
    (t₀ : W → Module.End O (Y → O)) where
  onto : Function.Surjective π
  quotient : Function.Surjective χ
  action : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m
  σ : W → Equiv.Perm D
  degree : W → ℕ
  unit : degree 1 = 1
  multiply : ∀ x y, L.len (x*y) = L.len x + L.len y → degree (x*y) = degree x * degree y
  reps : ∀ x, OnCoset χ π (w x) (degree x) (σ x) (t₀ x)

namespace IwahoriAction
variable (H : IwahoriAction χ π w L t₀)

include H in
theorem braid : Braid L t₀ where
  identity := by
    have h := H.reps 1
    rw [map_one,H.unit] at h
    obtain ⟨I,i,C,hC,_,h⟩ := h
    exact h.identity H.onto H.action hC
  add x y he := by
    have h := H.reps (x*y)
    rw [map_mul,H.multiply x y he] at h
    obtain ⟨I,i,A,ha,_,hA⟩ := H.reps x
    obtain ⟨J,j,B,hb,_,hB⟩ := H.reps y
    obtain ⟨K,k,C,hc,_,hC⟩ := h
    exact hA.mult H.onto H.action hB hC (by rw [hc,ha,hb])

theorem normal (x : W) (d : D) :
    t₀ x * Control.shift d = Control.shift (H.σ x d) * t₀ x := by
  obtain ⟨I,i,C,_,he,h⟩ := H.reps x
  rw [← he]
  exact LinearMap.ext (h.shift H.onto H.quotient H.action d)
end IwahoriAction

end BUFM.Control

end
end


-- Positive.KernelRepresentatives
section




/-! # Restricting a common translation to the diagonal kernel -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open Iwahori Diagonal
variable {W : Type u} [Group W] {L : Length W} {p j : ℕ}
    {w : W →* G} {t₀ : W → Module.End O (Y → O)}

namespace Common

abbrev kernelGroup (χ : U →* D) : Subgroup G := χ.ker.map U.subtype

theorem kernel_mem (u : U) (h : χ u = 1) : u.val ∈ kernelGroup χ :=
  ⟨u,h,rfl⟩

omit [Fintype I] in
def below (C : Common χ s I) : OrdinaryReps (kernelGroup χ) s I where
  c i := ⟨(C.c i).val,kernel_mem _ (C.rep i)⟩
  cover a := by
    rcases a with ⟨_,u,h,rfl⟩
    obtain ⟨i,v,hv,he⟩ := C.cover_kernel u h
    exact ⟨i,⟨_,kernel_mem v hv⟩,he⟩
  unique i j v h := C.unique i j ⟨_,show v.val ∈ U from
    (show kernelGroup χ ≤ U from by
      rintro _ ⟨a,_,rfl⟩
      exact a.prop) v.prop⟩ h

open Adeles
variable {P : Level M Y}

omit [MulAction D Y] in
theorem right (hk : Kernel P χ) : RightLevel P (kernelGroup χ) := by
  constructor
  · intro a u
    rcases u with ⟨_,v,hv,rfl⟩
    exact ((hk _ _).mpr ⟨v⁻¹,by rw [map_inv,show χ v = 1 from hv,inv_one],rfl⟩).symm
  intro a b he
  obtain ⟨u,hu,rfl⟩ := (hk _ _).mp he
  refine ⟨⟨_,kernel_mem u⁻¹ (by rw [map_inv,hu,inv_one])⟩,?_⟩
  intro g
  change P.π (g • u.val • a) = P.π (g • (u.val⁻¹)⁻¹ • a)
  rw [inv_inv]

omit [MulAction D Y] in
theorem canonical (C : Common χ s I) (hk : Kernel P χ) :
    C.Formula P.π ((translation M C.below).op (O := O) P) :=
  ((right hk).spherical C.below).formula

end Common
end BUFM.Control

end
end


-- Positive.IndependentCosets
section


/-! # Independence of the monomial sum from right representatives -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open Iwahori Diagonal
variable {W : Type u} [Group W] {L : Length W} {p j : ℕ}
    {w : W →* G} {t₀ : W → Module.End O (Y → O)}

namespace Common
open Adeles
variable {P : Level M Y}

omit [MulAction D Y] in
theorem Formula.replace (hk : Kernel P χ) {a : Common χ s I} (b : Common χ s J)
    (h : a.Formula P.π A) : b.Formula P.π A := by
  obtain ⟨e,v,hv⟩ := a.below.reindex b.below
  intro f m
  rw [h]
  apply Fintype.sum_equiv e
  intro i
  change f (P.π ((a.below.line i)⁻¹ • m)) = f (P.π ((b.below.line (e i))⁻¹ • m))
  rw [hv,mul_inv_rev,mul_smul,(right hk).1 _ (v i)]

omit [MulAction D Y] in
theorem Formula.unique (hk : Kernel P χ) {a : Common χ s I} {b : Common χ s J}
    (h : a.Formula P.π A) (k : b.Formula P.π B) : A = B := by
  apply LinearMap.ext
  intro f
  funext y
  obtain ⟨m,rfl⟩ := P.onto y
  exact (h f m).trans ((k.replace hk a) f m).symm

omit [MulAction D Y] in
theorem from_ordinary (hk : Kernel P χ) (R : OrdinaryReps U s I)
    (σ : Equiv.Perm D)
    (hn : ∀ a b : U, a.val*s = s*b.val → χ a = σ (χ b))
    (hf : ∀ d, ∃ a b : U, a.val*s = s*b.val ∧ χ a = d) :
    ∃ T : Module.End O (Y → O), OnCoset χ P.π s (Fintype.card I) σ T := by
  obtain ⟨C,hC,_⟩ := R.adjust σ hn hf
  exact ⟨_,I,inferInstance,C,rfl,hC,C.canonical hk⟩

end Common
end BUFM.Control

end
end


-- Positive.WallAdjustment
section


/-! # Putting a product into the double coset along an ascent -/
noncomputable section
namespace BUFM.Control
open Iwahori
universe u v w
set_option maxHeartbeats 1200000

variable {G I J : Type u} [Group G] {U : Subgroup G} {s x : G}
namespace OrdinaryReps


def Cross (U : Subgroup G) (s x : G) :=
  ∀ a b : U, a.val*(s*x) = (s*x)*b.val → ∃ c : U, a.val*s = s*c.val

variable (R : OrdinaryReps U s I)

def Inside (R : OrdinaryReps U s I) (x : G) :=
  ∀ i, ∃ v : U, (R.c i).val * x = x * v.val

theorem prepare (hs : s*s = 1) (h : R.Inside x) (u : U) :
    ∃ a b c : U, a.val*s = s*b.val ∧ s*u.val*x = a.val*s*x*c.val := by
  have se := inv_eq_of_mul_eq_one_right hs
  obtain ⟨i,d,hd⟩ := R.cover u⁻¹
  obtain ⟨v,hv⟩ := h i
  have hu : s*u.val = (d⁻¹).val*s*(R.c i).val⁻¹ := by
    have e := congrArg Inv.inv hd
    simp only [mul_inv_rev,Subgroup.coe_inv,inv_inv,se,← mul_assoc] at e
    exact e
  refine ⟨d⁻¹,u*R.c i,v⁻¹,?_,?_⟩
  · rw [Subgroup.coe_mul,← mul_assoc,hu,inv_mul_cancel_right]
  rw [hu,Subgroup.coe_inv,mul_assoc _ _ x,inv_mul_eq_iff_eq_mul.mpr
    (show x = (R.c i).val*(x*v.val⁻¹) by rw [← mul_assoc,hv,mul_inv_cancel_right]),← mul_assoc,Subgroup.coe_inv]

theorem first_index (h : Cross U s x) {a b c d v : U} {i k : I}
    (ha : a.val*s = s*b.val) (hc : c.val*s = s*d.val)
    (he : (R.c i*a).val*(s*x) = (R.c k*c).val*(s*x)*v.val) : i = k := by
  obtain ⟨z,hz⟩ := h ((R.c k*c)⁻¹*(R.c i*a)) v (by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,he,mul_assoc (R.c k*c).val,inv_mul_cancel_left])
  have e : (R.c i*a).val*s = (R.c k*c).val*(s*z.val) := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc] at hz
    exact inv_mul_eq_iff_eq_mul.mp hz
  rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc,ha,← mul_assoc,
    ← mul_assoc _ s z.val,mul_assoc (R.c k).val c.val,hc,← mul_assoc (R.c k).val s] at e
  apply R.unique i k (d*z*b⁻¹)
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,← mul_assoc,
    ← e,mul_inv_cancel_right]

end OrdinaryReps
end BUFM.Control

end
end


-- Positive.CrossingProduct
section


/-! # Right representatives for a simple ascent -/
noncomputable section
namespace BUFM.Control
open Iwahori
universe u v w
set_option maxHeartbeats 1200000

variable {G I J : Type u} [Group G] {U : Subgroup G} {s x : G}
namespace OrdinaryReps


theorem second_index (B : OrdinaryReps U x J) {a c d e v : U} {j k : J}
    (ha : s*(B.c j).val*x = a.val*s*x*d.val)
    (hc : s*(B.c k).val*x = c.val*s*x*e.val)
    (he : a.val*(s*x) = c.val*(s*x)*v.val) : j = k := by
  apply B.unique j k (e⁻¹*v*d)
  apply mul_left_cancel (a:=s)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,ha,hc,
    Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  rw [← mul_assoc] at he
  simp only [he,← mul_assoc,mul_inv_cancel_right]

theorem compose_on_ascent (R : OrdinaryReps U s I) (B : OrdinaryReps U x J)
    (hs : s*s = 1) (hin : R.Inside x) (h : Cross U s x) :
    Nonempty (OrdinaryReps U (s*x) (I × J)) := by
  choose a b c he using fun j ↦ R.prepare hs hin (B.c j)
  refine ⟨⟨fun z ↦ R.c z.1 * a z.2,?_,?_⟩⟩
  · intro u
    obtain ⟨i,v,hv⟩ := R.cover u
    obtain ⟨j,d,hd⟩ := B.cover v
    refine ⟨(i,j),c j*d,?_⟩
    dsimp only
    rw [← mul_assoc,hv,mul_assoc _ v.val,hd,← mul_assoc,← mul_assoc,
      mul_assoc _ s (B.c j).val,mul_assoc _ (s*(B.c j).val), (he j).2]
    simp only [Subgroup.coe_mul,mul_assoc]
  · rintro ⟨i,j⟩ ⟨k,l⟩ v hv
    have hij := R.first_index h (he j).1 (he l).1 (i:=i) (k:=k) hv
    subst k
    have t : (a j).val*(s*x) = (a l).val*(s*x)*v.val := by
      apply mul_left_cancel (a:=(R.c i).val)
      simpa only [Subgroup.coe_mul,mul_assoc] using hv
    exact Prod.ext rfl (second_index B (he j).2 (he l).2 t)

end OrdinaryReps
end BUFM.Control

end
end


-- Positive.SeparatedPlaces
section



/-! # Disjoint supports give the commutation of the unprojected operators -/
noncomputable section
namespace BUFM.Control
open Module LinearMap Iwahori
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

namespace Adeles
variable {G D Δ A I M Y W O : Type u} [Group G] [CommGroup D] [CommGroup Δ]
    [MulAction D Y] [MulAction Δ Y] [MulAction G M] [CommRing O] [Group W]
    {U : Subgroup G} {χ : U →* D} {π : M → Y} {w : W →* G}
    {l : Length W} {t : W → Module.End O (Y → O)}
    {R : Representatives A I} {P : Level A Y} {H : RawHecke I O (Y → O)}

/-- The full adelic argument maps to a quotient by the level away from
the auxiliary primes. Its local translates commute with the chosen
representatives at the other places. -/
structure Separated (R : Representatives A I) (P : Level A Y) (π : M → Y)
    (G : Type u) [Group G] [MulAction G M] where
  toLocal : A → M
  lift : G → A → A
  agrees : ∀ a, π (toLocal a) = P.π a
  action : ∀ g a, toLocal (lift g a) = g • toLocal a
  positive : ∀ g j a, R.positive.move j (lift g a) = lift g (R.positive.move j a)
  good : ∀ g z k j a, (R.good z k).move j (lift g a) = lift g ((R.good z k).move j a)

namespace Separated
variable (B : Separated R P π G)

omit [MulAction D Y] in
theorem translates (s : G) (J : Type u) [Fintype J] (C : Common χ s J)
    {x : Module.End O (Y → O)} (hx : C.Formula π x) :
    Formula (⟨J,fun i ↦ B.lift (C.reps i)⁻¹⟩ : Translates A) P x := by
  intro f a
  rw [← B.agrees a,hx]
  refine Finset.sum_congr rfl ?_
  intro i _
  change _ = f (P.π (B.lift (C.reps i)⁻¹ a))
  rw [← B.agrees,B.action]

include B in
theorem commute (E : IwahoriAction χ π w l t) (h : Formulas R P H) (g : W) :
    H.Intertwines H (t g) := by
  obtain ⟨J,j,C,_,_,hx⟩ := E.reps g
  exact h.away (B.translates _ J C hx)
    (fun i k a ↦ B.positive _ k a) (fun z k i j a ↦ B.good _ z k j a)

end Separated

end Adeles
end BUFM.Control

end
end
