import BUFM.ClassicalMatrices
import BUFM.DiagonalCharacter
import CoreBatch00566





/-! Integral identities on the classical lattice before the graph construction. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Patch.ClassicalMatrices

open Matrix Diagonal RegularAction Jacquet TameGeometry Polynomial
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J]
    {B : ClassicalMatrices p j a O G κ ι K J ιw Ω} {c : G → ℕ → B.L}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 550000

/-- The order of the factors here is the Frobenius operator followed
by the inertia operator, on the original integral lattice. -/
def MixedOnLattice (B : ClassicalMatrices p j a O G κ ι K J ιw Ω)
    (c : G → ℕ → B.L) (k : J) (f t : G) : Prop :=
  let z := fun i : ι ↦ B.δ (generator _ (k,i))
  (∀ i, IsUnit (B.C.X (k,i))) ∧ (∀ i, IsUnit (z i)) ∧
  (∀ i l, Commute (B.C.X (k,i)) (z l)) ∧
  ∀ (r s : ℤ) (n : ℕ), B.a₀ (c (f^r*t^s) n) =
    ((Finset.univ.toList.map fun i : ι ↦
      (X : (Coefficients.Full ιw Ω O p a)[X]) •
        (1 : Mat (GroupOf (J × ι) (p^(2*j))) B.U ((Coefficients.Full ιw Ω O p a)[X])) -
      Polynomial.C.mapMatrix (ipow (B.C.X (k,i)) r * ipow (z i) s)).prod).map (fun y ↦ y.coeff n)

theorem mixed_on_lattice [Infinite K] (hc : EigenValues B.q₀ B.r c) (k : J) (f t : G)
    (h : ∀ e, LocalPiece (B.w₀ e) (B.P e) (fun i ↦ B.C.X (k,i))
      (fun i ↦ B.δ (generator _ (k,i))) (B.r e) f t) :
    B.MixedOnLattice c k f t := by
  have hd (i l : ι) : Commute (B.C.X (k,i)) (B.δ (generator _ (k,l))) :=
    (B.C.ratio_comm _ fun b ↦ B.C.pos_comm (B.H.diagonal _ b _)).symm
  obtain ⟨hx,hz⟩ := B.lattice.integral_units hc h
  exact ⟨hx,hz,hd,B.lattice.mixed_polynomial hc h (fun i ↦ hd i i)⟩

private theorem map_scalar_identity {A R L : Type u} [CommRing A] [CommRing R]
    [Fintype L] [DecidableEq L] (d : A →+* R) (z : A) :
    d.mapMatrix (z • (1 : Matrix L L A)) = d z • (1 : Matrix L L R) := by
  have hm : d.mapMatrix (1 : Matrix L L A) = (1 : Matrix L L R) := _root_.map_one _
  rw [← hm]
  ext i l
  exact _root_.map_mul d _ _

/-- Only the old diagonal group is specialized. The weight variables
and the auxiliary level are retained, with no division in the group ring. -/
def OldOnLattice (B : ClassicalMatrices p j a O G κ ι K J ιw Ω)
    (c : G → ℕ → B.L) (η : Ω →* Oˣ) (t : G) (y : ι → O) : Prop :=
  ∀ n : ℕ, (Coefficients.row η (GroupOf ιw (p^a))).mapMatrix (B.a₀ (c t n)) =
    Coefficients.inc O (GroupOf ιw (p^a)) ((typePolynomial y).coeff n) •
      (1 : Mat (GroupOf (J × ι) (p^(2*j))) B.U (MonoidAlgebra O (GroupOf ιw (p^a))))

theorem old_on_lattice [Infinite K] [Fintype Ω] [IsDomain O] [CharZero O]
    (hc : EigenValues B.q₀ B.r c) (η : Ω →* Oˣ) (t : G) (y : ι → O)
    (h : ∀ e, Coefficients.Assigned η (B.w₀ e) → OldLocal (B.r e t)
      ((B.w₀ e).comp (Coefficients.constants ιw Ω O p a) ∘ y)) :
    B.OldOnLattice c η t y := by
  intro n
  let z := Coefficients.constants ιw Ω O p a ((typePolynomial y).coeff n)
  have hzero (e) (he : IsType (Coefficients.twist η _) (B.w₀ e)) :
      B.q₀ e (c t n - B.inc z) = 0 := by
    rw [map_sub,hc.coeff,B.coeff,sub_eq_zero,(h e (Coefficients.assigned_iff.mpr he)).charpoly]
    let d := (B.w₀ e).comp (Coefficients.constants ιw Ω O p a)
    have eq : typePolynomial (d ∘ y) = (typePolynomial y).map d := by
      simp only [typePolynomial,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,
        Function.comp_apply]
    rw [eq,coeff_map]
    rfl
  have hu := B.lattice.cut_integral (Coefficients.twist η _) _ hzero
    (Coefficients.marked η _) (Coefficients.cancel _ Fintype.card_ne_zero)
  rw [map_sub,map_sub,sub_eq_zero,B.scalars] at hu
  rw [hu]
  have he : Coefficients.row η (GroupOf ιw (p^a)) z =
      Coefficients.inc O (GroupOf ιw (p^a)) ((typePolynomial y).coeff n) := by
    exact Coefficients.extend_inc _ _ _
  rw [← he]
  exact map_scalar_identity (L := GroupOf (J × ι) (p^(2*j)) × B.U)
    (Coefficients.row η (GroupOf ιw (p^a))) z

end BUFM.Patch.ClassicalMatrices

#print axioms BUFM.Patch.ClassicalMatrices.mixed_on_lattice
#print axioms BUFM.Patch.ClassicalMatrices.old_on_lattice
