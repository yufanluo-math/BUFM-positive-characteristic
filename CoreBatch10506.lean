import RedGRankProjection
import CoreBatch00338
import CoreBatch00486
import CoreBatch00332


-- RedGRankTests
section

/-! # A single denominator that works on every branch of a rank locus -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


/-- Polynomial identities valid on the chosen rank locus belong to I.
Only the branches lying over the test point are used. -/
def RankTests (f : R →+* K) (I : Ideal R) (M : Matrix ι ι R) : Prop :=
  ∀ x : R, (∀ {L : Type u} [Field L] (g : R →+* L), RingHom.ker g ≤ RingHom.ker f →
    (g.mapMatrix M).rank ≤ (f.mapMatrix M).rank → g x = 0) → x ∈ I

theorem rankTests_ker (f : R →+* K) (M : Matrix ι ι R) : RankTests f (RingHom.ker f) M :=
  fun _ h ↦ h f le_rfl le_rfl

theorem map_scalar_one (g : R →+* K) (x : R) :
    g.mapMatrix (x • (1 : Matrix ι ι R)) = g x • (1 : Matrix ι ι K) := by
  ext i j
  change g (x * (1 : Matrix ι ι R) i j) = g x * (1 : Matrix ι ι K) i j
  rw [_root_.map_mul,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem RankTests.projection (h : RankTests f I M) :
    ∃ δ : R, f δ ≠ 0 ∧ ∃ Y : Matrix ι ι R,
      ∀ i j, (M * Y * M - (δ • (1 : Matrix ι ι R)) * M) i j ∈ I := by
  let n := (f.mapMatrix M).rank
  obtain ⟨u,v,_,_,hd⟩ := KernelSize.rank_minor (f.mapMatrix M)
  let P : Matrix ι (Fin n) R := (1 : Matrix ι ι R).submatrix (Equiv.refl _) v
  let Q : Matrix (Fin n) ι R := (1 : Matrix ι ι R).submatrix u (Equiv.refl _)
  let H := Q*(M*P)
  have hδ : f H.det ≠ 0 := by
    rw [RingHom.map_det]
    have he : H = M.submatrix u v := by
      unfold H Q P
      rw [Matrix.mul_submatrix_one,Matrix.one_submatrix_mul]
      rfl
    rw [he]
    exact hd
  let Y := P * H.adjugate * Q
  refine ⟨H.det,hδ,Y,fun i j ↦ h _ ?_⟩
  intro L _ g hg hr
  have he : g.mapMatrix H = Q.map g * (M.map g * P.map g) := by
    change (Q*(M*P)).map g = _
    rw [Matrix.map_mul,Matrix.map_mul]
  have hy : g.mapMatrix Y = P.map g * (g.mapMatrix H).adjugate * Q.map g := by
    rw [← RingHom.map_adjugate]
    change (P * H.adjugate * Q).map g = _
    rw [Matrix.map_mul,Matrix.map_mul]
    rfl
  have hu : g H.det ≠ 0 := fun hz ↦ hδ (hg hz)
  have hp : g.mapMatrix (M * Y * M - (H.det • (1 : Matrix ι ι R)) * M) = 0 := by
    rw [_root_.map_sub,_root_.map_mul,_root_.map_mul,_root_.map_mul,map_scalar_one,
      sub_eq_zero,hy,RingHom.map_det,he]
    rw [RingHom.map_det,he] at hu
    exact rank_projection (M.map g) (P.map g) (Q.map g) hr hu
  exact congrArg (fun Z : Matrix ι ι L ↦ Z i j) hp

end BUFM.TameGeometry.Direct
end


end


-- RedGRankLift
section

/-! # First-order lifting of a kernel vector when ranks do not change -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


theorem RankTests.lift (h : RankTests f I M) (D : Differential b f) (hD : Vanishes D I)
    (v : ι → K) (hv : f.mapMatrix M *ᵥ v = 0) :
    ∃ w, f.mapMatrix M *ᵥ w = D.d.mapMatrix M *ᵥ v := by
  obtain ⟨δ,hδ,Y,hY⟩ := h.projection
  have he := hD.matrix (M:=M*Y*M) (N:=(δ • (1 : Matrix ι ι R)) * M) hY
  rw [d_matrix_mul D (M*Y) M,d_matrix_mul D (δ • (1 : Matrix ι ι R)) M] at he
  have hs : (δ • (1 : Matrix ι ι R)).map f = f δ • (1 : Matrix ι ι K) :=
    map_scalar_one f δ
  have ht := congrArg (fun N : Matrix ι ι K ↦ N *ᵥ v) he
  change M.map f *ᵥ v = 0 at hv
  simp only [hs,Matrix.map_mul,add_mulVec,← mulVec_mulVec,hv,mulVec_zero,zero_add,
    smul_mulVec_assoc,one_mulVec] at ht
  refine ⟨(f δ)⁻¹ • (Y.map f *ᵥ (D.d.mapMatrix M *ᵥ v)),?_⟩
  change M.map f *ᵥ _ = _
  rw [mulVec_smul,ht,inv_smul_smul₀ hδ]

end BUFM.TameGeometry.Direct
end


end


-- RedGNilpotentOrbit
section


/-! # A first-order variation preserving all nilpotent ranks is a commutator -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


open JordanLabel
variable {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem infinitesimal_orbit (N U : Module.End K V) (D : ℕ → Module.End K V)
    (hn : N ^ n = 0) (hd : ∀ j, D (j+1) = U * N ^ j + N * D j)
    (hl : ∀ j x, (N ^ j) x = 0 → ∃ w, (N ^ j) w = D j x) :
    ∃ Z : Module.End K V, U = Z*N - N*Z := by
  obtain ⟨I,_,d,y,H⟩ := exists_tails hn
  obtain ⟨x,b,hx,hb⟩ := H.chain_basis hn
  choose w hw using fun i ↦ hl (d i) (x i) (hx i)
  let z (i : I) (j : ℕ) := D j (x i) - (N ^ j) (w i)
  have hz (i : I) (j : ℕ) : z i (j+1) = U ((N ^ j) (x i)) + N (z i j) := by
    unfold z
    rw [hd,pow_succ',LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
      Module.End.mul_apply,_root_.map_sub,add_sub_assoc]
  let Z : Module.End K V := b.constr K (fun t ↦ z t.1 t.2.val)
  have he (t : Row d) : Z (chain N d x t) = z t.1 t.2.val := by
    rw [← hb]
    exact b.constr_basis K _ _
  refine ⟨Z,?_⟩
  rw [eq_sub_iff_add_eq]
  apply b.ext
  rintro ⟨i,j⟩
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,hb,he]
  change U ((N ^ j.val) (x i)) + N (z i j.val) = Z (N ((N ^ j.val) (x i)))
  have heq : N ((N ^ j.val) (x i)) = (N ^ (j.val+1)) (x i) := by
    rw [pow_succ',Module.End.mul_apply]
  rw [← hz,heq]
  by_cases h : j.val+1 < d i
  · exact (he ⟨i,⟨_,h⟩⟩).symm
  rw [show j.val+1 = d i by omega,hx,map_zero]
  exact sub_eq_zero.mpr (hw i).symm

theorem nilpotent_orbit (hn : f.mapMatrix N ^ n = 0)
    (hs : ∀ j, RankTests f I (N ^ j)) : Orbital b f I N := by
  intro D hD
  let e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  have h₀ : e (f.mapMatrix N) ^ n = 0 := by rw [← map_pow,hn,map_zero]
  let d := fun j : ℕ ↦ e (D.d.mapMatrix (N ^ j))
  have hd (j : ℕ) : d (j+1) = e (D.d.mapMatrix N) * e (f.mapMatrix N) ^ j +
      e (f.mapMatrix N) * d j := by
    unfold d
    rw [pow_succ',d_matrix_mul,← map_pow,← map_pow,← map_mul,← map_mul,← map_add]
    rfl
  have hl (j : ℕ) (x : ι → K) (hx : (e (f.mapMatrix N) ^ j) x = 0) :
      ∃ w, (e (f.mapMatrix N) ^ j) w = d j x := by
    rw [← map_pow,← map_pow] at hx ⊢
    exact (hs j).lift D hD _ hx
  obtain ⟨Z,hZ⟩ := infinitesimal_orbit _ _ d h₀ hd hl
  refine ⟨e.symm Z,e.injective ?_⟩
  rw [_root_.map_sub,_root_.map_mul,_root_.map_mul,e.apply_symm_apply]
  exact hZ

end BUFM.TameGeometry.Direct
end


end


-- RedGSplitOrbit
section

/-! # The commutator criterion on a split semisimple inertial point -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal
variable {σ τ : Type u} {f : R →+* K} {b : A →+* R}
  {I : Ideal R} {M N F : Matrix ι ι R} {y : Cells ι → R}


open Polynomial

theorem eigenvector {M : Matrix ι ι K} {a : K} (ha : M.charpoly.IsRoot a) :
    ∃ v, Module.End.HasEigenvector (Matrix.toLin' M) a v := by
  have he : (Matrix.scalar ι a - M).det = 0 := by
    rw [Polynomial.IsRoot,Matrix.charpoly,eval_det,matPolyEquiv_charmatrix] at ha
    simpa using ha
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  refine ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,hv⟩
  rw [Matrix.sub_mulVec,sub_eq_zero] at h
  rw [Matrix.toLin'_apply,← h,scalar_apply]
  ext i
  rw [Matrix.mulVec_diagonal]
  rfl

theorem eigenbasis {M : Matrix ι ι K} {α : ι → K} (ha : Function.Injective α)
    (he : M.charpoly = typePolynomial α) :
    ∃ v : Basis ι K (ι → K), ∀ i, M *ᵥ v i = α i • v i := by
  have hr (i : ι) : M.charpoly.IsRoot (α i) := by
    rw [he,← dvd_iff_isRoot]
    exact Finset.dvd_prod_of_mem (fun j ↦ X - C (α j)) (Finset.mem_univ i)
  choose v hv using fun i ↦ eigenvector (hr i)
  have hi := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) α ha v hv
  refine ⟨basisOfPiSpaceOfLinearIndependent hi,fun i ↦ ?_⟩
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  exact (hv i).apply_eq_smul

theorem split_orbit {α : ι → A} (ha : Function.Injective (f ∘ b ∘ α))
    (he : (f.mapMatrix M).charpoly = typePolynomial (f ∘ b ∘ α)) :
    Orbital b f (RingHom.ker f) M := by
  intro D hD
  obtain ⟨v,hv⟩ := eigenbasis ha he
  let c := f ∘ b ∘ α
  have hl (i : ι) :
      ∃ w, c i • w - f.mapMatrix M *ᵥ w = D.d.mapMatrix M *ᵥ v i := by
    let B := b (α i) • (1 : Matrix ι ι R)
    have hd : D.d.mapMatrix B = 0 := by
      ext r s
      change D.d (b (α i) * (1 : Matrix ι ι R) r s) = 0
      rw [Matrix.one_apply]
      split <;> simp [D.base]
    have hm : f.mapMatrix B = c i • (1 : Matrix ι ι K) := map_scalar_one f _
    have hz : f.mapMatrix (B - M) *ᵥ v i = 0 := by
      rw [_root_.map_sub,hm,sub_mulVec,smul_mulVec_assoc,one_mulVec,hv]
      exact sub_self _
    obtain ⟨w,hw⟩ := (rankTests_ker f (B-M)).lift D hD (v i) hz
    rw [_root_.map_sub,hm,sub_mulVec,smul_mulVec_assoc,one_mulVec,
      _root_.map_sub,hd,zero_sub,neg_mulVec] at hw
    refine ⟨-w,?_⟩
    rw [smul_neg,mulVec_neg,← neg_sub',hw,neg_neg]
  choose z hz using hl
  let Z := v.constr K z
  let e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  refine ⟨e.symm Z,e.injective ?_⟩
  rw [_root_.map_sub,_root_.map_mul,_root_.map_mul,e.apply_symm_apply]
  apply v.ext
  intro i
  change D.d.mapMatrix M *ᵥ v i = Z (f.mapMatrix M *ᵥ v i) - f.mapMatrix M *ᵥ Z (v i)
  rw [hv,map_smul,show Z (v i) = z i from v.constr_basis _ _ _]
  exact (hz i).symm

end BUFM.TameGeometry.Direct
end


end


-- RedGMatrixHeight
section

/-! # Pure dimension on all horizontal matrix branches in either inertia case -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Polynomial MatrixTheorem
variable {α : ι → A} {a : A} {P Q : Ideal (AmbientRing ι A)}


theorem typePolynomial_map (g : A →+* R) (α : ι → A) :
    (typePolynomial α).map g = typePolynomial (g ∘ α) := by
  simp only [typePolynomial,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply]

theorem all_as_type (q : ℕ) (α : ι → A) :
    allEquations q α =
      typeEquations q ((typePolynomial α).map (base ι A)) (coords ι A) := by
  rw [all_distinct,typePolynomial_map]

theorem nilpotent_at {f : R →+* K} {y : Cells ι → R}
    (h : typeEquations q ((X - 1)^Fintype.card ι) y ≤ RingHom.ker f) :
    f.mapMatrix (dev y) ^ Fintype.card ι = 0 := by
  rw [presentation_test,inertia,_root_.map_add,map_one,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one] at h
  exact deviation _ h.1

theorem orbital_at {f : AmbientRing ι A →+* K}
    (h : allEquations q α ≤ RingHom.ker f) (hi : Function.Injective (f.comp (base ι A)))
    (ht : (∀ i, α i = 1) ∨ Function.Injective α) :
    Orbital (base ι A) f (RingHom.ker f) (inertia (coords ι A)) := by
  rcases ht with ht | ht
  · rw [show α = fun _ ↦ 1 from funext ht,all_trivial] at h
    exact (nilpotent_orbit (nilpotent_at h) (fun _ ↦ rankTests_ker _ _)).add_one
  rw [all_as_type,presentation_test,Polynomial.map_map,typePolynomial_map] at h
  exact split_orbit (α:=α) (hi.comp ht) h.1

variable [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]

theorem horizontal_dimension (hq : 1 < q) (ha : Irreducible a)
    (ht : (∀ i, α i = 1) ∨ Function.Injective α)
    (hp : P ∈ (allEquations q α).minimalPrimes) (hu : base ι A a ∉ P) :
    ringKrullDim (AmbientRing ι A ⧸ P) = ↑(Fintype.card ι ^ 2) + 1 := by
  haveI := hp.1.1
  let K := FractionRing (AmbientRing ι A ⧸ P)
  let g := algebraMap (AmbientRing ι A ⧸ P) K
  have hg : Function.Injective g := IsFractionRing.injective _ _
  let f := g.comp (Ideal.Quotient.mk P)
  have hf : RingHom.ker f = P := by
    rw [show f = g.comp _ from rfl,RingHom.ker_comp_of_injective _ hg,Ideal.mk_ker]
  have hi : Function.Injective (f.comp (base ι A)) :=
    hg.comp (injective_base hp.1.1 ha hu)
  have hr : relation q (coords ι A) ≤ P := by
    apply le_trans _ hp.1.2
    rw [all_as_type]
    exact relation_le _
  have ho := orbital_at (hp.1.2.trans hf.ge) hi ht
  rw [hf] at ho
  have hc := matrix_common (I:=P) hf le_rfl (tangent_orbit hf.ge hr ho)
  rw [all_as_type] at hp
  have hh := horizontal_height hq ha hp hu
  exact dimension_of_height ha (hc.rigid (Q:=P) le_rfl le_rfl hh).1

#print axioms horizontal_dimension

end BUFM.TameGeometry.Direct
end


end


-- RedGBlockShift
section


/-! # Coordinatewise lifting of powers-of-Jordan-shift kernels -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u v w
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

def headV (R : Type u) [CommRing R] (hd : ∀ i, 0 < d i) (i : J) : Row d → R :=
  Pi.single (⟨i,⟨0,hd i⟩⟩ : Row d) 1

theorem shift_head (R : Type u) [CommRing R] (hd : ∀ i, 0 < d i) (i : J) (t : Fin (d i)) :
    (blocks R d ^ t.val) *ᵥ headV R hd i = Pi.single (⟨i,t⟩ : Row d) 1 := by
  rw [headV,mulVec_single_one]
  funext ⟨j,s⟩
  rw [transpose_apply]
  by_cases h : j = i
  · subst j
    simp [blocks_power_same,Pi.single_apply,Fin.ext_iff]
  rw [blocks_power_other R d _ h,Pi.single_eq_of_ne (fun e ↦ h (congrArg Sigma.fst e))]

theorem shift_end (R : Type u) [CommRing R] (hd : ∀ i, 0 < d i) (i : J) :
    (blocks R d ^ d i) *ᵥ headV R hd i = 0 := by
  rw [headV,mulVec_single_one]
  funext ⟨j,s⟩
  rw [transpose_apply,Pi.zero_apply]
  by_cases h : j = i
  · subst j
    rw [blocks_power_same,if_neg (by dsimp;omega)]
  exact blocks_power_other R d _ h _ _

theorem shift_mulVec (v : Row d → R) (a : ℕ) (i : J) (s : Fin (d i)) :
    ((blocks R d ^ a) *ᵥ v) ⟨i,s⟩ =
      if a ≤ s.val then v ⟨i,⟨s.val-a,lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩⟩ else 0 := by
  rw [mulVec,dotProduct]
  split
  next h =>
    let t : Fin (d i) := ⟨s.val-a,lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
    rw [Finset.sum_eq_single (⟨i,t⟩ : Row d)]
    · rw [blocks_power_same,if_pos (show s.val = t.val + a by dsimp [t];omega),one_mul]
    · rintro ⟨j,y⟩ _ hne
      by_cases h' : i = j
      · subst j
        rw [blocks_power_same,if_neg _,zero_mul]
        intro he
        apply hne
        have : y = t := Fin.ext (by dsimp [t];omega)
        rw [this]
      rw [blocks_power_other R d _ h',zero_mul]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    rintro ⟨j,y⟩ _
    by_cases h' : i = j
    · subst j
      rw [blocks_power_same,if_neg (by omega),zero_mul]
    rw [blocks_power_other R d _ h',zero_mul]

theorem lift_kernel (l : R → B) (hl : l 0 = 0) {v : Row d → R}
    (h : (blocks R d ^ n) *ᵥ v = 0) :
    (blocks B d ^ n) *ᵥ (l ∘ v) = 0 := by
  funext ⟨i,s⟩
  have hh := congrFun h (⟨i,s⟩ : Row d)
  rw [shift_mulVec,Pi.zero_apply] at hh ⊢
  split <;> simp_all only [ite_true,Function.comp_apply]

end BUFM.TameGeometry.Direct
end


end


-- RedGBlockTwist
section

/-! # Explicit parametrization of tame intertwiners on arbitrary Jordan blocks -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u v w
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

abbrev twines (q : ℕ) (F N : Matrix ι ι R) := F * (1 + N) = (1 + N) ^ q * F

def twist (q : ℕ) (w : J → Row d → R) : Matrix (Row d) (Row d) R :=
  of fun s t ↦ ((((1 + blocks R d) ^ q - 1) ^ t.2.val) *ᵥ w t.1) s

theorem twist_column (w : J → Row d → R) (i : J) (t : Fin (d i)) :
    twist q w *ᵥ Pi.single (⟨i,t⟩ : Row d) 1 =
      (((1 + blocks R d) ^ q - 1) ^ t.val) *ᵥ w i := by
  rw [mulVec_single_one]
  rfl

theorem twist_head (w : J → Row d → R) (hd : ∀ i, 0 < d i) (i : J) :
    twist q w *ᵥ headV R hd i = w i := by
  rw [headV,twist_column]
  simp

theorem new_kills {N : Matrix ι ι R} {v : ι → R} (h : (N ^ n) *ᵥ v = 0) :
    (((1 + N)^q - 1) ^ n) *ᵥ v = 0 := by
  let f : Matrix ι ι R →+ (ι → R) :=
    { toFun := fun M ↦ M *ᵥ v
      map_zero' := zero_mulVec v
      map_add' := fun M M' ↦ add_mulVec M M' v }
  have hf : f (N ^ n) = 0 := h
  have h' (a : ℕ) (ha : n < a) : f (N ^ a) = 0 := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha.le
    change (N ^ (n+b)) *ᵥ v = 0
    rw [add_comm,pow_add,← mulVec_mulVec,h,mulVec_zero]
  exact (Cyclic.leading_power N q n f h').trans (by rw [hf,smul_zero])

theorem twist_relation (q : ℕ) (hd : ∀ i, 0 < d i)
    {w : J → Row d → R} (hw : ∀ i, (blocks R d ^ d i) *ᵥ w i = 0) :
    twines q (twist q w) (blocks R d) := by
  have hs : twist q w * blocks R d = ((1 + blocks R d)^q - 1) * twist q w := by
    apply Matrix.ext_of_mulVec_single
    rintro ⟨i,t⟩
    rw [← mulVec_mulVec,← mulVec_mulVec,twist_column,mulVec_mulVec (w i),← pow_succ',
      ← shift_head R hd i t,mulVec_mulVec (headV R hd i),← pow_succ']
    by_cases h : t.val+1 < d i
    · rw [shift_head R hd i (⟨t.val+1,h⟩ : Fin (d i)),twist_column]
    rw [show t.val + 1 = d i by omega,shift_end,mulVec_zero,new_kills (hw i)]
  rw [sub_mul,one_mul] at hs
  rw [twines,mul_add,mul_one,hs,add_sub_cancel]

theorem eq_twist {F : Matrix (Row d) (Row d) R}
    (hF : twines q F (blocks R d)) (hd : ∀ i, 0 < d i) :
    F = twist q (fun i ↦ F *ᵥ headV R hd i) := by
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i,t⟩
  rw [twist_column,← shift_head R hd i t,mulVec_mulVec,Cyclic.tame_power hF,mulVec_mulVec]

end BUFM.TameGeometry.Direct
end


end


-- RedGBlockLifting
section

/-! # Unobstructed lifting of the intertwiner for a fixed lifted Jordan matrix -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u v w
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem map_blocks (f : A →+* R) (d : J → ℕ) :
    f.mapMatrix (blocks A d) = blocks R d := by
  ext ⟨i,s⟩ ⟨j,t⟩
  change f (blocks A d ⟨i,s⟩ ⟨j,t⟩) = _
  rw [← pow_one (blocks A d),← pow_one (blocks R d)]
  by_cases h : i = j
  · subst j
    rw [blocks_power_same,blocks_power_same]
    split <;> simp
  rw [blocks_power_other A d _ h,blocks_power_other R d _ h,map_zero]

theorem map_twist (q : ℕ) (f : A →+* R) (w : J → Row d → A) :
    f.mapMatrix (twist q w) = twist q (fun i ↦ f ∘ w i) := by
  ext s ⟨i,t⟩
  change f (((((1 + blocks A d) ^ q - 1) ^ t.val) *ᵥ w i) s) = _
  rw [RingHom.map_mulVec]
  change (f.mapMatrix (((1 + blocks A d) ^ q - 1) ^ t.val) *ᵥ (f ∘ w i)) s = _
  rw [map_pow,map_sub,map_pow,map_add,map_one,map_blocks]
  rfl

theorem lift_block (g : A →+* k) (hg : Function.Surjective g)
    (hd : ∀ i, 0 < d i) (hs : ∀ i, d i ≤ n) (hq : (q : k) ≠ 0)
    {F : Matrix (Row d) (Row d) k} (ht : twines q F (blocks k d)) :
    ∃ F' : Matrix (Row d) (Row d) A, g.mapMatrix F' = F ∧ twines q F' (blocks A d) := by
  let E : Matrix (Row d) (Row d) k ≃ₐ[k] Module.End k (Row d → k) := Matrix.toLinAlgEquiv'
  have hF : E F * (1 + E (blocks k d)) = (1 + E (blocks k d)) ^ q * E F :=
    by simpa only [map_add,map_one,map_mul,map_pow] using congrArg E (show F * _ = _ from ht)
  have hn : E (blocks k d) ^ n = 0 := by
    rw [← map_pow,blocks_nilpotent _ _ _ hs,map_zero]
  let w := fun i ↦ F *ᵥ headV k hd i
  have hw (i) : (blocks k d ^ d i) *ᵥ w i = 0 := by
    have hh : (E (blocks k d) ^ d i) (headV k hd i) = 0 := by
      rw [← map_pow]
      exact shift_end _ _ _
    have h := tame_kernel hF hq hn hh
    rw [← map_pow] at h
    exact h

  choose l hl using hg
  let r : k → A := fun x ↦ if x = 0 then 0 else l x
  have hr (x : k) : g (r x) = x := by
    dsimp [r]
    split <;> simp_all only [hl,map_zero]
  refine ⟨twist q (fun i ↦ r ∘ w i),?_,twist_relation _ hd (fun i ↦
    lift_kernel r (by simp [r]) (hw i))⟩
  rw [map_twist,show (fun i ↦ g ∘ (r ∘ w i)) = w from funext fun i ↦ funext fun s ↦ hr (w i s)]
  exact (eq_twist ht hd).symm

end BUFM.TameGeometry.Direct
end


end


-- RedGJordanLifting
section

/-! # Transport of Jordan lifts through an arbitrary choice of basis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u v w
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem positive_sizes (D : Nat.Partition n) : ∀ i, 0 < sizes D i := by
  intro i
  exact D.parts_pos (Multiset.mem_toList.mp (List.get_mem _ i))

theorem le_sizes (D : Nat.Partition n) : ∀ i, sizes D i ≤ n := by
  intro i
  have inj : Function.Injective (fun s : Fin (sizes D i) ↦ (⟨i,s⟩ : Row (sizes D))) := by
    intro s t hst
    simpa using hst
  simpa only [Fintype.card_fin,card_rows] using Fintype.card_le_of_injective _ inj

def jordan (R : Type u) [CommRing R] (e : Row d ≃ ι) :=
  reindexAlgEquiv R R e (blocks R d)

theorem jordan_nil (R : Type u) [CommRing R] (e : Row d ≃ ι) (hs : ∀ i, d i ≤ n) :
    jordan R e ^ n = 0 := by
  rw [jordan,← map_pow,blocks_nilpotent _ _ _ hs,map_zero]

theorem jordan_rank (k : Type u) [Field k] {D : Nat.Partition n}
    (e : Row (sizes D) ≃ ι) (a : ℕ) : (jordan (d:=sizes D) k e ^ a).rank = jordanRank D a := by
  rw [jordan,← map_pow]
  exact (Matrix.rank_reindex e e _).trans
    ((blocks_rank k (sizes D) a).trans (sum_sizes D (fun b ↦ b-a)))

theorem twines_map {J : Type w} [DecidableEq J] [Fintype J] {X N : Matrix ι ι A} (h : twines q X N)
    (f : Matrix ι ι A →+* Matrix J J R) : twines q (f X) (f N) := by
  simpa only [twines,map_mul,map_add,map_pow,map_one] using
    congrArg f (show X * (1+N) = (1+N)^q * X from h)

theorem lift_jordan (g : A →+* k) (hg : Function.Surjective g)
    (hd : ∀ i, 0 < d i) (hs : ∀ i, d i ≤ n) (hq : (q : k) ≠ 0) {e : Row d ≃ ι}
    {F : Matrix ι ι k} (ht : twines q F (jordan k e)) :
    ∃ F' : Matrix ι ι A, g.mapMatrix F' = F ∧ twines q F' (jordan A e) := by
  let E := reindexAlgEquiv k k e
  have h : twines q (E.symm F) (blocks k d) := by
    have h' : twines q (E.symm F) (E.symm (E (blocks k d))) :=
      twines_map ht E.symm.toRingHom
    rwa [E.symm_apply_apply] at h'
  obtain ⟨Y,hy,hy'⟩ := lift_block g hg hd hs hq h
  refine ⟨reindexAlgEquiv A A e Y,?_,twines_map hy' (reindexAlgEquiv A A e).toRingHom⟩
  change E (g.mapMatrix Y) = _
  rw [hy,E.apply_symm_apply]

theorem lift_GL (g : A →+* k) [IsLocalHom g] (hg : Function.Surjective g)
    (G : (Matrix ι ι k)ˣ) :
    ∃ H : (Matrix ι ι A)ˣ, g.mapMatrix H.val = G.val := by
  choose l hl using hg
  let M := G.val.map l
  have hM : g.mapMatrix M = G.val := Matrix.ext fun i j ↦ hl _
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit g
    rw [RingHom.map_det,hM,← Matrix.isUnit_iff_isUnit_det]
    exact G.isUnit
  exact ⟨hu.unit,hM⟩

end BUFM.TameGeometry.Direct
end


end


-- RedGLiftPoint
section

/-! # Tame unipotent pairs lift over arbitrary local surjections to fields -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem lift_point (g : B →+* k) [IsLocalHom g] (hg : Function.Surjective g)
    (hq : (q : k) ≠ 0) {F N : Matrix ι ι k}
    (ht : intertwines q F N) (hn : N ^ Fintype.card ι = 0) :
    ∃ X M : Matrix ι ι B, g.mapMatrix X = F ∧ g.mapMatrix M = N ∧
      intertwines q X M ∧ M ^ Fintype.card ι = 0 := by
  obtain ⟨D,hD⟩ := partition_of_nilpotent hn
  let d := sizes D
  let e : Row d ≃ ι := Fintype.equivOfCardEq (card_rows D)
  let U := jordan (d:=d) k e
  let V := jordan (d:=d) B e
  have hv : g.mapMatrix V = U :=
    congrArg (reindexAlgEquiv k k e) (map_blocks g d)
  have hz : V ^ Fintype.card ι = 0 := jordan_nil _ e (le_sizes D)
  obtain ⟨G,hG⟩ := matrix_conjugate_of_ranks (show U ^ Fintype.card ι = 0 from
    jordan_nil _ e (le_sizes D)) hn (fun a ↦ (jordan_rank k (D:=D) e a).trans (hD a).symm)
  obtain ⟨H,hH⟩ := lift_GL g hg G
  have h' : intertwines q (JordanLabel.inner G⁻¹ F) U :=
    intertwines.move G (by change intertwines q F (G.val * U * G.inv); rwa [hG])
  obtain ⟨Y,hy,hr⟩ := lift_jordan g hg (positive_sizes D) (le_sizes D) hq (e:=e) h'

  refine ⟨JordanLabel.inner H Y,JordanLabel.inner H V,?_,?_,
    (show intertwines q Y V from hr).transform (JordanLabel.inner H),?_⟩
  · rw [endpoint_act g hH,hy]
    change G.val * (G.inv * F * G.val) * G.inv = F
    rw [← mul_assoc G.val,← mul_assoc G.val,G.val_inv,one_mul,mul_assoc,G.val_inv,mul_one]
  · rw [endpoint_act g hH,hv]
    exact hG
  rw [← map_pow,hz,map_zero]

end BUFM.TameGeometry.Direct
end


end


-- RedGUniversalLift
section

/-! # Exclusion of vertical minimal primes by a universal mixed lift -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem universal_lift [IsDomain A] (f : A →+* k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (b : A →+* B) (g : B →+* k),
      Function.Injective b ∧ g.comp b = f ∧ IsLocalHom g ∧ Function.Surjective g := by
  let R := MvPolynomial k A
  let t : R →+* k := MvPolynomial.eval₂Hom f id
  let P := RingHom.ker t
  haveI : P.IsPrime := RingHom.ker_isPrime _
  let B := Localization.AtPrime P
  let c := algebraMap R B
  have hc : Function.Injective c := IsLocalization.injective B P.primeCompl_le_nonZeroDivisors
  have ht (x : P.primeCompl) : IsUnit (t x) :=
    isUnit_iff_ne_zero.mpr (fun h ↦ x.2 (RingHom.mem_ker.mpr h))
  let g : B →+* k := IsLocalization.lift ht
  have hg (x : R) : g (c x) = t x := IsLocalization.lift_eq ht _
  refine ⟨B, inferInstance, inferInstance, c.comp MvPolynomial.C, g,
    hc.comp (MvPolynomial.C_injective k A), ?_, ?_, ?_⟩
  · ext x
    rw [RingHom.comp_apply,RingHom.comp_apply,hg]
    exact MvPolynomial.eval₂Hom_C f id x
  · constructor
    intro x hx
    obtain ⟨⟨r,s⟩,h⟩ := IsLocalization.surj P.primeCompl x
    change x * c s.val = c r at h
    have h' : IsUnit (c r) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff B P]
      change r ∉ RingHom.ker t
      rw [RingHom.mem_ker, ← hg,← h,map_mul,hg]
      exact (hx.mul (ht s)).ne_zero
    rw [← h] at h'
    exact isUnit_of_mul_isUnit_left h'
  · intro x
    refine ⟨c (MvPolynomial.X x),?_⟩
    rw [hg]
    exact MvPolynomial.eval₂Hom_X' f id x

theorem no_vertical_alg [IsDomain A] {a : A} (ha : a ≠ 0) (f : Polys ι A →+* k)
    (hf : RingHom.ker f ∈ (alg ι A q).minimalPrimes) (hq : (q : k) ≠ 0) :
    scalar (Cells ι) a ∉ RingHom.ker f := by
  obtain ⟨B,_,_,b,g,hb,hg,_,hs⟩ := universal_lift (f.comp MvPolynomial.C)
  obtain ⟨ht,hn⟩ := (JordanLabel.alg_at_point _).mp hf.1.2
  obtain ⟨X,N,hX,hN,h',hn'⟩ := lift_point g hs hq ht hn
  let w := JordanLabel.coordinates b X N
  have hw : alg ι A q ≤ RingHom.ker w := by
    rw [JordanLabel.alg_at_point]
    unfold w
    rw [JordanLabel.coordinates_x,JordanLabel.coordinates_j]
    exact ⟨h',hn'⟩
  have he : g.comp w = f := JordanLabel.coordinates_eq hg hX hN
  have hk : RingHom.ker w ≤ RingHom.ker f := fun x hx ↦ by
    rw [RingHom.mem_ker,← he,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  intro hx
  have h := RingHom.mem_ker.mp (hf.2 ⟨RingHom.ker_isPrime _,hw⟩ hk hx)
  exact ha (hb (by simpa [w,JordanLabel.coordinates,scalar] using h))

end BUFM.TameGeometry.Direct
end


end


-- RedGHorizontalUnit
section


/-! # All minimal primes of the completed unipotent type are horizontal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

theorem span_uniform (ha : Irreducible a) : maximalIdeal A = Ideal.span {a} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ha

theorem vertical_char [CharP (ResidueField A) p] {f : A →+* k}
    (ha : Irreducible a) (h : f a = 0) : CharP k p := by
  have hker : maximalIdeal A ≤ RingHom.ker f := by
    rw [span_uniform ha,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact h
  let g : ResidueField A →+* k := Ideal.Quotient.lift _ f hker
  exact charP_of_injective_ringHom g.injective p

theorem cast_one [CharP k p] (hq : q ≡ 1 [MOD p]) : (q : k) = 1 :=
  (CharP.cast_eq_mod k p q).trans ((congrArg Nat.cast (show q % p = 1 % p from hq)).trans
    ((CharP.cast_eq_mod k p 1).symm.trans Nat.cast_one))

variable [IsAdicComplete (maximalIdeal A) A]

theorem flat_polys {σ : Type u} [Fintype σ] (ha : Irreducible a) :
    Geometry.Flat (includePolys σ A) := by
  haveI := (commutative.complete A σ).2
  have hm := matrix_jets σ (span_uniform ha)
  haveI := hm.maximal
  exact Incidence.flat_of_completion (q:=⟨center σ a,inferInstance⟩) hm.equiv

theorem horizontal_unit [CharP (ResidueField A) p] (ha : Irreducible a) (hq : q ≡ 1 [MOD p])
    (hp : P ∈ (unitType ι A q).minimalPrimes) : base ι A a ∉ P := by
  rw [← extends_type] at hp
  have hc := contract (flat_polys ha) hp
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at hc.1.1
  intro hv
  have h : scalar (Cells ι) a ∈ RingHom.ker f := by
    rw [hf,Ideal.mem_comap,include_scalar]
    exact hv
  haveI := vertical_char (p:=p) (f:=f.comp MvPolynomial.C) ha (RingHom.mem_ker.mp h)
  rw [← hf] at hc
  exact no_vertical_alg ha.ne_zero f hc (by rw [cast_one hq]; exact one_ne_zero) h

end BUFM.TameGeometry.Direct
end


end


-- RedGPowerCongruence
section

/-! # Congruences for iterates of Frobenius in the full unipotent range -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem congruence_power [Fact p.Prime] (hq : q ≡ 1 [MOD p]) (h : ℕ) :
    ∃ t : ℕ, q ^ (p ^ h) = 1 + p ^ h * t := by
  have hp : 0 < q := by
    by_contra! h
    have e := (Nat.modEq_zero_iff_dvd.mp (hq.symm.trans (by rw [show q = 0 by omega])))
    exact (Fact.out : p.Prime).ne_one (Nat.eq_one_of_dvd_one e)
  induction h with
  | zero =>
    exact ⟨q-1, by simp only [pow_zero,pow_one,one_mul]; omega⟩
  | succ h ih =>
    obtain ⟨t,ht⟩ := ih
    let r := q ^ (p ^ h)
    have hr : r ≡ 1 [MOD p] := by simpa [r] using hq.pow (p ^ h)
    have hs (i : ℕ) : ∃ s : ℕ, r ^ i = 1 + p ^ h * t * s ∧ s ≡ i [MOD p] := by
      induction i with
      | zero => exact ⟨0, by simp, Nat.ModEq.refl _⟩
      | succ i ih =>
        obtain ⟨s,he,hs⟩ := ih
        refine ⟨s * r + 1,?_,by simpa only [mul_one] using (hs.mul hr).add_right 1⟩
        rw [pow_succ,he,add_mul,one_mul, mul_add (p ^ h * t),mul_one]
        rw [show r = 1 + p ^ h * t from ht]
        ring
    obtain ⟨s,he,hs⟩ := hs p
    obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp (hs.trans (dvd_refl p).modEq_zero_nat)
    refine ⟨t*x,?_⟩
    rw [pow_succ,pow_mul,he,hx]
    ring

end BUFM.TameGeometry.Direct
end


end


-- RedGTwistPower
section

/-! # Iterated Frobenius commutes with arbitrarily large nilpotent blocks -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem iterate {T : Type*} [Monoid T] {F N : T} (ht : F*N = N^q * F) (a : ℕ) :
    F^a * N = N^(q^a) * F^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : F^a * N^q = (N^(q^a))^q * F^a := SemiconjBy.pow_right ih q
    rw [pow_succ,pow_succ q,pow_mul,mul_assoc,ht,← mul_assoc,h,mul_assoc]

theorem iterate_commutes [Fact p.Prime] [CharP k p] {h : ℕ} [Nonempty J]
    {F N : Matrix J J k} (ht : twines q F N) (hq : q ≡ 1 [MOD p])
    (hz : N ^ (p^h) = 0) : Commute (F ^ (p^h)) N := by
  haveI : CharP (Matrix J J k) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (algebraMap k (Matrix J J k)),CharP.cast_eq_zero _ p,map_zero]
  obtain ⟨t,he⟩ := congruence_power hq h
  have h' := iterate ht (p ^ h)
  rw [he,pow_add,pow_mul,add_pow_char_pow_of_commute p h (Commute.one_left N),
    one_pow,hz,add_zero,one_pow,mul_one,pow_one,mul_add,mul_one,add_mul,one_mul] at h'
  exact add_left_cancel h'

theorem pow_eigen {F : Matrix J J k} {v : J → k} {x : k}
    (ht : F *ᵥ v = x • v) (a : ℕ) : (F ^ a) *ᵥ v = x ^ a • v := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,← mulVec_mulVec,ht,mulVec_smul,ih,smul_smul,pow_succ']

theorem block_scalar_head (hd : ∀ i, 0 < d i) (x : J → k) (i : J) :
    blockScalars d x *ᵥ headV k hd i = x i • headV k hd i := by
  rw [blockScalars,headV,diagonal_mulVec_single,mul_one]
  funext j
  simp [Pi.single_apply]

end BUFM.TameGeometry.Direct
end


end


-- RedGTameDetector
section

/-! # Unconditional Frobenius rank tests in each Jordan class -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open JordanLabel
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem blocks_detector [Fact p.Prime] [CharP k p] [Nonempty (Row d)]
    (hd : ∀ i, 0 < d i) (hq : q ≡ 1 [MOD p]) {h : ℕ} (hs : ∀ i, d i ≤ p ^ h)
    {x : J → k} (hx : Function.Injective x) :
    ∃ F : Matrix (Row d) (Row d) k,
      twines q F (blocks k d) ∧ Detects (p^h) F (blocks k d) := by
  let w := fun i ↦ (x i) • headV k hd i
  let F := twist q w
  let S := blockScalars d x
  have ht : twines q F (blocks k d) := by
    apply twist_relation q hd
    intro i
    dsimp only [w]
    rw [mulVec_smul,shift_end,smul_zero]
  have hc := iterate_commutes ht hq (blocks_nilpotent k d _ hs)
  have he : F ^ (p^h) = S ^ (p^h) := by
    apply Matrix.ext_of_mulVec_single
    rintro ⟨i,t⟩
    have hF (i) : F *ᵥ headV k hd i = x i • headV k hd i := twist_head w hd i
    rw [← shift_head k hd i t,mulVec_mulVec,mulVec_mulVec,(hc.pow_right _).eq,
      ((scalar_commutes d x).pow_pow (p^h) t.val).eq,← mulVec_mulVec,← mulVec_mulVec,
      pow_eigen (hF i),pow_eigen (block_scalar_head hd x i)]
  refine ⟨F,ht,?_⟩
  unfold Detects
  rw [he]
  exact blocks_detect (p:=p) d hx h

theorem detector (k : Type u) [Field k] [Infinite k] [Fact p.Prime] [CharP k p]
    [Nonempty ι] (D : Nat.Partition (Fintype.card ι))
    (hq : q ≡ 1 [MOD p]) {h : ℕ} (hn : Fintype.card ι ≤ p ^ h) :
    ∃ F N : Matrix ι ι k, intertwines q F N ∧ N ^ Fintype.card ι = 0 ∧
      Detects (p^h) F N ∧ ∀ a, (N ^ a).rank = jordanRank D a := by
  let d := sizes D
  let e : Row d ≃ ι := Fintype.equivOfCardEq (card_rows D)
  haveI : Nonempty (Row d) := Nonempty.map e.symm inferInstance
  let E := reindexAlgEquiv k k e
  obtain ⟨x,hx,_⟩ := distinct_nonzero k (Fin D.parts.toList.length)
  obtain ⟨F,hF,hd⟩ := blocks_detector (positive_sizes D) hq (fun i ↦
    (le_sizes D i).trans hn) hx
  exact ⟨E F,jordan (d:=d) k e,twines_map hF E.toRingHom,jordan_nil k e (le_sizes D),
    detects_reindex e hd,jordan_rank k (D:=D) e⟩

end BUFM.TameGeometry.Direct
end


end


-- RedGClosedSpecialize
section

/-! # Specialization to every tame pair in the same nilpotent conjugacy class -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open JordanLabel Arc
variable {a : A} {f g : Polys ι A →+* k}

theorem specialize_affine (hf : RingHom.ker f ∈ (closed ι a q).minimalPrimes)
    (hg : alg ι A q ≤ RingHom.ker g) (hc : f.comp MvPolynomial.C = g.comp MvPolynomial.C)
    (he : ∀ j, (f.mapMatrix (raw ι A true) ^ j).rank =
      (g.mapMatrix (raw ι A true) ^ j).rank) :
    RingHom.ker f ≤ RingHom.ker g := by
  obtain ⟨hx,hn⟩ := (alg_at_point f).mp (le_sup_left.trans hf.1.2)
  obtain ⟨hy,hm⟩ := (alg_at_point g).mp hg
  obtain ⟨G,h₀⟩ := matrix_conjugate_of_ranks hn hm he
  change act G.val G.inv (f.mapMatrix (raw ι A true)) = _ at h₀
  rw [← h₀] at hy
  obtain ⟨B,_,_,c,l,r,U,V,hl,hr,hi,hv,hx',hn',hy',hm'⟩ := connect_tame G hx hy hn
  let b := c.comp (f.comp MvPolynomial.C)
  let w := coordinates b U V
  have hw : alg ι A q ≤ RingHom.ker w := by
    rw [alg_at_point]
    unfold w
    rw [coordinates_x,coordinates_j]
    exact ⟨hi,hv⟩
  have e₀ : l.comp w = f :=
    coordinates_eq (by unfold b; rw [← RingHom.comp_assoc,hl]; rfl) hx' hn'
  have e₁ : r.comp w = g :=
    coordinates_eq (by unfold b; rw [← RingHom.comp_assoc,hr,← hc]; rfl) hy' (hm'.trans h₀)
  have l₀ : RingHom.ker w ≤ RingHom.ker f := fun a ha ↦ by
    rw [RingHom.mem_ker,← e₀,RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]
  have l₁ : RingHom.ker w ≤ RingHom.ker g := fun a ha ↦ by
    rw [RingHom.mem_ker,← e₁,RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]

  have h : scalar (Cells ι) a ∈ RingHom.ker f := by
    exact (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hf.1.2)
  have h' : scalar (Cells ι) a ∈ RingHom.ker w := by
    rw [RingHom.mem_ker] at h ⊢
    unfold w coordinates scalar
    rw [MvPolynomial.eval₂Hom_C]
    exact (congrArg c h).trans (map_zero _)
  exact (hf.2 ⟨RingHom.ker_isPrime _,sup_le hw
    ((Ideal.span_singleton_le_iff_mem _).mpr h')⟩ l₀).trans l₁

theorem specialize_pair (hf : RingHom.ker f ∈ (closed ι a q).minimalPrimes)
    {F N : Matrix ι ι k} (ht : intertwines q F N) (hn : N ^ Fintype.card ι = 0)
    (he : ∀ j, (f.mapMatrix (raw ι A true) ^ j).rank = (N ^ j).rank) :
    ∃ g : Polys ι A →+* k, RingHom.ker f ≤ RingHom.ker g ∧
      g.mapMatrix (1 + raw ι A false) = F ∧ g.mapMatrix (raw ι A true) = N := by
  let g := coordinates (f.comp MvPolynomial.C) F N
  have hx : g.mapMatrix (1 + raw ι A false) = F := coordinates_x _ _ _
  have hj : g.mapMatrix (raw ι A true) = N := coordinates_j _ _ _
  refine ⟨g,specialize_affine hf ?_ ?_ ?_,hx,hj⟩
  · rw [alg_at_point,hx,hj]
    exact ⟨ht,hn⟩
  · ext x
    rw [RingHom.comp_apply g]
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  rw [hj]
  exact he

end BUFM.TameGeometry.Direct
end


end
