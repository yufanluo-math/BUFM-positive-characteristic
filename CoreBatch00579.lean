import CoreBatch00568
import CoreBatch00566
import CoreBatch00513
import CoreBatch00195
import CoreBatch00327
import CoreBatch00260
import CoreBatch00565
import CoreBatch00264


-- Positive.BrauerNesbittForTheActualSemisimplifications
section




/-! # Brauer–Nesbitt for finite dimensional representations over an arbitrary field -/

noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 2400000
variable {F G : Type u} [Field F] [Group G]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
open PositiveBG.TraceCriterion
variable {A B : Object G F}

theorem iso_of_charpoly (hA : Split A.act) (hB : Split B.act)
    (ht : ∀ g, (A.act g).charpoly = (B.act g).charpoly) : Nonempty (Iso A B) := by
  have hd := congrArg Polynomial.natDegree (ht 1)
  rw [LinearMap.charpoly_natDegree,LinearMap.charpoly_natDegree] at hd
  let e := LinearEquiv.ofFinrankEq A.space B.space hd
  let i := Iso.move (A:=A) (B:=B) e
  obtain ⟨D,hD⟩ := polynomial_criterion (i.push_split hA) hB
    (fun g ↦ (i.charpoly g).symm.trans (ht g))
  exact ⟨⟨e.trans D,fun g x ↦ by
    change D (e (A.act g x)) = B.act g (D (e x))
    exact (congrArg D (i.comm g x)).trans (hD g (e x))⟩⟩

theorem same_iff_charpoly :
    Same A B ↔ ∀ g, (A.act g).charpoly = (B.act g).charpoly := by
  constructor
  · rintro ⟨X,Y,hX,hY,⟨e⟩⟩ g
    rw [hX.1.charpoly,hY.1.charpoly,e.charpoly]
  intro ht
  obtain ⟨X,hX⟩ := A.graded_exists
  obtain ⟨Y,hY⟩ := B.graded_exists
  exact ⟨X,Y,hX,hY,iso_of_charpoly hX.2 hY.2
    (fun g ↦ (hX.1.charpoly g).symm.trans ((ht g).trans (hY.1.charpoly g)))⟩

end BUFM.Isobaric.WeilFactors

end


noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 2400000
variable {F G : Type u} [Field F] [Group G]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

def matrixObject (r : G →* Matrix ι ι F) : Object G F where
  space := ι → F
  act := (LinearMap.toMatrixAlgEquiv (Pi.basisFun F ι)).symm.toAlgHom.toMonoidHom.comp r

theorem matrix_polynomial (r : G →* Matrix ι ι F) (g : G) :
    ((matrixObject r).act g).charpoly = (r g).charpoly := by
  let b := Pi.basisFun F ι
  let e := LinearMap.toMatrixAlgEquiv b
  change (e.symm (r g)).charpoly = _
  rw [← LinearMap.charpoly_toMatrix _ b]
  exact congrArg Matrix.charpoly (e.apply_symm_apply (r g))

theorem matrix_criterion {s r : G →* Matrix ι ι F} :
    Same (matrixObject r) (matrixObject s) ↔ ∀ g, (r g).charpoly = (s g).charpoly := by
  simp only [same_iff_charpoly, matrix_polynomial]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.GlobalIsomorphismInTheOriginalMatrixSpaces
section



/-! # The isomorphism criterion in the original matrix spaces -/

noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix PositiveBG.TraceCriterion
universe u
set_option maxHeartbeats 1800000
variable {G F : Type u} [Group G] [Field F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r s : G →* Matrix ι ι F}
theorem matrixObject_act (r : G →* Matrix ι ι F) (g : G) (x : ι → F) :
    (matrixObject r).act g x = (r g *ᵥ x : ι → F) := by
  change Matrix.toLin (Pi.basisFun F ι) (Pi.basisFun F ι) (r g) x = _
  rw [Matrix.toLin_eq_toLin',Matrix.toLin'_apply]

theorem split_matrix (h : CompletelyReducible r) : Split (matrixObject r).act := by
  intro U hU
  obtain ⟨V,hc,hV⟩ := h U (fun g x hx ↦ by
    rw [← matrixObject_act]
    exact hU g x hx)
  exact ⟨V,fun g x hx ↦ by rw [matrixObject_act]; exact hV g x hx,hc⟩

theorem matrix_isomorphism (hr : CompletelyReducible r) (hs : CompletelyReducible s)
    (h : ∀ g, (r g).charpoly = (s g).charpoly) :
    ∃ e : (ι → F) ≃ₗ[F] (ι → F), ∀ g x, e (r g *ᵥ x) = s g *ᵥ e x := by
  obtain ⟨f⟩ := iso_of_charpoly (split_matrix hr) (split_matrix hs)
    (by simp only [matrix_polynomial,h,implies_true])
  exact ⟨f.e, fun g x ↦ by rw [← matrixObject_act,← matrixObject_act]; exact f.comm g x⟩
end BUFM.Isobaric.WeilFactors

end
end


-- Positive.SemisimpleComparisonUnderAnIntertwiner
section



/-! # Changing the coefficient space in the trace test -/

noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix PositiveBG.TraceCriterion
universe u
set_option maxHeartbeats 1800000
variable {G F : Type u} [Group G] [Field F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r s : G →* Matrix ι ι F}
theorem character_matrix (r : G →* Matrix ι ι F) (g : G) :
    (matrixObject r).character g = (r g).trace := by
  let b := Pi.basisFun F ι
  let e := LinearMap.toMatrixAlgEquiv b
  change LinearMap.trace F (ι → F) (e.symm (r g)) = _
  rw [LinearMap.trace_eq_matrix_trace F b]
  exact congrArg Matrix.trace (e.apply_symm_apply _)

theorem same_on_trace [CharZero F] {J : Type u} [Fintype J] [DecidableEq J]
    (s : G →* Matrix J J F) (h : ∀ g, (r g).trace = (s g).trace) :
    Same (matrixObject r) (matrixObject s) := by
  apply same_iff_character.mpr
  intro g
  rw [character_matrix,character_matrix,h]

theorem transport_trace {J : Type*} [Fintype J] [DecidableEq J] (r : Matrix ι ι F)
    (s : Matrix J J F) (e : (ι → F) ≃ₗ[F] (J → F)) (h : ∀ x, e (r *ᵥ x) = s *ᵥ e x) :
    r.trace = s.trace := by
  have ht : e.conj (Matrix.toLin' r) = Matrix.toLin' s := by
    apply LinearMap.ext
    intro x
    change e (r *ᵥ e.symm x) = s *ᵥ x
    rw [h, e.apply_symm_apply]
  have hh := congrArg (LinearMap.trace F (J → F)) ht
  rw [LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace F (Pi.basisFun F ι),
    LinearMap.trace_eq_matrix_trace F (Pi.basisFun F J),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at hh
  exact hh
end BUFM.Isobaric.WeilFactors

end
end


-- Positive.NormalizedWeilTracesForLocalDataOfEveryRank
section



/-! # Summing the normalized Weil traces without any condition on the local supports -/

noncomputable section
namespace BUFM.Isobaric
open Matrix WeilFactors
universe u
set_option maxHeartbeats 2500000
variable {G W F : Type u} [Group G] [Group W] [Field F] {ι : Type u}
    [Fintype ι] [DecidableEq ι] {A : Type u} [Fintype A] [DecidableEq A]
    {a b : A → ℕ} [Nonempty ι] {J : Type u} [Fintype J] [DecidableEq J]
/-- Traces on arbitrary Weil elements. No condition that the local
supercuspidal supports consist of characters is used. -/
theorem sum_normalized
    (e : ι ≃ Index (fun i ↦ a i * b i)) (ha : ∀ i, 0 < a i)
    (ε : G →* Fˣ) (s : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) F)
    (ψ : A → G →* Fˣ) (U : GL ι F) (g : G)
    (w : Fˣ) (c : A → Fˣ) (tr : A → F) (v : F)
    (he : ε g = (w^2)⁻¹)
    (hs : ∀ i, (s i g).trace = (w^(a i - 1) * c i).val * tr i)
    (hp : ∀ i, ψ i g = correcting (a i) (b i) (Fintype.card ι) w (c i))
    (hv : v = ∑ i, ∑ j : Fin (b i), (stringScalar (b i) j w).val * tr i) :
    (basis U (discrete ε s ψ b e) g).trace = (w^(Fintype.card ι - 1)).val * v := by
  rw [trace_basis,trace_discrete,hv,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he,hs,hp,trace_corrected (ha i) Fintype.card_pos]
end BUFM.Isobaric
end


noncomputable section
namespace BUFM.Isobaric
open Matrix WeilFactors
universe u
set_option maxHeartbeats 2500000
variable {G W F : Type u} [Group G] [Group W] [Field F] {ι : Type u}
    [Fintype ι] [DecidableEq ι] {A : Type u} [Fintype A] [DecidableEq A]
    {a b : A → ℕ} [Nonempty ι] {J : Type u} [Fintype J] [DecidableEq J]
theorem normalized_local_parameter [CharZero F]
    (e : ι ≃ Index (fun i ↦ a i * b i)) (ha : ∀ i, 0 < a i)
    (ε : G →* Fˣ) (s : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) F)
    (ψ : A → G →* Fˣ) (U : GL ι F) (π : W →* G)
    (w : W →* Fˣ) (c : A → W → Fˣ) (tr : A → W → F)
    (D : W →* Matrix J J F) (R : W →* Matrix ι ι F)
    (hR : ∀ g, (R g).trace = (basis U (discrete ε s ψ b e) (π g)).trace)
    (he : ∀ g, ε (π g) = (w g ^ 2)⁻¹)
    (hs : ∀ i g, (s i (π g)).trace = (w g ^ (a i - 1) * c i g).val * tr i g)
    (hp : ∀ i g, ψ i (π g) = correcting (a i) (b i) (Fintype.card ι) (w g) (c i g))
    (hd : ∀ g, (D g).trace =
      ∑ i, ∑ j : Fin (b i), (stringScalar (b i) j (w g)).val * tr i g) :
    Same (matrixObject R) (matrixObject (tensor (values (w ^ (Fintype.card ι - 1))) D)) := by
  apply same_on_trace
  intro g
  rw [hR]
  change _ = ((w g ^ (Fintype.card ι - 1)).val • D g).trace
  rw [Matrix.trace_smul,smul_eq_mul]
  exact sum_normalized e ha ε s ψ U (π g) (w g) (fun i ↦ c i g)
    (fun i ↦ tr i g) _ (he g) (fun i ↦ hs i g) (fun i ↦ hp i g) (hd g)
end BUFM.Isobaric

end
end


-- Positive.LabelledWeightsOnAllTheSummandsOfThePacket
section




/-! # Adding the labelled multiplicities on every term of an arbitrary packet -/

noncomputable section
namespace BUFM.Periods.LocalComparison.DeRhamData
open Matrix Isobaric WeilFactors
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
variable {G H W S F ι : Type u} [Group G] [Group H] [Group W] [Field F]
    [Fintype ι] [DecidableEq ι] {C : Ranks ι} {Y : C.InfinityType S}
    {T : DeRhamData H W S F}
theorem cycle_power {ε : H →* Fˣ} {α : W →* F}
    (h : T.line ε (fun _ ↦ -1) α) (m : ℕ) :
    T.line (ε ^ m) (fun _ ↦ -(m : ℤ)) (α ^ m) := by
  induction m with
  | zero => simpa only [pow_zero, Nat.cast_zero,neg_zero] using T.unit
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have eq : (fun _ : S ↦ -((m + 1 : ℕ) : ℤ)) =
        (fun _ ↦ -(m : ℤ)) + (fun _ ↦ -1) := by
      funext s
      rw [Pi.add_apply]
      omega
    rw [eq]
    exact T.mul ih h

omit [DecidableEq ι] in
theorem sum_weights (Y : C.InfinityType S) (s : S) (d : ℤ) :
    (∑ b : C.Members, counts (Y.weight s b.1) (d - -(b.2.val : ℤ) - Y.correction s b.1)) =
      counts (fun i : Fin (Fintype.card ι) ↦ (i.val : ℤ)) d := by
  let p := C.spread.symm.trans (Y.order s)
  let f : Fin (Fintype.card ι) → ℕ := fun j ↦ if (j.val : ℤ) = d then 1 else 0
  change _ = ∑ j, f j
  conv_rhs => rw [← p.sum_comp f,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  unfold counts
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if Y.weight s b.1 i = d - -(b.2.val : ℤ) - Y.correction s b.1 then 1 else 0) =
    if ((Y.order s (C.index b.1 i b.2)).val : ℤ) = d then 1 else 0
  rw [← Y.string_weight]
  split <;> split <;> omega
end BUFM.Periods.LocalComparison.DeRhamData
end


noncomputable section
namespace BUFM.Periods.LocalComparison.DeRhamData
open Matrix Isobaric WeilFactors
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
variable {G H W S F ι : Type u} [Group G] [Group H] [Group W] [Field F]
    [Fintype ι] [DecidableEq ι] {C : Ranks ι} {Y : C.InfinityType S}
    {T : DeRhamData H W S F}
variable [TopologicalSpace G] [TopologicalSpace F] {σ : G →* G} {ε : G →* Fˣ}
    {P : C.Choices σ ε} {π : H →* G}
    {α : W →* F} {β : C.A → W →* F}
    {s : ∀ i, W →* Matrix (Fin (C.a i)) (Fin (C.a i)) F}

def memberWeil (α : W →* F) (β : C.A → W →* F)
    (s : ∀ i, W →* Matrix (Fin (C.a i)) (Fin (C.a i)) F) (b : C.Members) :=
  tensor (α ^ b.2.val) (tensor (β b.1) (s b.1))

theorem realize_packet
    (e : ι ≃ Fin (Fintype.card ι))
    (hε : T.line (ε.comp π) (fun _ ↦ -1) α)
    (hβ : ∀ i, T.line ((P i).ψ.comp π) (fun l ↦ Y.correction l i) (β i))
    (hs : ∀ i, T.realizes ((P i).s.comp π) (fun l ↦ counts (Y.weight l i)) (s i)) :
    T.realizes (reorder e ((C.packet P 1 1).comp π))
      (fun _ ↦ counts (fun i : Fin (Fintype.card ι) ↦ (i.val : ℤ)))
      (orthogonal (e.symm.trans C.spread) (memberWeil α β s)) := by
  rw [Ranks.one_sum_order]
  let m := fun (b : C.Members) (l : S) (d : ℤ) ↦
    counts (Y.weight l b.1) (d - -(b.2.val : ℤ) - Y.correction l b.1)
  have he : (fun _ : S ↦ counts (fun i : Fin (Fintype.card ι) ↦ (i.val : ℤ))) =
      fun l d ↦ ∑ b, m b l d := by
    funext l d
    exact (sum_weights Y l d).symm
  rw [he]
  exact T.sum (e.symm.trans C.spread) (c:=m) (r:=Ranks.member P π) (w:=memberWeil α β s)
    fun b ↦ T.twist (cycle_power hε b.2.val) (T.twist (hβ b.1) (hs b.1))
end BUFM.Periods.LocalComparison.DeRhamData

end
end


-- Positive.TheUnderlyingWeilRepresentationOnTheFullPeriodSpace
section



/-! # Weil semisimplification on the period space without any local splitting hypothesis on the parameter -/

noncomputable section
namespace BUFM.Periods.LocalComparison.DeRhamData
open Matrix Isobaric WeilFactors
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
variable {G H W S F ι : Type u} [Group G] [Group H] [Group W] [Field F]
    [Fintype ι] [DecidableEq ι] {C : Ranks ι} {Y : C.InfinityType S}
    {T : DeRhamData H W S F}
variable {α : W →* F} {β : C.A → W →* F}
    {s : ∀ i, W →* Matrix (Fin (C.a i)) (Fin (C.a i)) F}

omit [DecidableEq ι] in
theorem trace_realization (e : ι ≃ Fin (Fintype.card ι)) (g : W) :
    (orthogonal (e.symm.trans C.spread) (memberWeil α β s) g).trace =
      ∑ i, ∑ j : Fin (C.b i), α g ^ j.val * (β i g * (s i g).trace) := by
  rw [trace_orthogonal,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (α g ^ j.val • (β i g • s i g)).trace = _
  rw [Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]

variable [Nonempty ι] [CharZero F] {m : ℕ}

omit [DecidableEq ι] in
theorem weil_at_prime (e : ι ≃ Fin (Fintype.card ι))
    (w : W →* Fˣ) (c : C.A → W → Fˣ) (tr : C.A → W → F) (D : W →* Matrix (Fin m) (Fin m) F)
    (he : ∀ g, α g = ((w g ^ 2)⁻¹).val)
    (hs : ∀ i g, (s i g).trace = (w g ^ (C.a i - 1) * c i g).val * tr i g)
    (hp : ∀ i g, β i g = (correcting (C.a i) (C.b i) (Fintype.card ι) (w g) (c i g)).val)
    (hd : ∀ g, (D g).trace =
      ∑ i, ∑ j : Fin (C.b i), (stringScalar (C.b i) j (w g)).val * tr i g) :
    Same (ofMatrix (orthogonal (e.symm.trans C.spread) (memberWeil α β s)))
      (ofMatrix (tensor (values (w ^ (Fintype.card ι - 1))) D)) := by
  apply same_iff_character.mpr
  intro g
  have hom {m' : ℕ} (q : W →* Matrix (Fin m') (Fin m') F) :
      (ofMatrix q).character g = (q g).trace := endTrace q g
  rw [hom,hom,trace_realization]
  change _ = ((w g ^ (Fintype.card ι - 1)).val • D g).trace
  rw [Matrix.trace_smul,smul_eq_mul,hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he,hs,hp,trace_corrected (C.positive i) Fintype.card_pos]
end BUFM.Periods.LocalComparison.DeRhamData

end
end


-- BUFM.SpecialMinor
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Lock p j (P.model T) H τ η O)
open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hu : LocalChoice W B.sign N S₀ S)

include hm hu in
omit [NumberField K] in
theorem minor_bound {r : Reps X (Rows (J × Fin n) O) U.D.D}
    (hh : meets L E B.split D) (hr : P.AtPlaces T L E B.split r) :
    MinorBound p X (lattice L E B.source) r :=
  bound_at_places L E B.source (p := p) (n := D.n) (X := X) (r := r)
    D.reserve hh (LocalChoice.trivial P T L E B.split hm hu D.pos (X := X)) hr.values

end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.ModelAfterCM
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Lock p j (P.model T) H τ η O)
open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hb : BadPlaces N p S₀)
    (hu : LocalChoice W B.sign N S₀ S)
variable [TopologicalSpace G] [IsTopologicalGroup G]
    (hj : Topology.IsEmbedding j) (he : IsOpenMap e) (hη : IsLocallyConstant η)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)


include hm hb hu hj he hη hf in
theorem after_base (hh : meets L E B.split D) :
    ∃ r : Reps X (Rows (J × Fin n) O) U.D.D, P.AtPlaces T L E B.split r ∧
      InfiniteModel p X (reduced L E B.source) (lattice L E B.source) (RingHom.id _) r := by
  have hl := P.continuous_lattice T L E B hj he hη
  obtain ⟨r,hr⟩ := P.at_places T L E B.split hm hu D.pos X hl
  exact ⟨r,hr,P.lattice_exact T L E B D hm hb hu hf hl,
    P.minor_bound T L E B D hm hu hh hr,hr.values,P.infinite_lattice T L E B⟩

include hm hb hu hj he hη hf hH in
theorem kept_model (hd : P.Retains T B D) :
    ∃ r : Reps X (Rows (J × Fin n) O) U.D.D, P.AtPlaces T L E B.split r ∧
      InfiniteModel p X (reduced L E B.source) (lattice L E B.source) (RingHom.id _) r :=
  P.after_base T L E B D hm hb hu hj he hη hf (P.admissible_kernel T L E B D hH hd)

end SinglePrime
end BUFM.Reduction

end
end
