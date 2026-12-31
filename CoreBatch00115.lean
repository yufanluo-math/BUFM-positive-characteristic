import CoreBatch00111
import BUFM.PlaceData
import BUFM.Detection
import Positive.TransportTests
import Positive.ClosedCondition
import BUFM.GeneratedOver
import BUFM.WordSubstitution
import Positive.RecoverLattice
import BUFM.WordJacobian


-- Positive.LocalSpecifications
section


/-! # Local duality on all projected coefficient algebras -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

include hU in
theorem local_spec (j : J) :
    Specification (w.system (red ε b) H.cast P) tr (localChoices w.action (locals H))
      (aux j) ((locals H).ρ j) (s.φ j) (s.τ j) (f j) := by
  let m := H.marking j
  have hχ : IsLocallyConstant ((locals H).ρ j) :=
    (H.continuous.comp_continuous (Ω.cont (aux j))).comp (fun x ↦ x.mat.val)
  refine ⟨⟨m.q,⟨⟨m.H,m.β,m.onto,m.kernel,?_,m.relation,m.depth,m.presentation⟩⟩⟩,hχ,
    fun g ↦ (support_iff P U _).mpr (local_mem H E hU j g),
    m.cyclo,fun g X _ ↦ Polar.at_restriction r (red ε b) H.cast (Ω.i _) m.trivial m.cyclo g X,
    m.invariant,has_directions (r := locals H) (fun _ ↦ rfl) w.linear j,(H.marked j).poly,H.small j⟩
  intro g hg
  have hh : r (Ω.i (aux j) g) = 1 := m.unramified hg
  change (r (Ω.i _ g)).mat.val = 1
  rw [hh,Point.mat_one,Units.val_one]

variable [IsAlgClosed C] [CharZero C]

include H w P lnk in
omit [Finite Z] in
theorem smaller (inside : ∀ X ∈ U, Pattern.On M X) (j : J) :
    ∃ x, x ^ depth p (2*Nat.card ι^2) E.O
      (↥U →+ Tors p b (Additive Cˣ)) (Point d ν) = E.q (s.frob j) := by
  haveI := H.tors_finite
  let t := w.system (red ε b) H.cast P
  let l := t.write.comp (Pattern.supported M B).subtype
  apply reduced_depth l.toAddMonoidHom _ (E.deep j)
  intro X
  exact ⟨⟨X.val,inside _ X.property⟩,t.left X⟩

end BUFM.SubDual

end
end


-- Positive.SiteComparison
section


/-! # Arithmetic comparison for a nonsplit coefficient algebra -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

variable [IsAlgClosed C] [CharZero C] [CharP (ResidueField B) p]

include hU in
theorem comparison (inside : ∀ X ∈ U, Pattern.On M X) :
    Comparison (w.detected H.continuous) (w.system (red ε b) H.cast P) tr
      (localChoices w.action (locals H)) E.N E.q E.β E.q₀ E.σ (representation r E.q E.tags)
        s.frob (fun j ↦ ⟨s.inertia j,E.unram j⟩) f where
  base := E.base
  deep := smaller H E w P inside
  kernel := w.kernel _ _ _ _ P E.onto E.cycloKernel hU
  signs := signs r _ _ _ _
  positive g hg := positive_tag r _ _ _ _ g (E.positive g hg)
  small := E.small
  compatible := ⟨fun x ↦ x.mat.val, fun _ ↦ rfl,fun j ↦
    ⟨aux j,s.φ j,s.τ j,(locals H).ρ j,rfl,rfl,rfl,rfl,local_spec H E w P hU j⟩⟩

omit [Finite B] [Finite Z] [CharP (ResidueField B) p] [IsAlgClosed C] [CharZero C]
  [Fintype T] [Fintype J] [Fintype W] in
def subrepr (hU : ∀ x, representation r E.q E.tags x ∈ U) : E.q.ker →* ↥U where
  toFun x := ⟨_, hU x⟩
  map_one' := Subtype.ext (map_one (representation r E.q E.tags))
  map_mul' g h := Subtype.ext (map_mul (representation r E.q E.tags) g h)

variable {χ : B →+ Tors p b (Additive Cˣ)}
include P lnk in
theorem vanishing (inside : ∀ X ∈ U, Pattern.On M X) (h : PerfectCharacter χ)
    (y : G → ↥U →+ Tors p b (Additive Cˣ))
    (hy : Selmer w.action (cyclo (Additive Cˣ) ε b) Ω tr (localChoices w.action (locals H)) y) :
    SelmerEstimate.Vanishes B (subrepr E hU) y := by
  exact (comparison H E w P hU inside).annihilated (w.system _ _ P) h H.precision
    (E.continuous b) (allowed w.action (locals H)) (fun _ ↦ rfl) y hy

end BUFM.SubDual

end
end


-- Positive.RealMatrices
section


/-! # A common residual rank at all real places -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {P : Projector ι B} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

abbrev cx (i : W) := (H.real i).element
abbrev px (i : W) := (r (cx H i)).mat

omit [IsTopologicalGroup G] in
theorem cx_square (i : W) : cx H i * cx H i = 1 := by
  change Ω.i _ (H.real i).c * Ω.i _ (H.real i).c = _
  rw [← map_mul,(H.real i).square,map_one]

omit [IsTopologicalGroup G] in
theorem px_symm (i : W) : (px H i).valᵀ = (px H i).val := by
  have h : r (cx H i) * r (cx H i) = 1 := by rw [← map_mul,cx_square,map_one]
  have htag := congrArg Point.tag h
  rw [Point.tag_mul,Point.tag_one] at htag
  exact ((r (cx H i)).real_law (H.real i).sign (H.real i).char htag).mp h

theorem cx_equal (i j : W) : E.q (cx H i) = E.q (cx H j) :=
  E.factors _ _ ((H.real i).cyclo.trans (H.real j).cyclo.symm)
    ((H.real i).sign.trans (H.real j).sign.symm)

theorem px_product (hU : ∀ x, representation r E.q E.tags x ∈ U)
    (i j : W) : (px H i).val * (px H j).inv ∈ U := by
  let g : E.q.ker := ⟨cx H i * (cx H j)⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,cx_equal H E i j,← map_mul,mul_inv_cancel,map_one]⟩
  have he : r g.val * r (cx H j) = r (cx H i) := by
    rw [← map_mul]; exact congrArg r (inv_mul_cancel_right _ _)
  have hm := congrArg (fun t ↦ t.mat.val) he
  dsimp only at hm
  rw [Point.positive _ _ (by rw [E.tags g,map_one]),Units.val_mul] at hm
  change (r (cx H i)).mat.val * _ ∈ U
  rw [← hm,Matrix.mul_assoc,show (r (cx H j)).mat.val * (px H j).inv = 1 from Units.val_inv _,mul_one]
  exact hU g

end BUFM.SubDual

end
end


-- Positive.SameRealRank
section


/-! # Identifying the correction at every real place before taking lengths -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {P : Projector ι B} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

open Lattice Module
variable {k : Type*} [Field k] (l : B →+* k) (V : Subalgebra k (Mat ι k))

def skewRank (i : W) := finrank k (V.toSubmodule.map
  (realNorm (l.mapMatrix (px H i).val) (l.mapMatrix (px H i).inv)))

omit [IsTopologicalGroup G] in
theorem mapped_symm (i : W) : (l.mapMatrix (px H i).val)ᵀ = l.mapMatrix (px H i).val := by
  rw [RingHom.mapMatrix_apply,← transpose_map,px_symm]

theorem skewRank_eq (hU : ∀ x, representation r E.q E.tags x ∈ U)
    (hV : ∀ X ∈ U, l.mapMatrix X ∈ V) (i j : W) :
    skewRank H l V i = skewRank H l V j := by
  apply all_real (A := V.toSubmodule) (fun hx hy ↦ V.mul_mem hx hy)
    (mapped_symm H l i) (mapped_symm H l j)
  · rw [← map_mul,Units.inv_val,map_one]
  · rw [← map_mul,Units.val_inv,map_one]
  · rw [← map_mul,Units.inv_val,map_one]
  · rw [← map_mul,Units.val_inv,map_one]
  · rw [← map_mul]
    exact hV _ (px_product H E hU i j)
  · rw [← map_mul]
    exact hV _ (px_product H E hU j i)

variable (w : Stable r U) [Finite B] [IsLocalHom l]

omit [IsTopologicalGroup G] in
theorem real_bound_at (hf : Function.Surjective l)
    (hl : ∀ X ∈ V, ∃ Y : U, l.mapMatrix Y.val = X) (i : W) :
    Nat.card (cocycles (w.action.comp (Ω.i (infinity i)))) * Nat.card B ^ skewRank H l V i ≤
      Nat.card ↥U := by
  let v := H.real i
  haveI := v.discrete
  have hn : v.c ≠ 1 := by
    intro he
    have hs := v.sign
    rw [he,map_one,map_one,Point.tag_one,map_one] at hs
    omega
  rw [Nat.mul_comm]
  apply real_order (B := V.toSubmodule) (A := w.action.comp (Ω.i (infinity i))) hf
    (px H i).val (px H i).inv U.toSubmodule.subtype Subtype.val_injective
      hl v.c v.square hn v.cases
  intro X
  change X.val + adj d ν (r (cx H i)) X.val =
    X.val - (r (cx H i)).mat.val * X.valᵀ * (r (cx H i)).mat.inv
  rw [Point.adj_val,Point.parity_neg (show d.δ (r (cx H i)).tag = -1 from v.sign),Matrix.mul_neg,Matrix.neg_mul,sub_eq_add_neg]

end BUFM.SubDual

end
end


-- Positive.SiteUpper
section



/-! # The linear global inequality on the marked arithmetic system -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

variable {k : Type*} [Field k] (l : B →+* k) (V : Subalgebra k (Mat ι k)) [IsLocalHom l]

include hU P lnk in
theorem site_upper (hf : Function.Surjective l)
    (hl : ∀ X ∈ V, ∃ Y : U, l.mapMatrix Y.val = X)
    (hV : ∀ X ∈ U, l.mapMatrix X ∈ V)
    (gw : Polar.DualityData ε tr) (a : T) (i : W) :
    Nat.card (Tangent w.action (locals H) a) *
      Nat.card (invariants (dual w.action (cyclo (Additive Cˣ) ε b))) *
      Nat.card B ^ (Fintype.card W * skewRank H l V i) ≤
    Nat.card (dualClasses w.action (cyclo (Additive Cˣ) ε b) Ω tr (localChoices w.action (locals H))) *
      Nat.card B ^ (Fintype.card ι * Fintype.card J) := by
  have hc := w.continuous H.continuous
  have he (x : U) : p^b • x = 0 := by
    apply Subtype.ext
    ext i j
    exact H.precision.bound _
  have hg := (gw.duality _ _ hc he).2.1
  have h (j : J) := local_spec H E w P hU j
  have ha (j : J) : AdjointThrough (w.action.comp (Ω.i (aux j))) (MonoidHom.id _)
      ((locals H).ρ j) :=
    fun g X ↦ (h j).action_eq H.precision.nontrivial (fun _ ↦ rfl) g X
  have hj (j : J) : Nat.card (markParams w.action (locals H) j) =
      Nat.card ↥U * Nat.card B ^ Fintype.card ι :=
    (h j).order H.precision (linked_order P U) (fun _ ↦ rfl)
  have hi (j : W) :
      Nat.card (cocycles (w.action.comp (Ω.i (infinity j)))) * Nat.card B ^ skewRank H l V i ≤
        Nat.card ↥U := by
    rw [skewRank_eq H E l V hU hV i j]
    exact real_bound_at H l V w hf hl j
  have hs := tangent_upper (r := locals H) hg hc ha (fun j ↦ (h j).polynomial)
      (fun _ ↦ skewRank H l V i) hj hi a
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using hs

end BUFM.SubDual

end
end


-- Positive.FiniteParameters
section



/-! # Finiteness before comparing cardinalities -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

variable {G V M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {S : Places G V}
    {E : V → Type u} [∀ v, AddCommGroup (E v)]
    {u₀ : ∀ v, E v →+ (S.D v → M)} {o : V} {read : E o →+ M}

theorem finite_framed [Finite V] [Finite (cocycles A)] [∀ v, Finite (E v)] :
    Finite (fixedParameters A S u₀ o read) := by
  let i : fixedParameters A S u₀ o read → cocycles A × (∀ v, E v) :=
    fun x ↦ (⟨x.val.val.1,x.val.property.1⟩,x.val.val.2)
  apply Finite.of_injective i
  intro x y e
  have he := congrArg Prod.snd e
  exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun u ↦ u.1.val) e)
    he))

theorem finite_real [DiscreteTopology G] [Finite M]
    (c : G) (hc : c*c = 1) (hn : c ≠ 1) (hd : ∀ g, g = 1 ∨ g = c) :
    Finite (cocycles A) :=
  Finite.of_injective _ (realEval_bijective A c hc hn hd).injective

end BUFM.SubDual

end
end


-- Positive.SiteDetects
section


/-! # Detection for the subalgebra and for its Tate dual -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

variable {ξ X D : Type u} [Group X] [Group D] [TopologicalSpace X] [TopologicalSpace D]
    {m : ξ → X} {x : X →* D} {y : G →* D} [CharP (ResidueField B) p]
    (hx : Topology.IsQuotientMap x) (hy : Topology.IsQuotientMap y)
    (hm : Marked.Generates m) (hk : y.ker ≤ CompactSupport.residual p E.N)

include H hx hy hm hk in
omit [Finite Z] in
theorem detect :
    ∃ v : ξ → G, Detects w.action v := by
  apply residual_detection hx hy hm hk (w.continuous H.continuous) (b := b)
  · intro X
    exact Subtype.ext (Matrix.ext fun _ _ ↦ H.precision.bound _)
  · intro g
    obtain ⟨n,h,_⟩ := E.small g
    exact ⟨n,w.trivial h⟩

include H E in
omit [Finite Z] [Finite B] [CharP (ResidueField B) p] in
theorem dual_cont :
    IsLocallyConstant (dual w.action (cyclo (Additive Cˣ) ε b)) :=
  dual_lc (w.continuous H.continuous) (scale_lc (E.continuous b))

include H hx hy hm hk in
omit [Finite Z] in
theorem detect_dual :
    ∃ v : ξ → G, Detects (dual w.action (cyclo (Additive Cˣ) ε b)) v := by
  apply residual_detection hx hy hm hk (dual_cont H E w) tors_exponent
  intro g
  obtain ⟨n,h₁,h₂⟩ := E.small g
  exact ⟨n,(w.detected H.continuous).small_dual h₁ h₂⟩

include hx hy hm hk hU P lnk in
theorem finite_tangent [Finite ξ] (a : T) :
    Finite (Tangent w.action (locals H) a) := by
  obtain ⟨_,hv⟩ := detect H E w hx hy hm hk
  haveI := hv.finite
  have h : ∀ v, Finite (atSlot w.action (locals H) v).E := by
    rintro (o|j|i)
    · exact inferInstanceAs (Finite ↥U)
    · have he := (local_spec H E w P hU j).order H.precision (linked_order P U) (fun _ ↦ rfl)
      exact Nat.finite_of_card_ne_zero (he.trans_ne (Nat.mul_pos Nat.card_pos
        (pow_pos Nat.card_pos _)).ne')
    · let v := H.real i
      haveI := v.discrete
      have hn : v.c ≠ 1 := by
        intro he
        have hs := v.sign
        rw [he,map_one,map_one,Point.tag_one,map_one] at hs
        omega
      exact finite_real (A := w.action.comp (Ω.i (infinity i))) v.c v.square hn v.cases
  exact finite_framed

end BUFM.SubDual

end
end


-- Positive.ConcreteDual
section


/-! # Annihilation and length for a finite arithmetic specialization -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

variable {ξ X D : Type u} [Group X] [Group D] [TopologicalSpace X] [TopologicalSpace D]
    {m : ξ → X} {x : X →* D} {y : G →* D} [CharP (ResidueField B) p]
    (hx : Topology.IsQuotientMap x) (hy : Topology.IsQuotientMap y)
    (hm : Marked.Generates m) (hk : y.ker ≤ CompactSupport.residual p E.N)
variable [CompactSpace G] [IsAlgClosed C] [CharZero C] [Finite ξ]
    {I : Type*} [Finite I] {scalar0 : B} {marks : I → E.q.ker}
    (hc : SelmerEstimate.Covers (subrepr E hU) marks scalar0)
    (gen : I → U) (hgen : ∀ z, z ∈ Submodule.span B (Set.range gen))
    (inside : ∀ X ∈ U, Pattern.On M X)

omit [Finite Z] [Fintype T] [Fintype J] [Fintype W] [Finite B] [CompactSpace G] [CharP (ResidueField B) p]
  [IsAlgClosed C] [CharZero C] in
theorem joint_ker : (ε.prod (Point.sign.comp r)).ker ≤ E.q.ker := by
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  rw [MonoidHom.mem_ker,← map_one E.q]
  apply E.factors
  · exact (congrArg Prod.fst he).trans (map_one ε).symm
  · exact (congrArg Prod.snd he).trans (map_one _).symm

include hx hy hm hk P lnk hc hgen inside in
theorem concrete_dual :
    Finite (invariants (dual w.action (cyclo (Additive Cˣ) ε b))) ∧
    Nat.card (dualClasses w.action (cyclo (Additive Cˣ) ε b) Ω tr (localChoices w.action (locals H))) ≤
      Nat.card B ^ (Nat.card I * (Nat.card I + 2)) *
        Nat.card (times B scalar0).ker ^ (Nat.card I * Nat.card ξ) := by
  obtain ⟨χ,hχ⟩ := bounded_exists C H.precision.uniformizer H.precision.bound
  haveI := (SelmerEstimate.dual_size hχ gen hgen).1
  obtain ⟨v,hv⟩ := detect_dual H E w hx hy hm hk
  have h₁ : ε (cx H E.arch) = -1 := (H.real E.arch).cyclo
  have h₂ : (Point.sign.comp r) (cx H E.arch) = -1 := (H.real E.arch).sign
  refine ⟨inferInstance,?_⟩
  exact SelmerEstimate.bound E.levels h₁ h₂ (joint_ker E) (linear_times w.linear scalar0)
    (dual_cont H E w) hv hc (vanishing H E w P hU inside hχ) hχ gen hgen

end BUFM.SubDual

end
end


-- Positive.ConcreteUpper
section


/-! # The finite-level inequality for the nonspanning locus -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

variable {ξ X D : Type u} [Group X] [Group D] [TopologicalSpace X] [TopologicalSpace D]
    {m : ξ → X} {x : X →* D} {y : G →* D} [CharP (ResidueField B) p]
    (hx : Topology.IsQuotientMap x) (hy : Topology.IsQuotientMap y)
    (hm : Marked.Generates m) (hk : y.ker ≤ CompactSupport.residual p E.N)
variable [CompactSpace G] [IsAlgClosed C] [CharZero C] [Finite ξ]
    {I : Type*} [Finite I] {scalar0 : B} {marks : I → E.q.ker}
    (hc : SelmerEstimate.Covers (subrepr E hU) marks scalar0)
    (gen : I → U) (hgen : ∀ z, z ∈ Submodule.span B (Set.range gen))
    (inside : ∀ X ∈ U, Pattern.On M X)
variable {k : Type*} [Field k] (l : B →+* k) (V : Subalgebra k (Mat ι k)) [IsLocalHom l]
    (hf : Function.Surjective l)
    (hl : ∀ X ∈ V, ∃ Y : U, l.mapMatrix Y.val = X)
    (hV : ∀ X ∈ U, l.mapMatrix X ∈ V)
    (gw : Polar.DualityData ε tr)

include hx hy hm hk P lnk hc hgen inside hf hl hV gw in
theorem concrete_upper (a : T) (i : W) :
    Finite (Tangent w.action (locals H) a) ∧
    Nat.card (Tangent w.action (locals H) a) *
      Nat.card B ^ (Fintype.card W * skewRank H l V i) ≤
    Nat.card B ^ (Fintype.card ι * Fintype.card J + Nat.card I * (Nat.card I + 2)) *
        Nat.card (times B scalar0).ker ^ (Nat.card I * Nat.card ξ) := by
  refine ⟨finite_tangent H E w P hU hx hy hm hk a,?_⟩
  obtain ⟨hfin,hb⟩ := concrete_dual H E w P hU hx hy hm hk hc gen hgen inside
  have he := site_upper H E w P hU l V hf hl hV gw a i
  have hpos : 0 < Nat.card (invariants (dual w.action (cyclo (Additive Cˣ) ε b))) := Nat.card_pos
  have hi := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpos)).trans he
  apply (hi.trans (Nat.mul_le_mul_right _ hb)).trans_eq
  rw [pow_add]
  ac_rfl

end BUFM.SubDual

end
end


-- Positive.DvrUpper
section



/-! # Uniformity over all finite specializations, with varying arithmetic groups -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B]

variable {ξ X D : Type u} [Group X] [Group D] [TopologicalSpace X] [TopologicalSpace D]
    {m : ξ → X} {x : X →* D} {y : G →* D} [CharP (ResidueField B) p]
    (hx : Topology.IsQuotientMap x) (hy : Topology.IsQuotientMap y)
    (hm : Marked.Generates m) (hk : y.ker ≤ CompactSupport.residual p E.N)

open Lattice KernelSize
variable [CompactSpace G] [IsAlgClosed C] [CharZero C] [Finite ξ]
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Subalgebra K (Mat ι K)} {Γ : Type*} {ρ : Γ → Mat ι R}
    {j : R →+* B} (hj : Function.Surjective j) (I : Lattice.Tests A ρ)
    (w : Stable r (quotientAlgebra A hj))
    (inside : ∀ X ∈ quotientAlgebra A hj, Pattern.On M X)
    (hr : ∀ g, ρ g ∈ moduleOf A)
    (same : Set.range (j.mapMatrix ∘ ρ) = Set.range (representation r E.q E.tags))
    (gw : Polar.DualityData ε tr)

include hx hy hm hk inside hr same gw in
theorem dvr_upper {l : B →+* ResidueField R} [IsLocalHom l] (hf : Function.Surjective l)
    (hℓ : l.comp j = residue R) (a : T) (i : W) :
    Finite (Tangent w.action (locals H) a) ∧
    Nat.card (Tangent w.action (locals H) a) *
      Nat.card B ^ (Fintype.card W * skewRank H l (quotientAlgebra A residue_surjective) i) ≤
    Nat.card B ^ (Fintype.card ι * Fintype.card J + Lattice.rank A * (Lattice.rank A + 2)) *
        index I.a ^ (Lattice.rank A * Nat.card ξ) := by
  have hU (g) : representation r E.q E.tags g ∈ quotientAlgebra A hj := by
    obtain ⟨x',he⟩ := same.ge (Set.mem_range_self g)
    rw [← he]
    exact reduce_mem A hj (hr x')
  obtain ⟨P,_,hp⟩ := projection A hj
  letI : Linked P (quotientAlgebra A hj) := ⟨hp⟩
  obtain ⟨v,hv⟩ := enough A hj
  obtain ⟨i₀,hi⟩ := I.transfer hj (r := subrepr E hU) same.le
  have hc : SelmerEstimate.Covers (subrepr E hU) i₀ (j I.a) := hi
  obtain ⟨hV,hl⟩ := residue_map hj A hℓ
  obtain ⟨ht,hu⟩ := concrete_upper H E w P hU hx hy hm hk hc v hv inside l
    (quotientAlgebra A residue_surjective) hf hl hV gw a i
  rw [Nat.card_eq_fintype_card (α := Fin (Lattice.rank A)),Fintype.card_fin] at hu
  exact ⟨ht,hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ann_le j hj I.nz) _))⟩

end BUFM.SubDual

end
end


-- Positive.LogInFibre
section



/-! # Testing logarithmic support on a finite coefficient quotient -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν} (D : Differential l s) (f : R →+* B)
    (hv : ∀ z, D.d (ν z).val = 0)

open SubDual
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} {δ : G →* ℤ} {c t : G}
    [IsLocalRing S] [IsLocalRing B]
include hv in
theorem log_in_fibre (hr : AdicPoints r)
    (T : CyclicLevels (signedChar e δ).ker t p) (hc : e c = -1) (hs : δ c = -1)
    {A : Subalgebra B (Mat ι B)} (w : Stable ((specialize d (f.comp s) ν).comp r) A)
    (hH : ∀ h : (e.prod δ).ker, f.mapMatrix (logAt s D.d (r h.val).mat) ∈ A)
    (hz : (r c).mat.val.map D.d = 0) (ht : (r t).mat.val.map D.d = 0) (g : G) :
    f.mapMatrix (logAt s D.d (r g).mat) ∈ A := by
  let r₀ := (specialize d (f.comp s) ν).comp r
  let r₁ := (along d D f hv).comp r
  have hl : IsLocallyConstant r₀ := hr.specialize _ _
  have hl' : IsLocallyConstant r₁ := hr.specialize _ _
  let z (x : G) := Jet.extract (r₀ x) (r₁ x)
  have h : Z₁ ((restricted d _).comp r₀) z :=
    log_cycle hl hl' (fun x ↦ along_red D f hv (r x))
  have he (x : G) : (z x).val = f.mapMatrix (logAt s D.d (r x).mat) :=
    along_read D f hv (r x)
  rw [← he]
  refine Lattice.propagate T hc hs (fun x ↦ (z x).val ∈ A) ?_ ?_ ?_ ?_ ?_ g
  · have hx := (h.1.comp (fun y ↦ y.val ∈ A)).isClosed_fiber True
    simpa only [Function.comp_apply,eq_iff_iff,iff_true] using hx
  · intro x y hx hy
    rw [h.rule]
    exact add_mem hx (w x _ hy)
  · intro x hx
    rw [he]
    exact hH ⟨x,hx⟩
  · dsimp only
    rw [he,logAt,hz,zero_mul,map_zero]
    exact zero_mem _
  · dsimp only
    rw [he,logAt,ht,zero_mul,map_zero]
    exact zero_mem _

end BUFM.SectionNine

end
end


-- Positive.LocalEqualizer
section




/-! # Agreement on a local generating list controls every finite point -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable {I : Type*} {L : Type u} {X : L → GL ι S} {a : I → L} [IsLocalRing S]
    [IsLocalRing B] [Finite B]

theorem generated_agree (h : Generated X a) (f g : S →+* B)
    (he : ∀ i, f.mapMatrix (X (a i)).val = g.mapMatrix (X (a i)).val)
    (x : L) : f.mapMatrix (X x).val = g.mapMatrix (X x).val := by
  obtain ⟨n,hn⟩ := Polar.finite_cut f
  obtain ⟨m,hm⟩ := Polar.finite_cut g
  obtain ⟨y,hy,hx⟩ := h x (max n m)
  have ht : GeneralLinearGroup.map f y = GeneralLinearGroup.map g y := by
    clear hx
    induction hy using Subgroup.closure_induction with
    | mem y h => obtain ⟨i,rfl⟩ := h; exact Units.ext (he i)
    | one => rw [map_one,map_one]
    | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
    | inv x _ h => rw [map_inv,map_inv,h]
  have hq (q : S →+* B) (hp : maximalIdeal S ^ max n m ≤ RingHom.ker q) :
      q.mapMatrix y.val = q.mapMatrix (X x).val := by
    ext i j
    have hz := RingHom.mem_ker.mp (hp (Ideal.Quotient.eq.mp
      (show πn _ _ (y.val i j) = πn _ _ ((X x).val i j) from Matrix.ext_iff.mpr hx i j)))
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)
  rw [← hq f ((Ideal.pow_le_pow_right (le_max_left n m)).trans hn),
      ← hq g ((Ideal.pow_le_pow_right (le_max_right n m)).trans hm)]
  exact congrArg Units.val ht

end BUFM.SectionNine

end
end


-- Positive.LocalVanishing
section




/-! # Vanishing of derivatives on a complete local representation -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

open KernelSize
variable {I : Type*} {L : Type u} {X : L → GL ι S} {a : I → L} [IsLocalRing S]
    [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)] [IsHausdorff (maximalIdeal R) R]

theorem generated_zero (h : Generated X a) (D : Differential l s)
    (he : ∀ i, (X (a i)).val.map D.d = 0)
    (x : L) : (X x).val.map D.d = 0 := by
  apply Patch.matrix_eq_of_precisions (maximalIdeal R)
  intro n
  apply Patch.proj_eq_of_le (Ideal.pow_le_pow_right (Nat.le_succ n))
  haveI := Presentation.finite_cut_ring R n
  haveI := Presentation.local_cut R n
  let f := KernelSize.cut R n
  let u := combine (reduceDiff D f)
  let v := (inc _).comp (f.comp s)
  have ha (k) : u.mapMatrix (X (a k)).val = v.mapMatrix (X (a k)).val := by
    refine Matrix.ext fun i j ↦ ?_
    refine numbers_ext (B := Trunc R n) rfl ?_
    exact ((congrArg f (Matrix.ext_iff.mpr (he k) i j)).trans (map_zero f))
  have H := generated_agree h u v ha x
  rw [map_zero]
  exact Matrix.ext fun i j ↦ congrArg (coef (Trunc R n)) (Matrix.ext_iff.mpr H i j)

end BUFM.SectionNine

end
end
