import CoreBatch00295
import CoreBatch00282
import CoreBatch00116


-- Positive.CrystallineProductBasis
section



/-! # Constant-rank direct summands over a product of characteristic-zero fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

theorem product_frame {I : Type u} {F : I → Type u} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
    (T : Matrix V V (∀ i, F i)) (ht : T * T = T)
    (hr : T.trace = (Fintype.card ι : ∀ i, F i)) :
    Nonempty (Frame T ι) := by
  let f := Pi.evalRingHom F
  have h (i : I) : Nonempty (Frame ((f i).mapMatrix T) ι) := by
    refine frame (by rw [← map_mul,ht]) ?_
    rw [Bundle.map_trace,hr,map_natCast]
  let X (i) := Classical.choice (h i)
  let U : Matrix V ι (∀ i, F i) := fun v t i ↦ (X i).U v t
  let L : Matrix ι V (∀ i, F i) := fun t v i ↦ (X i).L t v
  refine ⟨⟨U,L,?_,?_⟩⟩
  · ext v w i
    have he : (f i).mapMatrix (U * L) = (f i).mapMatrix T := by
      rw [RingHom.mapMatrix_apply,Matrix.map_mul]
      exact (X i).ul
    exact congrFun (congrFun he v) w
  ext v w i
  have he : (f i).mapMatrix (L * U) = (f i).mapMatrix 1 := by
    rw [map_one,RingHom.mapMatrix_apply,Matrix.map_mul]
    exact (X i).lu
  exact congrFun (congrFun he v) w

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.CrystallinePeriodRings
section


/-! # Coefficient rings and the crystalline period matrix criterion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

/-- The coefficient extension of the crystalline period ring. Its fixed
algebra is the product of fields given by extending the maximal
unramified subfield of the local base by the coefficient field. -/
structure RingData (G O : Type u) [Group G] [CommRing O] where
  R : Type u
  [ring : CommRing R]
  [action : MulSemiringAction G R]
  i : O →+* R
  inj : Function.Injective i
  fixed : ∀ g : G, ∀ x, g • i x = i x
  I : Type u
  [finite : Finite I]
  F : I → Type u
  [field : ∀ t, Field (F t)]
  [zero : ∀ t, CharZero (F t)]
  j : (∀ t, F t) →+* R
  injective : Function.Injective j
  invariant : ∀ x, (∀ g : G, g • x = x) ↔ ∃ y, j y = x

attribute [instance] RingData.ring RingData.action RingData.finite RingData.field RingData.zero

namespace RingData
variable (B : RingData G O)

abbrev σ (g : G) := MulSemiringAction.toRingHom G B.R g

def trivializes (r : G → Matrix V V O) :=
  ∃ Y : GL V B.R, ∀ g, B.i.mapMatrix (r g) * (B.σ g).mapMatrix Y.val = Y.val

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem fixes_coefficients (g : G) (M : Matrix V ι O) :
    (M.map B.i).map (B.σ g) = M.map B.i := by
  ext i t
  exact B.fixed g _

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem fixes_scalars (g : G) (M : Matrix V ι (∀ t, B.F t)) :
    (M.map B.j).map (B.σ g) = M.map B.j := by
  ext i t
  exact (B.invariant _).mpr ⟨_,rfl⟩ g

end RingData

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.InvariantPeriodFrame
section


/-! # Descending a fixed idempotent along the crystalline period ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

namespace RingData
variable (B : RingData G O)

theorem invariant_frame (M : Matrix V V B.R)
    (h : M * M = M) (ht : M.trace = (Fintype.card ι : B.R))
    (hs : ∀ g : G, (B.σ g).mapMatrix M = M) :
    ∃ F : Frame M ι, ∀ g, F.U.map (B.σ g) = F.U := by
  have hy (v w : V) : ∃ y, B.j y = M v w :=
    (B.invariant _).mp fun g ↦ congrFun (congrFun (hs g) v) w
  choose Y hY using hy
  let T : Matrix V V (∀ t, B.F t) := Y
  have he : B.j.mapMatrix T = M := funext fun v ↦ funext (hY v)
  have hp : T * T = T := by
    apply Matrix.map_injective B.injective
    change B.j.mapMatrix (T * T) = B.j.mapMatrix T
    rw [map_mul,he,h]
  have hr : T.trace = (Fintype.card ι : ∀ t, B.F t) := by
    apply B.injective
    rw [map_natCast,← ht,← he,Matrix.trace,Matrix.trace,map_sum]
    rfl
  obtain ⟨X⟩ := product_frame T hp hr
  refine ⟨⟨X.U.map B.j,X.L.map B.j,?_,?_⟩,fun g ↦ B.fixes_scalars g X.U⟩
  · rw [← Matrix.map_mul,X.ul];exact he
  rw [← Matrix.map_mul,X.lu];exact B.j.mapMatrix.map_one

end RingData

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.TransportedPeriodProjector
section


/-! # Conjugation by a crystalline basis transports a commuting projector to the constants -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

namespace RingData
variable (B : RingData G O)

variable (Y : GL V B.R)

def transported (P : Matrix V V O) := Y.inv * B.i.mapMatrix P * Y.val

theorem intertwines (P : Matrix V V O) :
    Y.val * B.transported Y P = B.i.mapMatrix P * Y.val := by
  rw [transported,← Matrix.mul_assoc,← Matrix.mul_assoc,Y.val_inv,Matrix.one_mul]

theorem invariant_transport (P : Matrix V V O) (r : G → Matrix V V O)
    (hY : ∀ g, B.i.mapMatrix (r g) * (B.σ g).mapMatrix Y.val = Y.val)
    (hc : ∀ g, r g * P = P * r g) (g : G) :
    (B.σ g).mapMatrix (B.transported Y P) = B.transported Y P := by
  have hf : (B.σ g).mapMatrix (B.i.mapMatrix P) = B.i.mapMatrix P :=
    B.fixes_coefficients g P
  have hu : Y.val * (B.σ g).mapMatrix (B.transported Y P) = Y.val * B.transported Y P := by
    calc
      _ = B.i.mapMatrix (r g) * (B.σ g).mapMatrix (Y.val * B.transported Y P) := by
        rw [map_mul,← Matrix.mul_assoc,hY]
      _ = _ := by
        rw [B.intertwines,map_mul,hf,← Matrix.mul_assoc,← map_mul,hc,map_mul,Matrix.mul_assoc,hY]
  have he := congrArg (fun A ↦ Y.inv * A) hu
  simpa only [← Matrix.mul_assoc,Y.inv_val,Matrix.one_mul] using he

end RingData

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.CrystallineSummandBasis
section


/-! # A crystalline basis on the direct summand in its original coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

namespace RingData
variable (B : RingData G O)

variable (Y : GL V B.R)

def move_frame (F : Frame P ι) : Frame (B.transported Y P) ι where
  U := Y.inv * F.U.map B.i
  L := F.L.map B.i * Y.val
  ul := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (F.U.map _),← Matrix.map_mul,F.ul,transported,
      Matrix.mul_assoc]
    rfl
  lu := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Y.val,Y.val_inv,Matrix.one_mul,← Matrix.map_mul,F.lu]
    exact B.i.mapMatrix.map_one

omit [DecidableEq V] in
theorem compare {M : Matrix V V R} (F X : Frame M ι) :
    ∃ W : GL ι R, F.U * W.val = X.U := by
  have h : (F.L * X.U) * (X.L * F.U) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc X.U,X.ul.trans F.ul.symm,Matrix.mul_assoc F.U,F.lu,
      Matrix.mul_one,F.lu]
  exact ⟨⟨_,_,h,Matrix.mul_eq_one_comm.mp h⟩,by
    change F.U * (F.L * X.U) = _
    rw [← Matrix.mul_assoc,F.ul.trans X.ul.symm,Matrix.mul_assoc,X.lu,Matrix.mul_one]⟩

theorem period_columns (F : Frame P ι) (r : G → Matrix V V O)
    (hY : ∀ g, B.i.mapMatrix (r g) * (B.σ g).mapMatrix Y.val = Y.val)
    (hc : ∀ g, r g * P = P * r g) :
    ∃ W : GL ι B.R, ∀ g, B.i.mapMatrix (r g) *
      (F.U.map B.i * W.val).map (B.σ g) = F.U.map B.i * W.val := by
  let X := B.move_frame Y F
  have hp : B.transported Y P * B.transported Y P = B.transported Y P := by
    rw [← X.ul,Matrix.mul_assoc,← Matrix.mul_assoc X.L,X.lu,Matrix.one_mul]
  have ht : (B.transported Y P).trace = (Fintype.card ι : B.R) := by
    rw [← X.ul,Matrix.trace_mul_comm,X.lu,Matrix.trace_one]
  obtain ⟨D,hD⟩ := B.invariant_frame _ hp ht (B.invariant_transport Y P r hY hc)
  obtain ⟨W,hW⟩ := compare X D
  have he : F.U.map B.i * W.val = Y.val * D.U := by
    rw [← hW]
    change _ = Y.val * (Y.inv * F.U.map B.i * W.val)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Y.val_inv,Matrix.one_mul]
  refine ⟨W,fun g ↦ ?_⟩
  rw [he,Matrix.map_mul,hD,← Matrix.mul_assoc,← RingHom.mapMatrix_apply,hY]

end RingData

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.CrystallineDirectSummands
section


/-! # Stability under a commuting integral projector in the crystalline matrix criterion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

namespace RingData
variable (B : RingData G O)

theorem on_summand {r : G → Matrix V V O} (hr : B.trivializes r)
    (F : Frame P ι) (s : G → Matrix ι ι O)
    (hc : ∀ g, r g * P = P * r g)
    (hs : ∀ g, r g * F.U = F.U * s g) :
    B.trivializes s := by
  obtain ⟨Y,hY⟩ := hr
  obtain ⟨W,hW⟩ := B.period_columns Y F r hY hc
  refine ⟨W,fun g ↦ ?_⟩
  have he := hW g
  rw [Matrix.map_mul,B.fixes_coefficients,RingHom.mapMatrix_apply,← Matrix.mul_assoc,
    ← Matrix.map_mul,hs,Matrix.map_mul,Matrix.mul_assoc] at he
  have hl : F.L.map B.i * F.U.map B.i = 1 := by
    rw [← Matrix.map_mul,F.lu]
    exact B.i.mapMatrix.map_one
  have ht := congrArg (fun Z ↦ F.L.map B.i * Z) he
  simpa only [← Matrix.mul_assoc,hl,Matrix.one_mul,RingHom.mapMatrix_apply] using ht

end RingData

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.MirrorDiagonals
section


/-! # Diagonal symmetries and coordinate reversal on the real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

def diagonals (m : ℕ) (F : Type u) [Field F] : Subgroup (Fin m → rootsOfUnity m F) where
  carrier := {x | ∏ i, x i = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ∏ i, (x i * y i) = 1
    rw [prod_mul_distrib,show ∏ i, x i = 1 from hx,show ∏ i, y i = 1 from hy,mul_one]
  inv_mem' {x} hx := by
    change ∏ i, (x i)⁻¹ = 1
    rw [prod_inv_distrib,show ∏ i, x i = 1 from hx,inv_one]

instance groupSize : Fintype (diagonals m F) := Fintype.ofFinite _

def rev (z : diagonals m F) : diagonals m F :=
  ⟨fun i ↦ z.val i.rev,by
    change (∏ i : Fin m, z.val (Fin.revPerm i)) = 1
    rw [Equiv.prod_comp Fin.revPerm z.val]
    exact z.property⟩

omit [NeZero m] in
theorem rev_rev (z : diagonals m F) : rev (rev z) = z := by
  apply Subtype.ext
  ext i
  simp [rev]

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.MirrorWeights
section


/-! # The pair of opposite characters in the real projector -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

abbrev width (m n : ℕ) := (m - n - 1) / 2

def weight (n : ℕ) : diagonals m F →* rootsOfUnity m F where
  toFun z := ∏ i : Fin m, if i.val < width m n then
    (z.val i / z.val i.rev) ^ (i.val+1) else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [Subgroup.coe_mul,Pi.mul_apply]
    split
    · rw [mul_div_mul_comm,mul_pow]
    · rw [mul_one]

omit [NeZero m] in
theorem weight_rev (z : diagonals m F) : weight n (rev z) = (weight n z)⁻¹ := by
  simp only [weight,MonoidHom.coe_mk,OneHom.coe_mk,← prod_inv_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [rev,Fin.rev_rev]
  split
  · rw [← inv_pow,inv_div]
  · rw [inv_one]

variable (hz : IsPrimitiveRoot ζ m) (hu : IsPrimitiveRoot u m)


end Mirror
end BUFM.PositiveBG

end
end


-- Positive.MirrorFixedLocus
section



/-! # A Frobenius pullback composed with an optional reversal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

def perm (b : Bool) (i : Fin m) : Fin m := if b then i else i.rev

omit [NeZero m] in
theorem perm_twice (b : Bool) (i : Fin m) : perm b (perm b i) = i := by
  cases b <;> simp [perm]

/-- Pullbacks act in the order reversal, diagonal, Frobenius.
    In particular Frobenius raises the diagonal entries to the q-th power. -/
def transformed (q : ℕ) (g : Bool × diagonals m F) (x : Fin m → F) (i : Fin m) :=
  ((g.2.val i).val.val * x (perm g.1 i)) ^ q

abbrev Lines (t : F) (q : ℕ) (g : Bool × diagonals m F) :=
  {l : Submodule F (Fin m → F) // ∃ x : Fin m → F, x ≠ 0 ∧
    (∑ i, (x i)^m) = (m:F)*t*∏ i, x i ∧ ray x = l ∧ ray (transformed q g x) = l}

def count (t : F) (q : ℕ) (g : Bool × diagonals m F) := Nat.card (Lines t q g)

variable {t : F} {g : Bool × diagonals m F}

omit [NeZero m] in
theorem scale (x : Fin m → F) (b : F) :
    transformed q g (b • x) = b^q • transformed q g x := by
  ext i
  simp [transformed,mul_pow,mul_left_comm]

omit [NeZero m] in
theorem representative [IsAlgClosed F] (hq : 1 < q)
    (l : Lines t q g) : ∃ y, ray y = l.val ∧ transformed q g y = y := by
  obtain ⟨x,_,_,hl,he⟩ := l.property
  rw [← hl] at he
  obtain ⟨a,ha⟩ := Submodule.span_singleton_eq_span_singleton.mp he.symm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a.val⁻¹ (Nat.sub_pos_of_lt hq)
  have hn : b ≠ 0 := by
    intro hb0
    rw [hb0,zero_pow (Nat.sub_pos_of_lt hq).ne'] at hb
    exact (inv_ne_zero a.ne_zero) hb.symm
  refine ⟨b • x,(Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) x).trans hl,?_⟩
  rw [scale,← ha,Units.smul_def,smul_smul]
  conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hq.le,pow_succ,hb]
  rw [mul_right_comm,inv_mul_cancel₀ a.ne_zero,one_mul]

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.FiniteMirrorLines
section


/-! # Finiteness of the twisted projective fixed locus -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

variable {t : F} {g : Bool × diagonals m F}

def factor (q : ℕ) (g : Bool × diagonals m F) (i : Fin m) : Fˣ :=
  (g.2.val i).val ^ q * (g.2.val (perm g.1 i)).val ^ (q*q)

omit [NeZero m] in
theorem twice (x : Fin m → F) (i : Fin m) (h : transformed q g x = x) :
    (factor q g i).val * (x i)^(q*q) = x i := by
  have hi := congrFun h i
  have hj := congrFun h (perm g.1 i)
  simp only [transformed,perm_twice] at hi hj
  conv at hi => lhs; lhs; rhs; rw [← hj]
  simp only [factor,Units.val_mul,Units.val_pow_eq_pow_val,pow_mul]
  simpa only [mul_pow,mul_assoc] using hi

omit [NeZero m] in
theorem finite [IsAlgClosed F] (hq : 1 < q) : Finite (Lines t q g) := by
  have h₂ : 1 < q*q := one_lt_mul_of_lt_of_le hq hq.le
  let A (i : Fin m) := insert (0:F) (Polynomial.nthRootsFinset (q*q-1) (factor q g i).inv)
  choose y hy he using (representative (t := t) (g := g) hq)
  have hm (l : Lines t q g) (i : Fin m) : y l i ∈ A i := by
    unfold A
    rw [mem_insert,Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt h₂)]
    by_cases hx : y l i = 0
    · exact .inl hx
    right
    apply mul_right_cancel₀ hx
    rw [← pow_succ,Nat.sub_add_cancel h₂.le]
    conv_rhs => rhs; rw [← twice (y l) i (he l)]
    simp only [← mul_assoc,Units.inv_val,one_mul]
  let f : Lines t q g → ∀ i, ↥(A i) := fun l i ↦ ⟨y l i,hm l i⟩
  apply Finite.of_injective f
  intro l r hl
  have he : y l = y r := funext fun i ↦ congrArg Subtype.val (congrFun hl i)
  exact Subtype.ext ((hy l).symm.trans ((congrArg ray he).trans (hy r)))

end Mirror
end BUFM.PositiveBG

end
end
