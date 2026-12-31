import CoreBatch00300
import CoreBatch00297
import CoreBatch00118
import CoreBatch00248
import CoreBatch00253
import CoreBatch00281
import CoreBatch00268
import CoreBatch00301


-- Positive.UpperLocalFrame
section



/-! # The full and integral upper unipotent groups in each split frame -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

open Control Control.Rectangle Finset
namespace UpperPoints
variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {A B : Matrix ι ι F} {i j : ι}

def group (O : Subring F) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Subgroup (Matrix ι ι F)ˣ where
  carrier := {A | Upper O A.val}
  one_mem' := identity
  mul_mem' {_ _} := Upper.product
  inv_mem' {A} h := Upper.inverse h A.val_inv

theorem small : TriangularLevel O (group O ι) (group O ι) where
  upper _ := Iff.rfl
  le := le_rfl
  entries _ ha := ha.1
  pivots _ ha i := by
    rw [ha.2.2 i,inv_one]
    exact ⟨one_ne_zero,O.one_mem⟩

theorem large : FullUpper (group (⊤ : Subring F) ι) :=
  fun _ ↦ ⟨fun h ↦ h.2,fun h ↦ ⟨fun _ _ ↦ trivial,h⟩⟩

open PlaceRing
def frame {P : Panel.Place.{u}} {n : ℕ} (h : Local.Factors P)
    (e : ι ≃o Fin n) (u : P.Oˣ) : Panel.Frame P ι n where
  e := e
  N := group P.O ι
  H := group ⊤ ι
  small := small
  large := large
  clear := Local.clear h
  unit := u

def atPrime {K : Type u} [Field K] [NumberField K] (v : Place K)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (u : (panel v).Oˣ) :
    Panel.Frame (panel v) ι (Fintype.card ι) :=
  frame (panel_factors v) (Fintype.orderIsoFinOfCardEq ι rfl).symm u

end UpperPoints
end BUFM.PositiveBG

end
end


-- Positive.IntegralGrid
section



/-! # A strictly positive ordinary translation on a finite product of local groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

open Control Control.Rectangle Finset
namespace UpperPoints
variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {A B : Matrix ι ι F} {i j : ι}

open Control.Adeles Jacquet
variable {P : Panel.Place.{u}} {n : ℕ} (D : Panel.Frame P ι n)

def strict : Strict P.O P.π (regularElement D.t n) where
  form := ⟨fun i ↦ P.π^(n-(D.e i).val),fun i ↦ pow_ne_zero _ P.nonzero,
    D.shape.diagonal n le_rfl⟩
  r i := n - (D.e i).val
  mem := P.integral
  nz := P.nonzero
  read _ := rfl
  gap i j h := by
    have h' : (D.e i).val < (D.e j).val := D.e.strictMono h
    omega

def column (l : ℕ) : Column P.π (D.t l) where
  form := D.d l
  c i := if (D.e i).val < l then 1 else 0
  bound _ := by split <;> decide
  decrease i j h := by
    have h' : (D.e i).val < (D.e j).val := D.e.strictMono h
    split <;> split <;> omega
  read i := by
    change (if (D.e i).val < l then P.π else 1) = P.π ^ _
    split <;> simp

variable {V : Type u} {L : V → Panel.Place.{u}}
    (B : ∀ v, Panel.Frame (L v) ι n)

def grid : Grid where
  V := V
  ι := ι
  F v := (L v).F
  O v := (L v).O
  π v := (L v).π
  N v := (B v).N
  s v := regularElement (B v).t n
  regular v := strict (B v)
  positive v i := Nat.sub_pos_of_lt ((B v).e i).isLt

def single [DecidableEq V] (v : V) (l : ℕ) : (grid B).GroupAt :=
  fun w : V ↦ (B w).t (if w = v then l else 0)

theorem single_column [DecidableEq V] (v : V) (l : ℕ) (w : V) :
    Nonempty (Column ((grid B).π w) (single B v l w)) :=
  ⟨column (B w) _⟩

open PlaceRing
def overPlaces {K : Type u} [Field K] [NumberField K] (f : V → BUFM.Place K)
    (ι : Type u) [Fintype ι] [LinearOrder ι] : Grid :=
  grid fun v ↦ atPrime (f v) ι 1

end UpperPoints
end BUFM.PositiveBG

end
end


-- Positive.SpecifiedDiagonal
section


/-! # Upper triangular matrices with prescribed diagonal subgroups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

def Allowed (T : ι → Subgroup Rˣ) (A : Matrix ι ι R) : Prop :=
  A.BlockTriangular id ∧ ∀ i, ∃ u ∈ T i, A i i = u.val

theorem diagonal_product (ha : A.BlockTriangular id) (hb : B.BlockTriangular id) (i : ι) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (mem_univ _)]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with h|h
  · rw [ha h,zero_mul]
  rw [hb h,mul_zero]

theorem Allowed.product (ha : Allowed T A) (hb : Allowed T B) : Allowed T (A * B) := by
  refine ⟨ha.1.mul hb.1,fun i ↦ ?_⟩
  obtain ⟨u,hu,he⟩ := ha.2 i
  obtain ⟨v,hv,hf⟩ := hb.2 i
  exact ⟨u*v,(T i).mul_mem hu hv,by rw [diagonal_product ha.1 hb.1,he,hf]; rfl⟩

theorem Allowed.inverse (ha : Allowed T A) (he : A * B = 1) : Allowed T B := by
  letI := (Matrix.isUnit_of_right_inverse he).invertible
  have hb : B.BlockTriangular id := by
    rw [← Matrix.inv_eq_right_inv he]
    exact Matrix.blockTriangular_inv_of_blockTriangular ha.1
  refine ⟨hb,fun i ↦ ?_⟩
  obtain ⟨u,hu,he'⟩ := ha.2 i
  refine ⟨u⁻¹,(T i).inv_mem hu,u.isUnit.mul_right_inj.mp ?_⟩
  rw [Units.mul_inv,← he',← diagonal_product ha.1 hb,he,Matrix.one_apply_eq]

def subgroup (T : ι → Subgroup Rˣ) : Subgroup (Matrix ι ι R)ˣ where
  carrier := {a | Allowed T a.val}
  one_mem' := ⟨Matrix.blockTriangular_one,fun i ↦ ⟨1,(T i).one_mem,Matrix.one_apply_eq i⟩⟩
  mul_mem' {_ _} := Allowed.product
  inv_mem' {a} h := Allowed.inverse h a.val_inv

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.DiagonalCongruence
section


/-! # Congruence of the diagonal modulo a uniformizer power -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

def powerIdeal (P : Panel.Place.{u}) (b : ℕ) : Ideal P.O :=
  Ideal.span {((⟨P.π,P.integral⟩ : P.O)^b)}

abbrev modπ (P : Panel.Place.{u}) (b : ℕ) := Ideal.Quotient.mk (powerIdeal P b)

theorem in_power (x : P.O) :
    modπ P b x = 0 ↔ TriangularLevel.congruent P.O P.π b x.val := by
  rw [Ideal.Quotient.eq_zero_iff_mem,powerIdeal,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.prop,by rw [Subring.coe_mul,Subring.coe_pow]⟩
  rintro ⟨y,hy,h⟩
  exact ⟨⟨y,hy⟩,Subtype.ext (by rw [Subring.coe_mul,Subring.coe_pow]; exact h)⟩

theorem first_zero (hb : 0 < b) {x : P.O} (hx : modπ P b x = 0) : P.red x = 0 := by
  apply (P.kernel _).mpr
  obtain ⟨y,hy,he⟩ := (in_power _).mp hx
  refine ⟨⟨P.π^(b-1) * y,P.O.mul_mem (P.O.pow_mem P.integral _) hy⟩,?_⟩
  change x.val = P.π * (P.π^(b-1) * y)
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hb,he]

def first (P : Panel.Place.{u}) {b : ℕ} (hb : 0 < b) : P.O ⧸ powerIdeal P b →+* P.K :=
  Ideal.Quotient.lift _ P.red fun _ hx ↦ first_zero hb
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

def diagonals (P : Panel.Place.{u}) (b : ℕ) (T : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ)
    (i : ι) : Set P.F :=
  {x | ∃ y : P.O, y.val = x ∧ ∃ u ∈ T i, modπ P b y = u.val}

omit [Fintype ι] [LinearOrder ι] in
theorem diagonal_unit (hb : 0 < b) {T : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}
    {i : ι} {x : P.F} (hx : x ∈ diagonals P b T i) : x ≠ 0 ∧ x⁻¹ ∈ P.O := by
  obtain ⟨y,rfl,u,_,he⟩ := hx
  have h : P.red y ≠ 0 := by
    change first P hb (modπ P b y) ≠ 0
    rw [he]
    exact (u.isUnit.map _).ne_zero
  obtain ⟨v,rfl⟩ := P.unit y h
  let hv := Units.map P.O.subtype.toMonoidHom v
  exact ⟨hv.ne_zero,by change (hv.val)⁻¹ ∈ _;rw [← Units.val_inv_eq_inv_val];exact (v⁻¹).val.prop⟩

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.TriangularTest
section


/-! # Testing ordinary levels on an integral matrix -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}

theorem test (he : P.O.subtype.mapMatrix C = g.val) :
    Allowed S ((modπ P b).mapMatrix C) ↔
      TriangularLevel.shape P.O P.π b (diagonals P b S) g := by
  have eh (i j : ι) : g.val i j = (C i j).val := congrArg (fun a ↦ a i j) he.symm
  constructor
  · intro h
    refine ⟨fun i j ↦ (eh i j).symm ▸ (C i j).prop,?_,?_⟩
    · intro i j h'
      rw [eh]
      exact (in_power _).mp (h.1 h')
    exact fun i ↦ ⟨C i i,(eh i i).symm,h.2 i⟩
  intro h
  constructor
  · intro i j hij
    apply (in_power _).mpr
    rw [← eh]
    exact h.2.1 _ _ hij
  intro i
  obtain ⟨y,hy,hu⟩ := h.2.2 i
  have ht : y = C i i := Subtype.ext (hy.trans (eh i i))
  subst y
  exact hu

theorem invertible (hb : 0 < b) (h : Allowed S ((modπ P b).mapMatrix C)) :
    IsUnit C := by
  apply Panel.Place.invertible
  have ht : (P.red.mapMatrix C).BlockTriangular id :=
    fun _ _ he ↦ first_zero hb (h.1 he)
  apply (Panel.Place.diag_nonzero ht).mpr
  intro i
  obtain ⟨u,_,hu⟩ := h.2 i
  change modπ P b (C i i) = u.val at hu
  change first P hb (modπ P b (C i i)) ≠ 0
  rw [hu]
  exact (u.isUnit.map _).ne_zero

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.MatrixOrdinaryLevel
section


/-! # Ordinary subgroups at every finite depth -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}

def matrixLevel (P : Panel.Place.{u}) (b : ℕ) (S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ) :
    Subgroup (Matrix ι ι P.F)ˣ :=
  ((subgroup S).comap (Units.map (modπ P b).mapMatrix.toMonoidHom)).map P.embedGL

theorem level_iff (hb : 0 < b) :
    g ∈ matrixLevel P b S ↔ TriangularLevel.shape P.O P.π b (diagonals P b S) g := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (test (C := x.val) rfl).mp hx
  intro h
  let C : Matrix ι ι P.O := Matrix.of fun i j ↦ ⟨g.val i j,h.1 i j⟩
  have hc : P.O.subtype.mapMatrix C = g.val := rfl
  have ha := (test hc).mpr h
  exact ⟨(invertible hb ha).unit,ha,Units.ext hc⟩

theorem ordinary (hb : 0 < b) :
    OrdinaryShape P.O (UpperPoints.group P.O ι) (matrixLevel P b S) P.π b (diagonals P b S) :=
  ⟨fun _ ↦ Iff.rfl,fun _ ↦ level_iff hb,fun _ _ h ↦ diagonal_unit hb h⟩

theorem below : matrixLevel P b S ≤ P.hyp ι :=
  fun _ ⟨x,_,hx⟩ ↦ ⟨x,hx⟩

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.DiagonalAtDepth
section


/-! # The unit restrictions determined by a finite character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}

variable {D : Type u} [CommGroup D]

def full (P : Panel.Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] (b : ℕ) :=
  matrixLevel P b (fun _ : ι ↦ ⊤)

def unitRange (P : Panel.Place.{u}) := {x : P.F | ∃ u : P.Oˣ, u.val.val = x}

omit [Fintype ι] [LinearOrder ι] in
theorem full_diagonal (hb : 0 < b) (i : ι) :
    diagonals P b (fun _ : ι ↦ ⊤) i = unitRange P := by
  ext x
  constructor
  · rintro ⟨y,rfl,u,_,he⟩
    have hy : P.red y ≠ 0 := by
      change first P hb (modπ P b y) ≠ 0
      rw [he]
      exact (u.isUnit.map _).ne_zero
    exact ⟨(P.unit y hy).unit,rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨u.val,rfl,Units.map (modπ P b).toMonoidHom u,Subgroup.mem_top _,rfl⟩

theorem full_shape (hb : 0 < b) :
    OrdinaryShape P.O (UpperPoints.group P.O ι) (full P ι b) P.π b (fun _ ↦ unitRange P) := by
  rw [← funext (full_diagonal (P:=P) (ι:=ι) hb)]
  exact ordinary hb

structure FiniteAxis (P : Panel.Place.{u}) (b : ℕ) (D : Type u) [CommGroup D] where
  f : P.Oˣ →* D
  same : ∀ u v : P.Oˣ, modπ P b u.val = modπ P b v.val → f u = f v

namespace FiniteAxis
variable (d : FiniteAxis P b D)

def image : Subgroup (P.O ⧸ powerIdeal P b)ˣ :=
  d.f.ker.map (Units.map (modπ P b).toMonoidHom)

theorem image_iff (u : P.Oˣ) :
    Units.map (modπ P b).toMonoidHom u ∈ d.image ↔ d.f u = 1 := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (d.same v u (congrArg Units.val he)).symm.trans (MonoidHom.mem_ker.mp hv)
  exact fun h ↦ ⟨u,h,rfl⟩

end FiniteAxis

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryDiagonalEntries
section


/-! # Multiplication of integral diagonal entries modulo the level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}

variable {D : Type u} [CommGroup D]

variable {x y : full P ι b} {d : ι → FiniteAxis P b D}

def matrix : full P ι b →* Matrix ι ι P.O where
  toFun x := Matrix.of fun i j ↦ ⟨x.val.val i j,Panel.Place.hyp_entry (below x.prop) i j⟩
  map_one' := by
    apply Matrix.map_injective (f:=P.O.subtype) Subtype.val_injective
    exact (map_one P.O.subtype.mapMatrix).symm
  map_mul' x y := by
    apply Matrix.map_injective (f:=P.O.subtype) Subtype.val_injective
    let a (t : full P ι b) : Matrix ι ι P.O := Matrix.of fun i j ↦
      ⟨t.val.val i j,Panel.Place.hyp_entry (below t.prop) i j⟩
    exact (map_mul P.O.subtype.mapMatrix (a x) (a y)).symm

theorem read_entry (x : full P ι b) (i j : ι) : (matrix x i j).val = x.val.val i j := rfl

theorem upper (hb : 0 < b) (x : full P ι b) :
    ((modπ P b).mapMatrix (matrix x)).BlockTriangular id :=
  ((test (C:=matrix x) (g:=x.val) rfl).mpr ((level_iff hb).mp x.prop)).1

theorem diag_mul (hb : 0 < b) (i : ι) :
    modπ P b (matrix (x*y) i i) = modπ P b (matrix x i i) * modπ P b (matrix y i i) := by
  change (modπ P b).mapMatrix (matrix (x*y)) i i = _
  rw [map_mul,map_mul,diagonal_product (upper hb x) (upper hb y)]
  rfl

theorem is_unit (hb : 0 < b) (x : full P ι b) (i : ι) : IsUnit (matrix x i i) := by
  obtain ⟨u,hu⟩ := (((full_shape hb).level _).mp x.prop).2.2 i
  exact ⟨u,Subtype.ext hu⟩

def unit (hb : 0 < b) (x : full P ι b) (i : ι) := (is_unit hb x i).unit

def atEntry (d : FiniteAxis P b D) (hb : 0 < b) (i : ι) : full P ι b →* D where
  toFun x := d.f (unit hb x i)
  map_one' := by
    have hu : unit (P:=P) hb 1 i = 1 := Units.ext (Subtype.ext (Matrix.one_apply_eq i))
    rw [hu,map_one]
  map_mul' x y := (d.same _ _ (show modπ P b (unit hb (x*y) i).val =
      modπ P b ((unit hb x i * unit hb y i).val) from by
        rw [Units.val_mul,map_mul]
        exact diag_mul hb i)).trans (map_mul _ _ _)

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryLevelKernel
section


/-! # The exact subgroup retained by the diagonal quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}

variable {D : Type u} [CommGroup D]

variable {x y : full P ι b} {d : ι → FiniteAxis P b D}

def retained (d : ι → FiniteAxis P b D) := matrixLevel P b (fun i ↦ (d i).image)

theorem retained_le : retained d ≤ full P ι b := by
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨v,?_,rfl⟩
  change Allowed (fun _ : ι ↦ ⊤) ((modπ P b).mapMatrix v.val)
  refine ⟨hv.1,fun i ↦ ?_⟩
  obtain ⟨u,_,hu⟩ := hv.2 i
  exact ⟨u,Subgroup.mem_top _,hu⟩

theorem retained_iff (hb : 0 < b) (x : full P ι b) :
    x.val ∈ retained d ↔ ∀ i, atEntry (d i) hb i x = 1 := by
  rw [retained,level_iff hb,← test (C:=matrix x) (g:=x.val) rfl]
  constructor
  · intro hx i
    obtain ⟨u,hu,he⟩ := hx.2 i
    apply ((d i).image_iff (unit hb x i)).mp
    rwa [show Units.map (modπ P b).toMonoidHom (unit hb x i) = u from Units.ext he]
  intro hx
  refine ⟨upper hb x,fun i ↦ ?_⟩
  exact ⟨_,((d i).image_iff (unit hb x i)).mpr (hx i),rfl⟩

def diamond (d : ι → FiniteAxis P b D) (hb : 0 < b) : full P ι b →* D :=
  ∏ i, atEntry (d i) hb i

theorem diamond_value (d : ι → FiniteAxis P b D) (hb : 0 < b) (x : full P ι b) :
    diamond d hb x = ∏ i, (d i).f (unit hb x i) := by
  rw [diamond,MonoidHom.finset_prod_apply]
  rfl

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.UnitRepresentatives
section


/-! # Diagonal representatives inside every full ordinary level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}

variable {D : Type u} [CommGroup D]

variable {x y : full P ι b} {d : ι → FiniteAxis P b D}

variable (u : ι → P.Oˣ)

theorem torus_mem (hb : 0 < b) : P.torus u ∈ full P ι b := by
  apply ((full_shape hb).level _).mpr
  refine ⟨fun i j ↦ ?_,fun i j hij ↦ ?_,fun i ↦ ⟨u i,(P.torus_at _ _).symm⟩⟩
  · by_cases h : i = j
    · subst j; rw [P.torus_at];exact (u i).val.prop
    rw [show (P.torus u).val i j = 0 from diagonal_apply_ne _ h]
    exact P.O.zero_mem
  exact ⟨0,P.O.zero_mem,by rw [mul_zero];exact diagonal_apply_ne _ hij.ne'⟩

def torus (hb : 0 < b) : full P ι b := ⟨_,torus_mem u hb⟩

theorem read_torus (hb : 0 < b) (i : ι) : unit hb (torus u hb) i = u i :=
  Units.ext (Subtype.ext (P.torus_at _ _))

theorem inverse_form :
    ∃ d : DiagonalForm (P.torus u)⁻¹, ∀ i, d.d i ∈ P.O ∧ (d.d i)⁻¹ ∈ P.O := by
  let w (i : ι) := Units.map P.O.subtype.toMonoidHom (u i)⁻¹
  refine ⟨⟨fun i ↦ (w i).val,fun i ↦ (w i).ne_zero,rfl⟩,?_⟩
  intro i
  refine ⟨((u i)⁻¹).val.prop,?_⟩
  change ((w i).val)⁻¹ ∈ P.O
  rw [← Units.val_inv_eq_inv_val]
  exact (u i).val.prop

theorem unit_scalar_iff (hb : 0 < b) :
    P.torus u ∈ retained d ↔ ∀ i, (d i).f (u i) = 1 := by
  change (torus u hb).val ∈ retained d ↔ _
  rw [retained_iff (d:=d) hb (torus u hb)]
  apply forall_congr'
  intro i
  change (d i).f (unit hb (torus u hb) i) = 1 ↔ _
  rw [read_torus]

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.PrincipalLevels
section



/-! # A principal congruence subgroup inside the ordinary and Iwahori levels -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {P : Panel.Place.{u}} {b : ℕ}

variable {C : Matrix ι ι P.O} {g : (Matrix ι ι P.F)ˣ}
    {S : ι → Subgroup (P.O ⧸ powerIdeal P b)ˣ}


def Principal (P : Panel.Place.{u}) (b : ℕ) (g : (Matrix ι ι P.F)ˣ) : Prop :=
  ∃ x : (Matrix ι ι P.O)ˣ, P.embedGL x = g ∧ (modπ P b).mapMatrix x.val = 1

theorem Principal.matrix (h : Principal P b g) : g ∈ matrixLevel P b S := by
  obtain ⟨x,rfl,hx⟩ := h
  refine ⟨x,?_,rfl⟩
  change Units.map (modπ P b).mapMatrix.toMonoidHom x ∈ subgroup S
  rw [show Units.map (modπ P b).mapMatrix.toMonoidHom x = 1 from Units.ext hx]
  exact (subgroup S).one_mem

theorem Principal.hyp (h : Principal P b g) : g ∈ P.hyp ι := by
  obtain ⟨x,rfl,_⟩ := h
  exact ⟨x,rfl⟩

theorem Principal.trivial {u : P.hyp ι} (h : Principal P b u.val) (hb : 0 < b) :
    P.reduction u = 1 := by
  obtain ⟨x,hx,ht⟩ := h
  have hz : P.red.mapMatrix x.val = 1 :=
    (congrArg (first P hb).mapMatrix ht).trans (map_one _)
  apply Units.ext
  refine Eq.trans ?_ hz
  ext i j
  exact Panel.Place.reduction_entry u i j (x.val i j) (by rw [← hx];rfl)

theorem Principal.iwahori (h : Principal P 1 g) : P.ordinary g := by
  have hx : P.reduction ⟨g,h.hyp⟩ = 1 := h.trivial Nat.one_pos
  apply (Panel.Place.reduction_criterion ⟨g,h.hyp⟩).mpr
  rw [hx]
  exact Matrix.blockTriangular_one

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.IntegralGridLevels
section




/-! # Full and retained ordinary subgroups on the Cartesian product -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {V : Type u} {L : V → Panel.Place.{u}} {n : ℕ} (B₀ : ∀ v, Panel.Frame (L v) ι n)
    {t : V → ℕ} {D : Type u} [CommGroup D]
open UpperPoints

def coarse (ht : ∀ v, 0 < t v) : (grid B₀).Shape where
  K v := full (L v) ι (t v)
  b := t
  D v _ := unitRange (L v)
  atPlace v := ⟨(B₀ v).small.upper,(full_shape (ht v)).level,(full_shape (ht v)).diagonal⟩

def fine (ht : ∀ v, 0 < t v) (d : ∀ v, ι → FiniteAxis (L v) (t v) D) :
    (grid B₀).Shape where
  K v := retained (d v)
  b := t
  D v := diagonals (L v) _ (fun i ↦ (d v i).image)
  atPlace v := ⟨(B₀ v).small.upper,(ordinary (ht v)).level,(ordinary (ht v)).diagonal⟩

theorem deeper {s : V → ℕ} (hs : ∀ v, 0 < s v) (ht : ∀ v, 0 < t v)
    (hle : ∀ v, s v ≤ t v) :
    Grid.Deeper (coarse B₀ hs) (coarse B₀ ht) := ⟨rfl,hle⟩

variable {B₀}
def component (B₀ : ∀ v, Panel.Frame (L v) ι n) (ht : ∀ v, 0 < t v) (v : V) :
    allFactors (coarse B₀ ht).K →* full (L v) ι (t v) where
  toFun x := ⟨x.val v,x.prop v (Set.mem_univ _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype V]

def total (B₀ : ∀ v, Panel.Frame (L v) ι n) (ht : ∀ v, 0 < t v)
    (d : ∀ v, ι → FiniteAxis (L v) (t v) D) : allFactors (coarse B₀ ht).K →* D :=
  ∏ v, (diamond (d v) (ht v)).comp (component B₀ ht v)

theorem total_value {ht : ∀ v, 0 < t v} (d : ∀ v, ι → FiniteAxis (L v) (t v) D)
    (x : allFactors (coarse B₀ ht).K) :
    total B₀ ht d x = ∏ v, ∏ i, (d v i).f (unit (ht v) (component B₀ ht v x) i) := by
  simp only [total,MonoidHom.finset_prod_apply,MonoidHom.comp_apply,diamond_value]

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.PrincipalNeighborhoods
section




/-! # The first principal congruence subgroup kills every residual diagonal character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

open Filter Topology Common Panel
variable {V : Type u} [Fintype V] {L : V → Panel.Place.{u}} {J : Type u}
    {Q Z : Type u} [CommRing Z] {p j : ℕ}
    {P : Iwahori.Alcove.Parameters V Z p j} {A : Type u} {T₀ : CompactPoints A}
    [MulAction (Panel.ProductGroup L ι) A] {e : T₀.Part (Panel.ProductGroup L ι)}
    {g : Panel.ProductGroup L ι}

omit [Fintype V] in
theorem principal_iw (hg : ∀ k, Principal (L k) 1 (g k)) : g ∈ iw L ι :=
  (iw_entry _).mpr (fun k ↦ (hg k).iwahori)

omit [Fintype V] in
theorem principal_kills (C : Characters P L) {u : iw L ι}
    (hu : ∀ k, Principal (L k) 1 (u.val k)) : Panel.retained C.δ ι u = 1 := by
  funext a
  have he : residueMat L ι a.1 u = 1 := (hu _).trivial Nat.one_pos
  have hd : diagonalUnit L a.1 a.2 u = 1 := by
    apply Units.ext
    change (residueMat L ι a.1 u).val a.2 a.2 = 1
    rw [he,Units.val_one,Matrix.one_apply_eq]
  change C.δ a.1 (diagonalUnit L a.1 a.2 u) = 1
  rw [hd,map_one]

def PrincipalNeighborhoods (e : T₀.Part (Panel.ProductGroup L ι)) :=
  ∀ v n, ∀ᶠ g in 𝓝 (1 : T₀.H), Principal (L v) n (e.proj g v)

theorem PrincipalNeighborhoods.openAt (h : PrincipalNeighborhoods e) (n : V → ℕ)
    (U : Subgroup (Panel.ProductGroup L ι))
    (hu : ∀ g, (∀ v, Principal (L v) (n v) (g v)) → g ∈ U) :
    e.OpenAt U := by
  apply (U.comap e.proj).isOpen_of_mem_nhds (g:=1)
  filter_upwards [eventually_all.mpr (fun v ↦ h v (n v))] with x hx
  exact hu _ hx

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.OpenMatrixLevels
section



/-! # Openness of the varying levels from the local congruence topology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

open Filter Topology Common Panel
variable {V : Type u} [Fintype V] {L : V → Panel.Place.{u}} {J : Type u}
    {Q Z : Type u} [CommRing Z] {p j : ℕ}
    {P : Iwahori.Alcove.Parameters V Z p j} {A : Type u} {T₀ : CompactPoints A}
    [MulAction (Panel.ProductGroup L ι) A] {e : T₀.Part (Panel.ProductGroup L ι)}
    {g : Panel.ProductGroup L ι}

namespace PrincipalNeighborhoods
variable (h : PrincipalNeighborhoods e)
include h

theorem open_iw : e.OpenAt (iw L ι) :=
  h.openAt (fun _ ↦ 1) _ (fun _ hg ↦ principal_iw hg)

theorem open_kernel (C : Characters P L) :
    e.OpenAt (kernelGroup (Panel.retained C.δ ι)) := by
  apply h.openAt (fun _ ↦ 1)
  intro g hg
  exact kernel_mem (χ:=Panel.retained C.δ ι) ⟨g,principal_iw hg⟩ (principal_kills C hg)

theorem open_old (C : Characters P L) :
    e.OpenAt (kernelGroup (C.levels ι).oldMap) := by
  apply h.openAt (fun _ ↦ 1)
  intro g hg
  let x : iw L ι := ⟨g,principal_iw hg⟩
  have he : (C.levels ι).χ x = 1 := principal_kills C hg
  have hm : (C.levels ι).oldMap x = 1 := by
    rw [Levels.oldMap,MonoidHom.comp_apply,he,map_one]
  exact kernel_mem x hm

theorem open_full (t : V → ℕ) :
    e.OpenAt (allFactors fun v ↦ full (L v) ι (t v)) :=
  h.openAt t _ (fun _ hg v _ ↦ (hg v).matrix)

theorem open_fine {D : Type u} [CommGroup D] {t : V → ℕ}
    (d : ∀ v, ι → FiniteAxis (L v) (t v) D) :
    e.OpenAt (allFactors fun v ↦ OrdinaryGroup.retained (d v)) :=
  h.openAt t _ (fun _ hg v _ ↦ (hg v).matrix)

end PrincipalNeighborhoods

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.EntryTopology
section


/-! # Entrywise convergence and the principal congruence topology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

open Filter Topology Common Panel
variable {V : Type u} [Fintype V] {L : V → Panel.Place.{u}} {J : Type u}
    {Q Z : Type u} [CommRing Z] {p j : ℕ}
    {P : Iwahori.Alcove.Parameters V Z p j} {A : Type u} {T₀ : CompactPoints A}
    [MulAction (Panel.ProductGroup L ι) A] {e : T₀.Part (Panel.ProductGroup L ι)}
    {g : Panel.ProductGroup L ι}

theorem close_to_identity {P : Panel.Place.{u}} {b : ℕ} {x : (Matrix ι ι P.F)ˣ}
    (h : ∀ i j, ∃ y : P.O, x.val i j - (1 : Matrix ι ι P.F) i j = P.π ^ (b+1) * y.val) :
    Principal P b x := by
  choose z hz using h
  let π : P.O := ⟨P.π,P.integral⟩
  let m : Matrix ι ι P.O := Matrix.of fun i j ↦
    (1 : Matrix ι ι P.O) i j + π^(b+1) * z i j
  have he : P.O.subtype.mapMatrix m = x.val := by
    ext i j
    have ho : ((1 : Matrix ι ι P.O) i j).val = (1 : Matrix ι ι P.F) i j :=
      congrFun (congrFun (map_one P.O.subtype.mapMatrix) i) j
    change ((1 : Matrix ι ι P.O) i j + π^(b+1) * z i j).val = _
    rw [Subring.coe_add,Subring.coe_mul,Subring.coe_pow,ho]
    exact (sub_eq_iff_eq_add'.mp (hz i j)).symm
  have hd (n) (hn : n ≤ b+1) : (modπ P n).mapMatrix m = 1 := by
    refine Eq.trans ?_ (map_one (modπ P n).mapMatrix)
    ext i j
    apply Ideal.Quotient.eq.mpr
    change ((1 : Matrix ι ι P.O) i j + π^(b+1) * z i j) - _ ∈ _
    rw [add_sub_cancel_left,powerIdeal,Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _
  have ha : Allowed (fun _ : ι ↦ ⊤) ((modπ P (b+1)).mapMatrix m) := by
    rw [hd _ le_rfl]
    exact ⟨Matrix.blockTriangular_one,fun i ↦ ⟨1,Subgroup.mem_top _,Matrix.one_apply_eq _⟩⟩
  exact ⟨(invertible (Nat.succ_pos _) ha).unit,Units.ext he,hd _ (Nat.le_succ _)⟩

def EntryTopology (e : T₀.Part (Panel.ProductGroup L ι)) :=
  ∀ (v : V) (i j : ι) (n : ℕ), ∀ᶠ x in 𝓝 (1 : T₀.H), ∃ y : (L v).O,
    (e.proj x v).val i j - (1 : Matrix ι ι (L v).F) i j = (L v).π ^ n * y.val

omit [Fintype V] in
theorem EntryTopology.principal (h : EntryTopology e) : PrincipalNeighborhoods e := by
  intro v n
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr
    (fun j ↦ h v i j (n+1)))] with x hx
  exact close_to_identity hx

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.IwahoriDepthOne
section



/-! # Comparison of the two descriptions of an Iwahori subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

open OrdinaryGroup Iwahori.Alcove

theorem depth_one (g : GL ι P.F) : g ∈ full P ι 1 ↔ P.ordinary g := by
  rw [full,level_iff (by decide : 0 < 1)]
  constructor
  · rintro ⟨hg,hl,hd⟩
    refine ⟨fun i ↦ ?_,fun i j ↦ ?_⟩
    · have hi := hd i
      rw [full_diagonal (by decide : 0 < 1)] at hi
      obtain ⟨u,hu⟩ := hi
      exact ⟨u,hu.symm⟩
    rw [depth]
    split
    · rename_i h
      obtain ⟨y,hy,he⟩ := hl i j h
      exact ⟨⟨y,hy⟩,by rw [zpow_one]; simpa using he⟩
    exact (P.layer_plain _).mpr (hg i j)
  rintro ⟨hd,hg⟩
  refine ⟨fun i j ↦ (P.layer_plain _).mp (Panel.Place.layer_mono ?_ (hg i j)),
    fun i j h ↦ ?_,fun i ↦ ?_⟩
  · simp [depth]
    split <;> decide
  · have hh := hg i j
    rw [depth,if_pos h] at hh
    obtain ⟨y,he⟩ := hh
    exact ⟨y.val,y.prop,by rw [pow_one]; simpa using he⟩
  rw [full_diagonal (by decide : 0 < 1)]
  obtain ⟨u,hu⟩ := hd i
  exact ⟨u,hu.symm⟩

theorem iw_prod {V : Type u} (L : V → Panel.Place.{u}) :
    Panel.iw L ι = Subgroup.pi Set.univ (fun v ↦ full (L v) ι 1) := by
  ext g
  rw [Panel.iw_entry,Subgroup.mem_pi]
  simp only [Set.mem_univ,true_implies,depth_one]

end PlaceRing
end BUFM.PositiveBG

end
end
