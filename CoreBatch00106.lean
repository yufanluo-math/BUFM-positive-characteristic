import BUFM.GradedCharacters
import BUFM.UnitDirections
import BUFM.FlagEquations
import BUFM.LocalHecke
import Positive.FractionJets
import Positive.JetPolynomials
import BUFM.DiscriminantChange
import Positive.RawFromSpectrum
import Positive.VisibleOrdinary
import BUFM.DworkNumbers
import BUFM.AuxiliaryRoots
import BUFM.OrderFlags
import BUFM.GradedChart
import BUFM.PolarBlock
import BUFM.DworkRoots


-- BUFM.TorsionGrading
section


/-! # The lift of the Demushkin torsion generator has trivial diagonal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Ordinary
open Matrix Pattern
universe u
variable {p a : ℕ} {G I D E F ι : Type u} [Group G] [TopologicalSpace G]
    [Group I] [CommGroup D] [CommGroup E] [Field F] [Fintype ι] [DecidableEq ι]
    {σ : I →* G} {x : G}

variable {J : Type u} [Group J] {q : G →* J} {y : G}

variable {r : G →* Matrix ι ι F} {P : GL ι F} {o : Index ι}


variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [CompactSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G]

theorem diagonal_torsion (h : ∀ x, On (upper (rankOf o)) (transported r P x))
    (hr : ∀ i j, Continuous fun x ↦ r x i j)
    (hp : FiniteThrough p q) (he : q.ker ≤ r.ker) (A : Reciprocity p σ D E)
    (hd : ∀ d : D, ∀ i, transported r P (σ (A.root d)) i i = 1)
    (hx : TorsionClass p a x) (i : ι) : transported r P x i i = 1 := by
  let f := (graded h i).toHomUnits
  have hc : IsClosed (f.ker : Set G) := by
    have hset : (f.ker : Set G) = (graded h i) ⁻¹' {1} :=
      Set.ext fun g ↦ ⟨fun e ↦ congrArg Units.val (MonoidHom.mem_ker.mp e),fun e ↦ Units.ext e⟩
    rw [hset]
    exact isClosed_singleton.preimage (graded_cont h hr i)
  have he := EquivalentAt.character (A.root_lift hx) hp f hc (he.trans (graded_ker h i))
  exact (congrArg Units.val he).trans (hd _ _)

theorem gen_at [Fact p.Prime] (Z : AtP p G) (hq : Z.q ∣ p^a)
    (h : ∀ x, On (upper (rankOf o)) (transported r P x))
    (hr : ∀ i j, Continuous fun x ↦ r x i j)
    (hp : FiniteThrough p q) (he : q.ker ≤ r.ker) (A : Reciprocity p σ D E)
    (hd : ∀ d : D, ∀ i, transported r P (σ (A.root d)) i i = 1)
    (i : ι) : transported r P Z.gen i i = 1 :=
  diagonal_torsion h hr hp he A hd (AtP.gen_torsion hq) i

end BUFM.Ordinary

end
end


-- BUFM.LocalWeights
section



/-! # Evaluation at the torsion generator and the chosen local units -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Ordinary
open Matrix Pattern
universe u
variable {p a : ℕ} {G I D E F ι : Type u} [Group G] [TopologicalSpace G]
    [Group I] [CommGroup D] [CommGroup E] [Field F] [Fintype ι] [DecidableEq ι]
    {σ : I →* G} {x : G}

variable {J : Type u} [Group J] {q : G →* J} {y : G}

variable {r : G →* Matrix ι ι F} {P : GL ι F} {o : Index ι}



variable [Fact p.Prime] {Z : AtP p G} {d : Z.UnitGroup} {ω : Fin (Fintype.card ι) → Fin Z.D → F}

def AtP.OrderedOn (d : Z.UnitGroup) (o : Index ι) (r : G →* Matrix ι ι F)
    (ω : Fin (Fintype.card ι) → Fin Z.D → F) :=
  ∃ P : GL ι F, (∀ x, On (upper (rankOf o)) (transported r P x)) ∧
    (∀ i, transported r P Z.gen i i = 1) ∧
    ∀ k i, transported r P (d.atUnit k) i i = ω (o i) k

/-- The choice of inertia lifts for the local reciprocity map is fixed
on all the free generators. -/
def AtP.Inertial (d : Z.UnitGroup) (o : Index ι) (r : G →* Matrix ι ι F)
    (ω : Fin (Fintype.card ι) → Fin Z.D → F) :=
  ∃ (P : GL ι F) (I D E : Type u) (_ : Group I) (_ : CommGroup D) (_ : CommGroup E)
    (σ : I →* G) (A : Reciprocity p σ D E),
    (∀ x, On (upper (rankOf o)) (transported r P x)) ∧
    (∀ y i, transported r P (σ (A.root y)) i i = 1) ∧
    ∀ k i, transported r P (d.atUnit k) i i = ω (o i) k

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [CompactSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G]

theorem AtP.Inertial.apply (h : AtP.Inertial d o r ω) (hq : Z.q ∣ p^a)
    (hr : ∀ i j, Continuous fun x ↦ r x i j)
    (hp : FiniteThrough p q) (he : q.ker ≤ r.ker) : AtP.OrderedOn d o r ω := by
  obtain ⟨P,I,D,E,_,_,_,σ,A,hs,h₁,h₂⟩ := h
  exact ⟨P,hs,gen_at Z hq hs hr hp he A h₁,h₂⟩

end BUFM.Ordinary

end
end


-- BUFM.AssembleFlags
section



/-! # Assembling the actual local conditions by simultaneous choices of frames -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Pattern Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}



theorem flagged_of_each {B : Type u} [Field B] (S₀ : X.Directions) (ω : X.WeightIndex → B)
    (r : ∀ j : X.t, L.oldGroup j →* Matrix ι ι B)
    (h : ∀ j, AtP.OrderedOn (S₀ j) (X.idx j) (r j) (fun i k ↦ ω ⟨j,i,k⟩)) :
    ∃ U, FlaggedPoint S₀ (fun j ↦ r j) ω U := by
  unfold AtP.OrderedOn at h
  choose U hU using h
  exact ⟨U,fun j ↦ (hU j).1,fun j ↦ (hU j).2.1,fun j ↦ (hU j).2.2⟩

end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.TransferPiece
section


/-! # Local Weil values and the mixed trace calculation survive pullback -/
set_option autoImplicit false
namespace BUFM.Patch
open Matrix
universe u
variable {G H ι K Λ J L : Type u} [Group G] [Group H] [Field K] [CommRing Λ]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] {w : Λ →+* K} {P : Matrix L J K}
    {U D : ι → Matrix J J Λ} {M : G →* Matrix ι ι K}

theorem LocalPiece.precompose (q : H →* G) (f t : H) (a : LocalPiece w P U D M (q f) (q t)) :
    LocalPiece w P U D (M.comp q) f t := by
  obtain ⟨X,Y,x,d,hx,hd,he,hw⟩ := a
  refine ⟨X,Y,x,d,hx,hd,he,?_⟩
  intro k l
  rw [MonoidHom.comp_apply,map_mul,map_pow,map_pow]
  exact hw k l
end BUFM.Patch

end


-- Positive.FrameField
section


/-! # Independent tangent directions on a generic change of basis -/
noncomputable section
namespace BUFM.FormalCoordinates
open MvPolynomial
universe u v w
variable {σ : Type u} {k : Type v} [CommRing k] [IsDomain k] {p : ℕ}

open Matrix Jet
variable {ι K : Type u} [Fintype ι] [DecidableEq ι] [Field K]

abbrev FramePol (ι K : Type u) [Field K] := MvPolynomial (ι × ι) K
abbrev FrameField (ι K : Type u) [Field K] := FractionRing (FramePol ι K)
abbrev frameMap (ι K : Type u) [Field K] : FramePol ι K →+* FrameField ι K :=
  algebraMap _ _
abbrev constants (ι K : Type u) [Field K] : K →+* FrameField ι K := (frameMap ι K).comp C
def coordinates (ι K : Type u) [Field K] : Matrix ι ι (FrameField ι K) :=
  .of fun i j ↦ frameMap ι K (X (i,j))

theorem coordinates_unit : IsUnit (coordinates ι K) := by
  let M : Matrix ι ι (FramePol ι K) := .of fun i j ↦ X (i,j)
  let q := eval₂Hom (RingHom.id K) (fun ij : ι × ι ↦ (1 : Matrix ι ι K) ij.1 ij.2)
  have hq : q.mapMatrix M = 1 := by
    ext i j
    exact eval₂Hom_X' _ _ _
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,show coordinates ι K =
    (frameMap ι K).mapMatrix M from rfl,← RingHom.map_det]
  intro he
  have hz := IsFractionRing.to_map_eq_zero_iff.mp he
  exact one_ne_zero (by rw [← det_one (n := ι) (R := K),← hq,← RingHom.map_det,hz,map_zero])

omit [Fintype ι] [DecidableEq ι] in
theorem in_frame (g : K →+* Numbers (FrameField ι K))
    (h : ∀ x, red _ (g x) = constants ι K x) (W : Matrix ι ι (FrameField ι K)) :
    ∃ ψ : FrameField ι K →+* Numbers (FrameField ι K),
      (∀ x, red _ (ψ x) = x) ∧ (∀ x, ψ (constants ι K x) = g x) ∧
      (coordinates ι K).map (coef _ ∘ ψ) = W := by
  let y : ι × ι → Numbers (FrameField ι K) :=
    fun ij ↦ ⟨frameMap ι K (X ij), W ij.1 ij.2⟩
  let q := eval₂Hom g y
  have he : (red _).comp q = frameMap ι K := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,show q (C b) = g b from eval₂Hom_C ..]
      exact h b
    intro i
    rw [RingHom.comp_apply,show q (X i) = y i from eval₂Hom_X' ..]
    rfl
  obtain ⟨ψ,hr,he⟩ := lift_fraction (RingHom.id (FrameField ι K)) q (DFunLike.congr_fun he)
  refine ⟨ψ,hr,fun x ↦ (he (C x)).trans (eval₂Hom_C ..),?_⟩
  ext i j
  change coef _ (ψ (algebraMap (FramePol ι K) _ (X (i,j)))) = _
  rw [he,show q (X (i,j)) = y (i,j) from eval₂Hom_X' ..]
  rfl

end BUFM.FormalCoordinates

end
end


-- Positive.FreeDiscriminant
section



/-! # Discriminant of a matrix with free infinitesimal coordinates -/
noncomputable section
namespace BUFM.FormalCoordinates
open MvPolynomial
universe u v w
variable {σ : Type u} {k : Type v} [CommRing k] [IsDomain k] {p : ℕ}

open Matrix Jet Discriminant
variable {ι F : Type u} [Fintype ι] [DecidableEq ι] [Field F] {M : Matrix ι ι F}

theorem via_prime {A : Type} [CommRing A] [Nontrivial A] (l : A →+* F)
    (h : Function.Injective (eval₂Hom l (fun ij : ι × ι ↦ M ij.1 ij.2))) :
    value M ≠ 0 := by
  let N : Matrix ι ι (MvPolynomial (ι × ι) A) := .of fun i j ↦ X (i,j)
  let q := eval₂Hom l (fun ij : ι × ι ↦ M ij.1 ij.2)
  have hm : q.mapMatrix N = M := by
    ext i j
    exact eval₂Hom_X' _ _ _
  let v : ι → F := fun i ↦ M i i
  have hv : Function.Injective v := by
    intro i j he
    apply congrArg Prod.fst (show (i,i) = (j,j) from ?_)
    apply X_injective (R := A)
    apply h
    rw [eval₂Hom_X',eval₂Hom_X']
    exact he
  let e := eval₂Hom l (fun ij : ι × ι ↦ diagonal v ij.1 ij.2)
  have he : e.mapMatrix N = diagonal v := by
    ext i j
    exact eval₂Hom_X' _ _ _
  rw [← hm,← base_change,map_ne_zero_iff q h]
  intro hz
  exact diagonal_ne hv (by rw [← he,← base_change,hz,map_zero])

theorem free_discriminant (h : Free (fun ij : ι × ι ↦ M ij.1 ij.2)) :
    value M ≠ 0 := by
  obtain ⟨p,hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hh | rfl
  · haveI : Fact p.Prime := ⟨hh⟩
    let l : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    exact via_prime l (injective_coordinates h l l.injective char_prime)
  · haveI := CharP.charP_to_charZero F
    exact via_prime (Int.castRingHom F)
      (injective_coordinates h _ Int.cast_injective char_zero)

end BUFM.FormalCoordinates

end
end


-- Positive.FrameChange
section



/-! # Removing the infinitesimal conjugation term -/
noncomputable section
namespace BUFM.FormalCoordinates
open MvPolynomial
universe u v w
variable {σ : Type u} {k : Type v} [CommRing k] [IsDomain k] {p : ℕ}

open Matrix Jet Discriminant
variable {ι F : Type u} [Fintype ι] [DecidableEq ι] [Field F] {M : Matrix ι ι F}

variable {ψ : F →+* Numbers F}
omit [DecidableEq ι] in
theorem product_rule (h : ∀ x, red F (ψ x) = x) (A B : Matrix ι ι F) :
    (A * B).map (coef F ∘ ψ) = A.map (coef F ∘ ψ) * B + A * B.map (coef F ∘ ψ) := by
  ext i j
  simp only [Matrix.map_apply,Function.comp_apply,mul_apply,map_sum,leibniz h,
    Finset.sum_add_distrib,add_apply]

theorem remove_commutator (h : ∀ x, red F (ψ x) = x) (U : GL ι F) (M Y V : Matrix ι ι F)
    (hU : U.val.map (coef F ∘ ψ) = U.val * Y)
    (he : M.map (coef F ∘ ψ) + (Y * M - M * Y) = U.inv * V * U.val) :
    (U.val * M * U.inv).map (coef F ∘ ψ) = V := by
  let Z := U.val * M * U.inv
  have hz : Z * U.val = U.val * M := by
    rw [show Z = _ from rfl,Matrix.mul_assoc _ U.inv,Units.inv_val,mul_one]
  have H := congrArg (fun A ↦ Matrix.map A (coef F ∘ ψ)) hz
  dsimp only at H
  rw [product_rule h Z U.val,product_rule h U.val M,hU,← Matrix.mul_assoc Z,hz] at H
  suffices hh : Z.map (coef F ∘ ψ) * U.val = V * U.val from by
    have h₁ := congrArg (· * U.inv) hh
    simp only [Matrix.mul_assoc,U.val_inv,mul_one] at h₁
    exact h₁
  apply add_right_cancel (b := U.val * M * Y)
  rw [H,Matrix.mul_assoc,← Matrix.mul_add,
    show Y * M + M.map (coef F ∘ ψ) =
      U.inv * V * U.val + M * Y by rw [← he]; abel]
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,U.val_inv,one_mul,← Matrix.mul_assoc]

end BUFM.FormalCoordinates

end
end


-- Positive.GeneralDisc
section


/-! # The generic discriminant without a restriction on the characteristic -/
noncomputable section
namespace BUFM.FormalCoordinates
open MvPolynomial
universe u v w
variable {σ : Type u} {k : Type v} [CommRing k] [IsDomain k] {p : ℕ}

open Matrix Jet Discriminant Series
variable {ι Λ : Type u} [CommRing Λ] [Fintype σ] [Fintype ι] [DecidableEq ι]
    {P : Ideal (MvPowerSeries σ Λ)} [P.IsPrime] {M : Matrix ι ι (MvPowerSeries σ Λ)}
local notation "GenericK" => FractionRing (MvPowerSeries σ Λ ⧸ P)
local notation "GenericE" => FrameField ι GenericK


set_option maxHeartbeats 1100000 in
theorem discriminant_of_slopes
    (h : FullSlope P ((constants ι GenericK).comp (genericMap P)) M 1) :
    value M ∉ P := by
  let l := constants ι GenericK
  let t := l.comp (genericMap P)
  obtain ⟨U,hU⟩ := (coordinates_unit (ι := ι) (K := GenericK))
  let B := t.mapMatrix M
  have hf : Free (fun ij : ι × ι ↦ (U.val * B * U.inv) ij.1 ij.2) := by
    intro i
    let V : Matrix ι ι GenericE := .of (fun a b ↦ (Pi.single i 1 : ι × ι → GenericE) (a,b))
    obtain ⟨x,Y,hx,hy⟩ := h (U.inv * V * U.val)
    rw [one_smul] at hy
    let d := gradient t x
    have hz (z) (h : z ∈ P) : combine d z = 0 := by
      apply numbers_ext
      · change l (genericMap P z) = 0
        rw [
          (generic_zero _).mpr h,map_zero]
      exact hx z h
    obtain ⟨g,hg,h₁⟩ := lift_generic l (combine d) hz (fun _ ↦ rfl)
    obtain ⟨ψ,hψ,h₂,h₃⟩ := in_frame g hg (U.val * Y)
    rw [← hU] at h₃
    have he : B.map (coef _ ∘ ψ) = M.map d.d := by
      ext a b
      change coef _ (ψ (constants ι GenericK (genericMap P (M a b)))) = _
      rw [h₂,h₁]
      rfl
    have hu := remove_commutator hψ U B Y V h₃ (by rw [he]; exact hy)
    exact ⟨ψ,hψ,fun j ↦ congrFun (congrFun hu j.1) j.2⟩
  intro hz
  apply free_discriminant hf
  rw [conjugation,show B = t.mapMatrix M from rfl,← base_change,
    show t (value M) = _ from RingHom.comp_apply l _ _,(generic_zero _).mpr hz,map_zero]

end BUFM.FormalCoordinates

end
end


-- Positive.ProductsOfTranslates
section


/-! # Composition and commutation from reindexing the positive cosets -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}


/-- A right coset formula for a product. The matching may depend
on the argument of the function. -/
def ProductAt (P : Level A X) (T D L : Translates A) : Prop :=
  ∀ a, ∃ e : (T.I × D.I) ≃ L.I, ∀ i k,
    P.π (D.move k (T.move i a)) = P.π (L.move (e (i,k)) a)

def CommuteAt (P : Level A X) (T D : Translates A) : Prop :=
  ∀ a, ∃ e : Equiv.Perm (T.I × D.I), ∀ i k,
    P.π (D.move k (T.move i a)) =
      P.π (T.move (e (i,k)).1 (D.move (e (i,k)).2 a))

variable {z x' : Module.End O (X → O)} {L : Translates A}

theorem ProductAt.formula (h : ProductAt P T D L)
    (ht : Formula T P x) (hd : Formula D P x') (hl : Formula L P z)
    (b : X → O) : x (x' b) = z b := by
  funext t
  obtain ⟨a,rfl⟩ := P.onto t
  obtain ⟨e,he⟩ := h a
  simp only [ht _ _,hd _ _,hl _ _]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun i ↦ congrArg b (he i.1 i.2)

theorem CommuteAt.formula (h : CommuteAt P T D)
    (ht : Formula T P x) (hd : Formula D P x')
    (b : X → O) : x (x' b) = x' (x b) := by
  funext t
  obtain ⟨a,rfl⟩ := P.onto t
  obtain ⟨e,he⟩ := h a
  simp only [ht _ _,hd _ _]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k i ↦
    b (P.π (T.move i (D.move k a))))]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun i ↦ congrArg b (he i.1 i.2)

end Adeles
end BUFM.Control

end
end


-- Positive.PositiveFamily
section



/-! # From positive cosets to simultaneous integral-unit conditions -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}


structure PositiveFamily (P : Level A X) (D : Translates A) (U : J → Translates A) : Prop where
  effective : ∀ i, Matched (U i) P P
  commutes : ∀ i j, CommuteAt P (U i) (U j)
  regular : ∀ i, CommuteAt P (U i) D
  factor : ∀ i, ∃ V, Matched V P P ∧ ProductAt P (U i) V D

variable {K E : Type u} [Field K] [Algebra O K]
    {B : E → Type u} {V : ∀ e, (X → O) →ₗ[O] (B e → K)}
    {α : I → E → ℕ → K} {U : J → Translates A}
    {C : ∀ e, J → Module.End K (B e → K)}

theorem PositiveFamily.factors (h : PositiveFamily P R.positive U) (top : Formulas R P H)
    (hd : ∀ x, (∀ e, V e x = 0) → x = 0)
    (ht : ∀ z e k x, V e (H.T z k x) = α z e k • V e x)
    (hb : ∀ e i x, C e i (V e x) = V e ((U i).op P x)) :
    Cover.FactorsOf H (fun i ↦ (U i).op P) where
  intertwines i := by
    refine ⟨(h.regular i).formula (h.effective i).formula top.ordinary,?_⟩
    intro z k x
    apply sub_eq_zero.mp
    apply hd
    intro e
    rw [map_sub,← hb,ht,ht,← hb,map_smul,sub_self]
  commute i j := (h.commutes i j).formula (h.effective i).formula (h.effective j).formula
  divides i x := by
    obtain ⟨T,hT,hp⟩ := h.factor i
    exact ⟨_,hp.formula (h.effective i).formula hT.formula top.ordinary x⟩

end Adeles
end BUFM.Control

end
end


-- BUFM.DworkOrders
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
namespace Numbers
variable (D : Numbers)

theorem primitive {i : ℕ} (hi : 0 < i) (hl : i < 2 * D.d) :
    (2 : ZMod D.m)^i ≠ 1 := by
  intro h
  let f := ZMod.castHom (show D.t ∣ D.m from dvd_mul_left D.t D.q) (ZMod D.t)
  have he := congrArg f h
  rw [map_pow,map_ofNat,map_one] at he
  exact (not_le.mpr hl) (D.second ▸ orderOf_le_of_pow_eq_one hi he)

theorem not_unitary : -(2 : ZMod D.m)^D.d ≠ 1 := by
  intro h
  let f := ZMod.castHom (show D.q ∣ D.m from dvd_mul_right D.q D.t) (ZMod D.q)
  have he := congrArg f h
  rw [map_neg,map_pow,map_ofNat,map_one,← D.first,pow_orderOf_eq_one] at he
  have hz : ((2 : ℕ) : ZMod D.q) = 0 := by
    rw [Nat.cast_ofNat,show (2 : ZMod D.q) = 1+1 from one_add_one_eq_two.symm,← neg_eq_iff_add_eq_zero]
    exact he
  have hd := Nat.le_of_dvd (by decide : (0 : ℕ) < 2) ((CharP.cast_eq_zero_iff _ D.q _).mp hz)
  have hh := D.q_large
  omega

theorem rank_odd : Odd D.n := by
  exact ⟨D.r+2,by unfold n;omega⟩

end Numbers

end BUFM.Dwork

end
end


-- Positive.PrimitiveDivisors
section



/-! # Choosing the two primitive divisors and the coefficient extension -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


theorem divisor_large {q : ℕ} (hq : q.Prime) (hd : 0 < d) (h : orderOf (2 : ZMod q) = d) :
    d < q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    intro e
    have hh := pow_orderOf_eq_one (2 : ZMod q)
    rw [h,e,zero_pow hd.ne'] at hh
    exact zero_ne_one hh
  rw [← h]
  exact Nat.lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (ZMod.orderOf_dvd_card_sub_one hn))
    (Nat.sub_lt hq.pos (by decide))

theorem even_exponent (r s B : ℕ) (hs : 0 < s) :
    ∃ d, B < d ∧ Even d ∧ s ∣ d ∧ (2*r+5)*(2^s - 1) ∣ 2^d - 1 := by
  have ht := Nat.lt_two_pow_self (n := s)
  have he : Odd (2^s - 1) := by
    obtain ⟨t,h⟩ := (even_two : Even (2 : ℕ)).pow_of_ne_zero hs.ne'
    exact ⟨t-1,by omega⟩
  let n := (2*r+5)*(2^s-1)
  have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
  have ho : Odd n := (show Odd (2*r+5) from ⟨r+2,by omega⟩).mul he
  let a := 2 * s * (B+1)
  have ha : B < a := by
    have hi : 0 < 2*s := by omega
    exact Nat.le_mul_of_pos_left _ hi
  refine ⟨n.totient*a,ha.trans_le (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hn)),?_,?_,?_⟩
  · exact (even_two.mul_right _ |>.mul_right (B+1)).mul_left _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hx := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).pow a
  rw [one_pow,← pow_mul] at hx
  exact (Nat.modEq_iff_dvd' (show 1 ≤ 2^(n.totient*a) from Nat.one_le_pow _ _ (by decide))).mp hx.symm

end BUFM.Dwork

end
end


-- BUFM.WithinBlocks
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.FlagSum
open Matrix Pattern
universe u v
variable {ι : Type u} {R : Type v} [CommRing R] {P : ι → ι → Prop}
set_option maxHeartbeats 850000


theorem indexed [Fintype ι] {α : Type*} [LinearOrder α] (f : ι → α)
    (hf : Function.Injective f) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j, f i < f j ↔ e i < e j := by
  letI := LinearOrder.lift' f hf
  let g := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  exact ⟨g.toEquiv,fun i j ↦ g.lt_iff_lt.symm⟩

theorem ordered_fiber [Fintype ι] {α : Type*} [LinearOrder α] (d : ι → ℕ)
    (f : ι → α) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm ι, ∀ i j, d (e i) < d (e j) → f i < f j := by
  obtain ⟨a,ha⟩ := indexed f hf
  obtain ⟨b,hb⟩ := Flags.ordered d
  refine ⟨a.trans b.symm,fun i j h ↦ (ha _ _).mpr ?_⟩
  simpa using hb _ _ h

theorem reorder [Fintype ι] (hP : Equivalence P) (d : ι → ℕ)
    (f : ι ≃ Fin (Fintype.card ι)) :
    ∃ π : Equiv.Perm ι, (∀ i, P i (π i)) ∧
      ∀ i j, P i j → d (π i) < d (π j) → f i < f j := by
  classical
  let S : Setoid ι := ⟨P,hP⟩
  let q : ι → Quotient S := Quotient.mk S
  let T := fun x ↦ { i // q i = x }
  have hx (x : Quotient S) : ∃ e : Equiv.Perm (T x),
      ∀ i j, d (e i).val < d (e j).val → f i.val < f j.val :=
    ordered_fiber (d ∘ Subtype.val) (f ∘ Subtype.val)
      (f.injective.comp Subtype.val_injective)
  choose e he using hx
  let a := Equiv.sigmaFiberEquiv q
  let π := a.symm.trans ((Equiv.sigmaCongrRight e).trans a)
  have hπ (x) (i : T x) : π i.val = (e x i).val := by
    change π (a ⟨x,i⟩) = _
    simp only [π,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  refine ⟨π,fun i ↦ show S.r i (π i) from Quotient.exact (show q i = q (π i) from ?_),fun i j hij h ↦ ?_⟩
  · exact (e _ ⟨i,rfl⟩).property.symm
  · let j' : T (q i) := ⟨j,Quotient.sound (show S.r j i from hP.symm hij)⟩
    apply he (q i) ⟨i,rfl⟩ j'
    rw [← hπ,← hπ]
    exact h

end BUFM.Reduction.FlagSum

end
end


-- BUFM.RearrangedBasis
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.FlagSum
open Matrix Pattern
universe u v
variable {ι : Type u} {R : Type v} [CommRing R] {P : ι → ι → Prop}
set_option maxHeartbeats 850000

variable [Fintype ι] [DecidableEq ι]

def change (π : Equiv.Perm ι) : GL ι R :=
  ⟨perm π,perm π.symm,perm_reverse π,perm_reverse π.symm⟩

theorem changed (π : Equiv.Perm ι) (U : GL ι R) (X : Matrix ι ι R) (i j : ι) :
    ((U * change π).inv * X * (U * change π).val) i j =
      (U.inv * X * U.val) (π i) (π j) := by
  change ((perm π.symm : Matrix ι ι R) * U.inv * X * (U.val * (perm π : Matrix ι ι R))) i j = _
  have h := Polar.conjugate_perm π.symm (U.inv * X * U.val) i j
  simpa only [Equiv.symm_symm,mul_assoc] using h

theorem refine_basis [IsNoetherianRing R] (hP : Equivalence P)
    (o : ι ≃ Fin (Fintype.card ι)) (d : ι → ℕ) (U : GL ι R) (hU : On P U.val) :
    ∃ V : GL ι R, On P V.val ∧ ∀ X : Matrix ι ι R, On P X →
      On (grades d) (U.inv * X * U.val) →
      On (fun i j ↦ o i ≤ o j) (V.inv * X * V.val) ∧
      ((∀ i, (U.inv * X * U.val) i i = 1) → ∀ i, (V.inv * X * V.val) i i = 1) := by
  classical
  obtain ⟨π,hπ,hg⟩ := reorder hP d o
  have ho : Pattern.Order P := ⟨hP.refl,hP.trans⟩
  refine ⟨U * change π,?_,fun X hx h ↦ ⟨?_,?_⟩⟩
  · intro i j hij
    change (U.val * (perm π : Matrix ι ι R)) i j = 0
    rw [perm_apply]
    exact hU _ _ (fun he ↦ hij (hP.trans he (hP.symm (hπ j))))
  · intro i j hij
    rw [changed]
    by_contra hn
    have ht := multiply ho (multiply ho (inverse ho hU U.val_inv) hx) hU
    have hp : P (π i) (π j) := by_contra fun he ↦ hn (ht _ _ he)
    have hq := hP.trans (hπ i) (hP.trans hp (hP.symm (hπ j)))
    apply hij
    have hu : grades d (π i) (π j) := by_contra fun he ↦ hn (h _ _ he)
    rcases hu with e|e
    · exact le_of_eq (congrArg o (π.injective e))
    exact le_of_lt (hg i j hq e)
  intro e i
  rw [changed,e]

end BUFM.Reduction.FlagSum

end
end


-- BUFM.RootStabilizer
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
namespace Numbers
variable (D : Numbers)

variable {ζ : kˣ} (e : ι ≃ Index D.r)
omit [Fintype ι] [DecidableEq ι] in
theorem rigid_roots (h : IsPrimitiveRoot ζ D.m) (x : ZMod D.m)
    (hg : ∀ i, ∃ l, D.list e ζ l = root ζ (x * exponent D.odd (e i))) :
    x = 1 := by
  apply stabilizer D.odd D.size
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  obtain ⟨l,hl⟩ := hg i
  exact ⟨e l,root_injective h hl⟩

include e in
omit [DecidableEq ι] in
theorem dim : Fintype.card ι = D.n := (Fintype.card_congr e).trans (rank D.r)

end Numbers

end BUFM.Dwork

end
end


-- BUFM.SpectralExclusions
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
namespace Numbers
variable (D : Numbers)

variable {ζ : kˣ} (e : ι ≃ Index D.r) [CharP k 2]

theorem no_descent (h : IsPrimitiveRoot ζ D.m)
    (g : Pair A B j (D.list e ζ) D.m) {i : ℕ} (hi : 0 < i) (hl : i < 2 * D.d)
    (P : GL ι k) (z : kˣ) :
    P.val * (iterateFrobenius k 2 i).mapMatrix B.val ≠ z.val • (B.val * P.val) := by
  intro he
  have hc := D.coprime
  rw [← D.dim e] at hc
  apply D.primitive hi hl
  apply D.rigid_roots e h
  intro a
  obtain ⟨l,hl⟩ := g.descent hc P _ z he a
  refine ⟨l,?_⟩
  rw [hl,iterateFrobenius_def,← Nat.cast_ofNat (R := ZMod D.m) (n := 2),← Nat.cast_pow,root_mul h]
  rfl

theorem no_unitary (h : IsPrimitiveRoot ζ D.m)
    (g : Pair A B j (D.list e ζ) D.m) (P : GL ι k) :
    B.valᵀ * P.val * (iterateFrobenius k 2 D.d).mapMatrix B.val ≠ P.val := by
  intro he
  apply D.not_unitary
  apply D.rigid_roots e h
  intro a
  obtain ⟨l,hl⟩ := g.unitary D.positive.ne' P _ he a
  refine ⟨l,?_⟩
  rw [hl,iterateFrobenius_def,neg_mul,root_neg h,← Nat.cast_ofNat (R := ZMod D.m) (n := 2),
    ← Nat.cast_pow,root_mul h]
  rfl

end Numbers

end BUFM.Dwork

end
end
