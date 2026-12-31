import BUFM.DividedModel
import BUFM.RankTwists
import BUFM.LocalHecke
import BUFM.DiscriminantChange
import BUFM.PolarSum


-- BUFM.DividedAway
section


/-! # Free unramified Frobenius matrices in the prescribed pattern -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable [IsNoetherianRing (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    [CharP (ResidueField (D.Ring P)) p]

variable [IsAdicComplete (maximalIdeal (D.Ring P)) (D.Ring P)]

open Tame
theorem unramified_chart (k : X.s) :
    ∃ Y : LocalDatum (L.oldGroup k) Q (D.Ring P), Y.n = 0 ∧ Y.basis = 1 ∧
      Y.rep (X.away k).τ = 1 ∧ Y.rep (X.away k).σ = displaced P k 1 := by
  have hx : displaced P k 1 ∈ congruence ι (D.Ring P) := by
    change GeneralLinearGroup.map (residue _) _ = 1
    rw [displaced,Pattern.Basis.reduction,map_one]
  have hy := (congruence ι (D.Ring P)).one_mem
  obtain ⟨r,⟨hr,hσ,hτ⟩,_⟩ := (X.away k).presented.extend hx hy (by simp)
  have hg := (X.away k).presented.generates hr
  have hs : On Q (r (X.away k).σ).val := by
    rw [hσ]
    exact stays _ _ (Pattern.identity D.order)
  have ht : On Q (r (X.away k).τ).val := by
    rw [hτ]; exact Pattern.identity D.order
  let z : Fin 2 → L.oldGroup k := ![(X.away k).σ,(X.away k).τ]
  let Y : LocalDatum (L.oldGroup k) Q (D.Ring P) :=
    { rep := r
      cont := hr.1
      trivial g := congrArg Units.val (hr.2 g)
      shape := hg.pattern D.order hs ht
      basis := 1
      idx := X.idx k
      n := 0
      test := Fin.elim0
      stable := fun i ↦ Fin.elim0 i
      extra i := (r (z i)).val
      enough := Or.inr ⟨z,hg,fun _ ↦ rfl⟩ }
  exact ⟨Y,rfl,rfl,hτ,hσ⟩

end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.FixedOrdinary
section


/-! # Local charts at the ordinary places kept constant -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable [IsNoetherianRing (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    [CharP (ResidueField (D.Ring P)) p]


theorem from_basis {k : X.t} {v : L.oldGroup k →* GL ι (D.Ring P)}
    {W : GL ι (D.Ring P)}
    (h : (X.ord k).InBasis (X.idx k) v W) (hs : ∀ x, On Q (v x).val) :
    ∃ Y : LocalDatum (L.oldGroup k) Q (D.Ring P), Y.rep = v ∧
      Y.basis = W ∧ Y.idx = X.idx k ∧ Y.n = (X.ord k).D + 2 := by
  obtain ⟨w,⟨he,hw⟩,_⟩ := AtP.represent.mp h
  have hh : transport W (transport W⁻¹ w) = w := by
    simpa only [inv_inv] using (back W⁻¹ (t := w))
  have hs' (g) : On Q (transport W (transport W⁻¹ w) g).val := by
    rw [hh]
    obtain ⟨x,rfl⟩ := (X.ord k).pro.onto.surjective g
    rw [← MonoidHom.comp_apply,he]
    exact hs _
  obtain ⟨Y,hy,hY⟩ := ordinary_datum hw (X.ord k).pres.dense
    (X.ord k).pro.onto.surjective (X.ord k).pro.onto.continuous W (X.idx k)
    (fun _ _ hi ↦ hi) hs'
  rw [hh,he] at hy
  exact ⟨Y,hy,hY⟩

theorem fixed_basis [IsLocalRing A] (P : D.Chart A d) [Finite (ResidueField (D.Ring P))]
    {k : X.t} (hk : k ∉ D.mov) (h : (X.ord k).InBasis (X.idx k) (R k) (U k)) :
    (X.ord k).InBasis (X.idx k) ((GeneralLinearGroup.map (D.base P)).comp (R k))
      (frames P U k) := by
  haveI := toward_finite (D.base P)
  rw [frame_fixed _ _ hk,AtP.InBasis,← map_inv,← transport_map]
  refine ⟨h.trivial.push _,fun x i j hh ↦ ?_,fun i ↦ ?_⟩
  · exact (congrArg (D.base P) (h.stable x i j hh)).trans (map_zero _)
  exact (congrArg (D.base P) (h.torsion i)).trans (map_one _)

end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.DividedAssembly
section



/-! # Assembly of the prescribed fixed and moving local data -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable [IsNoetherianRing (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    [CharP (ResidueField (D.Ring P)) p]


structure Seed [IsLocalRing A] (D : X.Division Q J) (U : X.Frames A) (R : Reps L ι A) : Prop where
  start : D.supported U
  fixed : ∀ k : X.t, k ∉ D.mov → (X.ord k).InBasis (X.idx k) (R k) (U k) ∧
    ∀ x, On Q (R k x).val

variable [IsLocalRing A]

theorem Seed.ordinary (H : D.Seed U R) (k : X.t) :
    ∃ Y : LocalDatum (L.oldGroup k) Q (D.Ring P),
      (X.ord k).InBasis (X.idx k) Y.rep (frames P U k) ∧
      (Y.basis = frames P U k ∧ Y.idx = X.idx k ∧ Y.n = (X.ord k).D + 2) ∧
      (∀ h : k ∈ D.mov, Y.rep = action P U ⟨k,h⟩) ∧
      (k ∉ D.mov → Y.rep = (GeneralLinearGroup.map (D.base P)).comp (R k)) := by
  by_cases h : k ∈ D.mov
  · obtain ⟨Y,hy,hY⟩ := datum P H.start ⟨k,h⟩
    exact ⟨Y,by rw [hy]; exact in_basis P U ⟨k,h⟩,hY,fun _ ↦ hy,fun he ↦ (he h).elim⟩
  have ha := fixed_basis P h (H.fixed k h).1
  obtain ⟨Y,hy,hY⟩ := from_basis ha (fun x i j hn ↦
    (congrArg (D.base P) ((H.fixed k h).2 x i j hn)).trans (map_zero _))
  exact ⟨Y,by rw [hy]; exact ha,hY,fun he ↦ (h he).elim,fun _ ↦ hy⟩

variable [IsAdicComplete (maximalIdeal (D.Ring P)) (D.Ring P)]

theorem Seed.assemble (H : D.Seed U R) : ∃ Y : Data P, Model P U R Y := by
  classical
  choose M hm using H.ordinary (P := P)
  choose F hf using unramified_chart (P := P)
  let Y : Data P := fun i ↦ if h : i ∈ X.t then M ⟨i,h⟩ else F ⟨i,(X.cover i).resolve_left h⟩
  have he (k : X.t) : Y k = M k := dif_pos k.property
  refine ⟨Y,H.start,fun k ↦ ?_,fun k ↦ ?_,fun k ↦ ?_,fun k h ↦ ?_,fun i ↦ ?_⟩
  · rw [he]; exact (hm k).1
  · rw [he]; exact (hm k).2.1
  · rw [he]; exact (hm k.val).2.2.1 k.property
  · rw [he]; exact (hm k).2.2.2 h
  rw [show Y i = F i from dif_neg (fun h ↦ Finset.disjoint_left.mp X.disjoint h i.property)]
  exact hf i

end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.DividedCompare
section


/-! # Equality on the old primes from equality at Frobenius -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {V : X.Frames B} {a : A →+* B} {t : Reps L ι B} 
    {f : D.Ring P →+* B} {Y : Data P}
namespace Model
variable (M : Model P U R Y)
include M


theorem fixed {k : X.t} (hk : k ∉ D.mov) (hf : f.comp (D.base P) = a) :
    (GeneralLinearGroup.map f).comp (Y k).rep = (GeneralLinearGroup.map a).comp (R k) := by
  rw [M.fixed_p k hk,← hf]
  rfl

variable [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)] [CharP (ResidueField B) p]

theorem away (k : X.s) {v : L.oldGroup k →* GL ι B} (ht : Tame.TrivialLift v)
    (hu : v (X.away k).τ = 1) (hf : GeneralLinearGroup.map f (displaced P k 1) = v (X.away k).σ) :
    (GeneralLinearGroup.map f).comp (Y k).rep = v := by
  haveI := toward_finite f
  refine (X.away k).presented.unique ((small Y k).push f) ht ?_ ?_
  · rw [MonoidHom.comp_apply,(M.old k).2.2.2,hf]
  rw [MonoidHom.comp_apply,(M.old k).2.2.1,map_one,hu]

variable [Fintype T] [Fintype (Polar.Cells Q)] [IsAdicComplete (maximalIdeal B) B]

theorem realize (h : D.Input U a t V)
    (he : ∀ k : X.t, k ∉ D.mov → (GeneralLinearGroup.map a).comp (R k) = t k) :
    ∃ f : D.Ring P →+* B, f.comp (D.base P) = a ∧ Incidence.change f (frames P U) = V ∧
      ∀ k, (GeneralLinearGroup.map f).comp (Y k).rep = t k := by
  obtain ⟨f,hf,hU,hσ,hr⟩ := h.read P
  refine ⟨f,hf,hU,fun i ↦ ?_⟩
  rcases X.cover i with hi|hi
  · let k : X.t := ⟨i,hi⟩
    by_cases hk : k ∈ D.mov
    · rw [M.variable_p ⟨k,hk⟩]
      exact hr ⟨k,hk⟩
    exact (M.fixed hk hf).trans (he k hk)
  exact M.away ⟨i,hi⟩ (h.special.cont _) (h.special.unram ⟨i,hi⟩) (hσ ⟨i,hi⟩)

end Model
end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.ConstantMotion
section


/-! # On the final line all the local matrix entries are constant -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}


open Incidence.BasisSpace
variable {V : X.Frames B} {f : D.Ring P →+* B} {g : D.Ring P →+* disk B}
variable {Y : Data P} {R : Reps L ι A}
local notation "base₀" => Incidence.BasisSpace.scalar B
namespace Motion
variable (m : Motion P U V f g)
include m


theorem entries (h : D.supported U) (hv : D.supported V)
    (he : ∀ k : X.t, k ∉ D.mov → V k = GeneralLinearGroup.map f (frames P U k))
    (i : ArrayId X.t ι) :
    Incidence.BasisSpace.entries (Incidence.change g (frames P U)) i =
    Incidence.BasisSpace.linear (Incidence.BasisSpace.entries (Incidence.change f (frames P U)) i)
      (Incidence.BasisSpace.entries V i) := by
  by_cases hi : i.1 ∈ D.mov
  · exact m.moving h hv ⟨i.1,hi⟩ _ _
  simp only [Incidence.BasisSpace.entries,Incidence.change,he _ hi,m.fixed hi,
    Incidence.BasisSpace.linear,sub_self,mul_zero,add_zero]
  rfl

omit m in
theorem trivial_at (M : Model P U R Y) (ht : ∀ k j, push P f k j = 1)
    (k : D.mov) (x) : ((base₀).comp f).mapMatrix ((Y k.val).rep x).val = 1 := by
  rw [M.variable_p]
  change (base₀).mapMatrix (f.mapMatrix _) = _
  rw [at_identity P U k (ht k),map_one]

variable [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)] [CharP (ResidueField B) p]
    [IsAdicComplete (maximalIdeal B) B]

set_option maxHeartbeats 650000 in
theorem constant (CA : CommutativeAlgebra.{u}) (M : Model P U R Y)
    (ht : ∀ k j, push P f k j = 1) (i : T) (x : L.oldGroup i) :
    g.mapMatrix ((Y i).rep x).val = ((base₀).comp f).mapMatrix ((Y i).rep x).val := by
  rcases X.cover i with hi|hi
  · let k : X.t := ⟨i,hi⟩
    by_cases hk : k ∈ D.mov
    · rw [trivial_at M ht ⟨k,hk⟩,M.variable_p ⟨k,hk⟩]
      exact at_identity P U ⟨k,hk⟩ (m.trivial _ ) x
    exact congrArg Units.val (DFunLike.congr_fun ((M.fixed hk m.constants).trans
      (M.fixed hk (f := (base₀).comp f) rfl).symm) x)
  let k : X.s := ⟨i,hi⟩
  haveI := (CA.complete B (ULift.{u} Unit)).1
  haveI := (CA.complete B (ULift.{u} Unit)).2
  haveI := residue_series (τ := ULift.{u} Unit) (Λ := B)
  haveI := res_char (p := p) (Pattern.Basis.origin B)
  haveI := toward_finite ((base₀).comp f)
  have hh := M.away k (f := g) ((Model.small Y i).push ((base₀).comp f))
    (by rw [MonoidHom.comp_apply,(M.old k).2.2.1,map_one])
    (by rw [MonoidHom.comp_apply,(M.old k).2.2.2,m.old])
  exact congrArg Units.val (DFunLike.congr_fun hh x)

end Motion
end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.IsobaricDescent
section


/-! # Descent of a characteristic-zero summand and its polarization -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w t
variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {A : Type t} [Fintype A] [DecidableEq A] {d : A → ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F}

variable {H : Type*} [Group H] {q : G →* H} {s : H →* Matrix ι ι F}

theorem factor (hs : Function.Surjective q) (h : ∀ x, q x = 1 → r x = 1) :
    ∃ s : H →* Matrix ι ι F, ∀ x, s (q x) = r x := by
  have hh : q.ker ≤ r.toHomUnits.ker := fun x hx ↦ Units.ext (h x hx)
  let t := MonoidHom.liftOfSurjective q hs ⟨r.toHomUnits,hh⟩
  have ht : t.comp q = r.toHomUnits := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective q hs).symm_apply_apply ⟨r.toHomUnits,hh⟩)
  exact ⟨(Units.coeHom _).comp t,fun x ↦ congrArg Units.val (DFunLike.congr_fun ht x)⟩

theorem Form.descend {δ : H →* H} {η : H → F} (hr : Form σ μ r)
    (hs : Function.Surjective q) (he : ∀ x, s (q x) = r x)
    (hd : ∀ x, q (σ x) = δ (q x)) (hη : ∀ x, η (q x) = μ x) : Form δ η s := by
  obtain ⟨P,hp,ht⟩ := hr
  refine ⟨P,hp,fun g ↦ ?_⟩
  obtain ⟨x,rfl⟩ := hs g
  rw [← hd,← map_inv,he,he,hη,ht]

theorem continuous_factor [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace F]
    (hq : Topology.IsQuotientMap q) (he : ∀ x, s (q x) = r x)
    (hr : ∀ i j, Continuous fun x ↦ r x i j) (i j) :
    Continuous fun g ↦ s g i j := by
  apply hq.continuous_iff.mpr
  change Continuous (fun x ↦ s (q x) i j)
  simp only [he]
  exact hr i j

end BUFM.Isobaric

end
end


-- BUFM.NilpotentShift
section


/-! # Unipotent determinants and the spectral shift -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix Polynomial Filter
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [Field K]
    {A N T : Matrix ι ι K}

theorem zero_spectrum [IsAlgClosed K] (hn : IsNilpotent T) :
    T.charpoly = (0 : Matrix ι ι K).charpoly := by
  obtain ⟨n,hn⟩ := hn
  obtain ⟨x,hx⟩ := eigen_list T
  have he := spectral_powers hx n
  rw [hn,diagonal_pow] at he
  have hz (i : ι) : x i = 0 := by
    have e : ((diagonal (x^n)).charpoly).eval (x i ^ n) = 0 := by
      rw [LocalBasis.diagonal_poly,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← he,LocalBasis.eval_det_shift,sub_zero,det_diagonal] at e
    by_contra h
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero n h) e
  rw [hx,show x = (fun _ ↦ 0) from funext hz,diagonal_zero]

theorem det_one [IsAlgClosed K] (hn : IsNilpotent T) : det (1-T) = 1 := by
  have h := congrArg (eval 1) (zero_spectrum hn)
  rwa [LocalBasis.eval_det_shift,LocalBasis.eval_det_shift,diagonal_one,sub_zero,Matrix.det_one] at h

def shift (A : Matrix ι ι K) (z : K) :=
  diagonal (fun _ : ι ↦ z) - A

theorem shift_unit (A : Matrix ι ι K) : ∀ᶠ z in cofinite, IsUnit (shift A z) := by
  have h : ∀ᶠ z in cofinite, A.charpoly.eval z ≠ 0 := by
    simpa only [eventually_cofinite,not_not,IsRoot] using finite_setOf_isRoot A.charpoly_monic.ne_zero
  filter_upwards [h] with z hz
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rwa [LocalBasis.eval_det_shift] at hz

end BUFM.Patch.Monodromy

end
end


-- BUFM.FilteredDeterminant
section


/-! # Strictly lowering perturbations do not affect the characteristic polynomial -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix Polynomial Filter
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [Field K]
    {A N T : Matrix ι ι K}

theorem raising {n : ℕ} (hn : N^n = 0)
    (h : ∀ i < n, ∃ B, N^i * T = B * N^(i+1)) : IsNilpotent T := by
  have he (k : ℕ) (hk : k ≤ n) : ∃ B, T^k = B * N^k := by
    induction k with
    | zero => exact ⟨1,by simp⟩
    | succ k ih =>
      obtain ⟨B,hB⟩ := ih (by omega)
      obtain ⟨C,hC⟩ := h k hk
      exact ⟨B*C,by rw [pow_succ T,hB,Matrix.mul_assoc,hC,Matrix.mul_assoc B C]⟩
  obtain ⟨B,hB⟩ := he n le_rfl
  exact ⟨n,by rw [hB,hn,Matrix.mul_zero]⟩

theorem shift_link {B Y : Matrix ι ι K} {z : K}
    (U V : (Matrix ι ι K)ˣ) (hu : U.val = shift A z) (hv : V.val = shift B z)
    (h : Y * A = B * Y) : Y * U.inv = V.inv * Y := by
  have e : Y * U.val = V.val * Y := by
    rw [hu,hv,shift,shift,Matrix.mul_sub,Matrix.sub_mul,h,← smul_one_eq_diagonal,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  calc
    _ = V.inv * (V.val * Y) * U.inv := by rw [← Matrix.mul_assoc,Units.inv_val,one_mul]
    _ = _ := by rw [← e,← Matrix.mul_assoc,Matrix.mul_assoc,Units.val_inv,mul_one]

theorem filtered [IsAlgClosed K] [Infinite K] (hn : IsNilpotent N)
    (hA : ∀ i : ℕ, ∃ B, N^i * A = B * N^i)
    (hT : ∀ i : ℕ, ∃ C, N^i * T = C * N^(i+1)) :
    (A+T).charpoly = A.charpoly := by
  obtain ⟨n,hn⟩ := hn
  choose B hb using hA
  have he : ∀ᶠ z in cofinite, ∀ i : Fin n, IsUnit (shift (B i) z) :=
    eventually_all.mpr fun i ↦ shift_unit _
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_finite_compl
  change ∀ᶠ z in cofinite, eval z (A + T).charpoly = eval z A.charpoly
  filter_upwards [shift_unit A,he] with z hz hB
  obtain ⟨U,hu⟩ := hz
  have hi : IsNilpotent (U.inv * T) := by
    apply raising hn
    intro i hi
    obtain ⟨V,hv⟩ := hB ⟨i,hi⟩
    obtain ⟨C,hC⟩ := hT i
    refine ⟨V.inv * C,?_⟩
    rw [← Matrix.mul_assoc,shift_link U V hu hv (hb i),Matrix.mul_assoc,hC,Matrix.mul_assoc]
  rw [LocalBasis.eval_det_shift,LocalBasis.eval_det_shift,← sub_sub]
  change det (shift A z - T) = det (shift A z)
  rw [← hu,show U.val - T = U.val * (1 - U.inv * T) by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Units.val_inv,one_mul],
    Matrix.det_mul,det_one hi,mul_one]

end BUFM.Patch.Monodromy

end
end


-- BUFM.WeilExponential
section


/-! # Effect of the unipotent exponentials and of Frobenius semisimplification -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix Polynomial Filter
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [Field K]
    {A N T : Matrix ι ι K}

theorem twisted {q : K} (hq : N * A = q • (A * N)) (i : ℕ) :
    N^i * A = (q^i • A) * N^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Matrix.mul_assoc,hq,Matrix.mul_smul,← Matrix.mul_assoc,ih,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,← pow_succ,smul_smul,pow_succ' q,Matrix.smul_mul]

variable [IsAlgClosed K] [Infinite K]

theorem lower {q : K} (hn : IsNilpotent N) (hq : N * A = q • (A * N)) (ht : Commute N T) :
    (A * (1 + T * N)).charpoly = A.charpoly := by
  rw [Matrix.mul_add,Matrix.mul_one]
  apply filtered hn (fun i ↦ ⟨_,twisted hq i⟩)
  intro i
  refine ⟨(q^i • A) * T,?_⟩
  rw [← Matrix.mul_assoc,twisted hq i,Matrix.mul_assoc,← Matrix.mul_assoc (N^i),
    (ht.pow_left i).eq,Matrix.mul_assoc T,← pow_succ,Matrix.mul_assoc]

theorem exponential {q : K} (hn : IsNilpotent N) (hq : N * A = q • (A * N))
    (n : ℕ) (a : ℕ → K) :
    (A * (1 + ∑ i ∈ Finset.range n, a i • N^(i+1))).charpoly = A.charpoly := by
  let T := ∑ i ∈ Finset.range n, a i • N^i
  have h : Commute N T := by
    unfold Commute SemiconjBy T
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul,Matrix.smul_mul,← pow_succ',← pow_succ]
  have he : (∑ i ∈ Finset.range n, a i • N^(i+1)) = T * N := by
    simp only [T,Finset.sum_mul,Matrix.smul_mul,pow_succ]
  rw [he,lower hn hq h]

theorem unipotent (h : Commute A T) (hn : IsNilpotent (T-1)) :
    (A*T).charpoly = A.charpoly := by
  have e : (T-1)*A = (1:K) • (A*(T-1)) := by
    rw [one_smul,(h.sub_right (Commute.one_right A)).symm.eq]
  simpa only [Matrix.one_mul,add_sub_cancel] using
    lower hn e (Commute.one_right (T-1))

end BUFM.Patch.Monodromy

end
end


-- BUFM.WeilComparison
section



/-! # The semisimple Weil parameter gives the polynomial on the original Galois representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix Polynomial Filter
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {A N T : Matrix ι ι K}

open TameGeometry
variable {W G : Type u} [Group W] [Group G] {M : G →* Matrix ι ι K}
    {π : W →* G} {χ : ι → W →* K}

/-- An unramified or ramified principal-series parameter. The comparison
allows the unipotent part of Frobenius and the full exponential of N.
Here π is the image of the Weil group in the global quotient. -/
structure Data (M : G →* Matrix ι ι K) (π : W →* G) (χ : ι → W →* K) where
  r : W →* Matrix ι ι K
  N : Matrix ι ι K
  nil : IsNilpotent N
  twist : ∀ g, ∃ q : K, N * r g = q • (r g * N)
  comparison : ∀ g, ∃ (n : ℕ) (a : ℕ → K),
    M (π g) = r g * (1 + ∑ i ∈ Finset.range n, a i • N^(i+1))
  ss : W →* Matrix ι ι K
  unip : ∀ g, ∃ U, Commute (ss g) U ∧ IsNilpotent (U-1) ∧ r g = ss g * U
  frame : GL ι K
  parameter : ∀ g, ss g = frame.val * diagonal (fun i ↦ χ i g) * frame.inv

variable [IsAlgClosed K] [Infinite K]

theorem Data.polynomial (D : Data M π χ) (g : W) :
    (M (π g)).charpoly = typePolynomial (fun i ↦ χ i g) := by
  obtain ⟨n,a,e⟩ := D.comparison g
  obtain ⟨q,hq⟩ := D.twist g
  obtain ⟨U,hu,hn,he⟩ := D.unip g
  rw [e,exponential D.nil hq,he,unipotent hu hn,D.parameter,
    Discriminant.poly_conj,LocalBasis.diagonal_poly]
  rfl

theorem Data.values (D : Data M π χ) {φ τ : W} {f t : G}
    (hf : π φ = f) (ht : π τ = t) {x d : ι → K} (hx : ∀ i, χ i φ = x i)
    (hd : ∀ i, χ i τ = d i) : WeilValues M f t x d := by
  intro k l
  rw [← hf,← ht,← _root_.map_pow,← _root_.map_pow,← _root_.map_mul,D.polynomial]
  apply congrArg typePolynomial
  funext i
  rw [_root_.map_mul,_root_.map_pow,_root_.map_pow,hx,hd,mul_comm]

end BUFM.Patch.Monodromy

end
end


-- Positive.MonodromyTwist
section


/-! # Twisting the full Weil data on passage to a Galois representation -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {ι F H G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group H] [Group G]
    {r : H →* Matrix ι ι F} {ρ : G →* Matrix ι ι F} {π : H →* G}
    {χ : ι → H →* F}

def multiply (η : H →* F) (r : H →* Matrix ι ι F) : H →* Matrix ι ι F where
  toFun g := η g • r g
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' x y := by rw [map_mul,map_mul,MulAction.mul_smul,smul_mul_assoc,mul_smul_comm]

def Data.by_character (D : Data r (MonoidHom.id H) χ) (η : H →* F)
    (h : ∀ g, ρ (π g) = η g • r g) : Data ρ π (fun i ↦ η * χ i) where
  r := multiply η D.r
  N := D.N
  nil := D.nil
  twist g := by
    obtain ⟨a,ha⟩ := D.twist g
    refine ⟨a,?_⟩
    change D.N * (η g • D.r g) = a • ((η g • D.r g) * D.N)
    rw [mul_smul_comm,ha,smul_mul_assoc,smul_comm]
  comparison g := by
    obtain ⟨n,a,ha⟩ := D.comparison g
    refine ⟨n,a,?_⟩
    rw [h,show r g = _ from ha]
    exact (smul_mul_assoc _ _ _).symm
  ss := multiply η D.ss
  unip g := by
    obtain ⟨U,hU,h₀,hu⟩ := D.unip g
    exact ⟨U,hU.smul_left (η g),h₀,
      (congrArg (fun A ↦ η g • A) hu).trans (smul_mul_assoc _ _ _).symm⟩
  frame := D.frame
  parameter g := by
    change η g • D.ss g = D.frame.val * diagonal (η g • fun i ↦ χ i g) * D.frame.inv
    rw [D.parameter,diagonal_smul,mul_smul_comm,smul_mul_assoc]

end BUFM.Patch.Monodromy

end
end


-- Positive.CommonExponential
section


/-! # Common Weil normalization for direct sums -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

/-- A common norm and exponential polynomial for a collection of Weil
representations. One may truncate at any bound for the ranks. -/
structure Expansion (H F : Type u) where
  ratio : H → F
  length : ℕ
  coefficient : H → ℕ → F

namespace Expansion
variable {E : Expansion H F}

structure Model (E : Expansion H F) (r : H →* Matrix ι ι F) (χ : ι → H →* F) where
  w : H →* Matrix ι ι F
  N : Matrix ι ι F
  nil : IsNilpotent N
  twist : ∀ g, N * w g = E.ratio g • (w g * N)
  comparison : ∀ g, r g =
    w g * (1 + ∑ i ∈ Finset.range E.length, E.coefficient g i • N^(i+1))
  ss : H →* Matrix ι ι F
  unip : ∀ g, ∃ U, Commute (ss g) U ∧ IsNilpotent (U-1) ∧ w g = ss g * U
  frame : GL ι F
  parameter : ∀ g, ss g = frame.val * diagonal (fun i ↦ χ i g) * frame.inv

def Model.data {ι : Type u} [Fintype ι] [DecidableEq ι] {r : H →* Matrix ι ι F}
    {χ : ι → H →* F} (D : Model E r χ) : Data r (MonoidHom.id H) χ where
  r := D.w
  N := D.N
  nil := D.nil
  twist g := ⟨_,D.twist g⟩
  comparison g := ⟨_,_,D.comparison g⟩
  ss := D.ss
  unip := D.unip
  frame := D.frame
  parameter := D.parameter

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.PackingWeil
section


/-! # Matrix maps for finite direct sums of Weil representations -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

abbrev Family (J : A → Type) (F : Type u) := ∀ i, Matrix (J i) (J i) F

theorem nil_family (M : Family J F) (h : ∀ i, IsNilpotent (M i)) : IsNilpotent M := by
  choose n hn using h
  refine ⟨Finset.univ.sup n,funext fun i ↦ ?_⟩
  have hi : n i ≤ Finset.univ.sup n := Finset.le_sup (f:=n) (Finset.mem_univ i)
  change (M ^ Finset.univ.sup n) i = 0
  rw [Pi.pow_apply,← Nat.add_sub_of_le hi,pow_add,hn,zero_mul]

structure Packing (J : A → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (ι : Type w) (F : Type u) [Fintype ι] [DecidableEq ι] [Field F] where
  block : Family J F →+* Matrix ι ι F
  scalar : ∀ (x : F) M, block (x • M) = x • block M
  slot : ι → Σ i, J i
  entries : ∀ (v : ∀ i, J i → F), block (fun i ↦ diagonal (v i)) =
    diagonal fun k ↦ v (slot k).1 (slot k).2

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.PolynomialOnSums
section


/-! # The same exponential polynomial on every summand -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

namespace Packing
variable (P : Packing J ι F) (D : ∀ i, Model E (s i) (c i))

def collect (s : ∀ i, H →* Matrix (J i) (J i) F) :=
  P.block.toMonoidHom.comp (Pi.monoidHom s)

def label (c : ∀ i, J i → H →* F) (k : ι) := c (P.slot k).1 (P.slot k).2

def unit (V : ∀ i, GL (J i) F) : GL ι F :=
  Units.map P.block.toMonoidHom (⟨fun i ↦ (V i).val,fun i ↦ (V i).inv,
    funext fun i ↦ (V i).val_inv,funext fun i ↦ (V i).inv_val⟩ : (Family J F)ˣ)

omit [Fintype A]
theorem conjugate (V : ∀ i, GL (J i) F) (v : ∀ i, J i → F) :
    P.block (fun i ↦ (V i).val * diagonal (v i) * (V i).inv) =
      (P.unit V).val * diagonal (fun k ↦ v (P.slot k).1 (P.slot k).2) * (P.unit V).inv := by
  change P.block ((fun i ↦ (V i).val) * (fun i ↦ diagonal (v i)) *
    (fun i ↦ (V i).inv)) = _
  rw [map_mul,map_mul,P.entries]
  rfl

theorem polynomial (M : Family J F) (n : ℕ) (a : ℕ → F) :
    P.block (fun i ↦ 1 + ∑ j ∈ Finset.range n, a j • M i^(j+1)) =
      1 + ∑ j ∈ Finset.range n, a j • (P.block M)^(j+1) := by
  have e : (fun i ↦ 1 + ∑ j ∈ Finset.range n, a j • M i^(j+1)) =
      1 + ∑ j ∈ Finset.range n, a j • M^(j+1) := by
    funext i
    simp only [Pi.add_apply,Pi.one_apply,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply]
  rw [e,map_add,map_one,map_sum]
  simp only [P.scalar,map_pow]

end Packing

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.WeilDirectSums
section


/-! # The Weil comparison for a finite direct sum -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

namespace Packing
variable (P : Packing J ι F) (D : ∀ i, Model E (s i) (c i))
include D

theorem unipotent (g : H) :
    ∃ U, Commute (P.collect (fun i ↦ (D i).ss) g) U ∧ IsNilpotent (U-1) ∧
      P.collect (fun i ↦ (D i).w) g = P.collect (fun i ↦ (D i).ss) g * U := by
  choose U hU hN hW using fun i ↦ (D i).unip g
  refine ⟨P.block U,?_,?_,?_⟩
  · have he : Commute (fun i ↦ (D i).ss g) U := funext fun i ↦ (hU i).eq
    exact he.map P.block
  · rw [← map_one P.block,← map_sub]
    exact (nil_family (U-1) hN).map _
  · change P.block (fun i ↦ (D i).w g) = P.block (fun i ↦ (D i).ss g) * P.block U
    rw [← map_mul]
    exact congrArg P.block (funext hW)

def sum : Model E (P.collect s) (P.label c) where
  w := P.collect (fun i ↦ (D i).w)
  N := P.block (fun i ↦ (D i).N)
  nil := (nil_family (fun i ↦ (D i).N) (fun i ↦ (D i).nil)).map _
  twist g := by
    let N := fun i ↦ (D i).N
    let W := fun i ↦ (D i).w g
    change P.block N * P.block W = _ • (P.block W * P.block N)
    rw [← map_mul,← map_mul,← P.scalar]
    exact congrArg P.block (funext fun i ↦ (D i).twist g)
  comparison g := by
    let N := fun i ↦ (D i).N
    let W := fun i ↦ (D i).w g
    change P.block (fun i ↦ s i g) = P.block W * (1 + ∑ j ∈ Finset.range E.length,
      E.coefficient g j • (P.block N)^(j+1))
    rw [← P.polynomial,← map_mul]
    exact congrArg P.block (funext fun i ↦ (D i).comparison g)
  ss := P.collect (fun i ↦ (D i).ss)
  unip := P.unipotent D
  frame := P.unit (fun i ↦ (D i).frame)
  parameter g := by
    refine Eq.trans (congrArg P.block (funext fun i ↦ (D i).parameter g)) ?_
    exact P.conjugate (fun i ↦ (D i).frame) (fun i k ↦ c i k g)

end Packing

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.TwistExpansion
section



/-! # A character twist preserves the common Weil normalization -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000
def Model.character (D : Model E r χ) (η : H →* F) :
    Model E (Isobaric.tensor η r) (fun i ↦ η * χ i) where
  w := Isobaric.tensor η D.w
  N := D.N
  nil := D.nil
  twist g := by
    have ha := D.twist g
    change D.N * (η g • D.w g) = E.ratio g • ((η g • D.w g) * D.N)
    rw [mul_smul_comm,ha,smul_mul_assoc,smul_comm]
  comparison g := by
    change η g • r g = (η g • D.w g) * _
    rw [D.comparison,smul_mul_assoc]
  ss := Isobaric.tensor η D.ss
  unip g := by
    obtain ⟨U,hU,h₀,hu⟩ := D.unip g
    exact ⟨U,hU.smul_left (η g),h₀,
      (congrArg (fun A ↦ η g • A) hu).trans (smul_mul_assoc _ _ _).symm⟩
  frame := D.frame
  parameter g := by
    change η g • D.ss g = D.frame.val * diagonal (η g • fun i ↦ χ i g) * D.frame.inv
    rw [D.parameter,diagonal_smul,mul_smul_comm,smul_mul_assoc]


end Expansion

end BUFM.Patch.Monodromy

end
end
