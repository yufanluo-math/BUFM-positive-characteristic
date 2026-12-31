import Positive.NumberedSystem
import CoreBatch00229
import CoreBatch00191
import CoreBatch00231
import CoreBatch00227
import CoreBatch00118
import CoreBatch00230
import CoreBatch00127
import BUFM.TwistedCoefficients
import BUFM.DiscriminantChange
import CoreBatch00190
import BUFM.SphericalParameter


-- Positive.EllipticTarget
section


/-! # The symmetric power target in the coordinates of the comparison fibre -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Matching CompactSupport
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G : Type w} [Group G]

variable [Finite k] [TopologicalSpace G]
structure EllipticTarget (e : Fin (n+1) ≃ ι) (δ : G →* ℤ)
    (U : G →* (Two k)ˣ) (hn : n < Nat.card k) where
  S : System δ ι k
  J : GL ι k
  symmetric : J.valᵀ = J.val
  multiplier : ∀ g, (S.ν g).val = (U g).val.det ^ n
  positive : ∀ g, δ g = 1 → S.mat g = renumber k e (representation n hn (U g))
  negative : ∀ g, δ g = -1 → S.mat g = renumber k e (representation n hn (U g)) * J
  form : ∀ g, δ g = 1 → (S.mat g).val * J.val * (S.mat g).valᵀ = (S.ν g).val • J.val
  lc : IsLocallyConstant δ → IsLocallyConstant U → IsLocallyConstant S.mat

theorem elliptic_target [CharP k p] [Fact p.Prime] (hp : n < p)
    (he : Even n) (e : Fin (n+1) ≃ ι) (δ : G →* ℤ)
    (U : G →* (Two k)ˣ) (hn : n < Nat.card k) :
    Nonempty (EllipticTarget e δ U hn) := by
  obtain ⟨J,hJ,hD⟩ := inverse_form hp hn he
  let D := (renumber k e).toMonoidHom.comp ((representation n hn).comp U)
  let B := renumber k e J
  let ν : G →* kˣ := (GeneralLinearGroup.det.comp U) ^ n
  have hν (g : G) : (ν g).val = (U g).val.det ^ n := by
    unfold ν
    rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val]
    rfl
  let E := Matrix.reindexAlgEquiv k k e
  have hB : B.valᵀ = B.val := congrArg E hJ
  have hd (g : G) : (D g).val * B.val * (D g).valᵀ = (ν g).val • B.val := by
    have h := congrArg E (hD (U g))
    rw [map_mul,map_mul,map_smul] at h
    rw [hν]
    exact h
  let S := numbered δ ν D B hB hd
  have ha (g : G) (hg : δ g = 1) : S.mat g = D g := by simp [S,numbered,hg]
  refine ⟨⟨S,B,hB,hν,ha,fun g hg ↦ ?_,fun g hg ↦ ?_,fun hδ hU ↦ ?_⟩⟩
  · change S.mat g = D g * B
    simp [S,numbered,hg]
  · rw [ha g hg]; exact hd g
  exact (hδ.prodMk hU).comp fun z ↦
    if z.1 = 1 then renumber k e (representation n hn z.2)
    else renumber k e (representation n hn z.2) * B


end BUFM.Dwork.Binary

end
end


-- Positive.TargetDeterminants
section



/-! # Descent of the first determinant and the determinant of the symmetric power -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {F : Type u} [Field F] {G : Type w} {f : G → Γ} {D : Numbers}
    {s n : ℕ} {e : Fin (n+1) ≃ ι} {U₀ : Γ →* (Binary.Two L)ˣ}

theorem det_descends (j : F →+* k) {g : GL ι k}
    {m : Matrix ι ι F} (h : g.val = j.mapMatrix m) :
    ∃ x, Units.map j.toMonoidHom x = GeneralLinearGroup.det g := by
  have he : j m.det = (GeneralLinearGroup.det g).val := by
    rw [j.map_det,← h]; rfl
  have hn : m.det ≠ 0 := fun a ↦ (GeneralLinearGroup.det g).ne_zero
    (he.symm.trans (by rw [a,map_zero]))
  exact ⟨Units.mk0 m.det hn,Units.ext he⟩

theorem targets [Finite F] [Finite L] [TopologicalSpace Γ]
    (T : System δ ι k) (M : System δ ι k) (N : System δ ι L)
    {hn : n < Nat.card L} (E : Binary.EllipticTarget e δ U₀ hn)
    (hs : Nat.card F = 2^s) (hp : 0 < s) (j : F →+* k)
    (hc : D.n*(2^s-1) ∣ 2^D.d-1) (hk : Nat.card k = 2^(2*D.d))
    (hd : ∀ g, δ g = 1 → ∃ m, (T.mat g).val = j.mapMatrix m)
    (hf : ∀ t, δ (f t) = 1) :
    Nonempty (Targets ⟨M,T,N,E.S⟩ D f s) := by
  refine ⟨⟨F,hs,hp,j,hc,hk,?_,E.J,?_⟩⟩
  · intro t
    obtain ⟨m,hm⟩ := hd _ (hf t)
    exact det_descends j hm
  exact fun t ↦ ⟨E.S.ν (f t),E.form _ (hf t)⟩


end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.FermatPair
section




/-! # The zero section, Frobenius data and the two geometric systems -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable [TopologicalSpace Γ] {B : Type w} [Group B] {pr : Γ →* B}
    {D : Numbers} {M : System δ ι k} {N : System δ ι L}

variable {G : Type w} [TopologicalSpace G] [Group G] {J : G →* B}
    {σ : B →* ℤ} {e : ι ≃ Index D.r}

structure FermatPair (e : ι ≃ Index D.r) (pr : Γ →* B) (J : G →* B)
    (σ : B →* ℤ) (M : System δ ι k) (N : System δ ι L) where
  atZero : B →* Γ
  proj : ∀ g, pr (atZero g) = g
  sign : ∀ g, δ g = σ (pr g)
  one : σ.ker = J.range
  continuous : Continuous (atZero.comp J)
  d : IsLocallyConstant M.mat
  l : IsLocallyConstant N.mat
  loops : Punctures D pr M N
  primes : Set G
  dense : Dense primes
  first : ∀ t ∈ primes, Nonempty (AtZero D e (M.mat (atZero (J t))))
  second : ∀ t ∈ primes, Nonempty (AtZero D e (N.mat (atZero (J t))))

namespace FermatPair
variable (P : FermatPair e pr J σ M N)

theorem section_zero : PullbackSection δ σ pr J (P.atZero.comp J) :=
  ⟨fun x ↦ P.proj (J x),P.sign,P.one,P.continuous⟩

theorem positive (t : G) : δ (P.atZero (J t)) = 1 := by
  rw [P.sign,P.proj,← MonoidHom.mem_ker,P.one]
  exact ⟨t,rfl⟩

end FermatPair


end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.SimpleSystem
section




/-! # Absolute simplicity and a projective change of basis -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Matching CompactSupport
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G : Type w}

def SimpleAt (f : k →+* L) (R : G → GL ι k) : Prop :=
  ∀ W : Submodule L (ι → L), (∀ g, ∀ x ∈ W, f.mapMatrix (R g).val *ᵥ x ∈ W) →
    W = ⊥ ∨ W = ⊤

theorem simple_congr {R S : G → GL ι k} (P : GL ι k) (τ : G → kˣ)
    (h : ∀ g, P⁻¹ * R g * P = dilate ι (τ g) * S g)
    (hs : SimpleAt f S) : SimpleAt f R := by
  intro W hW
  let B := (f.mapMatrix P.val).mulVecLin
  have hb : Function.Surjective B := mulVec_surjective_iff_isUnit.mpr (P.isUnit.map f.mapMatrix)
  have hw : ∀ g : G, ∀ x ∈ W.comap B,
      f.mapMatrix (S g).val *ᵥ x ∈ W.comap B := by
    intro g x hx
    have he : (R g).val * P.val = P.val * ((τ g).val • (S g).val) := by
      rw [← dilate_val,← h,← Units.val_mul,← Units.val_mul,← mul_assoc P,
        ← mul_assoc P _ (R g),mul_inv_cancel,one_mul]
    have hf : f.mapMatrix ((τ g).val • (S g).val) =
        f (τ g).val • f.mapMatrix (S g).val := by
      ext i j
      exact f.map_mul _ _
    have ha := hW g (f.mapMatrix P.val *ᵥ x) hx
    rw [mulVec_mulVec,← map_mul,he,map_mul,hf,← mulVec_mulVec,
      smul_mulVec_assoc,mulVec_smul] at ha
    exact (W.smul_mem_iff ((map_ne_zero f).mpr (τ g).ne_zero)).mp ha
  rcases hs _ hw with hn|hn
  · left
    rw [← Submodule.map_comap_eq_of_surjective hb W,hn,Submodule.map_bot]
  right
  apply Submodule.comap_injective_of_surjective hb
  rw [Submodule.comap_top,hn]

end BUFM.Dwork.Binary

end
end


-- Positive.FermatCover
section


/-! # Construction of the connected comparison cover from paired geometric data -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable [TopologicalSpace Γ] {B : Type w} [Group B] {pr : Γ →* B}
    {D : Numbers} {M : System δ ι k} {N : System δ ι L}

variable {G : Type w} [TopologicalSpace G] [Group G] {J : G →* B}
    {σ : B →* ℤ} {e : ι ≃ Index D.r} {F : Type u} [Field F] [Finite F]
    {s n p : ℕ} {a : Fin (n+1) ≃ ι} {U₀ : B →* (Binary.Two L)ˣ}
    [Finite k] [Finite L] [CharP k 2] [CharP L p] [Fact p.Prime]
    {hn : n < Nat.card L}

theorem FermatPair.cover (P : FermatPair e pr J σ M N)
    (T : System δ ι k) (E : Binary.EllipticTarget a δ (U₀.comp pr) hn)
    (hs : Nat.card F = 2^s) (hp : 0 < s) (j : F →+* k)
    (hc : D.n*(2^s-1) ∣ 2^D.d-1) (hk : Nat.card k = 2^(2*D.d))
    (hd : ∀ g, δ g = 1 → ∃ m, (T.mat g).val = j.mapMatrix m)
    (ht : ∀ g, pr g = 1 → T.mat g = 1)
    (hL : Nat.card L = p) (h₂ : 2 < p) (K₂ : Kantor ι k) (Kp : PrimeKantor ι L p)
    (hδ : IsLocallyConstant δ) (hl : IsLocallyConstant T.mat)
    (hu : IsLocallyConstant (U₀.comp pr)) {x : B} (hx : σ x = -1) (hi : x*x = 1) :
    let A : Comparison δ ι k L := ⟨M,T,N,E.S⟩
    A.LocallyConstant ∧ Nonempty (A.Cover pr.ker) := by
  let A : Comparison δ ι k L := ⟨M,T,N,E.S⟩
  have h : A.LocallyConstant := ⟨hδ,P.d,P.l,hl,E.lc hδ hu⟩
  have H : A.Full pr.ker := by
    apply P.loops.full h hk hL h₂ K₂ Kp
    intro g hg
    have h₁ : δ g = 1 := by rw [P.sign,hg,map_one]
    refine ⟨h₁,ht g hg,?_⟩
    change E.S.mat g = 1
    rw [E.positive g h₁,MonoidHom.comp_apply,hg,map_one,map_one,map_one]
  have hZ := section_at_zero P.section_zero h P.dense P.first P.second
  obtain ⟨t⟩ := targets T M N E hs hp j hc hk hd
    (f := P.atZero.comp J) P.positive
  refine ⟨h,involution_cover H h hZ t (c := P.atZero x) ?_ ?_⟩
  · rw [P.sign,P.proj,hx]
  rw [← map_mul,hi,map_one]


end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.NumberedSimple
section



/-! # Simplicity of the localized auxiliary system after extension of scalars -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Matching CompactSupport
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G : Type w} [Group G]

theorem simple_at_of_fin (e : Fin (n+1) ≃ ι) (r : G →* GLn (n+1) k)
    (h : Reduction.SimpleOver (Reduction.change f r)) :
    SimpleAt f (fun g ↦ renumber k e (r g)) := by
  intro W hW
  let B := LinearEquiv.funCongrLeft L L e.symm
  have hw : ∀ g : G, ∀ x ∈ W.comap B.toLinearMap,
      (Reduction.change f r g).val *ᵥ x ∈ W.comap B.toLinearMap := by
    intro g x hx
    have ha := hW g _ hx
    change (f.mapMatrix (r g).val).submatrix e.symm e.symm *ᵥ (x ∘ e.symm) ∈ W at ha
    rw [submatrix_mulVec_equiv,Equiv.symm_symm,Function.comp_assoc,
      Equiv.symm_comp_self,Function.comp_id] at ha
    exact ha
  rcases h _ hw with hn|hn
  · left
    rw [← Submodule.map_comap_eq_of_surjective (f := B.toLinearMap) B.surjective W,hn,
      Submodule.map_bot]
  right
  apply Submodule.comap_injective_of_surjective (f := B.toLinearMap) B.surjective
  rw [Submodule.comap_top,hn]

universe z
variable [TopologicalSpace G] {Γ : Type z} [Group Γ] [TopologicalSpace Γ]
  {δ : Γ →* ℤ} {D : System δ ι k} {j : G →* Γ} {c : Γ} {e : Fin (n+1) ≃ ι}

theorem EllipticTarget.simple [Finite k] [CharP k p] [Fact p.Prime] (hp : n < p)
    (f : k →+* L) {hn : n < Nat.card k} {U : Γ →* (Two k)ˣ} (T : EllipticTarget e δ U hn)
    (d : Lift D T.S j c) (h : ∀ g, δ (j g) = 1) (hs : Shears (U.comp j)) :
    SimpleAt f (D.mat ∘ j) := by
  haveI := charP_of_injective_ringHom f.injective p
  refine simple_congr (S := T.S.mat ∘ j) d.P d.τ d.matchG ?_
  have ht : T.S.mat ∘ j = fun g ↦ renumber k e (representation n hn (U.comp j g)) :=
    funext fun g ↦ T.positive _ (h g)
  rw [ht]
  exact simple_at_of_fin e ((representation n hn).comp (U.comp j))
    (hs.irreducible hp f hn _ (fun g ↦ ⟨1,by rw [Units.val_one,one_smul]; rfl⟩))


end BUFM.Dwork.Binary

end
end


-- Positive.DyadicCover
section



/-! # The comparison component for the prescribed residual representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)


open Dwork Dwork.Matching
variable {Γ L : Type u} [Group Γ] [Field L] [NumberField L] (t : SignedSource (GK L) (D.conjugate c))
    {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ResidueField U.D.D →+* ResidueField R) (pr : Γ →* GK L)
set_option synthInstance.maxHeartbeats 400000

open Dwork.Matching.Comparison
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2]
    {N : Type u} [Field N] [Algebra L N] {Q : FieldView L N}
    {H : Dwork.Numbers} {e : Rows (D.JAny × Fin n) O ≃ Dwork.Index H.r}
    {s ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] [CharP k ℓ]
    {D₀ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField R)}
    {D₁ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) k}
    {x : GK L}

omit [NumberField M] [NumberField L] in
theorem dyadic_cover (Z : FermatPair e pr Q.emb (component t) D₀ D₁)
    (U₀ : GK L →* (Binary.Two k)ˣ) (hu : IsLocallyConstant U₀)
    (hs : Nat.card (ResidueField U.D.D) = 2^s) (hp : 0 < s)
    (hc : H.n*(2^s-1) ∣ 2^H.d-1) (hk : Nat.card (ResidueField R) = 2^(2*H.d))
    (hL : Nat.card k = ℓ) (hℓ : 2*(H.n+1) < ℓ)
    (K₂ : Kantor (Rows (D.JAny × Fin n) O) (ResidueField R))
    (Kp : PrimeKantor (Rows (D.JAny × Fin n) O) k ℓ)
    (hpr : Continuous pr) (ht : Continuous t.part) (he : IsLocallyConstant t.sign)
    (hx : t.sign x = -1) (hi : x*x = 1) :
    ∃ (a : Fin (2*H.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (hn : 2*H.r+4 < Nat.card k)
      (E : Binary.EllipticTarget a (component (t.pull pr)) (U₀.comp pr) hn),
      let A : Dwork.Matching.Comparison _ _ _ _ := ⟨D₀,Y.want (t.pull pr) f,D₁,E.S⟩
      A.LocallyConstant ∧ Nonempty (A.Cover pr.ker) := by
  have hr : 2*H.r+4 < ℓ := by unfold Dwork.Numbers.n at hℓ; omega
  have hn : 2*H.r+4 < Nat.card k := by rw [hL]; exact hr
  let a := (Fintype.equivFinOfCardEq (rank_eq e)).symm
  have heven : Even (2*H.r+4) := ⟨H.r+2,by omega⟩
  obtain ⟨E⟩ := Binary.elliptic_target hr heven a (component (t.pull pr)) (U₀.comp pr) hn
  obtain ⟨hδ,hw⟩ := Y.pulled_lc t f pr hpr ht he
  refine ⟨a,hn,E,Z.cover _ E hs hp f hc hk (Y.pulled_descends t f pr)
    (Y.pulled_trivial t f pr) hL (by omega) K₂ Kp hδ hw (hu.comp_continuous hpr) (x := x) ?_ hi⟩
  exact congrArg Units.val hx

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.AuxiliaryCyclotomic
section




/-! # Absolute irreducibility over the cyclotomic field after specialization -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Reduction Primes PadicInt
variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N] [Algebra N K]
    [Fact p.Prime]

open Matching
universe z
variable {Γ : Type z} [Group Γ] [TopologicalSpace Γ] {δ : Γ →* ℤ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {e : Fin (n+1) ≃ ι}
    {D : System δ ι k} {j : GK K →* Γ} {c : Γ}

omit [NumberField K] in
theorem EllipticTarget.cyclotomic [Finite k] [CharP k p] (hp : n < p)
    (f : k →+* L) {hn : n < Nat.card k} {U : Γ →* (Two k)ˣ} (T : EllipticTarget e δ U hn)
    (d : Lift D T.S j c) (h : ∀ g, δ (j g) = 1) (hs : CyclotomicConditions p (U.comp j)) :
    SimpleAt f (D.mat ∘ (j.comp (epsBar K p).ker.subtype)) := by
  have hm := d.restrict (epsBar K p).ker.subtype continuous_subtype_val
  exact T.simple hp f hm (fun g ↦ h g.val) hs.shears


end BUFM.Dwork.Binary

end
end


-- Positive.ComparisonPoint
section



/-! # Specialization of the comparison cover along a section of the fundamental group -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable [TopologicalSpace Γ] {B : Type w} [Group B] {pr : Γ →* B}
    {D : Numbers} {M : System δ ι k} {N : System δ ι L}

variable {B' : Type w} [Group B'] [TopologicalSpace B'] {r : B' →* B}
    {G : Type w} [Group G] [TopologicalSpace G] {J : G →* B'}
    {V : A.Cover pr.ker}

structure Cover.Point (V : A.Cover pr.ker) (r : B' →* B) where
  sectionMap : B' →* Γ
  cont : Continuous sectionMap
  square : ∀ g, pr (sectionMap g) = r g
  z : fibre V.x
  fixed : ∀ g, V.H.action (sectionMap g) z = z

theorem Cover.Point.specialize [Nonempty ι] (P : V.Point r)
    (h : A.LocallyConstant) {σ : B →* ℤ} (he : ∀ y, δ y = σ (pr y))
    (hj : Continuous J) (hJ : ∀ g, σ (r (J g)) = 1)
    {x : B'} (hx : σ (r x) = -1) :
    let j := P.sectionMap.comp J
    let c := P.sectionMap x
    Nonempty (Lift A.D A.S j c) ∧ Nonempty (Lift A.E A.T j c) := by
  refine V.specialize h (P.cont.comp hj) ?_ ?_ P.z (fun g ↦ P.fixed _) (P.fixed x)
  · intro g
    rw [he,MonoidHom.comp_apply,P.square,hJ]
  rw [he,P.square,hx]


end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.DyadicSpecialization
section




/-! # Both projective identifications and cyclotomic simplicity over the specialized CM field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)


open Dwork Dwork.Matching
variable {Γ L : Type u} [Group Γ] [Field L] [NumberField L] (t : SignedSource (GK L) (D.conjugate c))
    {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ResidueField U.D.D →+* ResidueField R) (pr : Γ →* GK L)
set_option synthInstance.maxHeartbeats 400000

open Dwork.Matching.Comparison
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2]
    {N : Type u} [Field N] [Algebra L N] {Q : FieldView L N}
    {H : Dwork.Numbers} {e : Rows (D.JAny × Fin n) O ≃ Dwork.Index H.r}
    {s ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] [CharP k ℓ]
    {D₀ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField R)}
    {D₁ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) k}
    {x : GK L}

variable {a : Fin (2*H.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*H.r+4 < Nat.card k} {U₀ : GK L →* (Binary.Two k)ˣ}
    {E : Binary.EllipticTarget a (component (t.pull pr)) (U₀.comp pr) hn}
    {L' K : Type u} [Field L'] [Field K] [Algebra L L'] [Algebra N K]
    [Algebra L' K] {W : FieldView L L'} {Z : FieldView N K} {Q' : FieldView L' K}
    {x' : GK L'}
    {C : (⟨D₀,Y.want (t.pull pr) f,D₁,E.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker}

omit [NumberField M] [NumberField L] [IsTopologicalGroup Γ] [Finite (ResidueField R)]
    [CharP (ResidueField R) 2] in
theorem dyadic_specialize
    (P₀ : C.Point W.emb)
    (lc : (⟨D₀,Y.want (t.pull pr) f,D₁,E.S⟩ : Dwork.Matching.Comparison _ _ _ _).LocallyConstant)
    (hℓ : 2*(H.n+1) < ℓ) (ht : ∀ y, t.sign (Q.emb y) = 1)
    (hx : t.sign x = -1) (he : W.emb x' = x)
    (hq : ∀ g, Q.emb (Z.emb g) = W.emb (Q'.emb g))
    (hd : Binary.CyclotomicConditions ℓ ((U₀.comp Q.emb).comp Z.emb)) :
    let j := P₀.sectionMap.comp Q'.emb
    let y := P₀.sectionMap x'
    Nonempty (Lift D₀ (Y.want (t.pull pr) f) j y) ∧ Nonempty (Lift D₁ E.S j y) ∧
      (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) ∧
      ∀ (B : Type u) [Field B] (b : k →+* B),
        Binary.SimpleAt b (D₁.mat ∘ (j.comp (Binary.epsBar K ℓ).ker.subtype)) := by
  haveI : Nonempty (Rows (D.JAny × Fin n) O) := ⟨a 0⟩
  have hp (g : GK K) : component t (W.emb (Q'.emb g)) = 1 := by
    rw [← hq]; exact congrArg Units.val (ht _)
  have hm : component t (W.emb x') = -1 := by rw [he]; exact congrArg Units.val hx
  obtain ⟨d,⟨d'⟩⟩ := P₀.specialize lc (σ := component t) (fun _ ↦ rfl) Q'.continuous hp hm
  refine ⟨d,⟨d'⟩,hd.excludes,?_⟩
  intro B _ b
  have hl : 2*H.r+4 < ℓ := by unfold Dwork.Numbers.n at hℓ; omega
  apply E.cyclotomic hl b d'
  · intro g
    change component t (pr (P₀.sectionMap (Q'.emb g))) = 1
    rw [P₀.square,hp]
  have her : (U₀.comp pr).comp (P₀.sectionMap.comp Q'.emb) =
      (U₀.comp Q.emb).comp Z.emb := by
    ext g : 1
    simp only [MonoidHom.comp_apply,P₀.square,hq]
  rw [her]
  exact hd

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.PrefixLength
section



/-! # Length of a fundamental translation computed from crossings -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

def initialShift (e : ι ≃o Fin n) (l : ℕ) : Element ι :=
  translation (fun i ↦ if (e i).val < l then 1 else 0)

omit [Fintype ι] in
theorem prefix_cost (e : ι ≃o Fin n) (l : ℕ) (i z : ι) :
    cost (initialShift e l) (i,z) =
      (if (e i).val < l then 1 else 0) * (if ¬ (e z).val < l then 1 else 0) := by
  rw [cost,initialShift,jump_translation]
  split_ifs <;> decide

theorem prefix_length (e : ι ≃o Fin n) (h : l ≤ n) :
    len (initialShift e l) = l*(n-l) := by
  let a (i : ι) := (e i).val < l
  letI : DecidablePred a := fun i ↦ inferInstanceAs (Decidable ((e i).val < l))
  have hc : Fintype.card {i // a i} = l :=
    (Fintype.card_congr (fineLeft e h)).trans (Fintype.card_fin _)
  have hi : Fintype.card ι = n :=
    (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin _)
  rw [len,Fintype.sum_prod_type]
  simp only [prefix_cost,← mul_sum,← sum_mul]
  change (∑ i, if a i then 1 else 0) * (∑ i, if ¬ a i then 1 else 0) = _
  rw [sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,← Fintype.card_subtype,
    ← Fintype.card_subtype,Fintype.card_subtype_compl,hc,hi]

theorem prefix_degree [Fintype J] [DecidableEq J] (q : J → ℕ) (k : J)
    (e : ι ≃o Fin n) (h : l ≤ n) :
    degree q (Pi.mulSingle k (initialShift e l)) = q k ^ (l*(n-l)) := by
  rw [degree,prod_eq_single k]
  · rw [Pi.mulSingle_eq_same,prefix_length _ h]
  · intro i _ hi
    rw [Pi.mulSingle_eq_of_ne hi]
    have hz : len (1 : Element ι) = 0 := by
      change len (translation 0 : Element ι) = 0
      simp [len,cost,jump_translation]
    rw [hz,pow_zero]
  · exact fun hn ↦ False.elim (hn (mem_univ _))

end BUFM.Control.Panel

end
end


-- Positive.ProductPolynomials
section



/-! # Characteristic polynomials of sums of blocks of unequal ranks -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

variable {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

def partIndex (d : A → ℕ) (i : A) : Fin (d i) ≃ {x : Index d // x.fst = i} := by
  let f : Fin (d i) → {x : Index d // x.fst = i} := fun z ↦ ⟨⟨i,z⟩,rfl⟩
  exact Equiv.ofBijective f ⟨fun x y e ↦ eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2,
    by rintro ⟨⟨k,z⟩,rfl⟩; exact ⟨z,rfl⟩⟩

theorem charpoly_submatrix {β : Type*} [Fintype β] [DecidableEq β]
    (e : ι ≃ β) (M : Matrix β β F) :
    (M.submatrix e e).charpoly = M.charpoly :=
  charpoly_reindex e.symm M

theorem charpoly_blocks (M : Blocks d F) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hb := blockTriangular_blockDiagonal' M
  rw [charpoly,hb.charmatrix.det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← charmatrix_toSquareBlock,← charpoly,← charpoly_submatrix (partIndex d i)]
  congr 1
  ext j k
  exact blockDiagonal'_apply_eq M i j k

end BUFM.Isobaric

end
end


-- Positive.StringPolynomials
section



/-! # Euler polynomials of the corrected discrete strings -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

theorem charpoly_string (M : Fin b → Matrix ι ι F) :
    (blockDiagonal M).charpoly = ∏ j, (M j).charpoly := by
  have h : (blockDiagonal M).charmatrix =
      blockDiagonal (fun k ↦ (M k).charmatrix) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases he : j = l
    · subst l
      by_cases e : i = k
      · subst k; simp [charmatrix_apply_eq]
      · simp [charmatrix_apply_ne _ _ _ (show (i,j) ≠ (k,j) by simp [e]),
          charmatrix_apply_ne _ i k e]
    simp [charmatrix_apply_ne _ _ _ (show (i,j) ≠ (k,l) by simp [he]),
      blockDiagonal_apply_ne _ _ _ he]
  rw [charpoly,h,det_blockDiagonal]
  rfl

theorem equal_scale {M N : Matrix ι ι F} (h : M.charpoly = N.charpoly) (x : Fˣ) :
    (x.val • M).charpoly = (x.val • N).charpoly := by
  ext i
  apply mul_right_cancel₀ (pow_ne_zero i x.ne_zero)
  rw [← comp_C_mul_X_coeff,← comp_C_mul_X_coeff,Spherical.scaled_poly,Spherical.scaled_poly,h]

theorem charpoly_speh (ε : G →* Fˣ) (r : G →* Matrix ι ι F) (b : ℕ) (g : G) :
    (speh b ε r g).charpoly = ∏ j : Fin b, ((ε g ^ j.val).val • r g).charpoly := by
  simp only [speh,string,tensor,values,MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.pow_apply]
  exact charpoly_string _

variable {A : Type u} [Fintype A] [DecidableEq A] {d l : A → ℕ}
    {s : ∀ a, G →* Matrix (Fin (d a)) (Fin (d a)) F} {ψ : A → G →* Fˣ}

theorem charpoly_sum (e : ι ≃ Index d) (g : G) :
    (orthogonal e s g).charpoly = ∏ i, (s i g).charpoly :=
  (charpoly_submatrix e (blockDiagonal' (fun i ↦ s i g))).trans (charpoly_blocks _)

theorem charpoly_discrete (e : ι ≃ Index (fun a ↦ d a * l a)) (g : G) :
    (discrete ε s ψ l e g).charpoly =
      ∏ i, ∏ j : Fin (l i), ((ε g ^ j.val).val • ((ψ i g).val • s i g)).charpoly := by
  rw [discrete,charpoly_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change ((Matrix.reindex finProdFinEquiv finProdFinEquiv)
    (speh (l i) ε (tensor (values (ψ i)) (s i)) g)).charpoly = _
  rw [charpoly_reindex,charpoly_speh]
  rfl

end BUFM.Isobaric

end
end


-- Positive.ArrangeStrings
section



/-! # Ordering the Satake roots using the cuspidal and string indices -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

variable {A : Type u} [Fintype A] [DecidableEq A] {d l : A → ℕ}
    {s : ∀ a, G →* Matrix (Fin (d a)) (Fin (d a)) F} {ψ : A → G →* Fˣ}
    {e : ι ≃ Index (fun i ↦ d i * l i)}

def segment (v : Fin b → Fin a → F) (i : Fin (a*b)) :=
  let u := finProdFinEquiv.symm i
  v u.2 u.1

theorem segment_poly (v : Fin b → Fin a → F) :
    (diagonal (segment v)).charpoly = ∏ j, (diagonal (v j)).charpoly := by
  have h := charpoly_string (fun j ↦ diagonal (v j))
  rw [blockDiagonal_diagonal] at h
  rw [← h]
  have s := charpoly_submatrix finProdFinEquiv.symm
    (diagonal fun i : Fin a × Fin b ↦ v i.2 i.1)
  rw [submatrix_diagonal_equiv] at s
  exact s

def arrange (e : ι ≃ Index (fun i ↦ d i * l i))
    (x : ∀ i, Fin (l i) → Fin (d i) → F) (k : ι) :=
  segment (x (e k).1) (e k).2

theorem arrange_poly (e : ι ≃ Index (fun i ↦ d i * l i))
    (x : ∀ i, Fin (l i) → Fin (d i) → F) :
    (diagonal (arrange e x)).charpoly = ∏ i, ∏ j, (diagonal (x i j)).charpoly := by
  have h := charpoly_blocks (d:=fun i ↦ d i*l i) (fun i ↦ diagonal (segment (x i)))
  rw [blockDiagonal'_diagonal] at h
  simp_rw [segment_poly] at h
  have s := charpoly_submatrix e
    (diagonal fun i : Index (fun j ↦ d j*l j) ↦ segment (x i.fst) i.snd)
  rw [submatrix_diagonal_equiv] at s
  exact s.trans h

theorem arrange_scale (z : F) (e : ι ≃ Index (fun i ↦ d i * l i))
    (x : ∀ i, Fin (l i) → Fin (d i) → F) :
    (z • diagonal (arrange e x)).charpoly = ∏ i, ∏ j, (z • diagonal (x i j)).charpoly := by
  simp_rw [← diagonal_smul]
  exact arrange_poly e (fun i j ↦ z • x i j)

end BUFM.Isobaric

end
end


-- Positive.SatakeShift
section


/-! # Cancellation of the auxiliary angular characters in each local string -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

def stringScalar (b : ℕ) (j : Fin b) (w : Fˣ) :=
  w ^ ((b : ℤ)-1-2*j.val)

def correcting (a b N : ℕ) (w c : Fˣ) := c⁻¹ * (w ^ twiceShift a b N)⁻¹

theorem recombine (ha : 0 < a) (hn : 0 < N) (w c : Fˣ) (j : Fin b) :
    (w^2)⁻¹ ^ j.val * (correcting a b N w c * (w^(a-1) * c)) =
    w^(N-1) * stringScalar b j w := by
  unfold correcting stringScalar
  rw [show c⁻¹ * (w ^ twiceShift a b N)⁻¹ * (w^(a-1) * c) =
      (w ^ twiceShift a b N)⁻¹ * w^(a-1) by
        rw [mul_comm (w^(a-1)) c,mul_assoc,mul_left_comm _ c,← mul_assoc,inv_mul_cancel,one_mul]]
  rw [shift,← zpow_natCast w (a-1),← zpow_natCast w (N-1),
      ← zpow_natCast ((w^2)⁻¹) j.val,← zpow_natCast w 2,← zpow_neg w,← zpow_mul,
      ← zpow_neg w,← zpow_add,← zpow_add,← zpow_add]
  congr 1
  omega

def localString (b : ℕ) (w : Fˣ) (x : Fin a → F) (j : Fin b) :=
  (stringScalar b j w).val • x

theorem root_shift (ha : 0 < a) (hn : 0 < N) (w c : Fˣ) (j : Fin b)
    (M : Matrix (Fin a) (Fin a) F) (x : Fin a → F)
    (hm : M.charpoly = ((w^(a-1)*c).val • diagonal x).charpoly) :
    (((w^2)⁻¹^j.val).val • ((correcting a b N w c).val • M)).charpoly =
      (w.val^(N-1) • diagonal (localString b w x j)).charpoly := by
  rw [equal_scale (equal_scale hm _ ) _,localString,diagonal_smul,smul_smul,smul_smul,smul_smul]
  rw [← Units.val_mul,← Units.val_mul,← Units.val_pow_eq_pow_val,← Units.val_mul]
  rw [mul_assoc]
  congr 2
  exact congrArg Units.val (recombine ha hn w c j)

end BUFM.Isobaric

end
end


-- Positive.SphericalString
section



/-! # Recovering the good spherical polynomial from the individual cuspidal normalizations -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

variable {A : Type u} [Fintype A] [DecidableEq A] {d l : A → ℕ}
    {s : ∀ a, G →* Matrix (Fin (d a)) (Fin (d a)) F} {ψ : A → G →* Fˣ}
    {e : ι ≃ Index (fun i ↦ d i * l i)}

variable {w : Fˣ} {g : G} {U : GL ι F} {q : ℕ} {T : ℕ → F}
    {x : ∀ i, Fin (d i) → F}

def orderedRoots (e : ι ≃ Index (fun i ↦ d i * l i))
    (w : Fˣ) (x : ∀ i, Fin (d i) → F) : ι → F :=
  arrange e (fun i ↦ localString (l i) w (x i))

theorem string_parameter (ha : ∀ i, 0 < d i) (hn : 0 < Fintype.card ι)
    (hi : ε g = (w^2)⁻¹)
    (hc : ∀ i, ∃ c : Fˣ,
      (s i g).charpoly = ((w^(d i-1)*c).val • diagonal (x i)).charpoly ∧
      ψ i g = correcting (d i) (l i) (Fintype.card ι) w c) :
    (discrete ε s ψ l e g).charpoly =
      (w.val^(Fintype.card ι-1) • diagonal (orderedRoots e w x)).charpoly := by
  rw [charpoly_discrete,orderedRoots,arrange_scale]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨c,hm,hc⟩ := hc i
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hc,hi]
  exact root_shift (ha i) hn w c j _ _ hm

def sphericalValues (w : Fˣ) (z : ι → F) (j : ℕ) :=
  w.val^(j*(Fintype.card ι-j)) * (Finset.univ.val.map z).esymm j

theorem has_parameter (ha : ∀ i, 0 < d i) (hn : 0 < Fintype.card ι)
    (hi : ε g = (w^2)⁻¹) (hq : w.val^2 = (q : F))
    (hc : ∀ i, ∃ c : Fˣ,
      (s i g).charpoly = ((w^(d i-1)*c).val • diagonal (x i)).charpoly ∧
      ψ i g = correcting (d i) (l i) (Fintype.card ι) w c)
    (ht : ∀ j, 0 < j → j ≤ Fintype.card ι → T j = sphericalValues w (orderedRoots e w x) j)
    (he : r = tensor (values ξ) (basis U (discrete ε s ψ l e))) :
    Spherical.Parameter q (r g) T (ξ g).val := by
  refine ⟨w.val,orderedRoots e w x,w.ne_zero,hq,?_,ht⟩
  have hs := string_parameter (e:=e) ha hn hi hc
  rw [he]
  change ((ξ g).val • (U.val * discrete ε s ψ l e g * U.inv)).charpoly = _
  have hd := (Discriminant.poly_conj U _).trans hs
  rw [equal_scale hd (ξ g),smul_smul]

end BUFM.Isobaric

end
end
