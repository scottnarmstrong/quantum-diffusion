module

public import QD.Defs.M11.Fields
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Library: the differences and the functions of `𝓛` as elements of the group algebra `ℝ[ℤ³]`

For an action `sh` of `ℤ³` on a set, the differences `∂_j`, `∂*_j`, `𝓛 = ∑_j ∂*_j ∂_j`, `Φ_R(𝓛)` and `Υ_R(𝓛)` are the
images of fixed elements of `ℝ[ℤ³]` under one algebra map (`actHom`), so that identities between them (§16.6, "commuting
the shifts") are identities in a commutative algebra.
-/

@[expose] public section

open Polynomial

namespace QD.Lib.M11CorrectorFields

/-- The group algebra `ℝ[ℤ³]`. -/
abbrev Grp : Type :=
  AddMonoidAlgebra ℝ Site

/-- The difference `∂_j`. -/
noncomputable def dF (j : Fin 3) : Grp :=
  AddMonoidAlgebra.single (coordVec j) 1 - 1

/-- The adjoint difference `∂*_j`. -/
noncomputable def dB (j : Fin 3) : Grp :=
  AddMonoidAlgebra.single (-coordVec j) 1 - 1

/-- `𝓛 = ∂*∂`. -/
noncomputable def lap : Grp :=
  ∑ j, dB j * dF j

/-- The kernel of `Φ_R(𝓛)`. -/
noncomputable def kPhi (R : ℕ) : Grp :=
  aeval lap (phiRPoly R)

/-- The kernel of `Υ_R(𝓛)`. -/
noncomputable def kUps (R : ℕ) : Grp :=
  aeval lap (upsilonRPoly R)

/-- `Υ_R(𝓛) 𝓛 = 1 - Φ_R(𝓛)`. -/
lemma kUps_mul_lap {R : ℕ} (h0 : (phiRPoly R).eval 0 = 1) : kUps R * lap = 1 - kPhi R := by
  have h : upsilonRPoly R * X = 1 - phiRPoly R := by
    have h1 := divX_mul_X_add (1 - phiRPoly R)
    rwa [coeff_zero_eq_eval_zero, eval_sub, eval_one, h0, sub_self, map_zero, add_zero] at h1
  have h2 := congrArg (aeval lap) h
  rwa [map_mul, aeval_X, map_sub, map_one] at h2

variable {α : Type*} {sh : Site → α → α}

/-- The action of `ℝ[ℤ³]` on functions by the translations. -/
noncomputable def actHom (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x) :
    AlgHom ℝ Grp (Module.End ℝ (α → ℝ)) :=
  AddMonoidAlgebra.lift ℝ (Module.End ℝ (α → ℝ)) Site
    { toFun := fun z => LinearMap.funLeft ℝ ℝ (sh z.toAdd)
      map_one' := by
        refine LinearMap.ext fun f => funext fun x => ?_
        change f (sh 0 x) = f x
        rw [h0]
      map_mul' := fun z z' => by
        refine LinearMap.ext fun f => funext fun x => ?_
        change f (sh (z.toAdd + z'.toAdd) x) = f (sh z'.toAdd (sh z.toAdd x))
        rw [hadd, add_comm] }

variable (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x)

lemma actHom_apply (a : Grp) (f : α → ℝ) (x : α) :
    actHom h0 hadd a f x = ∑ z ∈ a.coeff.support, a.coeff z * f (sh z x) := by
  rw [actHom, AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
  rfl

lemma actHom_single (z : Site) (c : ℝ) (f : α → ℝ) (x : α) :
    actHom h0 hadd (AddMonoidAlgebra.single z c) f x = c * f (sh z x) := by
  rw [actHom, AddMonoidAlgebra.lift_single]
  rfl

lemma actHom_dF (j : Fin 3) (f : α → ℝ) (x : α) : actHom h0 hadd (dF j) f x = f (sh (coordVec j) x) - f x := by
  rw [dF, map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, actHom_single, one_mul, Module.End.one_apply]

lemma actHom_dB (j : Fin 3) (f : α → ℝ) (x : α) : actHom h0 hadd (dB j) f x = f (sh (-coordVec j) x) - f x := by
  rw [dB, map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, actHom_single, one_mul, Module.End.one_apply]

lemma fieldGrad_eq (f : α → ℝ) (x : α) (j : Fin 3) : fieldGrad sh f x j = actHom h0 hadd (dF j) f x :=
  (actHom_dF h0 hadd j f x).symm

lemma fieldDiv_eq (v : α → Fin 3 → ℝ) : fieldDiv sh v = ∑ j, actHom h0 hadd (dB j) fun y => v y j := by
  funext x
  rw [Finset.sum_apply]
  change ∑ j, (v (sh (-coordVec j) x) j - v x j) = _
  exact Finset.sum_congr rfl fun j _ => (actHom_dB h0 hadd j (fun y => v y j) x).symm

lemma fieldLap_eq : fieldLap sh = actHom h0 hadd lap := by
  refine LinearMap.ext fun f => ?_
  have e : (fun j => fun y => fieldGrad sh f y j) = fun j => actHom h0 hadd (dF j) f :=
    funext fun j => funext fun y => fieldGrad_eq h0 hadd f y j
  change fieldDiv sh (fieldGrad sh f) = actHom h0 hadd lap f
  rw [fieldDiv_eq h0 hadd, lap, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Module.End.mul_apply, congrFun e j]

lemma phiROp_eq (R : ℕ) : phiROp sh R = actHom h0 hadd (kPhi R) := by
  rw [phiROp, fieldLap_eq h0 hadd, kPhi, aeval_algHom_apply]

lemma upsilonROp_eq (R : ℕ) : upsilonROp sh R = actHom h0 hadd (kUps R) := by
  rw [upsilonROp, fieldLap_eq h0 hadd, kUps, aeval_algHom_apply]

/-- The edge components of `𝒫_R`: `∂_i Υ_R(𝓛) ∑_j ∂*_j`. -/
lemma projR_some (R : ℕ) (p : EdgeScalarField α) (x : α) (i : Fin 3) :
    projR sh R p x (some i) =
      actHom h0 hadd (dF i * kUps R) (∑ j, actHom h0 hadd (dB j) fun y => p y (some j)) x := by
  change fieldGrad sh (upsilonROp sh R (fieldDiv sh fun y j => p y (some j))) x i = _
  rw [fieldGrad_eq h0 hadd, upsilonROp_eq h0 hadd, fieldDiv_eq h0 hadd, map_mul, Module.End.mul_apply]

/-! ### The sum of the coefficients -/

/-- The augmentation `ℝ[ℤ³] → ℝ`, the sum of the coefficients. -/
noncomputable def aug : AlgHom ℝ Grp ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ Site 1

lemma aug_apply (a : Grp) : aug a = ∑ z ∈ a.coeff.support, a.coeff z := by
  rw [aug, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

lemma aug_single (z : Site) (c : ℝ) : aug (AddMonoidAlgebra.single z c) = c := by
  rw [aug, AddMonoidAlgebra.lift_single]
  simp

lemma aug_dF (j : Fin 3) : aug (dF j) = 0 := by
  rw [dF, map_sub, map_one, aug_single, sub_self]

lemma aug_lap : aug lap = 0 := by
  rw [lap, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_mul, aug_dF, mul_zero]

/-- The coefficients of `Φ_R(𝓛)` add up to `Φ_R(0) = 1`. -/
lemma sum_coeff_kPhi {R : ℕ} (h0 : (phiRPoly R).eval 0 = 1) : ∑ z ∈ (kPhi R).coeff.support, (kPhi R).coeff z = 1 := by
  rw [← aug_apply, kPhi, ← aeval_algHom_apply, aug_lap, ← h0]
  exact aeval_algebraMap_apply_eq_algebraMap_eval (0 : ℝ) (phiRPoly R)

/-! ### The bounds on `Φ_R` (moved from the proof of Lemma 16.8) -/

lemma abs_sin_natCast_mul_le (n : ℕ) (θ : ℝ) : |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add_one, add_mul, one_mul, Real.sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `0 ≤ Φ_R ≤ 1` and `Φ_R(t) ≤ (12/(R² t))²` (§16.6). -/
lemma phiR_bounds {R : ℕ} (hR : 2 ≤ R) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 12) :
    0 ≤ phiR R t ∧ phiR R t ≤ 1 ∧ (0 < t → phiR R t ≤ (12 / ((R : ℝ) ^ 2 * t)) ^ 2) := by
  rcases ht0.eq_or_lt with rfl | hpos
  · rw [phiR, ite_eq_left rfl]
    exact ⟨zero_le_one, le_rfl, fun h => (lt_irrefl _ h).elim⟩
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  set s : ℝ := √(t / 12) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hs2 : s ^ 2 = t / 12 := Real.sq_sqrt (by positivity)
  set w : ℝ := Real.sin (R * Real.arcsin s) with hw
  have hw1 : |w| ≤ R * s := by
    have h := abs_sin_natCast_mul_le R (Real.arcsin s)
    rwa [Real.sin_arcsin (by linarith) hs1, abs_of_pos hs0] at h
  have he : phiR R t = (|w| / (R * s)) ^ 4 := by
    rw [phiR, ite_eq_right hpos.ne', ← hs, ← hw, div_pow, div_pow, Even.pow_abs (by decide)]
  have hRs : 0 < (R : ℝ) * s := mul_pos hR0 hs0
  refine ⟨?_, ?_, fun _ => ?_⟩
  · rw [he]
    positivity
  · rw [he]
    exact pow_le_one₀ (by positivity) ((div_le_one hRs).2 hw1)
  · have h1 : (12 / ((R : ℝ) ^ 2 * t)) ^ 2 = (1 / (R * s)) ^ 4 := by
      rw [show t = 12 * s ^ 2 by rw [hs2]; ring]
      field_simp
    rw [he, h1]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hRs.le

end QD.Lib.M11CorrectorFields
