module

public import QD.Lib.Approx
public import QD.Statements.M2.M2Inverses
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Library: A band approximation of a normalized inverse (Lemma 7.10, Step 1)

(6.33) applied to a site matrix which after scalar normalization is bounded with its inverse
(proof of Lemma 7.10), with the degree chosen as a multiple of `1 + log W` by the caller.

Moved unchanged from `Proofs/M2Locality/Inverse.lean` (Lemma 7.10; also used for `M3LocderivClaim`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Locality

open QD.Lib.Approx

/-- A site matrix read as an orbital matrix with one orbital. -/
def toOrb (Λ : Finset (Fin 3 → ℤ)) : StarAlgEquiv ℂ (Matrix Λ Λ ℂ) (Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) :=
  { Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodUnique Λ (Fin 1)).symm with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }

lemma norm_toOrb {Λ : Finset (Fin 3 → ℤ)} (Z : Matrix Λ Λ ℂ) : ‖toOrb Λ Z‖ = ‖Z‖ :=
  StarAlgEquiv.norm_map (toOrb Λ) Z

lemma toOrb_inv {Λ : Finset (Fin 3 → ℤ)} (Z : Matrix Λ Λ ℂ) : (toOrb Λ Z)⁻¹ = toOrb Λ Z⁻¹ :=
  Matrix.inv_reindex _ _ Z

lemma toOrb_polyInverse {Λ : Finset (Fin 3 → ℤ)} (β : ℂ) (k : ℕ) (Z : Matrix Λ Λ ℂ) :
    polyInverse β k (toOrb Λ Z) = toOrb Λ (polyInverse β k Z) := by
  simp only [polyInverse, ← Matrix.star_eq_conjTranspose, map_smul, map_sum, map_mul, map_pow, map_sub, map_one, map_star]

lemma orbHasRange_toOrb {Λ : Finset (Fin 3 → ℤ)} {w : ℝ} {Z : Matrix Λ Λ ℂ} (h : Rng id w Z) : OrbHasRange w (toOrb Λ Z) := by
  intro x y hxy
  ext a b
  exact by_contra fun h0 => not_le.2 hxy (h x y h0)

lemma rng_of_orbHasRange_toOrb {Λ : Finset (Fin 3 → ℤ)} {w : ℝ} {Z : Matrix Λ Λ ℂ} (h : OrbHasRange w (toOrb Λ Z)) :
    Rng id w Z := by
  intro x y hxy
  by_contra h0
  exact hxy (congrFun (congrFun (h x y (not_le.1 h0)) 0) 0)

theorem ap_inverse (hInv : QD.M2Inverses.Stmt) (A : ℝ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ W δ : ℝ, 2 ≤ W → 0 ≤ δ → δ ≤ 1 → ∀ (Λ : Finset (Fin 3 → ℤ)), Nonempty Λ →
      ∀ (Z : Matrix Λ Λ ℂ) (N k kd : ℕ) (w : ℝ), 0 ≤ w → Ap W δ opn (Rng id w) N Z → IsUnit Z → ‖Z⁻¹‖ ≤ W ^ k →
      (∃ l : ℝ, 0 < l ∧ ‖((l⁻¹ : ℝ) : ℂ) • Z‖ ≤ A ∧ ‖((l : ℝ) : ℂ) • Z⁻¹‖ ≤ A) → W ^ (N + k + m) * δ ≤ 1 → 1 ≤ kd →
      Real.exp (-(c * kd)) ≤ δ → Ap W δ opn (Rng id ((2 * kd + 1) * w)) (N + 2 * k + m) Z⁻¹ := by
  have hA0 : (0 : ℝ) < A := by linarith
  obtain ⟨β₀, c, C, ε₀, -, hc, hC, hε₀, H⟩ := hInv.2 (2 * A) (by linarith)
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, A * C * (A + 1) ≤ (2 : ℝ) ^ m ∧ A / ε₀ ≤ (2 : ℝ) ^ m := by
    have h2 : ∀ x : ℝ, x ≤ 2 ^ ⌈x⌉₊ := fun x =>
      (Nat.le_ceil x).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    refine ⟨max ⌈A * C * (A + 1)⌉₊ ⌈A / ε₀⌉₊, (h2 _).trans ?_, (h2 _).trans ?_⟩
    · exact pow_le_pow_right₀ one_le_two (le_max_left _ _)
    · exact pow_le_pow_right₀ one_le_two (le_max_right _ _)
  refine ⟨c, hc, m + 1, fun W δ hW hδ hδ1 Λ _ Z N k kd w hw hZ hu hinv ⟨l, hl, hl1, hl2⟩ hsmall hkd hexp => ?_⟩
  have hW0 : ∀ n : ℕ, 0 ≤ W ^ n := fun n => pow_nonneg (by linarith) _
  have hW1 : (1 : ℝ) ≤ W := by linarith
  have h2W : ∀ n : ℕ, (2 : ℝ) ^ n ≤ W ^ n := fun n => pow_le_pow_left₀ (by norm_num) hW _
  obtain ⟨-, Z', hZ'r, -, hZ'e⟩ := hZ
  rw [opn_apply] at hZ'e
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).1 hu
  have hZZ : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z hdet
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hli : (0 : ℝ) ≤ l⁻¹ := (inv_pos.2 hl).le
  have hnl : ‖((l⁻¹ : ℝ) : ℂ)‖ = l⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hli]
  have hlinv : l⁻¹ ≤ A * W ^ k := by
    have e : ((l⁻¹ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) = (((l⁻¹ : ℝ) : ℂ) • Z) * Z⁻¹ := by rw [Matrix.smul_mul, hZZ]
    have h := congrArg norm e
    rw [norm_smul, hnl, norm_one, mul_one] at h
    rw [h]
    exact (norm_mul_le _ _).trans (mul_le_mul hl1 hinv (norm_nonneg _) hA0.le)
  set Zn : Matrix Λ Λ ℂ := ((l⁻¹ : ℝ) : ℂ) • Z with hZn
  set Zbn : Matrix Λ Λ ℂ := ((l⁻¹ : ℝ) : ℂ) • Z' with hZbn
  have hZninv : Zn⁻¹ = (l : ℂ) • Z⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hZn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZZ, Complex.ofReal_inv, inv_mul_cancel₀ hl0, one_smul]
  have hZnu : IsUnit Zn := by
    refine (Matrix.isUnit_iff_isUnit_det Zn).2 (Matrix.isUnit_det_of_right_inverse (B := (l : ℂ) • Z⁻¹) ?_)
    rw [hZn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZZ, Complex.ofReal_inv, inv_mul_cancel₀ hl0, one_smul]
  set ε : ℝ := A * W ^ (k + N) * δ with hε
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg hA0.le (hW0 _)) hδ
  have hεε : ε ≤ ε₀ := by
    have h1 : A / ε₀ * W ^ (k + N) * δ ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ) hsmall
      refine (mul_le_mul_of_nonneg_right (hm2.trans (h2W m)) (hW0 _)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ hW1 (by omega)
    have e : ε = ε₀ * (A / ε₀ * W ^ (k + N) * δ) := by
      rw [hε]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right hε₀.le h1
  have herr : ‖Zn - Zbn‖ ≤ ε := by
    rw [hZn, hZbn, ← smul_sub, norm_smul, hnl]
    refine (mul_le_mul hlinv hZ'e (norm_nonneg _) (mul_nonneg hA0.le (hW0 _))).trans_eq ?_
    rw [hε, pow_add]
    ring
  have hsum : ‖toOrb Λ Zn‖ + ‖(toOrb Λ Zn)⁻¹‖ ≤ 2 * A := by
    rw [toOrb_inv, norm_toOrb, norm_toOrb, hZninv, two_mul]
    exact add_le_add hl1 hl2
  have hsub : ‖toOrb Λ Zn - toOrb Λ Zbn‖ ≤ ε := by rwa [← map_sub, norm_toOrb]
  obtain ⟨h1, h2⟩ := H ε hε0 hεε kd hkd w hw Λ 1 (toOrb Λ Zn) (toOrb Λ Zbn) (hZnu.map (toOrb Λ)) hsum
    (orbHasRange_toOrb (hZ'r.smul _)) hsub
  rw [toOrb_polyInverse, toOrb_inv] at h1
  rw [toOrb_polyInverse] at h2
  set Pl : Matrix Λ Λ ℂ := polyInverse (β₀ : ℂ) kd Zbn with hPl
  have h1' : ‖Zn⁻¹ - Pl‖ ≤ C * (ε + Real.exp (-(c * kd))) := by
    have e : matOpNorm (toOrb Λ Zn⁻¹ - toOrb Λ Pl) = ‖Zn⁻¹ - Pl‖ := by
      rw [← map_sub]
      exact norm_toOrb _
    rwa [e] at h1
  have hsub' : Z⁻¹ - ((l⁻¹ : ℝ) : ℂ) • Pl = ((l⁻¹ : ℝ) : ℂ) • (Zn⁻¹ - Pl) := by
    rw [smul_sub, hZninv, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hl0, one_smul]
  have herr2 : ‖Z⁻¹ - ((l⁻¹ : ℝ) : ℂ) • Pl‖ ≤ W ^ (N + 2 * k + m) * δ := by
    rw [hsub', norm_smul, hnl]
    have h3 : ‖Zn⁻¹ - Pl‖ ≤ C * ((A + 1) * W ^ (k + N) * δ) := by
      refine h1'.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      have h4 : δ ≤ W ^ (k + N) * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hW1)
      have e : (A + 1) * W ^ (k + N) * δ = ε + W ^ (k + N) * δ := by
        rw [hε]
        ring
      rw [e]
      exact add_le_add le_rfl (hexp.trans h4)
    refine (mul_le_mul hlinv h3 (norm_nonneg _) (mul_nonneg hA0.le (hW0 _))).trans ?_
    have e : A * W ^ k * (C * ((A + 1) * W ^ (k + N) * δ)) = A * C * (A + 1) * (W ^ k * W ^ (k + N)) * δ := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hδ
    refine (mul_le_mul_of_nonneg_right (hm1.trans (h2W m)) (mul_nonneg (hW0 _) (hW0 _))).trans_eq ?_
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hpow : W ^ (N + 2 * k + m) ≤ W ^ (N + 2 * k + (m + 1)) := pow_le_pow_right₀ hW1 (by omega)
  have hk : W ^ k ≤ W ^ (N + 2 * k + m) := pow_le_pow_right₀ hW1 (by omega)
  refine ⟨?_, ((l⁻¹ : ℝ) : ℂ) • Pl, ?_, ?_, ?_⟩
  · exact hinv.trans (hk.trans hpow)
  · have h := (rng_of_orbHasRange_toOrb h2).smul ((l⁻¹ : ℝ) : ℂ)
    exact h
  · rw [opn_apply]
    have h5 : ‖((l⁻¹ : ℝ) : ℂ) • Pl‖ ≤ ‖Z⁻¹‖ + ‖Z⁻¹ - ((l⁻¹ : ℝ) : ℂ) • Pl‖ := norm_le_norm_add_norm_sub _ _
    have h6 : W ^ (N + 2 * k + m) * δ ≤ W ^ (N + 2 * k + m) := mul_le_of_le_one_right (hW0 _) hδ1
    have h7 := two_pow_le hW (M := N + 2 * k + (m + 1)) (a := N + 2 * k + m) (by omega)
    linarith
  · rw [opn_apply]
    exact herr2.trans (mul_le_mul_of_nonneg_right hpow hδ)

end QD.Lib.Locality
