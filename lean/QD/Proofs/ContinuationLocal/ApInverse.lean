module

public import QD.Lib.Approx
public import QD.Lib.PolyInverse
public import QD.Lib.Walk

/-!
# Lemma 11.3: band approximation of a bounded inverse

Step 4: for an invertible `Y` with `‖Y‖ + ‖Y⁻¹‖ ≤ C`, replace `Y` by its band approximation
and approximate the inverse of the replacement by `b∑_{j<k}(1 - bY^*Y)^jY^*`. The error is a constant times the original error
plus `(1 - c)^k`, and the width grows by the factor `2k + 1`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx QD.Lib.PolyInverse

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {n : Type*} [Fintype n] [DecidableEq n] {pos : n → Λ}

omit [Fintype n] [DecidableEq n] in
lemma rng_zero {w : ℝ} : Rng pos w (0 : Matrix n n ℂ) := fun _ _ h => absurd rfl h

/-- The truncated series of a band matrix is a band matrix of width `(2k + 1)` times as large. -/
lemma rng_polyInverse {w : ℝ} (hw : 0 ≤ w) (β : ℂ) (k : ℕ) {Zb : Matrix n n ℂ} (h : Rng pos w Zb) :
    Rng pos ((2 * k + 1) * w) (polyInverse β k Zb) := by
  have hs : Rng pos w Zbᴴ := h.conjTranspose
  have hT : Rng pos (2 * w) (1 - β • (Zbᴴ * Zb)) :=
    (Rng.one (by linarith)).add ((hs.mul h (by linarith)).smul β |>.neg)
  have hpow : ∀ j : ℕ, Rng pos (2 * j * w) ((1 - β • (Zbᴴ * Zb)) ^ j) := by
    intro j
    induction j with
    | zero => simpa using (Rng.one (pos := pos) (n := n) (le_refl (0 : ℝ)))
    | succ j ih =>
      rw [pow_succ]
      exact ih.mul hT (by push_cast; linarith)
  refine Rng.smul β ?_
  refine Finset.sum_induction _ (Rng pos ((2 * k + 1) * w)) (fun _ _ ha hb => ha.add hb) rng_zero ?_
  intro j hj
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
  exact (hpow j).mul hs (by nlinarith)

/-- The band approximation of a bounded inverse. -/
lemma ap_inv {W δ w C : ℝ} {N N' k : ℕ} {Z : Matrix n n ℂ} (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hZ : Ap W δ opn (Rng pos w) N Z) (hu : IsUnit Z) (hC : 1 ≤ C) (hZn : ‖Z‖ ≤ C) (hZi : ‖Z⁻¹‖ ≤ C)
    (hsmall : C * (W ^ N * δ) ≤ 1 / 2) (hk1 : 1 ≤ k) (hk : (1 - ((C + 1) ^ 2 * (2 * C) ^ 2)⁻¹) ^ k ≤ δ)
    (hN' : 2 * C ^ 2 * W ^ N + 4 * C + 1 ≤ W ^ N') :
    Ap W δ opn (Rng pos ((2 * k + 1) * w) ) N' Z⁻¹ := by
  obtain ⟨-, Zb, hZbR, -, hZb⟩ := hZ
  change ‖Z - Zb‖ ≤ W ^ N * δ at hZb
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = W ^ N * δ := ⟨_, rfl⟩
  rw [← hε] at hZb
  have hWN : 1 ≤ W ^ N := one_le_pow₀ (by linarith)
  have hε0 : 0 ≤ ε := by rw [hε]; exact mul_nonneg (by linarith) hδ
  have hCε : C * ε ≤ 1 / 2 := by rw [hε]; exact hsmall
  have hCW : 1 ≤ C * W ^ N := one_le_mul_of_one_le_of_one_le hC hWN
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : 1 * δ ≤ C * W ^ N * δ := mul_le_mul_of_nonneg_right hCW hδ
    have h2 : C * W ^ N * δ = C * (W ^ N * δ) := by ring
    linarith
  have hε1 : ε ≤ 1 / 2 := by
    have h1 : 1 * ε ≤ C * ε := mul_le_mul_of_nonneg_right hC hε0
    linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * C := ⟨_, rfl⟩
  rw [← hP, ← hQ] at hk
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hPQ : 1 ≤ P ^ 2 * Q ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (P ^ 2 * Q ^ 2)⁻¹ := ⟨_, rfl⟩
  rw [← ht] at hk
  have ht1 : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ hPQ
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hu
  have hsm : ‖Z⁻¹ * (Z - Zb)‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hZi hZb (norm_nonneg _) (by linarith)).trans hCε)
  have hZbu : IsUnit Zb := by
    have h1 : Zb = Z * (1 - Z⁻¹ * (Z - Zb)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Z hdet, Matrix.one_mul,
        sub_sub_cancel]
    rw [h1]
    exact hu.mul (isUnit_one_sub_of_norm_lt_one (hsm.trans_lt (by norm_num)))
  have hbdet : IsUnit Zb.det := (Matrix.isUnit_iff_isUnit_det Zb).mp hZbu
  have hres : Zb⁻¹ - Z⁻¹ = Z⁻¹ * (Z - Zb) * Zb⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul Z hdet, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Zb hbdet, Matrix.mul_one]
  have hZbi : ‖Zb⁻¹‖ ≤ Q := by
    have h1 : ‖Zb⁻¹‖ ≤ ‖Z⁻¹‖ + ‖Zb⁻¹ - Z⁻¹‖ := norm_le_insert' _ _
    have h2 : ‖Zb⁻¹ - Z⁻¹‖ ≤ 1 / 2 * ‖Zb⁻¹‖ := by
      rw [hres]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsm (norm_nonneg _))
    linarith
  have hZbn : ‖Zb‖ ≤ P := by
    have h1 : ‖Zb‖ ≤ ‖Z‖ + ‖Z - Zb‖ := norm_le_insert _ _
    linarith
  have hdiff : ‖Z⁻¹ - Zb⁻¹‖ ≤ 2 * C ^ 2 * ε := by
    rw [norm_sub_rev, hres]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hZi hZb (norm_nonneg _) (by linarith))) hZbi
      (norm_nonneg _) (mul_nonneg (by linarith) hε0)).trans (le_of_eq ?_)
    rw [hQ]
    ring
  have hT := norm_one_sub_le Zb hbdet P Q hP0 hQ0 hZbn hZbi hPQ
  rw [← ht] at hT
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (((P ^ 2)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hβ] at hT
  have htail : ‖Zb⁻¹ - polyInverse β k Zb‖ ≤ 2 * C * δ := by
    rw [inv_sub_polyInverse Zb hbdet]
    have h3 := (norm_pow_le' (1 - β • (Zbᴴ * Zb)) hk1).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hT k).trans hk)
    refine (norm_mul_le _ _).trans ((mul_le_mul h3 hZbi (norm_nonneg _) hδ).trans (le_of_eq ?_))
    rw [hQ]
    ring
  have herr : ‖Z⁻¹ - polyInverse β k Zb‖ ≤ (2 * C ^ 2 * W ^ N + 2 * C) * δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub Z⁻¹ Zb⁻¹ _).trans ?_
    rw [hε] at hdiff
    have h1 : 2 * C * δ ≤ 2 * C * δ := le_rfl
    linarith
  have hWN' : 0 ≤ W ^ N' := pow_nonneg (by linarith) _
  refine ⟨?_, polyInverse β k Zb, rng_polyInverse hw _ k hZbR, ?_, ?_⟩
  · change ‖Z⁻¹‖ ≤ W ^ N'
    have : 0 ≤ 2 * C ^ 2 * W ^ N := by positivity
    linarith
  · change ‖polyInverse β k Zb‖ ≤ W ^ N'
    have h1 : ‖polyInverse β k Zb‖ ≤ ‖Z⁻¹‖ + ‖Z⁻¹ - polyInverse β k Zb‖ := by
      calc ‖polyInverse β k Zb‖ = ‖Z⁻¹ - (Z⁻¹ - polyInverse β k Zb)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖Z⁻¹‖ + ‖Z⁻¹ - polyInverse β k Zb‖ := norm_sub_le _ _
    have h2 : 2 * C ^ 2 * W ^ N * δ ≤ C := by
      have e : 2 * C ^ 2 * W ^ N * δ = 2 * C * (C * (W ^ N * δ)) := by ring
      have h5 : 2 * C * (C * (W ^ N * δ)) ≤ 2 * C * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (by linarith)
      linarith
    have h3 : 2 * C * δ ≤ C := by
      have h5 : 2 * C * δ ≤ 2 * C * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 (by linarith)
      linarith
    have h4 : (2 * C ^ 2 * W ^ N + 2 * C) * δ = 2 * C ^ 2 * W ^ N * δ + 2 * C * δ := by ring
    have h6 : 0 ≤ 2 * C ^ 2 * W ^ N := by positivity
    linarith [herr, hZi]
  · change ‖Z⁻¹ - polyInverse β k Zb‖ ≤ W ^ N' * δ
    exact herr.trans (mul_le_mul_of_nonneg_right (by linarith) hδ)

/-- An entry of a matrix with an approximant supported within `D` of `x0`, at a site farther than `D`, is at most the error. -/
lemma norm_entry_le_of_ap {W δ D : ℝ} {N : ℕ} {x0 : Λ} {K : Matrix Λ Λ ℂ} (h : Ap W δ opn (Supp id x0 D) N K)
    {x y : Λ} (hxy : D < (supDist x.1 x0.1 : ℝ) ∨ D < (supDist y.1 x0.1 : ℝ)) : ‖K x y‖ ≤ W ^ N * δ := by
  obtain ⟨-, K', hK', -, herr⟩ := h
  have h0 : K' x y = 0 := by
    by_contra hne
    obtain ⟨h1, h2⟩ := hK' x y hne
    rcases hxy with h | h
    · exact absurd h1 (not_le.2 h)
    · exact absurd h2 (not_le.2 h)
  have e : K x y = (K - K') x y := by rw [Matrix.sub_apply, h0, sub_zero]
  rw [e]
  exact (QD.Lib.Walk.norm_entry_le_norm _ x y).trans herr

end QD.ContinuationLocal
