module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Defs.Setting.Inputs
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Lib.BlockNorm
public import QD.Lib.BlockSchur
public import QD.Lib.Shells
public import QD.Lib.Walk
public import QD.Lib.BlockDecay

/-!
# Lemma 11.2: lattice sums, the trace field and the decay of the initial resolvent

proof of Lemma 11.2.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.ContinuationInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Sums over shells -/

lemma sum_range_sq_le {L : ℝ} (hL : 1 ≤ L) (N : ℕ) : ∑ j ∈ Finset.range N, ((1 + (j : ℝ) / L) ^ 2)⁻¹ ≤ 1 + L := by
  have hL0 : 0 < L := by linarith
  have key : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ((1 + (j : ℝ) / L) ^ 2)⁻¹ ≤ 1 + L - L ^ 2 / (L + N) := by
    intro N
    induction N with
    | zero =>
      have h : L ^ 2 / L = L := by rw [sq, mul_div_assoc, div_self hL0.ne', mul_one]
      simp [h]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : ((1 + ((N + 1 : ℕ) : ℝ) / L) ^ 2)⁻¹ = L ^ 2 / (L + (N + 1)) ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one, one_add_div hL0.ne', div_pow, inv_div]
      have h2 : L ^ 2 / (L + (N + 1)) ^ 2 ≤ L ^ 2 / (L + N) - L ^ 2 / (L + (N + 1)) := by
        have h3 : 0 < L + N := by positivity
        have h4 : 0 < L + (N + 1) := by positivity
        rw [div_sub_div _ _ h3.ne' h4.ne', show L ^ 2 * (L + (N + 1)) - (L + N) * L ^ 2 = L ^ 2 by ring, sq (L + (N + 1))]
        exact div_le_div_of_nonneg_left (sq_nonneg L) (mul_pos h3 h4) (mul_le_mul_of_nonneg_right (by linarith) h4.le)
      rw [h1]
      push_cast
      linarith
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith
  | succ N =>
    refine (key N).trans ?_
    have : 0 ≤ L ^ 2 / (L + N) := by positivity
    linarith

/-- The fourth-power profile is summable over sites, with sum of order `L`. -/
lemma sum_site_le (y : Fin 3 → ℤ) {L : ℝ} (hL : 1 ≤ L) :
    ∑ x : Λ, ((1 + (supDist x.1 y : ℝ)) ^ 2)⁻¹ * ((1 + (supDist x.1 y : ℝ) / L) ^ 2)⁻¹ ≤ 54 * L := by
  have hL0 : 0 < L := by linarith
  rw [Finset.sum_coe_sort Λ fun w => ((1 + (supDist w y : ℝ)) ^ 2)⁻¹ * ((1 + (supDist w y : ℝ) / L) ^ 2)⁻¹]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ y
    (fun j => ((1 + (j : ℝ)) ^ 2)⁻¹ * ((1 + (j : ℝ) / L) ^ 2)⁻¹) (fun j => by positivity)
  refine hN.trans ?_
  have h : ∀ j : ℕ, 27 * (1 + (j : ℝ)) ^ 2 * (((1 + (j : ℝ)) ^ 2)⁻¹ * ((1 + (j : ℝ) / L) ^ 2)⁻¹) =
      27 * ((1 + (j : ℝ) / L) ^ 2)⁻¹ := fun j => by
    have : (1 + (j : ℝ)) ^ 2 ≠ 0 := by positivity
    rw [mul_assoc, mul_inv_cancel_left₀ this]
  simp only [h, ← Finset.mul_sum]
  linarith [sum_range_sq_le hL N]

lemma sum_site_fourth_le (y : Fin 3 → ℤ) : ∑ x : Λ, ((1 + (supDist x.1 y : ℝ)) ^ 4)⁻¹ ≤ 54 := by
  have h := sum_site_le (Λ := Λ) y (le_refl (1 : ℝ))
  rw [mul_one] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
  rw [div_one, ← mul_inv, ← pow_add]

/-! ### The trace field under the crude bounds -/

/-- The two-sided bound on `Im G_{xx}` passes to the normalized trace. -/
lemma im_siteTrace_mem (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (r R : ℝ)
    (h₁ : (matImPart (block G x x) - ((r : ℝ) : ℂ) • 1).PosSemidef)
    (h₂ : (((R : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef) :
    r ≤ (siteTrace G x).im ∧ (siteTrace G x).im ≤ R := by
  have hd : ∀ a : Fin M, matImPart (block G x x) a a = (((G (x, a) (x, a)).im : ℝ) : ℂ) := fun a => by
    have h : matImPart (block G x x) a a =
        (2 * Complex.I)⁻¹ * (G (x, a) (x, a) - (starRingEnd ℂ) (G (x, a) (x, a))) := rfl
    rw [h, Complex.sub_conj]
    push_cast
    field_simp
  have hlow : ∀ a : Fin M, r ≤ (G (x, a) (x, a)).im := fun a => by
    have := h₁.diag_nonneg (i := a)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hd, sub_nonneg] at this
    exact_mod_cast this
  have hup : ∀ a : Fin M, (G (x, a) (x, a)).im ≤ R := fun a => by
    have := h₂.diag_nonneg (i := a)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hd, sub_nonneg] at this
    exact_mod_cast this
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have him : (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ a : Fin M, (G (x, a) (x, a)).im := by
    rw [siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  have hsum : ∀ c : ℝ, ∑ _a : Fin M, c = M * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [him, le_inv_mul_iff₀ hMr, inv_mul_le_iff₀ hMr]
  exact ⟨(hsum r).symm.le.trans (Finset.sum_le_sum fun a _ => hlow a),
    (Finset.sum_le_sum fun a _ => hup a).trans (hsum R).le⟩

end QD.ContinuationInitial
