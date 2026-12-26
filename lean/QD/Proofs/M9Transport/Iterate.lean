module

public import QD.Lib.M9TransportShared
public import QD.Statements.M5.M5Clipping
public import QD.Lib.SchattenNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Lemma 14.8, Step 3: the iterated clipping on one index type

"Suppose at some step that `Y` is bounded by `L` times the current imaginary compression
plus `δ Id` … `Y ⪯ Φ - LY''` … Lemma 9.12 with `Ψ = Y` and `Υ = -LY''` replaces `Y` by a matrix below both `Φ` and
`Y`, with decrease of rank at most `rank Y''` and trace at most `(rank Y'' Tr Y²)^{1/2}`."

Here the compressions are matrices on one index type, supported on the range of an orthogonal projection `P`; the comparison
of consecutive compressions (Step 2) and the low-rank decomposition (Lemma 14.7) are hypotheses.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace QD.M9Transport

variable {n : Type} [Fintype n] [DecidableEq n]

lemma re_nonneg_of_nonneg {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := (Complex.nonneg_iff.1 h).1

omit [DecidableEq n] in
/-- The compression of a positive semidefinite matrix by a Hermitian `P` is positive semidefinite. -/
lemma psd_compress {P A : Matrix n n ℂ} (hP : P.IsHermitian) (hA : A.PosSemidef) : (P * A * P).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same P
  rwa [hP.eq] at h

omit [DecidableEq n] in
/-- `P(A - B)P = PAP - PBP`. -/
lemma compress_sub (P A B : Matrix n n ℂ) : P * (A - B) * P = P * A * P - P * B * P := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq n] in
/-- `A ⪯ B` gives `Tr A ≤ Tr B`. -/
lemma trace_re_le {A B : Matrix n n ℂ} (h : (B - A).PosSemidef) : A.trace.re ≤ B.trace.re := by
  have := re_nonneg_of_nonneg h.trace_nonneg
  rw [Matrix.trace_sub, Complex.sub_re] at this
  linarith

/-- `0 ⪯ A ⪯ B` gives `Tr A² ≤ Tr B²`. -/
lemma trace_sq_re_le {A B : Matrix n n ℂ} (hA : A.PosSemidef) (h : (B - A).PosSemidef) :
    (A * A).trace.re ≤ (B * B).trace.re := by
  have hB : B.PosSemidef := by simpa using h.add hA
  have h1 := QD.Lib.M9TransportShared.trace_mul_re_nonneg_of_posSemidef h hB
  have h2 := QD.Lib.M9TransportShared.trace_mul_re_nonneg_of_posSemidef hA h
  have e : B * B = (B - A) * B + A * (B - A) + A * A := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
  linarith

/-- `0 ⪯ A ⪯ B` with `B` supported on the range of the orthogonal projection `P` forces `A = PAP`. -/
lemma compress_eq_of_le {P A B : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (hA : A.PosSemidef)
    (hAB : (B - A).PosSemidef) (hB : P * B * P = B) : P * A * P = A := by
  set R : Matrix n n ℂ := 1 - P with hR
  have hRh : R.IsHermitian := by
    rw [hR]
    exact Matrix.isHermitian_one.sub hP
  have hRP : R * P = 0 := by rw [hR, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hBR : B * R = 0 := by
    rw [← hB, hR, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (P * B) P P, hPP, sub_self]
  have hRAR : R * A * R = 0 := by
    have h1 : (R * (B - A) * R).PosSemidef := psd_compress hRh hAB
    have h2 : (R * A * R).PosSemidef := psd_compress hRh hA
    have e : R * (B - A) * R = -(R * A * R) := by
      rw [compress_sub, Matrix.mul_assoc R B R, hBR, Matrix.mul_zero, zero_sub]
    rw [e] at h1
    have l1 : (0 : Matrix n n ℂ) ≤ R * A * R := by rw [Matrix.le_iff, sub_zero]; exact h2
    have l2 : R * A * R ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact h1
    exact le_antisymm l2 l1
  obtain ⟨C, hC⟩ := QD.Lib.SchattenNorm.exists_eq_conjTranspose_mul_self hA
  have hCR : C * R = 0 := by
    have : (C * R)ᴴ * (C * R) = 0 := by
      rw [Matrix.conjTranspose_mul, hRh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, ← hC, ← Matrix.mul_assoc]
      exact hRAR
    exact Matrix.conjTranspose_mul_self_eq_zero.1 this
  have hAR : A * R = 0 := by rw [hC, Matrix.mul_assoc, hCR, Matrix.mul_zero]
  have hAP : A * P = A := by
    have : A * R = A - A * P := by rw [hR, Matrix.mul_sub, Matrix.mul_one]
    rw [hAR] at this
    exact (sub_eq_zero.1 this.symm).symm
  have hPA : P * A = A := by
    have := congrArg Matrix.conjTranspose hAP
    rwa [Matrix.conjTranspose_mul, hP.eq, hA.isHermitian.eq] at this
  rw [hPA, hAP]

/-- A Hermitian matrix of norm at most `ε` is at least `-ε`. -/
lemma psd_smul_one_add {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {ε : ℝ} (h : ‖Y‖ ≤ ε) :
    ((ε : ℂ) • (1 : Matrix n n ℂ) + Y).PosSemidef := by
  have hsa : IsSelfAdjoint Y := hY
  have hle0 : algebraMap ℝ (Matrix n n ℂ) ‖Y‖ ≤ algebraMap ℝ (Matrix n n ℂ) ε := algebraMap_mono _ h
  have hle := (neg_le_neg hle0).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self Y hsa)
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, sub_neg_eq_add, add_comm] at hle
  rwa [Complex.coe_smul]

/-- One step of Step 3 (proof of Lemma 14.8): from `Y ⪯ L X + δP`, the comparison `X ⪯ X' + θP` and the decomposition
`X₁ = X' + Y₁ + Y₂` with `‖Y₁‖ ≤ ε` and `rank Y₂ ≤ r`, clipping gives `Y' ⪯ Y` with `Y' ⪯ L X₁ + (δ + L(θ + ε))P`. -/
theorem clip_step (hclip : QD.M5Clipping.Stmt) {P Y X X' X₁ Y₁ Y₂ : Matrix n n ℂ} {L δ θ ε : ℝ} {r : ℕ}
    (hP : P.IsHermitian) (hPP : P * P = P) (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hY : P * Y * P = Y) (hY0 : Y.PosSemidef) (hYle : ((L : ℂ) • X + (δ : ℂ) • P - Y).PosSemidef)
    (hXc : ((θ : ℂ) • P - (X - X')).PosSemidef) (hX1 : X₁.PosSemidef) (hX1c : P * X₁ * P = X₁)
    (hdec : X₁ = X' + Y₁ + Y₂) (hY₁ : Y₁.IsHermitian) (hY₁n : ‖Y₁‖ ≤ ε) (hY₂ : Y₂.IsHermitian)
    (hr : Y₂.rank ≤ r) :
    ∃ Y' : Matrix n n ℂ, P * Y' * P = Y' ∧ Y'.PosSemidef ∧ (Y - Y').PosSemidef ∧
      ((L : ℂ) • X₁ + ((δ + L * (θ + ε) : ℝ) : ℂ) • P - Y').PosSemidef ∧
      (Y - Y').trace.re ≤ √(r * (Y * Y).trace.re) := by
  have hLc : (0 : ℂ) ≤ (L : ℂ) := by exact_mod_cast hL
  have hPpsd : P.PosSemidef := by
    have h := psd_compress hP Matrix.PosSemidef.one
    rwa [Matrix.mul_one, hPP] at h
  set Φ : Matrix n n ℂ := (L : ℂ) • X₁ + ((δ + L * (θ + ε) : ℝ) : ℂ) • P with hΦ
  set Υ : Matrix n n ℂ := ((-L : ℝ) : ℂ) • (P * Y₂ * P) with hΥ
  have hΦp : Φ.PosSemidef := by
    refine (hX1.smul hLc).add (hPpsd.smul ?_)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ δ + L * (θ + ε))
  have hΥh : Υ.IsHermitian := by
    have h1 : (P * Y₂ * P).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hY₂.eq, Matrix.mul_assoc]
    exact IsSelfAdjoint.smul (Complex.conj_ofReal _) h1
  have hrk : Υ.rank ≤ r := by
    have e : Υ = (((-L : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * (P * Y₂ * P) := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e]
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hr
  -- the three compressed inequalities
  have t1 := psd_compress hP hYle
  have t2 := (psd_compress hP hXc).smul hLc
  have t3 := (psd_compress hP (psd_smul_one_add hY₁ hY₁n)).smul hLc
  have hsum : (Φ + Υ - Y).PosSemidef := by
    have e1 : P * X₁ * P = P * X' * P + P * Y₁ * P + P * Y₂ * P := by
      rw [hdec, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have e : Φ + Υ - Y = P * ((L : ℂ) • X + (δ : ℂ) • P - Y) * P + (L : ℂ) • (P * ((θ : ℂ) • P - (X - X')) * P) +
        (L : ℂ) • (P * ((ε : ℂ) • (1 : Matrix n n ℂ) + Y₁) * P) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hPP, hY]
      rw [hΦ, hΥ, ← hX1c, e1]
      push_cast
      module
    rw [e]
    exact (t1.add t2).add t3
  obtain ⟨Ψ', hΨ'0, hΦΨ', hYΨ', -, htr⟩ := hclip n Φ Y Υ r hΦp.isHermitian hY0.isHermitian hΥh hΦp hY0 hsum hrk
  exact ⟨Ψ', compress_eq_of_le hP hPP hΨ'0 hYΨ' hY, hΨ'0, hYΨ', hΦΨ', htr⟩

/-- **Step 3, iterated** (proof of Lemma 14.8): after `K` steps of `clip_step`, starting from `0 ⪯ Y₀ ⪯ L X₀`, there is
`Y` with
`0 ⪯ Y ⪯ Y₀`, `Y ⪯ L X_K + L ∑(θ_k + ε_k) P`, and trace at least `Tr Y₀ - ∑ (r_k Tr Y₀²)^{1/2}`. -/
theorem clip_iterate (hclip : QD.M5Clipping.Stmt) (P : Matrix n n ℂ) (hP : P.IsHermitian) (hPP : P * P = P)
    {L : ℝ} (hL : 0 ≤ L) (X X' Y₁ Y₂ : ℕ → Matrix n n ℂ) (θ ε : ℕ → ℝ) (r : ℕ → ℕ)
    (hθ : ∀ k, 0 ≤ θ k) (hε : ∀ k, 0 ≤ ε k) (hX : ∀ k, (X k).PosSemidef ∧ P * X k * P = X k)
    (Y₀ : Matrix n n ℂ) (hY₀ : P * Y₀ * P = Y₀) (hY₀p : Y₀.PosSemidef) (hY₀le : ((L : ℂ) • X 0 - Y₀).PosSemidef) :
    ∀ K : ℕ, (∀ k < K, ((θ k : ℂ) • P - (X k - X' k)).PosSemidef ∧ X (k + 1) = X' k + Y₁ k + Y₂ k ∧
        (Y₁ k).IsHermitian ∧ ‖Y₁ k‖ ≤ ε k ∧ (Y₂ k).IsHermitian ∧ (Y₂ k).rank ≤ r k) →
      ∃ Y : Matrix n n ℂ, P * Y * P = Y ∧ Y.PosSemidef ∧ (Y₀ - Y).PosSemidef ∧
        ((L : ℂ) • X K + ((L * ∑ k ∈ Finset.range K, (θ k + ε k) : ℝ) : ℂ) • P - Y).PosSemidef ∧
        Y₀.trace.re - ∑ k ∈ Finset.range K, √(r k * (Y₀ * Y₀).trace.re) ≤ Y.trace.re := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨Y₀, hY₀, hY₀p, by simpa using Matrix.PosSemidef.zero, ?_, by simp⟩
    simpa using hY₀le
  | succ K ih =>
    intro hstep
    obtain ⟨Y, hYc, hYp, hY₀Y, hYle, htr⟩ := ih fun k hk => hstep k (Nat.lt_succ_of_lt hk)
    obtain ⟨hXc, hdec, hY₁, hY₁n, hY₂, hr⟩ := hstep K (Nat.lt_succ_self K)
    have hδ : 0 ≤ L * ∑ k ∈ Finset.range K, (θ k + ε k) :=
      mul_nonneg hL (Finset.sum_nonneg fun k _ => add_nonneg (hθ k) (hε k))
    obtain ⟨Y', hY'c, hY'p, hYY', hY'le, htr'⟩ := clip_step hclip hP hPP hL (hθ K) (hε K) hδ hYc hYp hYle hXc
      (hX (K + 1)).1 (hX (K + 1)).2 hdec hY₁ hY₁n hY₂ hr
    refine ⟨Y', hY'c, hY'p, by simpa using hY₀Y.add hYY', ?_, ?_⟩
    · rw [Finset.sum_range_succ, mul_add]
      exact hY'le
    · have hsq : (Y * Y).trace.re ≤ (Y₀ * Y₀).trace.re := trace_sq_re_le hYp hY₀Y
      have hroot : √(r K * (Y * Y).trace.re) ≤ √(r K * (Y₀ * Y₀).trace.re) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      have hsub : (Y - Y').trace.re = Y.trace.re - Y'.trace.re := by
        rw [Matrix.trace_sub, Complex.sub_re]
      rw [Finset.sum_range_succ]
      linarith

end QD.M9Transport
