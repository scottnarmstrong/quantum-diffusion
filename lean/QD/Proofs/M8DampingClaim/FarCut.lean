module

public import QD.Lib.OrbSiteFacts
public import QD.Proofs.M8DampingClaim.FarTerms
public import QD.Defs.M3.Band
public import QD.Defs.M8.Stopping
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Helper (A) of (13.21): the cut coefficients of Lemma 7.13

The complementary coefficients `h^{-202}(Z^{[200eᵢ]} - χ((x - y)/n') Z^{[200eᵢ]})` of `QD.M3Cutoff.Stmt` (`cut`, for
`Z = pairNoise` and `Z = M3.residualDrift`) vanish at distance `≤ n'` (`χ = 1` on the unit cube), and beyond it the far
entries of `FarTerms` apply. "On the complement, Step 1 absorbs even `n^{200}` and the sum over entries" (proof of Lemma 13.8).

The far blocks themselves come from the strict block test of clause (iii) (`M8.JumpTestsStrict`) at the orders `q_* eᵢ`:
`farBlocks_of_jumpTests` ((13.19)). Results: `far_cut_familyVariance_le` (`𝒱 ≤ 36 K^{417} F²`, the bracket bound `β` of Lemma 7.13) and
`far_cut_drift_le` (`‖cut X_res‖ ≤ 86 K^{218} F`, the drift bound); `exists_bound_one_sub_cutoff` bounds `|1 - χ|`.
`K` must also bound `|1 - χ|` and the `ℓ^∞` diameter of `Λ`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cut coefficient of Lemma 7.13 (the `cut` of `QD.M3Cutoff.Stmt` with `h = h(t)`). -/
@[expose] noncomputable def cutCoeff (h : ℝ) (χ : (Fin 3 → ℝ) → ℝ) (n' : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) :
    Matrix Λ Λ ℂ :=
  (((h ^ 202)⁻¹ : ℝ) : ℂ) • (siteDisplace (Pi.single i 200) Z - M3.siteCutoff χ n' (siteDisplace (Pi.single i 200) Z))

/-- `|1 - χ|` is bounded for a cube cutoff. -/
lemma exists_bound_one_sub_cutoff {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |1 - χ v| ≤ C := by
  have hc : Continuous χ := hχ.1.continuous
  have hs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) 2) fun v hv => hχ.2.2 v ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact not_le.1 hv
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 + C, by linarith, fun v => ?_⟩
  have h1 := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hC v))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An entry of a cut coefficient: zero at distance `≤ n'`, and the far entry times `|1 - χ| |x - y|^{200}` beyond. -/
lemma cutCoeff_entry_le {h n' d F Cχ Dm : ℝ} {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) (hh : 1 ≤ h)
    (hn : 0 < n') (hdn : d ≤ n') (hF : 0 ≤ F) (hC : ∀ v, |1 - χ v| ≤ Cχ)
    (hdiam : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ Dm) (i : Fin 3) {Z : Matrix Λ Λ ℂ} (hZ : FarEntries d F Z)
    (x y : Λ) : ‖cutCoeff h χ n' i Z x y‖ ≤ Cχ * Dm ^ 200 * F := by
  have hC0 : 0 ≤ Cχ := (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ Dm := (Nat.cast_nonneg _).trans (hdiam x x)
  set v : Fin 3 → ℝ := fun j => ((x.1 j - y.1 j : ℤ) : ℝ) / n' with hv
  have e : cutCoeff h χ n' i Z x y =
      (((h ^ 202)⁻¹ : ℝ) : ℂ) * (((1 - χ v : ℝ) : ℂ) * (((x.1 i - y.1 i : ℤ) : ℂ) ^ 200 * Z x y)) := by
    simp only [cutCoeff, Matrix.smul_apply, Matrix.sub_apply, siteDisplace, M3.siteCutoff,
      QD.Lib.displacementMonomial_single, Pi.sub_apply, smul_eq_mul, hv, Int.cast_pow, Complex.ofReal_sub,
      Complex.ofReal_one]
    generalize ((x.1 i - y.1 i : ℤ) : ℂ) ^ 200 = c
    ring
  have hh0 : 0 < h ^ 202 := pow_pos (by linarith) _
  have hinv : (h ^ 202)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hh)
  rw [e, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (inv_pos.2 hh0).le, Real.norm_eq_abs]
  by_cases hfar : (supDist x.1 y.1 : ℝ) ≤ n'
  · have h1 : χ v = 1 := by
      refine hχ.2.1 v ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
      rw [hv, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_le_one hn]
      exact (QD.Lib.OrbSiteFacts.natAbs_le_supDist x.1 y.1 j).trans hfar
    rw [h1, sub_self, abs_zero, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg hC0 (pow_nonneg hD0 _)) hF
  · have hZxy := hZ x y (hdn.trans (not_le.1 hfar).le)
    have hcoord : ‖((x.1 i - y.1 i : ℤ) : ℂ)‖ ≤ Dm := by
      rw [Complex.norm_intCast]
      exact (QD.Lib.OrbSiteFacts.natAbs_le_supDist x.1 y.1 i).trans (hdiam x y)
    have h2 : ‖((x.1 i - y.1 i : ℤ) : ℂ)‖ ^ 200 ≤ Dm ^ 200 := pow_le_pow_left₀ (norm_nonneg _) hcoord 200
    have h3 : |1 - χ v| * (‖((x.1 i - y.1 i : ℤ) : ℂ)‖ ^ 200 * ‖Z x y‖) ≤ Cχ * (Dm ^ 200 * F) :=
      mul_le_mul (hC v) (mul_le_mul h2 hZxy (norm_nonneg _) (pow_nonneg hD0 _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) hC0
    calc _ ≤ 1 * (Cχ * (Dm ^ 200 * F)) :=
          mul_le_mul hinv h3 (mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
            zero_le_one
      _ = _ := by ring

/-- The far blocks from the strict tests with jumps (clause (iii)) at the orders `q_* eᵢ` (proof of Lemma 13.8,
(13.19)):
`‖G_{xy}‖ ≤ 𝖻 γ_{q_*} / d^{q_*}` at distance `≥ d`, with `𝖻 = L^{-0.01}` and the denominators (7.16). -/
lemma farBlocks_of_jumpTests {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {L η s : ℝ} {qpol qstar qmax : ℕ} (h : M8.JumpTestsStrict S g₀ G₀ G L η s qpol qstar qmax) (hq : qstar ≤ qmax)
    (hγ : 0 < M3.jumpDenominators L (heightLength (1 - s) 0) qstar qstar) {d : ℝ} (hd : 0 < d) :
    FarBlocks d (M4.bJump L * M3.jumpDenominators L (heightLength (1 - s) 0) qstar qstar / d ^ qstar) G := by
  refine farBlocks_of_test hγ hd G fun i => ?_
  unfold M8.JumpTestsStrict M8.OrbitalTestsStrictAt at h
  have hmem : (M3.jumpDenominators L (heightLength (1 - s) 0) qstar, (Pi.single i qstar : Fin 3 → ℕ)) ∈
      M4.jumpTested L (heightLength (1 - s) 0) qstar qmax :=
    ⟨rfl, (multiIndexAbs_single i qstar).ge, (multiIndexAbs_single i qstar).trans_le hq⟩
  exact ((h G (Set.mem_insert _ _)).2 _ hmem).1

variable {S : Matrix Λ Λ ℝ} {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : ℝ}

/-- The bracket bound for the cut noise of Lemma 7.13: `𝒱(cut N) ≤ 36 K^{417} F²`. -/
lemma far_cut_familyVariance_le (d : FarCoeffData S s G K) {d₀ F h n' : ℝ} (hF : 0 ≤ F) (hd₀ : 0 ≤ d₀)
    (hfar : FarBlocks d₀ F G) (hh : 1 ≤ h) (hn : 2 * d₀ + 1 ≤ n') {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ)
    (hC : ∀ v, |1 - χ v| ≤ K) (hdiam : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ K) (i : Fin 3) :
    familyVariance (fun ι => cutCoeff h χ n' i (pairNoise S s G Gᴴ ι)) ≤ 36 * K ^ 417 * F ^ 2 := by
  have hK := d.K_nonneg
  have hK1 := d.one_le_K
  have hentry : ∀ ι : CubeDirection Λ M, ∀ x y, ‖cutCoeff h χ n' i (pairNoise S s G Gᴴ ι) x y‖ ≤
      K * K ^ 200 * (6 * K ^ 6 * F) := fun ι x y =>
    cutCoeff_entry_le hχ hh (by linarith) (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) hF)
      hC hdiam i (d.pairNoise_far hF hfar ι) x y
  have hnorm : ∀ ι : CubeDirection Λ M, ‖cutCoeff h χ n' i (pairNoise S s G Gᴴ ι)‖ ≤ 6 * K ^ 208 * F := by
    intro ι
    have h0 : 0 ≤ K * K ^ 200 * (6 * K ^ 6 * F) :=
      mul_nonneg (mul_nonneg hK (pow_nonneg hK _)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) hF)
    refine (norm_le_card_mul_of_entries h0 (hentry ι)).trans ?_
    calc (Λ.card : ℝ) * (K * K ^ 200 * (6 * K ^ 6 * F)) ≤ K * (K * K ^ 200 * (6 * K ^ 6 * F)) :=
          mul_le_mul_of_nonneg_right d.card_le h0
      _ = _ := by ring
  refine (familyVariance_le_sum_sq _).trans ?_
  calc ∑ ι, ‖cutCoeff h χ n' i (pairNoise S s G Gᴴ ι)‖ ^ 2 ≤ ∑ _ι : CubeDirection Λ M, (6 * K ^ 208 * F) ^ 2 :=
        Finset.sum_le_sum fun ι _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm ι) 2
    _ = Fintype.card (CubeDirection Λ M) * (6 * K ^ 208 * F) ^ 2 := by simp
    _ ≤ K * (6 * K ^ 208 * F) ^ 2 := mul_le_mul_of_nonneg_right d.card_dir_le (sq_nonneg _)
    _ = 36 * K ^ 417 * F ^ 2 := by ring

/-- The drift bound for the cut residual drift of Lemma 7.13: `‖cut X_res‖ ≤ 86 K^{218} F`. -/
lemma far_cut_drift_le (d : FarCoeffData S s G K) {d₀ F h n' : ℝ} (hF : 0 ≤ F) (hd₀ : 0 ≤ d₀)
    (hfar : FarBlocks d₀ F G) (hh : 1 ≤ h) (hn : 2 * d₀ + 1 ≤ n') {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ)
    (hC : ∀ v, |1 - χ v| ≤ K) (hdiam : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ K) (i : Fin 3) :
    matOpNorm (cutCoeff h χ n' i (M3.residualDrift S s G Gᴴ Finset.univ)) ≤ 86 * K ^ 218 * F := by
  have hK := d.K_nonneg
  have hentry : ∀ x y, ‖cutCoeff h χ n' i (M3.residualDrift S s G Gᴴ Finset.univ) x y‖ ≤
      K * K ^ 200 * (86 * K ^ 16 * F) := fun x y =>
    cutCoeff_entry_le hχ hh (by linarith) hn (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) hF) hC hdiam i
      (d.residualDrift_far hF hd₀ hfar) x y
  have h0 : 0 ≤ K * K ^ 200 * (86 * K ^ 16 * F) :=
    mul_nonneg (mul_nonneg hK (pow_nonneg hK _)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) hF)
  rw [QD.Lib.ResidualBox.matOpNorm_eq]
  refine (norm_le_card_mul_of_entries h0 hentry).trans ?_
  calc (Λ.card : ℝ) * (K * K ^ 200 * (86 * K ^ 16 * F)) ≤ K * (K * K ^ 200 * (86 * K ^ 16 * F)) :=
        mul_le_mul_of_nonneg_right d.card_le h0
    _ = _ := by ring

end QD.M8DampingClaim
