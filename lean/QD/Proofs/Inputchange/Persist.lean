module

public import QD.Proofs.Inputchange.Setup
public import QD.Lib.InputchangeShared

/-!
# Proposition 12.3: the solution persists (Step 1)

"Integrating over length at most `J^{-B₀}` strictly improves all the temporary bounds … Compactness at a possible endpoint, the
implicit function theorem and Proposition 5.1 extend the solution through the whole segment."

From an old solution with the relaxed bounds (`Old`), `Fixed.exists_perturbed` with `N = 2J³`, `K = rowBound J ≤ J^{35}` gives for
every perturbation `‖E‖ ≤ J^{-100}` a solution `g + b` of `H + E` with `‖b‖_∞ ≤ J^{42}‖E‖`, `‖G'‖ ≤ 4J³` and
`‖G' - G‖ ≤ J^{50}‖E‖` (`Old.perturb`). From an old solution with the strict initial bounds (`Strict`: `‖H‖ ≤ J/2`,
`Im g ≥ J⁻¹`, `‖τX⁺⁺S‖ ≤ 1/4`) the new solution again satisfies the relaxed bounds (`Strict.perturb`), for every Hermitian
range-one `E` with `‖E‖ ≤ J^{-100}`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `J^k ε ≤ 1/(8J)` for `k ≤ 98` once `ε J^{100} ≤ 1`. -/
lemma small_pow {J ε : ℝ} (hJ : 8 ≤ J) (hε0 : 0 ≤ ε) (hε : ε * J ^ 100 ≤ 1) {k : ℕ} (hk : k ≤ 98) :
    J ^ k * ε ≤ 1 / (8 * J) := by
  have hJ1 : 1 ≤ J := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc J ^ k * ε * (8 * J) ≤ J ^ 98 * ε * (J * J) := by
        gcongr
    _ = ε * J ^ 100 := by ring
    _ ≤ 1 := hε

/-- The numerical conditions of the perturbation. -/
lemma perturb_numbers {J K ε τ : ℝ} (hJ : 4000 ≤ J) (hK0 : 0 ≤ K) (hK : K ≤ J ^ 35) (hε0 : 0 ≤ ε)
    (hε : ε * J ^ 100 ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    4 * K * (2 * J ^ 3) ^ 2 * ε ≤ J ^ 42 * ε ∧
      (ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε)) * (2 * J ^ 3) ≤ 1 / 2 ∧
      K * (τ * (3 * (2 * J ^ 3) * (2 * (2 * J ^ 3) ^ 2 * (ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε))))) ≤ 1 / 2 ∧
      2 * (2 * J ^ 3) ^ 2 * (ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε)) ≤ J ^ 50 * ε := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ8 : 8 ≤ J := by linarith
  have h8 : 1 / (8 * J) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hρ : 4 * K * (2 * J ^ 3) ^ 2 * ε ≤ J ^ 42 * ε := by
    calc 4 * K * (2 * J ^ 3) ^ 2 * ε ≤ 4 * J ^ 35 * (2 * J ^ 3) ^ 2 * ε := by gcongr
      _ = 16 * J ^ 41 * ε := by ring
      _ ≤ J * J ^ 41 * ε := by gcongr; linarith
      _ = J ^ 42 * ε := by ring
  have hu : ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε) ≤ 2 * J ^ 42 * ε := by
    have h1 : ε ≤ J ^ 42 * ε := le_mul_of_one_le_left hε0 (one_le_pow₀ hJ1)
    have h2 : τ * (4 * K * (2 * J ^ 3) ^ 2 * ε) ≤ 4 * K * (2 * J ^ 3) ^ 2 * ε :=
      mul_le_of_le_one_left (by positivity) hτ1
    linarith
  refine ⟨hρ, ?_, ?_, ?_⟩
  · have := small_pow hJ8 hε0 hε (k := 45) (by norm_num)
    calc (ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε)) * (2 * J ^ 3) ≤ 2 * J ^ 42 * ε * (2 * J ^ 3) := by gcongr
      _ = 4 * (J ^ 45 * ε) := by ring
      _ ≤ 1 / 2 := by linarith
  · have := small_pow hJ8 hε0 hε (k := 87) (by norm_num)
    calc K * (τ * (3 * (2 * J ^ 3) * (2 * (2 * J ^ 3) ^ 2 * (ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε)))))
        ≤ J ^ 35 * (1 * (3 * (2 * J ^ 3) * (2 * (2 * J ^ 3) ^ 2 * (2 * J ^ 42 * ε)))) := by gcongr
      _ = 96 * (J ^ 86 * ε) := by ring
      _ ≤ J * (J ^ 86 * ε) := by gcongr; linarith
      _ = J ^ 87 * ε := by ring
      _ ≤ 1 / 2 := by linarith
  · calc 2 * (2 * J ^ 3) ^ 2 * (ε + τ * (4 * K * (2 * J ^ 3) ^ 2 * ε)) ≤ 2 * (2 * J ^ 3) ^ 2 * (2 * J ^ 42 * ε) := by
          gcongr
      _ = 16 * J ^ 48 * ε := by ring
      _ ≤ J ^ 2 * J ^ 48 * ε := by gcongr; nlinarith
      _ = J ^ 50 * ε := by ring

/-- **The perturbed solution from an old solution.** -/
theorem Old.perturb (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J) (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J))
    {E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hE : ‖E‖ * J ^ 100 ≤ 1) :
    ∃ b : Λ → ℂ, ‖b‖ ≤ J ^ 42 * ‖E‖ ∧ SolvesShifted (H + E) S (timeOf J) z (g + b) ∧
      ‖shiftedResolvent (H + E) S (timeOf J) z (g + b)‖ ≤ 2 * (2 * J ^ 3) ∧
      ‖shiftedResolvent (H + E) S (timeOf J) z (g + b) - shiftedResolvent H S (timeOf J) z g‖ ≤ J ^ 50 * ‖E‖ := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨hB, -⟩ := h.base hM hS hJ hcard
  have hτ0 : 0 ≤ 1 - timeOf J := by rw [one_sub_timeOf]; exact (tauOf_pos hJ0).le
  have hτ1 : 1 - timeOf J ≤ 1 := by rw [one_sub_timeOf]; exact tauOf_le_one (by linarith)
  obtain ⟨n0, n1, n2, n3⟩ := perturb_numbers hJ (rowBound_nonneg J) (rowBound_le hJ) (norm_nonneg E) hE hτ0 hτ1
  obtain ⟨b, hb, hsol, hn, hd⟩ := exists_perturbed hM hS.nonneg hS.row (timeOf_le_one J hJ0) hB (rowBound_nonneg J)
    (norm_nonneg E) le_rfl n1 n2
  exact ⟨b, hb.trans n0, hsol, hn, hd.trans n3⟩

/-- The change of the two-resolvent matrix: `‖𝒳(G', G') - 𝒳(G, G)‖ ≤ ‖G' - G‖(‖G'‖ + ‖G‖)`. -/
lemma norm_twoRes_sub_le (hM : 0 < M) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖twoRes G' G' - twoRes G G‖ ≤ ‖G' - G‖ * (‖G'‖ + ‖G‖) := by
  rw [QD.Lib.Approx.twoRes_sub_tel]
  refine (norm_add_le _ _).trans ?_
  have h1 := QD.Lib.Approx.norm_twoRes_le_mul hM (G' - G) G'
  have h2 := QD.Lib.Approx.norm_twoRes_le_mul hM G (G' - G)
  nlinarith [norm_nonneg (G' - G), norm_nonneg G]

/-- The strict bounds of an initial old solution. -/
structure Strict (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (J : ℝ) (z : ℂ) (g : Λ → ℂ) : Prop where
  old : Old H S J z g
  normH : ‖H‖ ≤ J / 2
  im_g : ∀ x, J⁻¹ ≤ (g x).im
  jacS : ‖((1 - timeOf J : ℝ) : ℂ) •
    (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g) * cplx S)‖ ≤ 1 / 4

/-- **The perturbed solution of a strict old solution satisfies the relaxed bounds.** -/
theorem Strict.perturb (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ}
    {g : Λ → ℂ} (h : Strict H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hEh : E.IsHermitian)
    (hEr : IsRangeOne E) (hE : ‖E‖ * J ^ 100 ≤ 1) :
    ∃ b : Λ → ℂ, ‖b‖ ≤ J ^ 42 * ‖E‖ ∧ Old (H + E) S J z (g + b) ∧
      ‖shiftedResolvent (H + E) S (timeOf J) z (g + b) - shiftedResolvent H S (timeOf J) z g‖ ≤ J ^ 50 * ‖E‖ := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨b, hb, hsol, hn, hd⟩ := h.old.perturb hM hS hJ hcard hE
  have hε0 := norm_nonneg E
  have hJ8 : 8 ≤ J := by linarith
  have hb' : J ^ 42 * ‖E‖ ≤ 1 / (8 * J) := small_pow hJ8 hε0 hE (by norm_num)
  refine ⟨b, hb, ⟨h.old.herm.add hEh, QD.Lib.InputchangeShared.isRangeOne_add h.old.range hEr, ?_, hsol, h.old.im_z, fun x => ?_, ?_⟩, hd⟩
  · have : ‖E‖ ≤ J / 2 := by
      have h1 : ‖E‖ ≤ ‖E‖ * J ^ 100 := le_mul_of_one_le_right hε0 (one_le_pow₀ hJ1)
      linarith
    exact (norm_add_le _ _).trans (by linarith [h.normH])
  · have h1 : ‖b x‖ ≤ ‖b‖ := norm_le_pi_norm b x
    have h2 : |(b x).im| ≤ ‖b x‖ := Complex.abs_im_le_norm _
    have h3 := h.im_g x
    have e : (2 * J)⁻¹ = J⁻¹ - 4 * (1 / (8 * J)) := by field_simp; ring
    rw [Pi.add_apply, Complex.add_im, e]
    have : 0 ≤ 1 / (8 * J) := by positivity
    linarith [abs_le.mp h2]
  · set G := shiftedResolvent H S (timeOf J) z g
    set G' := shiftedResolvent (H + E) S (timeOf J) z (g + b)
    have hG := h.old.norm_res_le hS hJ1
    have hX := norm_twoRes_sub_le hM G G'
    have hτ : ‖((1 - timeOf J : ℝ) : ℂ)‖ ≤ (J ^ 2)⁻¹ := by
      rw [Complex.norm_real, one_sub_timeOf, tauOf_eq hJ0, Real.norm_of_nonneg (by positivity)]
    have e : ((1 - timeOf J : ℝ) : ℂ) • (twoRes G' G' * cplx S) = ((1 - timeOf J : ℝ) : ℂ) • (twoRes G G * cplx S) +
        ((1 - timeOf J : ℝ) : ℂ) • ((twoRes G' G' - twoRes G G) * cplx S) := by
      rw [← smul_add, Matrix.sub_mul, add_sub_cancel]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖((1 - timeOf J : ℝ) : ℂ) • ((twoRes G' G' - twoRes G G) * cplx S)‖ ≤
        (J ^ 2)⁻¹ * (J ^ 50 * ‖E‖ * (2 * (2 * J ^ 3) + 2 * J ^ 3)) := by
      rw [norm_smul]
      refine mul_le_mul hτ ((norm_mul_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      refine (mul_le_of_le_one_right (norm_nonneg _) hS.norm).trans (hX.trans ?_)
      exact mul_le_mul hd (add_le_add hn hG) (by positivity) (by positivity)
    have h5 : (J ^ 2)⁻¹ * (J ^ 50 * ‖E‖ * (2 * (2 * J ^ 3) + 2 * J ^ 3)) = 6 * (J ^ 51 * ‖E‖) := by
      field_simp
      ring
    have h6 : J ^ 51 * ‖E‖ ≤ 1 / (8 * J) := small_pow hJ8 hε0 hE (by norm_num)
    have h7 : 1 / (8 * J) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [h.jacS]

end QD.Inputchange
