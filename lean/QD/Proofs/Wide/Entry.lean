module

public import QD.Proofs.Wide.Main
public import QD.Lib.EntryOpNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import QD.Defs.Setting.Boundary
public import QD.Defs.M13.Solution

/-!
# Proposition 22.3: entrywise errors of the block expansion

proof of Proposition 22.2: Proposition 21.1 controls `δΥ_{xy} - π⁻¹ e^{iq·x/r} ∫ g_{xy}` in operator norm, hence entrywise;
replacing the phase `e^{iq·x/r}` by `e^{iq·x₀/r}` costs `|q| |x - x₀| / r` times `|∫ g_{xy}| ≤ 2δ ‖χ‖_∞² K` (`‖Y(s)‖ ≤ K` on
`[E - δ, E + δ]`, Definition 19.2 (ii)).
-/

public section

open MeasureTheory Complex
open scoped Matrix

namespace QD.Wide

/-- `|e^{ia} - e^{ib}| ≤ |a - b|`. -/
lemma norm_cexp_I_sub_le (a b : ℝ) : ‖cexp (I * a) - cexp (I * b)‖ ≤ |a - b| := by
  have e : cexp (I * a) - cexp (I * b) = cexp (I * b) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [e, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- An entry of `A - c • N` against the target `c₀ N`: `|A_{oo'} - c₀ N_{oo'}| ≤ η + |c - c₀| |N_{oo'}|`. -/
lemma norm_entry_sub_le {M : ℕ} (A N : Matrix (Fin M) (Fin M) ℂ) (c c₀ : ℂ) {η : ℝ} (h : matOpNorm (A - c • N) ≤ η)
    (o o' : Fin M) : ‖A o o' - c₀ * N o o'‖ ≤ η + ‖c - c₀‖ * ‖N o o'‖ := by
  have h1 : ‖A o o' - c * N o o'‖ ≤ η := by
    have := QD.Lib.EntryOpNorm.norm_entry_le (A - c • N) o o'
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this.trans h
  calc ‖A o o' - c₀ * N o o'‖ = ‖(A o o' - c * N o o') + (c - c₀) * N o o'‖ := by ring_nf
    _ ≤ ‖A o o' - c * N o o'‖ + ‖(c - c₀) * N o o'‖ := norm_add_le _ _
    _ ≤ η + ‖c - c₀‖ * ‖N o o'‖ := by rw [norm_mul]; gcongr

lemma norm_mainCoeff_le {χ : ℝ → ℝ} {g : ℝ → ℂ} {E δ C : ℝ} (hC : ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hg : ∀ s, ‖g s‖ ≤ 1) (k k' : ℕ) (s : ℝ) :
    ‖mainCoeff χ g E δ k k' s‖ ≤ C ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_cases h0 : χ ((s - E) / δ) = 0
  · simp [mainCoeff, monomialProfile, h0, hC0]
  · obtain ⟨h1, h2⟩ := hs _ h0
    have hθ : |(s - E) / δ| ≤ 1 := abs_le.2 ⟨h1.le, h2.le⟩
    rw [mainCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, monomialProfile, monomialProfile, abs_mul, abs_mul,
      abs_mul, abs_pow, abs_pow]
    have := hC ((s - E) / δ)
    have h3 : |(s - E) / δ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hθ
    have h4 : |(s - E) / δ| ^ k' ≤ 1 := pow_le_one₀ (abs_nonneg _) hθ
    calc |(s - E) / δ| ^ k * |χ ((s - E) / δ)| * (|(s - E) / δ| ^ k' * |χ ((s - E) / δ)|) * ‖g s‖
        ≤ 1 * C * (1 * C) * 1 := by gcongr; exact hg s
      _ = C ^ 2 := by ring

lemma mainCoeff_eq_zero {χ : ℝ → ℝ} {g : ℝ → ℂ} {E δ : ℝ} (hδ : 0 < δ) (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1)
    (k k' : ℕ) {s : ℝ} (hsI : s ∉ Set.Icc (E - δ) (E + δ)) : mainCoeff χ g E δ k k' s = 0 := by
  have h0 : χ ((s - E) / δ) = 0 := by
    by_contra h0
    obtain ⟨h1, h2⟩ := hs _ h0
    rw [lt_div_iff₀ hδ] at h1
    rw [div_lt_iff₀ hδ] at h2
    exact hsI ⟨by linarith, by linarith⟩
  simp [mainCoeff, monomialProfile, h0]

/-- `|∫ mainCoeff · y| ≤ 2δ C² K` when `|χ| ≤ C` vanishes off `(-1, 1)`, `|g| ≤ 1` and `|y| ≤ K` on `[E - δ, E + δ]`. -/
lemma norm_integral_main_le {χ : ℝ → ℝ} {g : ℝ → ℂ} {E δ C K : ℝ} (hδ : 0 < δ) (hC : ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hg : ∀ s, ‖g s‖ ≤ 1) (k k' : ℕ) (y : ℝ → ℂ)
    (hy : ∀ s ∈ Set.Icc (E - δ) (E + δ), ‖y s‖ ≤ K) :
    ‖∫ s, mainCoeff χ g E δ k k' s * y s‖ ≤ 2 * δ * (C ^ 2 * K) := by
  have hb : ∀ s, ‖mainCoeff χ g E δ k k' s * y s‖ ≤
      (Set.Icc (E - δ) (E + δ)).indicator (fun _ => C ^ 2 * K) s := by
    intro s
    by_cases hsI : s ∈ Set.Icc (E - δ) (E + δ)
    · rw [Set.indicator_of_mem hsI, norm_mul]
      exact mul_le_mul (norm_mainCoeff_le hC hs hg k k' s) (hy s hsI) (norm_nonneg _) (sq_nonneg _)
    · rw [mainCoeff_eq_zero hδ hs k k' hsI, zero_mul, norm_zero, Set.indicator_of_notMem hsI]
  have hi : Integrable ((Set.Icc (E - δ) (E + δ)).indicator fun _ : ℝ => C ^ 2 * K) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)).trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- **Identification of the boundary blocks**: on `S`, the imaginary part of any family of boundary blocks is the matrix `Y(s)`
of the shell bounds (limits along `η ↓ 0` are unique). -/
lemma imBlock_eq {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {s : ℝ} {S : Finset Site}
    {Y : Matrix (S × Fin M) (S × Fin M) ℂ} (hY : IsImBoundaryMatrix Φ s S Y) {G : Site → Site → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : S, IsBoundaryBlock Φ s x y (G x y)) (x y : S) (o o' : Fin M) :
    ((2 * I)⁻¹ • (G x y - (G y x)ᴴ)) o o' = Y (x, o) (y, o') := by
  obtain ⟨B, hB, rfl⟩ := hY
  have e : ∀ x y : S, G x y = B x y := fun x y => tendsto_nhds_unique (hG x y) (hB x y)
  rw [imBoundaryMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, e, e, smul_eq_mul]

/-- **The entry error** of one block: Proposition 21.1' bound, with the integrand identified, and the phase moved to
`x₀`. -/
lemma entry_error {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (gB : ℝ → Matrix (Fin M) (Fin M) ℂ) (q : R3) (r : ℝ)
    (hr : 0 < r) (x x₀ : Site) {η : ℝ}
    (hB : matOpNorm (A - (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
      Matrix.of fun o o' => ∫ s, gB s o o') ≤ η)
    (o o' : Fin M) (y : ℝ → ℂ) (hy : ∀ s, gB s o o' = y s) {m d : ℝ} (hm : ‖∫ s, y s‖ ≤ m)
    (hd : ‖Site.toE x - Site.toE x₀‖ ≤ d) :
    ‖A o o' - (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x₀) : ℂ)) / (Real.pi : ℂ)) * ∫ s, y s‖ ≤
      η + ‖q‖ * d / r / Real.pi * m := by
  have h := norm_entry_sub_le A _ _ (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x₀) : ℂ)) / (Real.pi : ℂ)) hB o o'
  simp only [Matrix.of_apply, hy] at h
  have hq : 0 ≤ ‖q‖ * d / r / Real.pi :=
    div_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hd)) hr.le) Real.pi_pos.le
  refine h.trans (add_le_add_right (mul_le_mul ?_ hm (norm_nonneg _) hq) η)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine div_le_div_of_nonneg_right ((norm_cexp_I_sub_le _ _).trans ?_) Real.pi_pos.le
  rw [← inner_sub_right, ← smul_sub]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_div_assoc, inv_mul_eq_div]
  gcongr

end QD.Wide
