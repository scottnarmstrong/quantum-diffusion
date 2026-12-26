module

public import QD.Statements.M2.M2NetsClaim

/-!
# Persistence: from the net points to all unit vectors, for a ratio `p²/U`

Proposition 8.11 (Step 4: "the quantities `(∑ₓ (S Im g_{s₀})ₓ p^{(k)}ₓ/(h²U(ψ)))^{1/2}` and
`(∑ₓ pₓ²/𝗐)^{1/4}` are seminorms in `u` divided by `‖u‖`. [...] A seminorm on `ℂ^M` is at most `10/9` times its maximum over the
net."). The paper rescales the net points by `(Im (G_{s₀})_{x₀x₀})^{-1/2}`; here the net is instead taken finer, with mesh
`ε ≤ 1/(100R²)`, so that the test vectors are deterministic (no measurable square root of a random matrix is needed): for a
seminorm `p` and a quadratic form `U` with `R⁻¹ ≤ U ≤ R` on the unit sphere and `U w - U ψ ≤ 3R‖ψ - w‖`, a bound `p² ≤ Q U` at
the net points gives `p² ≤ (10/9)² Q U` on the whole unit sphere. Only the counting of the union bound changes:
`(1 + 200R²)^{2M}` net points instead of `21^{2M}`.
-/

public section

namespace QD.Persist

variable {M : ℕ}

/-- **The ratio `p²/U` on the unit sphere is at most `(10/9)²` times its maximum over a fine net.** -/
theorem net_ratio (hnets : QD.M2NetsClaim.Stmt) {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 < ε) (hε : ε * R ^ 2 ≤ 1 / 100)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N) (p : Seminorm ℂ (EuclideanSpace ℂ (Fin M)))
    {U : EuclideanSpace ℂ (Fin M) → ℝ} (hUlo : ∀ ψ, ‖ψ‖ = 1 → R⁻¹ ≤ U ψ) (hUhi : ∀ ψ, ‖ψ‖ = 1 → U ψ ≤ R)
    (hUdiff : ∀ ψ w, ‖ψ‖ = 1 → ‖w‖ = 1 → ‖ψ - w‖ ≤ 1 → U w - U ψ ≤ 3 * R * ‖ψ - w‖) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ w ∈ N, p w ^ 2 ≤ Q * U w) :
    ∀ ψ, ‖ψ‖ = 1 → p ψ ^ 2 ≤ (10 / 9) ^ 2 * Q * U ψ := by
  have hR0 : 0 < R := by linarith
  have hε1 : ε ≤ 1 / 100 := (le_mul_of_one_le_right hε0.le (one_le_pow₀ hR)).trans hε
  have hb := (hnets M ε hε0 (by linarith)).2 N hN
  -- every net point: `p w ≤ √(QR)`
  have hw : ∀ w ∈ N, p w ≤ √(Q * R) := by
    intro w hwN
    have hU := hUhi w (hN.1 w hwN)
    refine Real.le_sqrt_of_sq_le ((hQ w hwN).trans ?_)
    exact mul_le_mul_of_nonneg_left hU hQ0
  -- the unit sphere: `p u ≤ 2√(QR)`
  have hsup : ∀ u, ‖u‖ = 1 → p u ≤ 2 * √(Q * R) := by
    intro u hu
    refine (hb.1 p u hu).trans ?_
    have hi : (⨆ w : N, p w) ≤ √(Q * R) := Real.iSup_le (fun w => hw w.1 w.2) (Real.sqrt_nonneg _)
    have h1 : (1 - ε)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have h2 : 0 ≤ ⨆ w : N, p w := Real.iSup_nonneg fun w => apply_nonneg p _
    exact mul_le_mul h1 hi h2 two_pos.le
  -- every vector: `p v ≤ 2√(QR) ‖v‖`
  have hall : ∀ v, p v ≤ ‖v‖ * (2 * √(Q * R)) := by
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero, norm_zero, zero_mul]
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have e : v = ((‖v‖ : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
      have hu : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
      rw [e, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, norm_smul, hu, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact mul_le_mul_of_nonneg_left (hsup _ hu) (norm_nonneg _)
  intro ψ hψ
  obtain ⟨w, hwN, hψw⟩ := hN.2 ψ hψ
  have hw1 := hN.1 w hwN
  have hUψ := hUlo ψ hψ
  have hUw := hUlo w hw1
  have hUwR := hUhi w hw1
  have hdiff := hUdiff ψ w hψ hw1 (hψw.trans (by linarith))
  -- `p ψ ≤ √Q (√(U w) + 2ε√R)`
  have hpw : p w ≤ √Q * √(U w) := by
    rw [← Real.sqrt_mul hQ0]
    exact Real.le_sqrt_of_sq_le (hQ w hwN)
  have hpψ : p ψ ≤ √Q * (√(U w) + 2 * ε * √R) := by
    have h1 : p ψ ≤ p w + p (ψ - w) := by
      have := map_add_le_add p w (ψ - w)
      rwa [add_sub_cancel] at this
    have h2 := hall (ψ - w)
    rw [Real.sqrt_mul hQ0] at h2
    have h3 : ‖ψ - w‖ * (2 * (√Q * √R)) ≤ ε * (2 * (√Q * √R)) :=
      mul_le_mul_of_nonneg_right hψw (by positivity)
    nlinarith
  have hp0 : 0 ≤ p ψ := apply_nonneg p ψ
  have hsq : p ψ ^ 2 ≤ Q * (√(U w) + 2 * ε * √R) ^ 2 := by
    have := pow_le_pow_left₀ hp0 hpψ 2
    rwa [mul_pow, Real.sq_sqrt hQ0] at this
  -- the scalar inequality `(√(U w) + 2ε√R)² ≤ (10/9)² U ψ`
  set a := √(U w) with ha
  set r := √R with hr
  have ha2 : a ^ 2 = U w := Real.sq_sqrt (by linarith [inv_pos.2 hR0])
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0.le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have har : a ≤ r := Real.sqrt_le_sqrt hUwR
  have hRU : 1 ≤ R * U ψ := by
    have := mul_le_mul_of_nonneg_left hUψ hR0.le
    rwa [mul_inv_cancel₀ hR0.ne'] at this
  have key : (a + 2 * ε * r) ^ 2 ≤ (10 / 9) ^ 2 * U ψ := by
    have e1 : (a + 2 * ε * r) ^ 2 ≤ U w + 4 * ε * R + 4 * ε ^ 2 * R := by
      have : a * r ≤ r * r := mul_le_mul_of_nonneg_right har hr0
      nlinarith
    have e2 : U w ≤ U ψ + 3 * R * ε := by nlinarith
    have e3 : 7 * R * ε + 4 * ε ^ 2 * R ≤ 19 / 81 * U ψ := by
      have h4 : 7 * R * ε + 4 * ε ^ 2 * R ≤ 19 / 81 * R⁻¹ := by
        rw [le_mul_inv_iff₀ hR0]
        nlinarith
      linarith
    nlinarith
  calc p ψ ^ 2 ≤ Q * (a + 2 * ε * r) ^ 2 := hsq
    _ ≤ Q * ((10 / 9) ^ 2 * U ψ) := mul_le_mul_of_nonneg_left key hQ0
    _ = (10 / 9) ^ 2 * Q * U ψ := by ring

end QD.Persist
