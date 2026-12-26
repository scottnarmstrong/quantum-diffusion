module

public import QD.Proofs.PHomresp.Support
public import QD.Proofs.PHomresp.Slide

/-!
# Proposition 16.3: the decay bounds of the sampled fields

From `ū ∈ C⁴` with `|D^mū| ≤ P_u(1 + |y|)^{-10}` (`m ≤ 4`, Proposition 16.2) and tests `f, f_2` with support radius and
`C^{12}` norm at most `K < r`:
* `psi_decay`: `Ψ̃ = ū χ(·/r)` is `C³` with constant `8C_bP_u`;
* `source_decay`: the bounds on `h = ζΨ̃_r - f_r` and its first differences (constant `|ζ|P₃ + K(1 + K)^{10}`);
* `diff_decay`: sampled differences within `ℓ` (`3ℓ ≤ r`) of a function with decay, at the second point;
* `prod_decay`: `F = f_2ū` is differentiable with `|DF| ≤ 2KP_u`, vanishes beyond `K`, and decays with constant `2KP_u`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.PHomresp

open QD.Lib.ResponseWeight


/-- **Sampled differences within `ℓ`**, at the second point. -/
lemma diff_decay {N : ℕ} {P r : ℝ} {ℓ : ℕ} {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : ContDiff ℝ N F) (hD : DecayBound N P F) (hN : 1 ≤ N)
    (hr : 0 < r) (hℓ : 3 * (ℓ : ℝ) ≤ r) (x y : Site) (hxy : supDist x y ≤ ℓ) :
    ‖F (samplePt r x) - F (samplePt r y)‖ ≤ 2 ^ 10 * P * (3 * ℓ / r) * wt r y := by
  have hP := decay_P_nonneg hD
  have h3 : Site.norm (x - y) ≤ 3 * (ℓ : ℝ) := (site_norm_le_three_supDist x y).trans (by gcongr)
  have h := sample_diff_le hF hD hN hr (x := y) (y := x) (h3.trans hℓ)
  have hw := (wt_pos hr y).le
  calc ‖F (samplePt r x) - F (samplePt r y)‖ ≤ 2 ^ 10 * P * wt r y * (Site.norm (x - y) / r) := h
    _ ≤ 2 ^ 10 * P * wt r y * (3 * ℓ / r) := by gcongr
    _ = _ := by ring

/-- **The cut-off decaying solution.** -/
lemma psi_decay {Cb Pu r : ℝ} (hCb : ∀ k ≤ 3, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ Cb) (hr : 1 ≤ r) {u : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hu : ContDiff ℝ 4 u) (hD : DecayBound 4 Pu u) :
    ContDiff ℝ 3 (cutPsi r u) ∧ DecayBound 3 (2 ^ 3 * Cb * Pu) (cutPsi r u) :=
  ⟨contDiff_cutPsi (hu.of_le (by norm_num)), decayBound_cutPsi hCb hr (hu.of_le (by norm_num))
    (fun m hm y => hD m (hm.trans (by norm_num)) y)⟩

/-- **The source field `h = ζΨ̃_r - f_r`.** -/
lemma source_decay {P₃ K r : ℝ} {ζ : ℂ} (hr : 1 ≤ r) (hK : 0 ≤ K) {Ψ f : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ)
    (hD : DecayBound 3 P₃ Ψ) (hf : IsTestFunctionWithin K f) :
    (∀ x, ‖ζ * psiS r Ψ x - f (samplePt r x)‖ ≤ (‖ζ‖ * P₃ + K * (1 + K) ^ 10) * wt r x) ∧
    (∀ x k, ‖(ζ * psiS r Ψ (x + coordVec k) - f (samplePt r (x + coordVec k))) - (ζ * psiS r Ψ x - f (samplePt r x))‖ ≤
      2 ^ 10 * (‖ζ‖ * P₃ + K * (1 + K) ^ 10) * wt r x / r) := by
  have hr0 : 0 < r := by linarith
  have hDf := decayBound_of_test hK hf
  have hfc : ContDiff ℝ (12 : ℕ) f := contDiff_infty.1 hf.1 12
  have hP₃ := decay_P_nonneg hD
  have hw : ∀ x, 0 ≤ wt r x := fun x => (wt_pos hr0 x).le
  have h0 : ∀ {N : ℕ} {P : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℂ}, DecayBound N P F → ∀ x, ‖F (samplePt r x)‖ ≤ P * wt r x := fun hD x => by
    have h := hD 0 (Nat.zero_le _) (samplePt r x)
    rwa [norm_iteratedFDeriv_zero, decay_samplePt hr0] at h
  have hn1' : ∀ k (x : Site), Site.norm (x + coordVec k - x) = 1 := fun k x => by
    rw [add_sub_cancel_left, site_norm_coordVec]
  constructor
  · intro x
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := h0 hD x
    have h2 := h0 hDf x
    unfold psiS
    calc ‖ζ‖ * ‖Ψ (samplePt r x)‖ + ‖f (samplePt r x)‖ ≤ ‖ζ‖ * (P₃ * wt r x) + K * (1 + K) ^ 10 * wt r x :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      _ = _ := by ring
  · intro x k
    have hxy : Site.norm (x + coordVec k - x) ≤ r := by rw [hn1' k x]; exact hr
    have h1 := sample_diff_le hΨ hD (by norm_num) hr0 hxy
    have h2 := sample_diff_le hfc hDf (by norm_num) hr0 hxy
    rw [hn1' k x] at h1 h2
    have e : (ζ * psiS r Ψ (x + coordVec k) - f (samplePt r (x + coordVec k))) - (ζ * psiS r Ψ x - f (samplePt r x)) =
        ζ * (Ψ (samplePt r (x + coordVec k)) - Ψ (samplePt r x)) -
          (f (samplePt r (x + coordVec k)) - f (samplePt r x)) := by unfold psiS; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc ‖ζ‖ * ‖Ψ (samplePt r (x + coordVec k)) - Ψ (samplePt r x)‖ + ‖f (samplePt r (x + coordVec k)) - f (samplePt r x)‖
        ≤ ‖ζ‖ * (2 ^ 10 * P₃ * wt r x * (1 / r)) + 2 ^ 10 * (K * (1 + K) ^ 10) * wt r x * (1 / r) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      _ = _ := by ring

/-- **The product `f_2ū`.** -/
lemma prod_decay {K Pu : ℝ} (hK : 0 ≤ K) {f₂ u : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IsTestFunctionWithin K f₂) (hu : ContDiff ℝ 4 u)
    (hD : DecayBound 4 Pu u) :
    ContDiff ℝ 1 (fun y => f₂ y * u y) ∧ DecayBound 1 (2 * K * Pu) (fun y => f₂ y * u y) ∧
      Differentiable ℝ (fun y => f₂ y * u y) ∧ (∀ y, ‖fderiv ℝ (fun y => f₂ y * u y) y‖ ≤ 2 * K * Pu) ∧
      ∀ y, K < ‖y‖ → f₂ y * u y = 0 := by
  have hf1 : ContDiff ℝ 1 f₂ := hf.1.of_le (by exact_mod_cast le_top)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hc : ContDiff ℝ 1 (fun y => f₂ y * u y) := hf1.mul hu1
  have hD1 : DecayBound 1 (2 ^ 1 * K * Pu) (fun y => f₂ y * u y) :=
    decayBound_mul hK hf1 hu1 (fun i hi y => hf.2.2 i (by omega) y) (fun m hm y => hD m (by omega) y)
  rw [pow_one] at hD1
  have hP : 0 ≤ Pu := decay_P_nonneg hD
  refine ⟨hc, hD1, hc.differentiable one_ne_zero, fun y => ?_, fun y hy => by rw [test_eq_zero hf hy, zero_mul]⟩
  rw [← norm_iteratedFDeriv_one]
  refine (hD1 1 le_rfl y).trans ?_
  have h1 : (1 + ‖y‖) ^ (-10 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg y]))
  have : 0 ≤ 2 * K * Pu := by positivity
  nlinarith

end QD.PHomresp
