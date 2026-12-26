module

public import QD.Proofs.M8Distances.Displace
public import QD.Proofs.M8Distances.Entries

/-!
# Lemma 13.8: the jump of a normalized displacement error at a correction (proof of Lemma 13.8)

"For the normalized pure displacement errors when `h̃ ≤ 2h`, apply a smooth cutoff to the displacement at radius
`Ch̃_in ℓ_in^{4·10⁻⁸}`. The multiplier norm is bounded by the Fourier `L¹` norm of the cutoff times the monomial ... Rescaling gives
a factor at most `Cℓ_in^{1000·10⁻⁸}`. On the complement, Step 1 absorbs even `n^{200}` and the sum over entries. By (13.18)
the normalized changes are at most `ℓ_in^{-700}`."

At a correction both sides have the same time, so the cutoff radius is taken at the band threshold of that time,
`r = h̃ℓ_in^{3·10⁻⁸}`; then `r/h ≤ 2ℓ_in^{3·10⁻⁸}` while `h̃ ≤ 2h`.
* `displacementError_jump_le`: `e(X') ≤ e(X) + K(r/h)^{200}ε + |Λ|L^{200}h^{-202}δ` from `‖X' - X‖ ≤ εh²`, the far entries
  `≤ δ` and the multiplier bound `K` (the input `M7aFourierCutoffClaim`, through `MultBound`).
* `norm_twoRes_sub_far_le`: the far entries of `𝒳(G', G'^*) - 𝒳(G, G^*)` from the band bounds (13.19) at both sides.
* `cutPart_le`, `farPart_le`: the numerics, with `ε = ℓ_in^{-900}` ((13.18)), the band bound `ℓ_in^{-10⁻⁸q_*}` and the
  inequalities of (13.10) (`n³ ≤ ℓ_in^{C_vol}`, `10¹⁰C_vol < 10⁻⁸q_*`).
* `displacementError_jump`: the change is at most `ℓ_in^{-700}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

open QD.Lib.CutoffMultiplier

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma rpow_neg_two_eq {h : ℝ} (hh : 0 < h) : h ^ (-2 : ℝ) = (h ^ 2)⁻¹ := by
  rw [Real.rpow_neg hh.le, Real.rpow_two]

/-- **The jump of a displacement error, deterministic form.** -/
lemma displacementError_jump_le {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) (hχ01 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1)
    {i : Fin 3} {K : ℝ} (hK : MultBound χ i K) (hK0 : 0 ≤ K) {τ η r L δ ε : ℝ} (htot : 0 < τ + η) (hr : 0 < r)
    (hδ : 0 ≤ δ) (X X' Kw : Matrix Λ Λ ℂ) (hX : ‖X' - X‖ ≤ ε * heightLength τ η ^ 2)
    (hfar : ∀ x y : Λ, r < ‖(fun j => ((x.1 - y.1) j : ℝ))‖ → ‖(X' - X) x y‖ ≤ δ)
    (hdiam : ∀ x y : Λ, |(((x.1 - y.1) i : ℤ) : ℝ)| ≤ L) :
    displacementError τ η i X' Kw ≤ displacementError τ η i X Kw +
      (K * (r / heightLength τ η) ^ 200 * ε + Λ.card * (L ^ 200 * (heightLength τ η ^ 202)⁻¹ * δ)) := by
  have hh : 0 < heightLength τ η := Real.rpow_pos_of_pos htot _
  have e1 := displacementError_le htot.le i X X' Kw
  have e2 := norm_dispMat_le hχ hχ01 hK hr hh hδ (X' - X) hfar hdiam
  rw [rpow_neg_two_eq hh] at e1
  have h3 : (heightLength τ η ^ 2)⁻¹ * ‖X' - X‖ ≤ ε := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h4 : K * (r / heightLength τ η) ^ 200 * (heightLength τ η ^ 2)⁻¹ * ‖X' - X‖ ≤
      K * (r / heightLength τ η) ^ 200 * ε := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- **The far entries of the change of `X⁺`**: with the band bounds `β` beyond `r` for `G` and `G'` and `‖G‖, ‖G'‖ ≤ B`, the
entries of `𝒳(G', G'^*) - 𝒳(G, G^*)` with `|x - y|_∞ > r` are at most `2βB`. -/
lemma norm_twoRes_sub_far_le (hM : 0 < M) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {r β B : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hG : ‖G‖ ≤ B) (hG' : ‖G'‖ ≤ B)
    (hb : ∀ (i : Fin 3) (x y : Λ), r < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G x y‖ ≤ β)
    (hb' : ∀ (i : Fin 3) (x y : Λ), r < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G' x y‖ ≤ β) (x y : Λ)
    (hxy : r < ‖fun j => ((x.1 - y.1) j : ℝ)‖) : ‖(twoRes G' G'ᴴ - twoRes G Gᴴ) x y‖ ≤ 2 * (β * B) := by
  rw [Matrix.sub_apply]
  have h1 := norm_twoRes_far_le hM hr hβ hG' hb' x y hxy
  have h2 := norm_twoRes_far_le hM hr hβ hG hb x y hxy
  linarith [norm_sub_le (twoRes G' G'ᴴ x y) (twoRes G Gᴴ x y)]

/-- **The cut-off part**: `K(r/h)^{200}ℓ_in^{-900} ≤ ℓ_in^{-800}` for `r ≤ 2hℓ_in^{3·10⁻⁸}` and `K·2^{200} ≤ ℓ_in^{99}`. -/
lemma cutPart_le {L r h K : ℝ} (hL : 1 ≤ L) (hh : 0 < h) (hr : 0 ≤ r) (hrh : r ≤ 2 * h * L ^ (3 / 10 ^ 8 : ℝ))
    (hK0 : 0 ≤ K) (hK : K * 2 ^ 200 ≤ L ^ (99 : ℝ)) : K * (r / h) ^ 200 * L ^ (-900 : ℝ) ≤ L ^ (-800 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have h1 : r / h ≤ 2 * L ^ (3 / 10 ^ 8 : ℝ) := by
    rw [div_le_iff₀ hh]; linarith
  have h2 : (r / h) ^ 200 ≤ 2 ^ 200 * L := by
    calc (r / h) ^ 200 ≤ (2 * L ^ (3 / 10 ^ 8 : ℝ)) ^ 200 := pow_le_pow_left₀ (by positivity) h1 200
      _ = 2 ^ 200 * L ^ ((3 / 10 ^ 8 : ℝ) * 200) := by
          rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le]; norm_num
      _ ≤ 2 ^ 200 * L := by
          gcongr
          calc L ^ ((3 / 10 ^ 8 : ℝ) * 200) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
            _ = L := Real.rpow_one L
  calc K * (r / h) ^ 200 * L ^ (-900 : ℝ) ≤ K * (2 ^ 200 * L) * L ^ (-900 : ℝ) := by gcongr
    _ = K * 2 ^ 200 * (L ^ (1 : ℝ) * L ^ (-900 : ℝ)) := by rw [Real.rpow_one]; ring
    _ ≤ L ^ (99 : ℝ) * (L ^ (1 : ℝ) * L ^ (-900 : ℝ)) := by gcongr
    _ = L ^ (-800 : ℝ) := by rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num

/-- **The complement**: with `|Λ| ≤ n³ ≤ ℓ_in^{C_vol}`, `h ≥ 1`, `B ≤ ℓ_in^{C_vol}`, `10¹⁰C_vol < 10⁻⁸q_*` and `C_vol ≥ 2`,
`|Λ| n^{200} h^{-202} · 2ℓ_in^{-10⁻⁸q_*}B ≤ ℓ_in^{-800}`. -/
lemma farPart_le {L Cvol B h : ℝ} {n qstar : ℕ} (card : ℝ) (hL : 2 ≤ L) (hC : 2 ≤ Cvol) (hn : 1 ≤ n)
    (hn3 : (n : ℝ) ^ 3 ≤ L ^ Cvol) (hcard : card ≤ (n : ℝ) ^ 3)
    (hq : (10 : ℝ) ^ (10 : ℕ) * Cvol < (10 : ℝ) ^ (-8 : ℤ) * qstar) (hB0 : 0 ≤ B) (hB : B ≤ L ^ Cvol) (hh : 1 ≤ h) :
    card * ((n : ℝ) ^ 200 * (h ^ 202)⁻¹ * (2 * (L ^ (-(1 / 10 ^ 8 : ℝ) * qstar) * B))) ≤ L ^ (-800 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn : card * (n : ℝ) ^ 200 ≤ L ^ (68 * Cvol) := by
    calc card * (n : ℝ) ^ 200 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 200 := by gcongr
      _ ≤ ((n : ℝ) ^ 3) ^ 68 := by
          rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hn1 (by norm_num)
      _ ≤ (L ^ Cvol) ^ 68 := pow_le_pow_left₀ (by positivity) hn3 68
      _ = L ^ (68 * Cvol) := by
          rw [← Real.rpow_natCast (L ^ Cvol), ← Real.rpow_mul hL0.le]; norm_num [mul_comm]
  have hhinv : (h ^ 202)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hh)
  have he : (68 * Cvol) + (-(1 / 10 ^ 8 : ℝ) * qstar) + Cvol ≤ -801 := by
    have : (10 : ℝ) ^ (-8 : ℤ) = 1 / 10 ^ 8 := by norm_num
    rw [this] at hq
    nlinarith
  calc card * ((n : ℝ) ^ 200 * (h ^ 202)⁻¹ * (2 * (L ^ (-(1 / 10 ^ 8 : ℝ) * qstar) * B)))
        = card * (n : ℝ) ^ 200 * (h ^ 202)⁻¹ * (2 * (L ^ (-(1 / 10 ^ 8 : ℝ) * qstar) * B)) := by ring
    _ ≤ L ^ (68 * Cvol) * 1 * (2 * (L ^ (-(1 / 10 ^ 8 : ℝ) * qstar) * L ^ Cvol)) := by
        gcongr
    _ = 2 * L ^ ((68 * Cvol) + (-(1 / 10 ^ 8 : ℝ) * qstar) + Cvol) := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0]; ring
    _ ≤ L * L ^ (-801 : ℝ) :=
        mul_le_mul hL (Real.rpow_le_rpow_of_exponent_le (by linarith) he) (by positivity) hL0.le
    _ = L ^ (-800 : ℝ) := by
        rw [show L * L ^ (-801 : ℝ) = L ^ (1 : ℝ) * L ^ (-801 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hL0]
        norm_num

lemma two_rpow_neg_le {L : ℝ} (hL : 2 ≤ L) : 2 * L ^ (-800 : ℝ) ≤ L ^ (-700 : ℝ) := by
  have hL0 : 0 < L := by linarith
  calc 2 * L ^ (-800 : ℝ) ≤ L ^ (100 : ℝ) * L ^ (-800 : ℝ) := by
        gcongr
        calc (2 : ℝ) ≤ L := hL
          _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = L ^ (-700 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num

end QD.M8Distances
