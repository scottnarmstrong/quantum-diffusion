module

public import QD.Proofs.ContinuationLocal.Good
public import QD.Proofs.ContinuationLocal.Near
public import QD.Proofs.ContinuationLocal.Far
public import QD.Proofs.ContinuationLocal.Misc

/-!
# Lemma 11.3: Steps 3 and 4 at both scales

From the block bounds of Step 3 (the block test for the first approximation, exponential
conjugation for the second) and the bounds of Step 2, for `h₀ ≥ H(N)` every coefficient has entries at most `h₀^{-10^5}` beyond
`n'/100` and at most `(n + M)^{-N}` beyond `n''/100` from its root.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx

namespace QD.ContinuationLocal

lemma le_U₂Of {k : ℕ} {w wQ : ℝ} (hw : 0 ≤ w) : wQ ≤ U₂Of k (UOf k w) wQ := by
  unfold U₂Of UOf
  have : 0 ≤ (2 * (k : ℝ) + 1) * (3 * ((2 * (k : ℝ) + 1) * (w + 1)) + 1) := by positivity
  linarith

/-- Steps 3-4: localization at both scales, for `h₀ = x ≥ H`. -/
theorem localize {cE C₀ A₀ Cd Cgrid : ℝ} (hcE : 0 < cE) (hC₀ : 1 ≤ C₀) (hCg : 0 < Cgrid) (q : ℕ) (hq : 10 ^ 14 ≤ q)
    (N : ℕ) : ∃ H : ℝ, 8 ≤ H ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (M n : ℕ) (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ)
      (wQ s s' x R : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Δ vs : ℂ) (Q : Prop),
    H ≤ x → IsCubeOfSide Λ n → x ≤ n → 1 ≤ M → (M : ℝ) ≤ x → 1 ≤ R → R ≤ x → R ^ 10 ≤ 2 * x →
    Real.log ((n : ℝ) + M) ≤ R →
    WalkOK S → (cplx S)ᵀ = cplx S → 𝒬ᵀ = 𝒬 → Rng id wQ 𝒬 → ‖𝒬‖ ≤ 1 → 0 ≤ wQ → wQ ≤ 2 * Cgrid * x →
    0 ≤ 1 - s → 1 - s ≤ 1 → 0 ≤ s' - s → s' - s ≤ 1 → 0 ≤ 1 - s' → 1 - s' ≤ 1 →
    ‖G₁‖ ≤ 4 * x ^ 4 → ‖G₂‖ ≤ 4 * x ^ 4 →
    (∃ b hd : ℝ, 0 ≤ b ∧ b ≤ 2 * x ∧ 0 < hd ∧ hd ≤ 2 * x * (Cd + (2 * x) ^ (1 / 10 ^ 8 : ℝ)) ∧
      ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G' = G₁ ∨ G' = G₂) → ∀ y z : Λ, 0 < supDist y.1 z.1 →
        ‖block G' y z‖ ≤ b * (hd / supDist y.1 z.1) ^ q) →
    (∃ b₂ : ℝ, 0 < b₂ ∧ b₂ ≤ 4 * R ^ 2 * x ^ 2 ∧
      ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G' = G₁ ∨ G' = G₂) → ∀ y z : Λ,
        ‖block G' y z‖ ≤ 2 * b₂ * Real.exp (-(cE * supDist y.1 z.1) / (1 + R ^ 2 * b₂))) →
    InvBound C₀ (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)) →
    InvBound C₀ (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)) →
    InvBound C₀ (1 - ((s' - s : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)) →
    InvBound C₀ (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂)) →
    ‖vs‖ ≤ 1 → ‖((1 - s' : ℝ) : ℂ) / (Δ + (1 - s' : ℝ) * vs)‖ ≤ A₀ → ‖alphaTau (1 - s') Δ vs‖ ≤ A₀ →
    (Q → Δ = 0) →
    (Q → InvBound C₀ (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (twoRes G₁ G₂) * (1 - cplx S)))) →
    Good S 𝒬 Δ vs s s' G₁ G₂ Q (x ^ ((1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ)) / 100) (x ^ (-(10 : ℝ) ^ (5 : ℕ))) ∧
    Good S 𝒬 Δ vs s s' G₁ G₂ Q (x ^ (7 : ℝ) / 100) (((n : ℝ) + M) ^ (-(N : ℝ))) := by
  set K := (C₀ + 1) ^ 2 * (2 * C₀) ^ 2 with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨H₁, hH8, hH₁C, hH₁⟩ := near_numbers (max C₀ A₀) K Cd Cgrid hK q hq
  set P : ℝ := 11000 + N with hPdef
  have hP0 : 0 ≤ P := by positivity
  set B : ℝ := 2 * P * K + 5 with hBdef
  set H₂ : ℝ := 200 * (64 * B ^ 2 * (5 * (P + 10) / cE + 1)) + 2000 * Cgrid with hH₂
  refine ⟨max H₁ H₂, hH8.trans (le_max_left _ _), ?_⟩
  intro Λ M n S 𝒬 wQ s s' x R G₁ G₂ Δ vs Q hx hΛ hxn hM1 hMx hR1 hRx hR10 hlog hS hSs hQs hQr hQn hwQ0 hwQ hs0 hs1 hss
    hss1 hτ0 hτ1 hG₁n hG₂n hnear hfar hI₁ hI₂ hL hR hvs hc hα hQ0 hF
  have hxH₁ : H₁ ≤ x := (le_max_left _ _).trans hx
  have hxH₂ : H₂ ≤ x := (le_max_right _ _).trans hx
  have hx8 : 8 ≤ x := hH8.trans hxH₁
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hCx : C₀ ≤ x := ((le_max_left _ _).trans hH₁C).trans hxH₁
  have hAx : A₀ ≤ x := ((le_max_right _ _).trans hH₁C).trans hxH₁
  obtain ⟨hnearG, hnearR⟩ := hH₁ x hxH₁
  -- the size of `v - v_*`
  have hv8 : ∀ y, ‖traceGap (siteTraces G₁) (siteTraces G₂) y - vs‖ ≤ x ^ 6 := by
    intro y
    refine (norm_traceGap_sub_le G₁ G₂ vs y).trans ?_
    have h6 : 8 * x ^ 4 + 1 ≤ x ^ 6 := by
      have h2 : (8 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx8 2
      have e : x ^ 6 = x ^ 2 * x ^ 4 := by ring
      have h4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
      have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ x ^ 4 by positivity)
      rw [← e] at h5
      norm_num at h5
      linarith
    linarith
  have hGx : ∀ {W : ℝ}, x ≤ W → 4 * x ^ 4 ≤ W ^ 5 / 2 := by
    intro W hW
    have h1 : x ^ 5 ≤ W ^ 5 := pow_le_pow_left₀ hx0.le hW 5
    have e : x ^ 5 = x * x ^ 4 := by ring
    have h4 : 0 ≤ x ^ 4 := by positivity
    have h5 := mul_le_mul_of_nonneg_right hx8 h4
    rw [← e] at h5
    linarith
  obtain ⟨b, hd, hb0, hb, hd0, hdle, hblk⟩ := hnear
  obtain ⟨b₂, hb₂0, hb₂, hexp⟩ := hfar
  refine ⟨?_, ?_⟩
  · -- the first approximation: `W = h₀`
    set w : ℝ := x ^ ((1 : ℝ) + 2 / 10 ^ 7) with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow hx1 (by norm_num)
    have hw0 : 0 ≤ w := by linarith
    have hCgx : 0 ≤ 2 * Cgrid * x := by have := mul_pos hCg hx0; linarith
    have hlev := level_of (M := M) (C := C₀) (P := 111000) (L := Real.log x) (w := w) (wQ := 2 * Cgrid * x)
      (by linarith) hC₀ hCx (by norm_num) le_rfl hw0 hCgx hM1
      (hMx.trans (le_self_pow₀ hx1 (by norm_num)))
    have hδ0 : 0 ≤ x ^ (-(111000 : ℝ)) := Real.rpow_nonneg hx0.le _
    have hδ1 : x ^ (-(111000 : ℝ)) ≤ 1 / 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show -(111000 : ℝ) ≤ -1 by norm_num)
      rw [Real.rpow_neg_one] at this
      have : x⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hx0 (by norm_num)]; linarith
      linarith
    have hap : ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G' = G₁ ∨ G' = G₂) → ‖G'‖ ≤ 4 * x ^ 4 →
        Ap x (x ^ (-(111000 : ℝ))) opn (Rng Prod.fst w) 5 G' := by
      intro G' hG' hn
      refine ap_of_blocks hδ0 hδ1 (hn.trans (hGx le_rfl)) (fun j => b * (hd / (j : ℝ)) ^ q)
        (fun j => mul_nonneg hb0 (pow_nonneg (div_nonneg hd0.le (Nat.cast_nonneg _)) _)) (fun y z hyz => hblk G' hG' y z (by
          have : (0 : ℝ) < supDist y.1 z.1 := lt_of_lt_of_le (by linarith) hyz.le
          exact_mod_cast this)) (fun y => ?_)
      refine (row_sum_poly_le hb0 hd0 hw1 (by omega) y).trans ?_
      exact hnearG b hd hb0 hb hd0 hdle
    have hgood := good_of_level hlev hS hSs hs0 hs1 hss hss1 hτ0 hτ1 (hap G₁ (Or.inl rfl) hG₁n)
      (hap G₂ (Or.inr rfl) hG₂n) hI₁ hI₂ hL hR hQs hQr hQn hwQ0
      (hwQ.trans (le_U₂Of hw0))
      (hc.trans hAx) (hα.trans hAx) hv8 hQ0 hF
    refine hgood.mono ?_ (le_of_eq ?_)
    · refine (radius_le _ hw0).trans (le_trans ?_ hnearR)
      have hk := two_kOf_add_one_le (C := C₀) (P := 111000) (L := Real.log x)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hx1)) hK.le)
      rw [← hKdef] at hk
      have hk0 : 0 ≤ 2 * (kOf C₀ 111000 (Real.log x) : ℝ) + 1 := by positivity
      have hsq := pow_le_pow_left₀ hk0 hk 2
      have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ w + 1 by linarith)
      linarith
    · rw [show 2200 * 5 = ((11000 : ℕ) : ℕ) from rfl, ← Real.rpow_natCast, ← Real.rpow_add hx0]
      norm_num
  · -- the second approximation: `W = n + M`
    set W : ℝ := (n : ℝ) + M with hW
    have hxW : x ≤ W := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have : x ≤ (n : ℝ) := hxn
      linarith
    have hW0 : 0 < W := by linarith
    have hR0 : 0 ≤ R := by linarith
    have hCgx : 0 ≤ 2 * Cgrid * x := by have := mul_pos hCg hx0; linarith
    set w : ℝ := (P + 10) * R * (1 + 4 * R ^ 4 * x ^ 2) / cE with hw
    have hwpos : 0 ≤ w :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hR0) (by positivity)) hcE.le
    have hlev := level_of (M := M) (W := W) (C := C₀) (P := P) (L := R) (w := w) (wQ := 2 * Cgrid * x)
      (by linarith) hC₀ (hCx.trans hxW) (by rw [hPdef]; have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith) hlog
      hwpos hCgx hM1
      ((hMx.trans hxW).trans (le_self_pow₀ (by linarith) (by norm_num)))
    have hδ0 : 0 ≤ W ^ (-P) := Real.rpow_nonneg hW0.le _
    have hδ1 : W ^ (-P) ≤ 1 / 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ W by linarith)
        (show -P ≤ -1 by rw [hPdef]; have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith)
      rw [Real.rpow_neg_one] at this
      have : W⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hW0 (by norm_num)]; linarith
      linarith
    have hap : ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G' = G₁ ∨ G' = G₂) → ‖G'‖ ≤ 4 * x ^ 4 →
        Ap W (W ^ (-P)) opn (Rng Prod.fst w) 5 G' := by
      intro G' hG' hn
      refine ap_of_blocks hδ0 hδ1 (hn.trans (hGx hxW))
        (fun j => 2 * b₂ * Real.exp (-(cE * (j : ℝ)) / (1 + R ^ 2 * b₂)))
        (fun j => mul_nonneg (by linarith) (Real.exp_pos _).le)
        (fun y z _ => hexp G' hG' y z) (fun y => ?_)
      exact far_row hΛ (by rw [hW]; have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith) (by linarith) hR1 (hRx.trans hxW) hlog hx0.le hxW hb₂0 hb₂ hcE hw hP0 y
    have hgood := good_of_level hlev hS hSs hs0 hs1 hss hss1 hτ0 hτ1 (hap G₁ (Or.inl rfl) hG₁n)
      (hap G₂ (Or.inr rfl) hG₂n) hI₁ hI₂ hL hR hQs hQr hQn hwQ0
      (hwQ.trans (le_U₂Of hwpos))
      (hc.trans (hAx.trans hxW)) (hα.trans (hAx.trans hxW))
      (fun y => (hv8 y).trans (pow_le_pow_left₀ hx0.le hxW 6)) hQ0 hF
    refine hgood.mono ?_ (le_of_eq ?_)
    · refine (radius_le _ hwpos).trans ?_
      have hk := two_kOf_add_one_le (C := C₀) (P := P) (L := R) (mul_nonneg (mul_nonneg hP0 hR0) hK.le)
      rw [← hKdef] at hk
      have hBR : 2 * (P * R * K) + 5 ≤ B * R := by
        rw [hBdef]
        have e : (2 * P * K + 5) * R = 2 * (P * R * K) + 5 * R := by ring
        rw [e]
        linarith
      have hk0 : 0 ≤ 2 * (kOf C₀ P R : ℝ) + 1 := by positivity
      have hsq := pow_le_pow_left₀ hk0 (hk.trans hBR) 2
      have hfin := far_radius (B := B) (P' := P + 10) (Cg := Cgrid) (x := x) (R := R) (by linarith) hcE hCg.le hx1
        hR1 hR10 hxH₂
      rw [← hw] at hfin
      have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ w + 1 by linarith)
      linarith
    · rw [show 2200 * 5 = ((11000 : ℕ) : ℕ) from rfl, ← Real.rpow_natCast, ← Real.rpow_add hW0, hPdef]
      congr 1
      push_cast
      ring

end QD.ContinuationLocal
