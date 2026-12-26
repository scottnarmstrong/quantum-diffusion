module

public import QD.Proofs.M8Distances.DistFacts

/-!
# Lemma 13.8, the strict-bounds step: the last link of the distance chain at a mesh horizon (proof of Lemma 13.8)

Step 3 bounds the last piece `[c, t]` of the chain only at a mesh horizon `s' ∈ [t, t + δ]`:
`dist_{1-s'}(cont_{s'-c}X_c, cont_{s'-t}X_t) ≤ ε`. With both data within `ρ ≤ R₂` of the reference (at `c` and at `t`), the sizes of
`DistFacts` give `b = B/η` in `mesh_last_step` (`B = 1 + (C₂ + 1)R₂`), and the error is at most `ε + C_l δ η^{-6}`
(`mesh_err_le`): `distOpp_last_link`. The repeated pair is direct (`norm_continuation_sub_le`): `distSame_last_link`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

/-- `1 + x/η ≤ B/η` for `0 < η ≤ 1`, `1 + x ≤ B`. -/
lemma one_add_div_le {η x B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hB : 1 + x ≤ B) : 1 + x / η ≤ B / η := by
  rw [le_div_iff₀ hη, add_mul, div_mul_cancel₀ _ hη.ne']
  linarith

/-- The error of `mesh_last_step` at `b = B/η`. -/
lemma mesh_err_le {η t s' ε δ B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1)
    (hδ : s' - t ≤ δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B) :
    (η + (1 - t)) / (η + (1 - s')) * ε + 2 * ((1 - t) + η) * (B / η) * ((B / η) ^ 2 * δ) +
      28 * (B / η) ^ 3 * ((B / η) ^ 2 * δ) * ((η + (1 - t)) / η) ≤
      ε + (1 + 4 * B ^ 3 + 56 * B ^ 5) * δ * η⁻¹ ^ 6 := by
  set u := η⁻¹ with hu
  have hu0 : 0 ≤ u := inv_nonneg.2 hη.le
  have hu1 : 1 ≤ u := (one_le_inv₀ hη).2 hη1
  have huη : u * η = 1 := inv_mul_cancel₀ hη.ne'
  have hδ0 : 0 ≤ δ := by linarith
  have e1 : B / η = B * u := div_eq_mul_inv _ _
  have r1 : (η + (1 - t)) / (η + (1 - s')) ≤ 1 + δ * u := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : δ * u * (η + (1 - s')) = δ * (u * η) + δ * u * (1 - s') := by ring
    have h2 : 0 ≤ δ * u * (1 - s') := mul_nonneg (mul_nonneg hδ0 hu0) (by linarith)
    rw [huη] at h1
    nlinarith
  have r2 : (η + (1 - t)) / η ≤ 2 * u := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) hu0
  have hB3 : 0 ≤ B ^ 3 * u ^ 3 * δ := by positivity
  have hB5 : 0 ≤ B ^ 5 * u ^ 5 * δ := by positivity
  have k : (η + (1 - t)) / (η + (1 - s')) * ε + 2 * ((1 - t) + η) * (B / η) * ((B / η) ^ 2 * δ) +
      28 * (B / η) ^ 3 * ((B / η) ^ 2 * δ) * ((η + (1 - t)) / η) =
      (η + (1 - t)) / (η + (1 - s')) * ε + (2 * ((1 - t) + η)) * (B ^ 3 * u ^ 3 * δ) +
        28 * (B ^ 5 * u ^ 5 * δ) * ((η + (1 - t)) / η) := by
    rw [e1]
    ring
  rw [k]
  have a1 : (η + (1 - t)) / (η + (1 - s')) * ε ≤ ε + δ * u := by
    have := mul_le_mul_of_nonneg_right r1 hε0
    nlinarith [mul_nonneg (mul_nonneg hδ0 hu0) (sub_nonneg.2 hε1)]
  have a2 : (2 * ((1 - t) + η)) * (B ^ 3 * u ^ 3 * δ) ≤ 4 * (B ^ 3 * u ^ 3 * δ) :=
    mul_le_mul_of_nonneg_right (by linarith) hB3
  have a3 : 28 * (B ^ 5 * u ^ 5 * δ) * ((η + (1 - t)) / η) ≤ 28 * (B ^ 5 * u ^ 5 * δ) * (2 * u) :=
    mul_le_mul_of_nonneg_left r2 (by positivity)
  have p1 : u ≤ u ^ 6 := by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 6 by norm_num)
  have p3 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have b1 : δ * u ≤ δ * u ^ 6 := mul_le_mul_of_nonneg_left p1 hδ0
  have b3 : B ^ 3 * u ^ 3 * δ ≤ B ^ 3 * u ^ 6 * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p3 (by positivity)) hδ0
  have e2 : 28 * (B ^ 5 * u ^ 5 * δ) * (2 * u) = 56 * (B ^ 5 * u ^ 6 * δ) := by ring
  have e3 : (1 + 4 * B ^ 3 + 56 * B ^ 5) * δ * u ^ 6 = δ * u ^ 6 + 4 * (B ^ 3 * u ^ 6 * δ) +
      56 * (B ^ 5 * u ^ 6 * δ) := by ring
  rw [e3]
  linarith

/-- **The last link, conjugate pair.** -/
theorem distOpp_last_link (hC : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₂ Cl : ℝ, 0 < R₂ ∧ 0 < Cl ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (c₀ t s' ρ ε δ : ℝ) (vc vt : Λ → ℂ) (Xc Xt : Matrix Λ Λ ℂ), 0 ≤ c₀ → c₀ ≤ t → t ≤ s' → s' ≤ 1 →
      s' - t ≤ δ → 0 ≤ ρ → ρ ≤ R₂ → 0 ≤ ε → ε ≤ 1 →
      WardPair (walkMatrix c Λ) (1 - c₀) (specGap z (conj z)) vc Xc →
      WardPair (walkMatrix c Λ) (1 - t) (specGap z (conj z)) vt Xt →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - c₀) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) vc Xc
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) c₀ (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal ρ →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) vt Xt
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal ρ →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s') (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) vc (continuation (walkMatrix c Λ) (s' - c₀) Xc) vt
        (continuation (walkMatrix c Λ) (s' - t) Xt) ≤ ENNReal.ofReal ε →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) vc (continuation (walkMatrix c Λ) (t - c₀) Xc) vt Xt ≤
        ENNReal.ofReal (ε + Cl * δ * z.im⁻¹ ^ 6) := by
  obtain ⟨R₂, C₂, hR₂, hC₂, hf⟩ := opp_cont_facts hC hc0 hc1 ha hab hb
  set B := 1 + (C₂ + 1) * R₂ with hBdef
  have hB1 : 1 ≤ B := by nlinarith
  refine ⟨R₂, 1 + 4 * B ^ 3 + 56 * B ^ 5, hR₂, by positivity, fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 c₀ t s' ρ ε δ vc vt Xc
    Xt hc₀ hct hts hs1 hδ hρ0 hρ hε0 hε1 hWc hWt hdc hdt hε => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hre : |z.re| < 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨-, -, -, hS, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc' hdeg
  have F := hf Λ hΛ c hc hdeg 𝒢 z hz hη hη1
  have hbB : (1 + C₂ * ρ) / z.im ≤ B / z.im := div_le_div_of_nonneg_right (by nlinarith) hη.le
  obtain ⟨u1, n1⟩ := F c₀ t ρ vc Xc hc₀ hct (hts.trans hs1) hρ0 hρ hWc hdc
  obtain ⟨u2, n2⟩ := F c₀ s' ρ vc Xc hc₀ (hct.trans hts) hs1 hρ0 hρ hWc hdc
  obtain ⟨u3, n3⟩ := F t s' ρ vt Xt (hc₀.trans hct) hts hs1 hρ0 hρ hWt hdt
  obtain ⟨-, n4⟩ := F t t ρ vt Xt (hc₀.trans hct) le_rfl (hts.trans hs1) hρ0 hρ hWt hdt
  rw [sub_self, continuation_zero] at n4
  have hw := im_scStieltjes_pos_of_re hη hre
  have dc := diag_le_of_distOpp hρ0 hdc
  have dt := diag_le_of_distOpp hρ0 hdt
  rw [vStar_conj_eq] at dc dt
  have hT : ∀ (τ : ℝ) (v : Λ → ℂ), 0 ≤ τ → τ ≤ 1 →
      ‖Matrix.diagonal (fun x => v x - (((scStieltjes z).im : ℝ) : ℂ)) * cellAverage 𝒢‖ ≤ ρ →
      ‖transformT (cellAverage 𝒢) τ ((z.im : ℝ) : ℂ) (((scStieltjes z).im : ℝ) : ℂ) v‖ ≤ B / z.im := fun τ v h0 h1 hv =>
    (norm_transformT_real_le _ h0 h1 hη hw.le hv).trans (one_add_div_le hη hη1 (by nlinarith))
  have hQB : ∀ v : Λ → ℂ, ‖Matrix.diagonal (fun x => v x - (((scStieltjes z).im : ℝ) : ℂ)) * cellAverage 𝒢‖ ≤ ρ →
      ‖Matrix.diagonal (fun x => v x - (((scStieltjes z).im : ℝ) : ℂ)) * cellAverage 𝒢‖ ≤ B / z.im * z.im :=
    fun v hv => by rw [div_mul_cancel₀ _ hη.ne']; nlinarith
  rw [specGap_conj_eq, vStar_conj_eq] at hε ⊢
  have hm := mesh_last_step hL hS (cellAverage 𝒢) hη hw (hc₀.trans hct) hts hs1 vc vt Xc Xt
    ((le_div_iff₀ hη).2 (by nlinarith)) hδ ⟨u1, u2, u3⟩ ⟨n2.trans hbB, n1.trans hbB, n3.trans hbB, n4.trans hbB⟩
    ⟨hT _ _ (by linarith) (by linarith) dc, hT _ _ (by linarith) (by linarith) dc,
      hT _ _ (by linarith) (by linarith) dt, hT _ _ (by linarith) (by linarith) dt⟩ ⟨hQB _ dc, hQB _ dt⟩ hε0 hε
  have hnη : ‖((z.im : ℝ) : ℂ)‖ = z.im := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  rw [hnη] at hm
  exact hm.trans (ENNReal.ofReal_le_ofReal (mesh_err_le hη hη1 (hc₀.trans hct) hts hs1 hδ hε0 hε1 hB1))

/-- **The last link, repeated pair.** -/
theorem distSame_last_link (hC : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₂ Cl : ℝ, 0 < R₂ ∧ 0 < Cl ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (c₀ t s' ρ ε δ : ℝ) (Xc Xt : Matrix Λ Λ ℂ), 0 ≤ c₀ → c₀ ≤ t → t ≤ s' → s' ≤ 1 →
      s' - t ≤ δ → 0 ≤ ρ → ρ ≤ R₂ → 0 ≤ ε → ε ≤ 1 →
      distSame (1 - c₀) z.im Xc (walkKernel (walkMatrix c Λ) c₀ (scStieltjes z) (scStieltjes z)) ≤ ρ →
      distSame (1 - t) z.im Xt (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes z)) ≤ ρ →
      distSame (1 - s') z.im (continuation (walkMatrix c Λ) (s' - c₀) Xc) (continuation (walkMatrix c Λ) (s' - t) Xt) ≤
        ε →
      distSame (1 - t) z.im (continuation (walkMatrix c Λ) (t - c₀) Xc) Xt ≤ ε + Cl * δ * z.im⁻¹ ^ 6 := by
  obtain ⟨R₂, C₂, hR₂, hC₂, hf⟩ := same_cont_facts hC hc0 hc1 ha hab hb
  set B := 1 + (C₂ + 1) * R₂ with hBdef
  have hB1 : 1 ≤ B := by nlinarith
  refine ⟨R₂, 1 + 4 * B ^ 3 + 56 * B ^ 5, hR₂, by positivity, fun Λ hΛ c hc hdeg z hz hη hη1 c₀ t s' ρ ε δ Xc Xt hc₀
    hct hts hs1 hδ hρ0 hρ hε0 hε1 hdc hdt hε => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, hS, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc' hdeg
  have F := hf Λ hΛ c hc hdeg z hz hη hη1
  have hbB : (1 + C₂ * ρ) / z.im ≤ B / z.im := div_le_div_of_nonneg_right (by nlinarith) hη.le
  obtain ⟨u1, n1⟩ := F c₀ t ρ Xc hc₀ hct (hts.trans hs1) hρ0 hρ hdc
  obtain ⟨u2, n2⟩ := F c₀ s' ρ Xc hc₀ (hct.trans hts) hs1 hρ0 hρ hdc
  obtain ⟨u3, n3⟩ := F t s' ρ Xt (hc₀.trans hct) hts hs1 hρ0 hρ hdt
  set b' := B / z.im with hb'
  have hb0 : 0 ≤ b' := by positivity
  have hδ0 : 0 ≤ δ := by linarith
  have hS1 := hS
  have k1 : ‖continuation (walkMatrix c Λ) (t - c₀) Xc - continuation (walkMatrix c Λ) (s' - c₀) Xc‖ ≤ δ * b' ^ 2 := by
    refine (norm_continuation_sub_le _ Xc u2 u1).trans ?_
    have h1 : |t - c₀ - (s' - c₀)| ≤ δ := by rw [abs_le]; constructor <;> linarith
    have h2 : ‖continuation (walkMatrix c Λ) (t - c₀) Xc‖ * ‖cplx (walkMatrix c Λ)‖ *
        ‖continuation (walkMatrix c Λ) (s' - c₀) Xc‖ ≤ b' * 1 * b' :=
      mul_le_mul (mul_le_mul (n1.trans hbB) hS1 (norm_nonneg _) hb0) (n2.trans hbB) (norm_nonneg _) (by positivity)
    calc _ ≤ δ * (b' * 1 * b') := mul_le_mul h1 h2 (by positivity) hδ0
      _ = δ * b' ^ 2 := by ring
  have hu0 : IsUnit (1 - ((0 : ℝ) : ℂ) • (Xt * cplx (walkMatrix c Λ))) := by simp
  have k2 : ‖continuation (walkMatrix c Λ) (s' - t) Xt - Xt‖ ≤ δ * b' ^ 2 := by
    have h := norm_continuation_sub_le _ Xt hu0 u3
    rw [continuation_zero] at h
    refine h.trans ?_
    obtain ⟨-, n4⟩ := F t t ρ Xt (hc₀.trans hct) le_rfl (hts.trans hs1) hρ0 hρ hdt
    rw [sub_self, continuation_zero] at n4
    have h1 : |s' - t - 0| ≤ δ := by rw [sub_zero, abs_of_nonneg (by linarith)]; exact hδ
    have h2 : ‖continuation (walkMatrix c Λ) (s' - t) Xt‖ * ‖cplx (walkMatrix c Λ)‖ * ‖Xt‖ ≤ b' * 1 * b' :=
      mul_le_mul (mul_le_mul (n3.trans hbB) hS1 (norm_nonneg _) hb0) (n4.trans hbB) (norm_nonneg _) (by positivity)
    calc _ ≤ δ * (b' * 1 * b') := mul_le_mul h1 h2 (by positivity) hδ0
      _ = δ * b' ^ 2 := by ring
  set A := ‖continuation (walkMatrix c Λ) (s' - c₀) Xc - continuation (walkMatrix c Λ) (s' - t) Xt‖ with hA
  have hεA : (1 - s' + z.im) * A ≤ ε := hε
  have htri : ‖continuation (walkMatrix c Λ) (t - c₀) Xc - Xt‖ ≤ A + 2 * (δ * b' ^ 2) := by
    have e : continuation (walkMatrix c Λ) (t - c₀) Xc - Xt =
        (continuation (walkMatrix c Λ) (s' - c₀) Xc - continuation (walkMatrix c Λ) (s' - t) Xt) +
        (continuation (walkMatrix c Λ) (t - c₀) Xc - continuation (walkMatrix c Λ) (s' - c₀) Xc) +
        (continuation (walkMatrix c Λ) (s' - t) Xt - Xt) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (continuation (walkMatrix c Λ) (s' - c₀) Xc - continuation (walkMatrix c Λ) (s' - t) Xt)
      (continuation (walkMatrix c Λ) (t - c₀) Xc - continuation (walkMatrix c Λ) (s' - c₀) Xc)
    linarith
  have hp' : 0 < z.im + (1 - s') := by linarith
  have hr : (1 - t + z.im) * A ≤ (z.im + (1 - t)) / (z.im + (1 - s')) * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp']
    have := mul_le_mul_of_nonneg_left hεA (by linarith : (0 : ℝ) ≤ z.im + (1 - t))
    calc (1 - t + z.im) * A * (z.im + (1 - s')) = (z.im + (1 - t)) * ((1 - s' + z.im) * A) := by ring
      _ ≤ _ := this
  have hmesh := mesh_err_le hη hη1 (hc₀.trans hct) hts hs1 hδ hε0 hε1 hB1
  rw [← hb'] at hmesh
  have hb1 : 1 ≤ b' := (le_div_iff₀ hη).2 (by nlinarith)
  have hb3 : δ * b' ^ 2 ≤ b' * (b' ^ 2 * δ) :=
    calc δ * b' ^ 2 = δ * b' ^ 2 * 1 := by ring
      _ ≤ δ * b' ^ 2 * b' := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hδ0 (sq_nonneg b'))
      _ = b' * (b' ^ 2 * δ) := by ring
  have h28 : 0 ≤ 28 * b' ^ 3 * (b' ^ 2 * δ) * ((z.im + (1 - t)) / z.im) := by
    have : 0 ≤ (z.im + (1 - t)) / z.im := div_nonneg (by linarith) hη.le
    positivity
  change (1 - t + z.im) * ‖continuation (walkMatrix c Λ) (t - c₀) Xc - Xt‖ ≤ _
  have hpos : 0 ≤ 1 - t + z.im := by linarith
  have m1 : (1 - t + z.im) * (2 * (δ * b' ^ 2)) ≤ 2 * ((1 - t) + z.im) * b' * (b' ^ 2 * δ) := by
    have h := mul_le_mul_of_nonneg_left hb3 (by linarith : (0 : ℝ) ≤ 2 * (1 - t + z.im))
    have e1 : (1 - t + z.im) * (2 * (δ * b' ^ 2)) = 2 * (1 - t + z.im) * (δ * b' ^ 2) := by ring
    have e2 : 2 * ((1 - t) + z.im) * b' * (b' ^ 2 * δ) = 2 * (1 - t + z.im) * (b' * (b' ^ 2 * δ)) := by ring
    rw [e1, e2]
    exact h
  have m2 : (1 - t + z.im) * (A + 2 * (δ * b' ^ 2)) = (1 - t + z.im) * A + (1 - t + z.im) * (2 * (δ * b' ^ 2)) := by
    ring
  calc (1 - t + z.im) * ‖continuation (walkMatrix c Λ) (t - c₀) Xc - Xt‖
      ≤ (1 - t + z.im) * (A + 2 * (δ * b' ^ 2)) := mul_le_mul_of_nonneg_left htri hpos
    _ ≤ (z.im + (1 - t)) / (z.im + (1 - s')) * ε + 2 * ((1 - t) + z.im) * b' * (b' ^ 2 * δ) +
        28 * b' ^ 3 * (b' ^ 2 * δ) * ((z.im + (1 - t)) / z.im) := by rw [m2]; linarith
    _ ≤ _ := hmesh

end QD.M8Distances
