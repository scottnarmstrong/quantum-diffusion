module

public import QD.Proofs.M8Distances.GroupNorm

/-!
# Lemma 13.8: the group derivatives of `C°` at every point of the insertion segment (proof of Lemma 13.8)

The stop clauses bound the distance from the walk only at `u = 0` (the left value) and `u = 1` (the reached right value). At an
intermediate `u`, the factors `‖T_τ‖`, `‖1 - τXS‖` of `norm_circDeriv_le` follow from those at `u = 0` and the change clauses
of (13.17) (`‖P_x(G_u - G)P_x‖ ≤ ℓ_in^{-1000}`) and (13.18) (`‖X_u - X‖ ≤ ℓ_in^{-900}h²`, `τh² ≤ 1`):
* `factor_shift`: `‖T_τ(w')‖ ≤ ‖T_τ(w)‖ + κδ` when `|w' - w| ≤ δ`, `‖1 - τX'S‖ ≤ ‖1 - τXS‖ + |τ|‖X' - X‖`;
* `pairGap_sub`: the trace gap is additive;
* `norm_circDeriv_shift_le`: with distance `≤ μ ≤ 1` at `G`, `‖P_x(G' - G)P_x‖ ≤ 1` and `τ‖𝒳(G', G'^*) - 𝒳(G, G^*)‖ ≤ 1`,
  each group derivative at `G'` satisfies `‖circDeriv G' D‖ ≤ circConst₂ A · (B₁ + B₂)`, a constant depending on `A` only.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The factors move by the change of the data.** -/
lemma factor_shift {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) (𝒢 : Finpartition Λ) {τ : ℝ} {Δ vs : ℂ} {w w' : Λ → ℂ}
    {X X' : Matrix Λ Λ ℂ} {κ δ : ℝ} (hκ : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ κ) (hδ : 0 ≤ δ) (hw : ∀ x, ‖w' x - w x‖ ≤ δ) :
    ‖transformT (cellAverage 𝒢) τ Δ vs w'‖ ≤ ‖transformT (cellAverage 𝒢) τ Δ vs w‖ + κ * δ ∧
      ‖1 - (τ : ℂ) • (X' * cplx S)‖ ≤ ‖1 - (τ : ℂ) • (X * cplx S)‖ + |τ| * ‖X' - X‖ := by
  constructor
  · have h := norm_dT_le 𝒢 hκ hδ hw
    rw [← transformT_sub] at h
    have := norm_sub_norm_le (transformT (cellAverage 𝒢) τ Δ vs w') (transformT (cellAverage 𝒢) τ Δ vs w)
    linarith
  · have e : 1 - (τ : ℂ) • (X' * cplx S) = (1 - (τ : ℂ) • (X * cplx S)) - (τ : ℂ) • ((X' - X) * cplx S) := by
      simp only [Matrix.sub_mul, smul_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
    nlinarith [norm_nonneg (X' - X)]

/-- The trace gap of the conjugate pair is additive. -/
lemma pairGap_sub (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : pairGap G' - pairGap G = pairGap (G' - G) := by
  have h := pairGap_add (G' - G) G
  rw [sub_add_cancel] at h
  rw [h]
  abel

/-- The constant of `norm_circDeriv_shift_le`. -/
noncomputable def circConst₂ (A : ℝ) : ℝ :=
  ((2 + 2 * (1 + 2 / √((4 - A ^ 2) / 64))) * 4 + 1) / √((4 - A ^ 2) / 64) +
    (2 + (1 + 2 / √((4 - A ^ 2) / 64))) * (1 + 2 / √((4 - A ^ 2) / 64))

/-- **The trace transform at a point of the segment**: `‖T_τ(G')‖ ≤ 1 + 2/v₀` from the distance `≤ μ ≤ 1` at `G` and
`‖P_x(G' - G)P_x‖ ≤ 1`. -/
theorem norm_transformT_shift_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒢 : Finpartition Λ) {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) {t μ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hg : SolvesShifted H (walkMatrix c Λ) t z g)
    (hd : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
      (fun x => conj (g x)) (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g)
        (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ) ≤ ENNReal.ofReal μ)
    (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hG : ∀ x, ‖siteProj M x * (G' - shiftedResolvent H (walkMatrix c Λ) t z g) * siteProj M x‖ ≤ 1) :
    ‖transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) (pairGap G')‖ ≤ 1 + 2 / √((4 - A ^ 2) / 64) := by
  set G := shiftedResolvent H (walkMatrix c Λ) t z g
  obtain ⟨hv0, hκ, -, hT, -⟩ := factor_bounds hc hdeg (cellAverage 𝒢) hA hre him him1 ht0 ht1 hμ0 hd
  set v := (scStieltjes z).im
  set v₀ := √((4 - A ^ 2) / 64)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hv₀ : 0 < v₀ := Real.sqrt_pos.2 (by nlinarith)
  have hv : 0 < v := hv₀.trans_le hv0
  have hiv : 1 / v ≤ 1 / v₀ := one_div_le_one_div_of_le hv₀ hv0
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
  have hw : ∀ x, ‖pairGap G' x - pairGap G x‖ ≤ 1 := fun x => by
    rw [← Pi.sub_apply, pairGap_sub]
    exact (norm_pairGap_le _ x).trans ((QD.Lib.M8DistShared.norm_siteTrace_le_siteProj _ x).trans (hG x))
  obtain ⟨hT₁, -⟩ := factor_shift hS 𝒢 (X := twoRes G Gᴴ) (X' := twoRes G' G'ᴴ) (hκ.trans hiv) zero_le_one hw
  have hT0 : ‖transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) (pairGap G)‖ ≤ 1 + 1 / v₀ := by
    rw [pairGap_eq_traceGap hg]
    refine hT.trans ?_
    have : μ / v ≤ 1 / v := div_le_div_of_nonneg_right hμ1 hv.le
    linarith
  have : 1 + 1 / v₀ + 1 / v₀ * 1 = 1 + 2 / v₀ := by ring
  linarith

/-- **A group derivative of `C°` at a point of the segment**, from the distance at `u = 0` and the changes along it. -/
theorem norm_circDeriv_shift_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒢 : Finpartition Λ) {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) {t μ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hg : SolvesShifted H (walkMatrix c Λ) t z g)
    (hd : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
      (fun x => conj (g x)) (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g)
        (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ) ≤ ENNReal.ofReal μ)
    (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hG : ∀ x, ‖siteProj M x * (G' - shiftedResolvent H (walkMatrix c Λ) t z g) * siteProj M x‖ ≤ 1)
    (hGX : (1 - t) * ‖twoRes G' G'ᴴ - twoRes (shiftedResolvent H (walkMatrix c Λ) t z g)
      (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ‖ ≤ 1)
    (D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hD : ∀ x, ‖siteProj M x * D * siteProj M x‖ ≤ B₁)
    (hX : (1 - t) * ‖twoRes D G'ᴴ + twoRes G' Dᴴ‖ ≤ B₂) :
    ‖circDeriv (walkMatrix c Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) G' D‖ ≤ circConst₂ A * (B₁ + B₂) := by
  set G := shiftedResolvent H (walkMatrix c Λ) t z g
  obtain ⟨hv0, hκ, hα, -, hA'⟩ := factor_bounds hc hdeg (cellAverage 𝒢) hA hre him him1 ht0 ht1 hμ0 hd
  set v := (scStieltjes z).im
  set v₀ := √((4 - A ^ 2) / 64)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hv₀ : 0 < v₀ := Real.sqrt_pos.2 (by nlinarith)
  have hv : 0 < v := hv₀.trans_le hv0
  have hiv : 1 / v ≤ 1 / v₀ := one_div_le_one_div_of_le hv₀ hv0
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
  have hw : ∀ x, ‖pairGap G' x - pairGap G x‖ ≤ 1 := fun x => by
    rw [← Pi.sub_apply, pairGap_sub]
    exact (norm_pairGap_le _ x).trans ((QD.Lib.M8DistShared.norm_siteTrace_le_siteProj _ x).trans (hG x))
  obtain ⟨-, hA₁⟩ := factor_shift hS 𝒢 (X := twoRes G Gᴴ) (X' := twoRes G' G'ᴴ) (hκ.trans hiv) zero_le_one hw
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)] at hA₁
  have hT' : ‖transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) (pairGap G')‖ ≤ 1 + 2 / v₀ :=
    norm_transformT_shift_le hc hdeg 𝒢 hA hre him him1 ht0 ht1 hμ0 hμ1 hg hd G' hG
  have hA'' : ‖1 - ((1 - t : ℝ) : ℂ) • (twoRes G' G'ᴴ * cplx (walkMatrix c Λ))‖ ≤ 4 := by linarith
  have hwD : ∀ x, ‖pairGap D x‖ ≤ B₁ := fun x =>
    (norm_pairGap_le D x).trans ((QD.Lib.M8DistShared.norm_siteTrace_le_siteProj D x).trans (hD x))
  have h := norm_circDeriv_le hS 𝒢 (1 - t) _ _ G' D hT' hA'' (hκ.trans hiv) hα hB₁ hwD
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)] at h
  refine h.trans ?_
  have hB₂ : 0 ≤ B₂ := le_trans (mul_nonneg (by linarith) (norm_nonneg _)) hX
  have hb₀ : 0 ≤ 1 + 2 / v₀ := by positivity
  have k1 : ((2 + 2 * (1 + 2 / v₀)) * 4 + 1) * (1 / v₀ * B₁) ≤
      ((2 + 2 * (1 + 2 / v₀)) * 4 + 1) / v₀ * (B₁ + B₂) := by
    have hK : 0 ≤ ((2 + 2 * (1 + 2 / v₀)) * 4 + 1) / v₀ := by positivity
    calc ((2 + 2 * (1 + 2 / v₀)) * 4 + 1) * (1 / v₀ * B₁) = ((2 + 2 * (1 + 2 / v₀)) * 4 + 1) / v₀ * B₁ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  have k2 : (2 + (1 + 2 / v₀)) * (1 + 2 / v₀) * ((1 - t) * ‖twoRes D G'ᴴ + twoRes G' Dᴴ‖) ≤
      (2 + (1 + 2 / v₀)) * (1 + 2 / v₀) * (B₁ + B₂) := by
    gcongr
    linarith
  have e : circConst₂ A * (B₁ + B₂) = ((2 + 2 * (1 + 2 / v₀)) * 4 + 1) / v₀ * (B₁ + B₂) +
      (2 + (1 + 2 / v₀)) * (1 + 2 / v₀) * (B₁ + B₂) := by
    rw [circConst₂]; ring
  rw [e]
  exact add_le_add k1 k2

end QD.M8Distances
