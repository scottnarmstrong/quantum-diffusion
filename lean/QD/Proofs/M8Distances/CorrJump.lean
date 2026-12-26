module

public import QD.Proofs.M8Distances.DistCircJump
public import QD.Proofs.M8Distances.CircZero
public import QD.Proofs.M8Distances.GroupNorm

/-!
# Lemma 13.8: the jump of the distance from the walk at a correction (proof of Lemma 13.8)

"The diagonal removed in centering has relative change at most `C‖∂g‖_∞` by the second bound in (5.29). Integrate the
derivative and use (13.18) for the uncorrected terms. … Thus both distances change by at most `ℓ_in^{-700}`."

`distFromWalk_jump_le`: for upper solutions `g`, `g'` of Hermitian inputs `H`, `H'` at `(t, z)`, with diagonal site blocks of
`G' - G` at most `δ`, `(τ + η)‖ΔX⁺‖ ≤ e₂` and `‖ΔC°‖_{τ,η} ≤ e₃`, the distance from any fixed reference `(w, K)`
(the walk's, or the datum before the jump) grows by at most `δ + e₂ + e₃ + Cδ` (`distOpp_jump_of_terms`; trace term `norm_diag_traceGap_sub_le`; diagonal `relNorm_diag_jump_le` with the
Ward pairs of `wardPair_conj`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- The trace gaps of the conjugate pair change by at most the change of the trace field. -/
lemma norm_traceGap_conj_sub_le {Λ : Finset (Fin 3 → ℤ)} (g g' : Λ → ℂ) (x : Λ) :
    ‖traceGap g' (fun y => conj (g' y)) x - traceGap g (fun y => conj (g y)) x‖ ≤ ‖g' x - g x‖ := by
  have e : traceGap g' (fun y => conj (g' y)) x - traceGap g (fun y => conj (g y)) x =
      ((g' x - g x) - conj (g' x - g x)) / (2 * Complex.I) := by
    simp only [traceGap, map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ‖(g' x - g x) - conj (g' x - g x)‖ ≤ ‖g' x - g x‖ + ‖conj (g' x - g x)‖ := norm_sub_le _ _
    _ = ‖g' x - g x‖ * 2 := by rw [Complex.norm_conj]; ring

/-- The change of the trace field at a site is at most the diagonal site block of the change of the resolvent. -/
lemma norm_trace_sub_le {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g' : Λ → ℂ}
    (hg : ∀ x, g x = siteTrace G x) (hg' : ∀ x, g' x = siteTrace G' x) (x : Λ) :
    ‖g' x - g x‖ ≤ ‖siteProj M x * (G' - G) * siteProj M x‖ := by
  have e : g' x - g x = siteTrace (G' - G) x := by
    rw [hg x, hg' x]
    simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact QD.Lib.M8DistShared.norm_siteTrace_le_siteProj _ x

/-- **The jump of the distance from the walk from the jumps of its terms.** -/
theorem distFromWalk_jump_le (hSums : QD.M1Sums.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) {M : ℕ}, 0 < M →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∀ (H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → H'.IsHermitian → ∀ g g' : Λ → ℂ,
      IsUpperSolution H (walkMatrix cd Λ) t z g → IsUpperSolution H' (walkMatrix cd Λ) t z g' →
    let S := walkMatrix cd Λ
    let G := shiftedResolvent H S t z g
    let G' := shiftedResolvent H' S t z g'
    let circ := circOf S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
    ∀ δ e₂ e₃ : ℝ, 0 ≤ δ → 0 ≤ e₂ → 0 ≤ e₃ → (∀ x, ‖siteProj M x * (G' - G) * siteProj M x‖ ≤ δ) →
      (1 - t + z.im) * ‖twoRes G' G'ᴴ - twoRes G Gᴴ‖ ≤ e₂ →
      relNorm (energyForm S (1 - t) z.im) (circ G' - circ G) ≤ ENNReal.ofReal e₃ →
      ∀ (w : Λ → ℂ) (K : Matrix Λ Λ ℂ),
      distOpp S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (traceGap g' (fun x => conj (g' x))) (twoRes G' G'ᴴ) w K ≤
        distOpp S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (traceGap g (fun x => conj (g x))) (twoRes G Gᴴ) w K + ENNReal.ofReal (δ + e₂ + e₃ + C * δ) := by
  obtain ⟨C, hC, hdiag⟩ := relNorm_diag_jump_le hSums hc0 hc1 ha hab hb
  refine ⟨C, hC, fun Λ hΛ cd hcd hdeg 𝒢 M hM z hre him him1 t ht0 ht1 H H' hH hH' g g' hg hg' => ?_⟩
  intro S G G' circ δ e₂ e₃ hδ he₂ he₃ hblk hX hc w K
  have hnΔ : ‖specGap z (conj z)‖ = z.im := by
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos him]
  have hp : pairGap G = traceGap g fun x => conj (g x) := pairGap_eq_traceGap hg.2.1
  have hp' : pairGap G' = traceGap g' fun x => conj (g' x) := pairGap_eq_traceGap hg'.2.1
  have hW1 := wardPair_conj hW hc0 hc1 hΛ hcd hdeg ht0 ht1 hM hH hg.2.1
  have hW2 := wardPair_conj hW hc0 hc1 hΛ hcd hdeg ht0 ht1 hM hH' hg'.2.1
  rw [hp] at hW1
  rw [hp'] at hW2
  have hgd : ∀ x, ‖g' x - g x‖ ≤ δ := fun x => (norm_trace_sub_le hg.2.1.2 hg'.2.1.2 x).trans (hblk x)
  have h₁ := norm_diag_traceGap_sub_le 𝒢 hδ hgd
  have h₂ : (1 - t + ‖specGap z (conj z)‖) * ‖twoRes G' G'ᴴ - twoRes G Gᴴ‖ ≤ e₂ := by rwa [hnΔ]
  have h₃ : relNorm (energyForm S (1 - t) ‖specGap z (conj z)‖)
      (centredCirc S (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) (twoRes G' G'ᴴ)
        (transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (traceGap g' fun x => conj (g' x))) -
       centredCirc S (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) (twoRes G Gᴴ)
        (transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (traceGap g fun x => conj (g x)))) ≤ ENNReal.ofReal e₃ := by
    rw [hnΔ, ← hp, ← hp']
    exact hc
  have h₄ := hdiag Λ hΛ cd hcd hdeg 𝒢 z hre him him1 t ht0 ht1 _ _ _ _ hW1 hW2 δ hδ
    (fun x => (norm_traceGap_conj_sub_le g g' x).trans (hgd x))
  exact distOpp_jump_of_terms S (cellAverage 𝒢) (1 - t) (specGap z (conj z))
    (vStarPair (scStieltjes z) (scStieltjes (conj z))) _ _ _ _ _ _ he₂ he₃ (mul_nonneg hC.le hδ) h₁ h₂ h₃ h₄

end QD.M8Distances
