module

public import QD.Proofs.M8Distances.DistPieces
public import QD.Proofs.M8Distances.ESplit
public import QD.Proofs.M8Distances.MeshCount
public import QD.Proofs.M8Distances.Step3SampleCases

/-!
# Lemma 13.8, the strict-bounds step: the strict distance bounds at one sample (proof of Lemma 13.8)

`distLt_of_sample`: at a sample outside the events of Step 3 (`CSample`), at a reached right side `t⁺` with the earlier sides and
`t⁻` good (bound `K`), both distances at `t⁺` are `< K`. The chain of `exists_corrEnum`, `c₀⁻, c₀⁺, …, c_{n-1}⁻, c_{n-1}⁺, t⁺`,
with the chain tools of `DistTools` (constants `R_i, C_i`):
* every chain point is within `ρ = K + ε_J` of the walk (`plus_dist_le` for the right side of `t`, else the bounds `K`);
* the start is within `μ₀` (`start_dist_le`);
* jumps `≤ ε_J` (`jump_link_of` from the jump hypothesis `hJ`);
* interval links `≤ ε_C = ℓ_in^{-0.014}/K_corr` (Step 3 at the horizon `c_{i+1}`, `dist_interval_left`);
* the last link `≤ ε_C + ε_M` (Step 3 at the next mesh horizon `s' ≤ t + ℓ_in^{-C_m}` and the last-link tools; zero if
  `t = c_{n-1}`).
Then `C μ₀ + C n(ε_J + ε_C + ε_M) < K` (`hfin`, `n ≤ K_corr`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The strict distance bounds at `t⁺` for one sample.** -/
theorem distLt_of_sample (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒢 : Finpartition Λ} {Cpr qin μ₀ μ E ℓ ℓin K εJ εM : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar Cm : ℕ}
    {Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {R₁ C₁ R₂ C₂ R₃ C₃ R₄ C₄ : ℝ}
    (hT : ∀ j, j ≤ M8.jFin ℓ ℓin → OppChainAt c Λ 𝒢 (M8.param E ℓ j) R₁ C₁ ∧ SameChainAt c Λ (M8.param E ℓ j) R₂ C₂ ∧
      OppLastAt c Λ 𝒢 (M8.param E ℓ j) R₃ C₃ ∧ SameLastAt c Λ (M8.param E ℓ j) R₄ C₄)
    (hz : ∀ j, 0 < (M8.param E ℓ j).im) (hre : ∀ j, |(M8.param E ℓ j).re| < 2) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hHc : Continuous Hh) (hHh : ∀ u, (Hh u).IsHermitian) (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Yt s).IsHermitian)
    (hs0 : 0 ≤ M8.startTime ℓin) (hsF : M8.finTime ℓ < 1) (hεJ : 0 ≤ εJ) (hεM : 0 ≤ εM) (hμ0 : 0 ≤ μ₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hμR : μ₀ ≤ R₁ ∧ μ₀ ≤ R₂)
    (hρR : K + εJ ≤ R₁ ∧ C₁ * (K + εJ) ≤ R₁ ∧ K + εJ ≤ R₂ ∧ C₂ * (K + εJ) ≤ R₂ ∧ K + εJ ≤ R₃ ∧ K + εJ ≤ R₄)
    (hεC : ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin ≤ 1)
    (hmesh : ∀ j, j ≤ M8.jFin ℓ ℓin → C₃ * ℓin ^ (-(Cm : ℝ)) * (M8.param E ℓ j).im⁻¹ ^ 6 ≤ εM ∧
      C₄ * ℓin ^ (-(Cm : ℝ)) * (M8.param E ℓ j).im⁻¹ ^ 6 ≤ εM)
    (hfin : C₁ * μ₀ + C₁ * (kCorr ℓ ℓin * (εJ + (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM))) < K ∧
      C₂ * μ₀ + C₂ * (kCorr ℓ ℓin * (εJ + (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM))) < K)
    (hCS : CSample (walkMatrix c Λ) (cellAverage 𝒢) E ℓ ℓin K Cm
      (M8.IsReachedLeft (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀)
      (M8.IsReachedRight (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀) Hh Yt
      (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)))
    {t : ℝ} (ht0 : M8.startTime ℓin ≤ t) (htF : t ≤ M8.finTime ℓ)
    (hRR : M8.IsReachedRight (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t)
    (hEG : EarlierGood (walkMatrix c Λ) (cellAverage 𝒢) E ℓ ℓin K
      (M8.IsReachedLeft (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀)
      (M8.IsReachedRight (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀) Hh Yt
      (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) t)
    (hSG : SideGood (walkMatrix c Λ) (cellAverage 𝒢) E ℓ ℓin K
      (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
      (M8.comparisonPathLeft ℓ ℓin Hh Yt t) t)
    (hJ : ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ s, M8.IsCorrectionTime ℓ ℓin s → s ≤ t →
      ∀ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl →
      ∀ gr, IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr →
        (∀ (w : Λ → ℂ) (K' : Matrix Λ Λ ℂ),
          distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap (M8.param E ℓ j) (conj (M8.param E ℓ j)))
              (vStarPair (scStieltjes (M8.param E ℓ j)) (scStieltjes (conj (M8.param E ℓ j))))
              (traceGap gr (fun x => conj (gr x)))
              (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr)
                (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr)ᴴ) w K' ≤
            distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap (M8.param E ℓ j) (conj (M8.param E ℓ j)))
              (vStarPair (scStieltjes (M8.param E ℓ j)) (scStieltjes (conj (M8.param E ℓ j))))
              (traceGap gl (fun x => conj (gl x)))
              (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl)
                (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl)ᴴ)
              w K' + ENNReal.ofReal εJ) ∧
        ∀ K' : Matrix Λ Λ ℂ,
          distSame (1 - s) (M8.param E ℓ j).im
              (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr)
                (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr)) K' ≤
            distSame (1 - s) (M8.param E ℓ j).im
              (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl)
                (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl)) K' +
              εJ) :
    DistLt (walkMatrix c Λ) (cellAverage 𝒢) E ℓ ℓin K (M8.comparisonPath ℓ ℓin Hh Yt t) t := by
  intro j hj g hg
  classical
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨T1, T2, T3, T4⟩ := hT j hj
  have ht1 : t ≤ 1 := htF.trans hsF.le
  have hKc : (1 : ℝ) ≤ kCorr ℓ ℓin := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hL
  have hεC0 : 0 ≤ ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin := div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ C₁ * μ₀ + C₁ * (kCorr ℓ ℓin * (εJ + (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM))) := by positivity
    linarith [hfin.1]
  have hρ0 : 0 ≤ K + εJ := by linarith
  have hεI : 0 ≤ ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM := by linarith
  -- the bounds `K` at the earlier left sides and at `t⁻`
  have hLb : ∀ u, M8.startTime ℓin ≤ u → u ≤ t →
      ∀ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gl →
      dW c Λ 𝒢 (M8.param E ℓ j) u (traceGap gl (fun x => conj (gl x)))
          (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gl)
            (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gl)ᴴ) ≤
          ENNReal.ofReal K ∧
        sW c Λ (M8.param E ℓ j) u
          (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gl)
            (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gl)) ≤ K := by
    intro u hu0 hut gl hgl
    rcases hut.lt_or_eq with h | rfl
    · have hG := hEG u hu0 h false (QD.Lib.M8DistShared.isReachedLeft_anti h.le hRR.1) j hj gl hgl
      exact ⟨hG.2.1, hG.2.2.1⟩
    · have hG := hSG j hj gl hgl
      exact ⟨hG.2.1, hG.2.2.1⟩
  -- the right side of `t`
  have hplus := fun g' (hg' : IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g') =>
    plus_dist_le (𝒢 := 𝒢) hL hK0 hεJ (fun _ => by obtain ⟨gl, hgl, -⟩ := hRR.2 j hj; exact ⟨gl, hgl⟩)
      (fun ht gl hgl gr hgr => hJ j hj t ht le_rfl gl hgl gr hgr) (hLb t ht0 le_rfl) hg'
  -- the bounds `K + ε_J` at the earlier right sides and at `t⁺`
  have hRb : ∀ u, M8.startTime ℓin ≤ u → u ≤ t →
      ∀ gr, IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gr →
      dW c Λ 𝒢 (M8.param E ℓ j) u (traceGap gr (fun x => conj (gr x)))
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gr)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gr)ᴴ) ≤
          ENNReal.ofReal (K + εJ) ∧
        sW c Λ (M8.param E ℓ j) u
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gr)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) gr)) ≤ K + εJ := by
    intro u hu0 hut gr hgr
    rcases hut.lt_or_eq with h | rfl
    · have hG := hEG u hu0 h true ⟨QD.Lib.M8DistShared.isReachedLeft_anti h.le hRR.1, (hRR.1.2.2 u hu0 h).1⟩ j hj gr hgr
      exact ⟨hG.2.1.trans (ENNReal.ofReal_le_ofReal (by linarith)), hG.2.2.1.trans (by linarith)⟩
    · exact hplus gr hgr
  -- the chain
  obtain ⟨n, cs, hn1, hnK, hcs00, hcs, hint, -, hlast⟩ := exists_corrEnum (ℓ := ℓ) hL hLℓ ht0
  have hcs0 : ∀ i < n, M8.startTime ℓin ≤ cs i := fun i hi =>
    QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ (hcs i hi).1
  have hexL : ∀ i < n, ∃ g',
      IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) g' := by
    intro i hi
    rcases (hcs i hi).2.lt_or_eq with h | h
    · obtain ⟨g', hg', -⟩ := (hRR.1.2.2 (cs i) (hcs0 i hi) h).1 j hj
      exact ⟨g', hg'⟩
    · obtain ⟨g', hg', -⟩ := hRR.2 j hj
      exact ⟨g', by rw [h]; exact hg'⟩
  have hexR : ∀ i < n, ∃ g',
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) g' := by
    intro i hi
    rcases (hcs i hi).2.lt_or_eq with h | h
    · obtain ⟨g', hg', -⟩ := (hRR.1.2.2 (cs i) (hcs0 i hi) h).2 j hj
      exact ⟨g', hg'⟩
    · exact ⟨g, by rw [h]; exact hg⟩
  let gm : ℕ → Λ → ℂ := fun i => if h : i < n then Classical.choose (hexL i h) else 0
  let gp : ℕ → Λ → ℂ := fun i => if h : i < n then Classical.choose (hexR i h) else 0
  have hgm : ∀ i (h : i < n), IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i)
      (M8.param E ℓ j) (gm i) := fun i h => by
    simp only [gm, h, ↓reduceDIte]
    exact Classical.choose_spec (hexL i h)
  have hgp : ∀ i (h : i < n), IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i)
      (M8.param E ℓ j) (gp i) := fun i h => by
    simp only [gp, h, ↓reduceDIte]
    exact Classical.choose_spec (hexR i h)
  have hn' : n - 1 < n := by omega
  have hWm : ∀ i < n, WardPair (walkMatrix c Λ) (1 - cs i) (specGap (M8.param E ℓ j) (conj (M8.param E ℓ j)))
      (traceGap (gm i) (fun x => conj (gm i x)))
      (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gm i))
        (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j)
          (gm i))ᴴ) := fun i hi =>
    wardPair_own hW hc0 hc1 hΛ hc hdeg hM (QD.Lib.M8Path.isHermitian_comparisonPathLeft hL hHh hY _)
      (hs0.trans (hcs0 i hi)) ((hcs i hi).2.trans ht1) (hgm i hi)
  have hWp : ∀ i < n, WardPair (walkMatrix c Λ) (1 - cs i) (specGap (M8.param E ℓ j) (conj (M8.param E ℓ j)))
      (traceGap (gp i) (fun x => conj (gp i x)))
      (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gp i))
        (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j)
          (gp i))ᴴ) := fun i hi =>
    wardPair_own hW hc0 hc1 hΛ hc hdeg hM (QD.Lib.M8Stretch.isHermitian_comparisonPath hL hHh hY _)
      (hs0.trans (hcs0 i hi)) ((hcs i hi).2.trans ht1) (hgp i hi)
  have hWt := wardPair_own hW hc0 hc1 hΛ hc hdeg hM (QD.Lib.M8Stretch.isHermitian_comparisonPath hL hHh hY t)
    (hs0.trans ht0) ht1 hg
  -- the start
  have hst := by
    have h0 := hgm 0 (by omega)
    rw [hcs00] at h0
    have h := start_dist_le (𝒢 := 𝒢) hM hc' hdeg hL hLℓ (hHh _) hs0 (ht0.trans ht1) hRR.1.1 hj h0
    rw [← hcs00] at h
    exact h
  -- the jumps
  have hJl := fun i (hi : i < n) =>
    jump_link_of (hJ j hj (cs i) (hcs i hi).1 (hcs i hi).2 (gm i) (hgm i hi) (gp i) (hgp i hi)).1
      (hJ j hj (cs i) (hcs i hi).1 (hcs i hi).2 (gm i) (hgm i hi) (gp i) (hgp i hi)).2
  -- the interval links
  have hI : ∀ i, i + 1 < n →
      dO c Λ 𝒢 (M8.param E ℓ j) (cs (i + 1)) (traceGap (gp i) (fun x => conj (gp i x)))
          (continuation (walkMatrix c Λ) (cs (i + 1) - cs i)
            (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j)
              (gp i)) (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j)
              (gp i))ᴴ))
          (traceGap (gm (i + 1)) (fun x => conj (gm (i + 1) x)))
          (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs (i + 1))) (walkMatrix c Λ) (cs (i + 1))
              (M8.param E ℓ j) (gm (i + 1)))
            (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs (i + 1))) (walkMatrix c Λ) (cs (i + 1))
              (M8.param E ℓ j) (gm (i + 1)))ᴴ) ≤ ENNReal.ofReal (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin) ∧
        distSame (1 - cs (i + 1)) (M8.param E ℓ j).im
          (continuation (walkMatrix c Λ) (cs (i + 1) - cs i)
            (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j)
              (gp i)) (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j)
              (gp i))))
          (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs (i + 1))) (walkMatrix c Λ) (cs (i + 1))
              (M8.param E ℓ j) (gm (i + 1)))
            (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs (i + 1))) (walkMatrix c Λ) (cs (i + 1))
              (M8.param E ℓ j) (gm (i + 1)))) ≤ ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin := by
    intro i hi
    have hi' : i < n := by omega
    have hlt := (hint i hi).2.2.1
    refine dist_interval_left hM hc' hdeg (hz j) (hre j) hL hHc hHh hY (hs0.trans (hcs0 _ hi))
      ((hcs (i + 1) hi).2.trans ht1) (cellAverage 𝒢) _ _ _ ?_ (hgm (i + 1) hi)
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    have hut : u ≤ t := hu.2.le.trans (hcs (i + 1) hi).2
    have hu0 : M8.startTime ℓin ≤ u := (hcs0 i hi').trans hu.1.le
    obtain ⟨g', hg', -⟩ := (hRR.1.2.2 u hu0 (hu.2.trans_le (hcs (i + 1) hi).2)).2 j hj
    have hIC := hCS (cs i) (cs (i + 1)) (hint i hi) j hj (cs (i + 1)) (Or.inr (hint i hi).2.1) hlt.le u hu.1.le hu.2
      (QD.Lib.M8DistShared.isReachedLeft_anti hut hRR.1) (fun v hv0 hvu => hEG v hv0 (hvu.trans_le hut)) (gp i) (hgp i hi') g' hg'
    exact ⟨g', hg', (hIC.2 hu.2.le).1, (hIC.2 hu.2.le).2⟩
  -- the last link
  have hLast :
      dO c Λ 𝒢 (M8.param E ℓ j) t (traceGap (gp (n - 1)) (fun x => conj (gp (n - 1) x)))
          (continuation (walkMatrix c Λ) (t - cs (n - 1))
            (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs (n - 1))) (walkMatrix c Λ) (cs (n - 1))
              (M8.param E ℓ j) (gp (n - 1))) (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs (n - 1)))
              (walkMatrix c Λ) (cs (n - 1)) (M8.param E ℓ j) (gp (n - 1)))ᴴ))
          (traceGap g (fun x => conj (g x)))
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)ᴴ) ≤
          ENNReal.ofReal (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM) ∧
        distSame (1 - t) (M8.param E ℓ j).im
          (continuation (walkMatrix c Λ) (t - cs (n - 1))
            (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs (n - 1))) (walkMatrix c Λ) (cs (n - 1))
              (M8.param E ℓ j) (gp (n - 1))) (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs (n - 1)))
              (walkMatrix c Λ) (cs (n - 1)) (M8.param E ℓ j) (gp (n - 1)))))
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)) ≤
          ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM := by
    rcases (hcs (n - 1) hn').2.lt_or_eq with h | h
    · obtain ⟨c'', hc''⟩ := exists_next_correction hL (hcs (n - 1) hn').1 (h.trans_le htF)
      obtain ⟨s', hmem, hts, hsδ⟩ := exists_next_horizon (ℓ := ℓ) (by linarith : (0 : ℝ) < ℓin) Cm ht0 htF
      have hs'1 : s' ≤ 1 := (le_finTime_of_mem_meshHorizons hL hLℓ hmem).trans hsF.le
      have hIC := hCS (cs (n - 1)) c'' hc'' j hj s' hmem (h.le.trans hts) t h.le (hlast c'' hc''.2.1 hc''.2.2.1)
        hRR.1 hEG (gp (n - 1)) (hgp _ hn') g hg
      obtain ⟨o1, o2⟩ := hIC.2 hts
      have hδ : s' - t ≤ ℓin ^ (-(Cm : ℝ)) := by linarith
      have hc0' : 0 ≤ cs (n - 1) := hs0.trans (hcs0 _ hn')
      have k1 := T3 (cs (n - 1)) t s' (K + εJ) _ _ _ _ _ _ hc0' h.le hts hs'1 hδ hρ0 hρR.2.2.2.2.1 hεC0 hεC
        (hWp _ hn') hWt (hRb _ (hcs0 _ hn') h.le _ (hgp _ hn')).1 (hplus g hg).1 o1
      have k2 := T4 (cs (n - 1)) t s' (K + εJ) _ _ _ _ hc0' h.le hts hs'1 hδ hρ0 hρR.2.2.2.2.2 hεC0 hεC
        (hRb _ (hcs0 _ hn') h.le _ (hgp _ hn')).2 (hplus g hg).2 o2
      exact ⟨k1.trans (ENNReal.ofReal_le_ofReal (by linarith [(hmesh j hj).1])), k2.trans (by linarith [(hmesh j hj).2])⟩
    · have hu := hgp (n - 1) hn'
      rw [h] at hu
      have e : gp (n - 1) = g := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM
        (QD.Lib.M8Stretch.isHermitian_comparisonPath hL hHh hY t) hc' hdeg (hs0.trans ht0) ht1 hu hg
      rw [h, e, sub_self, continuation_zero, continuation_zero]
      refine ⟨?_, ?_⟩
      · unfold dO
        rw [QD.Lib.distOpp_self]
        exact zero_le
      · have e0 : ∀ X : Matrix Λ Λ ℂ, distSame (1 - t) (M8.param E ℓ j).im X X = 0 := fun X => by
          simp only [distSame, sub_self]
          exact mul_eq_zero_of_right _ (norm_zero (E := Matrix Λ Λ ℂ))
        rw [e0]
        exact hεI
  -- the chain lemmas
  have hmono : ∀ i, i + 1 < n → cs i ≤ cs (i + 1) := fun i hi => (hint i hi).2.2.1.le
  have hcs0' : 0 ≤ cs 0 := by rw [hcs00]; exact hs0
  have key1 := T1 n cs t (fun i => traceGap (gm i) (fun x => conj (gm i x)))
    (fun i => traceGap (gp i) (fun x => conj (gp i x))) (traceGap g (fun x => conj (g x)))
    (fun i => twoRes
      (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gm i))
      (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gm i))ᴴ)
    (fun i => twoRes
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gp i))
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gp i))ᴴ)
    (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)ᴴ)
    μ₀ (K + εJ) εJ (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM) hn1 hcs0' hmono (hcs (n - 1) hn').2 ht1
    (fun i hi => ⟨hWm i hi, hWp i hi⟩) hWt hμR.1 hρ0 hρR.1 hρR.2.1 hεJ hεI hst.1
    (fun i hi => ⟨(hLb _ (hcs0 i hi) (hcs i hi).2 _ (hgm i hi)).1.trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hRb _ (hcs0 i hi) (hcs i hi).2 _ (hgp i hi)).1⟩) (hplus g hg).1 (fun i hi => (hJl i hi).1)
    (fun i hi => (hI i hi).1.trans (ENNReal.ofReal_le_ofReal (by linarith))) hLast.1
  have key2 := T2 n cs t
    (fun i => twoRes
      (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gm i))
      (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gm i)))
    (fun i => twoRes
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gp i))
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt (cs i)) (walkMatrix c Λ) (cs i) (M8.param E ℓ j) (gp i)))
    (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g)
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix c Λ) t (M8.param E ℓ j) g))
    μ₀ (K + εJ) εJ (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM) hn1 hcs0' hmono (hcs (n - 1) hn').2 ht1
    hμR.2 hρ0 hρR.2.2.1 hρR.2.2.2.1 hst.2
    (fun i hi => ⟨(hLb _ (hcs0 i hi) (hcs i hi).2 _ (hgm i hi)).2.trans (by linarith),
      (hRb _ (hcs0 i hi) (hcs i hi).2 _ (hgp i hi)).2⟩) (hplus g hg).2 (fun i hi => (hJl i hi).2)
    (fun i hi => (hI i hi).2.trans (by linarith)) hLast.2
  -- the constants
  have hn : (n : ℝ) ≤ kCorr ℓ ℓin := by exact_mod_cast hnK
  have hne : (n : ℝ) * (εJ + (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM)) ≤
      kCorr ℓ ℓin * (εJ + (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM)) := mul_le_mul_of_nonneg_right hn (by linarith)
  have hne1 := mul_le_mul_of_nonneg_left hne hC₁
  have hne2 := mul_le_mul_of_nonneg_left hne hC₂
  have hKp : 0 < K := by
    have h1 : 0 ≤ C₁ * μ₀ + C₁ * (kCorr ℓ ℓin * (εJ + (ℓin ^ (-0.014 : ℝ) / kCorr ℓ ℓin + εM))) := by positivity
    linarith [hfin.1]
  refine ⟨lt_of_le_of_lt key1 ?_, lt_of_le_of_lt key2 (by linarith [hfin.2])⟩
  rw [← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_lt_ofReal_iff hKp]
  linarith [hfin.1]

end QD.M8Distances
