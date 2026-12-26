module

public import QD.Proofs.M8Distances.SegHalf
public import QD.Proofs.M8Distances.SegFactors
public import QD.Proofs.M8Distances.SegDeriv

/-!
# Lemma 13.8: the far sums `ε₂` along the insertion segment (proof of Lemma 13.8)

`segment_farSum_le` discharges, at every `u ∈ [0, 1]`, the hypotheses of `farSum_groups_le` (`M3LocderivClaim` at the
conjugate
pair) at `G_u = G(H + uY)`:
* `‖G_u‖ ≤ (Im z)⁻¹ ≤ 𝖶^K` (`QD.Lib.M8GoodSet.norm_shifted_le_inv_im`);
* both Jacobians satisfy `NormInv` (`segment_normInv`: distance `≤ μ ≤ 1/8` of `𝒳(G_0, G_0)` from `K⁺⁺`, `τ‖K⁺⁺‖ ≤ 1/4`, and
  `(τ + η)‖𝒳(G_u, G_u) - 𝒳(G_0, G_0)‖ ≤ 1/8`);
* `Δ + τv_* ≠ 0` (`specGap_add_ne`) and `‖T_τ(G_u)‖ ≤ 1 + 2/v₀ ≤ 𝖶^K` (`norm_transformT_shift_le`, from the distance from the
  walk `≤ μ` at `u = 0` and `‖P_x(G_u - G_0)P_x‖ ≤ 1`).
The band approximations of `G_u`, `G_u^*` and the facts on the groups are hypotheses (from `segment_bandApprox` and
`insertion_groups`). The result is the hypothesis `ε₂ = N|Λ|²𝖶^{-p}` of `relNorm_circ_segment_le`.
-/

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- **The far sums of the group derivatives of `C°` along the insertion segment.** -/
theorem segment_farSum_le (hLoc : QD.M3LocderivClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 2 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K →
    ∀ {A₀ : ℝ}, A₀ < 2 → ∀ z : ℂ, z.re ∈ Icc a b → |z.re| ≤ A₀ → 0 < z.im → z.im ≤ 1 → z.im⁻¹ ≤ Wt ^ K →
      1 + 2 / √((4 - A₀ ^ 2) / 64) ≤ Wt ^ K → ∀ t μ : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ μ → μ ≤ 1 / 8 →
    ∀ (H Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → Y.IsHermitian →
    ∀ g : ℝ → Λ → ℂ, (∀ u : ℝ, IsUpperSolution (H + (u : ℂ) • Y) (walkMatrix c Λ) t z (g u)) →
    ∀ (𝒢 : Finpartition Λ) (b' : ℝ), 1 ≤ b' →
    let S := walkMatrix c Λ
    let Gu : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => shiftedResolvent (H + (u : ℂ) • Y) S t z (g u)
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    distFromWalk S (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) (g 0) (fun x => conj (g 0 x))
      (twoRes (Gu 0) (Gu 0)ᴴ) ≤ ENNReal.ofReal μ →
    distSame (1 - t) z.im (twoRes (Gu 0) (Gu 0)) (walkKernel S t (scStieltjes z) (scStieltjes z)) ≤ μ →
    (1 - t) * ‖walkKernel S t (scStieltjes z) (scStieltjes z)‖ ≤ 1 / 4 →
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖siteProj M x * (Gu u - Gu 0) * siteProj M x‖ ≤ 1) →
    (∀ u ∈ Icc (0 : ℝ) 1, (1 - t + z.im) * ‖twoRes (Gu u) (Gu u) - twoRes (Gu 0) (Gu 0)‖ ≤ 1 / 8) →
    (∀ u ∈ Icc (0 : ℝ) 1, M3.HasBlockSumBandApprox b' (Wt ^ (-q)) (Gu u)) →
    ∀ {N : ℕ} (part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (r : Fin N → Root Λ) (U : Fin N → Finset (Fin 3 → ℤ)),
      (∀ i, (part i).IsHermitian) →
      (∀ i x y, block (part i) x y ≠ 0 → (supDist x.1 (r i).site.1 : ℝ) ≤ b' ∧ (supDist y.1 (r i).site.1 : ℝ) ≤ b') →
      (∀ i, matOpNorm (part i) ≤ Wt ^ K) → (∀ i, hsNorm (part i) ≤ Wt ^ K) →
      (∀ i (x : Λ), (supDist x.1 (r i).site.1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C →
        x.1 ∈ U i) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i),
          ‖circDeriv S (cellAverage 𝒢) (1 - t) Δ vs (Gu u) (inputDrift S t (Gu u) (part i)) p.1 p.2‖ ≤
        N * ((Fintype.card Λ : ℝ) ^ 2 * Wt ^ (-p)) := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := farSum_groups_le hLoc hc0 hc1 ha hab hb hK (by linarith : (1 : ℝ) ≤ A) hp
  refine ⟨q, hq, Cp, C, hCp, hC, fun Wt hW n Λ hΛ c hc hdeg M hM hMK A₀ hA₀ z hre hreA him him1 hinv hTW t μ ht0 ht1
    hμ0 hμ H Y hH hY g hg 𝒢 b' hb' => ?_⟩
  intro S Gu Δ vs hd hds hK4 hG hX hband N part r U hpart hsupp hn hhs hU u hu
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hHu : (H + (u : ℂ) • Y).IsHermitian := hH.add (isHermitian_real_smul hY u)
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc' hdeg
  have hGn : matOpNorm (Gu u) ≤ Wt ^ K :=
    (QD.Lib.M8GoodSet.norm_shifted_le_inv_im hc' hdeg hHu ht1 (hg u)).trans hinv
  obtain ⟨hN₁, hN₂⟩ := segment_normInv (M := M) hS ht1 him.le hds hK4 hμ (hX u hu) hW hK hA
  have hT := norm_transformT_shift_le hc' hdeg 𝒢 hA₀ hreA him him1 ht0 ht1 hμ0 (by linarith)
    (hg 0).2.1 hd (Gu u) (hG u hu)
  have hre2 : |z.re| < 2 := hreA.trans_lt hA₀
  exact h Wt hW n Λ hΛ c hc hdeg M hM hMK z hre him him1 t ht0 ht1 (H + (u : ℂ) • Y) (g u) hHu (hg u) 𝒢 b' hb'
    hGn (hband u hu) hN₁ hN₂ (specGap_add_ne him hre2 ht1) (hT.trans hTW) part r U hpart hsupp hn hhs hU

end QD.M8Distances
