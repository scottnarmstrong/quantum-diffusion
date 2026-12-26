module

public import QD.Proofs.M8Distances.SegCircRel
public import QD.Proofs.M8Distances.SegFar

/-!
# Lemma 13.8: the relative change of `C°` at a correction, with the far sums of the far-sum step (proof of Lemma 13.8)

`relNorm_circ_correction_le` composes `relNorm_circ_segment_le` (B (ii)) with `segment_farSum_le` (A): along the insertion
segment `H + uY`, `Y = ∑ᵢ partᵢ`, with parts supported within `b'` of sites `o i`, the enlargements `U i` containing the balls
of radius `C_p(b' + b_𝒬)(1 + log 𝖶)^C` around `o i`, and band approximations of `G_u` at precision `𝖶^{-q}`, the far sums of
the group derivatives are `≤ ε₂ = N|Λ|²𝖶^{-p}`, so
`‖C°(G(1)) - C°(G(0))‖_{τ,η} ≤ K m (n₁/h₀)²(circConst₂ A (B₁ + B₂) + ε₂) + K(1 + τn²)ε₂`.
-/

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- **The relative change of `C°` at a correction**, with the far sums of the far-sum step. -/
theorem relNorm_circ_correction_le (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt)
    (hLoc : QD.M3LocderivClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {Kx A : ℝ} (hKx : 1 ≤ Kx) (hA : A < 2) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C K : ℝ, 0 < Cp ∧ 0 < C ∧ 0 < K ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) (M : ℕ), 1 ≤ M →
      (M : ℝ) ≤ Wt ^ Kx →
    ∀ z : ℂ, z.re ∈ Icc a b → |z.re| ≤ A → 0 < z.im → z.im ≤ 1 → z.im⁻¹ ≤ Wt ^ Kx →
      1 + 2 / √((4 - A ^ 2) / 64) ≤ Wt ^ Kx →
    ∀ t μ h₀ : ℝ, 0 ≤ t → t < 1 → 0 ≤ μ → μ ≤ 1 / 8 → 0 < h₀ → h₀ ≤ heightLength (1 - t) z.im →
      StableAt (M := M) (walkMatrix cd Λ) t z →
    ∀ (H Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    ∀ {N : ℕ} (part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ), (∀ i, (part i).IsHermitian) → Y = ∑ i, part i →
      (∀ i, matOpNorm (part i) ≤ Wt ^ Kx) → (∀ i, hsNorm (part i) ≤ Wt ^ Kx) →
    ∀ (o : Fin N → Λ) (b' : ℝ), 1 ≤ b' →
      (∀ i x y, block (part i) x y ≠ 0 →
        (supDist x.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ b' ∧
          (supDist y.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ b') →
    ∀ (U : Fin N → Finset (Fin 3 → ℤ)) (n₁ : ℝ) (m : ℕ),
      (∀ i, (o i).1 ∈ U i) → (∀ i, IsBoxWithSidesAtMost n₁ (U i)) → HasOverlapAtMost m U → h₀ ≤ n₁ →
      (∀ i (x : Λ), (supDist x.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤
        Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C → x.1 ∈ U i) →
    ∀ g : ℝ → Λ → ℂ, (∀ u : ℝ, IsUpperSolution (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z (g u)) →
      let S := walkMatrix cd Λ
      let Gu : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => shiftedResolvent (H + (u : ℂ) • Y) S t z (g u)
      let circ := circOf S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
      (∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g' : Λ → ℂ, IsUpperSolution H' S t z g' →
        HasZeroSums (circ (shiftedResolvent H' S t z g'))) →
      distFromWalk S (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) (g 0) (fun x => conj (g 0 x))
        (twoRes (Gu 0) (Gu 0)ᴴ) ≤ ENNReal.ofReal μ →
      distSame (1 - t) z.im (twoRes (Gu 0) (Gu 0)) (walkKernel S t (scStieltjes z) (scStieltjes z)) ≤ μ →
      (1 - t) * ‖walkKernel S t (scStieltjes z) (scStieltjes z)‖ ≤ 1 / 4 →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖siteProj M x * (Gu u - Gu 0) * siteProj M x‖ ≤ 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, (1 - t) * ‖twoRes (Gu u) (Gu u)ᴴ - twoRes (Gu 0) (Gu 0)ᴴ‖ ≤ 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, (1 - t + z.im) * ‖twoRes (Gu u) (Gu u) - twoRes (Gu 0) (Gu 0)‖ ≤ 1 / 8) →
      (∀ u ∈ Icc (0 : ℝ) 1, M3.HasBlockSumBandApprox b' (Wt ^ (-q)) (Gu u)) →
    ∀ {B₁ B₂ : ℝ}, 0 ≤ B₁ →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ T' : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
        (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε)) →
        ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
          HasDerivAt (fun ε : ℝ => Matrix.of.symm
            (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε))) (Matrix.of.symm dG) 0 ∧
          ∀ x, ‖siteProj M x * dG * siteProj M x‖ ≤ B₁) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ T' : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
        (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε)) →
        ∃ dX : Matrix Λ Λ ℂ,
          HasDerivAt (fun ε : ℝ => Matrix.of.symm
            (twoRes (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε))
              (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε))ᴴ)) (Matrix.of.symm dX) 0 ∧
          (1 - t) * ‖dX‖ ≤ B₂) →
      relNorm (energyForm S (1 - t) z.im) (circ (Gu 1) - circ (Gu 0)) ≤
        ENNReal.ofReal (K * m * (n₁ / h₀) ^ 2 * (circConst₂ A * (B₁ + B₂) + N * ((Fintype.card Λ : ℝ) ^ 2 * Wt ^ (-p))) +
          K * (1 + (1 - t) * n ^ 2) * (N * ((Fintype.card Λ : ℝ) ^ 2 * Wt ^ (-p)))) := by
  obtain ⟨K, hK, hseg⟩ := relNorm_circ_segment_le hEnt hFl hc0 hc1
  obtain ⟨q, hq, Cp, C, hCp, hC, hfar⟩ := segment_farSum_le hLoc hc0 hc1 ha hab hb hKx le_rfl hp
  refine ⟨q, hq, Cp, C, K, hCp, hC, hK, fun Wt hW n Λ hΛ hn cd hcd hdeg 𝒢 M hM1 hMW z hre hreA him him1 himW hcW t μ h₀
    ht0 ht1 hμ0 hμ8 hh₀ hh₀h hst H Y hH N part hpart hY hnorm hhs o b' hb' hsupp U n₁ m hU hbox hm hr hball g hg => ?_⟩
  intro S Gu circ hZ hd hdS hK4 hG hGX hGX2 hband B₁ B₂ hB₁ hJ hX
  have hε := hfar Wt hW n Λ hΛ cd hcd hdeg M hM1 hMW hA z hre hreA him him1 himW hcW t μ ht0 ht1.le hμ0 hμ8 H Y hH
    (hY ▸ isHermitian_sum Finset.univ hpart) g hg 𝒢 b' hb' hd hdS hK4 hG hGX2 hband part (fun i => Sum.inl (o i)) U hpart
    hsupp hnorm hhs hball
  have hε0 : 0 ≤ (N : ℝ) * ((Fintype.card Λ : ℝ) ^ 2 * Wt ^ (-p)) := by
    have : 0 ≤ Wt ^ (-p) := Real.rpow_nonneg (by linarith) _
    positivity
  exact hseg n Λ hΛ hn cd hcd hdeg 𝒢 hA hreA him him1 ht0 ht1 hμ0 (by linarith) hh₀ hh₀h hst hH hpart hY hg hZ hd hG
    hGX hB₁ hJ hX U o n₁ m hU hbox hm hr _ hε0 hε

end QD.M8Distances
