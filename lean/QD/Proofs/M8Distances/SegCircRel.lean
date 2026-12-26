module

public import QD.Proofs.M8Distances.SegRel
public import QD.Proofs.M8Distances.SegFactors
public import QD.Proofs.M8Distances.GroupQ

/-!
# Lemma 13.8: the relative change of `C°` along the insertion segment (proof of Lemma 13.8)

The assembly of B (ii) for `h̃ ≤ 2h`, up to the far entry sums of the far-sum step. Along `A + uY`, `Y = ∑ᵢ partᵢ`, with upper
solutions `g u` (`StableAt`, from Proposition 5.1):
* the derivative of `C°(G(u))` is the sum of the group derivatives `circDeriv G(u) (D u i)`, each with zero sums
  (`segment_circ_groups` with `hZ` from `hasZeroSums_circOf`, Lemma 5.8 + `WardPairClaim`);
* each has norm `≤ circConst₂ A (B₁ + B₂)` (`norm_circDeriv_shift_le`), where `B₁` bounds the diagonal blocks of the resolvent
  derivative ((13.17)), `B₂` the derivative of `τ𝒳(G, G^*)` ((13.18)), from the distance `≤ μ ≤ 1` at `u = 0` and the
  changes along the segment;
* Corollary 6.11 with one enlargement (`relNorm_sub_le_of_oneEnlarge`) integrates them, given the far sums `ε₂` (the far-sum
  step).
`relNorm_circ_segment_le` is the result:
`‖C°(G(1)) - C°(G(0))‖_{τ,η} ≤ K m (n₁/h₀)²(circConst₂ A (B₁ + B₂) + ε₂) + K(1 + τn²)ε₂`.
-/

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- **The relative change of `C°` along the insertion segment.** -/
theorem relNorm_circ_segment_le (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) {M : ℕ}
      {A : ℝ}, A < 2 → ∀ {z : ℂ}, |z.re| ≤ A → 0 < z.im → z.im ≤ 1 → ∀ {t μ h₀ : ℝ}, 0 ≤ t → t < 1 → 0 ≤ μ → μ ≤ 1 →
      0 < h₀ → h₀ ≤ heightLength (1 - t) z.im → StableAt (M := M) (walkMatrix cd Λ) t z →
    ∀ {H Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, H.IsHermitian → ∀ {N : ℕ} {part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ},
      (∀ i, (part i).IsHermitian) → Y = ∑ i, part i →
    ∀ {g : ℝ → Λ → ℂ}, (∀ u : ℝ, IsUpperSolution (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z (g u)) →
      let S := walkMatrix cd Λ
      let Gu : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => shiftedResolvent (H + (u : ℂ) • Y) S t z (g u)
      let circ := circOf S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
      let Yd : ℝ → Fin N → Matrix Λ Λ ℂ := fun u i =>
        circDeriv S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (Gu u) (inputDrift S t (Gu u) (part i))
      (∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g' : Λ → ℂ, IsUpperSolution H' S t z g' →
        HasZeroSums (circ (shiftedResolvent H' S t z g'))) →
      distFromWalk S (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) (g 0) (fun x => conj (g 0 x))
        (twoRes (Gu 0) (Gu 0)ᴴ) ≤ ENNReal.ofReal μ →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖siteProj M x * (Gu u - Gu 0) * siteProj M x‖ ≤ 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, (1 - t) * ‖twoRes (Gu u) (Gu u)ᴴ - twoRes (Gu 0) (Gu 0)ᴴ‖ ≤ 1) →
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
    ∀ (U : Fin N → Finset (Fin 3 → ℤ)) (o : Fin N → Λ) (n₁ : ℝ) (m : ℕ),
      (∀ i, (o i).1 ∈ U i) → (∀ i, IsBoxWithSidesAtMost n₁ (U i)) → HasOverlapAtMost m U → h₀ ≤ n₁ →
    ∀ ε₂ : ℝ, 0 ≤ ε₂ →
      (∀ u ∈ Icc (0 : ℝ) 1, (∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Yd u i p.1 p.2‖) ≤ ε₂) →
      relNorm (energyForm S (1 - t) z.im) (circ (Gu 1) - circ (Gu 0)) ≤
        ENNReal.ofReal (K * m * (n₁ / h₀) ^ 2 * (circConst₂ A * (B₁ + B₂) + ε₂) + K * (1 + (1 - t) * n ^ 2) * ε₂) := by
  obtain ⟨K, hK, h⟩ := relNorm_sub_le_of_oneEnlarge hEnt hFl hc0 hc1
  refine ⟨K, hK, fun n Λ hΛ hn cd hcd hdeg 𝒢 M A hA z hre him him1 t μ h₀ ht0 ht1 hμ0 hμ1 hh₀ hh₀h hst H Y hH N part
    hpart hY g hg => ?_⟩
  intro S Gu circ Yd hZ hd hG hGX B₁ B₂ hB₁ hJ hX U o n₁ m hU hbox hm hr ε₂ hε₂ h2
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcd x j)
  have hY' : Y = ∑ i ∈ Finset.univ, part i := hY
  have hgr := fun u => segment_circ_groups hst hH Finset.univ hpart hY' hg u
    (fun _ dG => ∀ x, ‖siteProj M x * dG * siteProj M x‖ ≤ B₁) (fun _ dX => (1 - t) * ‖dX‖ ≤ B₂)
  have hB₂ : 0 ≤ B₂ := by
    obtain ⟨dX, -, hdX⟩ := hX 0 ⟨le_rfl, zero_le_one⟩ ∅ (fun _ => g 0) (fun ε => by
      simpa only [Finset.sum_empty, smul_zero, add_zero] using hg 0)
    exact le_trans (mul_nonneg (by linarith) (norm_nonneg _)) hdX
  have hg0 := (hg 0).2.1
  have hε₀ : 0 ≤ circConst₂ A * (B₁ + B₂) := mul_nonneg (by rw [circConst₂]; positivity) (by linarith)
  refine h n Λ hΛ hn cd hcd hdeg (1 - t) z.im h₀ (by linarith) (by linarith) him.le hh₀ hh₀h (Fin N) (fun u => circ (Gu u)) Yd
    (fun u hu => (hgr u (fun T' _ => hJ u hu T') (fun T' _ => hX u hu T') (cellAverage 𝒢) (1 - t) _ _ hZ).1)
    (fun u hu i => ((hgr u (fun T' _ => hJ u hu T') (fun T' _ => hX u hu T') (cellAverage 𝒢) (1 - t) _ _ hZ).2 i (Finset.mem_univ i)).2)
    U o n₁ m hU hbox hm hr _ ε₂ hε₀ hε₂ (fun u hu i => ?_) h2
  obtain ⟨⟨hPJ, hPX⟩, -⟩ := (hgr u (fun T' _ => hJ u hu T') (fun T' _ => hX u hu T') (cellAverage 𝒢) (1 - t) _ _ hZ).2 i (Finset.mem_univ i)
  exact norm_circDeriv_shift_le hcd0 hdeg 𝒢 hA hre him him1 ht0 ht1.le hμ0 hμ1 hg0 hd (Gu u) (hG u hu) (hGX u hu) _ hB₁
    hPJ hPX

end QD.M8Distances
