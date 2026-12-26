module

public import QD.Proofs.M8Distances.IntervalLeft
public import QD.Proofs.M8Distances.CorrEnum
public import QD.Proofs.M8Distances.ChainPts
public import QD.Lib.M8Stretch.StopPath

/-!
# Lemma 13.8, the strict-bounds step: the strict block bound at a reached right side (proof of Lemma 13.8)

At the right side `t⁺` of a time `t ∈ [s₀, s_fin]` the chain of `exists_corrEnum` (`c₀ = s₀ < … < c_{n-1} ≤ t`) splits
`G_{t⁺} - G_{s₀}` into the jumps at the correction times (`≤ ε`, from `correction_jumps`), the intervals `[c_i, c_{i+1})` passed
to the left limit `c_{i+1}⁻` (`block_interval_left`) and the last piece from `c_{n-1}` to `t` (zero if `t = c_{n-1}`, else
inside the interval `[c_{n-1}, c'')` of the next correction time `c''`, `exists_next_correction`). Step 3's block bound
`δ/(2K_corr)` on each interval (an explicit hypothesis `hI`, the block half of `IntervalConcl`) then gives `< δ`:
`block_right_lt`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- A correction time before `s_fin` has a next one. -/
lemma exists_next_correction (hL : 1 ≤ ℓin) {c : ℝ} (hc : M8.IsCorrectionTime ℓ ℓin c) (hcF : c < M8.finTime ℓ) :
    ∃ c'', IsCorrectionInterval ℓ ℓin c c'' := by
  obtain ⟨c'', ⟨hc'', hlt⟩, hmin⟩ := Set.exists_min_image {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ c < s} id
    ((QD.Lib.M8Path.finite_correctionTimes hL).subset fun s hs => hs.1) ⟨M8.finTime ℓ, Or.inr (Or.inr rfl), hcF⟩
  exact ⟨c'', hc, hc'', hlt, fun s hs h => not_le.2 h.2 (hmin s ⟨hs, h.1⟩)⟩

/-- The zero matrix has zero blocks, of norm `≤` any `B ≥ 0`. -/
lemma matOpNorm_block_sub_self_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) {B : ℝ} (hB : 0 ≤ B) :
    matOpNorm (block (A - A) x y) ≤ B := by
  rw [sub_self]
  have e : block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = 0 := by
    funext a b
    simp [block]
  rw [e]
  simp only [matOpNorm, map_zero, norm_zero]
  exact hB

/-- **The strict block bound at a reached right side.** With upper solutions at the sides of `[s₀, t)` and at `t⁻`, the jumps at
the correction times `≤ ε < δ/(2K_corr)` and Step 3's interval bounds `δ/(2K_corr)` up to `t`, every block of `G_{t⁺} - G₀` is
`< δ` (`G₀` the resolvent of the left side of `s₀`). -/
theorem block_right_lt (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.im) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hHc : Continuous Hhat) (hHh : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) (hs0 : 0 ≤ M8.startTime ℓin)
    {t : ℝ} (ht0 : M8.startTime ℓin ≤ t) (htF : t ≤ M8.finTime ℓ) (hF1 : M8.finTime ℓ ≤ 1)
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ε δ : ℝ} (hδ : 0 ≤ δ) (hεδ : ε < δ / (2 * kCorr ℓ ℓin))
    (h₀ : ∀ g, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) z g → shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin))
        (walkMatrix c Λ) (M8.startTime ℓin) z g = G₀)
    (hexL : ∀ u, M8.startTime ℓin ≤ u → u ≤ t →
      ∃ g, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)
    (hexR : ∀ u, M8.startTime ℓin ≤ u → u < t →
      ∃ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)
    (hJ : ∀ s, M8.IsCorrectionTime ℓ ℓin s → s ≤ t →
      ∀ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde s) (walkMatrix c Λ) s z gl →
      ∀ gr, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde s) (walkMatrix c Λ) s z gr → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde s) (walkMatrix c Λ) s z gr -
          shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde s) (walkMatrix c Λ) s z gl) x y) ≤ ε)
    (hI : ∀ c' c'', IsCorrectionInterval ℓ ℓin c' c'' → ∀ t', c' ≤ t' → t' < c'' → t' ≤ t →
      ∀ g', IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde c') (walkMatrix c Λ) c' z g' →
      ∀ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t') (walkMatrix c Λ) t' z g → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t') (walkMatrix c Λ) t' z g -
          shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde c') (walkMatrix c Λ) c' z g') x y) ≤
          δ / (2 * kCorr ℓ ℓin))
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g) (x y : Λ) :
    matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g - G₀) x y) < δ := by
  classical
  obtain ⟨n, cs, hn1, hnK, hc0, hcs, hint, -, hlast⟩ := exists_corrEnum (ℓ := ℓ) hL hLℓ ht0
  have hcs0 : ∀ i < n, M8.startTime ℓin ≤ cs i := fun i hi =>
    QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ (hcs i hi).1
  have hexR' : ∀ i < n, ∃ g', IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (cs i)) (walkMatrix c Λ) (cs i) z g' := by
    intro i hi
    rcases (hcs i hi).2.lt_or_eq with h | h
    · exact hexR _ (hcs0 i hi) h
    · exact ⟨g, by rw [h]; exact hg⟩
  let gm : ℕ → Λ → ℂ := fun i => if h : i < n then Classical.choose (hexL (cs i) (hcs0 i h) (hcs i h).2) else 0
  let gp : ℕ → Λ → ℂ := fun i => if h : i < n then Classical.choose (hexR' i h) else 0
  have hgm : ∀ i (h : i < n), IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (cs i)) (walkMatrix c Λ) (cs i) z
      (gm i) := fun i h => by
    simp only [gm, h, ↓reduceDIte]
    exact Classical.choose_spec (hexL (cs i) (hcs0 i h) (hcs i h).2)
  have hgp : ∀ i (h : i < n), IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (cs i)) (walkMatrix c Λ) (cs i) z
      (gp i) := fun i h => by
    simp only [gp, h, ↓reduceDIte]
    exact Classical.choose_spec (hexR' i h)
  let Am : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i =>
    shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (cs i)) (walkMatrix c Λ) (cs i) z (gm i)
  let Ap : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i =>
    shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde (cs i)) (walkMatrix c Λ) (cs i) z (gp i)
  have hA0 : Am 0 = G₀ := by
    have h := hgm 0 (by omega)
    change shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (cs 0)) (walkMatrix c Λ) (cs 0) z (gm 0) = G₀
    rw [hc0] at h ⊢
    exact h₀ _ h
  have hB : 0 ≤ δ / (2 * kCorr ℓ ℓin) := by positivity
  rw [← hA0]
  refine norm_block_interleave_lt Am Ap _ x y hn1 hnK hεδ (fun i hi => hJ _ (hcs i hi).1 (hcs i hi).2 _ (hgm i hi) _
    (hgp i hi) x y) (fun i hi => ?_) ?_
  · have hi' : i < n := by omega
    have hlt := (hint i hi).2.2.1
    have hev : ∀ᶠ u in 𝓝[<] cs (i + 1), ∃ g', IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z
        g' ∧ ∀ a b : Λ, matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z
          g' - Ap i) a b) ≤ δ / (2 * kCorr ℓ ℓin) := by
      filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
      have hut : u ≤ t := hu.2.le.trans (hcs (i + 1) hi).2
      obtain ⟨g', hg'⟩ := hexR u ((hcs0 i hi').trans hu.1.le) (hu.2.trans_le (hcs (i + 1) hi).2)
      exact ⟨g', hg', hI _ _ (hint i hi) u hu.1.le hu.2 hut _ (hgp i hi') g' hg'⟩
    exact block_interval_left hM hc hdeg hz hL hHc hHh hY (hs0.trans (hcs0 _ hi))
      ((hcs (i + 1) hi).2.trans (htF.trans hF1)) hev (hgm (i + 1) hi) x y
  · have hn' : n - 1 < n := by omega
    rcases (hcs (n - 1) hn').2.lt_or_eq with h | h
    · have hcF : cs (n - 1) < M8.finTime ℓ := h.trans_le htF
      obtain ⟨c'', hc''⟩ := exists_next_correction hL (hcs (n - 1) hn').1 hcF
      exact hI _ _ hc'' t h.le (hlast c'' hc''.2.1 hc''.2.2.1) le_rfl _ (hgp _ hn') g hg x y
    · have hu := hgp (n - 1) hn'
      rw [h] at hu
      have e : g = gp (n - 1) := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM
        (QD.Lib.M8Stretch.isHermitian_comparisonPath hL hHh hY t) hc hdeg (hs0.trans ht0) (htF.trans hF1) hg hu
      change matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g -
        shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde (cs (n - 1))) (walkMatrix c Λ) (cs (n - 1)) z (gp (n - 1)))
          x y) ≤ _
      rw [h, ← e]
      exact matOpNorm_block_sub_self_le _ x y hB

end QD.M8Distances
