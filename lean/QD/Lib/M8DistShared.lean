module

public import QD.Lib.BlockNorm
public import QD.Lib.M8Path
public import QD.Lib.SiteBounds
public import QD.Lib.BranchRegularity.RightClosed

/-!
# Small shared facts of section M8: blocks and site traces under site projections, the left limit of the comparison path,
continuity of the walk kernel, monotonicity of `IsReachedLeft`, sums over `range (2n)`

* `sum_range_two_mul_pairs`: `∑_{k < 2n} f k = ∑_{i < n} (f (2i) + f (2i+1))`.
* `block_siteProj_sandwich`, `norm_block_le_siteProj`: the block `(x, y)` of `Z` is that of `P_x Z P_y`, so `‖Z_{xy}‖ ≤ ‖P_x Z P_y‖`.
* `norm_siteTrace_le_siteProj`: `‖tr_x Z‖ ≤ ‖P_x Z P_x‖`.
* `eventually_not_isCorrectionTime_nhdsLT`, `tendsto_comparisonPath_nhdsLT`: the correction times are finite, so the comparison path
  tends from the left to its left value.
* `continuousAt_walkKernel_walk`: `u ↦ walkKernel S u m₁ m₂` is continuous on `[0, 1]` for the walk of a conductance with
  `m₁ m₂ ≠ 0`, `‖m₁ m₂‖ < 1`.
* `isReachedLeft_anti`: a reached left side at `t` gives one at every `u ≤ t`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.BranchRegularity

namespace QD.Lib.M8DistShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `∑_{k < 2n} f k = ∑_{i < n} (f (2i) + f (2i+1))`. -/
lemma sum_range_two_mul_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- The block `(x, y)` of `P_x Z P_y` is that of `Z`. -/
lemma block_siteProj_sandwich (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (siteProj M x * Z * siteProj M y) x y = block Z x y := by
  funext a b
  simp [block, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `‖Z_{xy}‖ ≤ ‖P_x Z P_y‖`. -/
lemma norm_block_le_siteProj (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖block Z x y‖ ≤ ‖siteProj M x * Z * siteProj M y‖ := by
  rw [← block_siteProj_sandwich Z x y]
  exact QD.Lib.norm_block_le _ x y

/-- `‖tr_x Z‖ ≤ ‖P_x Z P_x‖`. -/
lemma norm_siteTrace_le_siteProj (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteTrace Z x‖ ≤ ‖siteProj M x * Z * siteProj M x‖ := by
  have e : siteTrace (siteProj M x * Z * siteProj M x) x = siteTrace Z x := by
    simp [siteTrace, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [← e]
  exact QD.Lib.SiteBounds.norm_siteTrace_le _ x

/-- No correction time in a left neighbourhood of `t` (other than `t`). -/
lemma eventually_not_isCorrectionTime_nhdsLT {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, ¬ M8.IsCorrectionTime ℓ ℓin u := by
  have hcl : IsClosed ({s : ℝ | M8.IsCorrectionTime ℓ ℓin s} \ {t}) :=
    ((QD.Lib.M8Path.finite_correctionTimes hL).sdiff).isClosed
  have h1 : ∀ᶠ u in 𝓝 t, u ∉ ({s : ℝ | M8.IsCorrectionTime ℓ ℓin s} \ {t}) :=
    hcl.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu hut
  exact fun hc => hu ⟨hc, fun e => lt_irrefl t (e ▸ hut)⟩

/-- The comparison path tends from the left to its left value. -/
lemma tendsto_comparisonPath_nhdsLT {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hL : 1 ≤ ℓin)
    (hH : Continuous Hhat) (t : ℝ) :
    Tendsto (fun u => M8.comparisonPath ℓ ℓin Hhat Ytilde u) (𝓝[<] t)
      (𝓝 (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t)) :=
  (QD.Lib.M8Path.tendsto_comparisonPathLeft hL hH t).congr'
    ((eventually_not_isCorrectionTime_nhdsLT hL t).mono fun _ hu => (QD.Lib.M8Path.comparisonPath_of_not hL hu).symm)

/-- The walk kernel `u ↦ walkKernel S u m₁ m₂` of the walk of a conductance is continuous on `[0, 1]` when `m₁ m₂ ≠ 0` and
`‖m₁ m₂‖ < 1`. -/
lemma continuousAt_walkKernel_walk {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {m₁ m₂ : ℂ}
    (h0 : m₁ * m₂ ≠ 0) (h1 : ‖m₁ * m₂‖ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m₁ m₂) t := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  unfold walkKernel walkLambda
  exact continuousAt_walkKernel (isUnit_lam_sub hSB hB ht0 ht1 (half_lt_norm_inv_sub h0 h1))

/-- A reached left side at `t` gives a reached left side at every `u ≤ t`. -/
lemma isReachedLeft_anti {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {qpol qstar : ℕ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {u t : ℝ} (hut : u ≤ t)
    (h : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) :
    M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ u :=
  ⟨h.1, h.2.1, fun v hv0 hvu => h.2.2 v hv0 (hvu.trans_le hut)⟩

end QD.Lib.M8DistShared
