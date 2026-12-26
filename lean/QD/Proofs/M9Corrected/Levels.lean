module

public import QD.Lib.BulkInterval

/-!
# The energy intervals `I_j` at consecutive levels

§3.1: `I_j` is `I_sym` enlarged at each end by `C_bulk ∑_{i>j} J_i^{-2}`. The enlargement
decreases in `j` (a tail of a summable nonnegative series), so `I_j ⊆ I_{j-1}`; for large `M` it is small, so the energies of
`I_j` lie in `[-A, A]` with `A = (6 + max |a| |b|)/4 < 2`.
-/

@[expose] public section

namespace QD.M9Corrected

variable {M : ℕ}

/-- `I_{i+1} ⊆ I_i`, for `C_bulk ≥ 0`, `B ≥ 2` and `J₀^{-2} ≤ 1/2`. -/
lemma mem_intervalJ_pred {I : Set ℝ} {B Cbulk : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk)
    (hr : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / 2) {i : ℕ} {E : ℝ}
    (hE : E ∈ intervalJ I M B Cbulk (i + 1)) : E ∈ intervalJ I M B Cbulk i := by
  set r : ℝ := Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Real.exp_pos _).le _
  have hg : Summable (fun k : ℕ => r ^ (k + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0 (by linarith)).mul_left r
  have hnn : ∀ k : ℕ, 0 ≤ lengthJ M B k ^ (-2 : ℝ) := fun k => Real.rpow_nonneg (by
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact (Real.exp_pos _).le) _
  have hf : Summable (fun k : ℕ => lengthJ M B (i + 1 + k) ^ (-2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => hnn _) (fun k => QD.Lib.BulkInterval.lengthJ_rpow_le hB i k) hg
  have hsplit := hf.tsum_eq_zero_add
  have htail : (∑' k : ℕ, lengthJ M B (i + 1 + (k + 1)) ^ (-2 : ℝ)) =
      ∑' k : ℕ, lengthJ M B (i + 1 + 1 + k) ^ (-2 : ℝ) :=
    tsum_congr fun k => by rw [show i + 1 + (k + 1) = i + 1 + 1 + k by omega]
  have hle : bulkEnlargement M B Cbulk (i + 1) ≤ bulkEnlargement M B Cbulk i := by
    rw [bulkEnlargement, bulkEnlargement, hsplit, htail]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnn _)) hC
  obtain ⟨h1, h2⟩ := hE
  exact ⟨by linarith, by linarith⟩

/-- The energies of `I_j` satisfy `|E| ≤ (6 + max |a| |b|)/4` once the enlargement is small. -/
lemma abs_le_of_mem_intervalJ' {a b B Cbulk E : ℝ} {j : ℕ} (hab : a ≤ b) (hB : 2 ≤ B) (hC : 0 ≤ Cbulk)
    (hr : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / 2)
    (hsmall : Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ 1 / 2 - max |a| |b| / 4)
    (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk j) : |E| ≤ (6 + max |a| |b|) / 4 := by
  have h1 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab (fun x hx => abs_le_max_abs_abs hx.1 hx.2) hE
  have h2 := QD.Lib.BulkInterval.bulkEnlargement_le hB hC j hr
  linarith

end QD.M9Corrected
