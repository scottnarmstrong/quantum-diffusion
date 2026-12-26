module

public import QD.Proofs.DelmotteHeatKernel.Nash

/-!
# On-diagonal decay

`sq_col_le`: for conductances `≥ c_* > 0` with degrees `≤ 1/2`, the column `u_n = S^n δ_x` satisfies
`‖u_n‖₂² ≤ (108/c_*)^{3/2} n^{-3/2}` for `n ≥ 1`.

Nash's argument: `‖u_n‖₁ = 1`, `‖u_{n+1}‖² ≤ ‖u_n‖² - c_* G(u_n)` and the Nash inequality give
`a_n ≤ A R² (a_n - a_{n+1}) + 2R⁻³` for all `R ≥ 1` (`a_n = ‖u_n‖²`, `A = 6/c_*`); with `a_n = v_n³` and
`R = ⌈2/v_n⌉`, `v_{n+1}⁻² ≥ v_n⁻² + 1/(18A)` (`decay_seq`).
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.Nash

namespace QD.DelmotteHeatKernel

/-! ### The columns of the walk -/

variable {c : Cond}

/-- The column `u = S^n δ_x`. -/
noncomputable def col (c : Cond) (x : Site) (n : ℕ) : Site → ℝ :=
  opPow c n (delta x)

lemma fs_col (c : Cond) (x : Site) (n : ℕ) : (col c x n).HasFiniteSupport :=
  fs_opPow c n (fs_delta x)

lemma col_nonneg (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site) (n : ℕ) (z : Site) :
    0 ≤ col c x n z :=
  opPow_nonneg hc hdeg n (fun y => by unfold delta; split_ifs <;> norm_num) z

lemma finsum_delta (x : Site) : ∑ᶠ z, delta x z = 1 := by
  rw [finsum_eq_single _ x fun z hz => by simp [delta, hz]]
  simp [delta]

lemma finsum_col (c : Cond) (x : Site) (n : ℕ) : ∑ᶠ z, col c x n z = 1 := by
  induction n with
  | zero => exact finsum_delta x
  | succ n ih =>
    unfold col at ih ⊢
    rw [opPow, finsum_op c (fs_opPow c n (fs_delta x)), ih]

lemma sq_col_pos (c : Cond) (x : Site) (n : ℕ) : 0 < ∑ᶠ z, col c x n z ^ 2 := by
  have hex : ∃ z, col c x n z ≠ 0 := by
    by_contra h
    push Not at h
    have := finsum_col c x n
    simp [h] at this
  obtain ⟨z, hz⟩ := hex
  have := sum_le_finsum (fs_sq (fs_col c x n)) (fun _ => sq_nonneg _) {z}
  rw [Finset.sum_singleton] at this
  exact lt_of_lt_of_le (by positivity) this

/-- **On-diagonal decay**: `‖S^n δ_x‖₂² ≤ (108/c_*)^{3/2} n^{-3/2}`. -/
theorem sq_col_le {cstar : ℝ} (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (x : Site) {n : ℕ} (hn : 1 ≤ n) :
    ∑ᶠ z, col c x n z ^ 2 ≤ (108 / cstar) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have h := decay_seq (a := fun n => ∑ᶠ z, col c x n z ^ 2) (A := 6 / cstar) (by positivity)
    (by
      change ∑ᶠ z, delta x z ^ 2 = 1
      rw [finsum_eq_single _ x fun z hz => by simp [delta, hz]]
      simp [delta])
    (fun n => sq_col_pos c x n)
    (fun n => sq_opPow_le hc0 hdeg 1 (fs_col c x n))
    (fun n R hR => by
      have hN := nash (fs_col c x n) hR
      have habs : ∑ᶠ z, |col c x n z| = 1 := by
        rw [← finsum_col c x n]
        exact finsum_congr fun z => abs_of_nonneg (col_nonneg hc0 hdeg x n z)
      rw [habs, one_pow, mul_one] at hN
      have hE := sq_op_le hc0 hdeg (fs_col c x n)
      have hG := energy_ge hc (fs_col c x n)
      have hsucc : col c x (n + 1) = op c (col c x n) := rfl
      rw [hsucc]
      have hgrad : grad (col c x n) ≤ (∑ᶠ z, col c x n z ^ 2 - ∑ᶠ z, op c (col c x n) z ^ 2) / cstar := by
        rw [le_div_iff₀ hcs]
        linarith
      have hR0 : (0 : ℝ) ≤ R ^ 2 := by positivity
      calc ∑ᶠ z, col c x n z ^ 2 ≤ 6 * R ^ 2 * grad (col c x n) + 2 / R ^ 3 := hN
        _ ≤ 6 * R ^ 2 * ((∑ᶠ z, col c x n z ^ 2 - ∑ᶠ z, op c (col c x n) z ^ 2) / cstar) + 2 / R ^ 3 := by
            gcongr
        _ = _ := by ring)
    hn
  have e : 18 * (6 / cstar) = 108 / cstar := by ring
  rw [e] at h
  exact h

end QD.DelmotteHeatKernel
