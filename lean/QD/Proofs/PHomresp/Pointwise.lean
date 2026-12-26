module

public import QD.Proofs.PHomresp.Cells

/-!
# Proposition 16.3: square sums from pointwise bounds by the weight times cell-bounded fields (proof of Proposition 16.3)

"The estimates (16.30) and (16.36) give …": a field bounded at each site by `a wt(x) ∑_k |g_k(x)|`, where the
`g_k` have cell averages at most `K` on a partition into cells of diameter `≤ r`, has square sum at most `a² m² 2^{10} K² (1 + 2r)³`
(`sum_norm_sq_le`). The constant field `1` has every cell average `1` (`boxRms_one`).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {S : Finset Site}

lemma boxRms_one {Q : Finset Site} (hQ : Q.Nonempty) : boxRms Q (fun _ (_ : Unit) => (1 : ℝ)) = 1 := by
  have hc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  simp [boxRms, Finset.sum_const, inv_mul_cancel₀ hc.ne']

lemma sq_sum_le {m : ℕ} (g : Fin m → ℝ) : (∑ k, |g k|) ^ 2 ≤ m * ∑ k, g k ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) fun k => |g k|
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h
  exact h

/-- **Square sums from pointwise bounds.** -/
lemma sum_norm_sq_le {r a K : ℝ} (hr : 0 < r) (Pt : Finpartition S)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) {m : ℕ} (g : Fin m → Site → ℝ)
    (hg : ∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => g k x) ≤ K) {F : Site → ℂ}
    (hF : ∀ x ∈ S, ‖F x‖ ≤ a * wt r x * ∑ k, |g k x|) :
    ∑ x ∈ S, ‖F x‖ ^ 2 ≤ a ^ 2 * m ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) := by
  have hpt : ∀ x ∈ S, ‖F x‖ ^ 2 ≤ a ^ 2 * m * ∑ k, wt r x * g k x ^ 2 := by
    intro x hx
    have hw0 := (wt_pos hr x).le
    have hw1 := wt_le_one hr x
    have h1 : ‖F x‖ ^ 2 ≤ (a * wt r x * ∑ k, |g k x|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hF x hx) 2
    have h2 := sq_sum_le fun k => g k x
    rw [← Finset.mul_sum]
    calc ‖F x‖ ^ 2 ≤ (a * wt r x * ∑ k, |g k x|) ^ 2 := h1
      _ = a ^ 2 * (wt r x * wt r x) * (∑ k, |g k x|) ^ 2 := by ring
      _ ≤ a ^ 2 * wt r x * (m * ∑ k, g k x ^ 2) := by
          have : wt r x * wt r x ≤ wt r x := by nlinarith
          have h3 : 0 ≤ (∑ k, |g k x|) ^ 2 := sq_nonneg _
          calc a ^ 2 * (wt r x * wt r x) * (∑ k, |g k x|) ^ 2 ≤ a ^ 2 * wt r x * (∑ k, |g k x|) ^ 2 := by
                gcongr
            _ ≤ a ^ 2 * wt r x * (m * ∑ k, g k x ^ 2) := by gcongr
      _ = a ^ 2 * m * (wt r x * ∑ k, g k x ^ 2) := by ring
  have hk : ∀ k, ∑ x ∈ S, wt r x * g k x ^ 2 ≤ 2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3 := fun k => by
    have h := sum_wt_sq_le hr Pt (fun x (_ : Unit) => g k x) hdiam (hg k)
    simpa using h
  calc ∑ x ∈ S, ‖F x‖ ^ 2 ≤ ∑ x ∈ S, a ^ 2 * m * ∑ k, wt r x * g k x ^ 2 := Finset.sum_le_sum hpt
    _ = a ^ 2 * m * ∑ k, ∑ x ∈ S, wt r x * g k x ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ a ^ 2 * m * ∑ _k : Fin m, 2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3 := by
        gcongr with k
        exact hk k
    _ = a ^ 2 * m ^ 2 * (2 ^ 10 * K ^ 2 * (1 + 2 * r) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end QD.PHomresp
