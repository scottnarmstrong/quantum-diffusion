module

public import QD.Proofs.Persist.Height
public import QD.Proofs.Persist.VarCut
public import QD.Proofs.Persist.Exit

/-!
# Persistence: the integral of `h²` up to the exit (Step 3)

Proposition 8.11 (Step 3: "For the continuation, the bounds `h ≤ n`, `h ≥ J/2` and `log n ≤ R` before
`s_ex` give `∫_{s_in}^{s_ex} h² ds = 2 log(h(s_ex)/h(s_in)) ≤ 2R`"; "With jumps, `∫ h² ds ≤ C_cor log L` by (P2)").
`heightLength_le_of_forall_lt`: `h ≤ N` before `t` gives `h(t) ≤ N` (`h` is increasing and continuous); `integral_hsq_le_exit`:
`∫_{s_in}^t h² ≤ 2 log N` for `s_in < t ≤ s_ex` when `ok` gives `h ≤ N` and `h(s_in) ≥ 1`; `integral_hsq_le_fin`: the integral up
to `t ≤ s_fin` is at most that up to `s_fin`.
-/

public section

namespace QD.Persist

/-- **`h ≤ N` before `t` gives `h(t) ≤ N`.** -/
lemma heightLength_le_of_forall_lt {η sIn t N : ℝ} (hN : 0 < N) (ht : sIn < t) (hpos : 0 < 1 - t + η)
    (h : ∀ s, sIn ≤ s → s < t → heightLength (1 - s) η ≤ N) : heightLength (1 - t) η ≤ N := by
  rw [heightLength_le_iff hN hpos]
  by_contra hlt
  push Not at hlt
  set c := 1 + η - (N ^ 2)⁻¹
  set s := max sIn ((c + t) / 2) with hs
  have hs1 : sIn ≤ s := le_max_left _ _
  have hs2 : s < t := max_lt ht (by linarith)
  have hs3 : c < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hspos : 0 < 1 - s + η := by linarith
  have := (heightLength_le_iff hN hspos).1 (h s hs1 hs2)
  linarith

/-- **The integral of `h²` up to the exit** is at most `2 log N` when the bounds give `h ≤ N` and `h(s_in) ≥ 1`. -/
lemma integral_hsq_le_exit {η sIn sFin t N : ℝ} {ok : ℝ → Prop} (hN : 0 < N)
    (hokN : ∀ s, ok s → heightLength (1 - s) η ≤ N) (ht : sIn < t) (htex : t ≤ M4.exitTime sIn sFin ok)
    (hpos : 0 < 1 - t + η) (h1 : 1 ≤ heightLength (1 - sIn) η) :
    ∫ u in sIn..t, heightLength (1 - u) η ^ 2 ≤ 2 * Real.log N := by
  have hle : heightLength (1 - t) η ≤ N := heightLength_le_of_forall_lt hN ht hpos fun s hs1 hs2 =>
    hokN s (QD.Lib.RegularStop.ok_of_lt_exitTime hs1 (lt_of_lt_of_le hs2 htex))
  rw [integral_heightLength_sq ht.le hpos]
  have hhpos : 0 < heightLength (1 - t) η := Real.rpow_pos_of_pos hpos _
  have h2 : Real.log (heightLength (1 - t) η) ≤ Real.log N := Real.log_le_log hhpos hle
  have h3 : 0 ≤ Real.log (heightLength (1 - sIn) η) := Real.log_nonneg h1
  linarith

end QD.Persist
