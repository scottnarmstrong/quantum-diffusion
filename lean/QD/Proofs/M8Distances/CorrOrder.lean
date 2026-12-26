module

public import QD.Lib.M8Path

/-!
# Lemma 13.8: the retained orders at a correction (§13.2, §13.3)

At a correction time `t` the corrections at or after `t` include `t` itself (`QD.Lib.M8Path.one_le_correctionsFrom`), so
`q_max = q_* + 3·#{s' ≥ t}` has `q_* ≤ q_max - 3`: the order `q_*` used by (13.19) is retained in the change clauses of
(13.17) (`segment_band_le`).
-/

@[expose] public section

namespace QD.M8Distances

/-- **The order `q_*` is retained at a correction:** `q_* ≤ q_max - 3`. -/
lemma qStar_le_qMax_sub {ℓ ℓin t : ℝ} (hℓin : 1 ≤ ℓin) (ht : M8.IsCorrectionTime ℓ ℓin t) (qs : ℕ) :
    qs ≤ M8.qMax qs (M8.correctionsFrom ℓ ℓin t) - 3 := by
  have h := QD.Lib.M8Path.one_le_correctionsFrom hℓin ht
  rw [M8.qMax]
  omega

end QD.M8Distances
