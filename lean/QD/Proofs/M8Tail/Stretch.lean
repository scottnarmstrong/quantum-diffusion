module

public import QD.Lib.M8Path
public import QD.Defs.M2.Directions
public import QD.Lib.M8TailShared

/-!
# The comparison path on a continuous stretch (§13.2, proof of Lemma 13.9)

Between two consecutive correction times `a < b` the comparison path moves with `Ĥ` alone, so on `[a, b]` it is the input
`H^{(a)}_t = H'_a + Ĥ_t - Ĥ_a` (right values on `[a, b)`, the left limit at `b`), which has the form required by `pair_ito`
(`hermitianBM_sub`: `Ĥ_t - Ĥ_a = ∑_ι (Ŵ_ι(t) - Ŵ_ι(a))V_ι`). "Integrate with the predictable stopped integrands, taking left
limits at the corrections."

* `comparisonPath_stretch`: no correction time in `(a, t]` ⇒ `H'_t = H'_a + Ĥ_t - Ĥ_a`;
* `comparisonPathLeft_stretch`: `a < t`, no correction time in `(a, t)` ⇒ `H'_{t⁻} = H'_a + Ĥ_t - Ĥ_a`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma comparisonPath_stretch (hL : 1 ≤ ℓin) {a t : ℝ} (hat : a ≤ t)
    (hno : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → a < s' → t < s') :
    M8.comparisonPath ℓ ℓin Hhat Ytilde t = M8.comparisonPath ℓ ℓin Hhat Ytilde a + (Hhat t - Hhat a) := by
  rw [QD.Lib.M8Path.comparisonPath_eq hL, QD.Lib.M8Path.comparisonPath_eq hL]
  have e : (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t) =
      (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ a) := by
    ext s'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h.1, not_lt.1 fun has => absurd h.2 (not_le.2 (hno s' h.1 has))⟩, fun h => ⟨h.1, h.2.trans hat⟩⟩
  rw [e]
  abel

lemma comparisonPathLeft_stretch (hL : 1 ≤ ℓin) {a t : ℝ} (hat : a < t)
    (hno : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → a < s' → t ≤ s') :
    M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t = M8.comparisonPath ℓ ℓin Hhat Ytilde a + (Hhat t - Hhat a) := by
  rw [QD.Lib.M8Path.comparisonPathLeft_eq hL, QD.Lib.M8Path.comparisonPath_eq hL]
  have e : (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· < t) =
      (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ a) := by
    ext s'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h.1, not_lt.1 fun has => absurd h.2 (not_lt.2 (hno s' h.1 has))⟩,
      fun h => ⟨h.1, h.2.trans_lt hat⟩⟩
  rw [e]
  abel

end QD.M8Tail
