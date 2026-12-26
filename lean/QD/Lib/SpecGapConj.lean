module

public import QD.Defs.M1.Shifted

/-!
# The spectral gap of a conjugate pair

`Δ = (z - z̄)/(2i) = η` for `z = E + iη`.
-/

public section

open scoped ComplexConjugate

namespace QD.Lib.SpecGapConj

/-- `Δ = (z - z̄)/(2i) = η` for `z = E + iη`. -/
lemma specGap_conj (E η : ℝ) : specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩) = (η : ℂ) := by
  have e : (⟨E, η⟩ : ℂ) - conj ⟨E, η⟩ = 2 * Complex.I * η := by
    apply Complex.ext <;> simp; ring
  rw [specGap, e]
  field_simp

end QD.Lib.SpecGapConj
