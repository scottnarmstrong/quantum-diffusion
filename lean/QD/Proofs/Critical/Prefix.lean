module

public import QD.Defs.M13.Level
public import QD.Defs.Setting.Lengths

/-!
# Proposition 22.2: combining the prefixes of the inputs

§18: the structural parameters are taken small enough (resp. the thresholds large enough) for all
the inputs at once; `RowExponents` is monotone in `c_D` and `ν`; the interval `I_sym` of Proposition 16.1 on `I₀` contains
`I ⊂ I₀`.
-/

@[expose] public section

namespace QD.Critical

lemma rowExponents_mono {cD ν cD' ν' ν₁ ν₂ : ℝ} (hcD : cD ≤ cD') (hν : ν ≤ ν') (h : RowExponents cD ν ν₁ ν₂) :
    RowExponents cD' ν' ν₁ ν₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, lt_of_lt_of_le h2 (min_le_min (by linarith) le_rfl), h3, h4.trans hν, h5, h6⟩

end QD.Critical
