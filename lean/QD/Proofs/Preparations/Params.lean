module

public import QD.Lib.L1Prefix
public import QD.Lib.ParamsExist

/-!
# Proposition 3.8: the structural parameters and the exponents

The inputs Proposition 22.2, Proposition 22.3, Proposition 16.1, Proposition 17.2 and `DMIdentifyClaim` open with the
parameter prefix of Theorem 3.3 (`QD.Lib.L1Prefix.L1`); one admissible `p` serves all of them. The exponents `ν₁, ν₂, σ, β`
must satisfy `RowExponents` for the
constants `c_D, ν` of both Proposition 22.2 and Proposition 22.3 (`QD.Lib.ExponentTools.rowExponents_mono`).
-/

@[expose] public section

namespace QD.Preparations

/-- An admissible parameter record meeting an L1 prefix exists. -/
lemma exists_of_L1 {Q : M9.Params → Prop} (h : QD.Lib.L1Prefix.L1 Q) : ∃ p : M9.Params, p.Admissible ∧ Q p := by
  obtain ⟨ν, γ, hν, hγ, C, q, m, k⟩ := h
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, Cemp, hC, hq, hqm, hm⟩ :=
    QD.Lib.ParamsExist.exists_admissible ν γ hν hγ C q m
  exact ⟨p, hp, k p hp h1 h2 h3 h4 h5 h6 Cemp hC hq hqm hm⟩

end QD.Preparations
