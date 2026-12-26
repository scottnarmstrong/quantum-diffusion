module

public import QD.Defs.Setting.Inputs

/-!
# Proposition 17.1: `Good` is monotone in the error bounds `(𝖺, 𝖾)`

`goodAtLevel_mono`: both bounds enter Definition 3.2 only as upper bounds ((G2), (G3)), so `Good` with `(𝖺, 𝖾)` gives `Good`
with any
larger `(𝖺', 𝖾')`; used with `𝖺' = max 𝖺 0`, `𝖾' = max 𝖾 0` to meet the sign conditions of Lemma 16.5 and Lemma 17.3.
-/

@[expose] public section

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma goodAtLevel_mono {Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ} {c : Cond} {j : ℕ} {E : ℝ} {𝒢 : Finpartition Λ} {Z : List ℂ}
    {a e a' e' : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 Z a e H)
    (ha : a ≤ a') (he : e ≤ e') : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 Z a' e' H := by
  obtain ⟨hH, hR, g, hg, ⟨g1, g2, g3, g4, g5⟩, gZ, hZ, hcl⟩ := h
  refine ⟨hH, hR, g, hg, ⟨g1, fun Q hQ hb => ?_, g3, g4.trans (ENNReal.ofReal_le_ofReal he), g5⟩, gZ, hZ, hcl⟩
  obtain ⟨k1, k2, k3⟩ := g2 Q hQ hb
  exact ⟨k1.trans ha, k2.trans ha, k3.trans ha⟩

end QD.PResponse
