module

public import QD.Statements.M9.Induction
public import QD.Statements.M9.M9Base
public import QD.Statements.M9.M9Directions
public import QD.Statements.M9.M9Full
public import QD.Statements.M9.M9Mixed
public import QD.Statements.M9.M9Realrelative
public import QD.Statements.M9.M9Removal
public import QD.Statements.M9.M9Tails
public import QD.Statements.M9.Levelcount
public import QD.Statements.M9.M9ErrorboundsClaim
public import QD.Statements.M9.M9InductionstepClaim
public import QD.Statements.M1.ShiftedZeroClaim

/-!
# Theorem 3.3

The strong induction over the levels. The step `M9InductionstepClaim` (the level-`j` bound under `IH(j)`, both cases, with
`C_G` and `C_𝖺, C_𝖾` chosen independently of the level) gives `IH(j)` for every `j` by induction on `j`
(`IH(0)` is vacuous; `IH(j + 1)` is `IH(j)` and the step at `j`), hence the probability bound at every level, "This closes the
strong induction". The deterministic bounds `𝖺_j ≤ M^{-0.45}`, `𝖾_j ≤ M^{-0.41}` are `M9ErrorboundsClaim`
 at the step's `C_𝖺, C_𝖾`, after one increase of `M₀`; it needs `B > 1` and `γ₃ > 0`, from (14.3).

Unused inputs: Lemma 14.21, Lemma 14.9, Lemma 14.20, Lemma 14.23, Lemma 14.22, Lemma 14.17, Lemma 14.18
(they enter through the step), Proposition 14.1 (its proof uses this theorem; in §14 the count at level `j` comes through
`M9CountstepClaim` inside the step), `ShiftedZeroClaim` (the start at `s = 0` is part of Lemma 14.21, inside the step).
-/

@[expose] public section

open MeasureTheory

namespace QD.Induction

/-- **Theorem 3.3**, from the inputs it uses. -/
theorem proof_core : QD.M9ErrorboundsClaim.Stmt → QD.M9InductionstepClaim.Stmt → QD.Induction.Stmt := by
  intro herr hstep a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr₀, Cbulk₀, h⟩ := hstep a b ha hab hb cstar hc0 hc1
  refine ⟨Cpr₀, Cbulk₀, fun Cpr Cbulk hCpr hCb => ?_⟩
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h⟩ := h Cpr Cbulk hCpr hCb
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀,
    fun p hp hqs hm hq₀ hqm hν₀ hγ₂ Cemp hC hqs' hqm' hm' => ?_⟩
  -- `B > 1` and `γ₃ > 0` from (14.3) (§14.2), for `M9ErrorboundsClaim`
  obtain ⟨-, -, -, hb₃, -, -, -, -, -, -, -, hγ₂0, hBmax, -⟩ := id hp
  have hB : 1 < p.B := by
    have h1000 : 1000 * p.b₃ < p.B :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    linarith
  have hγ₃ : 0 < p.γ₃ := by
    have hB0 : 0 < 10 * p.B := by linarith
    unfold M9.Params.γ₃
    exact mul_pos (by norm_num) (lt_min hγ₂0 (lt_min (one_div_pos.2 hB0) (by norm_num)))
  obtain ⟨CG₀, h⟩ := h p hp hqs hm hq₀ hqm hν₀ hγ₂ Cemp hC hqs' hqm' hm'
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨D₀min, h⟩ := h CG hCG
  refine ⟨D₀min, fun D₀ hD₀ => ?_⟩
  obtain ⟨Ca, Ce, M₀, h⟩ := h D₀ hD₀
  obtain ⟨M₁, hM₁⟩ := herr p.B p.γ₃ hB hγ₃ Ca Ce
  refine ⟨Ca, Ce, max M₀ M₁, fun M hM c hc hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 Z hdat => ?_⟩
  have hstepM := h M (le_of_max_le_left hM) c hc hdeg Ω mΩ P ℱ W hW
  -- the strong induction: `IH(j)` at every level
  have hIH : ∀ k : ℕ,
      InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W k := by
    intro k
    induction k with
    | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
      · exact ih i hik
      · exact hstepM i ih
  exact ⟨hstepM j (hIH j) Λ n E 𝒢 Z hdat, hM₁ M (le_of_max_le_right hM) j⟩

/-- **Theorem 3.3**. Only `M9ErrorboundsClaim` and `M9InductionstepClaim` are used. -/
theorem proof : QD.M9Base.Stmt → QD.M9Directions.Stmt → QD.M9Full.Stmt → QD.M9Mixed.Stmt →
    QD.M9Realrelative.Stmt → QD.M9Removal.Stmt → QD.M9Tails.Stmt → QD.Levelcount.Stmt → QD.M9ErrorboundsClaim.Stmt →
    QD.M9InductionstepClaim.Stmt → QD.ShiftedZeroClaim.Stmt → QD.Induction.Stmt :=
  fun _ _ _ _ _ _ _ _ herr hstep _ => proof_core herr hstep

end QD.Induction
