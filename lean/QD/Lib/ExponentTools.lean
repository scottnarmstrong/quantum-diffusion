module

public import QD.Defs.M13.Level
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponent constraints and large lengths

`RowExponents` is monotone in `(c_D, ν)`; `K ≤ J^α` and `K J^{-α} ≤ ε` for large `J`; a finite list has a common constant
for a property monotone in the constant.
-/

@[expose] public section

open Filter Topology

namespace QD.Lib.ExponentTools

lemma rowExponents_mono {cD ν cD' ν' ν₁ ν₂ : ℝ} (h : RowExponents cD ν ν₁ ν₂) (hc : cD ≤ cD') (hν : ν ≤ ν') :
    RowExponents cD' ν' ν₁ ν₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2.trans_le (min_le_min (by linarith only [hc]) le_rfl), h3, h4.trans hν, h5, h6⟩

lemma ev_le_rpow {α : ℝ} (hα : 0 < α) (K : ℝ) : ∀ᶠ J : ℝ in atTop, K ≤ J ^ α :=
  (tendsto_rpow_atTop hα).eventually_ge_atTop K

lemma ev_mul_rpow_neg_le {α K ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : ∀ᶠ J : ℝ in atTop, K * J ^ (-α) ≤ ε := by
  have h : Tendsto (fun J : ℝ => K * J ^ (-α)) atTop (𝓝 (K * 0)) := (tendsto_rpow_neg_atTop hα).const_mul K
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).mono fun _ h => h.le

/-- A finite list has a common nonnegative constant for a property monotone in the constant. -/
lemma exists_uniform {α : Type*} (L : List α) (P : α → ℝ → Prop) (hmono : ∀ a c c', c ≤ c' → P a c → P a c')
    (h : ∀ a ∈ L, ∃ c, P a c) : ∃ c, 0 ≤ c ∧ ∀ a ∈ L, P a c := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun a ha => absurd ha List.not_mem_nil⟩
  | cons b L ih =>
    obtain ⟨c, hc0, hc⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨c', hc'⟩ := h b List.mem_cons_self
    refine ⟨max c c', hc0.trans (le_max_left _ _), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hmono _ _ _ (le_max_right _ _) hc'
    · exact hmono _ _ _ (le_max_left _ _) (hc a ha)

end QD.Lib.ExponentTools
