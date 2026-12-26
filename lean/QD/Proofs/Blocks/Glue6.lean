module

public import QD.Proofs.Blocks.Glue5
public import QD.Proofs.Blocks.Glue4

/-!
# Proposition 21.1, glue: common bounds over the list, large `r`, the powers of `z = r^{β/1200}`

* a finite list of smooth compactly supported profiles has a common support radius and common bounds of `|χ|`, `|χ'|`;
* every power `r^ε` (`ε > 0`) eventually exceeds a given constant;
* the identities between the powers of `z = r^{β/1200}` and the powers of `r` used by the events.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff

namespace QD.Blocks

lemma exists_bounds_of_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ Lb Cχ Cd : ℝ, 0 ≤ Lb ∧ tsupport χ ⊆ Set.Icc (-Lb) Lb ∧ (∀ θ, |χ θ| ≤ Cχ) ∧ ∀ θ, |deriv χ θ| ≤ Cd := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨C₂, hC₂⟩ := hc.deriv.exists_bound_of_continuous (hχ.continuous_deriv (by simp))
  refine ⟨max R 0, C₁, C₂, le_max_right _ _, fun θ hθ => ?_, fun θ => hC₁ θ, fun θ => hC₂ θ⟩
  have h := hR hθ
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  exact abs_le.1 (h.trans (le_max_left _ _))

/-- Common bounds over a finite list of smooth compactly supported profiles. -/
lemma exists_list_bounds (L : List (ℝ → ℝ)) (hL : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ) :
    ∃ Lb Cχ Cd : ℝ, 0 ≤ Lb ∧
      ∀ χ ∈ L, tsupport χ ⊆ Set.Icc (-Lb) Lb ∧ (∀ θ, |χ θ| ≤ Cχ) ∧ ∀ θ, |deriv χ θ| ≤ Cd := by
  induction L with
  | nil => exact ⟨0, 0, 0, le_rfl, fun χ hχ => absurd hχ List.not_mem_nil⟩
  | cons χ L ih =>
    obtain ⟨L₀, C₀, D₀, hL₀, h₀⟩ := ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨L₁, C₁, D₁, hL₁, hs, hb, hd⟩ :=
      exists_bounds_of_contDiff (hL χ List.mem_cons_self).1 (hL χ List.mem_cons_self).2
    refine ⟨max L₀ L₁, max C₀ C₁, max D₀ D₁, hL₀.trans (le_max_left _ _), fun ψ hψ => ?_⟩
    have hIcc : ∀ {l : ℝ}, l ≤ max L₀ L₁ → Set.Icc (-l) l ⊆ Set.Icc (-max L₀ L₁) (max L₀ L₁) :=
      fun hl => Set.Icc_subset_Icc (neg_le_neg hl) hl
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact ⟨hs.trans (hIcc (le_max_right _ _)), fun θ => (hb θ).trans (le_max_right _ _),
        fun θ => (hd θ).trans (le_max_right _ _)⟩
    · obtain ⟨hs', hb', hd'⟩ := h₀ ψ hψ
      exact ⟨hs'.trans (hIcc (le_max_left _ _)), fun θ => (hb' θ).trans (le_max_left _ _),
        fun θ => (hd' θ).trans (le_max_left _ _)⟩

/-- Every power `r^ε`, `ε > 0`, eventually exceeds `C`. -/
lemma exists_le_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ r : ℝ, R ≤ r → C ≤ r ^ ε :=
  eventually_atTop.1 ((tendsto_atTop.1 (tendsto_rpow_atTop hε)) C)

lemma z_pow' {r : ℕ} {β : ℝ} (n : ℕ) {e : ℝ} (he : (n : ℝ) * β / 1200 = e) :
    ((r : ℝ) ^ (β / 1200)) ^ n = (r : ℝ) ^ e := by
  rw [z_pow_eq, he]

lemma one_div_z_pow {r : ℕ} {β : ℝ} (n : ℕ) {e : ℝ} (he : (n : ℝ) * β / 1200 = e) :
    1 / ((r : ℝ) ^ (β / 1200)) ^ n = (r : ℝ) ^ (-e) := by
  rw [z_pow' n he, one_div, Real.rpow_neg (Nat.cast_nonneg r)]

lemma isAdmissibleCenter_of {margin lo hi E δ : ℝ} {χ : ℝ → ℝ} (hlo : -2 < lo - margin) (hhi : hi + margin < 2)
    (h : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc lo hi) : IsAdmissibleCenter margin χ E δ := by
  intro θ hθ u hu
  have h1 := h θ hθ
  have h2 := abs_le.1 hu
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The window at width `δ' ≤ w` around `s ∈ [a, b]` stays in `[a - w, b + w]`. -/
lemma window_mem {a b s δ' w : ℝ} (hs : s ∈ Set.Icc a b) (hδ' : 0 < δ') (hw : δ' ≤ w) :
    ∀ θ ∈ tsupport window, s + δ' * θ ∈ Set.Icc (a - w) (b + w) := by
  intro θ hθ
  have h := tsupport_window_subset hθ
  have h1 : -δ' < δ' * θ := by nlinarith [h.1]
  have h2 : δ' * θ < δ' := by nlinarith [h.2]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- At a level: `r^{40β} ≤ J^σ`, `J^{-σ} ≤ 1`, `J^{-150σ} ≤ r^{-β/6}`. -/
lemma level_facts {M : ℕ} {B σ β : ℝ} {r j : ℕ} (hB : 0 ≤ B) (hβ : BetaChoice B σ β) (hσ : 0 < σ) (hr : 1 ≤ (r : ℝ))
    (hl : IsLevelOf M B r j) :
    (r : ℝ) ^ (40 * β) ≤ lengthJ M B j ^ σ ∧ lengthJ M B j ^ (-σ) ≤ 1 ∧
      lengthJ M B j ^ (-(150 * σ)) ≤ (r : ℝ) ^ (-(β / 6)) := by
  have hJ := one_le_lengthJ (M := M) hB j
  have h40 := rpow_le_lengthJ_pow hB hβ (by linarith) hl
  refine ⟨h40, Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith), ?_⟩
  have hβ0 := hβ.1
  have h1 : (r : ℝ) ^ (β / 6) ≤ lengthJ M B j ^ (150 * σ) := by
    calc (r : ℝ) ^ (β / 6) ≤ (r : ℝ) ^ (40 * β * 150) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      _ = ((r : ℝ) ^ (40 * β)) ^ (150 : ℝ) := Real.rpow_mul (by linarith) _ _
      _ ≤ (lengthJ M B j ^ σ) ^ (150 : ℝ) := Real.rpow_le_rpow (by positivity) h40 (by norm_num)
      _ = lengthJ M B j ^ (150 * σ) := by rw [← Real.rpow_mul (by linarith), mul_comm]
  rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
  exact inv_anti₀ (by positivity) h1

end QD.Blocks
