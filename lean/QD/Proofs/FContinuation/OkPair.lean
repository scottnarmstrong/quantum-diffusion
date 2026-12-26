module

public import QD.Proofs.FContinuation.Pairs
public import QD.Lib.Semicircle
public import QD.Lib.VStarConj
public import QD.Lib.PropagationShared

/-!
# Proposition 11.5: the distances of the pairs are closed

"a common stop up to which the distances to the references of each pair and conjugate pair
... are at most `ε₂`". The stop is the exit of a closed condition, read on the trace fields selected on the branch of
Proposition 5.1 (`QD.Lib.BranchSel.branchSel`). For two parameters `z₁ = E₁ + iη`, `z₂ = E₂ + iη` of the statement (one real
parameter `E` at `η = 0`) the opposite-sign distance `dist(z₁, z̄₂)` and the equal-sign distance `(τ + η)‖X - K_s(z₁, z₂)‖` are
at most `ε₂` at a limit of times and data where they are (`okPair_of_tendsto`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ENNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

open QD.Lib.BranchRegularity QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma tendsto_twoRes {Gk G'k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG₁ : Tendsto Gk atTop (𝓝 G)) (hG₂ : Tendsto G'k atTop (𝓝 G')) :
    Tendsto (fun k => twoRes (Gk k) (G'k k)) atTop (𝓝 (twoRes G G')) := by
  have h1 : ∀ p q, Tendsto (fun k => Gk k p q) atTop (𝓝 (G p q)) := fun p q =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hG₁ p) q
  have h2 : ∀ p q, Tendsto (fun k => G'k k p q) atTop (𝓝 (G' p q)) := fun p q =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hG₂ p) q
  unfold twoRes
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (h1 (x, a) (y, b)).mul (h2 (y, b) (x, a)))

lemma tendsto_conjTranspose {n : Type*} {Gk : ℕ → Matrix n n ℂ} {G : Matrix n n ℂ} (hG : Tendsto Gk atTop (𝓝 G)) :
    Tendsto (fun k => (Gk k)ᴴ) atTop (𝓝 Gᴴ) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q =>
    (Complex.continuous_conj.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hG q) p)

/-- The semicircle value of the statement: `msc(z)` above the axis, `m_sc(E + i0)` on it. -/
noncomputable def mscF (z : ℂ) : ℂ := if 0 < z.im then scStieltjes z else mscBoundary z.re

/-- The semicircle value at the lower parameter `z̄` of the statement. -/
noncomputable def mscLowF (z : ℂ) : ℂ := if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)

/-- The trace field selected on the branch. -/
noncomputable def selF (c : Cond) (t : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  branchSel (walkMatrix c Λ) t z H

/-- The resolvent of the selected trace field. -/
noncomputable def selR (c : Cond) (t : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent H (walkMatrix c Λ) t z (selF c t z H)

/-- The distance bounds of the pair `(z, z₂)` at time `t`, read on the selected trace fields of the input `H`. -/
def okPair (c : Cond) (𝒬 : Matrix Λ Λ ℂ) (η ε₂ t : ℝ) (z z₂ : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  distFromWalk (walkMatrix c Λ) 𝒬 t z (conj z₂) (mscF z) (mscLowF z₂) (selF c t z H) (fun x => conj (selF c t z₂ H x))
      (twoRes (selR c t z H) (selR c t z₂ H)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
    distSame (1 - t) η (twoRes (selR c t z H) (selR c t z₂ H)) (walkKernel (walkMatrix c Λ) t (mscF z) (mscF z₂)) ≤ ε₂

lemma mscF_pos {E η : ℝ} (hη : 0 < η) : mscF ⟨E, η⟩ = scStieltjes ⟨E, η⟩ := ite_eq_left hη

lemma mscLowF_pos {E η : ℝ} (hη : 0 < η) : mscLowF ⟨E, η⟩ = conj (scStieltjes ⟨E, η⟩) := by
  rw [mscLowF, ite_eq_left hη, QD.Lib.Semicircle.scStieltjes_conj]

lemma mscF_zero (E : ℝ) : mscF ⟨E, 0⟩ = mscBoundary E := ite_eq_right (lt_irrefl 0)

lemma mscLowF_zero (E : ℝ) : mscLowF ⟨E, 0⟩ = conj (mscBoundary E) := ite_eq_right (lt_irrefl 0)

/-- The walk kernels of the pair are continuous at `t`, the denominator `Δ + τ v_*` does not vanish and `|Δ| + τ > 0`. -/
lemma pair_facts {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {η E₁ E₂ : ℝ} (hη : 0 ≤ η)
    (hE₁ : E₁ ^ 2 ≤ 4) (hlam : 1 / 2 < ‖(mscBoundary E₁ * mscBoundary E₁)⁻¹ - 1 / 2‖)
    (hreal : η = 0 → E₁ = E₂ ∧ E₁ ^ 2 < 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htη : η = 0 → t < 1) :
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (mscF ⟨E₁, η⟩) (mscLowF ⟨E₂, η⟩)) t ∧
      ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (mscF ⟨E₁, η⟩) (mscF ⟨E₂, η⟩)) t ∧
      specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩) + ((1 - t : ℝ) : ℂ) * vStarPair (mscF ⟨E₁, η⟩) (mscLowF ⟨E₂, η⟩) ≠ 0 ∧
      0 < ‖specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩)‖ + (1 - t) := by
  rcases hη.eq_or_lt with h0 | hpos
  · subst h0
    obtain ⟨rfl, hE4⟩ := hreal rfl
    have ht' := htη rfl
    obtain ⟨hK1, hK2⟩ := continuousAt_walkKernels (Λ := Λ) hc hdeg le_rfl hE₁ hlam ht0 ht1 htη
    simp only [lt_irrefl, ite_false] at hK1 hK2
    rw [mscF_zero, mscLowF_zero]
    refine ⟨hK2, hK1, ?_, ?_⟩
    · refine specGap_add_ne_zero ?_
      rw [Complex.sub_conj]
      have him : 0 < (mscBoundary E₁).im := by
        rw [mscBoundary_im]
        exact div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
      simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
    · have : 0 < 1 - t := by linarith
      positivity
  · obtain ⟨h10, h11⟩ := scStieltjes_mem (z := ⟨E₁, η⟩) hpos
    obtain ⟨h20, h21⟩ := scStieltjes_mem (z := ⟨E₂, η⟩) hpos
    have hi1 := QD.Lib.PropagationShared.im_scStieltjes_pos' (z := ⟨E₁, η⟩) hpos
    have hi2 := QD.Lib.PropagationShared.im_scStieltjes_pos' (z := ⟨E₂, η⟩) hpos
    rw [mscF_pos hpos, mscF_pos hpos, mscLowF_pos hpos]
    have hn : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ‖a * b‖ < 1 := fun a b ha hb => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt ha
    have hgap : specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩) ≠ 0 := by
      have := specGap_add_ne_zero (a := (⟨E₁, η⟩ : ℂ) - conj ⟨E₂, η⟩) (b := 0) (τ := 0) (by simp; linarith)
      simpa [specGap] using this
    refine ⟨continuousAt_walkKernel_pair hc hdeg (mul_ne_zero h10 ((map_ne_zero _).2 h20))
        (hn _ _ h11 (by rwa [Complex.norm_conj])) ht0 ht1,
      continuousAt_walkKernel_pair hc hdeg (mul_ne_zero h10 h20) (hn _ _ h11 h21) ht0 ht1, ?_, ?_⟩
    · refine specGap_add_ne_zero ?_
      simp only [Complex.sub_im, Complex.conj_im]
      have : 0 ≤ 1 - t := by linarith
      nlinarith
    · have : 0 ≤ 1 - t := by linarith
      have := norm_pos_iff.2 hgap
      linarith

/-- **The distances of a pair are closed.** Along times `t_k → t` and selected data converging to those at `t`, the bounds
of `okPair` pass to the limit. At `η = 0` the two parameters agree (the statement has one real parameter). -/
theorem okPair_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ)
    {η E₁ E₂ ε₂ : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε₂) (hE₁ : E₁ ^ 2 ≤ 4)
    (hlam : 1 / 2 < ‖(mscBoundary E₁ * mscBoundary E₁)⁻¹ - 1 / 2‖) (hreal : η = 0 → E₁ = E₂ ∧ E₁ ^ 2 < 4)
    {tk : ℕ → ℝ} {t : ℝ} (ht : Tendsto tk atTop (𝓝 t)) (htk : ∀ k, tk k ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (htη : η = 0 → t < 1) {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hg₁ : Tendsto (fun k => selF c (tk k) ⟨E₁, η⟩ (Hk k)) atTop (𝓝 (selF c t ⟨E₁, η⟩ H)))
    (hg₂ : Tendsto (fun k => selF c (tk k) ⟨E₂, η⟩ (Hk k)) atTop (𝓝 (selF c t ⟨E₂, η⟩ H)))
    (hG₁ : Tendsto (fun k => selR c (tk k) ⟨E₁, η⟩ (Hk k)) atTop (𝓝 (selR c t ⟨E₁, η⟩ H)))
    (hG₂ : Tendsto (fun k => selR c (tk k) ⟨E₂, η⟩ (Hk k)) atTop (𝓝 (selR c t ⟨E₂, η⟩ H)))
    (h : ∀ k, okPair c 𝒬 η ε₂ (tk k) ⟨E₁, η⟩ ⟨E₂, η⟩ (Hk k)) : okPair c 𝒬 η ε₂ t ⟨E₁, η⟩ ⟨E₂, η⟩ H := by
  have hconj : Tendsto (fun k => fun x => conj (selF c (tk k) ⟨E₂, η⟩ (Hk k) x)) atTop
      (𝓝 fun x => conj (selF c t ⟨E₂, η⟩ H x)) :=
    ((continuous_pi fun x => Complex.continuous_conj.comp (continuous_apply x)).tendsto _).comp hg₂
  have hXo : Tendsto (fun k => twoRes (selR c (tk k) ⟨E₁, η⟩ (Hk k)) (selR c (tk k) ⟨E₂, η⟩ (Hk k))ᴴ) atTop
      (𝓝 (twoRes (selR c t ⟨E₁, η⟩ H) (selR c t ⟨E₂, η⟩ H)ᴴ)) :=
    tendsto_twoRes hG₁ (tendsto_conjTranspose hG₂)
  have hXs : Tendsto (fun k => twoRes (selR c (tk k) ⟨E₁, η⟩ (Hk k)) (selR c (tk k) ⟨E₂, η⟩ (Hk k))) atTop
      (𝓝 (twoRes (selR c t ⟨E₁, η⟩ H) (selR c t ⟨E₂, η⟩ H))) :=
    tendsto_twoRes hG₁ hG₂
  obtain ⟨hK, hK', hden, hpos⟩ := pair_facts (Λ := Λ) hc hdeg hη hE₁ hlam hreal ht0 ht1 htη
  constructor
  · exact distFromWalk_le_of_tendsto hc hdeg 𝒬 ht hg₁ hconj hXo hε htk hK hden hpos fun k => (h k).1
  · have hτ : Tendsto (fun k => 1 - tk k + η) atTop (𝓝 (1 - t + η)) :=
      (tendsto_const_nhds.sub ht).add tendsto_const_nhds
    exact le_of_tendsto' (hτ.mul ((continuous_matOpNorm.tendsto _).comp (hXs.sub (hK'.tendsto.comp ht))))
      fun k => (h k).2

end QD.FContinuation
