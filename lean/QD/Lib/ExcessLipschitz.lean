module

public import QD.Defs.Setting.Inputs
public import Mathlib.Analysis.MeanInequalities

/-!
# Library: the empirical tests and the cell root mean squares are `1`-Lipschitz in the sup norm

The normalized `L^p` norm `(|Q|⁻¹ ∑_{x ∈ Q} u(x)^p)^{1/p}` (`p ≥ 1`) is monotone and satisfies Minkowski's inequality, and the
constant `δ` has normalized norm at most `δ`. Hence a pointwise change by at most `δ` of the function in `QD.excessNorm`
(exponent `1000`) or of `g` in `QD.rmsDeviation` (exponent `2`) changes these by at most `δ`.
-/

public section

namespace QD.Lib.ExcessLipschitz

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The normalized `L^p` norm over the sites of `Λ` in `Q`. -/
noncomputable def meanNorm (p : ℝ) (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℝ) : ℝ :=
  ((∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), u x ^ p) / Q.card) ^ (1 / p)

/-- Monotonicity and Minkowski: `0 ≤ u ≤ w + δ` gives `‖u‖ ≤ ‖w‖ + δ`. -/
lemma meanNorm_le {p : ℝ} (hp : 1 ≤ p) (Q : Finset (Fin 3 → ℤ)) {u w : Λ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x) (h : ∀ x, u x ≤ w x + δ) :
    meanNorm p Q u ≤ meanNorm p Q w + δ := by
  set F := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hF
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hq : 0 < 1 / p := by positivity
  rcases (Nat.zero_le Q.card).eq_or_lt with hQ | hQ
  · rw [meanNorm, meanNorm, ← hQ, Nat.cast_zero, div_zero, div_zero, Real.zero_rpow hq.ne']
    linarith
  have hQ' : (0 : ℝ) < Q.card := by exact_mod_cast hQ
  have hFQ : (F.card : ℝ) ≤ Q.card := by
    have : F.card ≤ Q.card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
      exact (Finset.mem_filter.mp hx).2
    exact_mod_cast this
  have hdiv : ∀ a : ℝ, 0 ≤ a → (a / Q.card) ^ (1 / p) = a ^ (1 / p) / (Q.card : ℝ) ^ (1 / p) := fun a ha =>
    Real.div_rpow ha hQ'.le _
  have hsum : ∀ v : Λ → ℝ, (∀ x, 0 ≤ v x) → 0 ≤ ∑ x ∈ F, v x ^ p := fun v hv =>
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hv x) _
  have hcq : 0 < (Q.card : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hQ' _
  rw [meanNorm, meanNorm, hdiv _ (hsum u hu), hdiv _ (hsum w hw)]
  have h1 : (∑ x ∈ F, u x ^ p) ^ (1 / p) ≤ (∑ x ∈ F, |w x + δ| ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow (hsum u hu) (Finset.sum_le_sum fun x _ => ?_) hq.le
    rw [abs_of_nonneg (add_nonneg (hw x) hδ)]
    exact Real.rpow_le_rpow (hu x) (h x) hp0.le
  have h2 := Real.Lp_add_le F w (fun _ => δ) hp
  have e1 : ∑ x ∈ F, |w x| ^ p = ∑ x ∈ F, w x ^ p :=
    Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hw x)]
  have e2 : (∑ _x ∈ F, |δ| ^ p) ^ (1 / p) = δ * (F.card : ℝ) ^ (1 / p) := by
    rw [Finset.sum_const, nsmul_eq_mul, abs_of_nonneg hδ, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hδ _),
      ← Real.rpow_mul hδ, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]
  rw [e1, e2] at h2
  have h3 : δ * (F.card : ℝ) ^ (1 / p) ≤ δ * (Q.card : ℝ) ^ (1 / p) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hFQ hq.le) hδ
  rw [div_add' _ _ _ hcq.ne', div_le_div_iff_of_pos_right hcq]
  linarith

/-- The excess norm is the normalized `L^{1000}` norm of the positive part. -/
lemma excessNorm_eq (Q : Finset (Fin 3 → ℤ)) (C : ℝ) (f : Λ → ℝ) :
    excessNorm Q C f = meanNorm (Numbers.excessExp : ℝ) Q (fun x => max (f x - C) 0) := by
  rw [excessNorm, meanNorm, boxMean]
  congr 2
  exact Finset.sum_congr rfl fun x _ => (Real.rpow_natCast _ _).symm

/-- A pointwise change by at most `δ` changes an excess norm by at most `δ`. -/
lemma abs_excessNorm_sub_le (Q : Finset (Fin 3 → ℤ)) (C : ℝ) {f f' : Λ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, |f' x - f x| ≤ δ) : |excessNorm Q C f' - excessNorm Q C f| ≤ δ := by
  have hp : (1 : ℝ) ≤ (Numbers.excessExp : ℝ) := by norm_num [Numbers.excessExp]
  have one : ∀ u v : Λ → ℝ, (∀ x, |u x - v x| ≤ δ) → excessNorm Q C u ≤ excessNorm Q C v + δ := by
    intro u v huv
    rw [excessNorm_eq, excessNorm_eq]
    refine meanNorm_le hp Q hδ (fun x => le_max_right _ _) (fun x => le_max_right _ _) fun x => ?_
    have := (abs_le.1 (huv x)).2
    refine max_le ?_ (add_nonneg (le_max_right _ _) hδ)
    linarith [le_max_left (v x - C) 0]
  rw [abs_le]
  constructor
  · linarith [one f f' fun x => by rw [abs_sub_comm]; exact h x]
  · linarith [one f' f h]

/-- The root mean square is the normalized `L²` norm. -/
lemma rmsDeviation_eq (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) (m : ℂ) :
    rmsDeviation Q g m = meanNorm 2 Q (fun x => ‖g x - m‖) := by
  rw [rmsDeviation, meanNorm, boxMean, Real.sqrt_eq_rpow]
  congr 2
  exact Finset.sum_congr rfl fun x _ => (Real.rpow_natCast _ 2).symm

/-- A pointwise change by at most `δ` changes a cell root mean square by at most `δ`. -/
lemma abs_rmsDeviation_sub_le (Q : Finset (Fin 3 → ℤ)) (m : ℂ) {g g' : Λ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖g' x - g x‖ ≤ δ) : |rmsDeviation Q g' m - rmsDeviation Q g m| ≤ δ := by
  have one : ∀ u v : Λ → ℂ, (∀ x, ‖u x - v x‖ ≤ δ) → rmsDeviation Q u m ≤ rmsDeviation Q v m + δ := by
    intro u v huv
    rw [rmsDeviation_eq, rmsDeviation_eq]
    refine meanNorm_le one_le_two Q hδ (fun x => norm_nonneg _) (fun x => norm_nonneg _) fun x => ?_
    calc ‖u x - m‖ = ‖(u x - v x) + (v x - m)‖ := by ring_nf
      _ ≤ ‖u x - v x‖ + ‖v x - m‖ := norm_add_le _ _
      _ ≤ ‖v x - m‖ + δ := by linarith [huv x]
  rw [abs_le]
  constructor
  · linarith [one g g' fun x => by rw [norm_sub_rev]; exact h x]
  · linarith [one g' g h]

end QD.Lib.ExcessLipschitz
