module

public import QD.Lib.GridTerm
public import QD.Lib.InputchangeShared
public import QD.Lib.ExcessLipschitz
public import QD.Defs.Setting.Inputs
public import QD.Lib.M9FullCore.Boxes

/-!
# Lemma 14.20: the transform of a conjugate pair is close to the identity (Step 3)

proof of Lemma 14.20: at the common positive parameter `z` the forms use `T = pairT 𝒬 s z z̄ m m̄ g ḡ`, and
`T - 1 = (τ/(Im z + τ Im m)) diag(Im g - Im m)𝒬`, so `‖T - 1‖ ≤ r / Im m` when every cell root mean square of `g - m` is at
most `r` (`norm_pairT_conj_sub_one_le`, from `Lib.GridTerm.norm_diagonal_mul_cellAverage_le`). The cell root mean square moves
by at most `δ + ‖m' - m‖` when `g` moves by `δ` pointwise and `m` to `m'` (`rmsDeviation_le_of_near`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- The cell root mean square under a pointwise change of the field and a change of the centre. -/
lemma rmsDeviation_le_of_near (Q : Finset (Fin 3 → ℤ)) {g g' : Λ → ℂ} {m m' : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖g' x - g x‖ ≤ δ) : rmsDeviation Q g' m' ≤ rmsDeviation Q g m + (δ + ‖m - m'‖) := by
  have e : rmsDeviation Q g' m' = rmsDeviation Q (fun x => g' x + (m - m')) m := by
    unfold rmsDeviation
    congr 2
    funext x
    congr 2
    ring
  rw [e]
  have h2 : ∀ x, ‖(g' x + (m - m')) - g x‖ ≤ δ + ‖m - m'‖ := fun x =>
    calc ‖(g' x + (m - m')) - g x‖ = ‖(g' x - g x) + (m - m')‖ := by ring_nf
      _ ≤ ‖g' x - g x‖ + ‖m - m'‖ := norm_add_le _ _
      _ ≤ δ + ‖m - m'‖ := by linarith [h x]
  have := QD.Lib.ExcessLipschitz.abs_rmsDeviation_sub_le Q m (add_nonneg hδ (norm_nonneg _)) h2
  linarith [(abs_le.1 this).2]

/-- `traceGap g ḡ = Im g` and `vStarPair m m̄ = Im m`. -/
lemma traceGap_conj_sub (g : Λ → ℂ) (m : ℂ) (x : Λ) :
    traceGap g (fun w => conj (g w)) x - vStarPair m (conj m) = (((g x).im : ℝ) : ℂ) - ((m.im : ℝ) : ℂ) := by
  have h1 : ∀ u : ℂ, (u - conj u) / (2 * Complex.I) = ((u.im : ℝ) : ℂ) := fun u => by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  rw [traceGap, vStarPair, h1, h1]

/-- **The transform of a conjugate pair is close to the identity.** -/
lemma norm_pairT_conj_sub_one_le (𝒢 : Finpartition Λ) {s r : ℝ} (hs : s < 1) {z m : ℂ} (hz : 0 ≤ z.im)
    (hm : 0 < m.im) (g : Λ → ℂ) (hr : 0 ≤ r) (h : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g m ≤ r) :
    ‖pairT (cellAverage 𝒢) s z (conj z) m (conj m) g (fun w => conj (g w)) - 1‖ ≤ r / m.im := by
  have hτ : 0 < 1 - s := by linarith
  have hgap : specGap z (conj z) = ((z.im : ℝ) : ℂ) := by
    rw [specGap, Complex.sub_conj]
    push_cast
    field_simp
  have hv : vStarPair m (conj m) = ((m.im : ℝ) : ℂ) := by
    rw [vStarPair, Complex.sub_conj]
    push_cast
    field_simp
  set w : Λ → ℂ := fun x => traceGap g (fun w => conj (g w)) x - vStarPair m (conj m) with hw
  have hT : pairT (cellAverage 𝒢) s z (conj z) m (conj m) g (fun w => conj (g w)) - 1 =
      (((1 - s : ℝ) : ℂ) / (specGap z (conj z) + ((1 - s : ℝ) : ℂ) * vStarPair m (conj m))) •
        (Matrix.diagonal w * cellAverage 𝒢) := by
    rw [pairT, transformT, add_sub_cancel_left]
  have hden : 0 < z.im + (1 - s) * m.im := by positivity
  have hκ : ‖((1 - s : ℝ) : ℂ) / (specGap z (conj z) + ((1 - s : ℝ) : ℂ) * vStarPair m (conj m))‖ ≤ 1 / m.im := by
    rw [hgap, hv, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hτ.le hden.le), div_le_div_iff₀ hden hm]
    nlinarith
  have hW : ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ r :=
    QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 w hr fun Q hQ => by
      have := QD.Lib.InputchangeShared.boxMean_sub_im_le (h Q hQ)
      simpa only [hw, traceGap_conj_sub] using this
  rw [hT, norm_smul]
  calc _ ≤ 1 / m.im * r := mul_le_mul hκ hW (norm_nonneg _) (by positivity)
    _ = r / m.im := by ring

/-- The cell root mean square under a change of the field on the cell only. -/
lemma rmsDeviation_le_of_near_on (Q : Finset (Fin 3 → ℤ)) {g g' : Λ → ℂ} {m m' : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x : Λ, x.1 ∈ Q → ‖g' x - g x‖ ≤ δ) : rmsDeviation Q g' m' ≤ rmsDeviation Q g m + (δ + ‖m - m'‖) := by
  classical
  set g'' : Λ → ℂ := fun x => if x.1 ∈ Q then g' x else g x with hg''
  have hs : (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ‖g' x - m'‖ ^ 2) =
      ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ‖g'' x - m'‖ ^ 2 :=
    Finset.sum_congr rfl fun x hx => by
      rw [Finset.mem_filter] at hx
      simp only [hg'', hx.2, ite_true]
  have e : rmsDeviation Q g' m' = rmsDeviation Q g'' m' := by
    unfold rmsDeviation boxMean
    rw [hs]
  rw [e]
  refine rmsDeviation_le_of_near Q hδ fun x => ?_
  by_cases hx : x.1 ∈ Q
  · simp only [hg'', hx, ite_true]
    exact h x hx
  · simp only [hg'', hx, ite_false, sub_self, norm_zero]
    exact hδ

/-- **The cell root mean square of the cube from a subcube** (proof of Lemma 14.20): on a cell `Q` inside the subcube, the
field
`g₁` of the cube is within `η` of the field `g₂'` of the subcube, which is within `δ` of `g₂` everywhere. -/
lemma rmsDeviation_cube_le (h : Λ₂ ⊆ Λ) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ₂) {g₁ : Λ → ℂ} {g₂' g₂ : Λ₂ → ℂ}
    {m m' : ℂ} {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (h1 : ∀ x : Λ₂, x.1 ∈ Q → ‖g₁ ⟨x.1, h x.2⟩ - g₂' x‖ ≤ η)
    (h2 : ∀ x : Λ₂, ‖g₂' x - g₂ x‖ ≤ δ) : rmsDeviation Q g₁ m' ≤ rmsDeviation Q g₂ m + ((η + δ) + ‖m - m'‖) := by
  rw [rmsDeviation_restrict h hQ g₁ (fun x => g₁ ⟨x.1, h x.2⟩) m' fun _ _ => rfl]
  refine rmsDeviation_le_of_near_on Q (add_nonneg hη hδ) fun x hx => ?_
  calc ‖g₁ ⟨x.1, h x.2⟩ - g₂ x‖ = ‖(g₁ ⟨x.1, h x.2⟩ - g₂' x) + (g₂' x - g₂ x)‖ := by ring_nf
    _ ≤ ‖g₁ ⟨x.1, h x.2⟩ - g₂' x‖ + ‖g₂' x - g₂ x‖ := norm_add_le _ _
    _ ≤ η + δ := add_le_add (h1 x hx) (h2 x)

end QD.Lib.M9FullCore
