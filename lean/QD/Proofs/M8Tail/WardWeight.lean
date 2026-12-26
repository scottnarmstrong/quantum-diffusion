module

public import QD.Proofs.M8Tail.Positive
public import QD.Proofs.M8Tail.WeightedGronwall
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.Resolvent

/-!
# The Grönwall rate of Step 1 from the Ward identity (proof of Lemma 13.9)

"By (8.18) and the block bound, `X_sS Im g_{s₀} ≤ 2h̃² Im g_{s₀}`, using the initial weights before the first
correction." For an upper solution `g` of a Hermitian input at `t < 1` with `G = G_t(z)` and `X = X⁺ = 𝒳(G, G^*)`:

* `isNonneg_twoRes`: `X ≥ 0` entrywise (`QD.Lib.Resolvent.twoRes_conjTranspose`);
* `twoRes_mulVec_ward`: `X(η + τS Im g) = Im g` (the left Ward identity `QD.Lib.UpperUnique.WardData.left`);
* `ward_weight_row`: if `(1 - ε)w ≤ Im g ≤ (1 + ε)w` with `ε ≤ 1/3`, then `∑ₓ |(XS)_{yx}| wₓ ≤ 2(1 - t)⁻¹ w_y`
  (`mulVec_S_le` and `weight_row`). With `w = Im g_{s₀}` this is the hypothesis `hA` of `weighted_gronwall` with the rate
  `2/(1 - s)` of `gronwall_factor`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma isNonneg_twoRes (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : IsNonneg (twoRes G Gᴴ) := fun x y => by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose]
  exact Complex.zero_le_real.2 (by positivity)

/-- The left Ward identity in vector form: `X⁺(η + τS Im g) = Im g`. -/
lemma twoRes_mulVec_ward (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} {g : Λ → ℂ} (hg : IsUpperSolution H S t z g) :
    twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ *ᵥ
        ((fun _ => (z.im : ℂ)) + ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ))) =
      fun x => ((g x).im : ℂ) := by
  have wd := QD.Lib.UpperUnique.wardData_upper hS (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hH S) ht0 ht1
    hg.1 hg.2.1 hg.2.2
  funext x
  rw [wd.left x]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cplx, Matrix.map_apply,
    QD.Lib.Resolvent.twoRes_conjTranspose, QD.Lib.Resolvent.blockSq]
  push_cast
  rfl

/-- The right Ward identity in vector form: `(X⁺)ᵀ(η + τS Im g) = Im g`. -/
lemma twoRes_transpose_mulVec_ward (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H S t z g) :
    (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ)ᵀ *ᵥ
        ((fun _ => (z.im : ℂ)) + ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ))) =
      fun x => ((g x).im : ℂ) := by
  have wd := QD.Lib.UpperUnique.wardData_upper hS (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hH S) ht0 ht1
    hg.1 hg.2.1 hg.2.2
  funext x
  rw [wd.right x]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cplx,
    Matrix.map_apply, QD.Lib.Resolvent.twoRes_conjTranspose, QD.Lib.Resolvent.blockSq]
  push_cast
  rfl

/-- The weighted row sums of `XS` are at most `2(1 - t)⁻¹` for a nonnegative `X` with `X(η + τS Im g) = Im g`, in a weight
`w` with `(1 - ε)w ≤ Im g ≤ (1 + ε)w`, `ε ≤ 1/3`. -/
lemma ward_rate_of {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {t : ℝ}
    (ht1 : t < 1) {z : ℂ} (hz : 0 < z.im) {g : Λ → ℂ} (hg : ∀ x, 0 ≤ (g x).im)
    (hW : X *ᵥ ((fun _ => (z.im : ℂ)) + ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ))) =
      fun x => ((g x).im : ℂ))
    {w : Λ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε3 : ε ≤ 1 / 3) (hlo : ∀ x, (1 - ε) * w x ≤ (g x).im)
    (hhi : ∀ x, (g x).im ≤ (1 + ε) * w x) (y : Λ) :
    ∑ x, ‖(X * cplx S) y x‖ * w x ≤ 2 / (1 - t) * w y := by
  have hτ : 0 < 1 - t := by linarith
  have hc : (0 : Λ → ℂ) ≤ fun _ => (z.im : ℂ) := fun _ => Complex.zero_le_real.2 hz.le
  have hAv := mulVec_S_le hX S hc hτ hW
  have hκ : 0 < 1 - ε := by linarith
  have hrow := weight_row (isNonneg_mul hX (cplx_nonneg hS)) (inv_nonneg.2 hτ.le) hAv
    (w := fun x => (1 - ε) * w x) (κ := (1 + ε) / (1 - ε))
    (fun x => Complex.real_le_real.2 (hlo x))
    (fun x => Complex.real_le_real.2 (by rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hκ.ne']; exact hhi x)) y
  have hw : 0 ≤ w y := by
    have := hg y
    nlinarith [hlo y, hhi y]
  have e : ∑ x, ‖(X * cplx S) y x‖ * ((1 - ε) * w x) = (1 - ε) * ∑ x, ‖(X * cplx S) y x‖ * w x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e] at hrow
  have h2 : (1 - t)⁻¹ * ((1 + ε) / (1 - ε)) * ((1 - ε) * w y) ≤ (1 - ε) * (2 / (1 - t) * w y) := by
    have h3 : (1 - t)⁻¹ * ((1 + ε) / (1 - ε)) * ((1 - ε) * w y) = (1 + ε) * ((1 - t)⁻¹ * w y) := by
      field_simp
    have h4 : (1 - ε) * (2 / (1 - t) * w y) = (2 - 2 * ε) * ((1 - t)⁻¹ * w y) := by
      field_simp
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (inv_nonneg.2 hτ.le) hw)
  exact le_of_mul_le_mul_left (hrow.trans h2) hκ

/-- The weighted row sums of `X⁺S` are at most `2(1 - t)⁻¹` in a weight `w` with `(1 - ε)w ≤ Im g ≤ (1 + ε)w`, `ε ≤ 1/3`. -/
lemma ward_weight_row (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z : ℂ} {g : Λ → ℂ} (hg : IsUpperSolution H S t z g)
    {w : Λ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε3 : ε ≤ 1 / 3) (hlo : ∀ x, (1 - ε) * w x ≤ (g x).im)
    (hhi : ∀ x, (g x).im ≤ (1 + ε) * w x) (y : Λ) :
    ∑ x, ‖(twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ * cplx S) y x‖ * w x ≤
      2 / (1 - t) * w y :=
  ward_rate_of (isNonneg_twoRes _) hS ht1 hg.1 hg.2.2 (twoRes_mulVec_ward hM hH hS ht0 ht1.le hg) hε hε3 hlo hhi y

/-- The same for the transpose `(X⁺)ᵀS` (the transposed orientation, proof of Lemma 13.9). -/
lemma ward_weight_row_transpose (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H S t z g) {w : Λ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε3 : ε ≤ 1 / 3)
    (hlo : ∀ x, (1 - ε) * w x ≤ (g x).im) (hhi : ∀ x, (g x).im ≤ (1 + ε) * w x) (y : Λ) :
    ∑ x, ‖((twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ)ᵀ * cplx S) y x‖ * w x ≤
      2 / (1 - t) * w y :=
  ward_rate_of (fun x y => isNonneg_twoRes _ y x) hS ht1 hg.1 hg.2.2
    (twoRes_transpose_mulVec_ward hM hH hS ht0 ht1.le hg) hε hε3 hlo hhi y

end QD.M8Tail
