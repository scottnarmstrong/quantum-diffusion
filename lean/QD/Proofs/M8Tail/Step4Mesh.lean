module

public import QD.Proofs.M8Tail.Step4
public import QD.Lib.HeightLength

/-!
# Step 4 of Lemma 13.9: from the preceding mesh point

"Use (13.24) on a deterministic mesh [...] including both sides of each correction and the endpoints of the range
`h̃ ≤ hℓ_in^{10^{-8}}`. [...] At a reached time the ball contains the ball at the preceding mesh point and `h` has increased.
Positivity therefore gives (13.22)." And (§13.4) "The ratio `h̃/h` increases".

* `heightLength_anti`: `h = (τ + η)^{-1/2}` decreases in `τ = 1 - s`, so `h̃` and `h` increase in `s`;
* `range_iff`: `h̃ ≤ hL` iff `τ + η ≤ L²τ`; `range_of_le`: the range at `t` gives the range at every earlier `t_k`;
* `mesh_far_le`: at `t ≥ t_k` the normalized far row mass of `X ≥ 0` at radius `h̃(t)L` is at most `h(t_k)^{-2}` times the far
  mass of `X̄` at the lattice radius `⌊h̃(t_k)L⌋`, plus the row error and the oscillation (`far_chain`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `h = (τ + η)^{-1/2}` decreases in `τ`. -/
lemma heightLength_anti {τ τ' η : ℝ} (hpos : 0 < τ + η) (h : τ ≤ τ') : heightLength τ' η ≤ heightLength τ η := by
  unfold heightLength
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)

lemma heightLength_pos {τ η : ℝ} (hpos : 0 < τ + η) : 0 < heightLength τ η :=
  Real.rpow_pos_of_pos hpos _

/-- `(h^2)⁻¹ = τ + η` increases in `τ`: `h(t)^{-2} ≤ h(t_k)^{-2}` for `t_k ≤ t`. -/
lemma inv_heightLength_sq_le {τ τ' η : ℝ} (hpos : 0 < τ + η) (h : τ ≤ τ') :
    (heightLength τ η ^ 2)⁻¹ ≤ (heightLength τ' η ^ 2)⁻¹ := by
  rw [QD.Lib.HeightLength.heightLength_sq hpos, QD.Lib.HeightLength.heightLength_sq (by linarith), inv_inv, inv_inv]
  linarith

/-- The range `h̃ ≤ hL` (`τ > 0`, `η ≥ 0`, `L ≥ 0`) is `τ + η ≤ L²τ`. -/
lemma range_iff {τ η L : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) (hL : 0 ≤ L) :
    heightLength τ 0 ≤ heightLength τ η * L ↔ τ + η ≤ L ^ 2 * τ := by
  have h0 := heightLength_pos (τ := τ) (η := 0) (by linarith)
  have h1 := heightLength_pos (τ := τ) (η := η) (by linarith)
  have hs0 := QD.Lib.HeightLength.heightLength_sq (τ := τ) (η := 0) (by linarith)
  have hs1 := QD.Lib.HeightLength.heightLength_sq (τ := τ) (η := η) (by linarith)
  rw [add_zero] at hs0
  rw [← sq_le_sq₀ h0.le (mul_nonneg h1.le hL), mul_pow, hs0, hs1, inv_mul_eq_div,
    le_div_iff₀ (by linarith : 0 < τ + η), inv_mul_le_iff₀ hτ]
  constructor <;> intro h <;> linarith

/-- "The ratio `h̃/h` increases": the range at `t` gives the range at every `t_k ≤ t` (`τ = 1 - t ≤ τ_k = 1 - t_k`). -/
lemma range_of_le {τ τk η L : ℝ} (hτ : 0 < τ) (hk : τ ≤ τk) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (h : heightLength τ 0 ≤ heightLength τ η * L) : heightLength τk 0 ≤ heightLength τk η * L := by
  rw [range_iff hτ hη hL] at h
  rw [range_iff (hτ.trans_le hk) hη hL]
  have hL1 : τ ≤ L ^ 2 * τ := by linarith
  have hL2 : 1 ≤ L ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

/-- **From the preceding mesh point** (proof of Lemma 13.9): for `X ≥ 0`, `t_k ≤ t < 1`, `L ≥ 0`, the normalized far row
mass of
`X` at radius `h̃(t)L` is at most `h(t_k)^{-2}` times the far mass of `X̄` at the lattice radius `r = ⌊h̃(t_k)L⌋` plus
`‖((Y - X̄)f)_y‖` plus `‖((X - Y)f)_y‖`, `f` the indicator of the complement of the ball of radius `r` about `y`. -/
lemma mesh_far_le {X Y Xb : Matrix Λ Λ ℂ} (hX : IsNonneg X) (y : Λ) {t tk η L : ℝ} (htk : tk ≤ t) (ht1 : t < 1)
    (hη : 0 ≤ η) (hL : 0 ≤ L) :
    (heightLength (1 - t) η ^ 2)⁻¹ * ∑ x ∈ Finset.univ.filter
        (fun x : Λ => heightLength (1 - t) 0 * L < (supDist x.1 y.1 : ℝ)), (X y x).re ≤
      (heightLength (1 - tk) η ^ 2)⁻¹ * (wMass Xb (fun _ => 1) y (farSet y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) +
        ‖((Y - Xb) *ᵥ farInd y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) y‖ +
        ‖((X - Y) *ᵥ farInd y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) y‖) := by
  have hτ : 0 < 1 - t := by linarith
  have hk : 1 - t ≤ 1 - tk := by linarith
  have hρ' : 0 ≤ heightLength (1 - tk) 0 * L :=
    mul_nonneg (heightLength_pos (by linarith)).le hL
  have hρ : heightLength (1 - tk) 0 * L ≤ heightLength (1 - t) 0 * L :=
    mul_le_mul_of_nonneg_right (heightLength_anti (by linarith) hk) hL
  have hc := far_chain (Y := Y) (Xb := Xb) hX y hρ' hρ
  have hs0 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Λ => heightLength (1 - t) 0 * L < (supDist x.1 y.1 : ℝ)),
      (X y x).re := Finset.sum_nonneg fun x _ => re_nonneg_of hX y x
  calc _ ≤ (heightLength (1 - tk) η ^ 2)⁻¹ * ∑ x ∈ Finset.univ.filter
          (fun x : Λ => heightLength (1 - t) 0 * L < (supDist x.1 y.1 : ℝ)), (X y x).re :=
        mul_le_mul_of_nonneg_right (inv_heightLength_sq_le (by linarith) hk) hs0
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 (sq_nonneg _))

end QD.M8Tail
