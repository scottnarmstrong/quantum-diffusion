module

public import QD.Lib.Approx
public import QD.Lib.BlockSchur
public import QD.Lib.Shells
public import QD.Lib.SupDist
public import Mathlib.Analysis.PSeries
public import QD.Lib.InvSqSum

/-!
# Lemma 11.3: band approximation of the resolvent by truncation

Step 3: cutting the blocks of `G_s` beyond a width `w` changes it, by Schur's test, by at
most the largest absolute block row sum beyond `w`. For a polynomial bound `b(h_d/|x - y|_∞)^q` this sum is bounded by summing
over shells; for a bound uniform beyond `w` (exponential decay) by the number of sites.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx QD.Lib.InvSqSum

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The truncation of an orbital matrix to the blocks within distance `w`. -/
lemma ap_of_blocks {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {W δ w : ℝ} {u : ℕ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hGn : ‖G‖ ≤ W ^ u / 2) (f : ℕ → ℝ) (hf0 : ∀ j, 0 ≤ f j)
    (hb : ∀ x y : Λ, w < supDist x.1 y.1 → ‖block G x y‖ ≤ f (supDist x.1 y.1))
    (hrow : ∀ x : Λ, ∑ y : Λ, (if w < (supDist x.1 y.1 : ℝ) then f (supDist x.1 y.1) else 0) ≤ W ^ u * δ) :
    Ap W δ opn (Rng Prod.fst w) u G := by
  set G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.of fun p q => if (supDist p.1.1 q.1.1 : ℝ) ≤ w then G p q else 0
    with hG'
  have hWu : 0 ≤ W ^ u := by linarith [norm_nonneg G]
  have hdiff : ‖G - G'‖ ≤ W ^ u * δ := by
    refine QD.Lib.BlockSchur.norm_le_of_block_le _
      (fun x y => if w < (supDist x.1 y.1 : ℝ) then f (supDist x.1 y.1) else 0) _ (mul_nonneg hWu hδ)
      (fun x y => by split_ifs <;> simp [hf0]) (fun x y => by rw [QD.Lib.SupDist.supDist_comm x.1 y.1]) hrow
      (fun x y => ?_)
    split_ifs with h
    · have e : block (G - G') x y = block G x y := by
        ext a b
        simp [block, hG', not_le.2 h]
      rw [e]
      exact hb x y h
    · have e : block (G - G') x y = 0 := by
        ext a b
        simp [block, hG', not_lt.1 h]
      rw [e, norm_zero]
  have hW2 : W ^ u * δ ≤ W ^ u / 2 := by nlinarith
  refine ⟨hGn.trans (by linarith), G', fun p q hpq => ?_, ?_, hdiff⟩
  · by_contra hc
    exact hpq (by simp [hG', not_le.1 (not_le.2 (not_le.1 hc))])
  · change ‖G'‖ ≤ W ^ u
    have h1 : ‖G'‖ ≤ ‖G‖ + ‖G - G'‖ := by
      calc ‖G'‖ = ‖G - (G - G')‖ := by rw [sub_sub_cancel]
        _ ≤ ‖G‖ + ‖G - G'‖ := norm_sub_le _ _
    linarith

/-- The sum of `(1 + |x - y|_∞)^{-4}` over the sites `y` is at most `54`. -/
lemma sum_inv_fourth_le (x : Λ) : ∑ y : Λ, ((1 + (supDist x.1 y.1 : ℝ)) ^ 4)⁻¹ ≤ 54 := by
  have e : ∑ y : Λ, ((1 + (supDist x.1 y.1 : ℝ)) ^ 4)⁻¹ = ∑ z ∈ Λ, ((1 + (supDist z x.1 : ℝ)) ^ 4)⁻¹ := by
    rw [← Finset.sum_coe_sort Λ]
    exact Finset.sum_congr rfl fun y _ => by rw [QD.Lib.SupDist.supDist_comm]
  rw [e]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ x.1 (fun j => ((1 + (j : ℝ)) ^ 4)⁻¹) (fun j => by positivity)
  refine hN.trans ?_
  have h2 : ∀ j ∈ Finset.range N, 27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ)) ^ 4)⁻¹ = 27 * ((1 + (j : ℝ)) ^ 2)⁻¹ := by
    intro j _
    have : (0 : ℝ) < 1 + j := by positivity
    field_simp
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  have := sum_range_inv_sq_le N
  linarith

/-- The block row sums beyond `w` of a polynomial bound `b (h_d/|x - y|_∞)^q`, `q ≥ 4`. -/
lemma row_sum_poly_le {b hd w : ℝ} {q : ℕ} (hb : 0 ≤ b) (hd0 : 0 < hd) (hw : 1 ≤ w) (hq : 4 ≤ q) (x : Λ) :
    ∑ y : Λ, (if w < (supDist x.1 y.1 : ℝ) then b * (hd / supDist x.1 y.1) ^ q else 0) ≤
      864 * b * hd ^ 4 * (hd / w) ^ (q - 4) := by
  set c := 16 * b * hd ^ 4 * (hd / w) ^ (q - 4) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ y : Λ, (if w < (supDist x.1 y.1 : ℝ) then b * (hd / supDist x.1 y.1) ^ q else 0) ≤
      c * ((1 + (supDist x.1 y.1 : ℝ)) ^ 4)⁻¹ := by
    intro y
    split_ifs with h
    · set d : ℝ := ((supDist x.1 y.1 : ℕ) : ℝ)
      have hd1 : 1 < d := lt_of_le_of_lt hw h
      have hdpos : 0 < d := by linarith
      have hr : hd / d ≤ hd / w := div_le_div_of_nonneg_left hd0.le (by linarith) h.le
      have e : (hd / d) ^ q = (hd / d) ^ (q - 4) * (hd ^ 4 / d ^ 4) := by
        rw [← div_pow, ← pow_add, Nat.sub_add_cancel hq]
      rw [e]
      have h1 : (hd / d) ^ (q - 4) ≤ (hd / w) ^ (q - 4) := pow_le_pow_left₀ (by positivity) hr _
      have h3 : (d ^ 4)⁻¹ ≤ 16 * ((1 + d) ^ 4)⁻¹ := by
        have h4 : (1 + d) ^ 4 ≤ (2 * d) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        calc (d ^ 4)⁻¹ = 16 / (2 * d) ^ 4 := by field_simp; ring
          _ ≤ 16 / (1 + d) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
          _ = 16 * ((1 + d) ^ 4)⁻¹ := div_eq_mul_inv _ _
      have h2 : hd ^ 4 / d ^ 4 ≤ 16 * hd ^ 4 * ((1 + d) ^ 4)⁻¹ := by
        rw [div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ hd ^ 4)
        linarith
      calc b * ((hd / d) ^ (q - 4) * (hd ^ 4 / d ^ 4)) ≤ b * ((hd / w) ^ (q - 4) * (16 * hd ^ 4 * ((1 + d) ^ 4)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hb
        _ = c * ((1 + d) ^ 4)⁻¹ := by rw [hc]; ring
    · positivity
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (sum_inv_fourth_le x) hc0
  calc _ ≤ c * 54 := this
    _ = 864 * b * hd ^ 4 * (hd / w) ^ (q - 4) := by rw [hc]; ring

/-- The number of sites of a cube of side `n` is at most `(2n + 1)³`. -/
lemma card_le_of_cube {n : ℕ} (hΛ : IsCubeOfSide Λ n) : (Fintype.card Λ : ℝ) ≤ (2 * n + 1) ^ 3 := by
  obtain ⟨a, rfl⟩ := hΛ
  have hsub : cube a n ⊆ box (a - fun _ => (n : ℤ)) (a + fun _ => (n : ℤ)) := by
    intro z hz
    rw [QD.Lib.Shells.mem_box_radius]
    unfold cube box at hz
    rw [Finset.mem_Icc] at hz
    unfold supDist
    refine Finset.sup_le fun i _ => ?_
    have h1 := hz.1 i
    have h2 := hz.2 i
    simp only at h1 h2
    omega
  have h := Finset.card_le_card hsub
  rw [QD.Lib.Shells.card_box_radius] at h
  rw [Fintype.card_coe]
  exact_mod_cast h

end QD.ContinuationLocal
