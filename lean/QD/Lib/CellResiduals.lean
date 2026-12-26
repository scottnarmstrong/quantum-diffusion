module

public import QD.Lib.BoxMeans
public import QD.Lib.AuxRanks
public import QD.Lib.Walk

/-!
# Library: Residuals and mean differences (proof of Lemma 14.15)

The data: multipliers `tᵢ` with `∑ᵢ (tᵢ(x) - tᵢ(y))² ≤ M |x - y|²`, and trial potentials `w̃ᵢ` with
`∑ᵢ ‖∇w̃ᵢ - tᵢ∇v‖² ≤ E`.
-/

@[expose] public section

namespace QD.Lib.AltSlopes

open Finset

variable {ι : Type*} [Fintype ι] {a₀ : Fin 3 → ℤ} {n : ℕ} {J M E : ℝ}
  {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}

/-- The hypotheses on the multipliers and the trial potentials. -/
structure Data (t : ι → (Fin 3 → ℤ) → ℝ) (wt : ι → cube a₀ n → ℝ) (v : cube a₀ n → ℝ) (M E : ℝ) : Prop where
  M_nonneg : 0 ≤ M
  mult : ∀ x y : cube a₀ n, ∑ i, (t i x.1 - t i y.1) ^ 2 ≤ M * (supDist x.1 y.1 : ℝ) ^ 2
  grad : ∑ i, ∑ x, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2 ≤ E

variable {t : ι → (Fin 3 → ℤ) → ℝ} {wt : ι → cube a₀ n → ℝ} {v : cube a₀ n → ℝ}

lemma Data.E_nonneg (h : Data t wt v M E) : 0 ≤ E :=
  (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans h.grad

lemma Data.mult_le (h : Data t wt v M E) {x y : Fin 3 → ℤ} (hx : x ∈ cube a₀ n) (hy : y ∈ cube a₀ n) {d : ℝ}
    (hd : (supDist x y : ℝ) ≤ d) : ∑ i, (t i x - t i y) ^ 2 ≤ M * d ^ 2 :=
  (h.mult ⟨x, hx⟩ ⟨y, hy⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) h.M_nonneg)

/-- Sites of a box with sides at most `N` are at distance at most `N`. -/
lemma supDist_le_of_box {lo hi x y : Fin 3 → ℤ} {N : ℝ} (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N)
    (hx : x ∈ box lo hi) (hy : y ∈ box lo hi) : (supDist x y : ℝ) ≤ N := by
  obtain ⟨i, -, hi'⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty (fun i => (x i - y i).natAbs)
  have h1 := (Lib.Box.mem_box_iff _ _ _).1 hx i
  have h2 := (Lib.Box.mem_box_iff _ _ _).1 hy i
  have h3 : ((x i - y i).natAbs : ℤ) ≤ boxSide lo hi i := by
    unfold boxSide
    omega
  have h4 : (((x i - y i).natAbs : ℕ) : ℝ) ≤ (boxSide lo hi i : ℝ) := by
    have h5 := (Int.cast_le (R := ℝ)).2 h3
    rwa [Int.cast_natCast] at h5
  rw [supDist, hi']
  exact h4.trans (hN i)

/-- Boxes of the partition, taken injectively, are disjoint. -/
lemma sum_boxes_le {α : Type*} (D : Finset α) (σ : α → Fin 3 → Finset ℤ) (hσ : ∀ I ∈ D, σ I ∈ auxBoxes P)
    (hinj : Set.InjOn σ D) (F : cube a₀ n → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ I ∈ D, ∑ x ∈ sites (cube a₀ n) (productBox (σ I)), F x ≤ ∑ x, F x := by
  have hdis : (D : Set α).PairwiseDisjoint (fun I => sites (cube a₀ n) (productBox (σ I))) := by
    intro I hI I' hI' hne
    refine disjoint_left.2 fun x hx hx' => hne (hinj hI hI' ?_)
    exact box_disjoint (hσ I hI) (hσ I' hI') (mem_sites.1 hx) (mem_sites.1 hx')
  rw [← sum_biUnion hdis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x

/-- The gradient of `w̃ᵢ - tᵢ(p)v` summed over regions of overlap at most `ov`. -/
lemma Data.sum_grad_le (h : Data t wt v M E) {α : Type*} (D : Finset α) (R : α → Finset (Fin 3 → ℤ))
    (p : α → Fin 3 → ℤ) (N ov : ℝ) (hov : 0 ≤ ov) (hp : ∀ I ∈ D, p I ∈ cube a₀ n)
    (hd : ∀ I ∈ D, ∀ x ∈ sites (cube a₀ n) (R I), (supDist x.1 (p I) : ℝ) ≤ N)
    (hR : ∀ F : cube a₀ n → ℝ, (∀ x, 0 ≤ F x) →
      ∑ I ∈ D, ∑ x ∈ sites (cube a₀ n) (R I), F x ≤ ov * ∑ x, F x) :
    ∑ I ∈ D, ∑ i, ∑ x ∈ sites (cube a₀ n) (R I), ∑ k, edgeGrad (wt i - t i (p I) • v) x k ^ 2 ≤
      ov * (2 * E + 2 * (M * N ^ 2) * gradSq v) := by
  set F : cube a₀ n → ℝ := fun x => 2 * (∑ i, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2) +
    2 * (M * N ^ 2) * ∑ k, edgeGrad v x k ^ 2 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    have := h.M_nonneg
    exact add_nonneg (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  have h1 : ∀ I ∈ D, ∑ i, ∑ x ∈ sites (cube a₀ n) (R I), ∑ k, edgeGrad (wt i - t i (p I) • v) x k ^ 2 ≤
      ∑ x ∈ sites (cube a₀ n) (R I), F x := by
    intro I hI
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    have h2 : ∀ i, ∑ k, edgeGrad (wt i - t i (p I) • v) x k ^ 2 ≤
        2 * (∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2) +
          (t i x.1 - t i (p I)) ^ 2 * (2 * ∑ k, edgeGrad v x k ^ 2) := by
      intro i
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [edgeGrad_sub_smul]
      nlinarith [sq_nonneg (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k -
        (t i x.1 - t i (p I)) * edgeGrad v x k)]
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_mul]
    have h3 := h.mult_le x.2 (hp I hI) (hd I hI x hx)
    have h4 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg zero_le_two (sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (edgeGrad v x k)))
    simp only [hF]
    linarith
  refine (sum_le_sum h1).trans ((hR F hF0).trans (mul_le_mul_of_nonneg_left ?_ hov))
  simp only [hF]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl
  rw [sum_comm]
  exact h.grad

/-- The residual estimate, the second sum of the first line of (14.24). -/
lemma Data.residual_le (h : Data t wt v M E) (hP : IsAuxSidePartitions J a₀ n P) (hJ : 0 ≤ J)
    (w' : cube a₀ n → ℝ) (xQ : (Fin 3 → Finset ℤ) → Fin 3 → ℤ) (hxQ : ∀ I ∈ auxBoxes P, xQ I ∈ productBox I) :
    ∑ i, ∑ I ∈ auxBoxes P, ∑ x,
        (cellResidual (productBox I) (fun y => wt i y + t i y.1 * w' y) (smean (productBox I) (wt i)) x -
          t i (xQ I) * cellResidual (productBox I) (v + w') (smean (productBox I) v) x) ^ 2 ≤
      12 * (2 * J + 2) ^ 2 * (E + M * (2 * J + 2) ^ 2 * gradSq v) + 2 * (M * (2 * J + 2) ^ 2) * ∑ x, w' x ^ 2 := by
  set N := 2 * J + 2 with hN
  have hM := h.M_nonneg
  have hgeo : ∀ I ∈ auxBoxes P, xQ I ∈ cube a₀ n ∧
      (∀ x ∈ sites (cube a₀ n) (productBox I), (supDist x.1 (xQ I) : ℝ) ≤ N) ∧
      ∀ g : cube a₀ n → ℝ, ∑ x ∈ sites (cube a₀ n) (productBox I), (g x - smean (productBox I) g) ^ 2 ≤
        3 * N ^ 2 * ∑ x ∈ sites (cube a₀ n) (productBox I), ∑ k, edgeGrad g x k ^ 2 := by
    intro I hI
    obtain ⟨lo, hi, hle, hbox, hsub, hs⟩ := box_data hP hI
    have hm := hxQ I hI
    rw [hbox] at hm ⊢
    refine ⟨hsub hm, fun x hx => ?_, fun g => sub_poincare hle hsub (fun i => (hs i).2) g⟩
    exact supDist_le_of_box (fun i => (hs i).2) (mem_sites.1 hx) hm
  have h1 : ∀ i, ∀ I ∈ auxBoxes P, ∑ x,
        (cellResidual (productBox I) (fun y => wt i y + t i y.1 * w' y) (smean (productBox I) (wt i)) x -
          t i (xQ I) * cellResidual (productBox I) (v + w') (smean (productBox I) v) x) ^ 2 ≤
      6 * N ^ 2 * (∑ x ∈ sites (cube a₀ n) (productBox I), ∑ k, edgeGrad (wt i - t i (xQ I) • v) x k ^ 2) +
        ∑ x ∈ sites (cube a₀ n) (productBox I), 2 * ((t i x.1 - t i (xQ I)) ^ 2 * w' x ^ 2) := by
    intro i I hI
    set c := t i (xQ I) with hc
    set g := wt i - c • v with hg
    have hmean : smean (productBox I) g = smean (productBox I) (wt i) - c * smean (productBox I) v := by
      unfold smean
      simp only [hg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
      ring
    have e : ∑ x, (cellResidual (productBox I) (fun y => wt i y + t i y.1 * w' y) (smean (productBox I) (wt i)) x -
          c * cellResidual (productBox I) (v + w') (smean (productBox I) v) x) ^ 2 =
        ∑ x ∈ sites (cube a₀ n) (productBox I), ((g x - smean (productBox I) g) + (t i x.1 - c) * w' x) ^ 2 := by
      rw [sites, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold cellResidual
      split_ifs
      · rw [hmean]
        simp only [hg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
        ring
      · ring
    rw [e]
    have h2 : ∑ x ∈ sites (cube a₀ n) (productBox I), ((g x - smean (productBox I) g) + (t i x.1 - c) * w' x) ^ 2 ≤
        2 * (∑ x ∈ sites (cube a₀ n) (productBox I), (g x - smean (productBox I) g) ^ 2) +
          ∑ x ∈ sites (cube a₀ n) (productBox I), 2 * ((t i x.1 - c) ^ 2 * w' x ^ 2) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      nlinarith [sq_nonneg (g x - smean (productBox I) g - (t i x.1 - c) * w' x)]
    have h3 := (hgeo I hI).2.2 g
    linarith
  have hG := h.sum_grad_le (auxBoxes P) productBox xQ N 1 zero_le_one (fun I hI => (hgeo I hI).1)
    (fun I hI => (hgeo I hI).2.1) (fun F hF => by
      rw [one_mul]
      exact sum_boxes_le (auxBoxes P) id (fun I hI => hI) (Set.injOn_id _) F hF)
  have hW : ∑ I ∈ auxBoxes P, ∑ i, ∑ x ∈ sites (cube a₀ n) (productBox I),
      2 * ((t i x.1 - t i (xQ I)) ^ 2 * w' x ^ 2) ≤ 2 * (M * N ^ 2) * ∑ x, w' x ^ 2 := by
    have h4 : ∀ I ∈ auxBoxes P, ∑ i, ∑ x ∈ sites (cube a₀ n) (productBox I),
        2 * ((t i x.1 - t i (xQ I)) ^ 2 * w' x ^ 2) ≤
          ∑ x ∈ sites (cube a₀ n) (productBox I), 2 * (M * N ^ 2) * w' x ^ 2 := by
      intro I hI
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [← mul_sum, ← sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (h.mult_le x.2 (hgeo I hI).1 ((hgeo I hI).2.1 x hx)) (sq_nonneg _)) zero_le_two
    refine (sum_le_sum h4).trans ?_
    rw [mul_sum]
    exact sum_boxes_le (auxBoxes P) id (fun I hI => hI) (Set.injOn_id _) _ fun x =>
      mul_nonneg (by positivity) (sq_nonneg _)
  rw [sum_comm]
  refine (sum_le_sum fun I hI => sum_le_sum fun i (_ : i ∈ univ) => h1 i I hI).trans ?_
  simp only [sum_add_distrib, ← mul_sum (a := 6 * N ^ 2)]
  have h5 := mul_le_mul_of_nonneg_left hG (show 0 ≤ 6 * N ^ 2 by positivity)
  nlinarith [h5, hW]

end QD.Lib.AltSlopes
