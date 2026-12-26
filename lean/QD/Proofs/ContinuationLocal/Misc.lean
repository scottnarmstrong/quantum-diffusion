module

public import QD.Lib.Approx
public import QD.Lib.CellAverage
public import QD.Defs.M3.Band
public import QD.Defs.Model.Semicircle
public import QD.Lib.Semicircle
public import QD.Lib.SiteBounds

/-!
# Lemma 11.3: the walk, the cell average and the trace field under the bounds

The facts of `QD.Lib.Approx.WalkOK` for the walk matrix, the range and norm of the cell average `𝒬` (cells of diameter at most
`b_𝒬`), and the size of the trace field and of `v_*` (`|msc| ≤ 1`), used in Step 4 (proof of Lemma 11.3).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx QD.Lib.SiteBounds

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The walk matrix under (C3). -/
theorem walk_facts {cf : Cond} (h : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) :
    WalkOK (walkMatrix cf Λ) ∧ (cplx (walkMatrix cf Λ))ᵀ = cplx (walkMatrix cf Λ) ∧
      (∀ x, ∑ y, walkMatrix cf Λ x y = 1) ∧ ∀ x y, 0 ≤ walkMatrix cf Λ x y := by
  have hnn := QD.Lib.Walk.walkMatrix_nonneg h hdeg (Λ := Λ)
  have hrow := QD.Lib.Walk.walkMatrix_row_sum (cf := cf) (Λ := Λ)
  refine ⟨⟨hnn, fun x y => ?_, (QD.Lib.Walk.walkMatrix_facts h hdeg).choose_spec.2.2.1, fun i j hij => ?_⟩, ?_, hrow,
    hnn⟩
  · rw [← hrow x]
    exact Finset.single_le_sum (fun y _ => hnn x y) (Finset.mem_univ y)
  · have : walkMatrix cf Λ i j ≠ 0 := fun e => hij (by simp [cplx, e])
    exact_mod_cast QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero i j this
  · ext i j
    simp [cplx, QD.Lib.Walk.walkMatrix_symm i j]

/-- The cell average: symmetric, of range `b_𝒬` and of norm at most one. -/
theorem cell_facts (𝒢 : Finpartition Λ) :
    (cellAverage 𝒢)ᵀ = cellAverage 𝒢 ∧ Rng id (M3.gridDiameter 𝒢 : ℝ) (cellAverage 𝒢) ∧ ‖cellAverage 𝒢‖ ≤ 1 := by
  refine ⟨QD.Lib.cellAverage_transpose 𝒢, fun x y hxy => ?_, ?_⟩
  · have hp : 𝒢.part x.1 = 𝒢.part y.1 := by
      by_contra hne
      exact hxy (by simp [cellAverage, hne])
    have hQ : 𝒢.part x.1 ∈ 𝒢.parts := 𝒢.part_mem.2 x.2
    have hx : x.1 ∈ 𝒢.part x.1 := 𝒢.mem_part x.2
    have hy : y.1 ∈ 𝒢.part x.1 := hp ▸ 𝒢.mem_part y.2
    have h1 : supDist x.1 y.1 ≤ M3.gridDiameter 𝒢 := by
      unfold M3.gridDiameter
      refine le_trans ?_ (Finset.le_sup (f := fun Q => Q.sup fun x => Q.sup fun y => supDist x y) hQ)
      refine le_trans ?_ (Finset.le_sup (f := fun z => (𝒢.part x.1).sup fun y => supDist z y) hx)
      exact Finset.le_sup (f := fun y => supDist x.1 y) hy
    exact_mod_cast h1
  · rw [QD.Lib.cellAverage_eq_cplx]
    refine QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ (fun x y => ?_) (QD.Lib.realAverage_nonneg 𝒢)
      (QD.Lib.realAverage_row_sum 𝒢)
    unfold QD.Lib.realAverage
    by_cases h : 𝒢.part x.1 = 𝒢.part y.1
    · simp [h]
    · simp [h, Ne.symm h]

/-- The size of `v - v_*`. -/
lemma norm_traceGap_sub_le (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (vs : ℂ) (x : Λ) :
    ‖traceGap (siteTraces G₁) (siteTraces G₂) x - vs‖ ≤ ‖G₁‖ + ‖G₂‖ + ‖vs‖ := by
  unfold traceGap siteTraces
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  have := (norm_sub_le (siteTrace G₁ x) (siteTrace G₂ x)).trans
    (add_le_add (norm_siteTrace_le G₁ x) (norm_siteTrace_le G₂ x))
  have h0 : 0 ≤ ‖siteTrace G₁ x - siteTrace G₂ x‖ := norm_nonneg _
  linarith

/-- `|msc(E + i0)| ≤ 1` on `[-2, 2]`. -/
lemma norm_mscBoundary_le {E : ℝ} (hE : E ^ 2 ≤ 4) : ‖mscBoundary E‖ ≤ 1 := by
  have h4 : 0 ≤ 4 - E ^ 2 := by linarith
  have hs := Real.sq_sqrt h4
  rw [← Real.sqrt_one, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [mscBoundary, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im,
    Complex.mul_im]
  nlinarith

/-- `|msc(z)| ≤ 1` for `Re z ∈ [-2, 2]`. -/
lemma norm_msc_le {z : ℂ} (h1 : -2 ≤ z.re) (h2 : z.re ≤ 2) :
    ‖(if 0 < z.im then scStieltjes z else mscBoundary z.re)‖ ≤ 1 := by
  split_ifs with h
  · exact (QD.Lib.Semicircle.scStieltjes_equation h).2.le
  · have h4 := sq_le_sq' h1 h2
    exact norm_mscBoundary_le (by linarith)

end QD.ContinuationLocal
