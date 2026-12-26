module

public import QD.Lib.BulkHalf
public import QD.Lib.Walk
public import QD.Lib.ResidualBox.Frame
public import QD.Lib.WalkKernelSame
public import QD.Defs.M8.Setup

/-!
# `QD.Lib.M8GoodSet`: the bulk bound `‖𝓘‖ ≤ 2` (proof of Lemma 13.7)

The paper: "the spectrum of `S` lies in `[0,1]` by (C3). On the compact bulk interval `msc(z_j)⁻²` stays a positive
distance from `[0,1]`, since `Im msc` is bounded below. Thus `‖K_s⁺⁺‖ ≤ C` and `‖τX⁺⁺S‖ ≤ μ + Cτ ≤ 1/2`."

* `norm_traceSolve_le_two`: `‖𝓘‖ ≤ 2` from `‖τX⁺⁺S‖ ≤ 1/2` (Neumann series).
* `walk_facts`: the walk matrix has entries in `[0, 1]` and `‖S‖ ≤ 1`.
* `norm_traceSolve_le_two_bulk`: `‖traceSolve (walkMatrix c Λ) t G‖ ≤ 2` on the bulk (`|Re z| ≤ A < 2`, `0 < Im z ≤ 1`,
  `1024/(4 - A²) ≤ ℓ_in`, `s₀ ≤ t ≤ 1`) from `dist_τ(X⁺⁺, K⁺⁺) ≤ μ ≤ 1/4`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M8GoodSet

open QD.Lib.BulkHalf

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖𝓘‖ ≤ 2` from `‖τ X⁺⁺ S‖ ≤ 1/2` (Neumann series). -/
lemma norm_traceSolve_le_two {S : Matrix Λ Λ ℝ} {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ‖((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)‖ ≤ 1 / 2) : ‖traceSolve S s G‖ ≤ 2 := by
  have h1 := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) h (by norm_num)).2
  rw [one_smul, norm_one] at h1
  unfold traceSolve
  exact h1.trans (by norm_num)

/-- The walk-matrix part of the data. -/
lemma walk_facts (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    (∀ x y, 0 ≤ walkMatrix c Λ x y) ∧ (∀ x y, walkMatrix c Λ x y ≤ 1) ∧ ‖cplx (walkMatrix c Λ)‖ ≤ 1 := by
  have h0 := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hc hdeg
  refine ⟨h0, QD.Lib.ResidualBox.le_one_of_row _ h0 QD.Lib.Walk.walkMatrix_row_sum, ?_⟩
  exact QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ QD.Lib.Walk.walkMatrix_symm h0
    QD.Lib.Walk.walkMatrix_row_sum

/-- **The bulk bound** `‖𝓘‖ = ‖(1 - τX⁺⁺S)⁻¹‖ ≤ 2` (proof of Lemma 13.7): `‖τX⁺⁺S‖ ≤ μ + τ‖K⁺⁺‖ ≤ 1/2`, Neumann
series. -/
theorem norm_traceSolve_le_two_bulk {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im)
    (him1 : z.im ≤ 1) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {ℓin t μ : ℝ}
    (hL : 1024 / (4 - A ^ 2) ≤ ℓin) (hs : M8.startTime ℓin ≤ t) (ht1 : t ≤ 1) (hμ : μ ≤ 1 / 4)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hd : distSame (1 - t) z.im (twoRes G G) (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes z)) ≤ μ) :
    ‖traceSolve (walkMatrix c Λ) t G‖ ≤ 2 :=
  norm_traceSolve_le_two (tau_twoRes_le_half (walk_facts c hc hdeg).2.2 (by linarith) him.le hd
    (tau_walkKernel_le hA hre him him1 hc hdeg hL hs ht1) hμ)

end QD.Lib.M8GoodSet
