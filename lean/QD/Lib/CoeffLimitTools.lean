module

public import QD.Lib.ParamsExist
public import QD.Defs.Model.Semicircle
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Library: tools for the limits of the coefficients

* Admissible structural parameters exist at every large ratio `B` (statements with an `∀ᶠ B` read inputs that carry the prefix
  of Theorem 3.3).
* A Hölder bound with any positive exponent gives one with an exponent in `(0, 1]` on a bounded set.
* A limit of symmetric matrices is symmetric; the operator norm of a matrix is continuous.
-/

@[expose] public section

open Filter Topology

namespace QD.Lib.CoeffLimitTools

/-- **Admissible structural parameters exist at every large ratio `B`**, below any caps on `ν₀` and `γ₂` and above any
thresholds `Cemp₀`, `qStar₀`, `m₀`, with integer orders. -/
lemma eventually_exists_admissible (ν₀max γ₂max : ℝ) (hν : 0 < ν₀max) (hγ : 0 < γ₂max) (Cemp₀ : ℝ → ℝ → ℝ → ℝ)
    (qStar₀ m₀ : ℝ → ℝ) :
    ∀ᶠ B : ℝ in atTop, ∃ p : M9.Params, p.B = B ∧ p.Admissible ∧ (∃ k : ℕ, p.qStar = k) ∧ (∃ k : ℕ, p.m = k) ∧
      (∃ k : ℕ, p.q₀ = k) ∧ (∃ k : ℕ, p.qMid = k) ∧ p.ν₀ ≤ ν₀max ∧ p.γ₂ ≤ γ₂max ∧
      ∃ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp ∧ qStar₀ Cemp ≤ p.qStar ∧ p.qStar ≤ p.m ∧ m₀ p.qStar ≤ p.m := by
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, hC⟩ :=
    QD.Lib.ParamsExist.exists_admissible ν₀max γ₂max hν hγ Cemp₀ qStar₀ m₀
  filter_upwards [eventually_ge_atTop p.B] with B hB
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -, -⟩ := hp
  have hb₃ : 0 < 1000 * p.b₃ := by linarith only [a4]
  have hB0 : 0 < B := by
    have := hb₃.trans_le ((le_max_left _ _).trans (le_max_right (300 * 10 ^ 9 * p.b₁ * p.b₃)
      (max (1000 * p.b₃) (max (1000 * p.b₅) (100 * (p.Bs + 100) * (p.qMid + 100) / p.γ)))))
    linarith only [this, a13, hB]
  have hmin : 0 < min p.γ₂ (min (1 / (10 * B)) 0.1) :=
    lt_min a12 (lt_min (by positivity) (by norm_num))
  have hm : 0 < min ((1 / 10) * min p.γ₂ (min (1 / (10 * B)) 0.1) / 100) (10 ^ (-6 : ℤ) / 201) :=
    lt_min (by positivity) (by positivity)
  refine ⟨{ p with B := B, γ₄ := min ((1 / 10) * min p.γ₂ (min (1 / (10 * B)) 0.1) / 100) (10 ^ (-6 : ℤ) / 201) / 2 },
    rfl, ?_, h1, h2, h3, h4, h5, h6, hC⟩
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13.trans_le hB, half_pos hm, ?_⟩
  exact half_lt_self hm

/-- `x^α ≤ L^α x^{min α 1}` for `0 ≤ x ≤ L`, `L ≥ 1`, `α > 0`. -/
lemma rpow_le_rpow_min_one {x L α : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) (hL : 1 ≤ L) (hα : 0 < α) :
    x ^ α ≤ L ^ α * x ^ (min α 1) := by
  rcases le_total α 1 with h | h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hx α) (Real.one_le_rpow hL hα.le)
  · rw [min_eq_right h, Real.rpow_one]
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hα.ne', mul_zero]
    · have e : x ^ α = x ^ (α - 1) * x := by
        rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne']
      have h1 : x ^ (α - 1) ≤ L ^ (α - 1) := Real.rpow_le_rpow hx hxL (by linarith only [h])
      have h2 : L ^ (α - 1) ≤ L ^ α := Real.rpow_le_rpow_of_exponent_le hL (by linarith only)
      rw [e]
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hx

/-- **A Hölder bound with a positive exponent gives one with an exponent in `(0, 1]`** on a set of diameter at most `L ≥ 1`. -/
lemma holder_exponent_le_one {I : Set ℝ} {L : ℝ} (hL : 1 ≤ L) (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ L) {α K : ℝ}
    (hα : 0 < α) {F : ℝ → ℝ → ℝ} (hF : ∀ s ∈ I, ∀ t ∈ I, F s t ≤ K * |s - t| ^ α) :
    ∃ C β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ s ∈ I, ∀ t ∈ I, F s t ≤ C * |s - t| ^ β := by
  refine ⟨max K 0 * L ^ α, min α 1, lt_min hα one_pos, min_le_right _ _, fun s hs t ht => ?_⟩
  have h0 : 0 ≤ |s - t| ^ α := Real.rpow_nonneg (abs_nonneg _) α
  calc F s t ≤ K * |s - t| ^ α := hF s hs t ht
    _ ≤ max K 0 * |s - t| ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max K 0 * (L ^ α * |s - t| ^ (min α 1)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_min_one (abs_nonneg _) (hI s hs t ht) hL hα) (le_max_right _ _)
    _ = max K 0 * L ^ α * |s - t| ^ (min α 1) := by rw [mul_assoc]

/-- **A limit of symmetric matrices is symmetric.** -/
lemma isSymm_of_tendsto {ι α n : Type*} [TopologicalSpace α] [T2Space α] {l : Filter ι} [l.NeBot]
    {A : ι → Matrix n n α} {a : Matrix n n α} (hA : Tendsto A l (𝓝 a)) (h : ∀ i, (A i).IsSymm) : a.IsSymm := by
  have ht : Tendsto (fun i => (A i).transpose) l (𝓝 a.transpose) :=
    (continuous_id.matrix_transpose.tendsto a).comp hA
  have e : (fun i => (A i).transpose) = A := funext h
  rw [e] at ht
  exact tendsto_nhds_unique ht hA

/-- **The operator norm of a square matrix is continuous.** -/
lemma continuous_matOpNorm' {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    Continuous fun A : Matrix n n 𝕜 => matOpNorm A :=
  continuous_norm.comp (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := n)).toAlgEquiv.toLinearMap)

end QD.Lib.CoeffLimitTools
