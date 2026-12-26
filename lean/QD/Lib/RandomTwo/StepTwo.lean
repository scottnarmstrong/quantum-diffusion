module

public import QD.Lib.LatticeSelfAdjoint

/-!
# Step 2 of clause (ii): from finitely supported vectors to the range of `1_I(H)`

proof of Theorem 1: "Both terms in (4.4) are quadratic forms in `F_0(H)u` of operators of
norm at most one, so replacing `ψ_k` by `ψ` changes each by at most `(1 + ‖ψ_k‖)‖ψ - ψ_k‖`, uniformly in the other variables."
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace QD.Lib.RandomTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `|⟪x, K x⟫ - ⟪y, K y⟫| ≤ ‖x - y‖ (‖x‖ + ‖y‖)` for `‖K‖ ≤ 1`. -/
theorem norm_inner_sub_inner_le {K : E →L[ℂ] E} (hK : ‖K‖ ≤ 1) (x y : E) :
    ‖⟪x, K x⟫_ℂ - ⟪y, K y⟫_ℂ‖ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : ⟪x, K x⟫_ℂ - ⟪y, K y⟫_ℂ = ⟪x - y, K x⟫_ℂ + ⟪y, K (x - y)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hKv : ∀ v, ‖K v‖ ≤ ‖v‖ := fun v => (K.le_opNorm v).trans (by nlinarith [norm_nonneg v])
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) (x - y) (K x)).trans
    (mul_le_mul_of_nonneg_left (hKv x) (norm_nonneg _))
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) y (K (x - y))).trans
    (mul_le_mul_of_nonneg_left (hKv (x - y)) (norm_nonneg _))
  nlinarith [norm_nonneg y, norm_nonneg (x - y)]

/-- **Step 2** (proof of Theorem 1), abstractly: if `⟪U v, K (U v)⟫ - ⟪v, W v⟫ → 0` for `v = P u`, `u` in a dense set, with
`U, K, W, P`
of norm at most one, then also for every `ψ = P ψ`. -/
theorem tendsto_of_dense {ι : Type*} {l : Filter ι} {S : Set E} (hS : Dense S) {P : E →L[ℂ] E} (hP : ‖P‖ ≤ 1)
    {U K W : ι → E →L[ℂ] E} (hU : ∀ k, ‖U k‖ ≤ 1) (hK : ∀ k, ‖K k‖ ≤ 1) (hW : ∀ k, ‖W k‖ ≤ 1)
    (h : ∀ u ∈ S, Tendsto (fun k => ⟪U k (P u), K k (U k (P u))⟫_ℂ - ⟪P u, W k (P u)⟫_ℂ) l (𝓝 0))
    {ψ : E} (hψ : P ψ = ψ) :
    Tendsto (fun k => ⟪U k ψ, K k (U k ψ)⟫_ℂ - ⟪ψ, W k ψ⟫_ℂ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min 1 (ε / (4 * (2 * ‖ψ‖ + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨u, hu, hd⟩ := hS.exists_dist_lt ψ hδ
  have hPv : ‖P u - ψ‖ ≤ δ := by
    rw [← hψ, ← map_sub]
    refine (P.le_opNorm _).trans ?_
    rw [dist_eq_norm, norm_sub_rev] at hd
    nlinarith [norm_nonneg (u - ψ), norm_nonneg P]
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (4 * (2 * ‖ψ‖ + 1)) ≤ ε := by
    have := min_le_right 1 (ε / (4 * (2 * ‖ψ‖ + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  set v := P u
  have hv : ‖v‖ ≤ ‖ψ‖ + 1 := by
    have := norm_le_insert' v ψ
    linarith
  have hlim := Metric.tendsto_nhds.1 (h u hu) (ε / 2) (by positivity)
  filter_upwards [hlim] with k hk
  rw [dist_zero_right] at hk ⊢
  have hUv : ‖U k v - U k ψ‖ ≤ δ := by
    rw [← map_sub]
    exact ((U k).le_opNorm _).trans (by nlinarith [norm_nonneg (v - ψ), hU k, norm_nonneg (U k)])
  have hUn : ∀ w, ‖U k w‖ ≤ ‖w‖ := fun w => ((U k).le_opNorm w).trans (by nlinarith [norm_nonneg w, hU k])
  have d1 := norm_inner_sub_inner_le (hK k) (U k v) (U k ψ)
  have d2 := norm_inner_sub_inner_le (hW k) v ψ
  have hsum1 : ‖U k v‖ + ‖U k ψ‖ ≤ 2 * ‖ψ‖ + 1 := by linarith [hUn v, hUn ψ]
  have e : ⟪U k ψ, K k (U k ψ)⟫_ℂ - ⟪ψ, W k ψ⟫_ℂ = (⟪U k v, K k (U k v)⟫_ℂ - ⟪v, W k v⟫_ℂ) -
      (⟪U k v, K k (U k v)⟫_ℂ - ⟪U k ψ, K k (U k ψ)⟫_ℂ) + (⟪v, W k v⟫_ℂ - ⟪ψ, W k ψ⟫_ℂ) := by ring
  rw [e]
  have t1 := norm_add_le ((⟪U k v, K k (U k v)⟫_ℂ - ⟪v, W k v⟫_ℂ) -
      (⟪U k v, K k (U k v)⟫_ℂ - ⟪U k ψ, K k (U k ψ)⟫_ℂ)) (⟪v, W k v⟫_ℂ - ⟪ψ, W k ψ⟫_ℂ)
  have t2 := norm_sub_le (⟪U k v, K k (U k v)⟫_ℂ - ⟪v, W k v⟫_ℂ)
      (⟪U k v, K k (U k v)⟫_ℂ - ⟪U k ψ, K k (U k ψ)⟫_ℂ)
  have b1 : ‖U k v - U k ψ‖ * (‖U k v‖ + ‖U k ψ‖) ≤ δ * (2 * ‖ψ‖ + 1) :=
    mul_le_mul hUv hsum1 (by positivity) hδ.le
  have b2 : ‖v - ψ‖ * (‖v‖ + ‖ψ‖) ≤ δ * (2 * ‖ψ‖ + 1) :=
    mul_le_mul hPv (by linarith) (by positivity) hδ.le
  nlinarith

end QD.Lib.RandomTwo
