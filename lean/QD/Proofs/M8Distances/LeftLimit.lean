module

public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.BlockDecay
public import QD.Lib.UpperUniqueHermitian
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import QD.Lib.M8GoodSet.Cap

/-!
# Lemma 13.8, the left-limit step: left limits of the upper solutions (§13.2)

At an upper parameter `z` (`Im z > 0`) the upper solutions along a convergent family of Hermitian inputs converge to the upper
solution of the limit input, and so do their resolvents. This is the uniqueness-plus-compactness argument of the plan: the trace
fields are bounded by `‖G‖ ≤ (Im z)⁻¹`; along a subsequence they and the resolvents converge; the limit of
`shiftedArg · G = 1` makes the limit argument invertible, so the limit solves the shifted equation
(`QD.Lib.BranchRegularity.solvesShifted_of_tendsto`); it is an upper solution, hence the unique one
(`QD.Lib.UpperUniqueHermitian.upperSolution_unique`). No input is used (`QD.Stability.Stmt` is not needed at `Im z > 0`).

* `QD.Lib.M8GoodSet.norm_shifted_le_inv_im`, `norm_trace_le`: `‖G‖ ≤ (Im z)⁻¹` and `‖g‖ ≤ (Im z)⁻¹` for an upper solution.
* `isUnit_of_tendsto`: a limit of matrices with convergent right inverses is invertible.
* `exists_upper_limit`: a subsequence converges to an upper solution at the limit.
* `tendsto_upper`: the whole sequence converges to the upper solution at the limit, and so do the resolvents.
* `tendsto_upper_left`: the same as `u ↑ t`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖g‖ ≤ (Im z)⁻¹` for an upper solution with a Hermitian input at a time `s ≤ 1`. -/
lemma norm_trace_le (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs1 : s ≤ 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H (walkMatrix c Λ) s z g) : ‖g‖ ≤ z.im⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hg.1.le)).2 fun x => ?_
  rw [hg.2.1.2 x]
  refine (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans ?_
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
  exact (QD.Lib.norm_block_le _ x x).trans (QD.Lib.M8GoodSet.norm_shifted_le_inv_im hc hdeg hH hs1 hg)

/-- A limit of matrices with convergent right inverses is invertible. -/
lemma isUnit_of_tendsto {n : Type*} [Fintype n] [DecidableEq n] {An Bn : ℕ → Matrix n n ℂ} {A B : Matrix n n ℂ}
    (hA : Tendsto An atTop (𝓝 A)) (hB : Tendsto Bn atTop (𝓝 B)) (h : ∀ k, An k * Bn k = 1) : IsUnit A := by
  have hAB : A * B = 1 := tendsto_nhds_unique (hA.mul hB) (by simp only [h]; exact tendsto_const_nhds)
  exact (Matrix.isUnit_iff_isUnit_det A).2 (Matrix.isUnit_det_of_right_inverse hAB)

variable (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
  {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {un : ℕ → ℝ} {t : ℝ}
  {z : ℂ} {gn : ℕ → Λ → ℂ}

include hM hc hdeg in
/-- A subsequence of the upper solutions converges to an upper solution at the limit. -/
lemma exists_upper_limit (hH : Tendsto Hn atTop (𝓝 H)) (hu : Tendsto un atTop (𝓝 t)) (hz : 0 < z.im)
    (hev : ∀ᶠ k in atTop, (Hn k).IsHermitian ∧ un k ≤ 1 ∧ IsUpperSolution (Hn k) (walkMatrix c Λ) (un k) z (gn k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Λ → ℂ, IsUpperSolution H (walkMatrix c Λ) t z g ∧
      Tendsto (fun k => gn (φ k)) atTop (𝓝 g) := by
  set S := walkMatrix c Λ
  set Gn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun k => shiftedResolvent (Hn k) S (un k) z (gn k)
  have hbd : Filter.Frequently (fun k => (gn k, Gn k) ∈
      Metric.closedBall (0 : (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ) z.im⁻¹) atTop := by
    refine hev.frequently.mono fun k hk => ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨norm_trace_le hM hc hdeg hk.1 hk.2.1 hk.2.2, QD.Lib.M8GoodSet.norm_shifted_le_inv_im hc hdeg hk.1 hk.2.1 hk.2.2⟩
  obtain ⟨⟨g, B⟩, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hbd
  have hg : Tendsto (fun k => gn (φ k)) atTop (𝓝 g) := (continuous_fst.tendsto _).comp hlim
  have hB : Tendsto (fun k => Gn (φ k)) atTop (𝓝 B) := (continuous_snd.tendsto _).comp hlim
  have hHφ := hH.comp hφ.tendsto_atTop
  have huφ := hu.comp hφ.tendsto_atTop
  have hevφ := hφ.tendsto_atTop.eventually hev
  have hA : Tendsto (fun k => shiftedArg (Hn (φ k)) S (un (φ k)) z (gn (φ k))) atTop (𝓝 (shiftedArg H S t z g)) :=
    ((QD.Lib.BranchRegularity.continuous_shiftedArg S z).tendsto (H, t, g)).comp
      (hHφ.prodMk_nhds (huφ.prodMk_nhds hg))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hevφ
  have hunit : IsUnit (shiftedArg H S t z g) := by
    refine isUnit_of_tendsto ((hA.comp (tendsto_add_atTop_nat K))) ((hB.comp (tendsto_add_atTop_nat K))) fun k => ?_
    have hk := hK (k + K) (Nat.le_add_left K k)
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hk.2.2.2.1.1)
  have hsol := QD.Lib.BranchRegularity.solvesShifted_of_tendsto (S := S) (z := z)
    (hHφ.comp (tendsto_add_atTop_nat K)) (huφ.comp (tendsto_add_atTop_nat K)) (hg.comp (tendsto_add_atTop_nat K))
    (fun k => (hK (k + K) (Nat.le_add_left K k)).2.2.2.1) hunit
  refine ⟨φ, hφ, g, ⟨hz, hsol.1, fun x => ?_⟩, hg⟩
  have him : Tendsto (fun k => (gn (φ k) x).im) atTop (𝓝 (g x).im) :=
    (Complex.continuous_im.tendsto _).comp (((continuous_apply x).tendsto g).comp hg)
  exact ge_of_tendsto him (hevφ.mono fun k hk => hk.2.2.2.2 x)

include hM hc hdeg in
/-- The upper solutions converge to the upper solution `g` at the limit, and their resolvents to its resolvent. -/
lemma tendsto_upper (hH : Tendsto Hn atTop (𝓝 H)) (hu : Tendsto un atTop (𝓝 t)) (hz : 0 < z.im)
    (hev : ∀ᶠ k in atTop, (Hn k).IsHermitian ∧ un k ≤ 1 ∧ IsUpperSolution (Hn k) (walkMatrix c Λ) (un k) z (gn k))
    (hHh : H.IsHermitian) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix c Λ) t z g) :
    Tendsto gn atTop (𝓝 g) ∧
      Tendsto (fun k => shiftedResolvent (Hn k) (walkMatrix c Λ) (un k) z (gn k)) atTop
        (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z g)) := by
  have hgn : Tendsto gn atTop (𝓝 g) := by
    refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
    have hevψ : ∀ᶠ k in atTop, (Hn (ψ k)).IsHermitian ∧ un (ψ k) ≤ 1 ∧
        IsUpperSolution (Hn (ψ k)) (walkMatrix c Λ) (un (ψ k)) z (gn (ψ k)) := hψ.eventually hev
    obtain ⟨φ, hφ, g', hg', hlim⟩ := exists_upper_limit (Hn := fun k => Hn (ψ k)) (un := fun k => un (ψ k))
      (gn := fun k => gn (ψ k)) hM hc hdeg (hH.comp hψ) (hu.comp hψ) hz hevψ
    have e : g' = g := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hHh hc hdeg ht0 ht1 hg' hg
    rw [e] at hlim
    exact ⟨φ, hlim⟩
  refine ⟨hgn, ?_⟩
  have hq : Tendsto (fun k => (Hn k, un k, gn k)) atTop (𝓝 (H, t, g)) := hH.prodMk_nhds (hu.prodMk_nhds hgn)
  have hc' := QD.Lib.BranchRegularity.continuousAt_shiftedResolvent (S := walkMatrix c Λ) (z := z)
    (q := (H, t, g)) hg.2.1.1
  have h := hc'.tendsto.comp hq
  exact h

include hM hc hdeg in
/-- **Left limits.** As `u ↑ t`, upper solutions of Hermitian inputs `H_u → H` converge to the upper solution of `H` at `t`,
and so do their resolvents. -/
lemma tendsto_upper_left {Hf : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gf : ℝ → Λ → ℂ}
    (hH : Tendsto Hf (𝓝[<] t) (𝓝 H)) (hz : 0 < z.im)
    (hev : ∀ᶠ u in 𝓝[<] t, (Hf u).IsHermitian ∧ IsUpperSolution (Hf u) (walkMatrix c Λ) u z (gf u))
    (hHh : H.IsHermitian) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix c Λ) t z g) :
    Tendsto gf (𝓝[<] t) (𝓝 g) ∧
      Tendsto (fun u => shiftedResolvent (Hf u) (walkMatrix c Λ) u z (gf u)) (𝓝[<] t)
        (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z g)) := by
  have hev' : ∀ᶠ u in 𝓝[<] t, (Hf u).IsHermitian ∧ u ≤ 1 ∧ IsUpperSolution (Hf u) (walkMatrix c Λ) u z (gf u) :=
    (hev.and self_mem_nhdsWithin).mono fun u hu => ⟨hu.1.1, (le_of_lt hu.2).trans ht1, hu.1.2⟩
  have hseq : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝[<] t) →
      Tendsto (fun k => gf (x k)) atTop (𝓝 g) ∧
        Tendsto (fun k => shiftedResolvent (Hf (x k)) (walkMatrix c Λ) (x k) z (gf (x k))) atTop
          (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z g)) := fun x hx =>
    tendsto_upper (Hn := fun k => Hf (x k)) (un := x) (gn := fun k => gf (x k)) hM hc hdeg (hH.comp hx)
      (tendsto_nhds_of_tendsto_nhdsWithin hx) hz (hx.eventually hev') hHh ht0 ht1 hg
  exact ⟨tendsto_iff_seq_tendsto.2 fun x hx => (hseq x hx).1, tendsto_iff_seq_tendsto.2 fun x hx => (hseq x hx).2⟩

end QD.M8Distances
