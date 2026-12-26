module

public import QD.Proofs.PHomresp.Decay
public import QD.Proofs.PHomresp.Geom

/-!
# Proposition 16.3: the supports of the sampled fields

`Ψ̃ = ū χ(·/r)` vanishes beyond `2r`, the tests beyond `K ≤ r`; so the sampled fields `Ψ̃_r`, `∂Ψ̃_r`, `ζΨ̃_r - f_r` and
`(f_2ū)_r` vanish at sites beyond `2r²` (`psiD_ne_zero`, `cutPsi_sample_ne_zero`). Such sites are inner and far from the boundary
of the cube once `2r² + J^{102} + 4 ≤ n/2` (`geom_of_norm`).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight


lemma iteratedFDeriv_eq_zero_of_far {u : EuclideanSpace ℝ (Fin 3) → ℂ} {R : ℝ} (h : ∀ y, R ≤ ‖y‖ → u y = 0) (m : ℕ) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : R < ‖y‖) : iteratedFDeriv ℝ m u y = 0 := by
  have hts : tsupport u ⊆ Metric.closedBall 0 R := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hc
    exact hz (h z (le_of_lt (not_le.1 hc)))
  refine Function.notMem_support.1 fun hs => ?_
  have := hts (support_iteratedFDeriv_subset m hs)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

lemma cutPsi_far {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin 3) → ℂ) : ∀ y : EuclideanSpace ℝ (Fin 3), 2 * r ≤ ‖y‖ → cutPsi r u y = 0 :=
  fun _ hy => cutPsi_eq_zero hr u hy

/-- `∂ᵢΨ̃(x/r) ≠ 0` only within `2r²`. -/
lemma psiD_ne_zero {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin 3) → ℂ) {i : Fin 3} {x : Site} (h : psiD r (cutPsi r u) i x ≠ 0) :
    Site.norm x ≤ 2 * r ^ 2 := by
  by_contra hc
  push Not at hc
  have hy : 2 * r < ‖samplePt r x‖ := by
    rw [norm_samplePt hr, lt_div_iff₀ hr]
    nlinarith
  apply h
  unfold psiD dd
  rw [iteratedFDeriv_eq_zero_of_far (cutPsi_far hr u) 1 hy]
  rfl

lemma cutPsi_sample_ne_zero {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin 3) → ℂ) {x : Site} (h : psiS r (cutPsi r u) x ≠ 0) :
    Site.norm x ≤ 2 * r ^ 2 := by
  by_contra hc
  push Not at hc
  apply h
  refine cutPsi_eq_zero hr u ?_
  rw [norm_samplePt hr, le_div_iff₀ hr]
  nlinarith

lemma test_sample_ne_zero {r K : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IsTestFunctionWithin K f) {x : Site}
    (h : f (samplePt r x) ≠ 0) : Site.norm x ≤ r * K := by
  by_contra hc
  push Not at hc
  apply h
  refine test_eq_zero hf ?_
  rw [norm_samplePt hr, lt_div_iff₀ hr]
  linarith

/-- **The supports.** -/
theorem support_facts {a₀ : Site} {n : ℕ} (hc : IsCubeCenteredNear 0 n (cube a₀ n)) {r J K : ℝ} (hr : 0 < r) (hK : K ≤ r)
    (hJ0 : 0 ≤ J ^ (102 : ℝ)) (hgeo : 2 * r ^ 2 + J ^ (102 : ℝ) + 4 ≤ (n : ℝ) / 2) (u : EuclideanSpace ℝ (Fin 3) → ℂ) {ζ : ℂ} {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsTestFunctionWithin K f) :
    let far : Site → Prop := fun x => x ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)
    (∀ x, Site.norm x ≤ 2 * r ^ 2 → IsInner (cube a₀ n) x ∧ far x) ∧
    (∀ x i, psiD r (cutPsi r u) i x ≠ 0 → far x) ∧
    (∀ x i, psiD r (cutPsi r u) i x ≠ 0 → IsInner (cube a₀ n) x) ∧
    (∀ x ∈ cube a₀ n, ∀ i', x + coordVec i' ∉ cube a₀ n → ∀ i, psiD r (cutPsi r u) i x = 0) ∧
    (∀ x, ζ * psiS r (cutPsi r u) x - f (samplePt r x) ≠ 0 → Site.norm x ≤ 2 * r ^ 2) := by
  intro far
  have hg : ∀ x, Site.norm x ≤ 2 * r ^ 2 → IsInner (cube a₀ n) x ∧ far x := fun x hx => by
    have h := geom_of_norm hc hJ0 (x := x) (by linarith)
    exact ⟨h.1, h.2.1, h.2.2⟩
  refine ⟨hg, fun x i h => (hg x (psiD_ne_zero hr u h)).2, fun x i h => (hg x (psiD_ne_zero hr u h)).1,
    fun x _ i' hx i => ?_, fun x h => ?_⟩
  · by_contra h
    exact hx ((hg x (psiD_ne_zero hr u h)).1.2 i' i').1
  · by_cases h1 : psiS r (cutPsi r u) x = 0
    · rw [h1, mul_zero, zero_sub, neg_ne_zero] at h
      have := test_sample_ne_zero hr hf h
      have hK0 : 0 ≤ K := by
        have := hf.2.2 0 (by norm_num) 0
        exact (norm_nonneg _).trans this
      nlinarith
    · exact cutPsi_sample_ne_zero hr u h1

end QD.PHomresp
