module

public import QD.Lib.HeightLength

/-!
# Proposition 11.5, part (b), Step 4: the deterministic mesh of final times

Source: ("Take a deterministic mesh of final times including the endpoints of the interval, of spacing at
most `(n+M)^{-k}`"). On `[s_a, s_b]` with spacing `δ > 0`: the points `meshPt s_a s_b δ i = min(s_a + iδ, s_b)`,
`i ≤ ⌈(s_b - s_a)/δ⌉`, include `s_b`, and every `s₂ ∈ [s_a, s_b]` has a next mesh point `s' ∈ [s₂, s_b]` with `s' - s₂ ≤ δ`
(`exists_meshPt`).
-/

@[expose] public section

open scoped NNReal

namespace QD.FContinuation

/-- The mesh point of index `i` on `[s_a, s_b]` with spacing `δ`. -/
noncomputable def meshPt (sa sb : ℝ≥0) (δ : ℝ) (i : ℕ) : ℝ≥0 :=
  min (sa + ((i : ℝ) * δ).toNNReal) sb

/-- The number of mesh indices, `⌈(s_b - s_a)/δ⌉ + 1`. -/
noncomputable def meshCount (sa sb : ℝ≥0) (δ : ℝ) : ℕ :=
  ⌈((sb : ℝ) - sa) / δ⌉₊ + 1

/-- **The next mesh point**: every `s₂ ∈ [s_a, s_b]` has a mesh point `s' ∈ [s₂, s_b]` with `s' - s₂ ≤ δ`. -/
lemma exists_meshPt {sa sb s₂ : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (h1 : sa ≤ s₂) (h2 : s₂ ≤ sb) :
    ∃ i < meshCount sa sb δ, s₂ ≤ meshPt sa sb δ i ∧ meshPt sa sb δ i ≤ sb ∧ (meshPt sa sb δ i : ℝ) - s₂ ≤ δ := by
  have r1 : (sa : ℝ) ≤ s₂ := NNReal.coe_le_coe.2 h1
  have r2 : (s₂ : ℝ) ≤ sb := NNReal.coe_le_coe.2 h2
  set i := ⌈((s₂ : ℝ) - sa) / δ⌉₊ with hi
  have hle : ((s₂ : ℝ) - sa) / δ ≤ i := Nat.le_ceil _
  have hlt : (i : ℝ) < ((s₂ : ℝ) - sa) / δ + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hδ.le)
  have e : ((meshPt sa sb δ i : ℝ≥0) : ℝ) = min ((sa : ℝ) + i * δ) sb := by
    rw [meshPt, NNReal.coe_min, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  have hlo : (s₂ : ℝ) - sa ≤ i * δ := by rwa [div_le_iff₀ hδ] at hle
  have hhi : (i : ℝ) * δ < (s₂ : ℝ) - sa + δ := by
    have := mul_lt_mul_of_pos_right hlt hδ
    rwa [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
  refine ⟨i, ?_, ?_, min_le_right _ _, ?_⟩
  · have : i ≤ ⌈((sb : ℝ) - sa) / δ⌉₊ :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    unfold meshCount
    omega
  · rw [← NNReal.coe_le_coe, e]
    exact le_min (by linarith) r2
  · rw [e]
    have := min_le_left ((sa : ℝ) + i * δ) sb
    linarith

end QD.FContinuation
