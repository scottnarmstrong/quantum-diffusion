module

public import QD.Proofs.M8Distances.PartBound
public import QD.Proofs.M8Distances.SegBand
public import QD.Lib.HeightLength

/-!
# Lemma 13.8: the inputs of `relNorm_circ_correction_le` at a correction (proof of Lemma 13.8)

* `correction_groups`: the groups of the correction parts (`insertion_groups` with `d = ⌈R⌉₊`): sites `o i`, enlargements
  `U i` with sides `≤ C₁h̃ + 2d`, overlap `⌊(2(C₁h̃ + d) + 1)³/(c₁h̃)³⌋₊`, parts supported within `b' ≥ C₁h̃` of `o i`, balls of
  radius `R` around `o i` inside `U i`.
* `mul_le_of_le_heightSq`: `‖Z‖ ≤ Bh²` (`h = (τ + η)^{-1/2}`) gives `τ‖Z‖ ≤ (τ + η)‖Z‖ ≤ B` (the (13.18) clauses).
* `hasBlockSumBandApprox_mono`: band approximations persist under a larger range and a larger error.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The groups of the correction parts.** -/
lemma correction_groups {c₁ C₁ hT : ℝ} (hc : 0 < c₁ * hT) {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)}
    {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ} (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) (ℓin : ℝ)
    (qmax : ℕ) (γ : ℕ → ℝ) (Ψhat Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {b' : ℝ} (hb' : C₁ * hT ≤ b') (R : ℝ) :
    ∃ (o : Fin N → Λ) (U : Fin N → Finset (Fin 3 → ℤ)),
      (∀ i, (o i).1 ∈ U i) ∧ (∀ i, IsBoxWithSidesAtMost (C₁ * hT + 2 * (⌈R⌉₊ : ℕ)) (U i)) ∧
      HasOverlapAtMost ⌊(2 * (C₁ * hT + (⌈R⌉₊ : ℕ)) + 1) ^ 3 / (c₁ * hT) ^ 3⌋₊ U ∧
      (∀ i x y, block (corrPart ℓin qmax γ Ψhat B assign xQ Y' i) x y ≠ 0 →
        (supDist x.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ b' ∧
          (supDist y.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ b') ∧
      (∀ i (x : Λ), (supDist x.1 (Root.site (Sum.inl (o i) : Root Λ)).1 : ℝ) ≤ R → x.1 ∈ U i) := by
  obtain ⟨o, U, hU, hbox, hm, hlay, hball⟩ := insertion_groups hc hB ⌈R⌉₊
  refine ⟨o, U, hU, hbox, hm, fun i x y h => corrPart_root_support (fun i w hw => (hlay i w hw).trans hb') i x y h,
    fun i x hx => hball i x (hx.trans (Nat.le_ceil R))⟩

/-- **`‖Z‖ ≤ Bh²` gives `τ‖Z‖ ≤ (τ + η)‖Z‖ ≤ B`** for `h = (τ + η)^{-1/2}`. -/
lemma mul_le_of_le_heightSq {τ η r B : ℝ} (hη : 0 ≤ η) (htot : 0 < τ + η) (hr : 0 ≤ r)
    (h : r ≤ B * heightLength τ η ^ 2) : τ * r ≤ B ∧ (τ + η) * r ≤ B := by
  rw [QD.Lib.HeightLength.heightLength_sq htot] at h
  have h2 : (τ + η) * r ≤ B := by
    have := mul_le_mul_of_nonneg_left h htot.le
    rwa [mul_comm B, ← mul_assoc, mul_inv_cancel₀ htot.ne', one_mul] at this
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hr) h2, h2⟩

/-- **Band approximations persist** under a larger range and a larger error. -/
lemma hasBlockSumBandApprox_mono {b b' ε ε' : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : M3.HasBlockSumBandApprox b ε Z) (hb : b ≤ b') (hε : ε ≤ ε') : M3.HasBlockSumBandApprox b' ε' Z := by
  obtain ⟨Z', hr, h1, h2⟩ := h
  exact ⟨Z', fun x y hxy => hr x y (hb.trans_lt hxy), fun x => (h1 x).trans hε, fun y => (h2 y).trans hε⟩

end QD.M8Distances
