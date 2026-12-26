module

public import QD.Proofs.M8Distances.BlockChain
public import QD.Lib.M8DistShared

/-!
# Lemma 13.8, the strict-bounds step: the interleaved chain of a reached time (proof of Lemma 13.8)

At a reached time `t` with correction times `c₀ = s₀ < … < c_{n-1} ≤ t` (`exists_corrEnum`) the chain is
`c₀⁻, c₀⁺, c₁⁻, c₁⁺, …, c_{n-1}⁻, c_{n-1}⁺, t`: `chainPt n Am Ap At` puts the left values `Am i` at the even places `2i`, the right
values `Ap i` at the odd places `2i + 1`, and `At` at `2n`. Its pieces are the jumps `Ap i - Am i` (place `2i`) and the intervals
`Am (i + 1) - Ap i` (place `2i + 1`, `i + 1 < n`), the last one `At - Ap (n - 1)`.

`norm_block_interleave_lt`: jumps `≤ ε < δ/(2K)`, intervals `≤ δ/(2K)` and `1 ≤ n ≤ K` give blocks of `At - Am 0` strictly below
`δ` (the strict block bound at `t⁺`, `δ = ℓ_in^{-0.02}`, `K = K_corr`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

section Pts

variable {α : Type*} {n : ℕ} {Am Ap : ℕ → α} {At : α}

/-- The interleaved chain: `Am i` at `2i`, `Ap i` at `2i + 1`, `At` at `2n`. -/
def chainPt (n : ℕ) (Am Ap : ℕ → α) (At : α) (k : ℕ) : α :=
  if k = 2 * n then At else if k % 2 = 0 then Am (k / 2) else Ap (k / 2)

lemma chainPt_even {i : ℕ} (hi : i < n) : chainPt n Am Ap At (2 * i) = Am i := by
  have h1 : ¬ 2 * i = 2 * n := by omega
  have h2 : 2 * i % 2 = 0 := by omega
  simp only [chainPt, h1, h2, ↓reduceIte, Nat.mul_div_cancel_left i two_pos]

lemma chainPt_odd (i : ℕ) : chainPt n Am Ap At (2 * i + 1) = Ap i := by
  have h1 : ¬ 2 * i + 1 = 2 * n := by omega
  have h2 : ¬ (2 * i + 1) % 2 = 0 := by omega
  have h3 : (2 * i + 1) / 2 = i := by omega
  simp only [chainPt, h1, h2, h3, ↓reduceIte]

lemma chainPt_last : chainPt n Am Ap At (2 * n) = At := by
  simp only [chainPt, ↓reduceIte]

/-- The piece after the right value at `c_i`: the next left value, or `At` after the last correction. -/
lemma chainPt_after {i : ℕ} (hi : i < n) :
    chainPt n Am Ap At (2 * i + 1 + 1) = if i + 1 < n then Am (i + 1) else At := by
  split_ifs with h
  · have e : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    rw [e, chainPt_even h]
  · have e : 2 * i + 1 + 1 = 2 * n := by omega
    rw [e, chainPt_last]

end Pts

variable {σ : Type*} {M : ℕ}

/-- **The strict block bound along the interleaved chain.** -/
lemma norm_block_interleave_lt (Am Ap : ℕ → Matrix (σ × Fin M) (σ × Fin M) ℂ) (At : Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (x y : σ) {n K : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hnK : n ≤ K) (hεδ : ε < δ / (2 * K))
    (hJ : ∀ i < n, matOpNorm (block (Ap i - Am i) x y) ≤ ε)
    (hI : ∀ i, i + 1 < n → matOpNorm (block (Am (i + 1) - Ap i) x y) ≤ δ / (2 * K))
    (hT : matOpNorm (block (At - Ap (n - 1)) x y) ≤ δ / (2 * K)) :
    matOpNorm (block (At - Am 0) x y) < δ := by
  set A := chainPt n Am Ap At with hA
  have h0 : A 0 = Am 0 := by
    have := chainPt_even (n := n) (Am := Am) (Ap := Ap) (At := At) (i := 0) (by omega)
    simpa using this
  have hlast : A (2 * n) = At := chainPt_last
  have hpair : ∀ i ∈ Finset.range n, matOpNorm (block (A (2 * i + 1) - A (2 * i)) x y) +
      matOpNorm (block (A (2 * i + 1 + 1) - A (2 * i + 1)) x y) < δ / (2 * K) + δ / (2 * K) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hA, chainPt_odd i, chainPt_even hi', chainPt_after hi']
    have h2 : matOpNorm (block ((if i + 1 < n then Am (i + 1) else At) - Ap i) x y) ≤ δ / (2 * K) := by
      split_ifs with h
      · exact hI i h
      · have e : i = n - 1 := by omega
        rw [e]
        exact hT
    linarith [hJ i hi']
  have hK0 : 0 < K := by omega
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have hT0 : 0 ≤ matOpNorm (block (At - Ap (n - 1)) x y) := by
    rw [QD.Lib.Moment.matOpNorm_eq_norm]
    exact norm_nonneg _
  calc matOpNorm (block (At - Am 0) x y) = matOpNorm (block (A (2 * n) - A 0) x y) := by rw [hlast, h0]
    _ ≤ ∑ k ∈ Finset.range (2 * n), matOpNorm (block (A (k + 1) - A k) x y) := norm_block_chain_le A x y _
    _ = ∑ i ∈ Finset.range n, (matOpNorm (block (A (2 * i + 1) - A (2 * i)) x y) +
          matOpNorm (block (A (2 * i + 1 + 1) - A (2 * i + 1)) x y)) := QD.Lib.M8DistShared.sum_range_two_mul_pairs _ n
    _ < ∑ _i ∈ Finset.range n, (δ / (2 * K) + δ / (2 * K)) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ hpair
    _ = n * (δ / K) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring
    _ ≤ K * (δ / K) := by
        have h2 : 0 ≤ δ / (2 * K) := hT0.trans hT
        have h3 : δ / (2 * K) = (δ / K) / 2 := by field_simp
        have hδ : 0 ≤ δ / K := by linarith
        gcongr
    _ = δ := by field_simp

end QD.M8Distances
