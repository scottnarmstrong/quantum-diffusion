module

public import QD.Proofs.Propagation.Chain
public import QD.Defs.M1.Transforms
public import QD.Defs.Model.Semicircle
public import QD.Lib.DistChain
public import QD.Lib.RealTransform

/-!
# Proposition 11.1: the continuation error from `s_a` for equal signs

Source: (Step 1): "We apply the second assertion of Proposition 7.3 at the time `s_a`, the intervening
doubling times and the time of comparison. All data and their continuations lie in the neighborhood of Proposition 7.3 by the choice
of `σ`. ... The sum is bounded by `C ∑_{h₀} h₀^{-0.2} ≤ Ch_a^{-0.2}`". For equal signs: the chain (D) of `QD.Continuation.Stmt`
along the chain of times of `QD.Propagation.chainTimes`, with the steps bounded by Proposition 11.5 (b) on each doubling interval
and the distances to the references bounded by the stop.
-/

@[expose] public section

namespace QD.Propagation

open QD.Lib.DoublingScales

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

lemma distSame_comm (τ η : ℝ) (A B : Matrix Λ Λ ℂ) : distSame τ η A B = distSame τ η B A := by
  unfold distSame
  rw [QD.Lib.matOpNorm_sub_rev]

/-- **The equal-sign chain through the doubling intervals.** Given the chain clause (D) of Proposition 5.9 (with constants `R₀`,
`C`), steps of the continuation error bounded by `c (2^k h_J)^{-p}` on the `k`th doubling interval up to `σ`, and the distances to
the references at most `ε` up to `σ` (with `c (2^k h_J)^{-p} + ε ≤ R₀`), the continuation error from `x` at `y` is at most
`C c 2^p h(x)^{-p} / (1 - 2^{-p})` for `s_J ≤ x ≤ y ≤ σ`, and the continuation from `x` to `y` exists. -/
theorem chain_same (S : Matrix Λ Λ ℝ) {η R₀ C : ℝ} (ref : ℝ → Matrix Λ Λ ℂ)
    (hD : ∀ (k : ℕ) (ss : ℕ → ℝ) (X : ℕ → Matrix Λ Λ ℂ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < η + (1 - ss k) →
      (∀ j, 1 ≤ j → j ≤ k →
        IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
        distSame (1 - ss j) η (continuation S (ss j - ss (j - 1)) (X (j - 1))) (ref (ss j)) ≤ R₀ ∧
        distSame (1 - ss j) η (X j) (ref (ss j)) ≤ R₀) →
      IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
        distSame (1 - ss k) η (X k) (continuation S (ss k - ss 0) (X 0)) ≤
          C * ∑ j ∈ Finset.Icc 1 k,
            distSame (1 - ss j) η (continuation S (ss j - ss (j - 1)) (X (j - 1))) (X j))
    (hC : 0 ≤ C) (Xt : ℝ → Matrix Λ Λ ℂ) {sJ σ ε c p : ℝ} (hsJ : 0 ≤ sJ) (hσ1 : σ ≤ 1) (hση : 0 < η + (1 - σ))
    (hc : 0 ≤ c) (hp : 0 < p)
    (hstep : ∀ k a b, dTime η (heightLength (1 - sJ) η) k ≤ a → a ≤ b →
      b ≤ dTime η (heightLength (1 - sJ) η) (k + 1) → b ≤ σ →
      IsUnit (1 - ((b - a : ℝ) : ℂ) • (Xt a * cplx S)) ∧
        distSame (1 - b) η (Xt b) (continuation S (b - a) (Xt a)) ≤
          c * ((2 : ℝ) ^ k * heightLength (1 - sJ) η) ^ (-p))
    (hnear : ∀ t, sJ ≤ t → t ≤ σ → distSame (1 - t) η (Xt t) (ref t) ≤ ε)
    (hεR : ε ≤ R₀) (hβR : ∀ k : ℕ, c * ((2 : ℝ) ^ k * heightLength (1 - sJ) η) ^ (-p) + ε ≤ R₀) :
    ∀ x y, sJ ≤ x → x ≤ y → y ≤ σ →
      IsUnit (1 - ((y - x : ℝ) : ℂ) • (Xt x * cplx S)) ∧
        distSame (1 - y) η (Xt y) (continuation S (y - x) (Xt x)) ≤
          C * (c * ((2 : ℝ) ^ p * heightLength (1 - x) η ^ (-p)) / (1 - (2 : ℝ) ^ (-p))) := by
  intro x y hx hxy hyσ
  set hJ := heightLength (1 - sJ) η with hhJ
  have hJpos : 0 < 1 - sJ + η := by linarith
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  obtain ⟨k, j, hkx, hxk, hmono, hin⟩ := exists_chain (η := η) hJpos hx hxy (by linarith)
  set ss := chainTimes η hJ x y k j with hss
  have hss0 : ss 0 = x := chainTimes_zero _ _ _ _ _ _
  have hssl : ss (j + 1) = y := chainTimes_last _ _ _ _ _ _
  -- every chain time lies in `[x, y]`
  have hmono' : Monotone fun i : Fin (j + 2) => ss i := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    simpa using hmono i (by omega)
  have hrange : ∀ i ≤ j + 1, x ≤ ss i ∧ ss i ≤ y := by
    intro i hi
    have h1 := hmono' (show (0 : Fin (j + 2)) ≤ ⟨i, by omega⟩ from Fin.zero_le _)
    have h2 := hmono' (show (⟨i, by omega⟩ : Fin (j + 2)) ≤ ⟨j + 1, by omega⟩ from Fin.mk_le_mk.2 hi)
    simp only [Fin.val_zero] at h1 h2
    rw [hss0] at h1
    rw [hssl] at h2
    exact ⟨h1, h2⟩
  have hstepj : ∀ i, 1 ≤ i → i ≤ j + 1 →
      IsUnit (1 - ((ss i - ss (i - 1) : ℝ) : ℂ) • (Xt (ss (i - 1)) * cplx S)) ∧
        distSame (1 - ss i) η (Xt (ss i)) (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1)))) ≤
          c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) := by
    intro i hi1 hi2
    obtain ⟨hlo, hhi⟩ := hin i hi1 hi2
    have hle : ss (i - 1) ≤ ss i := by
      have := hmono (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    exact hstep _ _ _ hlo hle hhi ((hrange i hi2).2.trans hyσ)
  have hchain := hD (j + 1) ss (fun i => Xt (ss i)) (by rw [hss0]; linarith) hmono (by rw [hssl]; linarith)
    (by rw [hssl]; linarith) (by
      intro i hi1 hi2
      obtain ⟨hu, hd⟩ := hstepj i hi1 hi2
      have hτ : 0 ≤ 1 - ss i + η := by linarith [(hrange i hi2).2]
      have hnear_i := hnear (ss i) (hx.trans (hrange i hi2).1) ((hrange i hi2).2.trans hyσ)
      refine ⟨hu, ?_, hnear_i.trans hεR⟩
      calc distSame (1 - ss i) η (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1)))) (ref (ss i))
          ≤ distSame (1 - ss i) η (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1)))) (Xt (ss i)) +
              distSame (1 - ss i) η (Xt (ss i)) (ref (ss i)) := QD.Lib.distSame_triangle hτ _ _ _
        _ ≤ c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) + ε := by
            rw [distSame_comm]
            exact add_le_add hd hnear_i
        _ ≤ R₀ := hβR _)
  rw [hss0, hssl] at hchain
  refine ⟨hchain.1, hchain.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hsum : ∑ i ∈ Finset.Icc 1 (j + 1),
      distSame (1 - ss i) η (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1)))) (Xt (ss i)) ≤
        ∑ i ∈ Finset.Icc 1 (j + 1), c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [distSame_comm]
    exact (hstepj i hi.1 hi.2).2
  have hxpos : 0 < 1 - x + η := by linarith
  have hhx : heightLength (1 - x) η < 2 * ((2 : ℝ) ^ k * hJ) := by
    have := heightLength_lt hxk (one_sub_dTime_add_pos η hJ0 (k + 1))
    rw [heightLength_dTime η hJ0, pow_succ] at this
    linarith
  exact hsum.trans (chain_sum_le hc hJ0 (heightLength_pos' hxpos) hp hhx j)

end QD.Propagation
