module

public import QD.Proofs.Propagation.ChainSame
public import QD.Lib.DistChain
public import QD.Proofs.Propagation.Blocks

/-!
# Proposition 11.1: the continuation error from `s_a` for opposite signs

Source: (Step 1), opposite signs: the chain (C) of `QD.Continuation.Stmt` along the chain of times of
`QD.Propagation.chainTimes`, with the steps bounded by Proposition 11.5 (b) (`M7.contErrorOpp`) on each doubling interval, the
distances to the reference `(v_* 𝟙, K_s)` bounded by the stop, and the Ward identity (5.19) at every time. The distance
`distOpp` is symmetric and satisfies the triangle inequality (`QD.Lib.distOpp_comm`, `QD.Lib.distOpp_triangle`).
-/

@[expose] public section

open scoped ENNReal

namespace QD.Propagation

open QD.Lib.DoublingScales

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The opposite-sign chain through the doubling intervals.** Given the chain clause (C) of Proposition 5.9 (with constants
`R₀`, `C`), the Ward identity at every time up to `σ`, steps of the continuation error bounded by `c (2^k h_J)^{-p}` on the `k`th
doubling interval up to `σ`, and the distances to the reference at most `ε` up to `σ` (with `c (2^k h_J)^{-p} + ε ≤ R₀`), the
continuation error from `x` at `y` is at most `C c 2^p h(x)^{-p} / (1 - 2^{-p})` for `s_J ≤ x ≤ y ≤ σ`. -/
theorem chain_opp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) {η R₀ C : ℝ} {Δ vs : ℂ} (ref : ℝ → Matrix Λ Λ ℂ)
    (hCc : ∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℂ) (X : ℕ → Matrix Λ Λ ℂ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < ‖Δ‖ + (1 - ss k) →
      (∀ j ≤ k, WardPair S (1 - ss j) Δ (v j) (X j)) →
      (∀ j, 1 ≤ j → j ≤ k →
        IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
        distOpp S 𝒬 (1 - ss j) Δ vs (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (fun _ => vs)
            (ref (ss j)) ≤ ENNReal.ofReal R₀ ∧
        distOpp S 𝒬 (1 - ss j) Δ vs (v j) (X j) (fun _ => vs) (ref (ss j)) ≤ ENNReal.ofReal R₀) →
      IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
        distOpp S 𝒬 (1 - ss k) Δ vs (v k) (X k) (v 0) (continuation S (ss k - ss 0) (X 0)) ≤
          ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
            distOpp S 𝒬 (1 - ss j) Δ vs (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j))
    (vt : ℝ → Λ → ℂ) (Xt : ℝ → Matrix Λ Λ ℂ) {sJ σ ε c p : ℝ} (hsJ : 0 ≤ sJ) (hσ1 : σ ≤ 1)
    (hση : 0 < η + (1 - σ)) (hΔ : 0 < ‖Δ‖ + (1 - σ)) (hc : 0 ≤ c) (hp : 0 < p) (hε : 0 ≤ ε)
    (hward : ∀ t, sJ ≤ t → t ≤ σ → WardPair S (1 - t) Δ (vt t) (Xt t))
    (hstep : ∀ k a b, dTime η (heightLength (1 - sJ) η) k ≤ a → a ≤ b →
      b ≤ dTime η (heightLength (1 - sJ) η) (k + 1) → b ≤ σ →
      IsUnit (1 - ((b - a : ℝ) : ℂ) • (Xt a * cplx S)) ∧
        distOpp S 𝒬 (1 - b) Δ vs (vt b) (Xt b) (vt a) (continuation S (b - a) (Xt a)) ≤
          ENNReal.ofReal (c * ((2 : ℝ) ^ k * heightLength (1 - sJ) η) ^ (-p)))
    (hnear : ∀ t, sJ ≤ t → t ≤ σ → distOpp S 𝒬 (1 - t) Δ vs (vt t) (Xt t) (fun _ => vs) (ref t) ≤ ENNReal.ofReal ε)
    (hεR : ε ≤ R₀) (hβR : ∀ k : ℕ, c * ((2 : ℝ) ^ k * heightLength (1 - sJ) η) ^ (-p) + ε ≤ R₀) :
    ∀ x y, sJ ≤ x → x ≤ y → y ≤ σ →
      IsUnit (1 - ((y - x : ℝ) : ℂ) • (Xt x * cplx S)) ∧
        distOpp S 𝒬 (1 - y) Δ vs (vt y) (Xt y) (vt x) (continuation S (y - x) (Xt x)) ≤
          ENNReal.ofReal C * ENNReal.ofReal (c * ((2 : ℝ) ^ p * heightLength (1 - x) η ^ (-p)) / (1 - (2 : ℝ) ^ (-p))) := by
  intro x y hx hxy hyσ
  set hJ := heightLength (1 - sJ) η with hhJ
  have hJpos : 0 < 1 - sJ + η := by linarith
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  obtain ⟨k, j, hkx, hxk, hmono, hin⟩ := exists_chain (η := η) hJpos hx hxy (by linarith)
  set ss := chainTimes η hJ x y k j with hss
  have hss0 : ss 0 = x := chainTimes_zero _ _ _ _ _ _
  have hssl : ss (j + 1) = y := chainTimes_last _ _ _ _ _ _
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
        distOpp S 𝒬 (1 - ss i) Δ vs (vt (ss i)) (Xt (ss i)) (vt (ss (i - 1)))
            (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1)))) ≤
          ENNReal.ofReal (c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p)) := by
    intro i hi1 hi2
    obtain ⟨hlo, hhi⟩ := hin i hi1 hi2
    have hle : ss (i - 1) ≤ ss i := by
      have := hmono (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    exact hstep _ _ _ hlo hle hhi ((hrange i hi2).2.trans hyσ)
  have hchain := hCc (j + 1) ss (fun i => vt (ss i)) (fun i => Xt (ss i)) (by rw [hss0]; linarith) hmono
    (by rw [hssl]; linarith) (by rw [hssl]; linarith)
    (fun i hi => hward _ (hx.trans (hrange i hi).1) ((hrange i hi).2.trans hyσ)) (by
      intro i hi1 hi2
      obtain ⟨hu, hd⟩ := hstepj i hi1 hi2
      have hτ : 0 ≤ 1 - ss i + ‖Δ‖ := by linarith [(hrange i hi2).2, norm_nonneg Δ]
      have hnear_i := hnear (ss i) (hx.trans (hrange i hi2).1) ((hrange i hi2).2.trans hyσ)
      refine ⟨hu, ?_, hnear_i.trans (ENNReal.ofReal_le_ofReal hεR)⟩
      have hβ0 : 0 ≤ c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) := mul_nonneg hc (Real.rpow_nonneg (by positivity) _)
      calc distOpp S 𝒬 (1 - ss i) Δ vs (vt (ss (i - 1))) (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1))))
            (fun _ => vs) (ref (ss i))
          ≤ distOpp S 𝒬 (1 - ss i) Δ vs (vt (ss (i - 1))) (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1))))
              (vt (ss i)) (Xt (ss i)) +
            distOpp S 𝒬 (1 - ss i) Δ vs (vt (ss i)) (Xt (ss i)) (fun _ => vs) (ref (ss i)) :=
            QD.Lib.distOpp_triangle S 𝒬 _ vs hτ _ _ _ _ _ _
        _ ≤ ENNReal.ofReal (c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p)) + ENNReal.ofReal ε := by
            rw [QD.Lib.distOpp_comm]
            exact add_le_add hd hnear_i
        _ = ENNReal.ofReal (c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) + ε) := (ENNReal.ofReal_add hβ0 hε).symm
        _ ≤ ENNReal.ofReal R₀ := ENNReal.ofReal_le_ofReal (hβR _))
  rw [hss0, hssl] at hchain
  refine ⟨hchain.1, hchain.2.trans ?_⟩
  gcongr
  have hsum : ∑ i ∈ Finset.Icc 1 (j + 1),
      distOpp S 𝒬 (1 - ss i) Δ vs (vt (ss (i - 1))) (continuation S (ss i - ss (i - 1)) (Xt (ss (i - 1))))
        (vt (ss i)) (Xt (ss i)) ≤
        ∑ i ∈ Finset.Icc 1 (j + 1), ENNReal.ofReal (c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [QD.Lib.distOpp_comm]
    exact (hstepj i hi.1 hi.2).2
  have hxpos : 0 < 1 - x + η := by linarith
  have hhx : heightLength (1 - x) η < 2 * ((2 : ℝ) ^ k * hJ) := by
    have := heightLength_lt hxk (one_sub_dTime_add_pos η hJ0 (k + 1))
    rw [heightLength_dTime η hJ0, pow_succ] at this
    linarith
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc (Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal (chain_sum_le hc hJ0 (heightLength_pos' hxpos) hp hhx j)

end QD.Propagation
