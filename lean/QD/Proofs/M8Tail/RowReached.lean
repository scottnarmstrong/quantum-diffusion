module

public import QD.Proofs.M8Tail.LiveStop
public import QD.Proofs.M8Tail.StretchLive
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.UpperUniqueHermitian

/-!
# The stretch states are live on a reached sample (proof of Lemma 13.9, §13.2), plan item (P3)

"… the path has not been stopped strictly earlier." If the left side of `s'` is reached (`M8.IsReachedLeft`, so also if the
right side is), the right value of the comparison path satisfies the strict stop clauses at every `u ∈ [s₀, s')`
(`UnstoppedRight`), hence lies in the live set (`mem_liveSet_of_stop`). On a stretch `[a, b] ⊆ [s₀, s']` with no correction in
`(a, b)` and a continuous `Ĥ`, the stretch state `(r, H'_a + Ĥ_r - Ĥ_a, Ĥ_{s₀})` is then live for all `r ∈ [a, b]`, the end
included (`stretch_mem_live`): `reached_stretch_live`. This is the input `X ∈ F` on `[cᵢ, cᵢ₊₁]` of the exit property of
`stretch_ito` (so `τᵢ = cᵢ₊₁`). `live_im_bounds`: at a live state every upper solution has `R^{-2} ≤ Im g ≤ R²`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The stretch states are live on a reached sample.** -/
theorem reached_stretch_live (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin A B : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    (hA : A < 2) (hre : |(M8.param E ℓ j).re| ≤ A) (him0 : 0 < (M8.param E ℓ j).im) (him1 : (M8.param E ℓ j).im ≤ 1)
    (hs0 : 1 / 2 ≤ M8.startTime ℓin) (hτ : (1 - M8.startTime ℓin) * (256 / (4 - A ^ 2)) ≤ 1 / 4) (hμ : μ ≤ 1 / 4)
    (hR : 1 ≤ M8.radius ℓin) (hb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hb' : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin)⁻¹ - (M8.radius ℓin ^ 2)⁻¹) (hL : 1 ≤ ℓin) (hq : 0 ≤ qin)
    (hC : 0 ≤ Cpr) (hB : (M8.param E ℓ j).im⁻¹ ≤ B) (hBR : M8.radius ℓin ^ 2 ≤ B) (hBK : 256 / (4 - A ^ 2) ≤ B)
    (hB2 : 2 ≤ B) (hH : ∀ u, (Hhat u).IsHermitian) (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian)
    (hcont : Continuous Hhat) {s' : ℝ} (hs'1 : s' ≤ 1)
    (hreach : M8.IsReachedLeft (walkMatrix cf Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ s')
    {a b : ℝ} (hsa : M8.startTime ℓin ≤ a) (hab : a < b) (hbs : b ≤ s')
    (hno : ∀ x, M8.IsCorrectionTime ℓ ℓin x → a < x → b ≤ x) :
    ∀ r ∈ Set.Icc a b, (r, M8.comparisonPath ℓ ℓin Hhat Ytilde a + (Hhat r - Hhat a), Hhat (M8.startTime ℓin)) ∈
      liveSet (walkMatrix cf Λ) (M8.param E ℓ j) (scStieltjes (M8.param E ℓ j)) (M8.startTime ℓin)
        (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B a b := by
  have hK0 : 0 ≤ 256 / (4 - A ^ 2) := by
    have : 0 ≤ A := (abs_nonneg _).trans hre
    have : A ^ 2 < 4 := by nlinarith
    exact div_nonneg (by norm_num) (by linarith)
  refine stretch_mem_live hL hcont (isClosed_liveSet _ _ _ _ _ _ _ _ _ _ _ (by linarith) hB2) _ hab hno ?_
  intro r hr
  have hs1 : r < s' := hr.2.trans_le hbs
  have hstop := (hreach.2.2 r (hsa.trans hr.1) hs1).2
  refine mem_liveSet_of_stop hM hcf hdeg hj hA hre him1 (hs0.trans (hsa.trans hr.1)) (by linarith)
    (by linarith) (by linarith) ?_ hμ hR hb hb' (by linarith) hq hC hB hBR hBK (hH _) hreach.1 hreach.2.1
    (QD.Lib.M8Stretch.isHermitian_comparisonPath hL hH hY r) hstop ⟨hr.1, hr.2.le⟩
  exact (mul_le_mul_of_nonneg_right (by linarith [hsa.trans hr.1]) hK0).trans hτ

/-- At a live state every upper solution of the input has `R^{-2} ≤ Im g ≤ R²` (the bounds of `dual_facts` at `s₁`). -/
lemma live_im_bounds (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {z m : ℂ}
    (hz : 0 < z.im) {tr R ε₂ υ b B t₀ t₁ : ℝ} {p : LiveState Λ M}
    (hp : p ∈ liveSet (walkMatrix cf Λ) z m tr R ε₂ υ b B t₀ t₁) (hH : p.2.1.IsHermitian) (hp0 : 0 ≤ p.1)
    (hp1 : p.1 ≤ 1) {g₁ : Λ → ℂ} (hg₁ : IsUpperSolution p.2.1 (walkMatrix cf Λ) p.1 z g₁) (x : Λ) :
    (R ^ 2)⁻¹ ≤ (g₁ x).im ∧ (g₁ x).im ≤ R ^ 2 := by
  obtain ⟨-, g, G, J, K, gr, Gr, hlive⟩ := hp
  obtain ⟨-, -, -, -, hup, -, -⟩ := hlive.spec hz
  obtain rfl : g = g₁ := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hcf hdeg hp0 hp1 hup hg₁
  exact ⟨hlive.imLow x, hlive.imUp x⟩

end QD.M8Tail
