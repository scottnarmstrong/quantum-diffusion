module

public import QD.Proofs.M8Tail.WardWeight
public import QD.Proofs.M8Tail.LiveBounds
public import QD.Statements.M8.M8DetdampingClaim
public import QD.Statements.M3.M3Separated
public import QD.Statements.M1.M1Walk
public import QD.Lib.OrbSiteFacts

/-!
# The deterministic continuation in the setting of Step 2 (proof of Lemma 13.9)

At the right side of `s₁` the two-resolvent matrix `X = 𝒳(G, G^*)` of an upper solution is a Ward pair
(`wardPair_twoRes`, both identities (5.19) with `Δ = Im z`, `v = Im g`). From the distance clause and the
displacement clause at `s₁`:
* `xbar_det` (`M8DetdampingClaim`): the continuation `X̄_t = 𝒴_{t - s₁}(X)` exists, `‖X̄_t - K_t‖ ≤ Cμh(t)²`, and its pure
  displacement errors stay `≤ 1` ("The deterministic continuation from `s₁` satisfies (8.10) by (13.21)");
* `opNorm_le_of_sub`: `‖X̄_t‖ ≤ 4h(t)²` once `Cμ ≤ 3` (the paper cites Proposition 5.9; the bound of `M8DetdampingClaim`
  already
  gives it with `‖K_t‖ ≤ h(t)²`);
* `xbar_sep` (Lemma 7.11): the separation bound of `X̄` and of `X̄ᵀ`, the `hsep` of `step2_row`;
* `walk_column` ((5.12) of Lemma 5.5): rows and columns of the walk kernel `K_s` of the conjugate pair have Euclidean
  norm `≤ C_w√h(s)` (the `hcol` of `step2_set`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib
open QD.Lib.BranchRegularity (matOpNorm_eq_norm)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma traceGap_conj (g : Λ → ℂ) : traceGap g (fun x => conj (g x)) = fun x => ((g x).im : ℂ) := by
  funext x
  exact QD.Lib.OrbSiteFacts.specGap_conj_self (g x)

/-- The two Ward identities of `X⁺ = 𝒳(G, G^*)` at an upper solution: `WardPair S (1 - t) (Im z) (Im g) X⁺`. -/
lemma wardPair_twoRes (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} {g : Λ → ℂ} (hg : IsUpperSolution H S t z g) :
    WardPair S (1 - t) (specGap z (conj z)) (traceGap g fun x => conj (g x))
      (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ) := by
  have e : (fun x => specGap z (conj z) + ((((1 - t : ℝ)) : ℂ) • (cplx S *ᵥ traceGap g fun x => conj (g x))) x) =
      (fun _ => (z.im : ℂ)) + ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ)) := by
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, traceGap_conj]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e, traceGap_conj]
    exact twoRes_mulVec_ward hM hH hS ht0 ht1 hg
  · rw [e, traceGap_conj]
    exact twoRes_transpose_mulVec_ward hM hH hS ht0 ht1 hg

/-- `‖Y - K_t‖ ≤ 3h(t)²` gives `‖Y‖ ≤ 4h(t)²` (`‖K_t‖ ≤ h(t)²` for the walk kernel of the conjugate pair). -/
lemma opNorm_le_of_sub {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {A t : ℝ} {z : ℂ} (hA : A < 2) (hre : |z.re| ≤ A)
    (him : 0 < z.im) (him1 : z.im ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) {Y : Matrix Λ Λ ℂ}
    (hY : matOpNorm (Y - walkKernel S t (scStieltjes z) (scStieltjes (conj z))) ≤
      3 * heightLength (1 - t) z.im ^ 2) :
    matOpNorm Y ≤ 4 * heightLength (1 - t) z.im ^ 2 := by
  obtain ⟨-, hm2, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA hre him.le him1
    (m := scStieltjes z) (by rw [ite_eq_left_iff.2 (fun h => absurd him h), Complex.eta])
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hc : 0 < (4 - A ^ 2) / 64 := by nlinarith
  have hm0 : scStieltjes z ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_im] at hmim
    exact absurd hmim (not_le.2 (Real.sqrt_pos.2 hc))
  have hpos : 0 < 1 - t + z.im := by linarith
  have hK := QD.Lib.ContinuationInverses.norm_walkKernel_le (m₁ := scStieltjes z) (m₂ := scStieltjes (conj z)) hS ht
    hpos him.le hm2
    (by rwa [QD.Lib.Semicircle.scStieltjes_conj, Complex.norm_conj]) hm0
    (by rw [QD.Lib.Semicircle.scStieltjes_conj]; exact (map_ne_zero _).2 hm0)
  have hsq := QD.Lib.HeightLength.heightLength_sq hpos
  rw [hsq] at hY ⊢
  rw [matOpNorm_eq_norm] at hY ⊢
  have h := norm_add_le (Y - walkKernel S t (scStieltjes z) (scStieltjes (conj z)))
    (walkKernel S t (scStieltjes z) (scStieltjes (conj z)))
  rw [sub_add_cancel] at h
  linarith

/-- The conclusion of `M8DetdampingClaim` at the right side of `s₁` with the constants `μd`, `hd`, `Cd` (`xbar_det`).
-/
def DetDampingAt (cstar a b μd hd Cd : ℝ) : Prop :=
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ (M : ℕ), 0 < M → ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
      ∀ z : ℂ, 0 < z.im → z.re ∈ Set.Icc a b → ∀ μ : ℝ, 0 ≤ μ → μ ≤ μd →
      ∀ s₁ : ℝ, 0 ≤ s₁ → s₁ < 1 → hd ≤ heightLength (1 - s₁) z.im →
      ∀ g : Λ → ℂ, IsUpperSolution H (walkMatrix cf Λ) s₁ z g →
      distFromWalk (walkMatrix cf Λ) (cellAverage 𝒢) s₁ z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
          (fun x => conj (g x)) (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)
            (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ) < ENNReal.ofReal μ →
      (∀ i, displacementError (1 - s₁) z.im i (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)
          (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ)
          (walkKernel (walkMatrix cf Λ) s₁ (scStieltjes z) (scStieltjes (conj z))) ≤ 1) →
      ∀ t : ℝ, s₁ ≤ t → t ≤ 1 →
        IsUnit (1 - ((t - s₁ : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)
          (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ * cplx (walkMatrix cf Λ))) ∧
        matOpNorm (continuation (walkMatrix cf Λ) (t - s₁) (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)
            (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ) -
          walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes (conj z))) ≤
            Cd * μ * heightLength (1 - t) z.im ^ 2 ∧
        ∀ i, displacementError (1 - t) z.im i (continuation (walkMatrix cf Λ) (t - s₁)
          (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g) (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ))
          (walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes (conj z))) ≤ 1

/-- **`M8DetdampingClaim` at the right side of `s₁`** (proof of Lemma 13.9): from the distance clause and the displacement clause
at
`s₁`, the continuation `X̄_t` of `X⁺_{s₁}` exists for `t ∈ [s₁, 1]`, `‖X̄_t - K_t‖ ≤ C_dμh(t)²`, and its pure displacement errors
are `≤ 1` (`DetDampingAt`). -/
theorem xbar_det (hD : QD.M8DetdampingClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ μd hd Cd : ℝ, 0 < μd ∧ 0 < Cd ∧ DetDampingAt cstar a b μd hd Cd := by
  obtain ⟨μd, hd, Cd, hμd, hCd, hD'⟩ := hD cstar hc0 hc12 a b ha hab hb
  refine ⟨μd, hd, Cd, hμd, hCd, ?_⟩
  intro n Λ hΛ cf hcf hdeg 𝒢 M hM H hH z hz hre μ hμ0 hμ s₁ hs0 hs1 hh g hg hdist herr t hst ht1
  have hS : ∀ x y, 0 ≤ walkMatrix cf Λ x y :=
    Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hcf x j)) hdeg
  have hpos : 0 < 1 - s₁ + z.im := by linarith
  have hconj := QD.Lib.Semicircle.scStieltjes_conj z
  have hop := opNorm_sub_lt_of_distFromWalk hz.le hdist
  rw [hconj] at hdist hop herr
  have hdist' : distOpp (walkMatrix cf Λ) (cellAverage 𝒢) (1 - s₁) (specGap z (conj z))
      (vStarPair (scStieltjes z) (conj (scStieltjes z))) (traceGap g fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g) (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ)
      (fun _ => vStarPair (scStieltjes z) (conj (scStieltjes z)))
      (walkKernel (walkMatrix cf Λ) s₁ (scStieltjes z) (conj (scStieltjes z))) ≤ ENNReal.ofReal μ :=
    hdist.le
  have hop' : (heightLength (1 - s₁) z.im ^ 2)⁻¹ * matOpNorm (twoRes (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)
      (shiftedResolvent H (walkMatrix cf Λ) s₁ z g)ᴴ -
        walkKernel (walkMatrix cf Λ) s₁ (scStieltjes z) (conj (scStieltjes z))) ≤ μ := by
    rw [QD.Lib.HeightLength.heightLength_sq hpos, inv_inv, matOpNorm_eq_norm]
    exact hop.le
  obtain ⟨hU, hX, herr', -⟩ := hD' n Λ hΛ cf hcf hdeg z hz hre μ hμ0 hμ s₁ hs0 hs1 hh 𝒢
    (traceGap g fun x => conj (g x)) _ (wardPair_twoRes hM hH hS hs0 hs1.le hg) hdist' hop' herr t hst ht1
  have hpos' : 0 < 1 - t + z.im := by linarith
  have hh0 : 0 < heightLength (1 - t) z.im ^ 2 := by
    rw [QD.Lib.HeightLength.heightLength_sq hpos']
    positivity
  refine ⟨hU, ?_, ?_⟩
  · rw [hconj]
    rw [inv_mul_le_iff₀ hh0] at hX
    linarith
  · rw [hconj]
    exact herr'

/-- The conclusion of Lemma 7.11 with the constant `Cs`: the separation bounds of `Y` and of `Yᵀ` (the `hsep` of
`step2_row` in either orientation). -/
def SepAt (cstar a b Cs : ℝ) : Prop :=
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (z : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 → 0 < z.im → z.im ≤ 1 → z.re ∈ Set.Icc a b →
      ∀ Y : Matrix Λ Λ ℂ, heightLength (1 - t) z.im ≤ n → matOpNorm Y ≤ 4 * heightLength (1 - t) z.im ^ 2 →
      (∀ i, displacementError (1 - t) z.im i Y
        (walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes (conj z))) ≤ 1) →
      ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * Y * Matrix.diagonal (indicator Λ'')‖ ≤
          Cs * heightLength (1 - t) z.im ^ 2 * (1 + d / heightLength (1 - t) z.im) ^ (-200 : ℤ) ∧
        ‖Matrix.diagonal (indicator Λ') * Yᵀ * Matrix.diagonal (indicator Λ'')‖ ≤
          Cs * heightLength (1 - t) z.im ^ 2 * (1 + d / heightLength (1 - t) z.im) ^ (-200 : ℤ)

/-- **Lemma 7.11 for a matrix with the bounds of (8.10)** at a parameter with `Re z ∈ [a, b]` (`SepAt`). -/
theorem xbar_sep (hS3 : QD.M3Separated.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ Cs : ℝ, 0 < Cs ∧ SepAt cstar a b Cs := by
  obtain ⟨Cs, hCs, h1, -⟩ := hS3 cstar hc0 hc12 a b ha hab hb
  refine ⟨Cs, hCs, ?_⟩
  intro n Λ hΛ cf hcf hdeg z t ht0 ht1 hz hz1 hre Y hn hY herr Λ' Λ'' hB' hB'' hs' hs'' d hd hsep
  have hpos : 0 < (1 - t) + z.im := by linarith
  have h := h1 n Λ hΛ cf hcf hdeg t ht0 ht1 z.re z.im hre hz.le hz1 hpos
  simp only [Complex.eta, hz, ↓reduceIte, ← QD.Lib.Semicircle.scStieltjes_conj] at h
  have h' := h Y hn hY herr Λ' Λ'' hB' hB'' hs' hs'' d hd hsep
  rw [matOpNorm_eq_norm, matOpNorm_eq_norm] at h'
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h', (le_add_of_nonneg_left (norm_nonneg _)).trans h'⟩

lemma mk_neg_eq_conj (z : ℂ) : (⟨z.re, -z.im⟩ : ℂ) = conj z := Complex.ext (by simp) (by simp)

/-- The conclusion of (5.12) with the constant `Cw`: rows and columns of the walk kernel of the conjugate pair `(z, z̄)` at
time `s` have Euclidean norm `≤ C_w√h(s)`, for `h(s) ≤ C₀n` on a box of sides comparable to `n`. -/
def ColumnAt (cstar a b A C₀ Cw : ℝ) : Prop :=
    ∀ (Λ : Finset (Fin 3 → ℤ)) (lo hi : Fin 3 → ℤ) (n : ℕ), lo ≤ hi → Λ = box lo hi →
      (∀ i, boxSide lo hi i ≤ n) → (∀ i, (n : ℝ) ≤ A * boxSide lo hi i) →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (z : ℂ) (s : ℝ), z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 → 0 ≤ s → s ≤ 1 →
      heightLength (1 - s) z.im ≤ C₀ * n → ∀ x y : Λ,
        √(∑ w, ‖walkKernel (walkMatrix cf Λ) s (scStieltjes z) (scStieltjes (conj z)) w y‖ ^ 2) +
          √(∑ w, ‖walkKernel (walkMatrix cf Λ) s (scStieltjes z) (scStieltjes (conj z)) x w‖ ^ 2) ≤
          Cw * √(heightLength (1 - s) z.im)

/-- **(5.12)** for the walk kernel of the conjugate pair (`ColumnAt`). -/
theorem walk_column (hW : QD.M1Walk.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {A : ℝ} (hA : 1 ≤ A) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ Cw : ℝ, 0 < Cw ∧ ColumnAt cstar a b A C₀ Cw := by
  obtain ⟨C, c, hC, -, Cm, h⟩ := hW cstar hc0 hc12 a b ha hab hb A hA C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro Λ lo hi n hlh hΛ hs1 hs2 cf hcf hdeg z s hre hz hz1 hs0 hs1' hn x y
  have h' := (h Λ lo hi n hlh hΛ hs1 hs2 cf hcf hdeg).2.2.2.2 z.re z.re z.im hre hre hz.le hz1 true false s hs0 hs1'
    (by linarith)
  simp only [hz, ↓reduceIte, Bool.false_eq_true, Complex.eta, mk_neg_eq_conj] at h'
  exact (h' hn).2.2.1 x y

end QD.M8Tail
