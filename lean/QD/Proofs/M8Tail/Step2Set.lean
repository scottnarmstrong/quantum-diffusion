module

public import QD.Proofs.M8Tail.Step2At
public import QD.Proofs.M8Tail.Step2Det
public import QD.Proofs.M8Tail.Step1Trans
public import QD.Proofs.M8Tail.Step4
public import QD.Proofs.M8Tail.LiveAssembly
public import QD.Lib.MatrixBasics

/-!
# Step 2 at the right side of `s₁`, in either orientation (proof of Lemma 13.9)

`step2_set` applies `step2_at` to `X = X⁺_{s₁} = 𝒳(G, G^*)` (`o = false`, tests for `G^*`) and to its transpose (`o = true`,
tests for `G`; `X̄ᵀ = 𝒴_δ(Xᵀ)` by `continuation_transpose`), at an upper solution `g` of a Hermitian input `H` at `s₁`, with:
* the trace bounds `R⁻² ≤ Im g ≤ R²` (`im_trace_bounds`, crude bounds of `G₀` and clause (i) `‖(G - G₀)_{xy}‖ < b`);
* the tests of order `q_*eᵢ` (`column_tests_of`, clause (iii) at `s₁`, `q_* ≤ q_max`);
* the reference `K = K_{s₁}` of the walk with `(1 - s₁ + η)‖X - K‖ < μ` (clause (i)), rows and columns of Euclidean norm
  `≤ C_w√h(s₁)` ((5.12));
* the separation bound of `X̄` and `X̄ᵀ` at `h = h(s')` (`xbar_sep`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib
open QD.Lib.BranchRegularity (matOpNorm_eq_norm)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Step 2 at the right side of `s₁`** in the orientation `o`, with `δ = s' - s₁`, `τ₁ = 1 - s₁`, `η = Im z`,
`γ = jumpDenominators L h̃(s₁) q_*`. -/
theorem step2_set {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {lo hi : Fin 3 → ℤ}
    (hΛ : Λ = box lo hi) (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {s₁ s' : ℝ} (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s') (hs' : s' < 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H (walkMatrix cf Λ) s₁ z g) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : G = shiftedResolvent H (walkMatrix cf Λ) s₁ z g) {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Λ → ℂ}
    (hg₀ : ∀ x, g₀ x = siteTrace G₀ x) {R bb : ℝ} (hR : 1 ≤ R)
    (hlo : ∀ x, (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : ∀ x, (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)).PosSemidef)
    (hd3 : ∀ x y, matOpNorm (block (G - G₀) x y) < bb) (hbb : R + bb ≤ R ^ 2) (hbb' : bb ≤ R⁻¹ - (R ^ 2)⁻¹)
    {𝒬 : Matrix Λ Λ ℂ} {μ : ℝ} (hμ1 : μ < 1)
    (hd1 : distFromWalk (walkMatrix cf Λ) 𝒬 s₁ z (conj z) (scStieltjes z) (scStieltjes (conj z)) g
      (fun x => conj (g x)) (twoRes G Gᴴ) < ENNReal.ofReal μ)
    {L : ℝ} {qpol qstar qmax : ℕ} (hJ : M8.JumpTestsStrict (walkMatrix cf Λ) g₀ G₀ G L z.im s₁ qpol qstar qmax)
    (hq : qstar ≤ qmax) (hγ : 0 < QD.M3.jumpDenominators L (heightLength (1 - s₁) 0) qstar qstar)
    {K : Matrix Λ Λ ℂ} (hK : K = walkKernel (walkMatrix cf Λ) s₁ (scStieltjes z) (scStieltjes (conj z))) {Cw : ℝ}
    (hCw : 0 ≤ Cw)
    (hcol : ∀ x y : Λ, √(∑ w, ‖K w y‖ ^ 2) + √(∑ w, ‖K x w‖ ^ 2) ≤ Cw * √(heightLength (1 - s₁) z.im))
    (y : Λ) {m b ρ Nm : ℕ} (hb : 0 < b) (hρ : 1 ≤ ρ) (ha : 2 * (m * (b + 1)) ≤ ρ)
    (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * continuation (walkMatrix cf Λ) (s' - s₁) (twoRes G Gᴴ) *
          Matrix.diagonal (indicator Λ'')‖ ≤
          Cs * heightLength (1 - s') z.im ^ 2 * (1 + d / heightLength (1 - s') z.im) ^ (-200 : ℤ) ∧
        ‖Matrix.diagonal (indicator Λ') * (continuation (walkMatrix cf Λ) (s' - s₁) (twoRes G Gᴴ))ᵀ *
          Matrix.diagonal (indicator Λ'')‖ ≤
          Cs * heightLength (1 - s') z.im ^ 2 * (1 + d / heightLength (1 - s') z.im) ^ (-200 : ℤ))
    (o : Bool) :
    wMass (orient o (continuation (walkMatrix cf Λ) (s' - s₁) (twoRes G Gᴴ))) (fun _ => 1) y (farSet y.1 ρ) ≤
      m * (R ^ 4 * (R ^ 4 / ((1 - s₁) + z.im))) +
        R ^ 4 / ((1 - s₁) - (s' - s₁) + z.im) *
          (m * (3 * R ^ 3 * R ^ 3 * (s' - s₁) *
            QD.M3.jumpDenominators L (heightLength (1 - s₁) 0) qstar qstar ^ 2 * heightLength (1 - s₁) z.im ^ 2 /
              (b : ℝ) ^ (2 * qstar)) * R ^ 4) +
        Cs * heightLength (1 - s') z.im ^ 2 *
          (μ ^ m + (s' - s₁) * (R ^ 4 * (Cw * √(heightLength (1 - s₁) z.im))) / (1 - μ)) *
          (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * heightLength (1 - s') z.im / ρ) ^ 200)) := by
  set S := walkMatrix cf Λ with hSdef
  have hS : ∀ u x, 0 ≤ S u x := Walk.walkMatrix_nonneg hcf hdeg
  have hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1 := Walk.supDist_le_one_of_walkMatrix_ne_zero
  have hSrow : ∀ x, ∑ y, S x y = 1 := Walk.walkMatrix_row_sum
  obtain ⟨-, -, -, hSn, -⟩ := Walk.walkMatrix_facts (Λ := Λ) hcf hdeg
  have hSsymm : Sᵀ = S := Matrix.ext fun x y => Walk.walkMatrix_symm y x
  have hz : 0 < z.im := hg.1
  have hδ : 0 ≤ s' - s₁ := by linarith
  have hδτ : s' - s₁ < 1 - s₁ := by linarith
  have hh : 0 < heightLength (1 - s') z.im := Real.rpow_pos_of_pos (by linarith) _
  have hRg := im_trace_bounds hM (g := g) (fun x => by rw [hG]; exact hg.2.1.2 x) hg₀ hlo hhi hd3 hbb hbb'
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hg₀b := fun x => im_siteTrace_bounds hM (G₀ := G₀) x (hlo x) (hhi x)
  have hop := opNorm_sub_lt_of_distFromWalk hz.le hd1
  rw [← hK] at hop
  have hD : (s' - s₁) * ‖twoRes G Gᴴ - K‖ ≤ μ :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hop.le
  have hnvK : ∀ x : Λ, nv (K x) ≤ Cw * √(heightLength (1 - s₁) z.im) := fun x => by
    rw [nv_eq_sqrt]
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hcol x x)
  have hnvKt : ∀ x : Λ, nv (Kᵀ x) ≤ Cw * √(heightLength (1 - s₁) z.im) := fun x => by
    rw [nv_eq_sqrt]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hcol x x)
  have hL0 : 0 ≤ Cw * √(heightLength (1 - s₁) z.im) := mul_nonneg hCw (Real.sqrt_nonneg _)
  have hW := twoRes_mulVec_ward hM hH hS hs₁ (by linarith) hg
  have hWt := twoRes_transpose_mulVec_ward hM hH hS hs₁ (by linarith) hg
  rw [← hG] at hW hWt
  have hX := isNonneg_twoRes G
  cases o with
  | false =>
    have htest := column_tests_of hJ hq (G' := Gᴴ) (Or.inr rfl)
    exact step2_at hΛ hM hS hSloc hSrow hSn hX hz hδ hδτ hR (fun x => (hRg x).1) (fun x => (hRg x).2) hW hg₀
      (fun x => by rw [hg₀]; exact (hg₀b x).1) (fun x => by rw [hg₀]; exact (hg₀b x).2)
      (sq_sum_conjTranspose hM G) hγ htest hD hμ1 hnvK hL0 y hb hρ ha hNm hCs hh
      (fun Λ' Λ'' h1 h2 h3 h4 d hd hsd => (hsep Λ' Λ'' h1 h2 h3 h4 d hd hsd).1)
  | true =>
    have htest := column_tests_of hJ hq (G' := G) (Or.inl rfl)
    have hc : (0 : Λ → ℂ) ≤ fun _ => (z.im : ℂ) := fun _ => Complex.zero_le_real.2 hz.le
    have hvpos : ∀ x, 0 < (fun x => ((g x).im : ℂ)) x := fun x =>
      Complex.zero_lt_real.2 ((inv_pos.2 (by positivity)).trans_le (hRg x).1)
    obtain ⟨hU, -⟩ := continuation_pos hX hS hc hvpos hδ hδτ hW
    have hT : orient true (continuation S (s' - s₁) (twoRes G Gᴴ)) = continuation S (s' - s₁) (twoRes G Gᴴ)ᵀ := by
      simp only [orient, ↓reduceIte]
      exact continuation_transpose S hSsymm _ _ hU
    have hDt : (s' - s₁) * ‖(twoRes G Gᴴ)ᵀ - Kᵀ‖ ≤ μ := by
      rw [← Matrix.transpose_sub]
      exact (mul_le_mul_of_nonneg_left (MatrixBasics.norm_transpose_le_self _) hδ).trans hD
    rw [hT]
    exact step2_at hΛ hM hS hSloc hSrow hSn (isNonneg_transpose hX) hz hδ hδτ hR (fun x => (hRg x).1)
      (fun x => (hRg x).2) hWt hg₀ (fun x => by rw [hg₀]; exact (hg₀b x).1) (fun x => by rw [hg₀]; exact (hg₀b x).2)
      (sq_sum_self hM G) hγ htest hDt hμ1 hnvKt hL0 y hb hρ ha hNm hCs hh
      (fun Λ' Λ'' h1 h2 h3 h4 d hd hsd => by
        rw [← continuation_transpose S hSsymm _ _ hU]
        exact (hsep Λ' Λ'' h1 h2 h3 h4 d hd hsd).2)

end QD.M8Tail
