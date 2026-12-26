module

public import QD.Proofs.M8Tail.LiveData
public import QD.Proofs.M8Tail.LiveBounds
public import QD.Defs.M3.Data

/-!
# Live data along the comparison path, part 3: the hypotheses of Lemma 7.7 and Lemma 7.8 (proof of Lemma 13.9)

At an unstopped time-side `t ≥ s₀` with the upper solution `g` of the stop clauses at `z = z_j` and `G = G_t(z)`, and the initial
data `G₀ = G_{s₀}(z)` with `g₀ = ⟨G₀⟩` satisfying the crude bounds (Definition 13.1 (i)):

* `im_trace_bounds`: `(R²)⁻¹ ≤ Im gₓ ≤ R²` from `R⁻¹ ≤ Im g₀ₓ ≤ R` and `|gₓ - g₀ₓ| ≤ ‖(G - G₀)ₓₓ‖ < b`;
* `live_noise`: the size hypotheses of `QD.M3Noise.Stmt` at `z` (blocks, `Im g`, `‖X⁺‖ ≤ 4h²`, `1 - τX⁺⁺S` invertible,
  `‖𝓘‖ ≤ 2`, (7.1) with `υ = L^{-0.04}`);
* `live_data`: `M3.DataBounds` at `z` (the hypothesis of `QD.M3Residual.Stmt`, with `μ ≤ ε₂`).

The numerical side conditions (`R + b ≤ R²`, `b ≤ R⁻¹ - R⁻²`, `τ ≤ (4 - A²)/1024`, `log(n + M) ≤ R`, `L/2 ≤ h`) are hypotheses;
they come from `M8.Orders` and `QD.Lib.M8Shared` (`log_le_radius`, `half_le_height`).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma siteTrace_sub (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    siteTrace (A - B) x = siteTrace A x - siteTrace B x := by
  simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- `(R²)⁻¹ ≤ Im gₓ ≤ R²` at a live time from the crude bounds of `G₀` and clause (i). -/
lemma im_trace_bounds (hM : 0 < M) {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₀ : Λ → ℂ} {R b : ℝ}
    (hg : ∀ x, g x = siteTrace G x) (hg₀ : ∀ x, g₀ x = siteTrace G₀ x)
    (hlo : ∀ x, (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : ∀ x, (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)).PosSemidef)
    (hd : ∀ x y, matOpNorm (block (G - G₀) x y) < b) (hb : R + b ≤ R ^ 2) (hb' : b ≤ R⁻¹ - (R ^ 2)⁻¹) (x : Λ) :
    (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2 := by
  obtain ⟨h1, h2⟩ := im_siteTrace_bounds hM x (hlo x) (hhi x)
  have h3 := QD.Lib.BranchRegularity.norm_siteTrace_le hM (G - G₀) x
  rw [siteTrace_sub, ← hg, ← hg₀] at h3
  have h4 : |(g x - g₀ x).im| ≤ ‖g x - g₀ x‖ := Complex.abs_im_le_norm _
  rw [← hg₀ x] at h1 h2
  have h5 := hd x x
  have h6 := abs_le.1 (h4.trans (h3.trans h5.le))
  rw [Complex.sub_im] at h6
  constructor <;> linarith [h6.1, h6.2]

variable {cf : Cond} {H Hin G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒬 : Matrix Λ Λ ℂ} {t A μ R b L τ : ℝ} {z : ℂ}
  {g g₀ : Λ → ℂ} {Cpr qin : ℝ} {qpol qstar qmax : ℕ}

/-- The size hypotheses of `QD.M3Noise.Stmt` at one live parameter. -/
lemma live_noise (hM : 0 < M) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hA : A < 2)
    (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hτ : (1 - t) * (256 / (4 - A ^ 2)) ≤ 1 / 4) (hμ : μ ≤ 1 / 4) (hR : 1 ≤ R) (hb : R + b ≤ R ^ 2)
    (hb' : b ≤ R⁻¹ - (R ^ 2)⁻¹) (hL : 0 < L) (hq : 0 ≤ qin)
    (hg : ∀ x, g x = siteTrace (shiftedResolvent H (walkMatrix cf Λ) t z g) x)
    (hg₀ : ∀ x, g₀ x = siteTrace G₀ x) (hcr : CrudeBoundsCore Cpr qin L R Hin G₀) (hC : 0 ≤ Cpr)
    (hd1 : distFromWalk (walkMatrix cf Λ) 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix cf Λ) t z g) (shiftedResolvent H (walkMatrix cf Λ) t z g)ᴴ) <
        ENNReal.ofReal μ)
    (hd2 : distSame (1 - t) z.im (twoRes (shiftedResolvent H (walkMatrix cf Λ) t z g)
      (shiftedResolvent H (walkMatrix cf Λ) t z g)) (walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)) < μ)
    (hd3 : ∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix cf Λ) t z g - G₀) x y) < b)
    (hJ : M8.JumpTestsStrict (walkMatrix cf Λ) g₀ G₀ (shiftedResolvent H (walkMatrix cf Λ) t z g) L z.im t qpol qstar
      qmax) :
    let G := shiftedResolvent H (walkMatrix cf Λ) t z g
    let h := heightLength (1 - t) z.im
    (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) ∧ (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) ∧
      matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) ∧
      matOpNorm (traceSolve (walkMatrix cf Λ) t G) ≤ 2 ∧ M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) h G := by
  intro G h
  have hR0 : 0 ≤ R := by linarith
  have hS : ‖cplx (walkMatrix cf Λ)‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ QD.Lib.Walk.walkMatrix_symm
      (QD.Lib.Walk.walkMatrix_nonneg hcf hdeg) QD.Lib.Walk.walkMatrix_row_sum
  have hblk0 := block_le_of_crude hC hq hL.le hR0 hcr
  have hR2 : R + b ≤ R ^ 2 := hb
  obtain ⟨hu, hI⟩ := traceSolve_bounds hcf hdeg hA hre him him1 ht ht1 hτ hμ hd2
  refine ⟨block_le_sq hblk0 hd3 hR2, im_trace_bounds hM hg hg₀ (fun x => (hcr.2.1 x).1) (fun x => (hcr.2.1 x).2)
    hd3 hb hb', opNorm_twoRes_le hS hA hre him him1 (by linarith) ht1 (by linarith) hd1, hu, hI,
    fourthPower_of_tests hL ?_ hJ⟩
  exact Real.rpow_nonneg (by linarith) _

end QD.M8Tail
