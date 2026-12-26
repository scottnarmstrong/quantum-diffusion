module

public import QD.Proofs.Blocks.Bridge
public import QD.Proofs.Blocks.Integrals

/-!
# Proposition 21.1, step 2: the narrow filter at one energy

At an energy `λ` and width `δ'`, with `φᵢ = e^{-ir²tH} f((H-λ)/δ')ψᵢ`, the phase
multiplier splits as `(1 - ζ_ρ) e_q + ζ_ρ e_q`; the first part is small by (20.2) (`Cutoff`), the second is within `hρ` of
`ζ_ρ e_{q_k} = ζ_ρ cos + i ζ_ρ sin` at the mesh point `q_k`, whose forms are given by Proposition 21.4. With the constant
test, the
form of `[Im G]_{xy}` is bounded by the masses (`Z_bound`).
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral QD.Lib.LorentzPhase
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace

namespace QD.Blocks

variable {M : ℕ}

/-- The scaled cutoff at the site `z`: `ζ(z/(rρ))`. -/
noncomputable def zs (ρ r : ℝ) (z : Site) : ℝ :=
  zeta (ρ⁻¹ • (r⁻¹ • Site.toE z))

lemma zs_nonneg (ρ r : ℝ) (z : Site) : 0 ≤ zs ρ r z := zeta_nonneg _

lemma zs_le_one (ρ r : ℝ) (z : Site) : zs ρ r z ≤ 1 := zeta_le_one _

lemma norm_zs_es_le (ρ r : ℝ) (q : R3) (z : Site) : ‖(zs ρ r z : ℂ) * es q r z‖ ≤ 1 := by
  rw [norm_mul, norm_es, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zs_nonneg _ _ _)]
  exact zs_le_one _ _ _

lemma norm_out_le (ρ r : ℝ) (q : R3) (z : Site) : ‖((1 - zs ρ r z : ℝ) : ℂ) * es q r z‖ ≤ 1 := by
  rw [norm_mul, norm_es, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (zs_le_one _ _ _))]
  linarith [zs_nonneg ρ r z]

lemma norm_test_le {f : R3 → ℝ} (hf : ∀ u, |f u| ≤ 1) (r : ℝ) (z : Site) :
    ‖((sampleScaled r f z : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hf _

/-- The phase multiplier splits into the far and the near part. -/
lemma phase_split (ρ r : ℝ) (q : R3) :
    phaseMultiplier M q r = siteMultiplier M (fun z => ((1 - zs ρ r z : ℝ) : ℂ) * es q r z) +
      (1 : ℂ) • siteMultiplier M (fun z => (zs ρ r z : ℂ) * es q r z) := by
  rw [← mult_combo zero_le_one (norm_out_le ρ r q) zero_le_one (norm_zs_es_le ρ r q)]
  unfold phaseMultiplier
  congr 1
  ext z
  rw [one_mul, ← add_mul]
  push_cast
  rw [sub_add_cancel, one_mul]
  rfl

/-- The near part at the mesh point is `ζ cos + i ζ sin`. -/
lemma near_mesh_eq (ρ r : ℝ) (qk : R3) :
    siteMultiplier M (fun z => (zs ρ r z : ℂ) * es qk r z) =
      siteMultiplier M (fun z => ((sampleScaled r (cosTest zeta ρ qk) z : ℝ) : ℂ)) +
        I • siteMultiplier M (fun z => ((sampleScaled r (sinTest zeta ρ qk) z : ℝ) : ℂ)) := by
  rw [← mult_combo zero_le_one (norm_test_le (abs_cosTest_le ρ qk) r) zero_le_one
    (norm_test_le (abs_sinTest_le ρ qk) r)]
  congr 1
  ext z
  simp only [sampleScaled, cosTest, sinTest, zs, es]
  rw [mul_comm I, Complex.exp_mul_I]
  push_cast
  ring

/-- Moving the frequency of the near part costs `hρ`. -/
lemma norm_near_sub_le {ρ r h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) {q qk : R3} (hq : ‖q - qk‖ ≤ h) (v : Hil M) :
    ‖siteMultiplier M (fun z => (zs ρ r z : ℂ) * es q r z) v -
        siteMultiplier M (fun z => (zs ρ r z : ℂ) * es qk r z) v‖ ≤ h * ρ * ‖v‖ := by
  refine norm_mult_sub_le zero_le_one (norm_zs_es_le ρ r qk) (by positivity) (fun z => ?_) v
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zs_nonneg _ _ _)]
  by_cases hz : zs ρ r z = 0
  · rw [hz, zero_mul]
    positivity
  · have hmem : ρ⁻¹ • ((r : ℝ)⁻¹ • Site.toE z) ∈ tsupport zeta := subset_tsupport _ hz
    rw [tsupport_zeta, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ, mul_one] at hmem
    have hdiff : ‖es q r z - es qk r z‖ ≤ h * ρ := by
      unfold es
      have hsplit : cexp (I * (⟪q, r⁻¹ • Site.toE z⟫ : ℂ)) - cexp (I * (⟪qk, r⁻¹ • Site.toE z⟫ : ℂ)) =
          cexp (I * (⟪qk, r⁻¹ • Site.toE z⟫ : ℂ)) * (cexp (I * ((⟪q - qk, r⁻¹ • Site.toE z⟫ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, inner_sub_left]
        push_cast
        ring_nf
      rw [hsplit, norm_mul, show ‖cexp (I * (⟪qk, r⁻¹ • Site.toE z⟫ : ℂ))‖ = 1 from norm_es qk r z, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul hq hmem (norm_nonneg _) hh.le
    have h1 : zs ρ r z ≤ 1 := zs_le_one _ _ _
    calc zs ρ r z * ‖es q r z - es qk r z‖ ≤ 1 * (h * ρ) :=
          mul_le_mul h1 hdiff (norm_nonneg _) zero_le_one
      _ = h * ρ := one_mul _

/-- The constant test: its multiplier is the identity. -/
lemma mult_one_eq (r : ℝ) :
    siteMultiplier M (fun z => ((sampleScaled r (fun _ : R3 => (1 : ℝ)) z : ℝ) : ℂ)) = ContinuousLinearMap.id ℂ _ := by
  ext v a
  rw [mult_apply zero_le_one (norm_test_le (fun _ => by norm_num) r)]
  simp [sampleScaled]

/-! ### The scalar bookkeeping -/

/-- The bound of the form of `[Im G]_{xy}` from the constant test. -/
lemma Z_bound {P1 Z : ℂ} {d sF εN Km : ℝ} (hd : 0 < d) (hsF : 0 < sF)
    (h : ‖P1 - ((d / (2 * Real.pi ^ 2) : ℝ) * sF) * Z‖ ≤ d * εN) (hP1 : ‖P1‖ ≤ Km * d) :
    ‖Z‖ ≤ 2 * Real.pi ^ 2 / sF * (Km + εN) := by
  have hc : 0 < d / (2 * Real.pi ^ 2) * sF := by positivity
  have h1 : ‖((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) * Z‖ ≤ Km * d + d * εN := by
    have := norm_sub_norm_le (((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) * Z) P1
    rw [norm_sub_rev] at this
    linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < d / (2 * Real.pi ^ 2) by positivity), abs_of_pos hsF] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hsF]
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have : d / (2 * Real.pi ^ 2) * sF * ‖Z‖ * (2 * Real.pi ^ 2) = d * (‖Z‖ * sF) := by field_simp
  nlinarith

/-- The combination of the far part, the mesh move, the two narrow forms and the main term. -/
lemma combo_bound {P Pout Pin Pc Ps Ic Is Z eC : ℂ} {d sF εN ε1 EI : ℝ} (hP : P = Pout + Pin)
    (hin : ‖Pin - (Pc + I * Ps)‖ ≤ ε1) (hc : ‖Pc - ((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * Ic * Z‖ ≤ d * εN)
    (hs : ‖Ps - ((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * Is * Z‖ ≤ d * εN) (hI : ‖Ic + I * Is - (sF : ℂ) * eC‖ ≤ EI)
    (hd : 0 ≤ d) :
    ‖P - ((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) * eC * Z‖ ≤
      ‖Pout‖ + ε1 + 2 * (d * εN) + d / (2 * Real.pi ^ 2) * EI * ‖Z‖ := by
  set c : ℂ := ((d / (2 * Real.pi ^ 2) : ℝ) : ℂ)
  have hc0 : ‖c‖ = d / (2 * Real.pi ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e : P - c * (sF : ℂ) * eC * Z = Pout + (Pin - (Pc + I * Ps)) + (Pc - c * Ic * Z) + I * (Ps - c * Is * Z) +
      c * Z * (Ic + I * Is - (sF : ℂ) * eC) := by
    rw [hP]
    ring
  rw [e]
  have h4 : ‖I * (Ps - c * Is * Z)‖ ≤ d * εN := by rw [norm_mul, Complex.norm_I, one_mul]; exact hs
  have h5 : ‖c * Z * (Ic + I * Is - (sF : ℂ) * eC)‖ ≤ d / (2 * Real.pi ^ 2) * EI * ‖Z‖ := by
    rw [norm_mul, norm_mul, hc0]
    have : d / (2 * Real.pi ^ 2) * ‖Z‖ * ‖Ic + I * Is - (sF : ℂ) * eC‖ ≤ d / (2 * Real.pi ^ 2) * ‖Z‖ * EI :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    linarith
  calc _ ≤ ‖Pout + (Pin - (Pc + I * Ps)) + (Pc - c * Ic * Z) + I * (Ps - c * Is * Z)‖ +
        ‖c * Z * (Ic + I * Is - (sF : ℂ) * eC)‖ := norm_add_le _ _
    _ ≤ ‖Pout + (Pin - (Pc + I * Ps)) + (Pc - c * Ic * Z)‖ + ‖I * (Ps - c * Is * Z)‖ +
        ‖c * Z * (Ic + I * Is - (sF : ℂ) * eC)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖Pout + (Pin - (Pc + I * Ps))‖ + ‖Pc - c * Ic * Z‖ + ‖I * (Ps - c * Is * Z)‖ +
        ‖c * Z * (Ic + I * Is - (sF : ℂ) * eC)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖Pout‖ + ‖Pin - (Pc + I * Ps)‖ + ‖Pc - c * Ic * Z‖ + ‖I * (Ps - c * Is * Z)‖ +
        ‖c * Z * (Ic + I * Is - (sF : ℂ) * eC)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

end QD.Blocks
