module

public import QD.Lib.RandomTwo.CharEstimate
public import QD.Lib.RandomTwo.Levy

/-!
# Step 3 of clause (ii): real times and Lévy's theorem

proof of Theorem 1: "For `|s| ≥ 1` let `r` be the least integer with `r² ≥ |s|`, and `t := s/r² ∈ [-1,1]`.
The characteristic function at `q` of the law of `x/|s|^{1/2}` is the first term of (4.4) at `q' := qr/|s|^{1/2}`,
and `|q'| ≤ 2|q|`. Since `|t| q'·D_M q' = q·D_M q`, it converges as `|s| → ∞` to `∫_I e^{-q·D_M(λ)q} μ_ψ(dλ)` […]. Lévy's
continuity theorem gives clause (ii)."
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

namespace QD.Lib.RandomTwo

variable {M : ℕ}

theorem quadForm_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (q : R3) : quadForm A (c • q) = c ^ 2 * quadForm A q := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- An eventual property along `scaleFilter Q` holds from some integer scale on. -/
theorem exists_of_eventually_scaleFilter {Q : ℝ} {P : ℕ × (ℝ × R3) → Prop} (h : ∀ᶠ k in scaleFilter Q, P k) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ t : ℝ, ∀ q : R3, |t| ≤ 1 → ‖q‖ ≤ Q → P (r, (t, q)) := by
  rw [scaleFilter, eventually_prod_principal_iff] at h
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 h
  exact ⟨r₀, fun r hr t q ht hq => hr₀ r hr (t, q) ⟨ht, hq⟩⟩

theorem phaseMultiplier_rescale (q : R3) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    phaseMultiplier M ((r / σ) • q) r = phaseMultiplier M q σ := by
  unfold phaseMultiplier
  congr 1
  funext u
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  congr 3
  field_simp

/-- **Step 3 and Lévy** (proof of Theorem 1): from (4.4) for `ψ` at integer scales, uniformly for `|t| ≤ 1` and bounded
`q`, the position laws at real times `s` and scale `|s|^{1/2}` converge weakly to the law `ν₀` with characteristic function
`∫_I e^{-q·D(λ)q} dμ`. -/
theorem tendstoWeakly_posMeasure {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ψ : Hil M} {μ : Measure ℝ} {I : Set ℝ}
    (hchar : ∀ (v : Hil M) (q : R3) (r : ℝ), charFun (posMeasure M v r) q = ⟪v, phaseMultiplier M q r v⟫_ℂ)
    (hprob : ∀ t : ℝ, IsProbabilityMeasure (posMeasure M (evol Φ t ψ) (Real.sqrt |t|)))
    (hL : ∀ (t : ℝ) (q : R3), ⟪ψ, Φ (heatFn D t q) ψ⟫_ℂ =
      ∫ s in I, (Real.exp (-(|t| * quadForm (D s) q)) : ℂ) ∂μ)
    (hconv : ∀ Q : ℝ, Tendsto (fun k : ℕ × (ℝ × R3) => ⟪evol Φ ((k.1 : ℝ) ^ 2 * k.2.1) ψ,
        phaseMultiplier M k.2.2 k.1 (evol Φ ((k.1 : ℝ) ^ 2 * k.2.1) ψ)⟫_ℂ - ⟪ψ, Φ (heatFn D k.2.1 k.2.2) ψ⟫_ℂ)
      (scaleFilter Q) (𝓝 0))
    {ν₀ : Measure R3} [IsProbabilityMeasure ν₀]
    (hν₀ : ∀ q : R3, charFun ν₀ q = ∫ s in I, (Real.exp (-quadForm (D s) q) : ℂ) ∂μ) :
    TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|)) (comap (fun t : ℝ => |t|) atTop) ν₀ := by
  refine tendstoWeakly_of_charFun hprob fun q => ?_
  rw [hν₀, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := exists_of_eventually_scaleFilter (Metric.tendsto_nhds.1 (hconv (2 * ‖q‖)) ε hε)
  have hev : ∀ᶠ s in comap (fun t : ℝ => |t|) atTop, max 1 ((r₀ : ℝ) ^ 2) ≤ |s| :=
    preimage_mem_comap (Ici_mem_atTop _)
  filter_upwards [hev] with s hs
  have hs1 : 1 ≤ |s| := (le_max_left _ _).trans hs
  have hsr : (r₀ : ℝ) ^ 2 ≤ |s| := (le_max_right _ _).trans hs
  set σ := Real.sqrt |s| with hσ
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.2 hs1
  have hσ0 : 0 < σ := one_pos.trans_le hσ1
  have hσsq : σ ^ 2 = |s| := Real.sq_sqrt (abs_nonneg s)
  set r : ℕ := ⌈σ⌉₊
  have hrσ : σ ≤ r := Nat.le_ceil σ
  have hr0 : (0 : ℝ) < r := hσ0.trans_le hrσ
  have hrlt : (r : ℝ) < σ + 1 := Nat.ceil_lt_add_one hσ0.le
  have hr₀r : r₀ ≤ r := by
    have : (r₀ : ℝ) ≤ σ := Real.le_sqrt_of_sq_le hsr
    exact_mod_cast this.trans hrσ
  set t : ℝ := s / (r : ℝ) ^ 2
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hrt : (r : ℝ) ^ 2 * t = s := by
    simp only [t]
    field_simp
  have hσr2 : σ ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hσ0.le hrσ 2
  have ht : |t| ≤ 1 := by
    simp only [t]
    rw [abs_div, abs_of_pos hr2, div_le_one hr2, ← hσsq]
    exact hσr2
  set q' : R3 := ((r : ℝ) / σ) • q
  have hq' : ‖q'‖ ≤ 2 * ‖q‖ := by
    simp only [q']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0 hσ0)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ hσ0]
    linarith
  have h := hr₀ r hr₀r t q' ht hq'
  simp only at h
  rw [hrt, phaseMultiplier_rescale q hr0 hσ0, hL] at h
  rw [hchar]
  have e : ∀ x : ℝ, (Real.exp (-(|t| * quadForm (D x) q')) : ℂ) = (Real.exp (-quadForm (D x) q) : ℂ) := by
    intro x
    congr 3
    simp only [q', quadForm_smul, t]
    rw [abs_div, abs_of_pos hr2, ← hσsq, div_pow]
    field_simp
  simp_rw [e] at h
  rwa [dist_zero_right, ← dist_eq_norm] at h

end QD.Lib.RandomTwo
