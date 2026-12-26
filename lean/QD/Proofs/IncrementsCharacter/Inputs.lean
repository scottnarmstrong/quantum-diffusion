module

public import QD.Statements.M15.IncrementsColumns
public import QD.Statements.M15.IncrementsTime
public import QD.Proofs.IncrementsCharacter.Square
public import QD.Proofs.IncrementsCharacter.Sample

/-!
# Lemma 20.5: the two inputs about columns

The operator `T = (e^{-iuH} - 1_{|u|δ≤1}e^{-iuE})F₀(H)`, `‖Te‖ ≤ Cι_u‖F₀(H)e‖`; its tails
from Lemma 20.4; and the whole column of `F₀(H)` from Lemma 20.3 at order zero.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped InnerProductSpace ContDiff

namespace QD.IncrementsCharacter

open QD.Lib.MatrixCalculus

variable {M : ℕ} {χ₀ : ℝ → ℝ} {E δ L : ℝ}

/-- The constant `1_{|u|δ≤1} e^{-iuE}`. -/
noncomputable def cphase (u δ E : ℝ) : ℂ :=
  if |u| ≤ δ⁻¹ then Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ))) else 0

/-- The function `(e^{-iu·} - 1_{|u|δ≤1} e^{-iuE}) F₀`. -/
noncomputable def kfun (χ₀ : ℝ → ℝ) (E δ u : ℝ) (s : ℝ) : ℂ :=
  (esymb u s - cphase u δ E) * filterFn χ₀ E δ s

lemma continuous_kfun (hχ : Continuous χ₀) (u : ℝ) : Continuous (kfun χ₀ E δ u) :=
  ((continuous_esymb u).sub continuous_const).mul (continuous_filterFn hχ)

lemma hasCompactSupport_kfun (hs : tsupport χ₀ ⊆ Set.Icc (-L) L) (hδ : 0 < δ) (u : ℝ) :
    HasCompactSupport (kfun χ₀ E δ u) :=
  (hasCompactSupport_filterFn hs hδ).mul_left

lemma norm_esymb_sub_cphase_le (hs : tsupport χ₀ ⊆ Set.Icc (-L) L) (hL : 0 ≤ L) (hδ : 0 < δ) (u s : ℝ)
    (h0 : filterFn χ₀ E δ s ≠ 0) : ‖esymb u s - cphase u δ E‖ ≤ (L + 1) * min 1 (|u| * δ) := by
  have hsE := abs_sub_le_of_filterFn_ne hs hδ h0
  by_cases h : |u| ≤ δ⁻¹
  · have h1 : |u| * δ ≤ 1 := (mul_le_mul_of_nonneg_right h hδ.le).trans_eq (inv_mul_cancel₀ hδ.ne')
    have e : cphase u δ E = esymb u E := by
      rw [cphase, ite_eq_left h]
      rfl
    rw [e, min_eq_right h1]
    refine (norm_esymb_sub_le u s E).trans ((mul_le_mul_of_nonneg_left hsE (abs_nonneg _)).trans ?_)
    have h2 : 0 ≤ |u| * δ := mul_nonneg (abs_nonneg _) hδ.le
    linear_combination h2
  · have h1 : 1 ≤ |u| * δ :=
      (inv_mul_cancel₀ hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_right (le_of_not_ge h) hδ.le)
    rw [cphase, ite_eq_right h, sub_zero, norm_esymb, min_eq_left h1, mul_one]
    linarith

/-- `‖T v‖ ≤ C ι_u ‖F₀(H) v‖` for every matrix. -/
lemma norm_kfun_apply_le (hAlg : BorelCalculusAlgebra.Stmt) (hχ : Continuous χ₀) (hle : ∀ θ, |χ₀ θ| ≤ 1)
    (hs : tsupport χ₀ ⊆ Set.Icc (-L) L) (hL : 0 ≤ L) (hδ : 0 < δ) (u : ℝ) (h : Mat M) (v : Hil M) :
    ‖psi h (kfun χ₀ E δ u) v‖ ≤ (L + 1) * min 1 (|u| * δ) * ‖psi h (filterFn χ₀ E δ) v‖ := by
  have hB0 : 0 ≤ (L + 1) * min 1 (|u| * δ) :=
    mul_nonneg (by linarith) (le_min zero_le_one (mul_nonneg (abs_nonneg _) hδ.le))
  by_cases gh : QD.Lib.ResolventLimit.Good h
  · exact norm_shifted_apply_le hAlg (psi_calc gh) (continuous_filterFn hχ).measurable (norm_filterFn_le hle) u
      (cphase u δ E) hB0 (fun s hs' => norm_esymb_sub_cphase_le hs hL hδ u s hs') v
  · simp only [psi_bad gh, zero_apply, norm_zero, mul_zero, le_refl]

lemma norm_kfun_le (hAlg : BorelCalculusAlgebra.Stmt) (hχ : Continuous χ₀) (hle : ∀ θ, |χ₀ θ| ≤ 1)
    (hs : tsupport χ₀ ⊆ Set.Icc (-L) L) (hL : 0 ≤ L) (hδ : 0 < δ) (u : ℝ) (h : Mat M) :
    ‖psi h (kfun χ₀ E δ u)‖ ≤ (L + 1) * min 1 (|u| * δ) := by
  have hB0 : 0 ≤ (L + 1) * min 1 (|u| * δ) :=
    mul_nonneg (by linarith) (le_min zero_le_one (mul_nonneg (abs_nonneg _) hδ.le))
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun v => ?_
  refine (norm_kfun_apply_le hAlg hχ hle hs hL hδ u h v).trans (mul_le_mul_of_nonneg_left ?_ hB0)
  refine ((psi h (filterFn χ₀ E δ)).le_opNorm v).trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_psi_le hAlg h (continuous_filterFn hχ).measurable zero_le_one
    (norm_filterFn_le hle)) (norm_nonneg _)).trans_eq (one_mul _)

/-- **The whole column of `F₀(H)`** (proof of Lemma 20.5), from Lemma 20.3 at order zero. -/
lemma column_bound (hCol : IncrementsColumns.Stmt) {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ}
    (hlaw : IsAdmissibleLaw μc cstar Rdep) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (L : ℝ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
        P.map c = μc → IsConditionalHamiltonian M P c H →
      ∀ (χ : ℝ → ℝ) (E δ K : ℝ), ContDiff ℝ ∞ χ → (∀ θ, |χ θ| ≤ 1) → tsupport χ ⊆ Set.Icc (-L) L → 0 < δ →
        δ ≤ 1 → (∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) → (∀ i ≤ 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
        ∫ w, colv (psi (H w) (filterFn χ E δ)) ∂P ≤ CC * K ^ 2 * δ := by
  have hprob : IsProbabilityMeasure μc := hlaw.1
  obtain ⟨M₀, h₀⟩ := hCol cstar hlaw.2.1 hlaw.2.2.1 a b ha hab hb L 0
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨CC, hC⟩ := h₀ M hM
  refine ⟨max CC 0, le_max_right _ _, ?_⟩
  intro Ω _ P c H hc hH χ E δ K hχ hle hs hδ0 hδ1 hwin hd
  have hm : EntryMeasurable fun h : Mat M => psi h (filterFn χ E δ) :=
    entryMeasurable_psi (continuous_filterFn hχ.continuous) (hasCompactSupport_filterFn hs hδ0)
  have hB : 0 ≤ max CC 0 * K ^ 2 * δ := mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) hδ0.le
  refine integral_annealed hc hH (fun h => colv (psi h (filterFn χ E δ))) (measurable_colv hm)
    (fun _ => colv_nonneg _) hB (((ae_good_field (M := M) hlaw).and hlaw.2.2.2.2.2.2).mono fun cf hcf => ?_)
  obtain ⟨-, hint, hbd⟩ := (hC cf hcf.2.1 hcf.2.2 (fun A => psi A) (hcf.1.mono fun A gA => psi_calc gA) 0).2
    χ E δ K hχ hs hδ0 hδ1 hwin (fun i hi θ => hd i (by
      rw [ite_eq_left rfl] at hi
      exact hi) θ)
  have e : ∀ A : Mat M, (M : ℝ)⁻¹ * ∑' x : Site, (1 + Site.norm (x - 0)) ^ (2 * 0) *
      hsNorm (siteBlock M (psi A (filterFn χ E δ)) x 0) ^ 2 = colv (psi A (filterFn χ E δ)) := by
    intro A
    simp only [mul_zero, pow_zero, one_mul]
    exact colv_eq _
  simp only [e] at hint hbd
  refine ⟨hint, hbd.trans ?_⟩
  rw [ite_eq_left trivial]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hδ0.le

/-- **The tails of `T`** (proof of Lemma 20.5), from Lemma 20.4 of order `2m`. -/
lemma tail_bound (hTime : IncrementsTime.Stmt) (hAlg : BorelCalculusAlgebra.Stmt) {μc : Measure Cond} {cstar : ℝ}
    {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep) {margin : ℝ} (hmargin : 0 < margin) (L Kp : ℝ) (m : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ CT : ℝ, 0 ≤ CT ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
        IsProbabilityMeasure P → P.map c = μc → IsConditionalHamiltonian M P c H →
      ∀ (χ : ℝ → ℝ) (E δ : ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Icc (-L) L →
        (∀ i ≤ 2 * m + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ Kp) → 0 < δ → δ ≤ 1 → IsAdmissibleCenter margin χ E δ →
      ∀ (u R : ℝ), 1 ≤ R →
        Integrable (fun w => tailcol R (psi (H w) (kfun χ E δ u))) P ∧
        ∫ w, tailcol R (psi (H w) (kfun χ E δ u)) ∂P ≤ CT * δ *
          min 1 (Real.sqrt (max |u| δ⁻¹) * (Real.sqrt (max |u| δ⁻¹) / R) ^ (2 * (2 * m))) *
            min 1 (|u| * δ) ^ 2 := by
  obtain ⟨M₀, h₀⟩ := hTime μc cstar Rdep hlaw margin L Kp hmargin (2 * m)
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨CT, hT⟩ := h₀ M hM
  refine ⟨max CT 0, le_max_right _ _, ?_⟩
  intro Ω _ P c H hP hc hH χ E δ hχ hs hd hδ0 hδ1 ha u R hR
  have hpsi : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (psi (H w)) :=
    (ae_good_sample hlaw hc hH).mono fun w g => psi_calc g
  obtain ⟨⟨-, hi1, hle1⟩, h2⟩ := hT Ω P c H hP hc hH (fun w => psi (H w)) hpsi χ E δ hχ hs hd hδ0 hδ1 ha u 0 R hR
  set mn := min 1 (Real.sqrt (max |u| δ⁻¹) * (Real.sqrt (max |u| δ⁻¹) / R) ^ (2 * (2 * m))) with hmn
  have hmn0 : 0 ≤ mn := le_min zero_le_one (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hR)) _))
  have mono : ∀ ι2 : ℝ, 0 ≤ ι2 → CT * δ * mn * ι2 ≤ max CT 0 * δ * mn * ι2 := fun ι2 h =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le) hmn0) h
  have hf : Continuous (filterFn χ E δ) := continuous_filterFn hχ.continuous
  have hfb : ∃ C : ℝ, ∀ s, ‖filterFn χ E δ s‖ ≤ C :=
    ⟨Kp, norm_filterFn_le fun θ => by simpa only [iteratedDeriv_zero] using hd 0 (Nat.zero_le _) θ⟩
  by_cases h : |u| ≤ δ⁻¹
  · have h1 : |u| * δ ≤ 1 := (mul_le_mul_of_nonneg_right h hδ0.le).trans_eq (inv_mul_cancel₀ hδ0.ne')
    obtain ⟨-, -, hi2, hle2⟩ := h2 h
    have e : ∀ᵐ w ∂P, tailcol R ((evol (psi (H w)) u - Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ))) •
        ContinuousLinearMap.id ℂ (Hil M)) ∘L psi (H w) (filterFn χ E δ)) =
        tailcol R (psi (H w) (kfun χ E δ u)) := by
      refine hpsi.mono fun w hw => ?_
      have hsh := calc_shifted hAlg hw hf.measurable hfb u (Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ))))
      have ek : kfun χ E δ u = fun s => (esymb u s - Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ)))) *
          filterFn χ E δ s := by
        funext s
        rw [kfun, cphase, ite_eq_left h]
      rw [ek]
      exact congrArg (tailcol R) hsh.symm
    refine ⟨hi2.congr e, ?_⟩
    rw [← integral_congr_ae e]
    refine hle2.trans (le_of_eq_of_le ?_ (mono _ (sq_nonneg _)))
    have ei : min 1 (|u| * δ) ^ 2 = (u * δ) ^ 2 := by
      rw [min_eq_right h1, mul_pow, mul_pow, sq_abs]
    rw [ei]
  · have h1 : 1 ≤ |u| * δ :=
      (inv_mul_cancel₀ hδ0.ne').symm.trans_le (mul_le_mul_of_nonneg_right (le_of_not_ge h) hδ0.le)
    have e : ∀ᵐ w ∂P, tailcol R (evol (psi (H w)) u ∘L psi (H w) (filterFn χ E δ)) =
        tailcol R (psi (H w) (kfun χ E δ u)) := by
      refine hpsi.mono fun w hw => ?_
      have hcm := calc_comp hAlg hw (continuous_esymb u).measurable ⟨1, fun s => (norm_esymb u s).le⟩
        hf.measurable hfb
      have ek : kfun χ E δ u = esymb u * filterFn χ E δ := by
        funext s
        rw [kfun, Pi.mul_apply, cphase, ite_eq_right h, sub_zero]
      rw [ek]
      exact congrArg (tailcol R) hcm
    refine ⟨hi1.congr e, ?_⟩
    rw [← integral_congr_ae e]
    refine hle1.trans (le_of_eq_of_le ?_ (mono _ (sq_nonneg _)))
    rw [min_eq_left h1, one_pow, mul_one]

end QD.IncrementsCharacter
