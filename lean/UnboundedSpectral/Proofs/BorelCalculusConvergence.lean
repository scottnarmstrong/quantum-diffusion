module

public import UnboundedSpectral.Statements.BorelCalculusConvergence
public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusUnique
public import UnboundedSpectral.Proofs.BorelCalculusExists.WeakLimit
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of the continuity of the Borel calculus under bounded pointwise convergence

For a symbol `p` with values in `[0, M]` the operator `T = Φ p` is positive, so `‖T ψ‖² ≤ ‖T‖ ⟪ψ, T ψ⟫ = ‖T‖ ∫ p dμ_ψ`, and
`‖T‖` is bounded in terms of `M` and `‖Φ 1‖`. Hence `Φ p_n ψ → 0` if `p_n → 0` boundedly, by dominated convergence. The difference
`f_n - g` is a combination of four such symbols (the positive and negative parts of its real and imaginary parts), and `Φ` is
linear on bounded Borel symbols since the quadratic forms are. Multiplicativity of the calculus is not used.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace UnboundedSpectral.BorelCalculusConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- `‖T ψ‖² ≤ ‖T‖ ⟪ψ, T ψ⟫` for a positive operator `T`. -/
lemma norm_apply_sq_le_of_nonneg {T : E →L[ℂ] E} (hT : 0 ≤ T) (ψ : E) :
    ‖T ψ‖ ^ 2 ≤ ‖T‖ * (⟪ψ, T ψ⟫_ℂ).re := by
  have hsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have hsq : IsSelfAdjoint (CFC.sqrt T) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul (a := CFC.sqrt T) (b := T) hsa
  rw [hsq.star_eq, CFC.sqrt_mul_sqrt_self T hT] at h
  have e : CFC.sqrt T * T * CFC.sqrt T = T * T := by
    conv_lhs => enter [1, 2]; rw [← CFC.sqrt_mul_sqrt_self T hT]
    rw [← mul_assoc, CFC.sqrt_mul_sqrt_self T hT, mul_assoc, CFC.sqrt_mul_sqrt_self T hT]
  rw [e, ContinuousLinearMap.le_def] at h
  have h2 := h.re_inner_nonneg_right ψ
  have hTT : ⟪ψ, T (T ψ)⟫_ℂ = ⟪T ψ, T ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
  rw [sub_apply, smul_apply, mul_apply_eq_comp, inner_sub_right, hTT, ← Complex.coe_smul,
    inner_smul_right, map_sub, inner_self_eq_norm_sq] at h2
  change 0 ≤ ((‖T‖ : ℂ) * ⟪ψ, T ψ⟫_ℂ).re - ‖T ψ‖ ^ 2 at h2
  rw [Complex.re_ofReal_mul] at h2
  linarith

/-- `Φ p_n ψ → 0` for symbols `p_n` with values in `[0, M]` that tend to `0` pointwise. -/
lemma tendsto_apply_of_nonneg (hΦ : IsBorelCalculus A Φ) (p : ℕ → ℝ → ℝ) (M : ℝ) (hm : ∀ n, Measurable (p n))
    (h0 : ∀ n s, 0 ≤ p n s) (hM : ∀ n s, p n s ≤ M) (hlim : ∀ s, Tendsto (fun n => p n s) atTop (𝓝 0)) (ψ : E) :
    Tendsto (fun n => Φ (fun s => (p n s : ℂ)) ψ) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (h0 0 0).trans (hM 0 0)
  have hnorm : ∀ n s, ‖p n s‖ ≤ M := fun n s => by
    rw [Real.norm_of_nonneg (h0 n s)]; exact hM n s
  have hbdd : ∀ n, ∃ C : ℝ, ∀ s, ‖((p n s : ℝ) : ℂ)‖ ≤ C := fun n =>
    ⟨M, fun s => by rw [Complex.norm_real]; exact hnorm n s⟩
  have hmeas : ∀ n, Measurable (fun s => (p n s : ℂ)) := fun n => Complex.measurable_ofReal.comp (hm n)
  -- the quadratic forms of `T n = Φ (p n)`
  set T : ℕ → E →L[ℂ] E := fun n => Φ (fun s => (p n s : ℂ))
  have hform : ∀ (x : E), ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real Set.univ ≤ ‖Φ 1‖ * ‖x‖ ^ 2 ∧
      (∀ n, ⟪x, T n x⟫_ℂ = ((∫ s, p n s ∂μ : ℝ) : ℂ)) ∧
      Tendsto (fun n => ∫ s, p n s ∂μ) atTop (𝓝 0) := by
    intro x
    obtain ⟨μ, hμ, hint⟩ := hΦ.2 x
    have : IsFiniteMeasure μ := hμ.1
    refine ⟨μ, hμ.1, ?_, fun n => ?_, ?_⟩
    · have h1 := hint 1 measurable_const ⟨1, fun _ => by simp⟩
      simp only [Pi.one_apply, integral_const, Complex.real_smul, mul_one] at h1
      calc μ.real Set.univ = ‖⟪x, Φ 1 x⟫_ℂ‖ := by
            rw [h1, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
        _ ≤ ‖x‖ * ‖Φ 1 x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖Φ 1‖ * ‖x‖) := by gcongr; exact (Φ 1).le_opNorm x
        _ = ‖Φ 1‖ * ‖x‖ ^ 2 := by ring
    · rw [hint _ (hmeas n) (hbdd n), integral_complex_ofReal]
    · have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := p) (f := fun _ => 0) (fun _ => M)
        (fun n => (hm n).aestronglyMeasurable) (integrable_const M) (fun n => ae_of_all _ (hnorm n))
        (ae_of_all _ hlim)
      simpa using h
  have hpos : ∀ n, 0 ≤ T n := fun n => by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    obtain ⟨μ, _, _, hq, _⟩ := hform x
    have e : ⟪T n x, x⟫_ℂ = ((∫ s, p n s ∂μ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hq n, Complex.conj_ofReal]
    rw [e]
    exact ⟨rfl, integral_nonneg (h0 n)⟩
  set K : ℝ := 2 * (M * ‖Φ 1‖)
  have hK : ∀ n, ‖T n‖ ≤ K := fun n => by
    refine BorelCalculusExists.opNorm_le_of_quadratic (by positivity) fun x => ?_
    obtain ⟨μ, _, hmass, hq, _⟩ := hform x
    rw [hq n, Complex.norm_real]
    calc ‖∫ s, p n s ∂μ‖ ≤ M * μ.real Set.univ := norm_integral_le_of_norm_le_const (ae_of_all _ (hnorm n))
      _ ≤ M * (‖Φ 1‖ * ‖x‖ ^ 2) := by gcongr
      _ = M * ‖Φ 1‖ * ‖x‖ ^ 2 := by ring
  obtain ⟨μ, _, _, hq, hto⟩ := hform ψ
  have hsq : Tendsto (fun n => ‖T n ψ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => K * ∫ s, p n s ∂μ) (fun n => sq_nonneg _) (fun n => ?_)
      (by simpa using hto.const_mul K)
    have h := norm_apply_sq_le_of_nonneg (hpos n) ψ
    rw [hq n, Complex.ofReal_re] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hK n) (integral_nonneg (h0 n)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- If `f - g = a - b + i (c - d)` for bounded Borel symbols, the same holds for the operators. -/
lemma calculus_sub_eq (hΦ : IsBorelCalculus A Φ) (f g a b c d : ℝ → ℂ) (C : ℝ)
    (hf : Measurable f) (hg : Measurable g) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (hfC : ∀ s, ‖f s‖ ≤ C) (hgC : ∀ s, ‖g s‖ ≤ C) (haC : ∀ s, ‖a s‖ ≤ C + C)
    (hbC : ∀ s, ‖b s‖ ≤ C + C) (hcC : ∀ s, ‖c s‖ ≤ C + C) (hdC : ∀ s, ‖d s‖ ≤ C + C)
    (h : ∀ s, f s - g s = a s - b s + Complex.I * (c s - d s)) :
    Φ f - Φ g = Φ a - Φ b + Complex.I • (Φ c - Φ d) := by
  have hdiag : ∀ x : E, ⟪x, (Φ f - Φ g) x⟫_ℂ = ⟪x, (Φ a - Φ b + Complex.I • (Φ c - Φ d)) x⟫_ℂ := by
    intro x
    obtain ⟨μ, hμ, hint⟩ := hΦ.2 x
    have : IsFiniteMeasure μ := hμ.1
    have hi : ∀ (u : ℝ → ℂ) (D : ℝ), Measurable u → (∀ s, ‖u s‖ ≤ D) → Integrable u μ := fun u D hu huD =>
      Integrable.of_bound hu.aestronglyMeasurable D (ae_of_all _ huD)
    have hab : Integrable (fun s => a s - b s) μ := (hi a _ ha haC).sub (hi b _ hb hbC)
    have hcd : Integrable (fun s => Complex.I * (c s - d s)) μ :=
      ((hi c _ hc hcC).sub (hi d _ hd hdC)).const_mul _
    simp only [add_apply, sub_apply, smul_apply, inner_add_right, inner_sub_right, inner_smul_right]
    rw [hint f hf ⟨C, hfC⟩, hint g hg ⟨C, hgC⟩, hint a ha ⟨_, haC⟩, hint b hb ⟨_, hbC⟩, hint c hc ⟨_, hcC⟩,
      hint d hd ⟨_, hdC⟩, ← integral_sub (hi f _ hf hfC) (hi g _ hg hgC), ← integral_sub (hi a _ ha haC) (hi b _ hb hbC),
      ← integral_sub (hi c _ hc hcC) (hi d _ hd hdC), ← integral_const_mul, ← integral_add hab hcd]
    exact integral_congr_ae (ae_of_all _ h)
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun x => ?_)
  rw [← inner_conj_symm, ← inner_conj_symm (((Φ a - Φ b + Complex.I • (Φ c - Φ d) : E →L[ℂ] E) : E →ₗ[ℂ] E) x)]
  exact congrArg (starRingEnd ℂ) (hdiag x)

/-- Bounded pointwise convergence of the symbols gives strong convergence of the operators. -/
theorem proof : UnboundedSpectral.BorelCalculusExists.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    UnboundedSpectral.BorelCalculusConvergence.Stmt := by
  intro _ _ E _ _ _ A Φ hΦ f g C hf hfC hlim ψ
  have hg : Measurable g := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)
  have hgC : ∀ s, ‖g s‖ ≤ C := fun s => le_of_tendsto' (hlim s).norm fun n => hfC n s
  have hC : 0 ≤ C := (norm_nonneg _).trans (hgC 0)
  -- the four nonnegative parts of `f n - g`
  have part : ∀ q : ℂ → ℝ, Continuous q → q 0 = 0 → (∀ z, |q z| ≤ ‖z‖) →
      (∀ n, Measurable (fun s => ((max (q (f n s - g s)) 0 : ℝ) : ℂ))) ∧
      (∀ n s, ‖((max (q (f n s - g s)) 0 : ℝ) : ℂ)‖ ≤ C + C) ∧
      Tendsto (fun n => Φ (fun s => ((max (q (f n s - g s)) 0 : ℝ) : ℂ)) ψ) atTop (𝓝 0) := by
    intro q hq hq0 hqle
    have hm : ∀ n, Measurable (fun s => max (q (f n s - g s)) 0) := fun n =>
      (hq.measurable.comp ((hf n).sub hg)).max measurable_const
    have hle : ∀ n s, max (q (f n s - g s)) 0 ≤ C + C := fun n s =>
      max_le ((le_abs_self _).trans ((hqle _).trans ((norm_sub_le _ _).trans (add_le_add (hfC n s) (hgC s)))))
        (add_nonneg hC hC)
    refine ⟨fun n => Complex.measurable_ofReal.comp (hm n), fun n s => ?_,
      tendsto_apply_of_nonneg hΦ _ (C + C) hm (fun _ _ => le_max_right _ _) hle (fun s => ?_) ψ⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      exact hle n s
    · have h := ((hq.tendsto _).comp ((hlim s).sub_const (g s))).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa [hq0, Function.comp_def] using h
  obtain ⟨ma, ba, ta⟩ := part (fun z => z.re) Complex.continuous_re rfl Complex.abs_re_le_norm
  obtain ⟨mb, bb, tb⟩ := part (fun z => -z.re) Complex.continuous_re.neg (by simp)
    (fun z => by rw [abs_neg]; exact Complex.abs_re_le_norm z)
  obtain ⟨mc, bc, tc⟩ := part (fun z => z.im) Complex.continuous_im rfl Complex.abs_im_le_norm
  obtain ⟨md, bd, td⟩ := part (fun z => -z.im) Complex.continuous_im.neg (by simp)
    (fun z => by rw [abs_neg]; exact Complex.abs_im_le_norm z)
  have hsum := (ta.sub tb).add ((tc.sub td).const_smul Complex.I)
  simp only [sub_zero, smul_zero, add_zero] at hsum
  rw [← tendsto_sub_nhds_zero_iff]
  refine hsum.congr fun n => ?_
  have h := calculus_sub_eq hΦ (f n) g _ _ _ _ C (hf n) hg (ma n) (mb n) (mc n) (md n) (hfC n) hgC (ba n) (bb n)
    (bc n) (bd n) (fun s => by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self,
        max_zero_sub_max_neg_zero_eq_self, mul_comm, Complex.re_add_im])
  exact (DFunLike.congr_fun h ψ).symm

end UnboundedSpectral.BorelCalculusConvergence
