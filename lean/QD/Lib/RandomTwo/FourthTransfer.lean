module

public import QD.Lib.RandomTwo.Weight
public import QD.Lib.RandomTwo.FourierRep
public import QD.Lib.RandomTwo.StepOne
public import QD.Lib.RandomTwo.Sandwich
public import UnboundedSpectral.Statements.BorelCalculusFourier

/-!
# Step 2 of clause (iii): transfer of the fourth-moment bound to `F(H)ψ`

proof of Theorem 1: "We transfer (4.5) to `φ = F(H)ψ` … With `F̂` and `FF₀ = F`, the
spectral theorem gives `e^{-isH}φ = (2π)⁻¹ ∫ F̂(a) e^{-i(s-a)H}F₀(H)ψ da`. We write `ψ` as the sum of its finitely many
components `P_yψ`. Minkowski's inequality …, applied first with the weight restricted to `|x| ≤ L` and then with `L → ∞`, and
the bound `1 + |s-a| ≤ (1+|s|)(1+|a|)`". The spectral-theorem step is `UnboundedSpectral.BorelCalculusFourier.Stmt`.
-/

@[expose] public section

open MeasureTheory Filter UnboundedSpectral
open scoped ContDiff

namespace QD.Lib.RandomTwo

variable {M : ℕ}

theorem eq_sum_siteProjection {ψ : Hil M} (hψ : ψ ∈ finSupp M) :
    ∃ S : Finset Site, ψ = ∑ y ∈ S, siteProjection M y ψ := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_of_mem_finSupp hψ
  refine ⟨S.image Prod.fst, ?_⟩
  ext a
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp_rw [siteProjection_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · refine hS a fun ha => h (Finset.mem_image_of_mem _ ha)

/-- Minkowski's inequality for an operator applied to a Bochner integral. -/
theorem norm_clm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (f : ℝ → E) : ‖A (∫ a, f a)‖ ≤ ∫ a, ‖A (f a)‖ := by
  by_cases hf : Integrable f
  · rw [← A.integral_comp_comm hf]
    exact norm_integral_le_integral_norm _
  · rw [integral_undef hf, map_zero, norm_zero]
    exact integral_nonneg fun a => norm_nonneg _

theorem one_add_abs_le (a s : ℝ) : 1 + |a| ≤ (1 + |s|) * (1 + |a - s|) := by
  have h : |a| ≤ |s| + |a - s| := by
    calc |a| = |s + (a - s)| := by ring_nf
      _ ≤ |s| + |a - s| := abs_add_le _ _
  nlinarith [abs_nonneg s, abs_nonneg (a - s)]

/-- **Step 2** (proof of Theorem 1): the fourth-moment bound for `e^{-isH}F₀(H)w`, `w` supported at one site `y`, in its
truncated
form `‖wOp L e^{-isH}F₀(H)P_y v‖ ≤ K(1+|y|)²(1+|s|)‖P_y v‖`, transfers to `e^{-isH}F(H)ψ` for smooth compactly supported `F`
with `F F₀ = F` and finitely supported `ψ`. -/
theorem fourth_transfer (hAlg : BorelCalculusAlgebra.Stmt) (hFour : BorelCalculusFourier.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ)
    {F₀ : ℝ → ℂ} (hF₀m : Measurable F₀) (hF₀b : ∃ C : ℝ, ∀ s, ‖F₀ s‖ ≤ C)
    {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hFF : ∀ s, F s * F₀ s = F s)
    {K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ L : ℝ, 0 < L → ∀ (a : ℝ) (y : Site) (v : Hil M),
      ‖wOp M L (evol Φ a (Φ F₀ (siteProjection M y v)))‖ ≤
        K * (1 + Site.norm y) ^ 2 * (1 + |a|) * ‖siteProjection M y v‖)
    {ψ : Hil M} (hψ : ψ ∈ finSupp M) :
    ∃ C : ℝ, ∀ s : ℝ, Summable (fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x (evol Φ s (Φ F ψ))‖ ^ 2) ∧
      ∑' x : Site, Site.norm x ^ 4 * ‖siteProjection M x (evol Φ s (Φ F ψ))‖ ^ 2 ≤ C * (1 + |s|) ^ 2 := by
  obtain ⟨g, hg, hg1, hrep⟩ := exists_fourier_rep hF hFc
  obtain ⟨S, hS⟩ := eq_sum_siteProjection hψ
  set B := ∑ y ∈ S, (1 + Site.norm y) ^ 2 * ‖siteProjection M y ψ‖
  set Ig := ∫ b, (1 + |b|) * ‖g b‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun y _ => by positivity
  have hIg : 0 ≤ Ig := integral_nonneg fun b => by positivity
  have hA := hAlg (Hil M) T Φ hΦ
  have hFm : Measurable F := hF.continuous.measurable
  have hFb : ∃ C : ℝ, ∀ t, ‖F t‖ ≤ C := hF.continuous.bounded_above_of_compact_support hFc
  have hsum : Φ F₀ ψ = ∑ y ∈ S, Φ F₀ (siteProjection M y ψ) := by
    conv_lhs => rw [hS]
    exact map_sum _ _ _
  have hpt : ∀ L : ℝ, 0 < L → ∀ a : ℝ, ‖wOp M L (evol Φ a (Φ F₀ ψ))‖ ≤ K * (1 + |a|) * B := by
    intro L hL a
    rw [hsum, map_sum, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (h1 L hL a y ψ).trans (le_of_eq (by ring)))
  have hbound : ∀ s L : ℝ, 0 < L → ‖wOp M L (evol Φ s (Φ F ψ))‖ ≤ K * B * Ig * (1 + |s|) := by
    intro s L hL
    set es : ℝ → ℂ := fun t => Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ)))
    have hem : Measurable es := measurable_expPhase s
    have heb : ∃ C : ℝ, ∀ t, ‖es t‖ ≤ C := ⟨1, norm_expPhase_le s⟩
    have hesFm : Measurable (es * F) := hem.mul hFm
    have hesFb : ∃ C : ℝ, ∀ t, ‖(es * F) t‖ ≤ C := by
      obtain ⟨C, hC⟩ := hFb
      refine ⟨1 * C, fun t => ?_⟩
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (norm_expPhase_le s t) (hC t) (norm_nonneg _) zero_le_one
    have hrepr : evol Φ s (Φ F ψ) = ∫ a, g (a - s) • evol Φ a (Φ F₀ ψ) := by
      have e1 : evol Φ s (Φ F ψ) = Φ (es * F) ψ := by
        rw [(hA.2 es F hem heb hFm hFb).2.2.1]
        rfl
      have e2 : es * F = es * F * F₀ := funext fun t => by simp only [Pi.mul_apply]; rw [mul_assoc, hFF]
      have e3 : es * F = fun t : ℝ => ∫ a, g (a - s) * Complex.exp (-(Complex.I * (a : ℂ) * (t : ℂ))) :=
        funext fun t => fourier_rep_shift hrep s t
      rw [e1, e2, (hA.2 (es * F) F₀ hesFm hesFb hF₀m hF₀b).2.2.1]
      change Φ (es * F) (Φ F₀ ψ) = _
      rw [e3]
      exact hFour (Hil M) T Φ hΦ (fun a => g (a - s)) (hg.comp_sub_right s) (Φ F₀ ψ)
    rw [hrepr]
    calc ‖wOp M L (∫ a, g (a - s) • evol Φ a (Φ F₀ ψ))‖
        ≤ ∫ a, ‖wOp M L (g (a - s) • evol Φ a (Φ F₀ ψ))‖ := norm_clm_integral_le _ _
      _ ≤ ∫ a, K * B * (1 + |s|) * ((1 + |a - s|) * ‖g (a - s)‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun a => norm_nonneg _)
            ((hg1.comp_sub_right s).const_mul _) (Eventually.of_forall fun a => ?_)
          dsimp only
          rw [map_smul, norm_smul]
          calc ‖g (a - s)‖ * ‖wOp M L (evol Φ a (Φ F₀ ψ))‖ ≤ ‖g (a - s)‖ * (K * (1 + |a|) * B) :=
                mul_le_mul_of_nonneg_left (hpt L hL a) (norm_nonneg _)
            _ ≤ ‖g (a - s)‖ * (K * ((1 + |s|) * (1 + |a - s|)) * B) := by
                gcongr
                exact one_add_abs_le a s
            _ = K * B * (1 + |s|) * ((1 + |a - s|) * ‖g (a - s)‖) := by ring
      _ = K * B * Ig * (1 + |s|) := by
          rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun b : ℝ => (1 + |b|) * ‖g b‖) s]
          ring
  refine ⟨(K * B * Ig) ^ 2, fun s => ?_⟩
  obtain ⟨h3, h4⟩ := summable_of_wOp (hbound s)
  exact ⟨h3, h4.trans (le_of_eq (by ring))⟩

end QD.Lib.RandomTwo
