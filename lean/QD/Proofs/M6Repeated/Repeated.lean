module

public import QD.Proofs.M6Repeated.Kernel
public import QD.Proofs.M6Repeated.Duhamel

/-!
# Lemma 10.6: the entrywise bound of `Z = X⁺⁺ - K⁺⁺` from the forcing error (proof of Lemma 10.6)

Pathwise: from the identity of `Duhamel.lean`, `|Ξ| ≤ 1 + S`, the stopping bound `|Z_u| ≤ θ g_u`, the convolution bound
`g_u * g_u ≤ a(u) F`, the forcing bound `|E_u| ≤ ε F` and the kernel of `Ξ_s⁻¹` (`Kernel.lean`):
`|Z_s| ≤ C (ε + θ² ∫_0^s a) F`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Entrywise absolute values. -/
noncomputable def absM (A : Matrix Λ Λ ℂ) : Matrix Λ Λ ℝ := fun x y => ‖A x y‖

lemma absM_mul_le (A B : Matrix Λ Λ ℂ) (x y : Λ) : ‖(A * B) x y‖ ≤ (absM A * absM B) x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => (norm_mul _ _).le)

/-- The entrywise absolute value of a triple product. -/
lemma absM_mul3_le (A B C : Matrix Λ Λ ℂ) (x y : Λ) : ‖(A * B * C) x y‖ ≤ (absM A * absM B * absM C) x y := by
  refine (absM_mul_le (A * B) C x y).trans ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (absM_mul_le A B x v) (norm_nonneg _)

/-- **The sandwich bound**: `L N R ≤ κκ'c F` from `N ≤ cF`, `LF ≤ κF`, `FR ≤ κ'F`. -/
lemma sandwich {L N R : Matrix Λ Λ ℝ} {F : Λ → Λ → ℝ} {c κ κ' : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hN : ∀ x y, N x y ≤ c * F x y) (hL0 : ∀ x y, 0 ≤ L x y) (hR0 : ∀ x y, 0 ≤ R x y)
    (hL : ∀ x y, ∑ u, L x u * F u y ≤ κ * F x y) (hR : ∀ x y, ∑ u, F x u * R u y ≤ κ' * F x y) (x y : Λ) :
    (L * N * R) x y ≤ κ * κ' * c * F x y := by
  have h1 : ∀ v, (L * N) x v ≤ c * κ * F x v := fun v => by
    rw [Matrix.mul_apply]
    calc ∑ u, L x u * N u v ≤ ∑ u, L x u * (c * F u v) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hN u v) (hL0 x u)
      _ = c * ∑ u, L x u * F u v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ c * (κ * F x v) := mul_le_mul_of_nonneg_left (hL x v) hc
      _ = c * κ * F x v := by ring
  rw [Matrix.mul_apply]
  calc ∑ v, (L * N) x v * R v y ≤ ∑ v, c * κ * F x v * R v y :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h1 v) (hR0 v y)
    _ = c * κ * ∑ v, F x v * R v y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * κ * (κ' * F x y) := mul_le_mul_of_nonneg_left (hR x y) (mul_nonneg hc hκ)
    _ = κ * κ' * c * F x y := by ring

lemma absM_cplx {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) : absM (cplx S) = S := by
  ext x y
  simp [absM, cplx, abs_of_nonneg (hS.nonneg x y)]

/-- The walk acting on the right. -/
lemma walk_right_le {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {p : ℝ} (hp : 0 ≤ p) {f : Λ → Λ → ℝ}
    (hf0 : ∀ x y, 0 < f x y) (hfs : ∀ x y, f x y = f y x)
    (hfr : ∀ x u y, f u y ≤ (1 + (supDist x.1 u.1 : ℝ)) ^ p * f x y) (x y : Λ) :
    ∑ u, f x u * S u y ≤ 2 ^ p * f x y := by
  calc ∑ u, f x u * S u y = ∑ u, S y u * f u x :=
        Finset.sum_congr rfl fun u _ => by rw [hfs x u, hS.symm u y, mul_comm]
    _ ≤ 2 ^ p * f y x := walk_left_le hS hp hf0 hfr y x
    _ = 2 ^ p * f x y := by rw [hfs]

/-- **The repeated parameter, pathwise.** -/
theorem repeated_bound {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (S : Matrix Λ Λ ℝ), WalkFacts S → ∀ (μ : ℂ) (s : ℝ), 0 ≤ s → s ≤ 1 → ‖μ‖ ≤ 1 →
    (∀ u ∈ Icc 0 s, ‖(u : ℂ) * μ‖ ≤ 1 ∧ ((u : ℂ) * μ).re ≤ 1 - δ) →
    ∀ X K : ℝ → Matrix Λ Λ ℂ, ContinuousOn X (Icc 0 s) →
    (∀ u ∈ Icc 0 s, xi μ (cplx S) u * K u = μ • 1 ∧ K u * xi μ (cplx S) u = μ • 1) →
    ∀ (F : Λ → Λ → ℝ) (g : ℝ → Λ → Λ → ℝ) (a : ℝ → ℝ) (ε θ A : ℝ), 0 ≤ ε → 0 ≤ θ →
    (∀ x y, 0 < F x y) → (∀ x y, F x y = F y x) →
    (∀ x u y, F u y ≤ (1 + (supDist x.1 u.1 : ℝ)) ^ p * F x y) →
    (∀ u ∈ Icc 0 s, (∀ x y, 0 < g u x y) ∧ (∀ x y, g u x y = g u y x) ∧
      ∀ x v y, g u v y ≤ (1 + (supDist x.1 v.1 : ℝ)) ^ p * g u x y) →
    (∀ u ∈ Icc 0 s, ∀ x y, ∑ v, g u x v * g u v y ≤ a u * F x y) →
    (∀ u, 0 ≤ a u) → IntervalIntegrable a volume 0 s → ∫ u in (0 : ℝ)..s, a u ≤ A →
    (∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - μ • 1 - ∫ v in (0 : ℝ)..u, X v * cplx S * X v) x y‖ ≤ ε * F x y) →
    (∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - K u) x y‖ ≤ θ * g u x y) →
    ∀ x y, ‖(X s - K s) x y‖ ≤ C * (ε + θ ^ 2 * A) * F x y := by
  obtain ⟨β, hβ, hker⟩ := xi_kernel hδ hp
  set κ : ℝ := 1 + 2 ^ p with hκdef
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos _
  have hκ : 0 ≤ κ := by positivity
  set C₀ : ℝ := κ ^ 2 + 2 * 2 ^ p * κ + κ ^ 2 * 2 ^ p with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨β * β * C₀, by positivity, ?_⟩
  intro Λ S hS μ s hs0 hs1 hμ hw X K hX hK F g a ε θ A hε hθ hF0 hFs hFr hg hconv ha0 hai hA hE hZ
  set Sc := cplx S with hSc
  have hk : ∀ u ∈ Icc 0 s, _ := fun u hu => hker Λ S hS ((u : ℂ) * μ) (hw u hu).1 (hw u hu).2 F hF0 hFs hFr
  obtain ⟨hint, hid⟩ := xi_identity μ Sc hs0 hX hK
  set E : ℝ → Matrix Λ Λ ℂ := fun u => X u - μ • 1 - ∫ v in (0 : ℝ)..u, X v * Sc * X v with hEdef
  set Z : ℝ → Matrix Λ Λ ℂ := fun u => X u - K u with hZdef
  set Φ : ℝ → Matrix Λ Λ ℂ := fun u => xi μ Sc u * Z u * Sc * Z u * xi μ Sc u + μ • (Sc * E u * xi μ Sc u) +
    μ • (xi μ Sc u * E u * Sc) with hΦ
  have hxi : ∀ u, xi μ Sc u = 1 - ((u : ℂ) * μ) • cplx S := fun u => rfl
  have hS0 : ∀ x y, 0 ≤ S x y := hS.nonneg
  have habs0 : ∀ (B : Matrix Λ Λ ℂ) x y, 0 ≤ absM B x y := fun B x y => norm_nonneg _
  have hEle : ∀ u ∈ Icc 0 s, ∀ x y, absM (E u) x y ≤ ε * F x y := hE
  -- the integrand
  have hΦle : ∀ u ∈ Icc 0 s, ∀ x y, ‖Φ u x y‖ ≤ (2 * 2 ^ p * κ * ε + κ ^ 2 * 2 ^ p * θ ^ 2 * a u) * F x y := by
    intro u hu x y
    have hXl : ∀ x y, ∑ v, absM (xi μ Sc u) x v * F v y ≤ κ * F x y := fun x y => ((hk u hu).2 x y).1
    have hXr : ∀ x y, ∑ v, F x v * absM (xi μ Sc u) v y ≤ κ * F x y := fun x y => ((hk u hu).2 x y).2.1
    have hT2 : ‖(Sc * E u * xi μ Sc u) x y‖ ≤ 2 ^ p * κ * ε * F x y := by
      refine (absM_mul3_le _ _ _ x y).trans ?_
      rw [absM_cplx hS]
      exact sandwich hε h2p.le (hEle u hu) hS0 (habs0 _) (walk_left_le hS hp hF0 hFr) hXr x y
    have hT3 : ‖(xi μ Sc u * E u * Sc) x y‖ ≤ κ * 2 ^ p * ε * F x y := by
      refine (absM_mul3_le _ _ _ x y).trans ?_
      rw [absM_cplx hS]
      exact sandwich hε hκ (hEle u hu) (habs0 _) hS0 hXl (walk_right_le hS hp hF0 hFs hFr) x y
    obtain ⟨hg0, hgs, hgr⟩ := hg u hu
    have hN : ∀ x y, absM (Z u * Sc * Z u) x y ≤ θ ^ 2 * 2 ^ p * a u * F x y := by
      intro x' y'
      refine (absM_mul3_le _ _ _ x' y').trans ?_
      rw [absM_cplx hS]
      have h1 : ∀ c, (absM (Z u) * S) x' c ≤ θ * 2 ^ p * g u x' c := by
        intro c
        rw [Matrix.mul_apply]
        calc ∑ b, absM (Z u) x' b * S b c ≤ ∑ b, θ * (g u x' b * S b c) :=
              Finset.sum_le_sum fun b _ => by
                have := mul_le_mul_of_nonneg_right (hZ u hu x' b) (hS0 b c)
                change ‖Z u x' b‖ * S b c ≤ _
                linarith
          _ = θ * ∑ b, g u x' b * S b c := by rw [Finset.mul_sum]
          _ ≤ θ * (2 ^ p * g u x' c) :=
              mul_le_mul_of_nonneg_left (walk_right_le hS hp hg0 hgs hgr x' c) hθ
          _ = θ * 2 ^ p * g u x' c := by ring
      rw [Matrix.mul_apply]
      calc ∑ c, (absM (Z u) * S) x' c * absM (Z u) c y' ≤ ∑ c, θ * 2 ^ p * g u x' c * (θ * g u c y') :=
            Finset.sum_le_sum fun c _ => mul_le_mul (h1 c) (hZ u hu c y') (norm_nonneg _)
              (mul_nonneg (mul_nonneg hθ h2p.le) (hg0 x' c).le)
        _ = θ ^ 2 * 2 ^ p * ∑ c, g u x' c * g u c y' := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by ring
        _ ≤ θ ^ 2 * 2 ^ p * (a u * F x' y') :=
            mul_le_mul_of_nonneg_left (hconv u hu x' y') (by positivity)
        _ = θ ^ 2 * 2 ^ p * a u * F x' y' := by ring
    have hT1 : ‖(xi μ Sc u * Z u * Sc * Z u * xi μ Sc u) x y‖ ≤ κ * κ * (θ ^ 2 * 2 ^ p * a u) * F x y := by
      have e : xi μ Sc u * Z u * Sc * Z u * xi μ Sc u = xi μ Sc u * (Z u * Sc * Z u) * xi μ Sc u := by
        simp only [mul_assoc]
      rw [e]
      refine (absM_mul3_le _ _ _ x y).trans ?_
      exact sandwich (by have := ha0 u; positivity) hκ hN (habs0 _) (habs0 _) hXl hXr x y
    have hsm : ∀ B : Matrix Λ Λ ℂ, ‖(μ • B) x y‖ ≤ ‖B x y‖ := fun B => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hμ
    simp only [hΦ, Matrix.add_apply]
    refine (norm_add₃_le).trans ?_
    have := hsm (Sc * E u * xi μ Sc u)
    have := hsm (xi μ Sc u * E u * Sc)
    have hF := (hF0 x y).le
    nlinarith
  -- the integral
  have hIle : ∀ x y, ‖(∫ u in (0 : ℝ)..s, Φ u) x y‖ ≤
      (2 * 2 ^ p * κ * ε + κ ^ 2 * 2 ^ p * θ ^ 2 * A) * F x y := by
    intro x y
    have hint_e : (∫ u in (0 : ℝ)..s, Φ u) x y = ∫ u in (0 : ℝ)..s, Φ u x y := by
      have := (QD.Lib.Moment.entryCLM x y).intervalIntegral_comp_comm hint
      simp only [QD.Lib.Moment.entryCLM_apply] at this
      exact this.symm
    have hbi : IntervalIntegrable (fun u => (2 * 2 ^ p * κ * ε + κ ^ 2 * 2 ^ p * θ ^ 2 * a u) * F x y) volume 0 s :=
      ((intervalIntegrable_const).add (hai.const_mul _)).mul_const _
    rw [hint_e]
    refine (intervalIntegral.norm_integral_le_of_norm_le hs0
      (Filter.Eventually.of_forall fun u hu => hΦle u ⟨hu.1.le, hu.2⟩ x y) hbi).trans ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add intervalIntegrable_const
      (hai.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hF0 x y).le
    have h1 : (s - 0) * (2 * 2 ^ p * κ * ε) ≤ 2 * 2 ^ p * κ * ε :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ κ ^ 2 * 2 ^ p * θ ^ 2 by positivity)
    linarith
  -- `Ξ_s Z_s Ξ_s`
  have hs : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have hU : IsUnit (xi μ Sc s) := (hk s hs).1
  have hXl : ∀ x y, ∑ v, absM (xi μ Sc s) x v * F v y ≤ κ * F x y := fun x y => ((hk s hs).2 x y).1
  have hXr : ∀ x y, ∑ v, F x v * absM (xi μ Sc s) v y ≤ κ * F x y := fun x y => ((hk s hs).2 x y).2.1
  have hIl : ∀ x y, ∑ v, absM (xi μ Sc s)⁻¹ x v * F v y ≤ β * F x y := fun x y => ((hk s hs).2 x y).2.2.1
  have hIr : ∀ x y, ∑ v, F x v * absM (xi μ Sc s)⁻¹ v y ≤ β * F x y := fun x y => ((hk s hs).2 x y).2.2.2
  set c₂ : ℝ := κ ^ 2 * ε + (2 * 2 ^ p * κ * ε + κ ^ 2 * 2 ^ p * θ ^ 2 * A) with hc₂
  have hmid : ∀ x y, absM (xi μ Sc s * Z s * xi μ Sc s) x y ≤ c₂ * F x y := by
    intro x' y'
    change ‖(xi μ Sc s * Z s * xi μ Sc s) x' y'‖ ≤ _
    rw [hid, Matrix.add_apply]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(xi μ Sc s * E s * xi μ Sc s) x' y'‖ ≤ κ * κ * ε * F x' y' :=
      (absM_mul3_le _ _ _ x' y').trans
        (sandwich hε hκ (hEle s ⟨hs0, le_rfl⟩) (habs0 _) (habs0 _) hXl hXr x' y')
    have h2 := hIle x' y'
    have h3 : c₂ * F x' y' = κ * κ * ε * F x' y' + (2 * 2 ^ p * κ * ε + κ ^ 2 * 2 ^ p * θ ^ 2 * A) * F x' y' := by
      rw [hc₂]
      ring
    linarith
  have hZs : Z s = (xi μ Sc s)⁻¹ * (xi μ Sc s * Z s * xi μ Sc s) * (xi μ Sc s)⁻¹ := by
    have h1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
    have h2 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
    rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h2, mul_one]
  have hc₂0 : 0 ≤ c₂ := by
    have hA0 : 0 ≤ A := (intervalIntegral.integral_nonneg (μ := volume) hs0 fun u _ => ha0 u).trans hA
    positivity
  intro x y
  change ‖Z s x y‖ ≤ _
  rw [hZs]
  refine (absM_mul3_le _ _ _ x y).trans ((sandwich hc₂0 hβ.le hmid (habs0 _) (habs0 _) hIl hIr x y).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (hF0 x y).le
  have hA0 : 0 ≤ A := (intervalIntegral.integral_nonneg (μ := volume) hs0 fun u _ => ha0 u).trans hA
  have h4 : c₂ ≤ C₀ * (ε + θ ^ 2 * A) := by
    rw [hc₂, hC₀]
    have h5 : 0 ≤ κ ^ 2 * 2 ^ p * θ ^ 2 * A := by positivity
    have h6 : 0 ≤ (κ ^ 2 + 2 * 2 ^ p * κ) * (θ ^ 2 * A) := by positivity
    have h7 : 0 ≤ κ ^ 2 * 2 ^ p * ε := by positivity
    nlinarith
  calc β * β * c₂ ≤ β * β * (C₀ * (ε + θ ^ 2 * A)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = β * β * C₀ * (ε + θ ^ 2 * A) := by ring

end QD.M6Repeated
