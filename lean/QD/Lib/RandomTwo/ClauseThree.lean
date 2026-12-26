module

public import QD.Lib.RandomTwo.MomentLimit
public import QD.Lib.RandomTwo.FourthStep
public import QD.Lib.RandomTwo.FourthTransfer
public import QD.Lib.RandomTwo.Choices
public import QD.Lib.RandomTwo.BorelCantelli
public import QD.Statements.P1.Preparations
public import UnboundedSpectral.Statements.BorelCalculusUnique

/-!
# Clause (iii) of Theorem 2, almost surely

proof of Theorem 1. Step 1: Proposition 3.8 on `[a, b + δ₀]` with `χ = θ`, `l = 0` and width `δ₀`,
Borel–Cantelli over integers `n` (`fourth_step`). Step 2: Fourier transfer to `F(H)ψ` (`fourth_transfer`). Step 3: clause (ii)
and `WeakMomentConvergence` (`moment_limit`). Every calculus agrees with the chosen family `Φ₀ w` (`BorelCalculusUnique`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Lib.RandomTwo

theorem cutF0_one_of_mem {a b δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    cutF0 a δ ⌈2 * (b - a) / δ⌉₊ s = 1 := by
  refine cutF0_one hδ _ ⟨hs.1, ?_⟩
  have h := Nat.le_ceil (2 * (b - a) / δ)
  rw [div_le_iff₀ hδ] at h
  nlinarith [hs.2]

theorem energy_mem {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b) {k : ℕ} (hk : k ∈ Finset.range (⌈2 * (b - a) / δ⌉₊ + 1)) :
    energy a δ k ∈ Set.Icc a (b + δ) := by
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have h1 : (k : ℝ) ≤ ⌈2 * (b - a) / δ⌉₊ := by exact_mod_cast hk
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (b - a) / δ)
  have h3 : (k : ℝ) * δ < (2 * (b - a) / δ + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
  rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at h3
  constructor
  · simp only [energy]
    have : 0 ≤ (k : ℝ) * δ / 2 := by positivity
    linarith
  · simp only [energy]
    linarith

/-- **Clause (iii) of Theorem 2, almost surely, for every calculus** (proof of Theorem 1), given clause (ii) almost
surely, a
chosen almost sure family of calculi `Φ₀`, and a measurable positive semidefinite `D` which is the diffusion matrix on
`[a - δ₀, b + 2δ₀]`. -/
theorem clause_three (hPrep : QD.Preparations.Stmt) (hAlg : BorelCalculusAlgebra.Stmt)
    (hFour : BorelCalculusFourier.Stmt) (hUni : UnitaryGroup.Stmt) (hUnq : BorelCalculusUnique.Stmt)
    (hWMC : QD.WeakMomentConvergence.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ} (hμ : IsAdmissibleLaw μc cstar R)
    {a b δ₀ : ℝ} (ha : -2 < a) (hab : a ≤ b) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) (h3 : -2 < a - 3 * δ₀)
    (h4 : b + δ₀ + 3 * δ₀ < 2) :
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Measurable D → (∀ s, (D s).PosSemidef) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
        P.map cf = μc → IsConditionalHamiltonian M P cf H →
        ∀ Φ₀ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ₀ w)) →
        (∀ s ∈ Set.Icc (a - δ₀) (b + δ₀ + δ₀), IsDiffusionMatrix P Φ₀ s (D s)) →
        (∀ᵐ w ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          ∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D)) →
        ∀ᵐ w ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          ∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
            ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
              (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
              Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
                (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ s in Set.Icc a b, 2 * (D s).trace ∂μ)) := by
  have hP0 := hPrep μc cstar R hμ a (b + δ₀) ha (by linarith) (by linarith) theta contDiff_theta
    tsupport_theta theta_ne_zero 0 δ₀ hδ₀ hδ₁ h3 h4
  obtain ⟨_c, _C0, M₀, _hc, _hC0, CM, hP⟩ := hP0
  refine ⟨M₀, fun M hM D hDm hpsd Ω _ P _ cf H hmap hcond Φ₀ hΦ₀ hDiff hcl2 => ?_⟩
  obtain ⟨r₀, hr₀⟩ := hP M hM
  have hbad := fun r (hr : r₀ ≤ r) => hr₀ r hr Ω P cf H hmap hcond Φ₀ hΦ₀ D hDiff
  set N : ℕ := ⌈2 * (b - a) / δ₀⌉₊
  set C : ℝ := max (CM M) 0
  have hC : 0 ≤ C := le_max_right _ _
  filter_upwards [hΦ₀, hcl2, ae_eventually_notMem_of_rpow hbad] with w hΦw hcl hgood
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hgood.and (eventually_ge_atTop (⌈δ₀⁻¹⌉₊ + 1)))
  have hgood' : ∀ n : ℕ, n₀ ≤ n → ∀ k ∈ Finset.range (N + 1), ∀ y : Site, Site.norm y ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∀ u : Hil M, IsLocalPreparation M 0 y u → 0 < filterMass (Φ₀ w) theta (energy a δ₀ k) δ₀ u ∧
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw (Φ₀ w) theta (energy a δ₀ k) δ₀ n t u) ≤ ENNReal.ofReal C := by
    intro n hn k hk y hy t ht u hu
    obtain ⟨hn1, hn2⟩ := hn₀ n hn
    have hn' := not_not.1 hn1
    have hδn : δ₀ ∈ Set.Icc ((n : ℝ) ^ 2)⁻¹ δ₀ := by
      refine ⟨?_, le_rfl⟩
      have h1 : δ₀⁻¹ ≤ n := by
        have := Nat.le_ceil δ₀⁻¹
        have h' : ((⌈δ₀⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
        push_cast at h'
        linarith
      have hn0 : (1 : ℝ) ≤ n := by
        have : (1 : ℝ) ≤ δ₀⁻¹ := one_le_inv₀ hδ₀ |>.2 hδ₁
        linarith
      rw [inv_le_comm₀ (by positivity) hδ₀]
      nlinarith
    obtain ⟨hZ, h4', -⟩ := hn' (energy a δ₀ k) (energy_mem hδ₀ hab hk) δ₀ hδn y hy t ht u hu
    exact ⟨hZ, h4'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  obtain ⟨K, hK, hstep⟩ := fourth_step hAlg hΦw N hC n₀ hgood'
  intro Φ hΦ F hF hFs ψ hψ μ hμ'
  have hagree : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Φ₀ w f :=
    fun f hf hb => (hUnq _ _ (Φ₀ w) hΦw f hf hb).1 Φ hΦ
  have hFc : HasCompactSupport F :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) (hFs.trans Set.Ioo_subset_Icc_self)
  have hFm : Measurable F := hF.continuous.measurable
  have hFb : ∃ C : ℝ, ∀ s, ‖F s‖ ≤ C := hF.continuous.bounded_above_of_compact_support hFc
  have hFF : ∀ s, F s * (cutF0 a δ₀ N s : ℂ) = F s := by
    intro s
    by_cases hs : F s = 0
    · rw [hs, zero_mul]
    · have : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hFs (subset_tsupport F hs))
      rw [cutF0_one_of_mem hδ₀ this, Complex.ofReal_one, mul_one]
  have hF0m : Measurable fun s => (cutF0 a δ₀ N s : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_cutF0 a δ₀ N)).measurable
  have hF0b : ∃ C : ℝ, ∀ s, ‖(cutF0 a δ₀ N s : ℂ)‖ ≤ C :=
    ⟨1, fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutF0_le hδ₀.ne' N s⟩
  obtain ⟨C', hC'⟩ := fourth_transfer hAlg hFour hΦw hF0m hF0b hF hFc hFF hK hstep hψ
  have hC'0 : 0 ≤ C' := by
    have h := (hC' 0).2
    rw [abs_zero, add_zero, one_pow, mul_one] at h
    exact (tsum_nonneg fun x => by positivity).trans h
  have hevol : ∀ t, evol Φ t = evol (Φ₀ w) t := evol_congr hagree
  have hΦF : Φ F = Φ₀ w F := hagree F hFm hFb
  have hI1 : (Set.Icc a b).indicator 1 * F = F := by
    funext s
    by_cases hs : F s = 0
    · rw [Pi.mul_apply, hs, mul_zero]
    · rw [Pi.mul_apply, Set.indicator_of_mem (Set.Ioo_subset_Icc_self (hFs (subset_tsupport F hs))), Pi.one_apply,
        one_mul]
  have hφ : ∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = Φ F ψ := by
    refine ⟨Φ F ψ, ?_⟩
    have hA := hAlg (Hil M) _ Φ hΦ
    conv_rhs => rw [← hI1, (hA.2 _ F (measurable_one.indicator measurableSet_Icc) (indicator_bounded _) hFm hFb).2.2.1]
    rfl
  refine moment_limit hAlg hWMC hΦ measurableSet_Icc hDm hpsd (hcl Φ hΦ)
    (fun t v => ContinuousLinearMap.norm_map_of_mem_unitary ((hUni _ _ Φ hΦ).1 t) v) hφ hμ' (C := 4 * C')
    (fun s hs => ?_)
  rw [hevol, hΦF]
  refine ⟨(hC' s).1, (hC' s).2.trans ?_⟩
  have : (1 + |s|) ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  nlinarith

end QD.Lib.RandomTwo
