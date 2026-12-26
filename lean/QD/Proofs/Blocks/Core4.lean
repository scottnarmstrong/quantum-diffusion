module

public import QD.Proofs.Blocks.Core3

/-!
# Proposition 21.1, step 2 at one energy on the good events

On the resolvent event, at `λ ∈ [a, b]`: the window masses `≤ 2Kδ'` (`mass_le`), the far
part from the Proposition 20.1 sums (`far_bound`, `m = 0`), and `step2_at` with the clauses of Proposition 21.4
(`narrow_form`) give
`|P(λ) - (δ'/(2π²)) s_F e^{iq·x/r - |t|q·Dq} Z(λ)| ≤ δ' e₂`, with an explicit `e₂`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral QD.Lib.DMGood
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The error `e₂` of step 2 at one energy. -/
noncomputable def errE2 (sfar h ρ Km εN T Qb rr : ℝ) : ℝ :=
  sfar + h * ρ * Km + 2 * εN +
    (288 * (T * sF + sF1) / ρ ^ 2 + 3 * (Qb + 1) ^ 2 * sF1 / rr + sF * (h * ρ + T * (3 * h * (2 * Qb + 1)))) *
      ((Km + εN) / sF)

/-- Step 2 at one energy on the good events. -/
theorem energy_bound (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) {H : Mat M}
    (hΦ : IsBorelCalculus (hamOp H).closure Φ) {a' b' K Csupp : ℝ} {r : ℕ} (hr : 0 < r) (hK : 0 ≤ K)
    (hres : ResGood a' b' K Csupp M r H) {x y : Site} (hx : Site.norm x ≤ Csupp * r)
    (hy : Site.norm y ≤ Csupp * r) (u v : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a b lam δ' ρ h T t εN sfar Qb R : ℝ} (hlam : lam ∈ Set.Icc a b) (hδ' : 0 < δ') (ha : a' + δ' ≤ a)
    (hb : b + 2 * δ' ≤ b') (hρ : 0 < ρ) (hh : 0 < h) (hh1 : h ≤ 1) (hrr : 1 ≤ (r : ℝ) ^ 2 * δ') (ht : |t| ≤ T)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) {q qk : R3} (hq : ‖q - qk‖ ≤ h) (hQ : ‖q‖ ≤ Qb)
    (hux : ‖(r : ℝ)⁻¹ • Site.toE x‖ ≤ ρ / 4) (hRfar : R + Csupp * r ≤ r * ρ / 2)
    {Gxy Gyx : Matrix (Fin M) (Fin M) ℂ} (hGxy : IsBoundaryBlock Φ lam x y Gxy)
    (hGyx : IsBoundaryBlock Φ lam y x Gyx)
    (hN : ∀ f ∈ [(fun _ => (1 : ℝ)), cosTest zeta ρ qk, sinTest zeta ρ qk],
      Integrable (gNar D f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x)) ∧
      ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ lam x y Bxy ∧ IsBoundaryBlock Φ lam y x Byx ∧
        matOpNorm (siteBlock M (Φ (filterFn window lam δ') ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
            siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
              Φ (filterFn window lam δ')) x y -
          (((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, gNar D f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x) s) •
            ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ' * εN)
    (hsx : Summable (fun z => if R < Site.norm (z - x) then (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window lam δ')) z x) ^ 2 else 0) ∧
      ∑' z, (if R < Site.norm (z - x) then (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window lam δ')) z x) ^ 2 else 0) ≤ δ' * sfar)
    (hsy : Summable (fun z => if R < Site.norm (z - y) then (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window lam δ')) z y) ^ 2 else 0) ∧
      ∑' z, (if R < Site.norm (z - y) then (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window lam δ')) z y) ^ 2 else 0) ≤ δ' * sfar)
    (hsfar : 0 ≤ sfar) :
    ‖star u.ofLp ⬝ᵥ (((2 * I)⁻¹ • (Gxy - Gyxᴴ)) *ᵥ v.ofLp)‖ ≤ 2 * Real.pi ^ 2 / sF * (2 * K + εN) ∧
    ‖⟪evol Φ ((r : ℝ) ^ 2 * t) (Φ (filterFn window lam δ') (vecAt x u.ofLp)),
        phaseMultiplier M q r (evol Φ ((r : ℝ) ^ 2 * t) (Φ (filterFn window lam δ') (vecAt y v.ofLp)))⟫_ℂ -
      ((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) * eChar D q t ((r : ℝ)⁻¹ • Site.toE x) *
        (star u.ofLp ⬝ᵥ (((2 * I)⁻¹ • (Gxy - Gyxᴴ)) *ᵥ v.ofLp))‖ ≤
      δ' * errE2 sfar h ρ (2 * K) εN T Qb ((r : ℝ) ^ 2 * δ') := by
  have hrr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set e : ℝ := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))
  have he : 0 < e := Real.exp_pos _
  -- window masses
  have hwin : ∀ θ ∈ tsupport window, lam + δ' * θ ∈ Set.Icc (lam - δ' / 2) (lam + δ' / 2) := by
    intro θ hθ
    rw [tsupport_window, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hθ
    have h1 := abs_le.mp hθ
    constructor <;> nlinarith
  have hwL : tsupport window ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro θ hθ
    rw [tsupport_window, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hθ
    exact abs_le.mp hθ
  obtain ⟨μx, hfx, -, hnx, hμx⟩ := exists_spec_good hMeas hres hΦ hx u hu
  obtain ⟨μy, hfy, -, hny, hμy⟩ := exists_spec_good hMeas hres hΦ hy v hv
  have m₁ := mass_le hnx hμx hK he continuous_window window_abs_le hwL (by norm_num) hδ' hwin hδ'
    (by linarith [hlam.1]) (by linarith [hlam.2])
  have m₂ := mass_le hny hμy hK he continuous_window window_abs_le hwL (by norm_num) hδ' hwin hδ'
    (by linarith [hlam.1]) (by linarith [hlam.2])
  have hm : (1 : ℝ) ^ 2 * (K * (2 * (1 / 2) * δ' + δ')) = 2 * K * δ' := by ring
  rw [hm] at m₁ m₂
  -- the far part
  have hfarz : ∀ z, zs ρ r z ≠ 1 → R < Site.norm (z - x) ∧ R < Site.norm (z - y) := fun z hz =>
    ⟨far_of_zs_ne hρ hrr0 hx hRfar hz, far_of_zs_ne hρ hrr0 hy hRfar hz⟩
  obtain ⟨hsx', htx⟩ := tails_sum hsx
  obtain ⟨hsy', hty⟩ := tails_sum hsy
  have hfar := far_bound (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window lam δ')) u v hu hv q hfarz
    (mul_nonneg hδ'.le hsfar) hsx' hsy' htx hty
  -- step 2
  have hN' := narrow_form hGxy hGyx hN
  obtain ⟨hZ, h2⟩ := step2_at hAlg hΦ hδ' hρ hh hrr ht hD hq hux u v hu hv hN' m₁ m₂ hfar
  refine ⟨hZ, h2.trans ?_⟩
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hsF := sF_nonneg
  have hsFp : 0 < sF := integral_fhat_sq_pos
  have hsF1 := sF1_nonneg
  have hqk : ‖qk‖ ≤ Qb + 1 := by
    have := norm_sub_norm_le qk q
    rw [norm_sub_rev] at this
    linarith
  have hqq : ‖qk - q‖ ≤ h := by rw [norm_sub_rev]; exact hq
  have hqp : ‖qk + q‖ ≤ 2 * Qb + 1 := (norm_add_le _ _).trans (by linarith)
  have hρ4 : ‖(r : ℝ)⁻¹ • Site.toE x‖ ≤ ρ := hux.trans (by linarith)
  have hEI : 288 * (T * sF + sF1) / ρ ^ 2 + 3 * ‖qk‖ ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
        sF * (‖qk - q‖ * ‖(r : ℝ)⁻¹ • Site.toE x‖ + T * (3 * ‖qk - q‖ * ‖qk + q‖)) ≤
      288 * (T * sF + sF1) / ρ ^ 2 + 3 * (Qb + 1) ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
        sF * (h * ρ + T * (3 * h * (2 * Qb + 1))) := by
    gcongr
  have hZ0 := norm_nonneg (star u.ofLp ⬝ᵥ (((2 * I)⁻¹ • (Gxy - Gyxᴴ)) *ᵥ v.ofLp))
  have hEI0 : 0 ≤ 288 * (T * sF + sF1) / ρ ^ 2 + 3 * ‖qk‖ ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
        sF * (‖qk - q‖ * ‖(r : ℝ)⁻¹ • Site.toE x‖ + T * (3 * ‖qk - q‖ * ‖qk + q‖)) := by positivity
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  have key : δ' / (2 * Real.pi ^ 2) *
      (288 * (T * sF + sF1) / ρ ^ 2 + 3 * ‖qk‖ ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
        sF * (‖qk - q‖ * ‖(r : ℝ)⁻¹ • Site.toE x‖ + T * (3 * ‖qk - q‖ * ‖qk + q‖))) *
      ‖star u.ofLp ⬝ᵥ (((2 * I)⁻¹ • (Gxy - Gyxᴴ)) *ᵥ v.ofLp)‖ ≤
      δ' * ((288 * (T * sF + sF1) / ρ ^ 2 + 3 * (Qb + 1) ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
        sF * (h * ρ + T * (3 * h * (2 * Qb + 1)))) * ((2 * K + εN) / sF)) := by
    calc _ ≤ δ' / (2 * Real.pi ^ 2) * (288 * (T * sF + sF1) / ρ ^ 2 + 3 * (Qb + 1) ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
          sF * (h * ρ + T * (3 * h * (2 * Qb + 1)))) * (2 * Real.pi ^ 2 / sF * (2 * K + εN)) := by
          gcongr
          exact mul_nonneg (by positivity) (hEI0.trans hEI)
      _ = _ := by field_simp
  calc _ ≤ δ' * sfar + h * ρ * (2 * K * δ') + 2 * (δ' * εN) +
        δ' * ((288 * (T * sF + sF1) / ρ ^ 2 + 3 * (Qb + 1) ^ 2 * sF1 / ((r : ℝ) ^ 2 * δ') +
          sF * (h * ρ + T * (3 * h * (2 * Qb + 1)))) * ((2 * K + εN) / sF)) := by linarith [key]
    _ = _ := by unfold errE2; ring

end QD.Blocks
