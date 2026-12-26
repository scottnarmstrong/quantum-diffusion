module

public import QD.Proofs.M9Transport.StepEvent
public import QD.Proofs.M9Transport.StepSizes
public import QD.Proofs.M9Transport.Strict
public import QD.Proofs.M9Transport.Coupling
public import QD.Lib.LevelGrid

/-!
# Lemma 14.8: one step of the chain with its exception

`ImagProp` is the conclusion of Lemma 14.7 for fixed `M`, field, Brownian family, level and energy (the statement
`QD.M9Imaginary.Stmt` after its constants are chosen); `CmpProp` the conclusion of `compare_step` at the scale `Θ`.
`step_bound`: at one step, with the sizes `ImagSizes` and the joint probability `> 1/4` of the strict family (from the
induction hypothesis or the first step), the step event `StepGood` with errors `Θ⁻¹` and ranks `⌊C_rk⁺(Θ + 1)⌋` fails with
probability at most `e^{-4Θ} + e^{-3Θ}`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M9Transport

/-- The conclusion of Lemma 14.7 at fixed `M, c, P, W, j, E` (with `Θ` and `E_*`). -/
def ImagProp (p : M9.Params) (Cpr Cemp Crk Θ Es : ℝ) (M : ℕ) (c : Cond) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ Jm : ℝ, Θ ^ p.b₀ ≤ Jm → Θ ≤ Jm →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → (Jm ^ p.b₄) ^ (20 : ℝ) ≤ n → Jm ^ (90 : ℝ) ≤ n →
    (M : ℝ) ≤ Jm ^ p.ν₀ → Real.log ((n : ℝ) + M) ≤ Jm ^ p.ν₀ → M6.IsInitialSetup p.ν₀ Jm n M →
  ∀ η₁ η₂ : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ η₁ → η₁ ≤ (Jm ^ p.b₄) ^ (-10 : ℝ) →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf Jm) Λ 𝒢 →
    1 / 4 < P {ω | StrictAt (walkMatrix c Λ) Cpr p.q₀ Cemp p.ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₁⟩
        (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) ∧
      StrictAt (walkMatrix c Λ) Cpr p.q₀ Cemp p.ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₂⟩
        (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)} →
  ∀ Q : Finset (Fin 3 → ℤ), IsBox Q → Q ⊆ Λ → (∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ)) →
    P {ω | ¬ ∃ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
        (Y₂.rank : ℝ) ≤ Crk * ⌈Θ / Real.log (Jm ^ p.b₄)⌉ ∧ matOpNorm Y₁ ≤ (Jm ^ p.b₄) ^ (-0.1 : ℝ) ∧
        orbProjSet M Q * (matImPart (matResolvent (hermitianBM (walkMatrix c Λ) W 1 ω) ⟨Es, η₂⟩) -
          matImPart (matResolvent (hermitianBM (walkMatrix c Λ) W 1 ω) ⟨Es, η₁⟩)) * orbProjSet M Q = Y₁ + Y₂} ≤
      ENNReal.ofReal (Real.exp (-3 * Θ))

/-- The conclusion of `compare_step` at the scale `Θ`, for fixed `M, c, P, W`. -/
def CmpProp (Ccnt Θ : ℝ) (M : ℕ) (c : Cond) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ {ns nb : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)} (h : Λs ⊆ Λb),
    IsCubeOfSide Λs ns → IsCubeOfSide Λb nb → (ns : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt) →
    (nb : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt) →
  ∀ z : ℂ, 0 < z.im → Θ ^ 4 ≤ z.im⁻¹ → ∀ (Q : Finset (Fin 3 → ℤ)) (d : ℝ), Q ⊆ Λs → z.im⁻¹ ^ 50 / 4 ≤ d →
    (∀ v ∈ faceSites Λs Λb, ∀ y ∈ Q, d ≤ supDist v y) →
    P {ω | ¬ ‖orbProjSet M Q * (matResolvent (hermitianBM (walkMatrix c Λb) W 1 ω) z -
          push h (matResolvent (hermitianBM (walkMatrix c Λs) W 1 ω) z)) * orbProjSet M Q‖ ≤ Θ⁻¹} ≤
      ENNReal.ofReal (Real.exp (-4 * Θ))

/-- The rank bound of Lemma 14.7 is at most `C_rk⁺(Θ + 1)` when `log h_* ≥ 1`. -/
lemma rank_bound_le {Crk Θ hs : ℝ} (hΘ : 0 ≤ Θ) (hl : 1 ≤ Real.log hs) :
    Crk * ⌈Θ / Real.log hs⌉ ≤ max Crk 0 * (Θ + 1) := by
  have h0 : (0 : ℝ) ≤ ⌈Θ / Real.log hs⌉ := by
    exact_mod_cast Int.ceil_nonneg (div_nonneg hΘ (by linarith))
  have h1 : (⌈Θ / Real.log hs⌉ : ℝ) ≤ Θ + 1 := by
    have := Int.ceil_lt_add_one (Θ / Real.log hs)
    have h2 : Θ / Real.log hs ≤ Θ := div_le_self hΘ hl
    linarith
  calc Crk * ⌈Θ / Real.log hs⌉ ≤ max Crk 0 * ⌈Θ / Real.log hs⌉ := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max Crk 0 * (Θ + 1) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- **One step with its exception** (proof of Lemma 14.8). -/
theorem step_bound {p : M9.Params} (hsf : SizeFacts p) {Cpr Cemp Crk Θ Es Ccnt : ℝ} {M : ℕ} {c : Cond} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (himag : ImagProp p Cpr Cemp Crk Θ Es M c P W) (hcmp : CmpProp Ccnt Θ M c P W) (hΘ : 1 ≤ Θ)
    {ns nb : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)} (h : Λs ⊆ Λb) (hs : IsCubeOfSide Λs ns) (hb : IsCubeOfSide Λb nb)
    (hns : (ns : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt)) (hnb : (nb : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt))
    {Q : Finset (Fin 3 → ℤ)} (hQ : IsBox Q) (hQs : Q ⊆ Λs)
    (hQd : ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ)) {d : ℝ}
    (hface : ∀ v ∈ faceSites Λs Λb, ∀ y ∈ Q, d ≤ supDist v y) {Jm η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (ht : Θ ^ 4 ≤ η₁⁻¹)
    (hd : η₁⁻¹ ^ 50 / 4 ≤ d) (hsz : ImagSizes p M Θ Jm nb η₁) (hη₂ : (nb : ℝ) ^ (-2 : ℝ) ≤ η₂) (hη₂₁ : η₂ ≤ η₁)
    (hquarter : ∀ 𝒢 : Finpartition Λb, IsGridOfLevel (ellOf Jm) Λb 𝒢 →
      1 / 4 < P {ω | StrictAt (walkMatrix c Λb) Cpr p.q₀ Cemp p.ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₁⟩
          (hermitianBM (walkMatrix c Λb) W (timeOf Jm).toNNReal ω) ∧
        StrictAt (walkMatrix c Λb) Cpr p.q₀ Cemp p.ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₂⟩
          (hermitianBM (walkMatrix c Λb) W (timeOf Jm).toNNReal ω)}) :
    P {ω | ¬ StepGood (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) Q Λs Λb h ⟨Es, η₁⟩ ⟨Es, η₂⟩ Θ⁻¹ Θ⁻¹
        ⌊max Crk 0 * (Θ + 1)⌋₊} ≤ ENNReal.ofReal (Real.exp (-4 * Θ) + Real.exp (-3 * Θ)) := by
  have hb' := hb
  obtain ⟨a, rfl⟩ := hb'
  obtain ⟨𝒢, h𝒢⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel a hsz.hell0 (by exact_mod_cast hsz.hell)
  have hΘ0 : 0 < Θ := by linarith
  have hJ0 : 0 < Jm := lt_of_lt_of_le hΘ0 hsz.hΘ
  -- `h_* = J_-^{b₄} ≥ Θ^{10}`
  have hhs : Θ ^ (10 : ℝ) ≤ Jm ^ p.b₄ := by
    calc Θ ^ (10 : ℝ) ≤ Θ ^ (p.b₀ * p.b₄) := Real.rpow_le_rpow_of_exponent_le hΘ hsf.b₀_b₄
      _ = (Θ ^ p.b₀) ^ p.b₄ := Real.rpow_mul hΘ0.le _ _
      _ ≤ Jm ^ p.b₄ := Real.rpow_le_rpow (by positivity) hsz.hΘb (by linarith [hsf.b₄_ge])
  have hlog : 1 ≤ Real.log (Jm ^ p.b₄) := by
    have h2 : (2 : ℝ) ≤ Jm := hsz.hinit.1
    rw [Real.log_rpow hJ0]
    have h3 := Real.one_sub_inv_le_log_of_pos hJ0
    have h4 : Jm⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hJ0 (by norm_num)]; linarith
    nlinarith [hsf.b₄_ge]
  have hε : (Jm ^ p.b₄) ^ (-0.1 : ℝ) ≤ Θ⁻¹ := by
    calc (Jm ^ p.b₄) ^ (-0.1 : ℝ) ≤ (Θ ^ (10 : ℝ)) ^ (-0.1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhs (by norm_num)
      _ = Θ⁻¹ := by rw [← Real.rpow_mul hΘ0.le, show (10 : ℝ) * -0.1 = -1 by norm_num, Real.rpow_neg_one]
  have hzim : (0 : ℝ) < (⟨Es, η₁⟩ : ℂ).im := hη₁
  refine step_event P (fun ω Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) h ⟨Es, η₁⟩ ⟨Es, η₂⟩ le_rfl hε
    (rank_bound_le hΘ0.le hlog) (Real.exp_pos _).le (Real.exp_pos _).le
    (hcmp h hs hb hns hnb ⟨Es, η₁⟩ hzim ht Q d hQs hd hface)
    (himag Jm hsz.hΘb hsz.hΘ (cube a nb) nb hb hsz.h20 hsz.h90 hsz.hM hsz.hlog hsz.hinit η₁ η₂ hη₂ hη₂₁ hsz.hη 𝒢 h𝒢
      (hquarter 𝒢 h𝒢) Q hQ (hQs.trans h) hQd)

end QD.M9Transport
