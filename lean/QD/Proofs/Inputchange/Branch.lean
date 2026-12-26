module

public import QD.Proofs.Inputchange.Start

/-!
# Proposition 12.3: the branch persists (Step 1)

"For large `J` the branch persists". At an upper parameter of the initial estimate, every upper solution is the one of the
estimate (uniqueness, Proposition 5.1), so it satisfies the strict bounds (`strict_upper`); likewise at a real energy for the
positive branch (`strict_real`). The perturbed solution of `Persist.lean` is then an upper solution, resp. on the positive branch,
of the new input, and by uniqueness it is every one of them (`persist_upper`, `persist_real`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The numerical conditions at the start: `μ ≤ 1/8`, `τ ‖K⁺⁺‖ ≤ 1/8` for the bulk bound `C_A`, `R ∈ [1, J/2]`. -/
structure StartNumbers (J ν₀ μ CA : ℝ) : Prop where
  J4 : 4 ≤ J
  μ8 : μ ≤ 1 / 8
  K8 : tauOf J * CA ≤ 1 / 8
  R1 : 1 ≤ J ^ ν₀
  RJ : J ^ ν₀ ≤ J / 2

/-- **The strict bounds at an upper parameter of the initial estimate.** -/
theorem strict_upper (hM : 1 ≤ M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {Cpr ν₀ Cemp q₀ J μ CA : ℝ}
    {𝒢 : Finpartition Λ} {U : List ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hI : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U H) (hN : StartNumbers J ν₀ μ CA) {z : ℂ} (hz : z ∈ U)
    (hK : ‖walkKernel S (timeOf J) (scStieltjes z) (scStieltjes z)‖ ≤ CA)
    (huniq : ∀ g₁ g₂ : Λ → ℂ, IsUpperSolution H S (timeOf J) z g₁ → IsUpperSolution H S (timeOf J) z g₂ → g₁ = g₂)
    {g : Λ → ℂ} (hg : IsUpperSolution H S (timeOf J) z g) : Strict H S J z g := by
  obtain ⟨hH, hr, gU, hsol, hcrude, -, hdist, -⟩ := hI
  have e : g = gU z := huniq _ _ hg (hsol z hz)
  subst e
  have hJ0 : 0 < J := by linarith [hN.J4]
  have hd := (hdist z hz z hz).2
  have hdist' : tauOf J * ‖twoRes (shiftedResolvent H S (timeOf J) z (gU z))
      (shiftedResolvent H S (timeOf J) z (gU z)) - walkKernel S (timeOf J) (scStieltjes z) (scStieltjes z)‖ ≤ μ := by
    refine le_trans ?_ hd
    rw [distSame]
    exact mul_le_mul_of_nonneg_right (by linarith [hg.1]) (norm_nonneg _)
  exact strict_of_crude hM hS hH hr hg.2.1 hg.1.le (hcrude z hz) hN.R1 hN.RJ hdist' hN.μ8
    ((mul_le_mul_of_nonneg_left hK (tauOf_pos hJ0).le).trans hN.K8)

/-- **The strict bounds at a real energy of the initial estimate.** -/
theorem strict_real (hM : 1 ≤ M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {Cpr ν₀ Cemp q₀ J μ CA : ℝ}
    {𝒢 : Finpartition Λ} {E : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hI : M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H) (hN : StartNumbers J ν₀ μ CA)
    (hK : ‖walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ CA)
    (huniq : ∀ g₁ g₂ : Λ → ℂ, IsPositiveBranch H S (timeOf J) E g₁ → IsPositiveBranch H S (timeOf J) E g₂ → g₁ = g₂)
    {g : Λ → ℂ} (hg : IsPositiveBranch H S (timeOf J) E g) : Strict H S J E g := by
  obtain ⟨hH, hr, g₀, hsol, hcrude, -, hdist, -⟩ := hI
  have e : g = g₀ := huniq _ _ hg hsol
  subst e
  have hJ0 : 0 < J := by linarith [hN.J4]
  have hdist' : tauOf J * ‖twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H S (timeOf J) (E : ℂ) g) - walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ μ := by
    refine le_trans (le_of_eq ?_) hdist
    rw [distSame, add_zero]
    rfl
  exact strict_of_crude hM hS hH hr hg.2.1 (by simp) hcrude hN.R1 hN.RJ hdist' hN.μ8
    ((mul_le_mul_of_nonneg_left hK (tauOf_pos hJ0).le).trans hN.K8)

/-- The result of the perturbation at one parameter: the new solution satisfies the relaxed bounds and is close. -/
structure Moved (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (J : ℝ) (z : ℂ) (g g' : Λ → ℂ) : Prop where
  old : Old (H + V) S J z g'
  near : ‖g' - g‖ ≤ J ^ 42 * ‖V‖
  res : ‖shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g‖ ≤ J ^ 50 * ‖V‖

lemma Old.im_pos {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hJ : 0 < J) (x : Λ) : 0 < (g x).im :=
  lt_of_lt_of_le (by positivity) (h.im_g x)

/-- **The upper solution persists**, and every upper solution of the new input is the perturbed one. -/
theorem persist_upper (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ}
    {g : Λ → ℂ} (h : Strict H S J z g) (hz : 0 < z.im) (hS : WalkFacts S) (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) (hVh : V.IsHermitian) (hVr : IsRangeOne V)
    (hV : ‖V‖ * J ^ 100 ≤ 1)
    (huniq : ∀ g₁ g₂ : Λ → ℂ, IsUpperSolution (H + V) S (timeOf J) z g₁ →
      IsUpperSolution (H + V) S (timeOf J) z g₂ → g₁ = g₂) :
    (∃ g' : Λ → ℂ, IsUpperSolution (H + V) S (timeOf J) z g') ∧
      ∀ g' : Λ → ℂ, IsUpperSolution (H + V) S (timeOf J) z g' → Moved H V S J z g g' := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨b, hb, hold, hres⟩ := h.perturb hM hS hJ hcard hVh hVr hV
  have hup : IsUpperSolution (H + V) S (timeOf J) z (g + b) :=
    ⟨hz, hold.sol, fun x => (hold.im_pos hJ0 x).le⟩
  refine ⟨⟨_, hup⟩, fun g' hg' => ?_⟩
  have e : g' = g + b := huniq _ _ hg' hup
  subst e
  exact ⟨hold, by rwa [add_sub_cancel_left], hres⟩

/-- **The positive branch persists**, and every positive branch of the new input is the perturbed one. -/
theorem persist_real (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {E : ℝ}
    {g : Λ → ℂ} (h : Strict H S J E g) (hS : WalkFacts S) (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) (hVh : V.IsHermitian) (hVr : IsRangeOne V)
    (hV : ‖V‖ * J ^ 100 ≤ 1)
    (huniq : ∀ g₁ g₂ : Λ → ℂ, IsPositiveBranch (H + V) S (timeOf J) E g₁ →
      IsPositiveBranch (H + V) S (timeOf J) E g₂ → g₁ = g₂) :
    (∃ g' : Λ → ℂ, IsPositiveBranch (H + V) S (timeOf J) E g') ∧
      ∀ g' : Λ → ℂ, IsPositiveBranch (H + V) S (timeOf J) E g' → Moved H V S J E g g' := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨b, hb, hold, hres⟩ := h.perturb hM hS hJ hcard hVh hVr hV
  have hs : timeOf J < 1 := by
    have := tauOf_pos hJ0
    rw [← one_sub_timeOf] at this
    linarith
  have hpos : ∀ x, 0 < (S *ᵥ fun y => ((g + b) y).im) x := by
    intro x
    have hrow : (2 * J)⁻¹ ≤ (S *ᵥ fun y => ((g + b) y).im) x := by
      calc (2 * J)⁻¹ = ∑ y, S x y * (2 * J)⁻¹ := by rw [← Finset.sum_mul, hS.row x, one_mul]
        _ ≤ ∑ y, S x y * ((g + b) y).im :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hold.im_g y) (hS.nonneg x y)
        _ = (S *ᵥ fun y => ((g + b) y).im) x := rfl
    exact lt_of_lt_of_le (by positivity) hrow
  have hbr : IsPositiveBranch (H + V) S (timeOf J) E (g + b) := ⟨hs, hold.sol, hpos, hold.jac.1⟩
  refine ⟨⟨_, hbr⟩, fun g' hg' => ?_⟩
  have e : g' = g + b := huniq _ _ hg' hbr
  subst e
  exact ⟨hold, by rwa [add_sub_cancel_left], hres⟩

end QD.Inputchange
