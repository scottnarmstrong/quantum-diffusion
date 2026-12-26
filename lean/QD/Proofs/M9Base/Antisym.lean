module

public import QD.Proofs.M9Base.Prob
public import QD.Statements.M9.M9Smoothing
public import QD.Lib.CubeBox
public import QD.Lib.SiteFacts

/-!
# Lemma 14.12 applied at `J_-` for Lemma 14.21

"Lemma 14.12 at `J_-` and `J_+ = J_0` gives `‖𝓕_cont - 𝓕_cont^t‖ ≤ J_0^{-γ_2}`".
Its real event is the conclusion of Proposition 12.4 at `J_-` (by Lemma 5.13), intersected with its conjugate.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Base

/-- Lemma 14.12 from the failure probability of the real estimate at `J_-`. -/
lemma antisym (hMR : QD.M1Recover.Stmt) (hSm : QD.M9Smoothing.Stmt) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hAdef : A = (6 + max |a| |b|) / 4) (hA : A < 2) :
    ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
    ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∀ Dout : ℝ, 0 < Dout → ∃ D J₀ θ₀ : ℝ, Dout ≤ D ∧ 0 < θ₀ ∧
    ∀ Jm : ℝ, J₀ ≤ Jm → 2 ≤ Jm → 2 / (√(4 - A ^ 2) / 2) ≤ Jm → ∀ J : ℝ, Jm ^ (40 : ℝ) ≤ J →
    ∀ n M : ℕ, J ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ J ^ (p.B ^ 3) → Jm ≤ n → (M : ℝ) ≤ Jm →
      Real.log ((n : ℝ) + M) ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 4 * Jm) →
    ∀ E : ℝ, |E| ≤ A → ∀ μ : ℝ, 0 < μ → μ ≤ θ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      (∀ W' : LatticeDirection M → ℝ≥0 → Ω → ℝ, IsBrownianFamily P ℱ W' →
        P {ω | ¬ GoodReal (walkMatrix c Λ) Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢 E
            (hermitianBM (walkMatrix c Λ) W' (timeOf Jm).toNNReal ω)} ≤
          ENNReal.ofReal (((n : ℝ) + M) ^ (-D))) →
      P {ω | ¬ ∀ g : Λ → ℂ, IsPositiveBranch (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
            (timeOf Jm) E g →
          matOpNorm
              (continuedTransfer (walkMatrix c Λ) Jm J
                  (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)
                    (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)ᴴ) -
                (continuedTransfer (walkMatrix c Λ) Jm J
                  (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)
                    (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)ᴴ))ᵀ) ≤ J ^ (-p.γ₂)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
  have hA0 : 0 ≤ A := by
    have : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
    rw [hAdef]
    linarith
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  set v₀ := √(4 - A ^ 2) / 2 with hv₀
  have hv0 : 0 < v₀ := div_pos (Real.sqrt_pos.2 h4A) two_pos
  obtain ⟨c₀, Cr, hc₀, hCr, hre⟩ := realEvent hMR hc0 hc12 hA
  obtain ⟨Cpr₀, Cbulk₀, hs⟩ := hSm a b ha hab hb cstar hc0 hc12
  refine ⟨Cpr₀, Cbulk₀, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨νs, γs, hνs, hγs, Cemps, qs, ms, hs⟩ := hs Cpr Cbulk hCpr hCbulk
  refine ⟨νs, γs, hνs, hγs, Cemps, qs, ms, fun p hp hq1 hq2 hq3 hq4 hν hγ Cemp hCemp hqs hqm hm0 Dout hDout => ?_⟩
  set K := 7 + 40 / (4 - A ^ 2) with hK
  obtain ⟨D'₀, ε₀, J₀s, hε₀, hsm⟩ := hs p hp hq1 hq2 hq3 hq4 hν hγ Cemp hCemp hqs hqm hm0 4 1 K (max (p.B ^ 3) 100)
    (le_max_right _ _) Dout
  set D' := max D'₀ 0 with hD'
  set D := max Dout (D' + 1) with hD
  set d := 1 + v₀⁻¹ with hd
  have hd0 : 0 < d := add_pos one_pos (inv_pos.2 hv0)
  have h16 : 0 < 16 / (4 - A ^ 2) := div_pos (by norm_num) h4A
  set θ₀ := min (c₀ / d) (min (1 / Cr / d) (min (1 / 2 / d) (min (1 / 2 / (16 / (4 - A ^ 2))) (ε₀ / d)))) with hθ₀
  have hθ0 : 0 < θ₀ := lt_min (div_pos hc₀ hd0) (lt_min (div_pos (one_div_pos.2 hCr) hd0)
    (lt_min (div_pos (by norm_num) hd0) (lt_min (div_pos (by norm_num) h16) (div_pos hε₀ hd0))))
  refine ⟨D, J₀s, θ₀, le_max_left _ _, hθ0, fun Jm hJs hJm2 hJmv J hJm40 n M hn80 hnB hJmn hMJm hlog c hc hdeg Λ _ hΛ
    𝒢 h𝒢 E hE μ hμ0 hμθ Ω mΩ P ℱ W hW hgood => ?_⟩
  -- the smallness of `μ`
  simp only [hθ₀, le_min_iff] at hμθ
  obtain ⟨t3, t4, t5, t6, t7⟩ := hμθ
  rw [le_div_iff₀ hd0] at t3 t4 t5 t7
  rw [le_div_iff₀ h16] at t6
  rw [le_div_iff₀' hCr] at t4
  have hμε : μ ≤ ε₀ := by
    have e : μ * d = μ + μ / v₀ := by rw [hd, mul_add, mul_one, div_eq_mul_inv]
    have := div_nonneg hμ0.le hv0.le
    linarith
  have hν0 : 0 < p.ν₀ := hp.1
  have hν1 : p.ν₀ ≤ 1 := hp.2.1.trans (by norm_num)
  have hJm1 : 1 ≤ Jm := by linarith
  have hJmν : Jm ^ p.ν₀ ≤ Jm := by
    have := Real.rpow_le_rpow_of_exponent_le hJm1 hν1
    rwa [Real.rpow_one] at this
  have hJ1 : 1 ≤ J := (Real.one_le_rpow hJm1 (by norm_num)).trans hJm40
  have hn1' : (1 : ℝ) ≤ n := hJm1.trans hJmn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  set S := walkMatrix c Λ with hS
  set sJ := (timeOf Jm).toNNReal with hsJ
  -- the event, intersected with its conjugate
  set Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H =>
    (∃ g : Λ → ℂ,
      H.IsHermitian ∧ IsRangeOne H ∧ IsPositiveBranch H S (timeOf Jm) E g ∧
      matOpNorm H ≤ Jm ∧ matOpNorm (shiftedResolvent H S (timeOf Jm) (E : ℂ) g) ≤ Jm ^ (3 : ℝ) ∧
      (∀ y, 0 < (g y).im ∧ ((g y).im)⁻¹ ≤ (n : ℝ) ^ (1 : ℝ)) ∧
      FactorBounds S (tauOf Jm) K (realT (cellAverage 𝒢) (timeOf Jm) E g)
        (twoRes (shiftedResolvent H S (timeOf Jm) (E : ℂ) g) (shiftedResolvent H S (timeOf Jm) (E : ℂ) g)ᴴ)
        (twoRes (shiftedResolvent H S (timeOf Jm) (E : ℂ) g) (shiftedResolvent H S (timeOf Jm) (E : ℂ) g)) ∧
      (relNorm (realU S (cellAverage 𝒢) (timeOf Jm) E g)
          (realC S (cellAverage 𝒢) (timeOf Jm) E g (shiftedResolvent H S (timeOf Jm) (E : ℂ) g) -
            realU S (cellAverage 𝒢) (timeOf Jm) E g)).toReal +
        matOpNorm (realT (cellAverage 𝒢) (timeOf Jm) E g - 1) ≤ ε₀ ∧
      relNorm (realU S (cellAverage 𝒢) (timeOf Jm) E g)
          (realC S (cellAverage 𝒢) (timeOf Jm) E g (shiftedResolvent H S (timeOf Jm) (E : ℂ) g) -
            realU S (cellAverage 𝒢) (timeOf Jm) E g) ≠ ⊤) ∧
    M6.InitialEstimateReal S Cpr p.ν₀ Cemp p.q₀ Jm μ 𝒢 E H with hQ
  have hGQ : ∀ H, GoodReal S Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢 E H → Q H := by
    intro H hH
    refine ⟨?_, initialEstimate_mono (by linarith) hH.1⟩
    exact hre Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1) c hc hdeg M 𝒢 n E Cpr p.ν₀ (Cemp - 1)
      p.q₀ Jm μ ε₀ H hE hμ0.le t3 t4 t5 t6 t7 hJm1 hJmν hJmv hJmn hH
  set Ev : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H => Q H ∧ Q (entrywiseConj H) with hEvdef
  have hEvP : P {ω | ¬ Ev (hermitianBM S W sJ ω)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')) := by
    have h := measure_symm_le P S W sJ (Good := GoodReal S Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢 E) (Q := Q) hGQ
      (hgood W hW) (hgood _ (isBrownianFamily_conj hW))
    refine h.trans ?_
    have h0 : 0 ≤ ((n : ℝ) + M) ^ (-D) := Real.rpow_nonneg (by positivity) _
    rw [← ENNReal.ofReal_add h0 h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD0 : 0 ≤ D := hDout.le.trans (le_max_left _ _)
    have h1 : ((n : ℝ) + M) ^ (-D) ≤ (n : ℝ) ^ (-D') / n := by
      refine (Real.rpow_le_rpow_of_nonpos hn0 (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by linarith)).trans ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
      have : D' + 1 ≤ D := le_max_right _ _
      linarith
    rw [le_div_iff₀ hn0] at h1
    have h2 : (2 : ℝ) ≤ n := hJm2.trans hJmn
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    linarith
  have h := hsm D' (le_max_left _ _) ε₀ hε₀ le_rfl μ hμ0 hμε Jm hJs J hJm40 n M hn80
    (hnB.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (le_max_left _ _))) hMJm hlog c hc hdeg Ω mΩ P ℱ W hW Λ hΛ 𝒢 h𝒢
    E (hAdef ▸ hE)
  dsimp only at h
  have h' := h Ev (fun H h => h.1) (fun H => by
    simp only [hEvdef, entrywiseConj_entrywiseConj]
    exact and_comm) hEvP
  refine (measure_mono fun ω hω => ?_).trans h'
  exact fun hall => Set.mem_ofPred.1 hω fun g hg => (hall g hg).2

end QD.M9Base
