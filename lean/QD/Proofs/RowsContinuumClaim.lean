module

public import QD.Statements.M13.RowsContinuumClaim
public import QD.Statements.M11.PHomog
public import QD.Proofs.RowsContinuumClaim.Solution
public import QD.Lib.AhomExistence
public import QD.Lib.ParamsExist
public import QD.Lib.QuadOpNorm

/-!
# Claim `RowsContinuumClaim` (§18.4)

* (1) `c_* Id ⪯ ā ⪯ ¼Id`: clause (16.4) of Proposition 16.1, at one admissible choice of parameters.
* (2) `𝒟_{M,J}(E)` is uniformly elliptic and bounded on `I'`: Proposition 16.1 and `v_*(E) ≥ c` on `I'`; `ā`
  exists by
  `QD.Lib.AhomExistence`.
* (3) `ū = v_*Ψ_f` and (4) (18.16): `RowsContinuumClaim.Solution` (uniqueness from Proposition 16.2).
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped Matrix FourierTransform ContDiff

namespace QD.RowsContinuumClaim

/-- Some choice of upper solutions. -/
lemma exists_upper_choice (M : ℕ) (s : ℝ) (z : ℂ) : ∃ sol : UpperSolMap M, IsUpperSolutionChoice s z sol := by
  classical
  refine ⟨fun c Λ H' => if h : ∃ g, IsUpperSolution H' (walkMatrix c Λ) s z g then h.choose else 0,
    fun c Λ H' h => ?_⟩
  simp only [dite_eq_left h]
  exact h.choose_spec

/-- Clause (1). -/
lemma ahom_between (hH : QD.PHomog.Stmt) (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ)
    (hlaw : IsAdmissibleLaw μc cstar Rdep) (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsHomogenizedMatrix μc A) :
    IsLoewnerBetween cstar (1 / 4) A := by
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, H⟩ :=
    hH cstar hlaw.2.1 hlaw.2.2.1 0 0 (by norm_num) le_rfl (by norm_num)
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, Cemp, h7, h8, h9, h10⟩ :=
    QD.Lib.ParamsExist.exists_admissible ν₀max γ₂max hν hγ Cemp₀ qStar₀ m₀
  obtain ⟨C, HC⟩ := H p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10
  obtain ⟨M, HM⟩ := HC Rdep
  have hE : (0 : ℝ) ∈ intervalSym (Set.Icc (0 : ℝ) 0) := by
    simp only [intervalSym, bBulk, Set.Icc_self, Set.image_singleton, abs_zero, csSup_singleton]
    norm_num
  obtain ⟨sol, hsol⟩ := exists_upper_choice M (timeOf (lengthJ M p.B 0)) (auxParam 0 (lengthJ M p.B 0))
  obtain ⟨_, ⟨a, ha⟩, hall, _⟩ := HM μc hlaw M le_rfl 0 hE 0 sol hsol
  exact ((hall a ha).2.2 A hA).2

/-- Clause (2). -/
lemma diffusion_elliptic (hH : QD.PHomog.Stmt) (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ)
    (hlaw : IsAdmissibleLaw μc cstar Rdep) (a b : ℝ) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
    ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, ∀ E ∈ Set.Icc a b,
      let J := lengthJ M p.B j
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
      ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D → IsLoewnerBetween lo hi D := by
  have hlaw' := hlaw
  obtain ⟨hprob, hcs, hcs', _, _, _, hell⟩ := hlaw'
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, H⟩ := hH cstar hcs hcs' a b ha hab hb
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10 => ?_⟩
  obtain ⟨C, HC⟩ := H p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10
  obtain ⟨M₀, HM⟩ := HC Rdep
  -- the lower bound of `v_*` on `[a, b]`
  set T : ℝ := max (a ^ 2) (b ^ 2) with hT
  have hT4 : T < 4 := max_lt (by nlinarith) (by nlinarith)
  set v₀ : ℝ := √(4 - T) / 2 with hv₀
  have hv₀pos : 0 < v₀ := div_pos (sqrt_pos.2 (by linarith)) two_pos
  have hv₀1 : v₀ ≤ 1 := by
    have h : √(4 - T) ≤ 2 := by
      rw [sqrt_le_left two_pos.le]
      linarith [(sq_nonneg a).trans (le_max_left (a ^ 2) (b ^ 2))]
    rw [hv₀]
    linarith
  have hsmall : ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ cstar / 2 := by
    have h : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-(0.38 : ℝ))) atTop (𝓝 (C * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hcs)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 hsmall
  refine ⟨2 * v₀ * cstar / 3, 2, by positivity, by nlinarith, max M₀ M₁, fun M hM j E hE => ?_⟩
  intro J sol hsol D ⟨A, hA, hD⟩
  obtain ⟨ahom, hahom⟩ := QD.Lib.AhomExistence.exists_isHomogenizedMatrix (QD.Lib.AhomEnergy.condBounds hcs hell)
  have habs : ∀ x ∈ Set.Icc a b, |x| ≤ 2 := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hE' : E ∈ intervalSym (Set.Icc a b) := by
    have hbdd : BddAbove ((fun E => |E|) '' Set.Icc a b) := ⟨2, by
      rintro _ ⟨x, hx, rfl⟩
      exact habs x hx⟩
    have h1 : |E| ≤ sSup ((fun E => |E|) '' Set.Icc a b) := le_csSup hbdd ⟨E, hE, rfl⟩
    exact abs_le.1 (show |E| ≤ bBulk (Set.Icc a b) by
      unfold bBulk
      linarith [habs E hE])
  obtain ⟨_, _, hall, _⟩ := HM μc hlaw M (le_trans (le_max_left _ _) hM) E hE' j sol hsol
  obtain ⟨_, hρ, hah⟩ := hall A hA
  obtain ⟨hclose, hloew⟩ := hah ahom hahom
  have hsm := hclose.trans (hM₁ M (le_trans (le_max_right _ _) hM))
  set ρ := massJ (inputLaw μc) sol E J with hρdef
  have hρ1 : |ρ - 1| ≤ cstar / 2 := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hsm
  have hA1 : matOpNorm (A - ahom) ≤ cstar / 2 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hsm
  have hρlo : 1 / 2 ≤ ρ := by linarith [(abs_le.1 hρ1).1]
  have hρhi : ρ ≤ 3 / 2 := by linarith [(abs_le.1 hρ1).2]
  -- `v_*(E)`
  have hv : vStarReal E = √(4 - E ^ 2) / 2 := by
    simp [vStarReal, mscBoundary]
    ring
  have hET : E ^ 2 ≤ T := by
    rcases le_total 0 E with h | h
    · exact le_trans (by nlinarith [hE.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [hE.1]) (le_max_left _ _)
  have hvlo : v₀ ≤ vStarReal E := by
    rw [hv, hv₀]
    exact div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith)) two_pos.le
  have hvhi : vStarReal E ≤ 1 := by
    have h : √(4 - E ^ 2) ≤ 2 := by
      rw [sqrt_le_left two_pos.le]
      linarith [sq_nonneg E]
    rw [hv]
    linarith
  set k := 2 * vStarReal E / ρ with hk
  have hklo : 4 * v₀ / 3 ≤ k := by
    rw [hk, le_div_iff₀ hρ]
    nlinarith
  have hkhi : k ≤ 4 := by
    rw [hk, div_le_iff₀ hρ]
    linarith
  intro ξ
  have hξ : 0 ≤ dotProduct ξ ξ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hQ : dotProduct ξ (D *ᵥ ξ) = k * dotProduct ξ (A *ᵥ ξ) := by
    rw [hD, diffusionMatrixOf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdiff : |dotProduct ξ (A *ᵥ ξ) - dotProduct ξ (ahom *ᵥ ξ)| ≤ cstar / 2 * dotProduct ξ ξ := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    exact (QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm _ _).trans (mul_le_mul_of_nonneg_right hA1 hξ)
  have hAlo : cstar / 2 * dotProduct ξ ξ ≤ dotProduct ξ (A *ᵥ ξ) := by
    linarith [(abs_le.1 hdiff).1, (hloew ξ).1]
  have hAhi : dotProduct ξ (A *ᵥ ξ) ≤ 1 / 2 * dotProduct ξ ξ := by
    have h := mul_le_mul_of_nonneg_right hcs' hξ
    linarith [(abs_le.1 hdiff).2, (hloew ξ).2]
  have hA0 : 0 ≤ dotProduct ξ (A *ᵥ ξ) := (mul_nonneg (half_pos hcs).le hξ).trans hAlo
  rw [hQ]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul hklo hAlo (mul_nonneg (half_pos hcs).le hξ)
      (le_trans (by positivity) hklo))
    ring
  · refine (mul_le_mul hkhi hAhi hA0 (by norm_num)).trans (le_of_eq ?_)
    ring

/-- Clause (4): (18.16). -/
lemma derivative_bounds (lo hi ν₁ : ℝ) (hlo : 0 < lo) (hν : 0 < ν₁) :
    ∃ C : ℝ, ∀ J : ℝ, 1 ≤ J →
    ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) →
      (∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁) →
    ∀ D : Matrix (Fin 3) (Fin 3) ℝ, D.IsSymm → IsLoewnerBetween lo hi D →
    ∀ κ : ℂ, J ^ (-ν₁) ≤ κ.re → ∀ u : R3,
      DifferentiableAt ℝ (rowSolution D κ f) u ∧
      DifferentiableAt ℂ (fun κ' => rowSolution D κ' f u) κ ∧
      ‖rowSolution D κ f u‖ + ‖fderiv ℝ (rowSolution D κ f) u‖ + ‖deriv (fun κ' => rowSolution D κ' f u) κ‖ ≤
        C * J ^ (6 * ν₁) ∧
      ∀ W : Matrix (Fin 3) (Fin 3) ℝ, W.IsSymm →
        DifferentiableAt ℝ (fun t : ℝ => rowSolution (D + t • W) κ f u) 0 ∧
        ‖deriv (fun t : ℝ => rowSolution (D + t • W) κ f u) 0‖ ≤ C * J ^ (6 * ν₁) * matOpNorm W := by
  obtain ⟨C₀, hC₀, hdec⟩ := exists_fourier_decay
  have hm := mass4_nonneg
  refine ⟨(2 + 6 * π + 2 * π ^ 2) * (C₀ * mass4), fun J hJ f hf hs hb D _ hL κ hκ u => ?_⟩
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  set P : ℝ := J ^ ν₁ with hPdef
  have hP : 1 ≤ P := one_le_rpow hJ hν.le
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hκ' : P⁻¹ ≤ κ.re := by rwa [rpow_neg hJ0.le] at hκ
  have h6 : J ^ (6 * ν₁) = P ^ 6 := by
    rw [hPdef, mul_comm, rpow_mul hJ0.le]
    exact_mod_cast rpow_natCast (J ^ ν₁) 6
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 P) ((subset_tsupport f).trans hs)
  have hF : Continuous (𝓕 (toC f)) := by
    obtain ⟨K, hK⟩ := exists_bounds hf hfc
    have hgc : HasCompactSupport (toC f) := hfc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_fst.inner continuous_snd)
      (hK.1.continuous.integrable_of_hasCompactSupport hgc)
  have hK := hdec f hf P P hP0.le hs hb
  obtain ⟨hd1, hd2, hbd, hW⟩ := row_bounds hlo hL hP hκ' hF hK u
  set X : ℝ := C₀ * mass4 with hX
  have hX0 : 0 ≤ X := mul_nonneg hC₀ hm
  have e : C₀ * (P ^ 3 * P) * mass4 * P ^ 2 = X * P ^ 6 := by
    rw [hX]
    ring
  have h1 : (2 + 6 * π) * (C₀ * (P ^ 3 * P) * mass4) * P ^ 2 = (2 + 6 * π) * (X * P ^ 6) := by
    rw [← e]
    ring
  have h2 : ∀ W : Matrix (Fin 3) (Fin 3) ℝ, 2 * π ^ 2 * (C₀ * (P ^ 3 * P) * mass4) * P ^ 2 * matOpNorm W =
      2 * π ^ 2 * (X * P ^ 6) * matOpNorm W := by
    intro W
    rw [← e]
    ring
  have hXP : 0 ≤ X * P ^ 6 := mul_nonneg hX0 (by positivity)
  rw [h6, mul_assoc (2 + 6 * π + 2 * π ^ 2)]
  refine ⟨hd1, hd2, hbd.trans ?_, fun W _ => ⟨(hW W).1, (hW W).2.trans ?_⟩⟩
  · rw [h1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hXP
  · rw [h2]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXP) (norm_nonneg _)
    exact le_add_of_nonneg_left (by positivity)

theorem proof : QD.PDecay.Stmt → QD.PHomog.Stmt → QD.RowsContinuumClaim.Stmt := by
  intro hP hH
  refine ⟨ahom_between hH, diffusion_elliptic hH, ?_, fun lo hi ν₁ hlo _ hν => derivative_bounds lo hi ν₁ hlo hν⟩
  intro a lo hi ρ v κ hs hlo hL hρ hv hκ f hf hc ub hub x
  exact solution_eq hP a lo hi ρ v κ hs hlo hL hρ hv hκ f hf hc ub hub x

end QD.RowsContinuumClaim
