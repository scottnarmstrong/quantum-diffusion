module

public import QD.Statements.M11.PHomog
public import QD.Statements.M11.M11Inputs
public import QD.Statements.M11.M11Reconstruction
public import QD.Statements.M1.Stability
public import QD.Statements.M11.EllipticClaim
public import QD.Statements.Exist.ExistStatEnergy
public import QD.Statements.M11.MeansClaim
public import QD.Lib.AdmissibleLength
public import QD.Proofs.PHomog.Final

/-!
# Proposition 16.1: the homogenized coefficients at length `J`

`QD.PHomog.proof`, from Lemma 16.4, Proposition 5.1, `EllipticClaim` and `ExistStatEnergy`. On the samples with (C3) the form
`B_J` is within `ε = CM^{-0.389}` of `diag(c, 1)`, coercive, bounded, symmetric, of range `J^{101}` and translation covariant
(`EllipticClaim`); averaging over large boxes and the invariance of the law of the inputs (Lemma 16.4) carry these bounds to the
stationary space (`QD.Proofs.PHomog.AvgStat`), where `B_J F` is square integrable (`ExistStatEnergy`). The minimum of
(16.3) is attained (Lax-Milgram, `QD.Proofs.PHomog.Minimize`), the coefficient matrix and the fluxes follow
(`QD.Proofs.PHomog.Coeff`), and comparing with the minimizer of (1.3) lifted to the inputs gives `|a_J(ξ) - ā(ξ)| ≤ (ε/c_*) ā(ξ)`
(`QD.Proofs.PHomog.Identify`). The mass is clipped, hence within `M^{-0.40} log(eM)` of `1`, and measurable by the uniqueness of
the upper solutions (Proposition 5.1, `QD.Proofs.PHomog.Mass`).
-/

public section

open MeasureTheory Filter Topology QD.Lib.HomogStat

namespace QD.PHomog

/-- The thresholds on `M`: `M ≥ 1`, `K M^{-0.389} ≤ c_*` and `51 M^{-0.38} < 1`. -/
lemma eventually_large (K : ℝ) {cstar : ℝ} (hcs : 0 < cstar) :
    ∃ M₃ : ℕ, ∀ M : ℕ, M₃ ≤ M → 1 ≤ M ∧ K * (M : ℝ) ^ (-(0.389 : ℝ)) ≤ cstar ∧ 51 * (M : ℝ) ^ (-(0.38 : ℝ)) < 1 := by
  have t1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.389 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.38 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 := (t1.const_mul K).eventually (Iio_mem_nhds (by rw [mul_zero]; exact hcs : K * 0 < cstar))
  have h2 := (t2.const_mul 51).eventually (Iio_mem_nhds (by norm_num : (51 : ℝ) * 0 < 1))
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (h1.and h2))
  exact ⟨M₃, fun M hM => ⟨(hM₃ M hM).1, le_of_lt (hM₃ M hM).2.1, (hM₃ M hM).2.2⟩⟩

end QD.PHomog

theorem QD.PHomog.proof : QD.M11Inputs.Stmt → QD.M11Reconstruction.Stmt → QD.Stability.Stmt → QD.EllipticClaim.Stmt →
    QD.ExistStatEnergy.Stmt → QD.MeansClaim.Stmt → QD.PHomog.Stmt := by
  intro hInputs _ hstab hEC hEx _ cstar hc0 hc12 a b ha hab hb
  obtain ⟨Cpr₀, Cbulk₀, hEC⟩ := hEC cstar hc0 hc12 a b ha hab hb
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₁, qS₁, m₁, hEC⟩ := hEC Cpr₀ Cbulk₀ le_rfl le_rfl
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, Cemp₂, qS₂, m₂, hEx⟩ := hEx cstar hc0 hc12 a b ha hab hb
  refine ⟨min ν₁ ν₂, min γ₁ γ₂, lt_min hν₁ hν₂, lt_min hγ₁ hγ₂, fun x y z => max (Cemp₁ x y z) (Cemp₂ x y z),
    fun t => max (qS₁ t) (qS₂ t), fun t => max (m₁ t) (m₂ t), ?_⟩
  intro p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hq hqm hm
  obtain ⟨CG₀, hCG⟩ := hEC p hp hk1 hk2 hk3 hk4 (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCemp) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm)
  obtain ⟨Ce, Me, hEll⟩ := hCG CG₀ le_rfl
  have hEx := hEx p hp hk1 hk2 hk3 hk4 (hν.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans hCemp) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)
  set Ce' := max Ce 0 with hCe'
  refine ⟨√(4 / cstar) + Ce' / (4 * cstar) + 51, fun Rdep => ?_⟩
  obtain ⟨M₂, hEx⟩ := hEx Rdep
  obtain ⟨M₃, hM₃⟩ := eventually_large Ce' hc0
  refine ⟨max (max Me M₂) M₃, fun μ hμ M hM E hE j => ?_⟩
  have hMe : Me ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM₂ : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨hM1, hεc, hr⟩ := hM₃ M ((le_max_right _ _).trans hM)
  intro J P sol hsol
  have hJ : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpow : 0 ≤ (M : ℝ) ^ (-(0.389 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hCe0 : 0 ≤ Ce' := le_max_right _ _
  have hinv := (hInputs μ cstar Rdep hμ M hM1).2.1
  have hES := hEx μ hμ M hM₂ E hE j sol hsol
  have hE1 := (hEll M hMe E hE j).1 sol hsol
  have hell : ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) →
      EllipticAt sol E J cstar (Ce' * (M : ℝ) ^ (-(0.389 : ℝ))) ω := by
    intro ω h1 h2
    obtain ⟨hd, hq', hs, hr', -, hcov⟩ := hE1 ω h1 h2
    refine ⟨fun p p' hp hp' => (hd p p' hp hp').trans ?_, hq', hs, hr', fun z x a y b => (hcov z x).1 a y b⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hmr := QD.PHomog.massClipRadius_le hM1
  have hp38 : (M : ℝ) ^ (-(0.389 : ℝ)) ≤ (M : ℝ) ^ (-(0.38 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)
  have hC2 : Ce' * (M : ℝ) ^ (-(0.389 : ℝ)) / (4 * cstar) + massClipRadius M ≤
      (√(4 / cstar) + Ce' / (4 * cstar) + 51) * (M : ℝ) ^ (-(0.38 : ℝ)) := by
    have h1 : Ce' * (M : ℝ) ^ (-(0.389 : ℝ)) / (4 * cstar) ≤ Ce' / (4 * cstar) * (M : ℝ) ^ (-(0.38 : ℝ)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp38 hCe0) (by positivity)
    have h2 : 0 ≤ √(4 / cstar) * (M : ℝ) ^ (-(0.38 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  exact QD.PHomog.atLength hstab hμ hinv hM1 hJ (mul_nonneg hCe0 hpow) hεc hsol hell (fun F hF => (hES F hF).1)
    (lt_of_le_of_lt hmr hr) (by linarith [Real.sqrt_nonneg (4 / cstar), div_nonneg hCe0 (by positivity : (0 : ℝ) ≤ 4 * cstar)])
    hC2
