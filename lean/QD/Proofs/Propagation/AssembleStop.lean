module

public import QD.Proofs.Propagation.BadStartReal
public import QD.Proofs.Propagation.ClauseTStrict

/-!
# Proposition 11.1: the threshold of the common stop

Source: ("We work up to `σ` ... If `μ = o_M(1)`, Step 1 lets us replace `ε₂` in Lemma 7.12 by `C(μ + J^{-0.1})`"). The common
stop is taken at `ε₂ = min (εStop) (2C(μ + J^{-0.1}))` with
`C = C_dist + C + 1` (`stopEps`), so that (7.46) holds with Step 1's bound on every stopped path. This file collects
what the assembly needs at this threshold: Step 1's bound is strictly below it (`dist_lt_stopEps`, the hypothesis `hdε` of the
contact step), the Jacobian margin (`small_stopEps`), the set of the stop is closed (`isClosed_stop`), it grows with the
threshold (`stopSet_mono_eps`, `Tracked.mono_eps`), and the initial event puts the state at `s_J` in it (`init_mem_stopEps`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

/-- The threshold `ε₂` of the common stop. -/
noncomputable def stopEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd μ J : ℝ) : ℝ :=
  min (εStop hy B qStar Cd) (2 * ((cDist hy B + cBig hy B qStar Cd 0 + 1) * (μ + J ^ (-0.1 : ℝ))))

lemma stopEps_le (hy : Hyps) (B : Base) (qStar : ℕ) (Cd μ J : ℝ) :
    stopEps hy B qStar Cd μ J ≤ εStop hy B qStar Cd :=
  min_le_left _ _

lemma stopEps_le_two (hy : Hyps) (B : Base) (qStar : ℕ) (Cd μ J : ℝ) :
    stopEps hy B qStar Cd μ J ≤ 2 * ((cDist hy B + cBig hy B qStar Cd 0 + 1) * (μ + J ^ (-0.1 : ℝ))) :=
  min_le_right _ _

/-- **Step 1's bound is strictly below the threshold** (`hdε` of the contact step). -/
lemma dist_lt_stopEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ)
    {μ J : ℝ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) :
    cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) < stopEps hy B qStar Cd μ J := by
  have h1 := dist_bound_lt (J := J) hy B qStar Cd q₀ further ν₀ hJ hμ0 hμ (a := 1) le_rfl
  rw [mul_one] at h1
  have hS := εDist_le_εStop hy B qStar Cd
  have hJ1 : (1 : ℝ) ≤ J := le_trans (one_le_pow₀ (by norm_num)) (big_of_jZero hy B qStar Cd q₀ further ν₀ hJ)
  have hj : 0 < J ^ (-0.1 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hJ1]) _
  have e : cBig hy B qStar Cd ν₀ = cBig hy B qStar Cd 0 := rfl
  have hc := cDist_pos hy B
  have hb := cBig_pos hy B qStar Cd 0
  have p1 := mul_nonneg hc.le hμ0
  have p2 := mul_nonneg hb.le hμ0
  have p3 := mul_pos hc hj
  have p4 := mul_pos hb hj
  have e2 : 2 * ((cDist hy B + cBig hy B qStar Cd 0 + 1) * (μ + J ^ (-0.1 : ℝ))) =
      2 * (cDist hy B * μ) + 2 * (cBig hy B qStar Cd 0 * μ) + 2 * μ + 2 * (cDist hy B * J ^ (-0.1 : ℝ)) +
        2 * (cBig hy B qStar Cd 0 * J ^ (-0.1 : ℝ)) + 2 * J ^ (-0.1 : ℝ) := by ring
  refine lt_min (by linarith only [h1, hS]) ?_
  rw [e2, e]
  linarith only [p1, p2, p3, p4, hμ0, hj]

lemma stopEps_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ)
    {μ J : ℝ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) :
    0 < stopEps hy B qStar Cd μ J := by
  have h := dist_lt_stopEps hy B qStar Cd q₀ further ν₀ hJ hμ0 hμ
  have hJ1 : (1 : ℝ) ≤ J := le_trans (one_le_pow₀ (by norm_num)) (big_of_jZero hy B qStar Cd q₀ further ν₀ hJ)
  have p1 := mul_nonneg (cDist_pos hy B).le hμ0
  have p2 := mul_nonneg (cBig_pos hy B qStar Cd ν₀).le (Real.rpow_nonneg (by linarith only [hJ1]) (-0.1 : ℝ))
  linarith only [h, p1, p2]

/-- `C_dist μ` is below the threshold. -/
lemma cDist_mul_le_stopEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ)
    {μ J : ℝ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) :
    cDist hy B * μ ≤ stopEps hy B qStar Cd μ J := by
  have h := dist_lt_stopEps hy B qStar Cd q₀ further ν₀ hJ hμ0 hμ
  have hJ1 : (1 : ℝ) ≤ J := le_trans (one_le_pow₀ (by norm_num)) (big_of_jZero hy B qStar Cd q₀ further ν₀ hJ)
  have p2 := mul_nonneg (cBig_pos hy B qStar Cd ν₀).le (Real.rpow_nonneg (by linarith only [hJ1]) (-0.1 : ℝ))
  linarith only [h, p2]

/-- `μ` is below the threshold. -/
lemma mu_le_stopEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ)
    {μ J : ℝ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) :
    μ ≤ stopEps hy B qStar Cd μ J := by
  have h := cDist_mul_le_stopEps hy B qStar Cd q₀ further ν₀ hJ hμ0 hμ
  have hc : 1 ≤ cDist hy B := by
    have := one_le_cAll hy B
    have := bulkC_pos B
    have h2 : 0 ≤ (bulkC B)⁻¹ := by positivity
    have e : cDist hy B = 4 * cAll hy B + 4 * cAll hy B * (bulkC B)⁻¹ := by unfold cDist; ring
    have h3 : 0 ≤ cAll hy B * (bulkC B)⁻¹ := mul_nonneg (by linarith) h2
    linarith
  have := mul_le_mul_of_nonneg_right hc hμ0
  linarith only [this, h]

/-- The Jacobian margin `hsmall` at the threshold. -/
lemma small_stopEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ)
    {μ J : ℝ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) :
    J ^ (-2 : ℝ) * (bulkC B)⁻¹ + stopEps hy B qStar Cd μ J ≤ 1 / 2 := by
  have := jac_small hy B qStar Cd q₀ further ν₀ hJ
  linarith only [this, stopEps_le hy B qStar Cd μ J]

lemma stopEps_le_three (hy : Hyps) (B : Base) (qStar : ℕ) (Cd μ J : ℝ) : stopEps hy B qStar Cd μ J ≤ 3 :=
  (stopEps_le hy B qStar Cd μ J).trans ((εStop_le_quarter hy B qStar Cd).trans (by norm_num))

/-- At a real parameter the list is a single point. -/
lemma eq_of_real (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (h0 : η = 0) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ U) (h₂ : z₂ ∈ U) :
    z₁ = z₂ := by
  rcases hst.params with ⟨-, E, hUE⟩ | ⟨hη, -⟩
  · rw [hUE, List.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  · exact absurd h0 hη.ne'

/-- **The set of the common stop is closed** at every threshold `0 ≤ ε₂ ≤ εStop`. -/
theorem isClosed_stop (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ} {Cd : ℝ}
    {ε₂ R' : ℝ} (hε : ε₂ ≤ εStop hy B qStar Cd) :
    IsClosed (stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ (εDist hy B qStar Cd) sJ sF 𝒢) := by
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have h2 : 2 * ε₂ < bulkC B := by
    have := two_mul_εStop_lt_bulkC hy B qStar Cd
    linarith only [this, hε]
  refine isClosed_stopSet (fun x j => B.hc0.le.trans (hst.hc x j)) hst.hdeg hM 𝒢 hR hst.eta_nonneg (bulkC_pos B) h2
    (fun z hz => ⟨hst.im_eq z hz, (sq_lt_four_of_abs_le (hst.re_abs_le z hz)).le,
      half_add_bulkC_le (hst.re_abs_le z hz)⟩)
    (fun z hz => ⟨sq_lt_four_of_abs_le (hst.re_abs_le z hz), eight_mul_εDist_le qStar Cd (hst.re_abs_le z hz)⟩)
    (fun h0 z₁ h₁ z₂ h₂ => eq_of_real hst h0 h₁ h₂) (εDist_pos hy B qStar Cd).le (εDist_le_small hy B qStar Cd)
    sJ.2 hst.sF_le_one hst.sF_lt_one

/-- The set of the common stop grows with the threshold `ε₂`. -/
lemma stopSet_mono_eps {R R' ε₂ ε₂' εd sJ sF : ℝ} (hR : 0 < R) (hε : ε₂ ≤ ε₂')
    {x : State (Λ × Fin M)} (hx : x ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) :
    x ∈ stopSet (M := M) c U η n J R R' ε₂' εd sJ sF 𝒢 := by
  obtain ⟨h1, h2, h3, h4, g, g₀, hc, hc₀, hQ⟩ := hx
  exact ⟨h1, h2, h3, h4, g, g₀, fun z hz => ⟨(hc z hz).1, evolutionCore_mono hR le_rfl hε (hc z hz).2⟩,
    fun z hz => ⟨(hc₀ z hz).1, evolutionCore_mono hR le_rfl hε (hc₀ z hz).2⟩, hQ⟩

/-- Tracked at a threshold gives tracked at every larger one. -/
lemma Tracked.mono_eps {R R' ε₂ ε₂' εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
    {T : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : 0 < R) (hε : ε₂ ≤ ε₂')
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    Tracked c U η n J R R' ε₂' εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H :=
  ⟨fun t h1 h2 => stopSet_mono_eps hR hε (hT.1 t h1 h2), hT.2⟩

/-- **The initial event puts the state at `s_J` in the set of the common stop** at the threshold `stopEps`. -/
theorem init_mem_stopEps (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hJF : sJ ≤ sF) {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ} {further : List (ℕ × ℝ)}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) {μ R' : ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hμ : 0 ≤ μ) (hμ0 : μ ≤ mu0 hy B qStar Cd)
    (hRR : J ^ ν₀ ≤ R')
    (hnorm : matOpNorm (H sJ) ≤ (J ^ ν₀) ^ 2 / 2 ∧
      matOpNorm (H sJ - ∑ x, siteProj M x * H sJ * siteProj M x) ≤ (J ^ ν₀) ^ 2 / 2) :
    pathState sJ sJ H ∈
      stopSet (M := M) c U η n J (J ^ ν₀) R' (stopEps hy B qStar Cd μ J) (εDist hy B qStar Cd) sJ sF 𝒢 := by
  have hd := (mu0_le_εDist hy B qStar Cd).trans (half_le_self (εDist_pos hy B qStar Cd).le)
  have hcd := cDist_mul_le_stopEps hy B qStar Cd q₀ further ν₀ hJ hμ hμ0
  exact init_mem_stopSet hy hst hM hJF hI hμ (hμ0.trans hd) (mu_le_stopEps hy B qStar Cd q₀ further ν₀ hJ hμ hμ0)
    (stopEps_le_three hy B qStar Cd μ J) hRR hnorm (init_real hy hward hst hM hJF hμ hμ0 hI)
    fun h0 z hz => (init_real_bound hy hward hst hM hJF hμ hμ0 hI h0 z hz).1.2.trans (ENNReal.ofReal_le_ofReal hcd)

end QD.Propagation
