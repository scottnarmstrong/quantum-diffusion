module

public import QD.Statements.M12.PLimit
public import QD.Statements.M12.M12Mass
public import QD.Statements.M10.BoundaryAsClaim
public import QD.Proofs.PLimit.Scales
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Proposition 17.2: the limit matrix

  .

`QD.PLimit.proof` takes eight hypotheses.

* `PLimit.Packet` (with `QD.Lib.DecayingSolution`): the decaying solution for a wave packet, and `ρ ∫ conj(f_{ξ,R}) ū = Φ_{R,v}(ρ, a)_ξ`.
* `PLimit.Setup`: a Brownian family with an independent field (for Proposition 17.1), and a realization of `(c, H)` carrying the
  boundary block `G_00(E+i0)` (for the rate of the mass).
* `PLimit.Observe`: the observation (17.25), and its change with the energy from `DX1Claim`.
* `PLimit.Facts`: `M12rangeClaim`, Proposition 16.1, Proposition 17.1 at one large `M`.
* `PLimit.Limit`, `PLimit.Scales`: (17.5), the limit, (17.7), Hölder continuity, uniqueness.

The uniqueness of the limit uses the same cube and the same sample for both ratios `B`, `B'`, with the thresholds of the first
bulk interval, so it does not need the cut to a cube of Proposition 15.1. Proposition 15.1 enters only through the almost sure
self-adjointness.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix ContDiff NNReal

namespace QD.PLimit

/-- A smooth profile supported in the unit ball with `‖f₀‖_{L²} = 1`. -/
private lemma exists_profile : ∃ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f₀ ∧
    tsupport f₀ ⊆ Metric.closedBall 0 1 ∧ ∫ x, f₀ x ^ 2 = 1 := by
  set b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hb
  have hc : Continuous fun x => b x ^ 2 := b.continuous.pow 2
  have hs : HasCompactSupport fun x => b x ^ 2 := b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hI : 0 < ∫ x, b x ^ 2 :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun x => sq_nonneg _) (x := 0) (by simp [h0])
  refine ⟨fun x => b x * (√(∫ x, b x ^ 2))⁻¹, b.contDiff.mul contDiff_const, ?_, ?_⟩
  · refine (tsupport_mul_subset_left (f := fun x => b x)).trans ?_
    rw [b.tsupport_eq]
  · simp only [mul_pow, inv_pow, Real.sq_sqrt hI.le]
    rw [integral_mul_const, mul_inv_cancel₀ hI.ne']

/-- The map `(ρ, a) ↦ (2v/ρ) a` is Lipschitz on the range (17.13), for `v ∈ [0, 1]`. -/
private lemma matOpNorm_diffusion_sub_le {cstar v ρ ρ' : ℝ} {a a' : Matrix (Fin 3) (Fin 3) ℝ} (hc : 0 ≤ cstar)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (h : InCoeffRange cstar ρ a) (h' : InCoeffRange cstar ρ' a') :
    matOpNorm (diffusionMatrixOf v ρ a - diffusionMatrixOf v ρ' a') ≤ 4 * (matOpNorm (a - a') + |ρ - ρ'|) := by
  have hρ := pos_of_range h
  have hρ' := pos_of_range h'
  have e : diffusionMatrixOf v ρ a - diffusionMatrixOf v ρ' a' =
      (2 * v / ρ) • (a - a') + (2 * v / ρ - 2 * v / ρ') • a' := by
    unfold diffusionMatrixOf
    module
  have h1 : |2 * v / ρ| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hv) hρ.le), div_le_iff₀ hρ]
    linarith [h.1]
  have h2 : |2 * v / ρ - 2 * v / ρ'| ≤ 8 * |ρ - ρ'| := by
    have e2 : 2 * v / ρ - 2 * v / ρ' = 2 * v * (ρ' - ρ) / (ρ * ρ') := by
      field_simp
    have h3 : (1 : ℝ) / 4 ≤ ρ * ρ' := by
      have := mul_le_mul h.1 h'.1 one_half_pos.le hρ.le
      linarith
    rw [e2, abs_div, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hv), abs_of_pos (mul_pos hρ hρ'),
      div_le_iff₀ (mul_pos hρ hρ'), abs_sub_comm]
    have h4 : 2 * v * |ρ - ρ'| ≤ 2 * |ρ - ρ'| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (abs_nonneg (ρ - ρ')))
    linarith
  have hn : matOpNorm (diffusionMatrixOf v ρ a - diffusionMatrixOf v ρ' a') ≤
      |2 * v / ρ| * matOpNorm (a - a') + |2 * v / ρ - 2 * v / ρ'| * matOpNorm a' := by
    rw [e]
    unfold matOpNorm
    rw [map_add, map_smul, map_smul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← norm_smul, ← norm_smul]
    exact norm_add_le _ _
  have h6 : |2 * v / ρ| * matOpNorm (a - a') ≤ 4 * matOpNorm (a - a') :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h7 := mul_le_mul h2 (matOpNorm_le_of_range hc h') (norm_nonneg _ : 0 ≤ matOpNorm a')
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (abs_nonneg (ρ - ρ')))
  linarith [abs_nonneg (ρ - ρ')]

/-- A number which the masses `ρ_{J_j}` approximate within `C J_j^{-1/4}` is their limit `ρ_M`. -/
private lemma mass_limit {M : ℕ} {μ : Measure Cond} {B E C c Cm Y ρM : ℝ} {aM : Matrix (Fin 3) (Fin 3) ℝ} (hB : 2 ≤ B)
    (h0 : 2 ≤ lengthJ M B 0) (hc : 0 < c) (hr : Rate μ M B E C c aM ρM)
    (hex : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∃ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A)
    (hY : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      |massJ (inputLaw μ) sol E (lengthJ M B j) - Y| ≤ Cm * lengthJ M B j ^ (-(1 / 4 : ℝ))) : ρM = Y := by
  have h : ∀ j, |ρM - Y| ≤ C * lengthJ M B j ^ (-c) + Cm * lengthJ M B j ^ (-(1 / 4 : ℝ)) := by
    intro j
    have hsol := isUpperSolutionChoice_solAt M (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j))
    obtain ⟨A, hA⟩ := hex j _ hsol
    have h1 := (le_add_of_nonneg_left (norm_nonneg _)).trans (hr j _ A hsol hA)
    rw [abs_sub_comm] at h1
    exact (abs_sub_le _ _ _).trans (add_le_add h1 (hY j _ hsol))
  have hlim : Tendsto (fun j => C * lengthJ M B j ^ (-c) + Cm * lengthJ M B j ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((tendsto_lengthJ_rpow_neg hB h0 hc).const_mul C).add
      ((tendsto_lengthJ_rpow_neg hB h0 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul Cm)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim h))

theorem proof : QD.M12Mass.Stmt → QD.M12Recovery.Stmt → QD.PCut.Stmt → QD.PHomog.Stmt → QD.PResponse.Stmt →
    QD.M12rangeClaim.Stmt → QD.BoundaryAsClaim.Stmt → QD.DX1Claim.Stmt → QD.PLimit.Stmt := by
  intro hMass hRec hCut hHom hResp hRange hBd hDX cstar hc0 hc12 lo hi hlo hle hhi
  -- the constants of Lemma 17.4, before the parameters
  obtain ⟨v₀, hv₀, hv⟩ := (hRange cstar hc0 hc12 lo hi hlo hle hhi).1
  have hv01 : v₀ ≤ 1 := (hv lo ⟨le_rfl, hle⟩).1.trans (hv lo ⟨le_rfl, hle⟩).2
  obtain ⟨f₀, hf, hs, hn⟩ := exists_profile
  obtain ⟨R, CR₀, hR, hrec₀⟩ := hRec cstar hc0 hc12 v₀ hv₀ hv01 f₀ hf hs hn
  set CR : ℝ := max CR₀ 0 with hCRd
  have hCR : 0 ≤ CR := le_max_right _ _
  have hrec : Rec cstar v₀ f₀ R CR := by
    intro v h1 h2 ρ ρ' a a' hr hr'
    obtain ⟨hi, hle⟩ := hrec₀ v h1 h2 ρ ρ' a a' hr hr'
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.iSup_nonneg fun _ => abs_nonneg _))⟩
  obtain ⟨K, hK0, hK⟩ := exists_sample_bound hf hs hR
  -- the common parameter prefix
  have hF := L1_facts hRange hHom hResp hc0 hc12 hlo hle hhi hf hs (one_pos.trans_le hR)
  have hM : L1 _ := hMass cstar hc0 hc12 lo hi hlo hle hhi
  have hB : L1 _ := hBd cstar hc0 hc12 lo hi hlo hle hhi
  obtain ⟨ν, γ, hν, hγ, C0, q0, m0, key⟩ := (hF.and hM).and hB
  refine ⟨ν, γ, hν, hγ, C0, q0, m0, fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm μ Rdep hμ => ?_⟩
  obtain ⟨⟨kF, kM⟩, kB⟩ := key p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm
  have hμP : IsProbabilityMeasure μ := hμ.1
  have hell : IsElliptic cstar μ := hμ.2.2.2.2.2.2
  have hB2 : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp h1).2.2.2.1
  obtain ⟨Cr, c, Cd, hCr, hc, hCd, M1, F⟩ := kF μ Rdep hμ
  obtain ⟨Cm, M2, hmass⟩ := kM μ Rdep hμ
  obtain ⟨_CB, M3, hbd⟩ := kB
  refine ⟨?_, fun lo' hi' _ _ _ p' hp' h1' h2' h3' h4' hpν' hpγ' Cemp' hC' hq' hqm' hm' => ?_⟩
  swap
  · -- uniqueness
    obtain ⟨⟨kF', -⟩, -⟩ := key p' hp' h1' h2' h3' h4' hpν' hpγ' Cemp' hC' hq' hqm' hm'
    obtain ⟨Cr', c', Cd', hCr', hc', hCd', M1', F'⟩ := kF' μ Rdep hμ
    refine ⟨max M1 M1', fun M hMM E hE a a' ρ ρ' h h' => ?_⟩
    have F1 := F M ((le_max_left _ _).trans hMM)
    have F2 := F' M ((le_max_right _ _).trans hMM)
    have hvE := hv E hE.1
    have hvp : 0 < vStarReal E := hv₀.trans_le hvE.1
    obtain ⟨aM, ρM, -, hr, hl⟩ :=
      exists_limit hDX F1 hrec hCR hCr hc hCd hc0.le hK hE.1 hvp hvE.1 hvE.2
    obtain ⟨aM', ρM', -, hr', hl'⟩ :=
      exists_limit hDX F2 hrec hCR hCr' hc' hCd' hc0.le hK hE.1 hvp hvE.1 hvE.2
    have heq := limit_eq_limit hDX F1 F2 hrec hCR hc hc' hCd hCd' hCr' hc0.le hK hE.1 hvp hvE.1 hvE.2
      (mul_nonneg (by norm_num) (mul_nonneg hCR (mul_nonneg zero_le_two hCr'))) hr hr'
    have e1 := isCoeffLimit_unique h hl
    have e2 := isCoeffLimit_unique h' hl'
    exact ⟨e1.1.trans (heq.1.trans e2.1.symm), e1.2.trans (heq.2.trans e2.2.symm)⟩
  -- the limit
  intro B
  set Cc : ℝ := CR * (2 * Cr) with hCc
  set Ce : ℝ := CR * (2 * K + 2 * weight f₀ / v₀) with hCe
  have hCc0 : 0 ≤ Cc := mul_nonneg hCR (mul_nonneg zero_le_two hCr)
  have hCe0 : 0 ≤ Ce := mul_nonneg hCR (add_nonneg (mul_nonneg zero_le_two hK0)
    (div_nonneg (mul_nonneg zero_le_two (weight_nonneg f₀)) hv₀.le))
  set C : ℝ := 15 * Cc + Ce + max Cm 0 with hCd0
  have hCm0 : 0 ≤ max Cm 0 := le_max_right _ _
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, c, min (c / (801 * B)) (1 / 801), hc,
    lt_min (div_pos hc (mul_pos (by norm_num) (two_pos.trans_le hB2))) (by norm_num),
    max (max M1 M2) (max M3 1), fun M hMM => ?_⟩
  intro I Jl
  have F1 := F M ((le_max_left _ _).trans ((le_max_left _ _).trans hMM))
  have hM2 : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMM)
  have hM3 : M3 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hMM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hMM)
  have hvI : ∀ E ∈ I, 0 < vStarReal E ∧ v₀ ≤ vStarReal E ∧ vStarReal E ≤ 1 := fun E hE =>
    ⟨hv₀.trans_le (hv E hE).1, (hv E hE).1, (hv E hE).2⟩
  have hex : ∀ E : ℝ, ∃ q : Matrix (Fin 3) (Fin 3) ℝ × ℝ, E ∈ I →
      InCoeffRange cstar q.2 q.1 ∧ Rate μ M B E (3 * Cc) c q.1 q.2 ∧ IsCoeffLimit μ M B E q.1 q.2 := by
    intro E
    by_cases hE : E ∈ I
    · obtain ⟨aM, ρM, h⟩ := exists_limit hDX F1 hrec hCR hCr hc hCd hc0.le hK hE (hvI E hE).1 (hvI E hE).2.1
        (hvI E hE).2.2
      exact ⟨(aM, ρM), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h hE⟩
  choose L hL using hex
  have hJ0 : ∀ j, 0 < Jl j := fun j => two_pos.trans_le (two_le_lengthJ hB2 F1.two_le j)
  have hJc : ∀ j, 0 ≤ Jl j ^ (-c) := fun j => Real.rpow_nonneg (hJ0 j).le _
  -- the mass as an expectation
  have hsecond : ∀ E ∈ I, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond)
      (H : Ω → Mat M), P.map cf = μ → IsConditionalHamiltonian M P cf H →
      ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
      ∀ Bf : Ω → Matrix (Fin M) (Fin M) ℂ, (∀ᵐ w ∂P, IsBoundaryBlock (Φ w) E 0 0 (Bf w)) →
        (Integrable (fun w => (matImPart (Bf w)).trace.re) P ∧
          (L E).2 = (∫ w, (matImPart (Bf w)).trace.re ∂P) / (M * vStarReal E)) ∧
        ∀ (j : ℕ) (sol : UpperSolMap M), IsUpperSolutionChoice (timeOf (Jl j)) (auxParam E (Jl j)) sol →
          |massJ (inputLaw μ) sol E (Jl j) - (L E).2| ≤ max Cm 0 * Jl j ^ (-(1 / 4 : ℝ)) := by
    intro E hE Ω _ P _ cf H hPc hH Φ hΦ Bf hBf
    have h := fun (j : ℕ) (sol : UpperSolMap M)
        (hsol : IsUpperSolutionChoice (timeOf (Jl j)) (auxParam E (Jl j)) sol) =>
      hmass M hM2 E hE j sol hsol Ω P cf H hPc hH Φ hΦ Bf hBf
    have hY : ∀ (j : ℕ) (sol : UpperSolMap M), IsUpperSolutionChoice (timeOf (Jl j)) (auxParam E (Jl j)) sol →
        |massJ (inputLaw μ) sol E (Jl j) - (∫ w, (matImPart (Bf w)).trace.re ∂P) / (M * vStarReal E)| ≤
          max Cm 0 * Jl j ^ (-(1 / 4 : ℝ)) := fun j sol hsol =>
      (h j sol hsol).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hJ0 j).le _))
    have e := mass_limit hB2 F1.two_le hc (hL E hE).2.1 (fun j sol hsol => (F1.range E hE j sol hsol).1) hY
    exact ⟨⟨(h 0 _ (isUpperSolutionChoice_solAt M _ _)).1, e⟩, fun j sol hsol => e ▸ hY j sol hsol⟩
  refine ⟨fun E => (L E).1, fun E => (L E).2, fun E hE => (hL E hE).2.2, ?_, ?_, ?_, ?_, ?_⟩
  · -- (17.5)
    intro E hE j sol sol' A A' hsol hsol' hA hA'
    refine (consecutive hDX F1 hrec hCR hCr hc hCd hc0.le hK hE (hvI E hE).1 (hvI E hE).2.1 (hvI E hE).2.2 j hsol
      hsol' hA hA').trans (mul_le_mul_of_nonneg_right ?_ (hJc j))
    change Cc ≤ C
    linarith
  · -- (17.6), the first line and the rate of the mass
    intro E hE j sol A hsol hA ρJ
    obtain ⟨hrange, hrate, -⟩ := hL E hE
    have hR1 := (F1.range E hE j sol hsol).2 A hA
    have h5 := hrate j sol A hsol hA
    have h6 := matOpNorm_diffusion_sub_le hc0.le (hvI E hE).1.le (hvI E hE).2.2 hR1 hrange
    refine ⟨?_, ?_⟩
    · have h7 : 15 * Cc * Jl j ^ (-c) ≤ C * Jl j ^ (-c) := mul_le_mul_of_nonneg_right (by linarith) (hJc j)
      change matOpNorm (A - (L E).1) + |ρJ - (L E).2| ≤ 3 * Cc * Jl j ^ (-c) at h5
      change matOpNorm (diffusionMatrixOf (vStarReal E) ρJ A - diffusionMatrixOf (vStarReal E) (L E).2 (L E).1) ≤
        4 * (matOpNorm (A - (L E).1) + |ρJ - (L E).2|) at h6
      linarith only [h5, h6, h7]
    · obtain ⟨Ω, _, P, _, cf, H, Φ, Bf, hPc, hH, hΦ, hBf⟩ := exists_mass_setup (M := M) (μ := μ) (E := E)
        (ae_mem_boundarySet hCut hc0 hc12 hM1 hell fun cf h1 h2 Ω mΩ P ℱ W hW => by
          filter_upwards [hbd M hM3 cf h1 h2 Ω mΩ P ℱ W hW] with w hw Φ hΦ
          obtain ⟨Bf, -, hu⟩ := (hw Φ hΦ).1 0 0
          exact ⟨Bf E, hu.tendsto_at hE⟩)
      refine ((hsecond E hE Ω P cf H hPc hH Φ hΦ Bf hBf).2 j sol hsol).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hJ0 j).le _))
      linarith
  · -- (17.6), the second line
    intro E hE Ω _ P _ cf H hPc hH Φ hΦ Bf hBf
    exact (hsecond E hE Ω P cf H hPc hH Φ hΦ Bf hBf).1
  · -- (17.7)
    intro E hE E' hE' j
    refine (energy hDX F1 hrec hf hs hCR hCr hCd hc0.le hv₀ hK0 hK hv hlo hhi hE hE' (hL E hE).2.1
      (hL E' hE').2.1 j).trans (mul_le_mul_of_nonneg_right ?_
        (add_nonneg (hJc j) (mul_nonneg (Real.rpow_nonneg (hJ0 j).le _) (abs_nonneg _))))
    change 7 * Cc + Ce ≤ C
    linarith
  · -- Hölder continuity
    obtain ⟨Kh, hKh⟩ := exists_holder hB2 F1.two_le hc (Ke := 7 * Cc + Ce) (M₁ := 5) (by positivity) (by norm_num)
    refine ⟨Kh, fun E hE E' hE' => hKh _ _ (abs_nonneg _) ?_ fun j => ?_⟩
    · have hr := (hL E hE).1
      have hr' := (hL E' hE').1
      have h5 := matOpNorm_triangle (L E).1 0 (L E').1
      rw [sub_zero, zero_sub] at h5
      have h6 : matOpNorm (-(L E').1) = matOpNorm (L E').1 := by
        unfold matOpNorm
        rw [map_neg, norm_neg]
      have h7 := matOpNorm_le_of_range hc0.le hr
      have h8 := matOpNorm_le_of_range hc0.le hr'
      have h9 : |(L E).2 - (L E').2| ≤ 4 := by
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2.1, hr'.1, hr'.2.1]
      linarith
    · exact energy hDX F1 hrec hf hs hCR hCr hCd hc0.le hv₀ hK0 hK hv hlo hhi hE hE' (hL E hE).2.1 (hL E' hE').2.1 j

end QD.PLimit
