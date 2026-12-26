module

public import QD.Statements.M8.M8RankClaim
public import QD.Statements.M8.M8Insert
public import QD.Statements.M8.M8LawClaim
public import QD.Proofs.M8RankClaim.Bound
public import QD.Lib.M8Lengths
public import QD.Lib.RangeOne

/-!
# Proof of the claim `M8RankClaim` ((13.16))

§13.3. At every reached correction `s'`, (13.15) (Lemma 13.6, applied to the data the rule
of §13 uses there) gives `rank(Y' - Ỹ') ≤ ℓ_in^{20040} M h̃² ‖Y'‖²_HS`. By Cauchy-Schwarz on the disjoint intervals between the
correction times and `h̃(s')²(s' - s_prev) ≤ 3ℓ_in²` ("The first term uses `h̃² = ℓ_in²`"), the sum of these bounds is at most
`3ℓ_in^{20042} ∫_0^{s_fin} M‖Ḣ‖²_HS` ((13.9)). It is almost everywhere measurable ((13.8): `Y'` is a difference of the
paths), so Markov's inequality with `E'∫M‖Ḣ‖²_HS ≤ C_lawΘ` gives `P'(∑ rank > Θℓ_in^{20050}) ≤ 3C_law ℓ_in^{-8}`.

The input `M8LawClaim` is not used: the statement carries the representation of (13.8) and its energy as hypotheses.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8RankClaim

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A choice of the upper solutions at all parameters `j ≤ J`. -/
lemma exists_gs {J : ℕ} {p : ℕ → (Λ → ℂ) → Prop} (h : ∀ j ≤ J, ∃ g, p j g) :
    ∃ gs : ℕ → Λ → ℂ, ∀ j ≤ J, p j (gs j) := by
  classical
  exact ⟨fun j => if hj : j ≤ J then (h j hj).choose else 0, fun j hj => by
    simp only [hj, dite_true]
    exact (h j hj).choose_spec⟩

/-- A sum over the correction times with a property is at most the sum of nonnegative bounds over all of them. -/
lemma finsum_le_sum {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (p : ℝ → Prop) (f g : ℝ → ℝ)
    (hfg : ∀ s, M8.IsCorrectionTime ℓ ℓin s → p s → f s ≤ g s) (hg : ∀ s, M8.IsCorrectionTime ℓ ℓin s → 0 ≤ g s) :
    ∑ᶠ (s : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s ∧ p s), f s ≤
      ∑ s ∈ (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset, g s := by
  have hfin : {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ p s}.Finite :=
    (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).subset fun s h => h.1
  rw [show (∑ᶠ (s : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s ∧ p s), f s)
      = ∑ᶠ s ∈ {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ p s}, f s from rfl, finsum_mem_eq_finite_toFinset_sum f hfin]
  calc ∑ s ∈ hfin.toFinset, f s ≤ ∑ s ∈ hfin.toFinset, g s := Finset.sum_le_sum fun s hs => by
        have hs' := hfin.mem_toFinset.1 hs
        exact hfg s hs'.1 hs'.2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs => (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).mem_toFinset.2 (hfin.mem_toFinset.1 hs).1)
        fun s hs _ => hg s ((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).mem_toFinset.1 hs)

theorem proof : QD.M8Insert.Stmt → QD.M8LawClaim.Stmt → QD.M8RankClaim.Stmt := by
  intro hIns _ cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μmax, hμ0, hμ1, hIns⟩ := hIns cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μmax, hμ0, hμ1, fun μ hμ hμ' => ?_⟩
  obtain ⟨μ₀max, h1, h2, hIns⟩ := hIns μ hμ hμ'
  refine ⟨μ₀max, h1, h2, fun μ₀ hμ₀ hμ₀' b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qStar₀, hIns⟩ := hIns μ₀ hμ₀ hμ₀' b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨qStar₀, fun qStar hq qin cbox hcbox Cgrid hCgrid Claw hClaw => ?_⟩
  obtain ⟨M₀, hIns⟩ := hIns qStar hq qin cbox hcbox Cgrid hCgrid
  refine ⟨3 * Claw, by positivity, max M₀ 1,
    fun M hM Θ ℓ hset hcell E hE Λ _ hcube Λobs hsub hobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hIns := hIns M (le_of_max_le_left hM) Θ ℓ hset hcell E hE Λ hcube Λobs hsub hobs c hc hdeg 𝒢 h𝒢 hord
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw hen g₀ Ytilde hYm hrule P' Hhat RR
  have hMr : (1 : ℝ) ≤ M := le_of_max_le_right hM
  have hM1 : 1 ≤ M := by exact_mod_cast hMr
  obtain ⟨hLlow, hLℓ, -⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hL : 1 ≤ ℓin := (Real.one_le_rpow hMr (by positivity)).trans hLlow
  have hL0 : 0 < ℓin := by linarith
  have hΘ : 0 < Θ := by linarith [(Real.one_le_rpow hMr (by norm_num : (0 : ℝ) ≤ 0.9)).trans hset.2.2.2.1]
  -- (13.15) at every reached correction
  have hrank : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → RR ω s →
      ((M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s) s - Ytilde ω s).rank : ℝ) ≤
        ℓin ^ (20040 : ℝ) * M * heightLength (1 - s) 0 ^ 2 *
          hsNorm (M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s) s) ^ 2 := by
    intro ω s hs hR
    obtain ⟨G, N, B, assign, xQ, hG, hB, hY⟩ := (hrule ω s hs).1 hR
    obtain ⟨gs, hgs⟩ := exists_gs hG
    have hHerm : ∀ u, (Hhat ω u).IsHermitian := fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω
    have hYH : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → (Ytilde ω s').IsHermitian := fun s' hs' => by
      by_cases h : RR ω s'
      · obtain ⟨_, _, _, _, _, -, -, h'⟩ := (hrule ω s' hs').1 h
        rw [h']
        exact QD.Lib.M8Path.isHermitian_truncatedCorrection _ _ _ _ _ _ _ _
      · rw [(hrule ω s' hs').2 h]
        exact Matrix.isHermitian_zero
    have := hIns (Hhat ω (M8.startTime ℓin)) (hHerm _) (QD.Lib.RangeOne.isRangeOne_sum_direction S _) hR.1.1
      (g₀ ω) hR.1.2.1 s hs (QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ hs)
      (QD.Lib.M8GoodSet.le_finTime hL0 hLℓ hs) (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s)
      (QD.Lib.M8Path.isHermitian_comparisonPathLeft hL hHerm hYH s) hR.2 G gs hgs
      (M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s) s)
      (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).1) _ _)
      (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).2) _ _) N B assign xQ hB
    rw [hY]
    exact this.2.2.2
  -- the bound of the ranks, its energy bound and Markov's inequality
  set T := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset with hTdef
  have hT : ∀ s ∈ T, M8.IsCorrectionTime ℓ ℓin s := fun s hs =>
    (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).mem_toFinset.1 hs
  let cf : ℝ → ℝ := fun s => ℓin ^ (20040 : ℝ) * M * heightLength (1 - s) 0 ^ 2
  have hcf : ∀ s, 0 ≤ cf s := fun s =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hL0.le _) (Nat.cast_nonneg _)) (sq_nonneg _)
  let Z : Ω → ℝ≥0∞ := fun ω => ∑ s ∈ T, ENNReal.ofReal (cf s *
    hsNorm (M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s) s) ^ 2)
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ u in Set.Icc (0 : ℝ) sF, ENNReal.ofReal ((M : ℝ) * hsNorm (Hdot u ω) ^ 2)
  have hZ : AEMeasurable Z P' := aemeasurable_bound hW hlaw hsF hL hLℓ T hT cf
  have hZX : ∀ ω, Z ω ≤ ENNReal.ofReal (3 * ℓin ^ (20042 : ℝ)) * X ω := fun ω => by
    simp only [Z, X]
    rw [hsF]
    exact sum_le_energy hL hLℓ (fun u => Hdot u ω) T hT
  have hε : 0 < Θ * ℓin ^ (20050 : ℝ) := mul_pos hΘ (Real.rpow_pos_of_pos hL0 _)
  have hmk := markov hZ (by positivity) hε hZX hen
  refine (measure_mono fun ω hω => ?_).trans (hmk.trans (le_of_eq ?_))
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    push Not at hω
    have hle := finsum_le_sum hL (RR ω) _ _ (hrank ω) fun s _ => mul_nonneg (hcf s) (sq_nonneg _)
    simp only [Z]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (hcf s) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hω.le.trans hle)
  · congr 1
    rw [show (-8 : ℝ) = 20042 - 20050 by norm_num, Real.rpow_sub hL0]
    field_simp

end QD.M8RankClaim
