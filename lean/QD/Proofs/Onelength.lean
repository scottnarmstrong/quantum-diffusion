module

public import QD.Statements.P1.Onelength
public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PResponse
public import QD.Statements.Background.BrownianFamilyExists
public import QD.Proofs.Onelength.Params
public import QD.Proofs.Onelength.Tests
public import QD.Proofs.Onelength.Transfer
public import QD.Lib.AdmissibleLength
public import QD.Lib.M11CorrectorFields.Setup

/-!
# Proposition 3.5 (Homogenization at one length)

Inputs used: Proposition 16.1, Proposition 17.1,
`BrownianFamilyExists` (all three).

Paper proof (proof of Proposition 3.5): "With `D=1`, the first line of (17.4) and (16.4) give the assertion,
with `min{c, ν/2}` as its power: fixed tests are admissible for large `J`, and for the other `J` a large `C'` makes the
probability bound vacuous."

Map of the proof onto the inputs and the library:
* The ratio `B`: both inputs carry the prefix of Theorem 3.3; for every large `B` one parameter record `p` with `p.B = B`
  meets both prefixes (`QD.Onelength.eventually_exists_admissible`, `Onelength/Params.lean`, from
  `QD.Lib.ParamsExist.exists_admissible`).
* First conjunct (`a_J`, `ρ_J > 0`, `‖a_J - ā‖ + |ρ_J - 1| ≤ CM^{-0.38}`): (16.4) of `QD.PHomog.Stmt` at `E ∈ I ⊆ I_sym`
  (`QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem`).
* Second conjunct: the first line of (17.4) of `QD.PResponse.Stmt` with `D = 1`, `k = 0`, the empty list `L`, the largest
  admissible `ν`, at the pair `(z₁, z₂)` (an `IsM12Pair` for `J` large, since `2J^c ≤ J^ν` and `J^{-ν} ≤ J^{-c}`), with
  `c = min{c_resp, ν/2}`. Fixed tests are `IsTestFunctionWithin (J^ν)` for `J` large (`Onelength/Tests.lean`). The bound
  holds on a Brownian realization; a realization exists (`QD.BrownianFamilyExists.Stmt`) and pushes forward to `QD.inputLaw μ`
  (`QD.Lib.LatticeNoise.map_field_noise`), and the failure set is measurable (`Onelength/Transfer.lean`).
* For the other `J` (`J^{ν/2} < T`), `r ≤ J^{200B} ≤ T^{400B/ν} ≤ C'`, so `C'r^{-1} ≥ 1` and the bound is vacuous.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff ENNReal

namespace QD.Onelength

/-- `Cr J^{-c_R} ≤ C' J^{-c}` for `J ≥ 1`, `c ≤ c_R`, `max Cr 0 ≤ C'`. -/
lemma mul_rpow_neg_le {J Cr C' c cR : ℝ} (hJ : 1 ≤ J) (hc : c ≤ cR) (h1 : Cr ≤ C') (h0 : 0 ≤ C') :
    Cr * J ^ (-cR) ≤ C' * J ^ (-c) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hJc : J ^ (-cR) ≤ J ^ (-c) := Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg hc)
  calc Cr * J ^ (-cR) ≤ max Cr 0 * J ^ (-cR) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max Cr 0 * J ^ (-c) := mul_le_mul_of_nonneg_left hJc (le_max_right _ _)
    _ ≤ C' * J ^ (-c) := mul_le_mul_of_nonneg_right (max_le h1 h0) (by positivity)

/-- The pair of the target is a pair of (17.2) once `T ≤ J^{ν/2}`, `4 ≤ T`, `c ≤ ν/2`. -/
lemma isM12Pair_of {J r ν c T E E₁ E₂ η : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hν : 0 < ν) (hc : c ≤ ν / 2) (hT : 4 ≤ T)
    (hJT : T ≤ J ^ (ν / 2)) (h1 : r ^ 2 * |E₁ - E| ≤ J ^ c) (h2 : r ^ 2 * |E₂ - E| ≤ J ^ c) (h3 : J ^ (-c) ≤ r ^ 2 * η)
    (h4 : r ^ 2 * η ≤ J ^ c) :
    IsM12Pair J r ν E ((E₁ : ℂ) + (η : ℂ) * Complex.I) ((E₂ : ℂ) - (η : ℂ) * Complex.I) := by
  have hcν : J ^ c ≤ J ^ (ν / 2) := Real.rpow_le_rpow_of_exponent_le hJ hc
  have hνν : J ^ (ν / 2) ≤ J ^ ν := Real.rpow_le_rpow_of_exponent_le hJ (half_le_self hν.le)
  have hsq : J ^ ν = J ^ (ν / 2) * J ^ (ν / 2) := by
    rw [← Real.rpow_add (one_pos.trans_le hJ)]
    ring_nf
  have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_cast
  refine ⟨E₁, E₂, η, rfl, rfl, ?_, ?_, h4.trans (hcν.trans hνν)⟩
  · rw [hr2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  · exact (Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg ((hc.trans (half_le_self hν.le))))).trans h3

end QD.Onelength

/-- **Proposition 3.5**; proof Proposition 3.5. -/
theorem QD.Onelength.proof : QD.PHomog.Stmt → QD.PResponse.Stmt → QD.BrownianFamilyExists.Stmt → QD.Onelength.Stmt := by
  intro hH hR hBF μc cstar R hμ a b ha hab hb
  obtain ⟨hprob, hc0, hc12, -, -, -, -⟩ := id hμ
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Ce₁, q₁, m₁, hH'⟩ := hH cstar hc0 hc12 a b ha hab hb
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, Ce₂, q₂, m₂, hR'⟩ := hR cstar hc0 hc12 a b ha hab hb
  filter_upwards [QD.Onelength.eventually_exists_admissible (min ν₁ ν₂) (min γ₁ γ₂) (lt_min hν₁ hν₂) (lt_min hγ₁ hγ₂)
    (fun x y z => max (Ce₁ x y z) (Ce₂ x y z)) (fun C => max (q₁ C) (q₂ C)) (fun q => max (m₁ q) (m₂ q))]
    with B ⟨p, hpB, hp, i1, i2, i3, i4, hpν, hpγ, Cemp, hCe, hqs, hqm, hm⟩
  subst hpB
  obtain ⟨C, hC⟩ := hH' p hp i1 i2 i3 i4 (hpν.trans (min_le_left _ _)) (hpγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCe) ((le_max_left _ _).trans hqs) hqm ((le_max_left _ _).trans hm)
  obtain ⟨M₁, hM₁⟩ := hC R
  obtain ⟨cR, hcR, ν, hν, hνC⟩ := hR' p hp i1 i2 i3 i4 (hpν.trans (min_le_right _ _)) (hpγ.trans (min_le_right _ _))
    Cemp ((le_max_right _ _).trans hCe) ((le_max_right _ _).trans hqs) hqm ((le_max_right _ _).trans hm) μc R hμ
  obtain ⟨Cr, hCr⟩ := hνC ν hν le_rfl
  obtain ⟨M₂, CD, hM₂⟩ := hCr 0 1 one_pos
  refine ⟨min cR (ν / 2), C, ((max M₁ M₂ : ℕ) : ℝ), lt_min hcR (half_pos hν), ?_, ?_⟩
  · intro M hM E hE j J sol hsol
    have hM' : M₁ ≤ M := le_trans (le_max_left _ _) (by exact_mod_cast hM)
    obtain ⟨-, ⟨A, hA⟩, hall, -⟩ :=
      hM₁ μc hμ M hM' E (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem ha hb hE) j sol hsol
    exact ⟨⟨A, hA⟩, (hall A hA).2.1, fun A' hA' Ā hĀ => ((hall A' hA').2.2 Ā hĀ).1⟩
  · intro f₁ f₂ hf₁ hs₁ hf₂ hs₂
    obtain ⟨K₁, hK₁⟩ := QD.Onelength.exists_isTestFunctionWithin hf₁ hs₁
    obtain ⟨K₂, hK₂⟩ := QD.Onelength.exists_isTestFunctionWithin hf₂ hs₂
    obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = max (max K₁ K₂) 4 := ⟨_, rfl⟩
    have hT4 : 4 ≤ T := hTd ▸ le_max_right _ _
    obtain ⟨C', hC'd⟩ : ∃ C' : ℝ, C' = max (max Cr CD) (T ^ (400 * p.B / ν)) := ⟨_, rfl⟩
    have hC'r : Cr ≤ C' := hC'd ▸ (le_max_left _ _).trans (le_max_left _ _)
    have hC'D : CD ≤ C' := hC'd ▸ (le_max_right _ _).trans (le_max_left _ _)
    have hC'T : T ^ (400 * p.B / ν) ≤ C' := hC'd ▸ le_max_right _ _
    have hC'0 : 0 ≤ C' := (Real.rpow_nonneg (by linarith only [hT4]) _).trans hC'T
    refine ⟨C', ?_⟩
    intro M hM E hE j J sol hsol A hA r hr1 hr2 Λ hΛ E₁ E₂ η h1 h2 h3 h4 z₁ z₂ ρJ u hu
    have hJ1 : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
    have hJ0 : 0 < J := one_pos.trans_le hJ1
    have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr1
    have hB0 : 0 < p.B := by
      obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
      have := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
      linarith only [this, hb3]
    have := hprob
    by_cases hJT : T ≤ J ^ (ν / 2)
    · have hJν : T ≤ J ^ ν := hJT.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (half_le_self hν.le))
      have ht₁ : IsTestFunctionWithin (J ^ ν) f₁ :=
        hK₁ _ (le_trans (le_max_left _ _) (hTd ▸ (le_max_left _ _) |>.trans hJν))
      have ht₂ : IsTestFunctionWithin (J ^ ν) f₂ :=
        hK₂ _ (le_trans (le_max_right _ _) (hTd ▸ (le_max_left _ _) |>.trans hJν))
      have hpair : IsM12Pair J r ν E z₁ z₂ :=
        QD.Onelength.isM12Pair_of hJ1 hr0 hν (min_le_right _ _) hT4 hJT h1 h2 h3 h4
      have hη : 0 < η := by
        have : 0 < r ^ 2 * η := (Real.rpow_pos_of_pos hJ0 _).trans_le h3
        exact pos_of_mul_pos_right this (by positivity)
      have hzim : 0 < z₁.im := by simpa [z₁] using hη
      obtain ⟨a₀, hΛa, -⟩ := id hΛ
      subst hΛa
      have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (by exact_mod_cast hM)
      refine QD.Onelength.inputLaw_le_of_realizations hBF ?_ ?_
      · exact measurableSet_lt measurable_const
          ((QD.Onelength.measurable_pairing _ r f₁ f₂ z₁ z₂).sub_const _).norm
      intro Ω mΩ P ℱ W X hW hX hlaw
      have hbad := hM₂ M hM2 E hE j r a₀ hr1 hr2 hΛ sol hsol A hA ∅ (by simp) (by simp) Ω mΩ P ℱ W X hW hX hlaw
      refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro x hω hgood
        obtain ⟨⟨g, hg⟩, hall⟩ := hgood
        have hresp := ((hall g hg).1 z₁ z₂ (Or.inl (Or.inl hpair)) f₁ f₂ ht₁ ht₂).1 (Or.inl hpair) u (by
          simp only [hzim, ↓reduceIte]
          exact hu)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, QD.Onelength.cubeInputOf_one, matResolvent] at hω
        exact absurd (hresp.1.trans (QD.Onelength.mul_rpow_neg_le hJ1 (min_le_left _ _) hC'r hC'0)) (not_le.2 hω)
      · rw [Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_right hC'D (inv_nonneg.2 hr0.le)
    · have : IsProbabilityMeasure (inputLaw (M := M) μc) := by
        unfold inputLaw
        infer_instance
      have hrT : r ≤ T ^ (400 * p.B / ν) := by
        refine hr2.trans (le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) (not_le.1 hJT).le (by positivity)))
        rw [← Real.rpow_mul hJ0.le]
        congr 1
        field_simp
        ring_nf
      refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      rw [← div_eq_mul_inv, one_le_div hr0]
      exact hrT.trans hC'T
