module

public import QD.Proofs.FContinuation.CMart
public import QD.Proofs.FContinuation.CCont
public import QD.Lib.Ito
public import QD.Lib.Lattice
public import QD.Lib.FContState.CPath

/-!
# Proposition 11.5, part (c): one doubling interval

On a doubling interval `[s_a, s_b]`, let `Y` solve (7.47) up to `s_b ∧ σ`. On the
event, at the times of `[s_a, s_b ∧ σ]` the variance of the displaced noise is at most `h₀^{1.55}` and the displaced drift at
most `h₀^{1.6}` (`time_bounds`), and the resolvent is continuous off a null set. Lemma 6.6 on the event
(`maximal_on_event`, `v₀ = h₀^{1.55} h₀^{-2}`) bounds the martingale part by `u = h₀^{-0.2}/4` except with probability
`2|Λ| exp(-h₀^{0.05}/32)`; integration by parts (`path_bound`) gives `‖Y‖ ≤ 2(u + h₀^{1.6} h₀^{-2}) ≤ h₀^{-0.2}` on the rest
(`interval_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.FContState

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma height_rpow_neg_two {sa η : ℝ} (hpos : 0 < 1 - sa + η) :
    heightLength (1 - sa) η ^ (-2 : ℝ) = 1 - sa + η := by
  unfold heightLength
  rw [← Real.rpow_mul hpos.le]
  norm_num

/-- **Part (c) on one doubling interval.** -/
theorem interval_bound (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Wl : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ Wl)
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) {η : ℝ} {sa sb : ℝ≥0}
    (hpos : 0 < 1 - (sb : ℝ) + η) {i : Fin 3} {σ : Ω → ℝ≥0}
    {GP : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hDM : M3.IsDampedMoment P ℱ (fun ι => Wl ι.toLattice) S η i sa (fun ω => min sb (σ ω)) GP
      (fun t ω => (GP t ω)ᴴ) Y)
    {B N : Set Ω} (hN0 : P N = 0)
    (hcont : ∀ ω ∈ B, ω ∉ N → ContinuousOn (fun t => GP t ω) (Icc sa (min sb (σ ω))))
    (htime : ∀ ω ∈ B, ∀ t : ℝ≥0, sa ≤ t → t ≤ sb → t ≤ σ ω →
      familyVariance (fun ι : CubeDirection Λ M => (((heightLength (1 - (t : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
          siteDisplace (Pi.single i 200) (pairNoise S t (GP t ω) (GP t ω)ᴴ ι)) ≤
        heightLength (1 - (sa : ℝ)) η ^ (1.55 : ℝ) ∧
      ‖(((heightLength (1 - (t : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200)
          (M3.residualDrift S t (GP t ω) (GP t ω)ᴴ Finset.univ)‖ ≤ heightLength (1 - (sa : ℝ)) η ^ (1.6 : ℝ) ∧
      IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (GP t ω) (GP t ω) * cplx S)))
    (h4 : 4 ≤ heightLength (1 - (sa : ℝ)) η ^ (0.2 : ℝ)) {w : ℝ}
    (hw : w ≤ heightLength (1 - (sa : ℝ)) η ^ (0.05 : ℝ) / 32)
    (A : Set Ω) (hA : MeasurableSet[ℱ sa] A) :
    P (A ∩ B ∩ {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧ t ≤ σ ω ∧
        heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) < matOpNorm (Y t ω)}) ≤
      ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-w)) * P A := by
  classical
  have : IsProbabilityMeasure P := hW.1
  set h₀ := heightLength (1 - (sa : ℝ)) η with hh₀
  -- the trivial case
  by_cases hab : sb < sa
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨-, t, h1, h2, -⟩
    exact absurd (h1.trans h2) (not_le.2 hab)
  push Not at hab
  have hposa : 0 < 1 - (sa : ℝ) + η := by have : (sa : ℝ) ≤ sb := hab; linarith
  have hh0 : 0 < h₀ := Real.rpow_pos_of_pos hposa _
  -- the regularized family
  let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => Wl ι.toLattice
  have hWc : IsBrownianFamily P ℱ Wc := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨N', -, hN'0, hW₂, -, -⟩ := exists_regular haug hrc hW
  have hW₂c : IsBrownianFamily P (filt₂ P ℱ) (fun ι : CubeDirection Λ M => fun t => N'ᶜ.indicator (Wl ι.toLattice t)) :=
    QD.Lib.ItoTools.brownian_subfamily hW₂ QD.Lib.toLattice_injective
  have hWW : ∀ᵐ ω ∂P, ∀ (ι : CubeDirection Λ M) t, N'ᶜ.indicator (Wl ι.toLattice t) ω = Wc ι t ω := by
    filter_upwards [ae_indicator_eq (W := Wl) hN'0] with ω hω ι t
    exact hω ι.toLattice t
  obtain ⟨Mart, hMart, hYeq⟩ := hDM
  have hB0 : ∀ (ι : CubeDirection Λ M) (t : ℝ≥0) (ω : Ω), t ≤ sa →
      (if sa < t ∧ t ≤ min sb (σ ω) then
        (((heightLength (1 - (t : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (GP t ω)
          (GP t ω)ᴴ ι) else 0) = 0 :=
    fun ι t ω ht => ite_eq_right fun h => (not_lt.2 ht) h.1
  -- the numbers
  have hdur : ((sb : ℝ) - sa) ≤ h₀ ^ (-2 : ℝ) := by rw [hh₀, height_rpow_neg_two hposa]; linarith
  have hdur0 : 0 ≤ (sb : ℝ) - sa := by have : (sa : ℝ) ≤ sb := hab; linarith
  have hv : h₀ ^ (1.55 : ℝ) * ((sb : ℝ) - sa) ≤ h₀ ^ (-0.45 : ℝ) := by
    calc h₀ ^ (1.55 : ℝ) * ((sb : ℝ) - sa) ≤ h₀ ^ (1.55 : ℝ) * h₀ ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hdur (Real.rpow_nonneg hh0.le _)
      _ = h₀ ^ (-0.45 : ℝ) := by rw [← Real.rpow_add hh0]; norm_num
  have hu0 : 0 < h₀ ^ (-0.2 : ℝ) / 4 := by have := Real.rpow_pos_of_pos hh0 (-0.2 : ℝ); linarith
  have hmaxE := maximal_on_event hIE hmax hex hW₂c hWW hMart hab hB0 (Real.rpow_nonneg hh0.le _) hv
    (Real.rpow_pos_of_pos hh0 _) hu0 B (fun ω => min sb (σ ω)) (fun ω _ => min_le_left _ _)
    (fun ω hω t h1 h2 => by
      refine le_of_eq_of_le (congrArg familyVariance (funext fun ι => ite_eq_left ⟨h1, h2⟩)) ?_
      exact (htime ω hω t h1.le (h2.trans (min_le_left _ _)) (h2.trans (min_le_right _ _))).1)
    A (le_filt₂ P ℱ sa _ hA)
  -- the exponent
  have hexp : (Fintype.card Λ + Fintype.card Λ : ℝ) * Real.exp (-((h₀ ^ (-0.2 : ℝ) / 4) ^ 2) /
      (2 * h₀ ^ (-0.45 : ℝ))) ≤ 2 * Fintype.card Λ * Real.exp (-w) := by
    have e : -((h₀ ^ (-0.2 : ℝ) / 4) ^ 2) / (2 * h₀ ^ (-0.45 : ℝ)) = -(h₀ ^ (0.05 : ℝ) / 32) := by
      have e1 : (h₀ ^ (-0.2 : ℝ)) ^ 2 = h₀ ^ (0.05 : ℝ) * h₀ ^ (-0.45 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le, ← Real.rpow_add hh0]
        norm_num
      have hne : h₀ ^ (-0.45 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh0 _).ne'
      rw [div_pow, e1]
      field_simp
      ring
    rw [e, show (Fintype.card Λ + Fintype.card Λ : ℝ) = 2 * Fintype.card Λ by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  refine le_trans (measure_mono_ae ?_) (hmaxE.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp)
    zero_le))
  filter_upwards [QD.Lib.Ito.ae_continuous_of_isItoIntegral hMart, ae_start_zero hIE hWc hMart hB0,
    measure_eq_zero_iff_ae_notMem.1 hN0] with ω hMc hM0 hωN
  rintro ⟨⟨hωA, hωB⟩, t, h1, h2, h3, hlt⟩
  refine ⟨⟨hωA, hωB⟩, ?_⟩
  by_contra hno
  have hsmall : ∀ u, sa ≤ u → u ≤ t → ‖Mart u ω‖ ≤ h₀ ^ (-0.2 : ℝ) / 4 := by
    intro u hu1 hu2
    by_contra hc
    exact hno ⟨u, hu1, le_min (hu2.trans h2) (hu2.trans h3), not_le.1 hc⟩
  have hI : Icc sa t ⊆ Icc sa (min sb (σ ω)) := Icc_subset_Icc le_rfl (le_min h2 h3)
  have hposI : ∀ u ∈ Icc sa t, 0 < 1 - (u : ℝ) + η := fun u hu => by
    have : (u : ℝ) ≤ sb := NNReal.coe_le_coe.2 (hu.2.trans h2)
    linarith
  have hpath := path_bound (η := η) (σ' := min sb (σ ω)) h1 (le_min h2 h3)
    (fun u hu1 hu2 => hposI u ⟨hu1, hu2⟩) (Y := fun u => Y u ω) (Mart := fun u => Mart u ω)
    (F := fun u => (((heightLength (1 - (u : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
      siteDisplace (Pi.single i 200) (M3.residualDrift S u (GP u ω) (GP u ω)ᴴ Finset.univ))
    (fun u hu => hYeq u ω hu) hMc.continuousOn hM0
    (continuousOn_displacedDrift hS hsymm hposI ((hcont ω hωB hωN).mono hI)
      (fun u hu => (htime ω hωB u hu.1 (hu.2.trans h2) (hu.2.trans h3)).2.2) i)
    hsmall (fun u hu1 hu2 => (htime ω hωB u hu1 (hu2.trans h2) (hu2.trans h3)).2.1)
  have ht : ((t : ℝ) - sa) ≤ h₀ ^ (-2 : ℝ) := le_trans (by have : (t : ℝ) ≤ sb := h2; linarith) hdur
  have hq : h₀ ^ (1.6 : ℝ) * h₀ ^ (-2 : ℝ) ≤ h₀ ^ (-0.2 : ℝ) / 4 := by
    have e : h₀ ^ (1.6 : ℝ) * h₀ ^ (-2 : ℝ) = h₀ ^ (-0.2 : ℝ) * (h₀ ^ (0.2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hh0, ← Real.rpow_neg hh0.le, ← Real.rpow_add hh0]
      norm_num
    rw [e]
    have hp : 0 < h₀ ^ (-0.2 : ℝ) := Real.rpow_pos_of_pos hh0 _
    have hinv : (h₀ ^ (0.2 : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc h₀ ^ (-0.2 : ℝ) * (h₀ ^ (0.2 : ℝ))⁻¹ ≤ h₀ ^ (-0.2 : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hinv hp.le
      _ = h₀ ^ (-0.2 : ℝ) / 4 := by ring
  have hfin : ‖Y t ω‖ ≤ h₀ ^ (-0.2 : ℝ) := by
    refine hpath.trans ?_
    have h16 : 0 ≤ h₀ ^ (1.6 : ℝ) := Real.rpow_nonneg hh0.le _
    have : h₀ ^ (1.6 : ℝ) * ((t : ℝ) - sa) ≤ h₀ ^ (1.6 : ℝ) * h₀ ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left ht h16
    linarith
  exact absurd hlt (not_lt.2 hfin)

end QD.FContinuation
