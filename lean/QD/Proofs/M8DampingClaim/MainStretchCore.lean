module

public import QD.Proofs.M8DampingClaim.MainStretchMem
public import QD.Proofs.M8DampingClaim.MainStretchConst

/-!
# Main part of (13.21): the probability bound on one stretch at one level (proof of Lemma 13.8)

`stretch_core`: for the data of one stretch `[s_a, s_b)` (consecutive correction times), one parameter `z_j = E' + iη`, one error
`i` and one level `v ∈ [0, 1]`, with the numeric data `StretchNum` and the side conditions on the constants of Lemma 7.12
(`momC200`, `momEps`) and Lemma 7.13 (`cutC`, `cutc`, `cutL`, `cutEps`, `cutC200`, cutoff `stdCutoff`),
`P'(stretchBad … sa sb j i v δ) ≤ C n³ e^{-c' w}` with `C = cutC`, `c' = cutc`, `w = ℓ_in^{0.001}`.

Proof: the good set `stretchSet` is closed; `exists_stretchStop` gives the null set `N` and, from a bad sample off `N` (whose
start is in the good set, `bad_facts`), the stop; `itoSetup_of_stop` the Itô setting; Lemma 7.12 (with `m_* = v`) and
Lemma 7.13 (with `υ = υ_* = ℓ_in^{-0.04}`, `β = u₂ = b_T`, `u₁ = √b_T`, `A = Ω`) apply, the drifts being integrable for every
`ω` (`intervalIntegrable_comp_state`); off `N`, off the null set of Lemma 7.12 and where `Δᵢ ≤` the threshold `≤ δ`, the
sample is not bad (`bad_facts`). With no bad sample off `N` the bad set is null.

**Names.** `timeIntegral_le_of_le`, `stretch_core`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal ComplexConjugate ENNReal

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.M8Stretch

open QD.Lib.BranchSel QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A time integral over an interval of length at most one of a function bounded by `B ≥ 0` is at most `B`. -/
lemma timeIntegral_le_of_le {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) (h1 : (b : ℝ) - a ≤ 1)
    (hf : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume a b) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u, a ≤ u → u ≤ b → f u ≤ B) : timeIntegral f a b ≤ B := by
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
  have h2 : timeIntegral f a b ≤ ∫ _ in (a : ℝ)..(b : ℝ), B := by
    refine intervalIntegral.integral_mono_on hab' hf intervalIntegrable_const fun s hs => hB _ ?_ ?_
    · exact (Real.le_toNNReal_iff_coe_le (a.2.trans hs.1)).2 hs.1
    · exact Real.toNNReal_le_iff_le_coe.2 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  nlinarith

variable {cstar a b : ℝ} {c : Cond} {n : ℕ} {ℓin E' η A' μ R K d Fc n' bT : ℝ} {qstar : ℕ} {sa sb : ℝ≥0}

/-- **The probability bound on one stretch at one level** (see the module docstring). -/
theorem stretch_core (hstab : QD.Stability.Stmt) (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hDamped : QD.ExistDampedMoment.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hrc : QD.BrownianRightCont.Stmt) (hexit : QD.ExitStopping.Stmt) (hmom : QD.M3Moment.Stmt)
    (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (hbox : IsBox Λ) (hcube : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT stdCutoff qstar sa sb) (hE' : E' ∈ Icc a b)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ E ℓ : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol : ℕ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) (hz : M8.param E ℓ j = ⟨E', η⟩)
    (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ R ^ 2) (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hR : R = M3.lengthR ℓin (1 / 10 ^ 16))
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb)) {δI : ℝ} (hδI : 0 < δI)
    (hlam : 1 / 2 + δI ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) (hμδ : 2 * μ < δI)
    (hμm : μ ≤ momEps hmom hc0 hc1 ha hab hb)
    (hε₃ : momC200 hmom hc0 hc1 ha hab hb * (μ ^ (1 / 200 : ℝ) + (heightLength (1 - sa) η)⁻¹) ≤ 1)
    (hLc : cutL hcut hc0 hc1 ha hab hb ≤ ℓin) (hμc : μ ≤ cutEps hcut hc0 hc1 ha hab hb)
    (hυ : M4.upsilonJump ℓin ≤ 1) (hw : 1 ≤ ℓin ^ (1 / 1000 : ℝ)) (hbT : 0 ≤ bT) {δ : ℝ} (hδ : 0 ≤ δ)
    (hthr : cutC200 hcut hc0 hc1 ha hab hb * (n' / heightLength (1 - sa) η) ^ 200 *
        M3.incrementBound (cutC hcut hc0 hc1 ha hab hb) R (ℓin ^ (1 / 1000 : ℝ)) (M4.upsilonJump ℓin) +
      cutC hcut hc0 hc1 ha hab hb * √(ℓin ^ (1 / 1000 : ℝ)) * √bT + bT ≤ δ)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P' : Measure Ω} {ℱ' : Filtration ℝ≥0 mΩ}
    {What : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P' ℱ' What)
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ}
    (hY : ∀ s' : ℝ≥0, Measurable[ℱ' s'] fun ω => Ytilde ω (s' : ℝ))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) (i : Fin 3) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    P' (stretchBad (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar
      (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) Ytilde g₀ sa sb j i v δ) ≤
      ENNReal.ofReal (cutC hcut hc0 hc1 ha hab hb * (n : ℝ) ^ 3 *
        Real.exp (-(cutc hcut hc0 hc1 ha hab hb * ℓin ^ (1 / 1000 : ℝ)))) := by
  subst hR
  have := hW.1
  have hη := hn.eta_pos
  have hM1 := hn.one_le_M
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hE4 := sq_le_four_of_num hn
  have hsb1 := hn.sb_lt
  have hsa : (sa : ℝ) ≤ sb := NNReal.coe_le_coe.2 hn.sa_le
  have hFc : IsClosed (stretchSet (Λ := Λ) (M := M) c sa sb E' η n (M3.lengthR ℓin (1 / 10 ^ 16)) μ ℓin d qstar v) :=
    isClosed_goodSet hc0 hc hdeg hM1 hn.R_pos hη hE4 hδI hlam hsb1.le
      ((qClosed_stretchQ c hη qstar).and (qClosed_levelQ hc' hdeg hη hE4 (by linarith)))
  have hε0 : 0 ≤ momC200 hmom hc0 hc1 ha hab hb * (μ ^ (1 / 200 : ℝ) + (heightLength (1 - sa) η)⁻¹) :=
    mul_nonneg (momC200_pos hmom hc0 hc1 ha hab hb).le (add_nonneg (Real.rpow_nonneg hn.mu_pos.le _)
      (inv_nonneg.2 (zero_le_one.trans (hn.one_le_h sa le_rfl hsa))))
  obtain ⟨N, W', -, hN0, hBr, hWc, -, hstop⟩ :=
    exists_stretchStop haug hrc hexit (walkMatrix c Λ) hL hLℓ hW hY hYH hn.sa_le hn.start_le
  have hfacts := fun ω (h : ω ∈ stretchBad (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar
      (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) Ytilde g₀ sa sb j i v δ) =>
    bad_facts hstab hc0 hc1 hbox hc hdeg hn hL hCq hq hj hz hRb hRi hcons hYH hv0 hε0 hε₃ hδ h
  by_cases hex : ∃ ω ∈ stretchBad (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar
      (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) Ytilde g₀ sa sb j i v δ, ω ∉ N
  swap
  · exact (measure_mono_null (fun ω h => by_contra fun hN => hex ⟨ω, h, hN⟩) hN0).trans_le zero_le
  obtain ⟨ωp, hωp, hωpN⟩ := hex
  obtain ⟨H', D', σ, hσ, hσb, hH0, hHm, -, hHerm, -, hHc, hform, hlive, hfree⟩ :=
    hstop _ hFc ωp hωpN (hfacts ωp hωp).1
  have hset := itoSetup_of_stop hstab hc0 hc1 hbox hc hdeg hn hδI hlam hμδ hBr hWc hσ hσb hH0 hHm hHerm hHc hform hlive
  have hpar := itoParams_of_num hc0 hc1 hc hdeg hcube hn
  have hg : ∀ ω t, sa ≤ t → t ≤ σ ω → branchProc c sa sb ⟨E', η⟩ H' t ω =
      branchSel (walkMatrix c Λ) t ⟨E', η⟩ (H' t ω) := fun ω t h1 h2 => branchProc_eq h1 (h2.trans (hσb ω).2) ω
  have hle1 : ∀ ω (t : ℝ≥0), sa ≤ t → t ≤ σ ω → (sa : ℝ) ≤ t ∧ (t : ℝ) ≤ sb := fun ω t h1 h2 =>
    ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 (h2.trans (hσb ω).2)⟩
  have hpos : ∀ ω (u : ℝ≥0), sa ≤ u → u ≤ σ ω → 0 < 1 - (u : ℝ) + η := fun ω u h1 h2 => by
    linarith [(hle1 ω u h1 h2).2]
  obtain ⟨Yi, hYi⟩ := hset.exists_dampedMoment hDamped hIto hpar η i hpos
  have hpair := hset.isPairIncrement hIto hFormula hEx hpar
  have h01 : 1 ≤ heightLength (1 - (sa : ℝ)) η := hn.one_le_h sa le_rfl hsa
  -- Lemma 7.12
  have hmomae := (hmom cstar hc0 hc1 a b ha hab hb 1 le_rfl).choose_spec.choose_spec.2.2 μ hn.mu_pos hμm n Λ hcube c
    hc hdeg M hM1 E' η hE' hη.le hn.eta_le Ω mΩ P' (filt₂ P' ℱ') W' hBr sa σ hσ (fun ω => (hσb ω).1) H'
    (branchProc c sa sb ⟨E', η⟩ H') hH0 (fun ω => hHerm sa ω) (fun t ω _ => hform t ω) hset.adapted_g
    hset.continuousOn_g h01
    (fun t ω hlt => by
      obtain ⟨-, -, -, hup, hunit, hev, hlev, -⟩ := live_facts hstab hc0 hc1 hbox hc hdeg hn (hlive ω t hlt.1 hlt.2)
      have ht := hle1 ω t hlt.1 hlt.2
      simp only [hη, ↓reduceIte]
      rw [hg ω t hlt.1 hlt.2]
      exact ⟨Or.inl hup, hunit, hn.h_le_two t ht.1 ht.2, by linarith [hn.h_le_n t ht.1 ht.2], hev.2.2.2.2.2,
        fun i' => (hlev i').trans hv1⟩)
    (fun ω t hlt => by
      refine intervalIntegrable_comp_state (st := fun u => ItoSetup.state H' (branchProc c sa sb ⟨E', η⟩ H') u ω)
        (measurable_pairDriftAt (walkMatrix c Λ) ⟨E', η⟩) hlt.1
        ((hset.continuousOn_state ω).mono (Icc_subset_Icc_right hlt.2)) (B := 60 * K ^ 17 + 9 * K ^ 13)
        fun u hu1 hu2 => ?_
      have h := (live_cut hstab hc0 hc1 hbox hc hdeg hn isCubeCutoff_stdCutoff
        (hlive ω u hu1 (hu2.trans hlt.2)) i).2.2
      rw [← hg ω u hu1 (hu2.trans hlt.2)] at h
      exact pi_norm_le_of_norm_le h)
    hpair i Yi hYi
  -- Lemma 7.13
  have hcutP := ((hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2 stdCutoff
    isCubeCutoff_stdCutoff).choose_spec.2 (1 / 10 ^ 16) (by norm_num) le_rfl ℓin hLc μ hn.mu_pos hμc n Λ hcube c hc
    hdeg M hM1 E' η hE' hη.le hn.eta_le Ω mΩ P' (filt₂ P' ℱ') W' hBr sa sb σ hσ hσb hsb1.le
    (fun h => absurd h hη.ne') H' (branchProc c sa sb ⟨E', η⟩ H') (fun _ _ => M4.upsilonJump ℓin)
    (fun _ => M4.upsilonJump ℓin) n' hH0 (fun ω => hHerm sa ω) (fun t ω _ => hform t ω) hset.adapted_g
    hset.continuousOn_g (fun _ => stronglyMeasurable_const) measurable_const h01 (hn.h_le_two sb hsa le_rfl)
    (hn.h_le_n sb hsa le_rfl) hn.h_le_n'
    (fun t ω hlt => by
      obtain ⟨-, -, -, hup, -, hev, -, h4, -⟩ := live_facts hstab hc0 hc1 hbox hc hdeg hn (hlive ω t hlt.1 hlt.2)
      have ht := hle1 ω t hlt.1 hlt.2
      simp only [hη, ↓reduceIte]
      rw [hg ω t hlt.1 hlt.2]
      exact ⟨Or.inl hup, Real.rpow_pos_of_pos hn.ell_pos _, le_rfl, hυ, h4, hn.log_le, hn.half_le_h t ht.1 ht.2,
        hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1⟩)
    i (fun _ _ => bT) (fun _ => √bT) (fun _ => bT) (fun _ => measurable_const) (fun _ _ => hbT) measurable_const
    (fun _ => ⟨Real.sqrt_nonneg _, hbT⟩)
    (fun t ω hlt => by
      have h := (live_cut hstab hc0 hc1 hbox hc hdeg hn isCubeCutoff_stdCutoff (hlive ω t hlt.1 hlt.2) i).1
      rw [← hg ω t hlt.1 hlt.2] at h
      exact h)
    (fun ω => ⟨intervalIntegrable_const, by
      rw [Real.sq_sqrt hbT]
      exact timeIntegral_le_of_le hn.sa_le (by linarith [NNReal.coe_nonneg sa]) intervalIntegrable_const hbT fun _ _ _ => le_rfl⟩)
    (fun ω => by
      have hint : IntervalIntegrable (fun r : ℝ => matOpNorm (cutCoeff (heightLength (1 - (r.toNNReal : ℝ)) η) stdCutoff
          n' i (M3.residualDrift (walkMatrix c Λ) r.toNNReal
            (shiftedResolvent (H' r.toNNReal ω) (walkMatrix c Λ) r.toNNReal ⟨E', η⟩
              (branchProc c sa sb ⟨E', η⟩ H' r.toNNReal ω))
            (shiftedResolvent (H' r.toNNReal ω) (walkMatrix c Λ) r.toNNReal ⟨E', η⟩
              (branchProc c sa sb ⟨E', η⟩ H' r.toNNReal ω))ᴴ Finset.univ))) volume sa (σ ω) := by
        refine intervalIntegrable_comp_state (st := fun u => ItoSetup.state H' (branchProc c sa sb ⟨E', η⟩ H') u ω)
          (measurable_cutDriftAt (walkMatrix c Λ) ⟨E', η⟩ η stdCutoff n' i) (hσb ω).1
          (hset.continuousOn_state ω) (B := bT) fun u hu1 hu2 => ?_
        have h := (live_cut hstab hc0 hc1 hbox hc hdeg hn isCubeCutoff_stdCutoff (hlive ω u hu1 hu2) i).2.1
        rw [← hg ω u hu1 hu2] at h
        exact (Real.norm_of_nonneg (norm_nonneg _)).trans_le h
      refine ⟨hint, timeIntegral_le_of_le (hσb ω).1 (by linarith [(hle1 ω (σ ω) (hσb ω).1 le_rfl).2, NNReal.coe_nonneg sa]) hint hbT
        fun u hu1 hu2 => ?_⟩
      have h := (live_cut hstab hc0 hc1 hbox hc hdeg hn isCubeCutoff_stdCutoff (hlive ω u hu1 hu2) i).2.1
      rw [← hg ω u hu1 hu2] at h
      exact h)
    Yi hYi (ℓin ^ (1 / 1000 : ℝ)) hw univ MeasurableSet.univ
  rw [measure_univ, mul_one, univ_inter] at hcutP
  refine (measure_mono_ae ?_).trans hcutP
  have hNae : ∀ᵐ ω ∂P', ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hmomae, hNae] with ω hω hωN hωb
  by_contra hcon
  have hD := (not_lt.1 hcon).trans (ENNReal.ofReal_le_ofReal hthr)
  refine (hfacts ω hωb).2 (σ ω) (D' ω) (fun t => H' t ω) (hfree ω hωN) _ hD fun t h1 h2 => ?_
  have h := (hω v (fun t' hlt => by
    obtain ⟨-, -, -, -, -, -, hlev, -⟩ := live_facts hstab hc0 hc1 hbox hc hdeg hn (hlive ω t' hlt.1 hlt.2)
    simp only [hη, ↓reduceIte]
    rw [hg ω t' hlt.1 hlt.2]
    exact hlev i) t ⟨h1, h2⟩).1
  simp only [hη, ↓reduceIte] at h
  rw [hg ω t h1 h2, hg ω sa le_rfl (hσb ω).1] at h
  exact h

end QD.M8DampingClaim
