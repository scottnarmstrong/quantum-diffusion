module

public import QD.Proofs.Box.Run
public import QD.Proofs.Box.Triple

/-!
# Proposition 13.2: a sample of the failure event on which nothing else fails (proof of Proposition 13.2)

Under the conditioned law the initialization, the persistence, the rank of the corrections, the square trace and the bound of the
diagonal blocks each fail with probability at most `1/10`; hence some sample of the failure event satisfies the box estimate.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal ENNReal

namespace QD.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Q_f` is nonnegative. -/
lemma boxdataQf_nonneg (h : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    0 ≤ M8.boxdataQf h Λobs G := by
  unfold M8.boxdataQf QD.M3.boxQ
  refine mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (add_nonneg ?_ ?_)
  all_goals
    unfold QD.M3.euclidNormSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `b < L` from `b + Q_f < L` at the last reached time-side. -/
lemma mass_lt_of_indicator {Ω : Type*} {S : Matrix Λ Λ ℝ} {Λobs : Finset (Fin 3 → ℤ)} {z : ℂ} {ℓ t Bb : ℝ}
    {RL : Set Ω} {pst : Ω → ℝ × Bool} {gst : Ω → Λ → ℂ} {Hside : Ω → ℝ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {ω : Ω} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hω : ω ∈ RL) (hp : pst ω = (t, true))
    (hH : Hside ω t true = H) (hg : g = gst ω)
    (h : Set.indicator RL (fun ω =>
      M8.boxdataMass Λobs (shiftedResolvent (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 z (gst ω)) +
        M8.boxdataQf (heightLength (1 - (pst ω).1) (M8.eta ℓ 0)) Λobs
          (shiftedResolvent (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 z (gst ω))) ω < Bb) :
    M8.boxdataMass Λobs (shiftedResolvent H S t z g) < Bb := by
  rw [Set.indicator_of_mem hω] at h
  simp only [hp] at h
  rw [hH, ← hg] at h
  exact (le_add_of_nonneg_right (boxdataQf_nonneg _ _ _)).trans_lt h

/-- **Some sample of the failure event satisfies the box estimate.** -/
lemma good_sample (hstab : QD.Stability.Stmt) (hclip : QD.M5Clipping.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P' : Measure Ω}
    [IsProbabilityMeasure P'] {F : Set Ω} (hF : P' F = 1) {W What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {sF : ℝ≥0}
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin κ C₁ r B : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {n qpol qStar : ℕ}
    {Hdot Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ} {small : Prop}
    (hsF : (sF : ℝ) = M8.finTime ℓ) (hCpr : 0 ≤ Cpr) (hqin : 0 ≤ qin) (hℓin : 2 ≤ ℓin) (hℓinℓ : ℓin ≤ ℓ)
    (hKℓ : 2 * (M8.radius ℓin + 1 + 3) ^ 3 ≤ ℓin) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hm : ‖scStieltjes (M8.param E ℓ 0)‖ ≤ 1) (hmκ : κ ≤ (scStieltjes (M8.param E ℓ 0)).im) (hμ₀ : μ₀ ≤ κ / 4)
    (hd : ℓin ^ (-0.01 : ℝ) ≤ κ / 4) (hd1 : ℓin ^ (-0.01 : ℝ) ≤ 1) (hn : 0 < n) (hΛobs : IsCubeOfSide Λobs n)
    (hsub : Λobs ⊆ Λ) (hsmall : 2 * r * ℓin ^ (10 : ℕ) ≤ (κ / 4) ^ 2 * M * n)
    (hB : B ≤ ℓin ^ (10 : ℕ) * (n : ℝ) ^ 5 / 10) :
    let S := walkMatrix c Λ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let Reached : Ω → ℝ → Bool → Prop := fun ω t side => if side = true then RR ω t else RL ω t
    let Hside : Ω → ℝ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω t side =>
      if side = true then M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t
      else M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t
    let SideLt : ℝ × Bool → ℝ × Bool → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true)
    let SideLe : ℝ × Bool → ℝ × Bool → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 = true → q.2 = true))
    (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (1 / 2) 3 (Hhat ω) (Hdot ω) (Ytilde ω)
      (g₀ ω)) →
    (∀ ω j, IsUpperSolution (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)) →
    (∀ᵐ ω ∂P', (∀ p q, IntervalIntegrable (fun u => Hdot ω u p q) volume 0 sFin) ∧
      hermitianBM S W sF ω = Hhat ω sFin + M8.driftIncrement (Hdot ω) 0 sFin) →
    P' {ω | ¬ M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hhat ω s₀)} ≤ ENNReal.ofReal (1 / 10) →
    P' {ω | RL ω s₀ ∧ ¬ (RR ω sFin ∧ M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) sFin)} ≤
      ENNReal.ofReal (1 / 10) →
    P' {ω | ¬ (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧ RR ω s'),
      ((M8.driftIncrement (Hdot ω) (M8.prevCorrectionTime ℓ ℓin s') s' - Ytilde ω s').rank : ℝ)) ≤ r} ≤
      ENNReal.ofReal (1 / 10) →
    (∀ (pst : Ω → ℝ × Bool) (gst : Ω → Λ → ℂ),
      (∀ ω, RL ω s₀ →
        SideLe (pst ω) (sFin, true) ∧ s₀ ≤ (pst ω).1 ∧ Reached ω (pst ω).1 (pst ω).2 ∧
        (∀ q : ℝ × Bool, SideLt (pst ω) q → SideLe q (sFin, true) → ¬ Reached ω q.1 q.2) ∧
        IsUpperSolution (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 (M8.param E ℓ 0) (gst ω)) →
      let Gst : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω =>
        shiftedResolvent (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 (M8.param E ℓ 0) (gst ω)
      let f : Ω → ℝ := Set.indicator {ω | RL ω s₀} fun ω =>
        M8.boxdataMass Λobs (Gst ω) + M8.boxdataQf (heightLength (1 - (pst ω).1) (M8.eta ℓ 0)) Λobs (Gst ω)
      ∃ fm : Ω → ℝ≥0∞, Measurable fm ∧ (∀ ω, ENNReal.ofReal (f ω) ≤ fm ω) ∧
        ∫⁻ ω, fm ω ∂P' ≤ ENNReal.ofReal B) →
    P' {ω | ¬ small ∧ ¬ ∀ g' : Λ → ℂ, IsUpperSolution (Hhat ω s₀) S s₀ (M8.param E ℓ 0) g' → ∀ x : Λ,
      ‖block (shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ 0) g') x x‖ ≤ C₁} ≤ ENNReal.ofReal (1 / 10) →
    ∃ ω ∈ F, Good (κ / 4) (max 10 (C₁ + 1)) E ℓ ℓin n Λobs small (((√(sF : ℝ))⁻¹ : ℝ) • hermitianBM S W sF ω) := by
  classical
  intro S s₀ sFin Hhat RL RR Reached Hside SideLt SideLe hrule hg₀ hae hB1 hB2 hB3 hB4 hB5
  have hℓin1 : 1 ≤ ℓin := by linarith
  have hℓ2 : 2 ≤ ℓ := hℓin.trans hℓinℓ
  have hsq4 : ∀ x : ℝ, 2 ≤ x → 0 < x ^ (-2 : ℝ) ∧ x ^ (-2 : ℝ) ≤ 1 / 4 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    refine ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩
    rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith only [hx])
  have hsFin : 0 ≤ sFin ∧ sFin < 1 := by
    have h := hsq4 ℓ hℓ2
    change 0 ≤ 1 - ℓ ^ (-2 : ℝ) ∧ 1 - ℓ ^ (-2 : ℝ) < 1
    constructor <;> linarith
  have hs₀0 : 0 ≤ s₀ := by
    have h := hsq4 ℓin hℓin
    change 0 ≤ 1 - ℓin ^ (-2 : ℝ)
    linarith
  have hs₀F : s₀ ≤ sFin := by
    change 1 - ℓin ^ (-2 : ℝ) ≤ 1 - ℓ ^ (-2 : ℝ)
    have := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < ℓin) hℓinℓ (by norm_num : (-2 : ℝ) ≤ 0)
    linarith
  set z := M8.param E ℓ 0 with hz
  have hz0 : 0 < z.im := by
    have e : z.im = ℓ ^ (-2 : ℝ) := by
      rw [hz]
      have e1 : (M8.param E ℓ 0).im = M8.eta ℓ 0 := by simp [M8.param]
      rw [e1, M8.eta, pow_zero, one_mul]
    rw [e]
    exact (hsq4 ℓ hℓ2).1
  have hHhat : ∀ ω u, (Hhat ω u).IsHermitian := fun ω u => QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _
  have hY : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian := fun ω =>
    isHermitian_of_rule (hrule ω)
  have hsideH : ∀ ω t side, (Hside ω t side).IsHermitian := by
    intro ω t side
    simp only [Hside]
    split_ifs
    · exact isHermitian_comparisonPath hℓin1 (hHhat ω) (hY ω) t
    · exact QD.Lib.M8Path.isHermitian_comparisonPathLeft hℓin1 (hHhat ω) (hY ω) t
  have hRL0 : ∀ ω, M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hhat ω s₀) → RL ω s₀ := fun ω h =>
    ⟨h, fun j _ => hg₀ ω j, fun u h1 h2 => absurd h2 (not_lt.2 h1)⟩
  -- the last reached time-side
  have hex : ∀ ω, RL ω s₀ → ∃ p : ℝ × Bool, SideLe p (sFin, true) ∧ s₀ ≤ p.1 ∧ Reached ω p.1 p.2 ∧
      (∀ q : ℝ × Bool, SideLt p q → SideLe q (sFin, true) → ¬ Reached ω q.1 q.2) ∧ p.1 ≤ sFin ∧
      (RL ω sFin → M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) sFin → p = (sFin, true)) := by
    intro ω h
    refine exists_lastReached hs₀F (RL ω) (M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω)) h
      fun T hT => ?_
    refine ⟨h.1, h.2.1, fun u h1 h2 => ?_⟩
    obtain ⟨t, hut, ht⟩ := hT u h1 h2
    exact ht.2.2 u h1 hut
  set pst : Ω → ℝ × Bool := fun ω => if h : RL ω s₀ then (hex ω h).choose else (sFin, true) with hpst
  set gst : Ω → Λ → ℂ := fun ω => Classical.epsilon fun g =>
    IsUpperSolution (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 z g with hgst
  have hpstS : ∀ ω (h : RL ω s₀), pst ω = (hex ω h).choose := fun ω h => dite_eq_left h
  have hpstR : ∀ ω, RL ω s₀ → s₀ ≤ (pst ω).1 ∧ (pst ω).1 ≤ sFin := by
    intro ω h
    rw [hpstS ω h]
    exact ⟨(hex ω h).choose_spec.2.1, (hex ω h).choose_spec.2.2.2.2.1⟩
  have hgstS : ∀ ω, RL ω s₀ → IsUpperSolution (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 z (gst ω) := by
    intro ω h
    have h1 := hpstR ω h
    exact Classical.epsilon_spec (p := fun g => IsUpperSolution (Hside ω (pst ω).1 (pst ω).2) S (pst ω).1 z g)
      ((hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM _ (hsideH ω _ _) (pst ω).1 (hs₀0.trans h1.1)
        (h1.2.trans hsFin.2.le)).1 z hz0).exists
  obtain ⟨fm, hfm, hf, hint⟩ := hB4 pst gst fun ω h => by
    have h1 := (hex ω h).choose_spec
    rw [← hpstS ω h] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, hgstS ω h⟩
  -- Markov's inequality for `b + Q_f`
  set Bb : ℝ := ℓin ^ (10 : ℕ) * (n : ℝ) ^ 5 with hBb
  have hBb0 : 0 < Bb := by
    have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < ℓin := by linarith
    positivity
  have hB4' : P' {ω | ENNReal.ofReal Bb ≤ fm ω} ≤ ENNReal.ofReal (1 / 10) := by
    refine (meas_ge_le_lintegral_div hfm.aemeasurable (ENNReal.ofReal_pos.2 hBb0).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul (hint.trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  -- a sample outside all the bad events
  set Nul : Set Ω := {ω | ¬ ((∀ p q, IntervalIntegrable (fun u => Hdot ω u p q) volume 0 sFin) ∧
    hermitianBM S W sF ω = Hhat ω sFin + M8.driftIncrement (Hdot ω) 0 sFin)} with hNul
  have hN0 : P' Nul = 0 := ae_iff.1 hae
  have hsample : ∀ U : Set Ω, P' U ≤ ENNReal.ofReal (1 / 2) → ∃ ω ∈ F, ω ∉ U := by
    intro U hU
    by_contra hcon
    have hFU : F ⊆ U := fun ω hω => by
      by_contra h
      exact hcon ⟨ω, hω, h⟩
    have h1 := (measure_mono (μ := P') hFU).trans hU
    rw [hF] at h1
    exact absurd h1 (not_le.2 (ENNReal.ofReal_lt_one.2 (by norm_num)))
  obtain ⟨ω, hωF, hω⟩ := hsample
    ({ω | ¬ M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hhat ω s₀)} ∪
      {ω | RL ω s₀ ∧ ¬ (RR ω sFin ∧
        M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) sFin)} ∪
      {ω | ¬ (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧ RR ω s'),
        ((M8.driftIncrement (Hdot ω) (M8.prevCorrectionTime ℓ ℓin s') s' - Ytilde ω s').rank : ℝ)) ≤ r} ∪
      {ω | ENNReal.ofReal Bb ≤ fm ω} ∪
      {ω | ¬ small ∧ ¬ ∀ g' : Λ → ℂ, IsUpperSolution (Hhat ω s₀) S s₀ z g' → ∀ x : Λ,
        ‖block (shiftedResolvent (Hhat ω s₀) S s₀ z g') x x‖ ≤ C₁} ∪ Nul) (by
    have e : ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) +
        ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + 0 := by
      have h10 : (0 : ℝ) ≤ 1 / 10 := by norm_num
      rw [add_zero, ← ENNReal.ofReal_add h10 h10, ← ENNReal.ofReal_add (by norm_num) h10,
        ← ENNReal.ofReal_add (by norm_num) h10, ← ENNReal.ofReal_add (by norm_num) h10]
      norm_num
    rw [e]
    refine (measure_union_le _ _).trans (add_le_add ?_ hN0.le)
    refine (measure_union_le _ _).trans (add_le_add ?_ hB5)
    refine (measure_union_le _ _).trans (add_le_add ?_ hB4')
    refine (measure_union_le _ _).trans (add_le_add ?_ hB3)
    exact (measure_union_le _ _).trans (add_le_add hB1 hB2))
  simp only [Set.mem_union, not_or] at hω
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hω
  have hRLs := hRL0 ω (not_not.1 h1)
  have hRU : RR ω sFin ∧ M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) sFin :=
    not_not.1 fun h => h2 ⟨hRLs, h⟩
  have hrank := not_not.1 h3
  have hN := not_not.1 h6
  have hp : pst ω = (sFin, true) := by
    rw [hpstS ω hRLs]
    exact (hex ω hRLs).choose_spec.2.2.2.2.2 hRU.1.1 hRU.1.2
  have hsq : ∀ g : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) sFin) S sFin z g →
      M8.boxdataMass Λobs (shiftedResolvent (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) sFin) S sFin z g) ≤
        ℓin ^ (10 : ℕ) * (n : ℝ) ^ 5 := by
    intro g hg
    have hg' := hgstS ω hRLs
    have hH : Hside ω sFin true = M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) sFin := ite_eq_left rfl
    rw [hp] at hg'
    change IsUpperSolution (Hside ω sFin true) S sFin z (gst ω) at hg'
    rw [hH] at hg'
    have e : g = gst ω := ((hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM _
      (isHermitian_comparisonPath hℓin1 (hHhat ω) (hY ω) sFin) sFin hsFin.1 hsFin.2.le).1 z hz0).unique hg hg'
    have h7 := (hf ω).trans_lt (not_le.1 h4)
    rw [ENNReal.ofReal_lt_ofReal_iff hBb0] at h7
    exact le_of_lt (mass_lt_of_indicator (RL := {ω | RL ω s₀}) (pst := pst) (gst := gst) (Hside := Hside) hRLs hp hH e h7)
  obtain ⟨Y, hbb, hdiag⟩ := deterministic_at hstab hclip hc0 hc1 hbox hc hdeg hM (H := hermitianBM S W sF ω) (C₁ := C₁)
    hCpr hqin hℓin hℓinℓ hKℓ hκ hκ1 hm hmκ hμ₀ hd hd1 hn hΛobs hsub
    (QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _) (hHhat ω) hN.1 hN.2 (hrule ω) hRU.1 hRU.2 hrank hsmall hsq
  refine ⟨ω, hωF, Y, ?_, fun hs => ?_⟩
  · rw [hsF]
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbb
    refine ⟨b1, b2, b3, b4, b5.trans ?_, b6⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · have h7 := hdiag (not_not.1 fun h => h5 ⟨hs, h⟩)
    exact fun x hx => (h7 x hx).trans (le_max_right _ _)

end QD.Box
