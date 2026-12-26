module

public import QD.Proofs.M8Distances.Step3Circ
public import QD.Proofs.M8Distances.Step3Incl

/-!
# Lemma 13.8, Step 3, Step 3: the tails at the stop, in the forms of `event_subset_fail`

`StopSet`: the stopped setting of Step 3 on `[s_in, σ]` (the outputs of `exists_stretchStop` and `stop_live`, with the Brownian
family `W` of the filtration `ℱ`, `R = M8.radius L`): the per-time hypotheses shared by `increments_of_live`, `cont_tail`,
`circ_tail` and `circLoc_tail`, and the band clause for `farCoeff_of_stop`.

From it, at `A = univ` of the probability measure `P`:
* `StopSet.block_le` (`increments_of_live`, horizon `s_b`): the union over the blocks of the block failure sets at a threshold
  `δ ≥ CR^{200}υ(1 + √(w/M))` has probability `≤ |Λ|²Ce^{CM - c'w}`;
* `StopSet.cont_le` (`cont_tail`, horizon `s₁`): the two continued-pair failure sets (`l = true`: `G^*`, `l = false`: `G`) at a
  threshold `β ≥ CR^{2000}(√(wυ) + υ)` each have probability `≤ Cn³e^{-c'w}`;
* `StopSet.circ_le` (`circ_tail` and `circ_whole_of_fail`, horizon `s₁`): on an interval with `3(1 - s_in) < η` (`h̃ > 2h`), the
  `C°` failure set (relative norm `> β_C ≥ 4β/3`) has probability `≤ Cn³e^{-c'w}`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

open QD.Lib.PairIncrement QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The stopped setting of Step 3** on `[s_in, σ]`. See the module docstring. -/
structure StopSet {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (c : Cond) (𝒢 : Finpartition Λ) (n qs : ℕ) (L ε₂ E η : ℝ) (sIn : ℝ≥0)
    (σ : Ω → ℝ≥0) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) : Prop where
  brown : IsBrownianFamily P ℱ W
  isStop : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))
  le_stop : ∀ ω, sIn ≤ σ ω
  meas : ∀ t, sIn ≤ t → Measurable[ℱ t] (H' t)
  herm : ∀ t ω, (H' t ω).IsHermitian
  form : ∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
    ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι
  cont : ∀ ω, Continuous fun t => H' t ω
  adapt : StronglyAdapted ℱ g
  gcont : ∀ ω, ContinuousOn (fun t => g t ω) (Icc sIn (σ ω))
  live : ∀ t ω, sIn ≤ t → t ≤ σ ω →
    IsUpperSolution (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))
      (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)) * cplx (walkMatrix c Λ))) ∧
    LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L (M8.radius L) ε₂ E η t (H' t ω) (g t ω) ∧
    BandClause L qs t (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))

namespace StopSet

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c : Cond} {𝒢 : Finpartition Λ} {n qs : ℕ} {L ε₂ E η : ℝ} {sIn : ℝ≥0}
  {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

lemma gcont_min (h : StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g) (s : ℝ≥0) :
    ∀ ω, ContinuousOn (fun t => g t ω) (Icc sIn (min (σ ω) s)) :=
  fun ω => (h.gcont ω).mono (Icc_subset_Icc_right (min_le_left _ _))

lemma branch_min (h : StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g) (s : ℝ≥0) :
    ∀ t ω, sIn ≤ t → t ≤ min (σ ω) s →
      IsUpperSolution (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)) * cplx (walkMatrix c Λ))) :=
  fun t ω h1 h2 => ⟨(h.live t ω h1 (h2.trans (min_le_left _ _))).1, (h.live t ω h1 (h2.trans (min_le_left _ _))).2.1⟩

lemma live_min (h : StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g) (s : ℝ≥0) :
    ∀ t ω, sIn ≤ t → t ≤ min (σ ω) s →
      LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L (M3.lengthR L ((10 : ℝ) ^ (-16 : ℤ))) ε₂ E η t (H' t ω) (g t ω) :=
  fun t ω h1 h2 => (h.live t ω h1 (h2.trans (min_le_left _ _))).2.2.1

lemma prob_univ (h : StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g) : P univ = 1 :=
  haveI := h.brown.1
  measure_univ

end StopSet

lemma nu_pos : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ) := by positivity

lemma nu_le : (10 : ℝ) ^ (-16 : ℤ) ≤ 1 / 10 ^ 16 := by rw [zpow_neg]; norm_num

/-- A union over pairs of blocks of sets of probability `≤ x` has probability `≤ |ι|²x`. -/
lemma measure_iUnion₂_le_card {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} [Fintype ι]
    (B : ι → ι → Set Ω) {x : ℝ} (h : ∀ i j, P (B i j) ≤ ENNReal.ofReal x) :
    P (⋃ i, ⋃ j, B i j) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * x) := by
  calc P (⋃ i, ⋃ j, B i j) ≤ ∑ i, P (⋃ j, B i j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ∑ j, P (B i j) := Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, ENNReal.ofReal x := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * x) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc]

/-- **The block tail at the stop** (`increments_of_live`, horizon `s_b`). See the module docstring. -/
theorem StopSet.block_le (hInc : QD.Increments.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ (𝒢 : Finpartition Λ) (qs : ℕ),
    ∀ (sIn sb : ℝ≥0) (h₀ : ℝ), sIn ≤ sb → (sb : ℝ) ≤ 1 →
      (∀ t : ℝ≥0, sIn ≤ t → t ≤ sb → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
      {g : ℝ≥0 → Ω → Λ → ℂ}, StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g →
    ∀ w δ : ℝ, 1 ≤ w → C * M8.radius L ^ 200 * L ^ (-(4 / 100 : ℝ)) * (1 + √(w / M)) ≤ δ →
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
      shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)
    P (⋃ x : Λ, ⋃ y : Λ, {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) sb ∧
        δ < matOpNorm (block (G t₂ ω - G t₁ ω) x y)}) ≤
      ENNReal.ofReal ((Fintype.card Λ : ℝ) ^ 2 * (C * Real.exp (C * M - c' * w))) := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hmain⟩ := increments_of_live hInc hc0 hc1 ha hab hb
  refine ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, ?_⟩
  intro L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 qs sIn sb h₀ hsb hb1 hh Ω mΩ P ℱ W σ H' g hS w δ hw hδ G
  have key := (hmain _ nu_pos nu_le L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 true 𝒢 sIn sb h₀ hsb hb1 hh
    Ω mΩ P ℱ W hS.brown σ hS.isStop hS.le_stop H' g (hS.meas sIn le_rfl) (fun ω => hS.herm sIn ω)
    (fun t ω h => hS.form t ω h) hS.adapt (hS.gcont_min sb) (hS.live_min sb) w hw).2.2
  refine measure_iUnion₂_le_card _ fun x y => ?_
  have k := key x y univ MeasurableSet.univ
  rw [univ_inter, hS.prob_univ, mul_one] at k
  refine le_trans (measure_mono fun ω hω => ?_) k
  obtain ⟨t₁, t₂, h1, h12, h2, hgt⟩ := hω
  rw [(rfl : M8.radius L = M3.lengthR L ((10 : ℝ) ^ (-16 : ℤ)))] at hδ
  exact ⟨t₁, t₂, h1, h12, h2, lt_of_le_of_lt hδ hgt⟩

/-- **The continued-pair tails at the stop** (`cont_tail`, horizon `s₁`). See the module docstring. -/
theorem StopSet.cont_le (hInc : QD.Increments.Stmt) (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt)
    (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ (𝒢 : Finpartition Λ) (qs : ℕ),
    ∀ (sIn s₁ : ℝ≥0) (h₀ : ℝ), sIn ≤ s₁ → (s₁ : ℝ) ≤ 1 →
      (∀ t : ℝ≥0, sIn ≤ t → t ≤ s₁ → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
      {g : ℝ≥0 → Ω → Λ → ℂ}, StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g →
    ∀ w β : ℝ, 1 ≤ w → M3.incrementBound C (M8.radius L) w (L ^ (-(4 / 100 : ℝ))) ≤ β →
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω)
    P {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s₁ ∧
        β < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t₂) (twoRes (G t₂ ω) (G t₂ ω)ᴴ) -
          continuation S (s₁ - t₁) (twoRes (G t₁ ω) (G t₁ ω)ᴴ)))} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) ∧
    P {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s₁ ∧
        β < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t₂) (twoRes (G t₂ ω) (G t₂ ω)) -
          continuation S (s₁ - t₁) (twoRes (G t₁ ω) (G t₁ ω))))} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hmain⟩ := cont_tail hInc hIF hito hcont hIE hc0 hc1 ha hab hb
  refine ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, ?_⟩
  intro L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 qs sIn s₁ h₀ hs hs1 hh Ω mΩ P ℱ W σ H' g hS w β hw hβ S G
  have key := fun l => hmain _ nu_pos nu_le L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 l 𝒢 sIn s₁ h₀ hs hs1
    hh Ω mΩ P ℱ W hS.brown σ hS.isStop hS.le_stop H' g hS.meas hS.herm (fun t ω h => hS.form t ω h) hS.cont hS.adapt
    (hS.gcont_min s₁) (hS.branch_min s₁) (hS.live_min s₁) w hw univ MeasurableSet.univ
  have kt := key true
  have kf := key false
  simp only [univ_inter, hS.prob_univ, mul_one] at kt kf
  have st : ∀ t ω, sideRes (H' t ω) S t true ⟨E, η⟩ (g t ω) = (G t ω)ᴴ := fun t ω => by
    rw [sideRes_ite (hS.herm t ω)]; rfl
  have sf : ∀ t ω, sideRes (H' t ω) S t false ⟨E, η⟩ (g t ω) = G t ω := fun t ω => by
    rw [sideRes_ite (hS.herm t ω)]; rfl
  refine ⟨le_trans (measure_mono fun ω hω => ?_) kt, le_trans (measure_mono fun ω hω => ?_) kf⟩
  · obtain ⟨t₁, t₂, h1, h12, h2, hgt⟩ := hω
    refine ⟨t₁, t₂, h1, h12, h2, ?_⟩
    change _ < matOpNorm (_ • (continuation S _ (twoRes (G t₂ ω) (sideRes (H' t₂ ω) S t₂ true ⟨E, η⟩ (g t₂ ω))) -
      continuation S _ (twoRes (G t₁ ω) (sideRes (H' t₁ ω) S t₁ true ⟨E, η⟩ (g t₁ ω)))))
    rw [st, st]
    exact hβ.trans_lt hgt
  · obtain ⟨t₁, t₂, h1, h12, h2, hgt⟩ := hω
    refine ⟨t₁, t₂, h1, h12, h2, ?_⟩
    change _ < matOpNorm (_ • (continuation S _ (twoRes (G t₂ ω) (sideRes (H' t₂ ω) S t₂ false ⟨E, η⟩ (g t₂ ω))) -
      continuation S _ (twoRes (G t₁ ω) (sideRes (H' t₁ ω) S t₁ false ⟨E, η⟩ (g t₁ ω)))))
    rw [sf, sf]
    exact hβ.trans_lt hgt

/-- **The whole-cube `C°` tail at the stop on an interval with `h̃ > 2h`** (`circ_tail`, `circ_whole_of_fail`, horizon
`s₁`). See the module docstring. -/
theorem StopSet.circ_le (hInc : QD.Increments.Stmt) (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt)
    (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ (𝒢 : Finpartition Λ) (qs : ℕ),
    ∀ (sIn s₁ : ℝ≥0) (h₀ : ℝ), sIn ≤ s₁ → (s₁ : ℝ) ≤ 1 →
      (∀ t : ℝ≥0, sIn ≤ t → t ≤ s₁ → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
      {g : ℝ≥0 → Ω → Λ → ℂ}, StopSet P ℱ W c 𝒢 n qs L ε₂ E η sIn σ H' g →
    ∀ w β βC : ℝ, 1 ≤ w → M3.incrementBound C (M8.radius L) w (L ^ (-(4 / 100 : ℝ))) ≤ β → 4 / 3 * β ≤ βC →
      3 * (1 - (sIn : ℝ)) < η →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    P {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ min (σ ω) s₁ ∧ ENNReal.ofReal βC < relNorm (energyForm S (1 - s₁) η)
        (Matrix.of (M7.centredCircMap S (cellAverage 𝒢) (1 - s₁) Δ vs (M7.contPoint S t s₁ (G t ω) (G t ω)ᴴ)) -
          Matrix.of (M7.centredCircMap S (cellAverage 𝒢) (1 - s₁) Δ vs
            (M7.contPoint S sIn s₁ (G sIn ω) (G sIn ω)ᴴ)))} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hmain⟩ := circ_tail hInc hIF hito hcont hIE hc0 hc1 ha hab hb
  refine ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, ?_⟩
  intro L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 qs sIn s₁ h₀ hs hs1 hh Ω mΩ P ℱ W σ H' g hS w β βC hw
    hβ hβC h3 S z Δ vs G
  have k := hmain _ nu_pos nu_le L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 sIn s₁ h₀ hs hs1
    hh Ω mΩ P ℱ W hS.brown σ hS.isStop hS.le_stop H' g hS.meas hS.herm (fun t ω h => hS.form t ω h) hS.cont hS.adapt
    (hS.gcont_min s₁) (hS.branch_min s₁) (hS.live_min s₁) w hw univ MeasurableSet.univ
  simp only [univ_inter, hS.prob_univ, mul_one] at k
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hv : vs = vStarPair (scStieltjes z) (conj (scStieltjes z)) := by
    change vStarPair _ (scStieltjes (conj z)) = _
    rw [QD.Lib.Semicircle.scStieltjes_conj]
  refine le_trans (measure_mono fun ω hω => ?_) k
  obtain ⟨t, h1, h2, hgt⟩ := hω
  refine ⟨sIn, t, le_rfl, h1, h2, hβ.trans_lt ?_⟩
  rw [hv] at hgt
  exact circ_whole_of_fail hc' hdeg (NNReal.coe_le_coe.2 hs) hs1 h3 hβC hgt

end QD.M8Distances
