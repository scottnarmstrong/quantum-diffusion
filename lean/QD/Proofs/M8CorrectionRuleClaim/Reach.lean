module

public import QD.Lib.InitialMeasurable
public import QD.Lib.BranchMeasurable
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.ClauseSetOpen

/-!
# `M8CorrectionRuleClaim`: whether the right side of a correction time is reached

It depends only on the corrections strictly before (`isReachedRight_congr`), and it is an event of the paths up to that time
(`measurableSet_isReachedRight`, §13.2): between consecutive correction times the comparison path is `Ĥ_u + C` with
`C` constant, and the clauses there are tested on a compact interval.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace QD.M8CorrectionRuleClaim

open QD.Lib.M8Path QD.Lib.M8Stretch QD.Lib.ClauseSetOpen

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ}

/-- A chosen upper solution (junk if there is none; used only where Proposition 5.1 gives it). -/
noncomputable def upperSel (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) : Λ → ℂ :=
  Classical.epsilon fun g => IsUpperSolution H S s z g

lemma im_param_pos (hℓ : 0 < ℓ) (E : ℝ) (j : ℕ) : 0 < (M8.param E ℓ j).im := by
  have e : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  rw [e]
  exact mul_pos (pow_pos two_pos _) (Real.rpow_pos_of_pos hℓ _)

lemma isCorrectionTime_startTime : M8.IsCorrectionTime ℓ ℓin (M8.startTime ℓin) :=
  Or.inl rfl

lemma isCorrectionTime_lt_one (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {s : ℝ} (hs : M8.IsCorrectionTime ℓ ℓin s) : s < 1 := by
  have key : ∀ x : ℝ, 0 < x → 1 - x ^ (-2 : ℝ) < 1 := fun x hx => by
    have := Real.rpow_pos_of_pos hx (-2)
    linarith
  rcases hs with rfl | ⟨i, -, -, rfl⟩ | rfl
  · exact key _ (by linarith)
  · exact key _ (mul_pos (pow_pos two_pos _) (by linarith))
  · exact key _ (by linarith)

section Stable

variable (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
  {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)

include hstab hc0 hc1 hbox hc hdeg hM

lemma upperSel_spec {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz : 0 < z.im) :
    IsUpperSolution H (walkMatrix c Λ) s z (upperSel H (walkMatrix c Λ) s z) ∧
      ∀ g, IsUpperSolution H (walkMatrix c Λ) s z g → g = upperSel H (walkMatrix c Λ) s z := by
  have h := (hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH s hs0 hs1).1 z hz
  have h1 : IsUpperSolution H (walkMatrix c Λ) s z (upperSel H (walkMatrix c Λ) s z) :=
    Classical.epsilon_spec h.exists
  exact ⟨h1, fun g hg => h.unique hg h1⟩

lemma measurable_upperSel {Ω : Type*} [MeasurableSpace Ω] {H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : Measurable H) (hH : ∀ ω, (H ω).IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ}
    (hz : 0 < z.im) : Measurable fun ω => upperSel (H ω) (walkMatrix c Λ) s z :=
  QD.Lib.BranchMeasurable.measurable_branch hstab hc0 hc1 hbox hc hdeg hM ⟨hs0, hs1⟩ hHm hH
    fun ω => Or.inl (upperSel_spec hstab hc0 hc1 hbox hc hdeg hM (hH ω) hs0 hs1 hz).1

end Stable

/-! ### Dependence on the earlier corrections only -/

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
  {g₀ : ℕ → Λ → ℂ} {Hh Y Y' : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma comparisonPathLeft_congr (hL : 1 ≤ ℓin) {u : ℝ} (h : ∀ c, M8.IsCorrectionTime ℓ ℓin c → c < u → Y c = Y' c) :
    M8.comparisonPathLeft ℓ ℓin Hh Y u = M8.comparisonPathLeft ℓ ℓin Hh Y' u := by
  rw [comparisonPathLeft_eq hL, comparisonPathLeft_eq hL]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
  exact h c hc.1 hc.2

lemma comparisonPath_congr (hL : 1 ≤ ℓin) {u : ℝ} (h : ∀ c, M8.IsCorrectionTime ℓ ℓin c → c ≤ u → Y c = Y' c) :
    M8.comparisonPath ℓ ℓin Hh Y u = M8.comparisonPath ℓ ℓin Hh Y' u := by
  rw [comparisonPath_eq hL, comparisonPath_eq hL]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
  exact h c hc.1 hc.2

lemma isReachedRight_congr (hL : 1 ≤ ℓin) {s : ℝ} (h : ∀ c, M8.IsCorrectionTime ℓ ℓin c → c < s → Y c = Y' c)
    (hR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ s) :
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y' g₀ s := by
  have hleft : ∀ u ≤ s, M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hh Y g₀ u →
      M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hh Y' g₀ u := by
    intro u hu hU
    unfold M8.UnstoppedLeft at hU ⊢
    rwa [← comparisonPathLeft_congr hL (Y := Y) fun c hc hcu => h c hc (hcu.trans_le hu)]
  refine ⟨⟨hR.1.1, hR.1.2.1, fun u hu hus => ⟨hleft u hus.le (hR.1.2.2 u hu hus).1, ?_⟩⟩, hleft s le_rfl hR.2⟩
  have hU := (hR.1.2.2 u hu hus).2
  unfold M8.UnstoppedRight at hU ⊢
  rwa [← comparisonPath_congr hL (Y := Y) fun c hc hcu => h c hc (hcu.trans_lt hus)]

/-! ### The reached event through the stretches between correction times -/

/-- The next correction time after `c`, or `s` if that comes first. -/
noncomputable def nextTime (ℓ : ℝ) {ℓin : ℝ} (hL : 1 ≤ ℓin) (s c : ℝ) : ℝ :=
  (insert s ((finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (c < ·))).min' (Finset.insert_nonempty _ _)

lemma nextTime_le (hL : 1 ≤ ℓin) (s c : ℝ) : nextTime ℓ hL s c ≤ s :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma lt_nextTime (hL : 1 ≤ ℓin) {s c : ℝ} (hcs : c < s) : c < nextTime ℓ hL s c := by
  refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hcs
  · exact (Finset.mem_filter.1 hy).2

lemma not_between_nextTime (hL : 1 ≤ ℓin) (s c : ℝ) :
    ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (c < s' ∧ s' < nextTime ℓ hL s c) := by
  intro s' hs' h
  refine (h.2.trans_le (Finset.min'_le _ s' (Finset.mem_insert_of_mem ?_))).false
  exact Finset.mem_filter.2 ⟨(finite_correctionTimes hL).mem_toFinset.2 hs', h.1⟩

lemma le_nextTime (hL : 1 ≤ ℓin) {s c u : ℝ} (hus : u ≤ s)
    (h : ∀ c', M8.IsCorrectionTime ℓ ℓin c' → c < c' → u ≤ c') : u ≤ nextTime ℓ hL s c := by
  refine Finset.le_min' _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hus
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
    exact h y hy.1 hy.2

/-- The clauses on the stretch from `c` to the next correction time (or `s`), for the input `Ĥ_u + C_c`. -/
def StretchClauses (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ : ℝ) {ℓin : ℝ} (hL : 1 ≤ ℓin) (μ : ℝ)
    (qpol qstar : ℕ) (Hh Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (s c : ℝ) : Prop :=
  ∀ u ∈ Icc c (nextTime ℓ hL s c), M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hh (M8.startTime ℓin)) g₀ u
    (Hh u + (M8.comparisonPath ℓ ℓin Hh Y c - Hh c)) (M8.qMax qstar (M8.correctionsAfter ℓ ℓin c))

lemma stretchClauses_of_reached (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {s c : ℝ}
    (hR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ s)
    (hc : M8.IsCorrectionTime ℓ ℓin c) (hcs : c < s) : StretchClauses S 𝒬 E ℓ hL μ qpol qstar Hh Y g₀ s c := by
  intro u hu
  have hcons := not_between_nextTime (ℓ := ℓ) hL s c
  have hs0 : M8.startTime ℓin ≤ u := (startTime_le_of_isCorrectionTime hL hLℓ hc).trans hu.1
  have hns := nextTime_le (ℓ := ℓ) hL s c
  rcases hu.2.lt_or_eq with hlt | heq
  · have h := (hR.1.2.2 u hs0 (hlt.trans_le hns)).2
    unfold M8.UnstoppedRight at h
    rwa [comparisonPath_stretch hL hcons hu.1 hlt, correctionsAfter_stretch hcons hu.1 hlt] at h
  · have hcu : c < u := heq ▸ lt_nextTime hL hcs
    have h : M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hh Y g₀ u := by
      rcases (hu.2.trans hns).lt_or_eq with h1 | h1
      · exact (hR.1.2.2 u hs0 h1).1
      · exact h1 ▸ hR.2
    unfold M8.UnstoppedLeft at h
    rwa [comparisonPathLeft_stretch hL hcons hcu hu.2, correctionsFrom_stretch hcons hcu hu.2] at h

/-- **The right side of the correction time `s` is reached** iff the initial data are good and the clauses hold on every earlier
stretch between correction times, its two ends included. -/
lemma isReachedRight_iff (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {s : ℝ} (hs : M8.IsCorrectionTime ℓ ℓin s) :
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ s ↔
      M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hh (M8.startTime ℓin)) ∧
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh (M8.startTime ℓin)) S (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) ∧
      M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hh Y g₀ (M8.startTime ℓin) ∧
      ∀ c, M8.IsCorrectionTime ℓ ℓin c → c < s → StretchClauses S 𝒬 E ℓ hL μ qpol qstar Hh Y g₀ s c := by
  have hs0 : M8.startTime ℓin ≤ s := startTime_le_of_isCorrectionTime hL hLℓ hs
  constructor
  · intro hR
    refine ⟨hR.1.1, hR.1.2.1, ?_, fun c hc hcs => stretchClauses_of_reached hL hLℓ hR hc hcs⟩
    rcases hs0.lt_or_eq with h | h
    · exact (hR.1.2.2 _ le_rfl h).1
    · exact h ▸ hR.2
  · rintro ⟨h1, h2, h3, h4⟩
    set T := (finite_correctionTimes (ℓ := ℓ) hL).toFinset with hT
    have hmem : ∀ c, c ∈ T ↔ M8.IsCorrectionTime ℓ ℓin c := fun c => (finite_correctionTimes hL).mem_toFinset
    have hleft : ∀ u, M8.startTime ℓin ≤ u → u ≤ s → M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hh Y g₀ u := by
      intro u hu hus
      rcases hu.lt_or_eq with hu | rfl
      swap
      · exact h3
      have hne : (T.filter (· < u)).Nonempty :=
        ⟨_, Finset.mem_filter.2 ⟨(hmem _).2 isCorrectionTime_startTime, hu⟩⟩
      set c := (T.filter (· < u)).max' hne with hcdef
      have hc := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      rw [← hcdef, hmem] at hc
      have hun : u ≤ nextTime ℓ hL s c := by
        refine le_nextTime hL hus fun c' hc' hcc => not_lt.1 fun h => ?_
        exact (hcc.trans_le (Finset.le_max' _ c' (Finset.mem_filter.2 ⟨(hmem _).2 hc', h⟩))).false
      have hcons := not_between_nextTime (ℓ := ℓ) hL s c
      have h := h4 c hc.1 (hc.2.trans_le hus) u ⟨hc.2.le, hun⟩
      unfold M8.UnstoppedLeft
      rwa [comparisonPathLeft_stretch hL hcons hc.2 hun, correctionsFrom_stretch hcons hc.2 hun]
    refine ⟨⟨h1, h2, fun u hu hus => ⟨hleft u hu hus.le, ?_⟩⟩, hleft s hs0 le_rfl⟩
    have hne : (T.filter (· ≤ u)).Nonempty :=
      ⟨_, Finset.mem_filter.2 ⟨(hmem _).2 isCorrectionTime_startTime, hu⟩⟩
    set c := (T.filter (· ≤ u)).max' hne with hcdef
    have hc := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    rw [← hcdef, hmem] at hc
    have hcs : c < s := hc.2.trans_lt hus
    have hun : u < nextTime ℓ hL s c := by
      refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hus
      rw [← hT, Finset.mem_filter, hmem] at hy
      refine not_le.1 fun h => ?_
      exact (hy.2.trans_le (Finset.le_max' _ y (Finset.mem_filter.2 ⟨(hmem _).2 hy.1, h⟩))).false
    have hcons := not_between_nextTime (ℓ := ℓ) hL s c
    have h := h4 c hc.1 hcs u ⟨hc.2, hun.le⟩
    unfold M8.UnstoppedRight
    rwa [comparisonPath_stretch hL hcons hc.2 hun, correctionsAfter_stretch hcons hc.2 hun]

/-- **"The right side of `s` is reached" is an event of the paths up to `s`.** -/
lemma measurableSet_isReachedRight (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {s : ℝ} (hs : M8.IsCorrectionTime ℓ ℓin s) {Ω : Type*} [MeasurableSpace Ω]
    {Hh Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ}
    (hHm : ∀ u, 0 ≤ u → u ≤ s → Measurable fun ω => Hh ω u) (hHc : ∀ ω, Continuous (Hh ω))
    (hHH : ∀ ω u, (Hh ω u).IsHermitian)
    (hYm : ∀ c', M8.IsCorrectionTime ℓ ℓin c' → c' < s → Measurable fun ω => Y ω c')
    (hYH : ∀ ω c', M8.IsCorrectionTime ℓ ℓin c' → (Y ω c').IsHermitian) (hg₀m : ∀ j, Measurable fun ω => g₀ ω j) :
    MeasurableSet {ω | M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (Hh ω) (Y ω)
      (g₀ ω) s} := by
  set S := walkMatrix c Λ with hS
  set s₀ := M8.startTime ℓin with hs₀
  have hℓ : 0 < ℓ := by linarith
  have hℓin : 0 < ℓin := by linarith
  have h00 : 0 ≤ s₀ := startTime_nonneg hL
  have h01 : s₀ < 1 := isCorrectionTime_lt_one hL hLℓ isCorrectionTime_startTime
  have h0s : s₀ ≤ s := startTime_le_of_isCorrectionTime hL hLℓ hs
  have hs1 : s < 1 := isCorrectionTime_lt_one hL hLℓ hs
  have hH0 : Measurable fun ω => Hh ω s₀ := hHm _ h00 h0s
  have m1 : MeasurableSet {ω | M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hh ω s₀)} :=
    hH0 (QD.Lib.InitialMeasurable.measurableSet_initialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs)
  have m2 : MeasurableSet {ω | ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)} := by
    have key : ∀ j, MeasurableSet {ω | IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)} := by
      intro j
      have hz := im_param_pos hℓ E j
      have e : {ω | IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)} =
          {ω | g₀ ω j = upperSel (Hh ω s₀) S s₀ (M8.param E ℓ j)} := by
        ext ω
        have h := upperSel_spec hstab hc0 hc1 hbox hc hdeg hM (hHH ω s₀) h00 h01.le hz
        refine ⟨fun hg => h.2 _ hg, fun hg => ?_⟩
        change IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
        have e2 : g₀ ω j = upperSel (Hh ω s₀) S s₀ (M8.param E ℓ j) := hg
        rw [e2]
        exact h.1
      rw [e]
      exact measurableSet_eq_fun (hg₀m j)
        (measurable_upperSel hstab hc0 hc1 hbox hc hdeg hM hH0 (fun ω => hHH ω s₀) h00 h01.le hz)
    have e : {ω | ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)} =
        ⋂ j ∈ Iic (M8.jFin ℓ ℓin), {ω | IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)} := by
      ext ω
      simp only [mem_iInter, mem_Iic, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.biInter (to_countable _) fun j _ => key j
  have m3 : MeasurableSet {ω | M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar (Hh ω) (Y ω) (g₀ ω) s₀} := by
    have e : {ω | M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar (Hh ω) (Y ω) (g₀ ω) s₀} =
        {ω | ∀ u ∈ Icc s₀ s₀, M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hh ω s₀) (g₀ ω) u (Hh ω u)
          (M8.qMax qstar (M8.correctionsFrom ℓ ℓin s₀))} := by
      ext ω
      simp only [Icc_self, mem_singleton_iff, forall_eq, mem_ofPred_eq, M8.UnstoppedLeft]
      rw [comparisonPathLeft_startTime hL hLℓ]
    rw [e]
    refine measurableSet_forall_stopClauses hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hℓin qpol qstar _ h00 h01 hH0
      hg₀m (fun u hu => ?_) (fun ω => (hHc ω).continuousOn) (fun u ω => hHH ω u)
    exact hHm u (h00.trans hu.1) (hu.2.trans h0s)
  have m4 : ∀ c', M8.IsCorrectionTime ℓ ℓin c' → c' < s →
      MeasurableSet {ω | StretchClauses S 𝒬 E ℓ hL μ qpol qstar (Hh ω) (Y ω) (g₀ ω) s c'} := by
    intro c' hc' hcs
    have h0c : 0 ≤ c' := h00.trans (startTime_le_of_isCorrectionTime hL hLℓ hc')
    have hns := nextTime_le (ℓ := ℓ) hL s c'
    set C : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => M8.comparisonPath ℓ ℓin (Hh ω) (Y ω) c' - Hh ω c'
      with hC
    have eC : ∀ ω, C ω = ∑ x ∈ (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ c'), Y ω x := by
      intro ω
      simp only [hC]
      rw [comparisonPath_eq hL, add_sub_cancel_left]
    have hCm : Measurable C := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [eC, Matrix.sum_apply]
      refine Finset.measurable_sum _ fun x hx => Measurable.eval_matrix ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      exact hYm x hx.1 (hx.2.trans_lt hcs)
    have hCH : ∀ ω, (C ω).IsHermitian := fun ω =>
      (isHermitian_comparisonPath hL (hHH ω) (hYH ω) c').sub (hHH ω c')
    refine measurableSet_forall_stopClauses hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hℓin qpol qstar _ h0c
      (hns.trans_lt hs1) (H := fun u ω => Hh ω u + C ω) hH0 hg₀m (fun u hu => ?_)
      (fun ω => ((hHc ω).add continuous_const).continuousOn) (fun u ω => (hHH ω u).add (hCH ω))
    refine Measurable.of_eval_matrix _ fun a b => ?_
    exact (Measurable.eval_matrix (hHm u (h0c.trans hu.1) (hu.2.trans hns))).add (Measurable.eval_matrix hCm)
  have e : {ω | M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (Hh ω) (Y ω) (g₀ ω) s} =
      {ω | M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hh ω s₀)} ∩
      ({ω | ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)} ∩
      ({ω | M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar (Hh ω) (Y ω) (g₀ ω) s₀} ∩
      ⋂ c' ∈ {c' | M8.IsCorrectionTime ℓ ℓin c' ∧ c' < s},
        {ω | StretchClauses S 𝒬 E ℓ hL μ qpol qstar (Hh ω) (Y ω) (g₀ ω) s c'})) := by
    ext ω
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, and_imp]
    exact isReachedRight_iff hL hLℓ hs
  rw [e]
  refine m1.inter (m2.inter (m3.inter (MeasurableSet.biInter ?_ fun c' h => m4 c' h.1 h.2)))
  exact ((finite_correctionTimes (ℓ := ℓ) hL).subset fun x h => h.1).countable

end QD.M8CorrectionRuleClaim
