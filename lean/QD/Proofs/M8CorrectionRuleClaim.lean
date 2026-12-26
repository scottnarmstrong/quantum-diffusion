module

public import QD.Statements.Exist.M8CorrectionRuleClaim
public import QD.Proofs.M8CorrectionRuleClaim.Reach
public import QD.Proofs.M8CorrectionRuleClaim.Build
public import QD.Lib.CubeBox
public import QD.Lib.BranchRegularity.PathRight
public import QD.Lib.M8Stretch.Stop

/-!
# `M8CorrectionRuleClaim`: the inserted corrections exist, chosen from the information through each time

§13.2 ("At a correction time `s'` we insert a Hermitian matrix `Ỹ'_{s'}` chosen from the information
through that time"), proof of Lemma 13.6. Recursion over the finitely many correction times: the value at `s'` depends only on
the
corrections strictly before `s'` (`rule_congr`), so iterating the rule on the zero family reaches a fixed point; each iterate is
adapted (`measurable_rule`).

Input used: Proposition 5.1.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal

namespace QD.M8CorrectionRuleClaim

open QD.Lib.M8Path QD.Lib.M8Stretch

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The boxes of one insertion (proof of Lemma 13.6). -/
structure Boxes (Λ : Finset (Fin 3 → ℤ)) where
  /-- the number of boxes -/
  N : ℕ
  /-- the boxes -/
  B : Fin N → Finset (Fin 3 → ℤ)
  /-- the box of each root -/
  assign : Root Λ → Fin N
  /-- the base points -/
  xQ : Fin N → Fin 3 → ℤ

/-- The data of the rule that do not depend on the sample. -/
structure Data (Λ : Finset (Fin 3 → ℤ)) where
  /-- the averaging matrix of the grid -/
  𝒬 : Matrix Λ Λ ℂ
  /-- the constants of the initial estimate -/
  Cpr : ℝ
  qin : ℝ
  μ₀ : ℝ
  /-- the stopping threshold -/
  μ : ℝ
  /-- the energy -/
  E : ℝ
  /-- the lengths -/
  ℓ : ℝ
  ℓin : ℝ
  /-- the observation cube -/
  Λobs : Finset (Fin 3 → ℤ)
  qpol : ℕ
  qstar : ℕ

variable (D : Data Λ) (S : Matrix Λ Λ ℝ)

/-- The truncated correction at `s` built from the path just before `s` (proof of Lemma 13.6). -/
noncomputable def insertion (Hh Hdot Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Boxes Λ) (s : ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  let hT := heightLength (1 - s) 0
  let γ := QD.M3.jumpDenominators D.ℓin hT D.qstar
  let qm := M8.qMax D.qstar (M8.correctionsFrom D.ℓ D.ℓin s)
  let Hl := M8.comparisonPathLeft D.ℓ D.ℓin Hh Y s
  M8.truncatedCorrection D.ℓin qm γ
    (M8.fejerAverage hT (M8.weightFull (M8.jFin D.ℓ D.ℓin) qm D.ℓin γ (fun j => heightLength (1 - s) (M8.eta D.ℓ j))
      (fun j => shiftedResolvent Hl S s (M8.param D.E D.ℓ j) (upperSel Hl S s (M8.param D.E D.ℓ j)))))
    b.B b.assign b.xQ (M8.driftIncrement Hdot (M8.prevCorrectionTime D.ℓ D.ℓin s) s)

open Classical in
/-- One application of the rule to a family `Y` of corrections. -/
noncomputable def rule (b : ℝ → Boxes Λ) (g₀ : ℕ → Λ → ℂ) (Hh Hdot Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (s : ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if M8.IsCorrectionTime D.ℓ D.ℓin s ∧ M8.IsReachedRight S D.𝒬 D.Cpr D.qin D.μ₀ D.μ D.E D.ℓ D.ℓin D.Λobs D.qpol
      D.qstar Hh Y g₀ s then
    insertion D S Hh Hdot Y (b s) s
  else 0

lemma isHermitian_rule (b : ℝ → Boxes Λ) (g₀ : ℕ → Λ → ℂ) (Hh Hdot Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (s : ℝ) : (rule D S b g₀ Hh Hdot Y s).IsHermitian := by
  unfold rule
  split_ifs
  · exact isHermitian_truncatedCorrection _ _ _ _ _ _ _ _
  · exact Matrix.isHermitian_zero

/-- The rule at `s` depends only on the corrections strictly before `s`. -/
lemma rule_congr (hL : 1 ≤ D.ℓin) (b : ℝ → Boxes Λ) (g₀ : ℕ → Λ → ℂ)
    (Hh Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Y Y' : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ}
    (h : ∀ c, M8.IsCorrectionTime D.ℓ D.ℓin c → c < s → Y c = Y' c) :
    rule D S b g₀ Hh Hdot Y s = rule D S b g₀ Hh Hdot Y' s := by
  have e : insertion D S Hh Hdot Y (b s) s = insertion D S Hh Hdot Y' (b s) s := by
    unfold insertion
    rw [comparisonPathLeft_congr hL h]
  have h' : ∀ c, M8.IsCorrectionTime D.ℓ D.ℓin c → c < s → Y' c = Y c := fun c hc hcs => (h c hc hcs).symm
  classical
  unfold rule
  rw [e]
  exact if_congr (and_congr_right fun _ => ⟨isReachedRight_congr hL h, isReachedRight_congr hL h'⟩) rfl rfl

lemma prevCorrectionTime_mem (ℓ ℓin : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ M8.prevCorrectionTime ℓ ℓin s ∧ M8.prevCorrectionTime ℓ ℓin s ≤ s := by
  have hb : ∀ x ∈ ({0} ∪ {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ s' < s}), x ≤ s := by
    rintro x (rfl | h)
    · exact hs
    · exact h.2.le
  exact ⟨le_csSup ⟨s, hb⟩ (Or.inl rfl), csSup_le ⟨0, Or.inl rfl⟩ hb⟩

/-- The inserted matrix is measurable in the path up to `s`. -/
lemma measurable_insertion (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (hL : 1 ≤ D.ℓin) (hLℓ : D.ℓin ≤ D.ℓ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {Ω : Type*} [MeasurableSpace Ω]
    {Hh Hdot Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (b : Boxes Λ) (hHm : Measurable fun ω => Hh ω s)
    (hHH : ∀ ω u, (Hh ω u).IsHermitian)
    (hYm : ∀ c', M8.IsCorrectionTime D.ℓ D.ℓin c' → c' < s → Measurable fun ω => Y ω c')
    (hYH : ∀ ω c', M8.IsCorrectionTime D.ℓ D.ℓin c' → (Y ω c').IsHermitian)
    (hdrift : Measurable fun ω => M8.driftIncrement (Hdot ω) (M8.prevCorrectionTime D.ℓ D.ℓin s) s) :
    Measurable fun ω => insertion D (walkMatrix c Λ) (Hh ω) (Hdot ω) (Y ω) b s := by
  have hℓ : 0 < D.ℓ := by linarith
  set Hl : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => M8.comparisonPathLeft D.ℓ D.ℓin (Hh ω) (Y ω) s
    with hHl
  have hHlm : Measurable Hl := by
    refine Measurable.of_eval_matrix _ fun x y => ?_
    simp only [hHl, comparisonPathLeft_eq hL, Matrix.add_apply, Matrix.sum_apply]
    refine (Measurable.eval_matrix hHm).add (Finset.measurable_sum _ fun c' hc' => Measurable.eval_matrix ?_)
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc'
    exact hYm c' hc'.1 hc'.2
  have hHlH : ∀ ω, (Hl ω).IsHermitian := fun ω => isHermitian_comparisonPathLeft hL (hHH ω) (hYH ω) s
  refine measurable_correction (G := fun ω j => shiftedResolvent (Hl ω) (walkMatrix c Λ) s (M8.param D.E D.ℓ j)
    (upperSel (Hl ω) (walkMatrix c Λ) s (M8.param D.E D.ℓ j))) _ _ _ _ _ _ _ _ _ (fun j => ?_) hdrift
  exact QD.Lib.BranchMeasurable.measurable_shiftedResolvent hHlm
    (measurable_upperSel hstab hc0 hc1 hbox hc hdeg hM hHlm hHlH hs0 hs1 (im_param_pos hℓ D.E j))

/-- One application of the rule keeps the family adapted. -/
lemma measurable_rule (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (hL : 1 ≤ D.ℓin) (hLℓ : D.ℓin ≤ D.ℓ) (s : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Hh Hdot Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ} (b : ℝ → Boxes Λ)
    (hHm : ∀ u, 0 ≤ u → u ≤ s → Measurable fun ω => Hh ω u) (hHc : ∀ ω, Continuous (Hh ω))
    (hHH : ∀ ω u, (Hh ω u).IsHermitian)
    (hYm : ∀ c', M8.IsCorrectionTime D.ℓ D.ℓin c' → c' < s → Measurable fun ω => Y ω c')
    (hYH : ∀ ω c', M8.IsCorrectionTime D.ℓ D.ℓin c' → (Y ω c').IsHermitian)
    (hg₀m : M8.IsCorrectionTime D.ℓ D.ℓin s → ∀ j, Measurable fun ω => g₀ ω j)
    (hdrift : M8.IsCorrectionTime D.ℓ D.ℓin s →
      Measurable fun ω => M8.driftIncrement (Hdot ω) (M8.prevCorrectionTime D.ℓ D.ℓin s) s) :
    Measurable fun ω => rule D (walkMatrix c Λ) b (g₀ ω) (Hh ω) (Hdot ω) (Y ω) s := by
  classical
  by_cases hs : M8.IsCorrectionTime D.ℓ D.ℓin s
  swap
  · have e : (fun ω => rule D (walkMatrix c Λ) b (g₀ ω) (Hh ω) (Hdot ω) (Y ω) s) = fun _ => 0 :=
      funext fun ω => ite_eq_right fun h => hs h.1
    rw [e]
    exact measurable_const
  have hs0 : 0 ≤ s := (startTime_nonneg hL).trans (startTime_le_of_isCorrectionTime hL hLℓ hs)
  have hs1 : s ≤ 1 := (isCorrectionTime_lt_one hL hLℓ hs).le
  have e : (fun ω => rule D (walkMatrix c Λ) b (g₀ ω) (Hh ω) (Hdot ω) (Y ω) s) = fun ω =>
      if M8.IsReachedRight (walkMatrix c Λ) D.𝒬 D.Cpr D.qin D.μ₀ D.μ D.E D.ℓ D.ℓin D.Λobs D.qpol D.qstar (Hh ω) (Y ω)
        (g₀ ω) s then insertion D (walkMatrix c Λ) (Hh ω) (Hdot ω) (Y ω) (b s) s else 0 :=
    funext fun ω => if_congr (and_iff_right hs) rfl rfl
  rw [e]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_isReachedRight hstab hc0 hc1 hbox hc hdeg hM hL hLℓ hs hHm hHc hHH hYm hYH (hg₀m hs)
  · exact measurable_insertion D hstab hc0 hc1 hbox hc hdeg hM hL hLℓ hs0 hs1 (b s) (hHm s hs0 le_rfl) hHH hYm
      hYH (hdrift hs)

/-- **The rule has a fixed point** at the correction times: iterate it on the zero family once per correction time. -/
lemma iterate_rule_fixed (hL : 1 ≤ D.ℓin) (b : ℝ → Boxes Λ) (g₀ : ℕ → Λ → ℂ)
    (Hh Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {s : ℝ} (hs : M8.IsCorrectionTime D.ℓ D.ℓin s) :
    let T := (finite_correctionTimes (ℓ := D.ℓ) hL).toFinset
    (rule D S b g₀ Hh Hdot)^[T.card] 0 s =
      rule D S b g₀ Hh Hdot ((rule D S b g₀ Hh Hdot)^[T.card] 0) s := by
  intro T
  have key : ∀ n, ∀ s ∈ T, (T.filter (· < s)).card < n →
      (rule D S b g₀ Hh Hdot)^[n + 1] 0 s = (rule D S b g₀ Hh Hdot)^[n] 0 s := by
    intro n
    induction n with
    | zero => intro s _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s _ h
      rw [Function.iterate_succ_apply' _ (n + 1), Function.iterate_succ_apply' _ n]
      refine rule_congr D S hL b g₀ Hh Hdot fun c hc hcs => ?_
      rw [← Function.iterate_succ_apply' (rule D S b g₀ Hh Hdot) n]
      have hcT : c ∈ T := (finite_correctionTimes hL).mem_toFinset.2 hc
      refine ih c hcT (lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.le_of_lt_succ h))
      refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2
        ⟨c, Finset.mem_filter.2 ⟨hcT, hcs⟩, fun hx => (Finset.mem_filter.1 hx).2.false⟩
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hcs⟩
  have hsT : s ∈ T := (finite_correctionTimes hL).mem_toFinset.2 hs
  have hcard : (T.filter (· < s)).card < T.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨s, hsT, fun h => (Finset.mem_filter.1 h).2.false⟩)
  rw [← key _ s hsT hcard, Function.iterate_succ_apply']

/-- The boxes of every insertion, fixed from `h̃ = (1 - s')^{-1/2} ∈ [ℓin, ℓ]` alone. -/
lemma exists_boxes {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c₁ C₁ ℓ ℓin : ℝ} (hc₁ : c₁ ≤ 1 / 2) (hC₁ : 3 ≤ C₁)
    (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∃ b : ℝ → Boxes Λ, ∀ s, M8.IsCorrectionTime ℓ ℓin s →
      M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - s) 0) (b s).B (b s).assign (b s).xQ := by
  have hlen : ∀ x : ℝ, 0 < x → heightLength (1 - (1 - x ^ (-2 : ℝ))) 0 = x := by
    intro x hx
    unfold heightLength
    rw [sub_sub_cancel, add_zero, ← Real.rpow_mul hx.le]
    norm_num
  have hrange : ∀ s, M8.IsCorrectionTime ℓ ℓin s →
      1 ≤ heightLength (1 - s) 0 ∧ heightLength (1 - s) 0 ≤ n := by
    have key : ∀ x : ℝ, 1 ≤ x → x ≤ ℓ →
        1 ≤ heightLength (1 - (1 - x ^ (-2 : ℝ))) 0 ∧ heightLength (1 - (1 - x ^ (-2 : ℝ))) 0 ≤ n := by
      intro x h1 h2
      rw [hlen x (by linarith)]
      exact ⟨h1, h2.trans hℓn⟩
    rintro s (rfl | ⟨i, -, hi, rfl⟩ | rfl)
    · exact key _ hL hLℓ
    · exact key _ (hL.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two))) hi.le
    · exact key _ (hL.trans hLℓ) le_rfl
  have h1n : (1 : ℝ) ≤ n := hL.trans (hLℓ.trans hℓn)
  have hex : ∀ s : ℝ, ∃ b : Boxes Λ, M8.IsCorrectionTime ℓ ℓin s →
      M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - s) 0) b.B b.assign b.xQ := by
    intro s
    by_cases hs : M8.IsCorrectionTime ℓ ℓin s
    · obtain ⟨N, B, assign, xQ, h⟩ := exists_insertionBoxes hΛ hc₁ hC₁ (hrange s hs).1 (hrange s hs).2
      exact ⟨⟨N, B, assign, xQ⟩, fun _ => h⟩
    · obtain ⟨N, B, assign, xQ, -⟩ := exists_insertionBoxes hΛ hc₁ hC₁ le_rfl h1n
      exact ⟨⟨N, B, assign, xQ⟩, fun h => absurd h hs⟩
  exact Classical.axiomOfChoice hex

/-- A fixed point of the rule at the correction times follows the rule of §13. -/
lemma isCorrectionRule_of_fixed (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (hL : 1 ≤ D.ℓin) (hLℓ : D.ℓin ≤ D.ℓ) {c₁ C₁ : ℝ} (b : ℝ → Boxes Λ)
    (hb : ∀ s, M8.IsCorrectionTime D.ℓ D.ℓin s →
      M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - s) 0) (b s).B (b s).assign (b s).xQ)
    (g₀ : ℕ → Λ → ℂ) {Hh Hdot Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHH : ∀ u, (Hh u).IsHermitian)
    (hfix : ∀ s, M8.IsCorrectionTime D.ℓ D.ℓin s → Y s = rule D (walkMatrix c Λ) b g₀ Hh Hdot Y s) :
    M8.IsCorrectionRule (walkMatrix c Λ) D.𝒬 D.Cpr D.qin D.μ₀ D.μ D.E D.ℓ D.ℓin D.Λobs D.qpol D.qstar c₁ C₁ Hh Hdot
      Y g₀ := by
  have hℓ : 0 < D.ℓ := by linarith
  have hYH : ∀ s, M8.IsCorrectionTime D.ℓ D.ℓin s → (Y s).IsHermitian := fun s hs =>
    hfix s hs ▸ isHermitian_rule _ _ _ _ _ _ _ _
  intro s hs hT γ qm Hl
  have hs0 : 0 ≤ s := (startTime_nonneg hL).trans (startTime_le_of_isCorrectionTime hL hLℓ hs)
  have hs1 : s ≤ 1 := (isCorrectionTime_lt_one hL hLℓ hs).le
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · have hHl : Hl.IsHermitian := isHermitian_comparisonPathLeft hL hHH hYH s
    refine ⟨fun j => shiftedResolvent Hl (walkMatrix c Λ) s (M8.param D.E D.ℓ j)
      (upperSel Hl (walkMatrix c Λ) s (M8.param D.E D.ℓ j)), (b s).N, (b s).B, (b s).assign, (b s).xQ,
      fun j _ => ⟨_, (upperSel_spec hstab hc0 hc1 hbox hc hdeg hM hHl hs0 hs1 (im_param_pos hℓ D.E j)).1, rfl⟩,
      hb s hs, ?_⟩
    rw [hfix s hs, rule, ite_eq_left ⟨hs, hR⟩]
    rfl
  · rw [hfix s hs, rule, ite_eq_right fun h => hR h.2]

/-- **`M8CorrectionRuleClaim`** (§13.2, proof of Lemma 13.6). -/
theorem proof : QD.Stability.Stmt → QD.M8CorrectionRuleClaim.Stmt := by
  intro hstab cstar hc0 hc1 c₁ C₁ _ hc₁ hC₁ ℓ ℓin hL hLℓ n Λ hΛ hℓn c hc hdeg M hM 𝒬 Cpr qin μ₀ μ E Λobs qpol
    qstar S s₀ Ω mΩ P' ℱ ℱ' W What Hdot sF hlaw hcont hmeas g₀ hg₀
  have hn : 1 ≤ n := by exact_mod_cast (hL.trans (hLℓ.trans hℓn) : (1 : ℝ) ≤ n)
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  obtain ⟨b, hb⟩ := exists_boxes hΛ hc₁ hC₁ hL hLℓ hℓn
  let D : Data Λ := ⟨𝒬, Cpr, qin, μ₀, μ, E, ℓ, ℓin, Λobs, qpol, qstar⟩
  set Hh : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω with hHh
  have hHH : ∀ ω u, (Hh ω u).IsHermitian := fun ω u => isHermitian_hermitianBM _ _ _ _
  have hHc : ∀ ω, Continuous (Hh ω) := fun ω =>
    (QD.Lib.BranchRegularity.continuous_hermitianBM (S := S) fun ι => hcont ι.toLattice ω).comp
      continuous_real_toNNReal
  set T := (finite_correctionTimes (ℓ := ℓ) hL).toFinset with hT
  set Φ : Ω → (ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun ω => rule D S b (g₀ ω) (Hh ω) (fun u => Hdot u ω) with hΦ
  have hind : ∀ k : ℕ, (∀ s : ℝ≥0, Measurable[ℱ' s] fun ω => (Φ ω)^[k] 0 (s : ℝ)) ∧
      ∀ ω (u : ℝ), ((Φ ω)^[k] 0 u).IsHermitian := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => measurable_const, fun _ _ => Matrix.isHermitian_zero⟩
    | succ k ih =>
      refine ⟨fun s => ?_, fun ω u => ?_⟩
      swap
      · rw [Function.iterate_succ_apply']
        exact isHermitian_rule _ _ _ _ _ _ _ _
      have hle : ∀ u : ℝ, u ≤ s → ℱ' u.toNNReal ≤ ℱ' s := fun u hu =>
        ℱ'.mono (Real.toNNReal_le_iff_le_coe.2 hu)
      have hs₀ : M8.IsCorrectionTime ℓ ℓin s → s₀ ≤ s := fun hs =>
        Real.toNNReal_le_iff_le_coe.2 (startTime_le_of_isCorrectionTime hL hLℓ hs)
      have hstep : Measurable[ℱ' s] fun ω => rule D S b (g₀ ω) (Hh ω) (fun u => Hdot u ω) ((Φ ω)^[k] 0) s := by
        let : MeasurableSpace Ω := ℱ' s
        refine measurable_rule D hstab hc0 hc1 hbox hc hdeg hM hL hLℓ (s : ℝ) b (Hh := Hh)
          (Hdot := fun ω u => Hdot u ω) (Y := fun ω => (Φ ω)^[k] 0) (g₀ := g₀) (fun u _ hu => ?_) hHc hHH
          (fun c' hc' hcs => ?_) (fun ω c' _ => ih.2 ω c') (fun hs j => ?_) (fun hs => ?_)
        · exact (measurable_hermitianBM (m := ℱ' u.toNNReal) S fun i => hlaw.2.1.2.2.2.1 i _).mono (hle u hu) le_rfl
        · have h0 : 0 ≤ c' := (startTime_nonneg hL).trans (startTime_le_of_isCorrectionTime hL hLℓ hc')
          have h := (ih.1 c'.toNNReal).mono (hle c' hcs.le) le_rfl
          simpa only [Real.coe_toNNReal c' h0] using h
        · exact (hg₀ j).mono (ℱ'.mono (hs₀ hs)) le_rfl
        · change Measurable fun ω => M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s) s
          obtain ⟨h0, h1⟩ := prevCorrectionTime_mem ℓ ℓin s.2
          have h := hmeas (M8.prevCorrectionTime ℓ ℓin s).toNNReal s (Real.toNNReal_le_iff_le_coe.2 h1)
          have e : ((M8.prevCorrectionTime ℓ ℓin s).toNNReal : ℝ) = M8.prevCorrectionTime ℓ ℓin s :=
            Real.coe_toNNReal _ h0
          rw [e] at h
          exact h
      simpa only [Function.iterate_succ_apply'] using hstep
  refine ⟨fun ω => (Φ ω)^[T.card] 0, (hind T.card).1, fun ω => ?_⟩
  exact isCorrectionRule_of_fixed D hstab hc0 hc1 hbox hc hdeg hM hL hLℓ b hb (g₀ ω) (hHH ω)
    fun s hs => iterate_rule_fixed D S hL b (g₀ ω) (Hh ω) (fun u => Hdot u ω) hs

end QD.M8CorrectionRuleClaim
