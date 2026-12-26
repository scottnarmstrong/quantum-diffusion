module

public import QD.Lib.M8Path
public import QD.Lib.M6Path
public import QD.Lib.RegularStop

/-!
# `QD.Lib.M8Stretch`: the comparison path on one stretch between consecutive correction times

§13.2 (the comparison path `H'_s = Ĥ_s + ∑_{s' ≤ s} Ỹ'_{s'}`) and (the stopping rule). On a
stretch `[s_a, s_b)` between consecutive correction times the path is `Ĥ_u + C` with the constant `C = H'_{s_a} - Ĥ_{s_a}`
(`comparisonPath_stretch`), and so is its left limit on `(s_a, s_b]` (`comparisonPathLeft_stretch`); the counts of the remaining
corrections are those of `s_a` (`correctionsAfter_stretch`, `correctionsFrom_stretch`). Hence, at a reached time `t ∈ (s_a, s_b)`,
the clauses of the stop hold at every `u ∈ [s_a, t]` for the input `Ĥ_u + C` with the top order of `s_a` (`clauses_of_reached`).
The inserted corrections are Hermitian (`isHermitian_Ytilde`), hence so is the path (`isHermitian_comparisonPath`), and `C` is known
at `s_a` (`measurable_corrConst`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Lib.M8Stretch

open QD.Lib.M8Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin sa sb : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma comparisonPath_stretch (hL : 1 ≤ ℓin) (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb))
    {u : ℝ} (hu : sa ≤ u) (hub : u < sb) :
    M8.comparisonPath ℓ ℓin Hhat Ytilde u = Hhat u + (M8.comparisonPath ℓ ℓin Hhat Ytilde sa - Hhat sa) := by
  rw [comparisonPath_eq hL u, comparisonPath_eq hL sa, add_sub_cancel_left]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun s hs => ?_) fun _ _ => rfl
  rw [Set.Finite.mem_toFinset] at hs
  exact ⟨fun h => not_lt.1 fun h' => hcons s hs ⟨h', h.trans_lt hub⟩, fun h => h.trans hu⟩

lemma comparisonPathLeft_stretch (hL : 1 ≤ ℓin) (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb))
    {u : ℝ} (hu : sa < u) (hub : u ≤ sb) :
    M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u = Hhat u + (M8.comparisonPath ℓ ℓin Hhat Ytilde sa - Hhat sa) := by
  rw [comparisonPathLeft_eq hL u, comparisonPath_eq hL sa, add_sub_cancel_left]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun s hs => ?_) fun _ _ => rfl
  rw [Set.Finite.mem_toFinset] at hs
  exact ⟨fun h => not_lt.1 fun h' => hcons s hs ⟨h', h.trans_le hub⟩, fun h => h.trans_lt hu⟩

lemma correctionsAfter_stretch (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) {u : ℝ}
    (hu : sa ≤ u) (hub : u < sb) : M8.correctionsAfter ℓ ℓin u = M8.correctionsAfter ℓ ℓin sa := by
  unfold M8.correctionsAfter
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, hu.trans_lt h⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, not_le.1 fun h' => hcons s hs ⟨h, h'.trans_lt hub⟩⟩

lemma correctionsFrom_stretch (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) {u : ℝ}
    (hu : sa < u) (hub : u ≤ sb) : M8.correctionsFrom ℓ ℓin u = M8.correctionsAfter ℓ ℓin sa := by
  unfold M8.correctionsFrom M8.correctionsAfter
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, hu.trans_le h⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, not_lt.1 fun h' => hcons s hs ⟨h, h'.trans_le hub⟩⟩

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
  {g₀ : ℕ → Λ → ℂ}

/-- **The clauses of the stop on the stretch**, at a reached time `t ∈ (s_a, s_b)`: they hold strictly at every `u ∈ [s_a, t]`
for the input `Ĥ_u + C`, with the top order of `s_a`. -/
theorem clauses_of_reached (hL : 1 ≤ ℓin) (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb))
    (hs0 : M8.startTime ℓin ≤ sa) {t : ℝ} (hsat : sa < t) (htb : t < sb)
    (hR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) {u : ℝ} (hu : sa ≤ u)
    (hut : u ≤ t) :
    M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hhat (M8.startTime ℓin)) g₀ u
      (Hhat u + (M8.comparisonPath ℓ ℓin Hhat Ytilde sa - Hhat sa)) (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa)) := by
  rcases hut.lt_or_eq with hlt | heq
  · have h := (hR.1.2.2 u (hs0.trans hu) hlt).2
    unfold M8.UnstoppedRight at h
    rwa [comparisonPath_stretch hL hcons hu (hlt.trans htb), correctionsAfter_stretch hcons hu (hlt.trans htb)] at h
  · subst heq
    have h := hR.2
    unfold M8.UnstoppedLeft at h
    rwa [comparisonPathLeft_stretch hL hcons hsat htb.le, correctionsFrom_stretch hcons hsat htb.le] at h

/-- The inserted corrections are Hermitian (the truncated correction, or zero). -/
lemma isHermitian_Ytilde {c₁ C₁ : ℝ} {Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hrule : M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hhat Hdot Ytilde g₀) {s : ℝ}
    (hs : M8.IsCorrectionTime ℓ ℓin s) : (Ytilde s).IsHermitian := by
  by_cases hR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ s
  · obtain ⟨G, N, B, assign, xQ, -, -, hY⟩ := (hrule s hs).1 hR
    rw [hY]
    exact isHermitian_truncatedCorrection _ _ _ _ _ _ _ _
  · rw [(hrule s hs).2 hR]
    exact Matrix.isHermitian_zero

lemma isHermitian_comparisonPath (hL : 1 ≤ ℓin) (hH : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) (t : ℝ) :
    (M8.comparisonPath ℓ ℓin Hhat Ytilde t).IsHermitian := by
  by_cases ht : M8.IsCorrectionTime ℓ ℓin t
  · rw [comparisonPath_of_isCorrectionTime hL ht]
    exact (isHermitian_comparisonPathLeft hL hH hY t).add (hY t ht)
  · rw [comparisonPath_of_not hL ht]
    exact isHermitian_comparisonPathLeft hL hH hY t

lemma isHermitian_hermitianBM {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    (hermitianBM S W s ω).IsHermitian :=
  QD.Lib.M6Path.isHermitian_input S _

lemma startTime_nonneg (hL : 1 ≤ ℓin) : 0 ≤ M8.startTime ℓin := by
  have h : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  unfold M8.startTime
  linarith

/-- **The constant of the stretch is known at `s_a`**: `H'_{s_a} - Ĥ_{s_a}` is the sum of the corrections up to `s_a`, each known at
its own time. -/
lemma measurable_corrConst {Ω : Type} {mΩ : MeasurableSpace Ω} (ℱ' : Filtration ℝ≥0 mΩ) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    {Hh Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : ∀ s' : ℝ≥0, Measurable[ℱ' s'] fun ω => Y ω (s' : ℝ))
    (s : ℝ≥0) : Measurable[ℱ' s] fun ω => M8.comparisonPath ℓ ℓin (Hh ω) (Y ω) s - Hh ω s := by
  have e : (fun ω => M8.comparisonPath ℓ ℓin (Hh ω) (Y ω) s - Hh ω s) =
      fun ω => ∑ s' ∈ (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ (s : ℝ)), Y ω s' := by
    funext ω
    rw [comparisonPath_eq hL, add_sub_cancel_left]
  rw [e]
  refine @Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ' s) _ fun a b => ?_
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun s' hs' => ?_
  obtain ⟨hc, hle⟩ := Finset.mem_filter.1 hs'
  have h0 : 0 ≤ s' := (startTime_nonneg hL).trans
    (startTime_le_of_isCorrectionTime hL hLℓ ((finite_correctionTimes hL).mem_toFinset.1 hc))
  have h := (hY s'.toNNReal).mono (ℱ'.mono (Real.toNNReal_le_iff_le_coe.2 hle)) le_rfl
  rw [Real.coe_toNNReal s' h0] at h
  exact @Measurable.eval_matrix _ _ ℂ _ Ω (ℱ' s) a b _ h

end QD.Lib.M8Stretch
