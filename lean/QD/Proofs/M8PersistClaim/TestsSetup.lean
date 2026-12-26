module

public import QD.Proofs.M8PersistClaim.TestsPath
public import QD.Proofs.M8PersistClaim.Positivity
public import QD.Statements.M1.Stability
public import QD.Lib.BranchSel
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.RangeOne
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.M8GoodSet.Cap

/-!
# Small facts for applying Proposition 8.11 to the comparison (§13.5)

The corrections after `s₀` as a finite set of `ℝ≥0` (`exists_corrFinset`); at a correction the top order after it is three
less than before it (`qmaxP_of_corr`); the upper solution is the branch selected by `branchSel` (`branchSel_of_upper`);
the comparison path tends to its left limit from the left when `Ĥ` is continuous (`tendsto_comparisonPath_left`); the margin
`δ` of the branch at real energies in `[min a 0, max b 0]` (`lam_bound`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The corrections after `s₀` form a finite set of `ℝ≥0`. -/
lemma exists_corrFinset {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (s₀ : ℝ) :
    ∃ T : Finset ℝ≥0, ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u := by
  classical
  refine ⟨((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).preimage NNReal.coe_injective.injOn).toFinset.filter
    fun u => s₀ < u, fun u => ?_⟩
  simp

/-- At a correction time, one more correction remains at the left side than at the right side. -/
lemma correctionsFrom_eq {ℓ ℓin t : ℝ} (hL : 1 ≤ ℓin) (ht : M8.IsCorrectionTime ℓ ℓin t) :
    M8.correctionsFrom ℓ ℓin t = M8.correctionsAfter ℓ ℓin t + 1 := by
  have e : {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ t ≤ s'} =
      insert t {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ t < s'} := by
    ext s'
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨h, hts⟩
      rcases hts.lt_or_eq with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl h'.symm
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨h, h'.le⟩
  rw [M8.correctionsFrom, M8.correctionsAfter, e, Set.ncard_insert_of_notMem (fun h => lt_irrefl t h.2)
    ((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).subset fun _ h => h.1)]

/-- At a correction `t ≥ s₀` the top order of `JumpSystem` is the left top order minus three. -/
lemma qmaxP_of_corr {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0} (hL : 1 ≤ ℓin)
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) (qstar : ℕ) {t : ℝ≥0} (ht : s₀ ≤ t)
    (hc : M8.IsCorrectionTime ℓ ℓin t) :
    qmaxP qstar T t = M8.qMax qstar (M8.correctionsFrom ℓ ℓin t) - 3 := by
  rw [qmaxP_eq_qMax hT qstar ht, correctionsFrom_eq hL hc, M8.qMax, M8.qMax]
  omega

/-- A branch at a parameter in the upper half-plane is the upper solution. -/
lemma upper_of_branch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hz : 0 < z.im) (h : M4.IsStabilityBranch H S s z g) : IsUpperSolution H S s z g :=
  h.resolve_right fun h' => hz.ne' h'.1

/-- `branchSel` selects the upper solution. -/
lemma branchSel_of_upper {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (h : IsUpperSolution H (walkMatrix c Λ) t z g) :
    QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t z H = g :=
  QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg ht0 ht1
    (upper_of_branch h.1 (QD.Lib.BranchSel.branchSel_spec ⟨g, Or.inl h⟩)) h

/-- `branchSel` is the upper solution when the input is Hermitian (Proposition 5.1). -/
lemma upper_branchSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) : IsUpperSolution H (walkMatrix c Λ) t z (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t z H) := by
  obtain ⟨g, hg, -⟩ := (hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH t ht0 ht1).1 z hz
  exact upper_of_branch hz (QD.Lib.BranchSel.branchSel_spec ⟨g, Or.inl hg⟩)

/-- `Ĥ_s` has range one. -/
lemma isRangeOne_hermitianBM {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (ω : Ω) : IsRangeOne (hermitianBM S W s ω) :=
  QD.Lib.RangeOne.isRangeOne_sum_direction S fun ι => W ι.toLattice s ω

/-- `R = L^{ν₀}` at `ν₀ = 10⁻¹⁶` is the radius of §13. -/
lemma lengthR_radius (L : ℝ) : M3.lengthR L (1 / 10 ^ 16) = M8.radius L := by
  rw [M3.lengthR, M8.radius]
  norm_num

/-- The coercion `ℝ≥0 → ℝ` maps left neighbourhoods to left neighbourhoods. -/
lemma tendsto_coe_nhdsLT (t : ℝ≥0) : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hu => NNReal.coe_lt_coe.2 hu)

variable {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- Just before `t` there are no corrections, so the path is its left limit there. -/
lemma eventually_comparisonPath_eq (hL : 1 ≤ ℓin) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, M8.comparisonPath ℓ ℓin Hhat Ytilde u = M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u := by
  have hfin := QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL
  have hv : ∀ᶠ u in 𝓝[<] t, ∀ s ∈ hfin.toFinset.filter (· < t), s < u :=
    (Filter.eventually_all_finset _).2 fun s hs =>
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (Finset.mem_filter.1 hs).2)
  filter_upwards [hv, self_mem_nhdsWithin] with u hu hut
  exact QD.Lib.M8Path.comparisonPath_of_not hL fun hc =>
    lt_irrefl u (hu u (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hc, hut⟩))

/-- The comparison path tends to its left limit from the left when `Ĥ` is continuous. -/
lemma tendsto_comparisonPath_left (hL : 1 ≤ ℓin) (hH : Continuous Hhat) (t : ℝ) :
    Tendsto (fun u => M8.comparisonPath ℓ ℓin Hhat Ytilde u) (𝓝[<] t)
      (𝓝 (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t)) :=
  (QD.Lib.M8Path.tendsto_comparisonPathLeft hL hH t).congr'
    ((eventually_comparisonPath_eq hL t).mono fun _ h => h.symm)

/-- Real energies in `[min a 0, max b 0]` are bounded by `max |a| |b|`. -/
lemma abs_le_of_mem {a b E : ℝ} (hE : E ∈ Set.Icc (min a 0) (max b 0)) : |E| ≤ max |a| |b| := by
  have h1 : -|a| ≤ min a 0 := le_min (neg_abs_le a) (neg_nonpos.2 (abs_nonneg a))
  have h2 : max b 0 ≤ |b| := max_le (le_abs_self b) (abs_nonneg b)
  have h3 := le_max_left |a| |b|
  have h4 := le_max_right |a| |b|
  rw [abs_le]
  exact ⟨by linarith [hE.1], by linarith [hE.2]⟩

lemma max_abs_lt {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) : max |a| |b| < 2 :=
  max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)

/-- The margin of the branch: `1/2 + δ ≤ |m_sc(E)^{-2} - 1/2|` with `δ = √(9/4 - B²/2) - 1/2 > 0`, `B = max |a| |b|`. -/
lemma lam_bound {a b E : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hE : E ∈ Set.Icc (min a 0) (max b 0)) :
    E ^ 2 ≤ 4 ∧ 0 < Real.sqrt (9 / 4 - max |a| |b| ^ 2 / 2) - 1 / 2 ∧
      1 / 2 + (Real.sqrt (9 / 4 - max |a| |b| ^ 2 / 2) - 1 / 2) ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by
  have hB := max_abs_lt ha hab hb
  have hB0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hE2 : E ^ 2 ≤ max |a| |b| ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg E) (abs_le_of_mem hE) 2
  have hB2 : max |a| |b| ^ 2 < 4 := by nlinarith
  have hE4 : E ^ 2 ≤ 4 := by linarith
  refine ⟨hE4, ?_, ?_⟩
  · rw [sub_pos, Real.lt_sqrt (by norm_num)]
    linarith
  · rw [add_sub_cancel, ← Real.sqrt_sq (norm_nonneg ((mscBoundary E * mscBoundary E)⁻¹ - 1 / 2)),
      QD.Lib.BranchRegularity.norm_lam_sub_half_sq hE4]
    exact Real.sqrt_le_sqrt (by linarith)

end QD.M8PersistClaim
