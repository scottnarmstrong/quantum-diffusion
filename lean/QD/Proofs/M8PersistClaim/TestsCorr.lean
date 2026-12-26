module

public import QD.Proofs.M8PersistClaim.TestsData
public import QD.Proofs.M8PersistClaim.TestsNum
public import QD.Proofs.M8PersistClaim.Tests
public import QD.Lib.PersistShared2

/-!
# One correction along a sample path, and the exit time (§13.3, §13.5)

`jumpData_of`: the bounds of Lemma 13.7 (the change from `u = 0` to `u = 1`, at every retained order, in the form of the
statement), the strict tests before the correction (the left side is unstopped), the weight in `[0, K]` with `K ≤ ℓ_in`,
`U(ψ) ≥ ℓ_in⁻¹` and the dimension factor give `JumpData`, hence the jump `≤ 32 ℓ_in^{-999}` of (P3). `stepBounds_of_eq` is a
zero correction (the right side of the correction is not reached, so `Ỹ' = 0`). Step 4: `le_exitTime` (the bounds of
Definition 8.10 before `t` give `t ≤ s_ex`) and `qmaxP_left` (just before a time `t > s₀` the top order is that of the left
side
of `t`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The dimension factor of `JumpSystem` in the form of `JumpData`. -/
lemma rank_of_card {L : ℝ} {qpol : ℕ}
    (h : ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ)) :
    (Fintype.card (Λ × Fin M) : ℝ) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) := by
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, mul_comm]

/-- (8.3) with `R ≤ L` gives `U(ψ) ≥ L⁻¹`. -/
lemma testU_ge_of_basic' {n : ℕ} {L R h : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : 0 < R) (hRL : R ≤ L)
    (hB : M4.BasicBounds n L R h G₀ G) (x₀ : Λ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) : L⁻¹ ≤ M4.testU G₀ x₀ ψ :=
  (inv_anti₀ hR hRL).trans (QD.Lib.PersistShared2.testU_ge_of_basic hB x₀ hψ)

/-- `JumpData` from the bounds of Lemma 13.7 at `u = 1` and the data before the correction. -/
lemma jumpData_of {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t K : ℝ}
    {qpol qstar qm : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ qpol) (hh : 0 < heightLength (1 - t) η)
    (hpre : M8.JumpTestsStrict S g₀ G₀ G L η t qpol qstar qm)
    (hsite : ∀ k ∈ M8.ordersUpTo (qm - 3),
      let Z := orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (G' - G)
      matOpNorm Z ≤ L ^ (-1000 : ℝ) * heightLength (1 - t) η ^ 2 ∧
        (∀ x y : Λ, matOpNorm (siteProj M x * Z * siteProj M y) ≤ L ^ (-1000 : ℝ)) ∧
        ∀ x : Λ, matOpNorm (siteProj M x * Z) + matOpNorm (Z * siteProj M x) ≤ L ^ (-1000 : ℝ) * heightLength (1 - t) η)
    (hK0 : 0 ≤ K) (hKL : K ≤ L) (hw0 : ∀ x, 0 ≤ M4.weightField S g₀ x) (hwK : ∀ x, M4.weightField S g₀ x ≤ K)
    (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → L⁻¹ ≤ M4.testU G₀ x₀ ψ)
    (hrank : ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ)) :
    JumpData S g₀ G₀ G G' L η t K qpol qstar qm where
  one_le := hL
  qpol_pos := hq
  h_pos := hh
  pre := hpre
  site k hk := by
    obtain ⟨h1, h2, h3⟩ := hsite k hk
    exact siteBounds_of_jump h1 h2 h3
  K_nonneg := hK0
  K_le := hKL
  weight_nonneg := hw0
  weight_le := hwK
  testU_ge := hU
  rank := rank_of_card hrank

/-- A zero correction: equal inputs give equal resolvents, hence the bound `ε ≥ 0` on the jumps. -/
lemma stepBounds_of_eq {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t : ℝ}
    {qpol qstar q : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : G' = G) : StepBounds S g₀ G₀ L η t qpol qstar q G G' ε := by
  subst h
  exact stepBounds_self hε

/-- Step 4: if the bounds of Definition 8.10 hold on `[s_in, t)` and `t ≤ s_fin`, then `t ≤ s_ex`.
-/
lemma le_exitTime {sIn sFin t : ℝ} {ok : ℝ → Prop} (htF : t ≤ sFin) (hok : ∀ u, sIn ≤ u → u < t → ok u) :
    t ≤ M4.exitTime sIn sFin ok := by
  refine le_csInf ⟨sFin, Or.inr rfl⟩ fun u hu => ?_
  rcases hu with ⟨hu0, -, hnot⟩ | hu
  · by_contra hlt
    exact hnot (hok u hu0 (lt_of_not_ge hlt))
  · rw [Set.mem_singleton_iff.1 hu]
    exact htF

/-- The corrections at or after a time `t > s₀` in `T` are those at or after `t`. -/
lemma card_filter_ge {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) {t : ℝ≥0} (ht : s₀ < t) :
    (T.filter fun u => t ≤ u).card = M8.correctionsFrom ℓ ℓin t := by
  have e : ((↑) : ℝ≥0 → ℝ) '' ↑(T.filter fun u => t ≤ u) =
      {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ (t : ℝ) ≤ s'} := by
    ext s'
    simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu, htu⟩, rfl⟩
      exact ⟨((hT u).1 hu).1, htu⟩
    · rintro ⟨hc, hts⟩
      have h0 : 0 ≤ s' := t.2.trans hts
      refine ⟨s'.toNNReal, ⟨(hT _).2 ⟨by rwa [Real.coe_toNNReal _ h0], ?_⟩, ?_⟩, Real.coe_toNNReal _ h0⟩
      · rw [Real.coe_toNNReal _ h0]; exact ht.trans_le hts
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact hts
  rw [M8.correctionsFrom, ← e, Set.ncard_image_of_injective _ NNReal.coe_injective, Set.ncard_coe_finset]

/-- Just before a time `t > s₀` the top order is that of the left side of `t`, and the times are after `s₀`. -/
lemma qmaxP_left {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) (qstar : ℕ) {t : ℝ≥0} (ht : s₀ < t) :
    ∀ᶠ u : ℝ≥0 in 𝓝[<] t, s₀ < u ∧ qmaxP qstar T u = M8.qMax qstar (M8.correctionsFrom ℓ ℓin t) := by
  have hv : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, ∀ v ∈ T.filter fun v => v < t, v < u :=
    (Filter.eventually_all_finset _).2 fun v hv =>
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (Finset.mem_filter.1 hv).2)
  have hs : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, s₀ < u :=
    eventually_nhdsWithin_of_eventually_nhds ((NNReal.continuous_coe.tendsto t).eventually (lt_mem_nhds ht))
  filter_upwards [hv, hs, self_mem_nhdsWithin] with u hv hs hut
  refine ⟨hs, ?_⟩
  have e : (T.filter fun v => u < v) = T.filter fun v => t ≤ v := by
    refine Finset.filter_congr fun v hvT => ⟨fun huv => ?_, fun htv => lt_of_lt_of_le hut htv⟩
    by_contra hvt
    exact lt_asymm huv (hv v (Finset.mem_filter.2 ⟨hvT, lt_of_not_ge hvt⟩))
  rw [qmaxP_eq, e, card_filter_ge hT ht, M8.qMax]

end QD.M8PersistClaim
