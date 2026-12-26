module

public import QD.Lib.FContState.BGroups


/-!
# Proposition 11.5, Step 2: zero sums of the group increments, with one exceptional time

proof of Proposition 11.5 ("The exact integrated increment `Y` of a centered matrix on one group of roots has zero sums by
Lemma 11.3"). The hypotheses of Lemma 11.3 are available for every path on the live interval
except possibly at the end `t₀ = s_b` of the doubling interval (where the tests of the stop refer to the next interval). A single
time does not matter: integrands equal for almost every time have the same Itô integral (clause 3 of `ItoIntegralExists`),
and a time integral does not see one point (`groupIncrement_zeroSums_off`, the version of `groupIncrement_zeroSums` with an
exceptional time).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix

namespace QD.FContinuation

open QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}

/-- Almost every real time differs from `t₀`. -/
lemma ae_toNNReal_ne (t₀ : ℝ≥0) : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → s.toNNReal ≠ t₀ := by
  filter_upwards [(Set.countable_singleton (t₀ : ℝ)).ae_notMem volume] with s hs h0 he
  apply hs
  rw [Set.mem_singleton_iff, ← he, Real.coe_toNNReal _ h0]

/-- A real linear map vanishing on the noise coefficients except at one time vanishes on the martingale part. -/
lemma ae_linear_mart_eq_zero_off (hIE : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W)
    {B : κ → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {Mart : ℝ≥0 → Ω → Matrix Λ Λ ℂ} (hM : IsItoIntegral P ℱ W B Mart)
    (L : Matrix Λ Λ ℂ →ₗ[ℝ] ℂ) (t₀ : ℝ≥0) (hB : ∀ i t ω, t ≠ t₀ → L (B i t ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t, L (Mart t ω) = 0 := by
  have h := Lib.Ito.isItoIntegral_linearMap hM L
  obtain ⟨-, -, hae, hlin, -⟩ := hIE Ω mΩ P ℱ κ W hW ℂ
  have h0 : IsItoIntegral P ℱ W (fun _ _ _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
    have := hlin _ _ _ _ 0 0 h h
    simpa using this
  refine hae _ _ _ _ (ae_of_all _ fun ω i => ?_) h h0
  filter_upwards [ae_toNNReal_ne t₀] with s hs h0s
  exact hB i _ ω (hs h0s)

/-- A time integral of a function vanishing on `[a, b]` except at one time vanishes. -/
lemma timeIntegral_eq_zero_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ≥0 → E} {a b : ℝ≥0}
    (t₀ : ℝ≥0) (hab : a ≤ b) (hf : ∀ s, a ≤ s → s ≤ b → s ≠ t₀ → f s = 0) : timeIntegral f a b = 0 := by
  unfold timeIntegral
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : E)) ?_, intervalIntegral.integral_zero]
  filter_upwards [ae_toNNReal_ne t₀] with r hne hr
  rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 hab)] at hr
  have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
  refine hf _ ?_ (Real.toNNReal_le_iff_le_coe.2 hr.2) (hne hr0)
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
  exact hr.1.le

/-- **Zero sums of a group increment** whose coefficients have zero sums on the live interval except at one time `t₀`. -/
theorem groupIncrement_zeroSums_off (hIE : QD.ItoIntegralExists.Stmt) {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ Wc) {𝒮 : Finset (Root Λ)} {sIn : ℝ≥0} {σ : Ω → ℝ≥0}
    {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {D : ℝ≥0 → Ω → Matrix Λ Λ ℂ} {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hI : M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ N D I) (t₀ : ℝ≥0)
    (hN : ∀ ι t ω, sIn < t → t ≤ σ ω → t ≠ t₀ → (∀ x, ∑ y, N ι t ω x y = 0) ∧ ∀ y, ∑ x, N ι t ω x y = 0)
    (hD : ∀ t ω, sIn ≤ t → t ≤ σ ω → t ≠ t₀ → (∀ x, ∑ y, D t ω x y = 0) ∧ ∀ y, ∑ x, D t ω x y = 0)
    (hDi : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → ∀ x y,
      IntervalIntegrable (fun r : ℝ => (if r.toNNReal ≤ σ ω then D r.toNNReal ω else 0) x y) volume sIn t) :
    ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → (∀ x, ∑ y, I t ω x y = 0) ∧ ∀ y, ∑ x, I t ω x y = 0 := by
  obtain ⟨Mart, hM, hIe⟩ := hI
  have hrow : ∀ x, ∀ᵐ ω ∂P, ∀ t, rowSumL x (Mart t ω) = 0 := fun x =>
    ae_linear_mart_eq_zero_off hIE hW hM (rowSumL x) t₀ fun ι t ω ht => by
      change ∑ y, (if ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0) x y = 0
      split_ifs with h
      · exact (hN ι t ω h.2.1 h.2.2 ht).1 x
      · simp
  have hcol : ∀ y, ∀ᵐ ω ∂P, ∀ t, colSumL y (Mart t ω) = 0 := fun y =>
    ae_linear_mart_eq_zero_off hIE hW hM (colSumL y) t₀ fun ι t ω ht => by
      change ∑ x, (if ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0) x y = 0
      split_ifs with h
      · exact (hN ι t ω h.2.1 h.2.2 ht).2 y
      · simp
  filter_upwards [ae_all_iff.2 hrow, ae_all_iff.2 hcol, hDi] with ω hr hc hi t ht
  have hz : ∀ s, sIn ≤ s → s ≤ t → s ≠ t₀ → (∀ x, ∑ y, (if s ≤ σ ω then D s ω else 0) x y = 0) ∧
      ∀ y, ∑ x, (if s ≤ σ ω then D s ω else 0) x y = 0 := by
    intro s h1 _ hs
    split_ifs with h
    · exact hD s ω h1 h hs
    · simp
  rw [hIe t ω ht]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · simp only [Matrix.add_apply, Finset.sum_add_distrib]
    have e1 : ∑ y, Mart t ω x y = 0 := hr x t
    rw [e1, sum_matTimeIntegral (Z := fun s => if s ≤ σ ω then D s ω else 0) (hi t ht) x,
      timeIntegral_eq_zero_off t₀ ht fun s h1 h2 hs => (hz s h1 h2 hs).1 x, add_zero]
  · simp only [Matrix.add_apply, Finset.sum_add_distrib]
    have e1 : ∑ x, Mart t ω x y = 0 := hc y t
    rw [e1, sum_matTimeIntegral' (Z := fun s => if s ≤ σ ω then D s ω else 0) (hi t ht) y,
      timeIntegral_eq_zero_off t₀ ht fun s h1 h2 hs => (hz s h1 h2 hs).2 y, add_zero]

end QD.FContinuation
