module

public import QD.Statements.M6.M6MaximumClaim
public import QD.Lib.FamilyVariance
public import QD.Defs.M3.Increments
public import QD.Proofs.M6Relative.MatrixTime

/-!
# Lemma 10.7, Step 2: the maximal bound for every box at once

"By (10.29), (10.22) and `s' - s_a ≤ h₀⁻²`, simultaneously for every box and all integration endpoints up to `s'`
and the stopping time, `‖Y_{Λ'}‖ ≤ C_qM^{-0.52}`." For a finite family of Itô integrals `J_b` whose integrands have variance
at most `a` on `[s₀, s₁]` almost surely, `M6MaximumClaim` with the level `u` and a union bound over the boxes give, outside an
event
of probability at most `|β|·2|Λ|·exp(-u²/2)`, `‖J_b(s) - J_b(s₀)‖ ≤ u√((s₁ - s₀)a)` for every box `b` and every `s ∈ [s₀, s₁]`
(`box_max`). With a bound `d` of each box drift at the live times, every box increment
`J_b(t) - J_b(s₀) + ∫_{s₀}^t D_b` is then at most `u√((s₁ - s₀)a) + d(t - s₀)` at every live time (`box_increments`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

/-- **The maximal bound for all boxes at once.** -/
theorem box_max (hMax : QD.M6MaximumClaim.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {n : Type} [Fintype n] [DecidableEq n] {β : Type} [Fintype β] {B : β → κ → ℝ≥0 → Ω → Matrix n n ℂ}
    {J : β → ℝ≥0 → Ω → Matrix n n ℂ} (hJ : ∀ b, IsItoIntegral P ℱ W (B b) (J b)) {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁)
    {a : ℝ} (ha : 0 < a) (hvar : ∀ b, ∀ᵐ ω ∂P, ∀ s, s₀ ≤ s → s ≤ s₁ → familyVariance (fun i => B b i s ω) ≤ a)
    {u : ℝ} (hu : 0 < u) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (Fintype.card β * (2 * Fintype.card n) * Real.exp (-(u ^ 2) / 2)) ∧
      ∀ ω ∉ E, ∀ b, ∀ s, s₀ ≤ s → s ≤ s₁ → ‖J b s ω - J b s₀ ω‖ ≤ u * √(((s₁ : ℝ) - s₀) * a) := by
  have htI : timeIntegral (fun _ : ℝ≥0 => a) s₀ s₁ = ((s₁ : ℝ) - s₀) * a := by
    rw [timeIntegral, intervalIntegral.integral_const, smul_eq_mul]
  set Ev : β → Set Ω := fun b => {ω | s₀ < s₁ ∧ ENNReal.ofReal (u * √(timeIntegral (fun _ : ℝ≥0 => a) s₀ s₁)) ≤
      ⨆ s ∈ Set.Icc s₀ s₁, ‖J b s ω - J b s₀ ω‖ₑ} with hEv
  have hpb : ∀ b, P (Ev b) ≤ ENNReal.ofReal ((2 * Fintype.card n) * Real.exp (-(u ^ 2) / 2)) := by
    intro b
    by_cases hlt : s₀ < s₁
    swap
    · have e : Ev b = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hlt hω.1
      rw [e, measure_empty]
      exact zero_le
    have hpI : 0 < timeIntegral (fun _ : ℝ≥0 => a) s₀ s₁ := by
      rw [htI]
      exact mul_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hlt)) ha
    have h := hMax Ω mΩ P ℱ κ W hW n n (B b) (J b) (hJ b) s₀ s₁ (fun _ => a) hs intervalIntegrable_const hpI
      (hvar b) u hu
    refine le_trans (measure_mono fun ω hω => hω.2) (h.trans (le_of_eq ?_))
    congr 1
    ring
  refine ⟨⋃ b, Ev b, ?_, ?_⟩
  · refine (measure_iUnion_fintype_le P Ev).trans ?_
    refine (Finset.sum_le_sum fun b _ => hpb b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · intro ω hω b s h0 h1
    have hb : ω ∉ Ev b := fun h => hω (Set.mem_iUnion.2 ⟨b, h⟩)
    have hr0 : 0 ≤ u * √(((s₁ : ℝ) - s₀) * a) := mul_nonneg hu.le (Real.sqrt_nonneg _)
    rcases eq_or_lt_of_le h0 with heq | hlt
    · subst heq
      rw [sub_self, norm_zero]
      exact hr0
    have hlt' : s₀ < s₁ := lt_of_lt_of_le hlt h1
    have hnot : ¬ ENNReal.ofReal (u * √(timeIntegral (fun _ : ℝ≥0 => a) s₀ s₁)) ≤
        ⨆ s ∈ Set.Icc s₀ s₁, ‖J b s ω - J b s₀ ω‖ₑ := fun h => hb ⟨hlt', h⟩
    rw [not_le, htI] at hnot
    have hle : ‖J b s ω - J b s₀ ω‖ₑ ≤ ⨆ s ∈ Set.Icc s₀ s₁, ‖J b s ω - J b s₀ ω‖ₑ :=
      le_iSup₂ (f := fun s (_ : s ∈ Set.Icc s₀ s₁) => ‖J b s ω - J b s₀ ω‖ₑ) s ⟨h0, h1⟩
    have h2 := (hle.trans_lt hnot).le
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hr0] at h2
    exact h2

/-- **The box increments are small at all live times at once**, outside an event of probability `|β|·2|Λ|·exp(-u²/2)`. -/
theorem box_increments (hMax : QD.M6MaximumClaim.Stmt) {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)) {β : Type} [Fintype β] [DecidableEq β]
    (box : Root Λ → β) {B B₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)} {J D : β → ℝ≥0 → Ω → (Λ → Λ → ℂ)}
    (σ : Ω → ℝ≥0) {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁)
    (hJ : ∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
      (fun ι t ω => if box ι.root = b then B ι t ω else 0) (J b))
    (hB : ∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s₁ ∧ t ≤ σ ω then B₀ ι t ω else 0) {a d u : ℝ} (ha : 0 < a)
    (hu : 0 < u)
    (hvar : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
      familyVariance (fun ι => (Matrix.of (if box ι.root = b then B₀ ι t ω else 0) : Matrix Λ Λ ℂ)) ≤ a)
    (hd : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b, ‖(Matrix.of (D b t ω) : Matrix Λ Λ ℂ)‖ ≤ d)
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
      IntervalIntegrable (fun r : ℝ => D b r.toNNReal ω) volume s₀ t) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (Fintype.card β * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
        ‖(Matrix.of (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t) : Matrix Λ Λ ℂ)‖ ≤
          u * √(((s₁ : ℝ) - s₀) * a) + d * ((t : ℝ) - s₀) := by
  have hvar' : ∀ b, ∀ᵐ ω ∂P, ∀ s, s₀ ≤ s → s ≤ s₁ →
      familyVariance (fun ι => (Matrix.of (if box ι.root = b then B ι s ω else 0) : Matrix Λ Λ ℂ)) ≤ a := by
    intro b
    filter_upwards [hB, hvar] with ω hBω hvω s h0 h1
    by_cases hl : s ≤ σ ω
    · have e : (fun ι => (Matrix.of (if box ι.root = b then B ι s ω else 0) : Matrix Λ Λ ℂ)) =
          fun ι => (Matrix.of (if box ι.root = b then B₀ ι s ω else 0) : Matrix Λ Λ ℂ) := by
        funext ι
        simp only [hBω ι s, h0, h1, hl, and_self, ↓reduceIte]
      rw [e]
      exact hvω s h0 h1 hl b
    · have e : (fun ι => (Matrix.of (if box ι.root = b then B ι s ω else 0) : Matrix Λ Λ ℂ)) =
          fun _ => (0 : Matrix Λ Λ ℂ) := by
        funext ι
        simp only [hBω ι s, hl, and_false, ↓reduceIte, ite_self]
        rfl
      rw [e]
      have e0 : familyVariance (fun _ : CubeDirection Λ M => (0 : Matrix Λ Λ ℂ)) = 0 := by
        simp [familyVariance, matOpNorm]
      rw [e0]
      exact ha.le
  obtain ⟨E, hE, hJE⟩ := box_max hMax hW (n := Λ) (B := fun b ι t ω =>
      (Matrix.of (if box ι.root = b then B ι t ω else 0) : Matrix Λ Λ ℂ))
    (J := fun b t ω => (Matrix.of (J b t ω) : Matrix Λ Λ ℂ)) hJ hs ha hvar' hu
  refine ⟨E, hE, ?_⟩
  filter_upwards [hd, hint] with ω hdω hiω hω t h0 h1 h2 b
  have e : (Matrix.of (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t) : Matrix Λ Λ ℂ) =
      ((Matrix.of (J b t ω) : Matrix Λ Λ ℂ) - Matrix.of (J b s₀ ω)) +
        Matrix.of (∫ r in (s₀ : ℝ)..(t : ℝ), D b r.toNNReal ω) := rfl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (hJE ω hω b t h0 h1) ?_)
  refine norm_of_integral_le (NNReal.coe_le_coe.2 h0) (hiω t h0 h1 h2 b) fun r hr => ?_
  have hr0 : s₀ ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le hr.1.le
  have hr1 : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).2 hr.2
  exact hdω r.toNNReal hr0 (hr1.trans h1) (hr1.trans h2) b

end QD.M6Relative
