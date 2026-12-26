module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.Ito

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: joint Itô integrals, sums over groups, uniqueness

§11.2, proof of Proposition 11.5. The change of `C°_{τ'}(v_s, 𝒴)` is identified with the integrated increment by Itô's
formula for the state `(v, 𝒴)`. The statements Lemma 6.1, Lemma 6.2 give the Itô integrals of the components
separately; `ItoIntegralExists` (existence, uniqueness and linearity) makes them the components of one Itô integral in the
product space (`exists_joint`), and the integrals over the groups of roots add up to that over their union (`isItoIntegral_sum`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.FContState

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The squared norm of a pair is the larger squared norm. -/
lemma norm_prod_sq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (a : E₁) (b : E₂) :
    ‖(a, b)‖ ^ 2 = max (‖a‖ ^ 2) (‖b‖ ^ 2) := by
  rw [Prod.norm_def]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]

omit [Fintype κ] in
/-- The pair of two square-integrable integrands is square-integrable. -/
lemma sq_integrable_pair {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {B₁ : κ → ℝ≥0 → Ω → E₁} {B₂ : κ → ℝ≥0 → Ω → E₂}
    (h₁ : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B₁ i s.toNNReal ω‖ ^ 2) volume 0 t)
    (h₂ : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B₂ i s.toNNReal ω‖ ^ 2) volume 0 t) :
    ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ => ‖(B₁ i s.toNNReal ω, B₂ i s.toNNReal ω)‖ ^ 2) volume 0 t := by
  filter_upwards [h₁, h₂] with ω h1 h2 i t
  simp_rw [norm_prod_sq]
  exact ⟨(h1 i t).1.sup (h2 i t).1, (h1 i t).2.sup (h2 i t).2⟩

/-- **Two Itô integrals are the components of an Itô integral in the product space.** -/
lemma exists_joint (hIE : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W)
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {B₁ : κ → ℝ≥0 → Ω → E₁} {B₂ : κ → ℝ≥0 → Ω → E₂} {I₁ : ℝ≥0 → Ω → E₁} {I₂ : ℝ≥0 → Ω → E₂}
    (hp₁ : ∀ i, IsStronglyProgressive ℱ (B₁ i)) (hp₂ : ∀ i, IsStronglyProgressive ℱ (B₂ i))
    (hs₁ : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B₁ i s.toNNReal ω‖ ^ 2) volume 0 t)
    (hs₂ : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B₂ i s.toNNReal ω‖ ^ 2) volume 0 t)
    (h₁ : IsItoIntegral P ℱ W B₁ I₁) (h₂ : IsItoIntegral P ℱ W B₂ I₂) :
    ∃ J : ℝ≥0 → Ω → E₁ × E₂, IsItoIntegral P ℱ W (fun i t ω => (B₁ i t ω, B₂ i t ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, J t ω = (I₁ t ω, I₂ t ω) := by
  obtain ⟨J, hJ⟩ := (hIE Ω mΩ P ℱ κ W hW (E₁ × E₂)).1 (fun i t ω => (B₁ i t ω, B₂ i t ω))
    (fun i => fun t => (hp₁ i t).prodMk (hp₂ i t)) (sq_integrable_pair hs₁ hs₂)
  have j₁ := Lib.Ito.isItoIntegral_linearMap hJ (LinearMap.fst ℝ E₁ E₂)
  have j₂ := Lib.Ito.isItoIntegral_linearMap hJ (LinearMap.snd ℝ E₁ E₂)
  have u₁ := (hIE Ω mΩ P ℱ κ W hW E₁).2.1 B₁ _ I₁ j₁ h₁
  have u₂ := (hIE Ω mΩ P ℱ κ W hW E₂).2.1 B₂ _ I₂ j₂ h₂
  refine ⟨J, hJ, ?_⟩
  filter_upwards [u₁, u₂] with ω e₁ e₂ t
  exact Prod.ext (e₁ t) (e₂ t)

/-- The sum of Itô integrals over a finite set is the Itô integral of the sum of the integrands. -/
lemma isItoIntegral_sum (hIE : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type} (s : Finset ι)
    {B : ι → κ → ℝ≥0 → Ω → E} {I : ι → ℝ≥0 → Ω → E} (h : ∀ j ∈ s, IsItoIntegral P ℱ W (B j) (I j)) :
    IsItoIntegral P ℱ W (fun i t ω => ∑ j ∈ s, B j i t ω) (fun t ω => ∑ j ∈ s, I j t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨J, hJ⟩ := (hIE Ω mΩ P ℱ κ W hW E).1 (fun _ _ _ => 0) (fun _ => isStronglyProgressive_const ℱ 0)
      (ae_of_all _ fun _ _ _ => by simp)
    have := (hIE Ω mΩ P ℱ κ W hW E).2.2.2.1 (fun _ _ _ => 0) (fun _ _ _ => 0) J J 0 0 hJ hJ
    simpa using this
  | insert a s ha ih =>
    have hs := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hlin := (hIE Ω mΩ P ℱ κ W hW E).2.2.2.1 _ _ _ _ 1 1 (h a (Finset.mem_insert_self a s)) hs
    simp only [one_smul] at hlin
    simpa [Finset.sum_insert ha] using hlin

end QD.Lib.FContState
