module

public import QD.Proofs.M8Square.StretchBdd
public import QD.Proofs.M8Square.GridEvents
public import QD.Lib.MeasurableFrame

/-!
# Lemma 13.10, item (1''): integrability of the values at the grid points on the events `E_i`

`stretch_pack` gives the integrability of `x_i = φ_j(a_i, comparisonPath a_i)` only on `E'_i`; the chain also reads `x_i`
and the jump `|x_i - l_i|` on `E_i`. On `E_i` off a null set a right branch exists at `a_i` (the `upper` field of
`GridIdent`), so the selected trace field is an upper solution, `‖G‖ ≤ η_j⁻¹` (`norm_shifted_le_inv_im`) and `φ_j ≤ K_j`
(`exists_phi_bound`): `x_i` is bounded on `E_i` off the null set, and measurable (`measurable_stretchVal`), hence
integrable there (`integrable_stretchVal_of_upper`). The jump then follows from `x_i` on `E_i` and `l_i = y_{i-1}` on
`E'_{i-1} ⊇ E_i` (`integrable_jump_of`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel QD.Lib.M8GoodSet

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`φ_j` of a measurable Hermitian input is measurable.** -/
lemma measurable_stretchVal (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (Λobs : Finset (Fin 3 → ℤ)) (Cf η : ℝ) (z : ℂ) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1) {α : Type*} {mα : MeasurableSpace α}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : Measurable H) (hH : ∀ a, (H a).IsHermitian) :
    Measurable fun a => stretchVal c Λobs Cf η z t (H a) := by
  have hg : Measurable fun a => branchSel (walkMatrix c Λ) (t : ℝ) z (H a) :=
    measurable_branchSel hstab hc0 hc1 hbox hc hdeg hM ⟨t.2, ht⟩ hHm hH
  have hΦ : Measurable fun p : ℝ≥0 × InState Λ M =>
      phiV (QD.indicator Λobs) Cf (1 + η) (((p.1 : ℝ≥0) : ℝ), Matrix.of.symm (twoRes (resAt (walkMatrix c Λ) z p)
        (resAt (walkMatrix c Λ) z p)ᴴ)) :=
    (contDiff_phiV (QD.indicator Λobs) Cf (1 + η)).continuous.measurable.comp
      ((measurable_time_fst (Λ := Λ) (M := M)).prodMk (measurable_pairAt (walkMatrix c Λ) z))
  have hH' : Measurable fun a => (Matrix.of.symm (H a) : Λ × Fin M → Λ × Fin M → ℂ) :=
    measurable_ofSymm fun i j => QD.Lib.MeasurableFrame.measurable_entry hHm i j
  have hin : Measurable fun a => ((t, (Matrix.of.symm (H a), branchSel (walkMatrix c Λ) (t : ℝ) z (H a))) :
      ℝ≥0 × InState Λ M) :=
    measurable_const.prodMk (hH'.prodMk hg)
  have e : (fun a => stretchVal c Λobs Cf η z t (H a)) = (fun p : ℝ≥0 × InState Λ M =>
      phiV (QD.indicator Λobs) Cf (1 + η) (((p.1 : ℝ≥0) : ℝ), Matrix.of.symm (twoRes (resAt (walkMatrix c Λ) z p)
        (resAt (walkMatrix c Λ) z p)ᴴ))) ∘
      fun a => ((t, (Matrix.of.symm (H a), branchSel (walkMatrix c Λ) (t : ℝ) z (H a))) : ℝ≥0 × InState Λ M) := rfl
  rw [e]
  exact hΦ.comp hin

/-- **`φ_j` is bounded where a right branch exists**, by a constant depending only on `Λ_obs`, `C_f`, `η`. -/
lemma exists_stretchVal_le_of_upper {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (Λobs : Finset (Fin 3 → ℤ)) (Cf : ℝ) {η : ℝ} (hη : 0 < η) (E' : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (t : ℝ≥0) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), (t : ℝ) ≤ 1 → H.IsHermitian →
      (∃ g, IsUpperSolution H (walkMatrix c Λ) t ⟨E', η⟩ g) → |stretchVal c Λobs Cf η ⟨E', η⟩ t H| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_phi_bound (M := M) (QD.indicator Λobs) Cf (1 + η) η⁻¹
  refine ⟨K, hK0, fun t H ht hH hg => ?_⟩
  have hsel : IsUpperSolution H (walkMatrix c Λ) t ⟨E', η⟩ (branchSel (walkMatrix c Λ) t ⟨E', η⟩ H) := by
    obtain ⟨g, hg⟩ := hg
    exact (upperSel_iff (z := ⟨E', η⟩) hη H).2 ⟨g, Or.inl hg⟩
  exact hK _ _ t.2 ht (norm_shifted_le_inv_im hc hdeg hH ht hsel)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **`φ_j` at a grid point is integrable on an event where a right branch exists off a null set.** -/
theorem integrable_stretchVal_of_upper [IsFiniteMeasure P] (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) (Λobs : Finset (Fin 3 → ℤ)) (Cf : ℝ) {η : ℝ} (hη : 0 < η) (E' : ℝ) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1)
    {H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : Measurable H) (hH : ∀ ω, (H ω).IsHermitian)
    {A N : Set Ω} (hA : MeasurableSet A) (hN : P N = 0)
    (hup : ∀ ω ∈ A, ω ∉ N → ∃ g, IsUpperSolution (H ω) (walkMatrix c Λ) t ⟨E', η⟩ g) :
    Integrable (A.indicator fun ω => stretchVal c Λobs Cf η ⟨E', η⟩ t (H ω)) P := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨K, hK0, hK⟩ := exists_stretchVal_le_of_upper (M := M) hc' hdeg Λobs Cf hη E'
  have hm : Measurable (A.indicator fun ω => stretchVal c Λobs Cf η ⟨E', η⟩ t (H ω)) :=
    (measurable_stretchVal hstab hc0 hc1 hbox hc hdeg hM Λobs Cf η _ ht hHm hH).indicator hA
  refine Integrable.of_bound hm.aestronglyMeasurable K ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA, Real.norm_eq_abs]
    exact hK t (H ω) ht (hH ω) (hup ω hωA hω)
  · rw [Set.indicator_of_notMem hωA, norm_zero]
    exact hK0

/-- **The value with a fallback is integrable on `A`**: the first value on `A ∩ B`, the second off `B` where it equals an
integrable one on `A` off a null set (the right value where a right branch exists, else the left value `= y_{i-1}`). -/
lemma integrable_ite_of {A B N : Set Ω} (hB : MeasurableSet B) (hN : P N = 0) {f g h : Ω → ℝ}
    (hf : Integrable ((A ∩ B).indicator f) P) (hh : Integrable (A.indicator h) P)
    (hgh : ∀ ω ∈ A, ω ∉ N → ω ∉ B → g ω = h ω) :
    Integrable (A.indicator fun ω => open Classical in if ω ∈ B then f ω else g ω) P := by
  classical
  refine (hf.add (hh.indicator hB.compl)).congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
  by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B
  · simp [hωA, hωB]
  · simp [hωA, hωB, hgh ω hωA hω hωB]
  · simp [hωA, hωB]
  · simp [hωA, hωB]

/-- **The jump `|x_i - l_i|` is integrable on `E_i`** from `x_i` on `E_i` and `l_i = y_{i-1}` on `E'_{i-1} ⊇ E_i`. -/
lemma integrable_jump_of {E E' : ℕ → Set Ω} {x y : ℕ → Ω → ℝ} {i : ℕ} (hEm : MeasurableSet (E i))
    (hsub : ∀ k, i = k + 1 → E i ⊆ E' k) (hx : Integrable ((E i).indicator (x i)) P)
    (hy : ∀ k, i = k + 1 → Integrable ((E' k).indicator (y k)) P) :
    Integrable ((E i).indicator fun ω => |x i ω - prevVal x y i ω|) P := by
  cases i with
  | zero =>
    refine (integrable_zero Ω ℝ P).congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E 0 <;> simp [hω, prevVal]
  | succ k =>
    refine ((hx.sub ((hy k rfl).indicator hEm)).abs).congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E (k + 1)
    · simp only [Pi.sub_apply, Set.indicator_of_mem hω, Set.indicator_of_mem (hsub k rfl hω), prevVal]
    · simp only [Pi.sub_apply, Set.indicator_of_notMem hω, sub_zero, abs_zero]

end QD.M8Square
