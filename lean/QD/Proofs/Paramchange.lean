module

public import QD.Proofs.Paramchange.Step
public import QD.Statements.M1.Stability
public import QD.Statements.M7.Paramchange

/-!
# Proposition 12.1 (Change of the spectral parameter)

Inputs: Proposition 5.1 (identification of the new
solutions) and `M7bTraceEndsClaim` ((12.4)). Below `K = h^{0.001}`, `τ = h^{-2}`.

## Plan, following the paper

1. `Paramchange/Ward.lean`. The Ward identity `Im G = G^* diag(d) G = G diag(d) G^*`,
   `d = Im z + τ S Im g`. The bound on `(Im G_xx)⁻¹` gives `Im g ≥ K⁻¹`, so `d ≥ τ / K`; then `‖G‖ ≤ K / τ = h^{2.001}` and
   `‖P_x G‖, ‖G P_x‖ ≤ K h = h^{1.001}`.
2. `Paramchange/Perturb.lean`. (12.3) for `(G⁻¹ - E)⁻¹`; the row and column sums of
   differences of two-resolvent matrices from (12.4); Schur's test.
3. `Paramchange/Step.lean`. The fixed point of (12.2) on `‖b‖_∞ ≤ h^{-7}`; the radius
   `h^{-7.9}`; the sizes of the differences at `u ≤ 2 h^{-9.9}`; `Im g' > 0` and the invertible Jacobian, so `g + b` is on the
   branch at the new parameter.
4. Here: Proposition 5.1 identifies every branch solution at the new parameter with `g + b`; pairs, with
   adjoints for the lower parameters.

Two places where the Lean argument is shorter than the paper's text. The derivative bound of the iteration is replaced by the
Lipschitz bound between two points, from the same estimates. At a real old energy no limit from `E + iε` is taken: the weight
`d` is at least `τ / K` there too, so the same argument applies at `E`.
-/

public section

open scoped Matrix
open Filter

namespace QD.Paramchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The solution on the branch of Proposition 5.1 is unique. -/
lemma branch_unique (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {z : ℂ}
    {g g' : Λ → ℂ} (h : M4.IsStabilityBranch H (walkMatrix c Λ) s z g)
    (h' : M4.IsStabilityBranch H (walkMatrix c Λ) s z g') : g' = g := by
  obtain ⟨hup, -, hreal⟩ := hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH s hs0 hs1.le
  rcases h with h | ⟨hz, h⟩
  · rcases h' with h' | ⟨hz', -⟩
    · exact (hup z h.1).unique h' h
    · exact absurd hz' h.1.ne'
  · rcases h' with h' | ⟨-, h'⟩
    · exact absurd hz h'.1.ne'
    · exact (hreal (by linarith) z.re g h).1 g' h'

/-- **Proposition 12.1** from Proposition 5.1 and `M7bTraceEndsClaim`. -/
theorem proof : QD.Stability.Stmt → QD.M7bTraceEndsClaim.Stmt → QD.Paramchange.Stmt := by
  intro hstab hT C hC
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop (show (0 : ℝ) < 0.097 by norm_num)).eventually_ge_atTop (4 * C)).and
      (eventually_ge_atTop ((10 : ℝ) ^ 4)))
  refine ⟨h₀, fun h hh cstar hc0 hc1 n Λ _ hΛ c hc hdeg M hM H hH => ?_⟩
  obtain ⟨hCh, hbig⟩ := hh₀ h hh
  intro S τ s Gof sgn Old z₁ z₂ z₁' z₂' g₁ g₂ hz₁ _ hz₂ _ hz₁' _ hz₂' _ hzz₁ hzz₂ hbr₁ hbr₂ hold₁ hold₂
  have hbox : IsBox Λ := by
    obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty Λ)
    obtain ⟨a, ha⟩ := hΛ
    rw [ha, cube, box, Finset.mem_Icc] at hx
    exact ⟨_, _, hx.1.trans hx.2, ha⟩
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hS1 : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have h0 : (0 : ℝ) < h := lt_of_lt_of_le (by norm_num) hbig
  have h1 : (1 : ℝ) ≤ h := le_trans (by norm_num) hbig
  have hs0 : 0 ≤ s := by
    have := Real.rpow_le_one_of_one_le_of_nonpos h1 (show (-2 : ℝ) ≤ 0 by norm_num)
    exact sub_nonneg.2 this
  have hs1 : s < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos h0 _)
  have step : ∀ (z z' : ℂ) (g : Λ → ℂ), 0 ≤ z.im → 0 ≤ z'.im → ‖z' - z‖ ≤ C * h ^ (-10 : ℝ) →
      M4.IsStabilityBranch H S s z g → Old z g →
      ∃ g' : Λ → ℂ, M4.IsStabilityBranch H S s z' g' ∧
        (∀ x x' y, ‖g' x - g x‖ + matOpNorm (block (Gof z' g' - Gof z g) x' y) ≤ h ^ (-7 : ℝ)) ∧
        matOpNorm (Gof z' g' - Gof z g) ≤ h ^ (-5 : ℝ) ∧
        HasEnds (Gof z' g' - Gof z g) (4 * h ^ (-6.898 : ℝ)) ∧
        HasEnds (Gof z g) (2 * h ^ (1.001 : ℝ)) ∧ HasEnds (Gof z' g') (2 * h ^ (1.001 : ℝ)) := by
    intro z z' g hz hz' hzz hbr hold
    obtain ⟨hJ, hreal, hupper⟩ := hold
    have hbounds : (∀ x y, matOpNorm (block (Gof z g) x y) ≤ h ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block (Gof z g) x x))⁻¹ ≤ h ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S s (Gof z g)) ≤ h ^ (0.001 : ℝ) := by
      rcases hz.lt_or_eq with hz0 | hz0
      · exact hupper hz0
      · obtain ⟨a, b, d⟩ := hreal hz0.symm
        exact ⟨fun x y => (a x y).le, fun x => (b x).le, d.le⟩
    exact one_step hT H hH S hS0 hS1 hM C h hC hbig hCh z z' g hz hz' hzz hbr hJ hbounds.1 hbounds.2.1 hbounds.2.2
  obtain ⟨k₁, hk₁, first₁, op₁, d₁, e₁, e₁'⟩ := step z₁ z₁' g₁ hz₁ hz₁' hzz₁ hbr₁ hold₁
  obtain ⟨k₂, hk₂, first₂, op₂, d₂, e₂, e₂'⟩ := step z₂ z₂' g₂ hz₂ hz₂' hzz₂ hbr₂ hold₂
  refine ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, fun g₁' g₂' h₁' h₂' => ?_⟩
  obtain rfl := branch_unique hstab hc0 hc1 hbox hc hdeg hM hH hs0 hs1 hk₁ h₁'
  obtain rfl := branch_unique hstab hc0 hc1 hbox hc hdeg hM hH hs0 hs1 hk₂ h₂'
  refine ⟨first₁, first₂, op₁, op₂, fun σ₁ σ₂ => ?_⟩
  intro X X'
  have sub : ∀ (σ : Bool) (Y Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a : ℝ), HasEnds (Y' - Y) a →
      HasEnds (sgn σ Y' - sgn σ Y) a := by
    intro σ Y Y' a hY
    cases σ
    · change HasEnds (Y'ᴴ - Yᴴ) a
      rw [← Matrix.conjTranspose_sub]
      exact hY.conjTranspose
    · exact hY
  have one : ∀ (σ : Bool) (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a : ℝ), HasEnds Y a → HasEnds (sgn σ Y) a := by
    intro σ Y a hY
    cases σ
    · exact hY.conjTranspose
    · exact hY
  obtain ⟨hrow, hcol⟩ := twoRes_sub_sums hT _ _ _ _ (sub σ₁ _ _ _ d₁) (sub σ₂ _ _ _ d₂) (one σ₂ _ _ e₂')
    (one σ₁ _ _ e₁)
  have hT0 : 0 ≤ 2 * (4 * h ^ (-6.898 : ℝ) * (2 * h ^ (1.001 : ℝ))) := by
    have := Real.rpow_pos_of_pos h0 (-6.898 : ℝ)
    have := Real.rpow_pos_of_pos h0 (1.001 : ℝ)
    positivity
  refine (three_norms_le (X' - X) hT0 hrow hcol).trans ?_
  have e : h ^ (-6.898 : ℝ) * h ^ (1.001 : ℝ) = h ^ (-5.897 : ℝ) := by
    rw [← Real.rpow_add h0]
    norm_num
  have e' : 3 * (2 * (4 * h ^ (-6.898 : ℝ) * (2 * h ^ (1.001 : ℝ)))) = 48 * h ^ (-5.897 : ℝ) := by
    rw [← e]
    ring
  rw [e']
  exact const_mul_rpow_le hbig (by norm_num) (by norm_num)

end QD.Paramchange
