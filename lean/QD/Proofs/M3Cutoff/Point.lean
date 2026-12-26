module

public import QD.Statements.M3.M3Noise
public import QD.Statements.M3.M3Residual
public import QD.Statements.M3.M3Ward
public import QD.Lib.CutoffMultiplier

/-!
# Lemma 7.13: the bounds at one live time

"For `h^{-2}X'_ι` and `h^{-2}X_res` the bounds on `𝒱` and on the drift norm are at most
`CR^{1000}υ_*h₀²` by (7.26) and (7.30)." At one time with the pointwise hypotheses of Lemma 7.8 for the
conjugate pair `G₁ = G`, `G₂ = G^*` (`z₁ = z₂ = z`): `𝒱(X') ≤ C R^{12} υ h⁶` (`QD.M3Noise.Stmt`, whose solve hypotheses come from
(7.7) of `QD.M3Ward.Stmt`), `‖X_res‖ ≤ C R^{1000} υ h⁴` (`QD.M3Residual.Stmt`), and the solves at `G` and `G^*` are invertible
(`QD.M3Ward.Stmt`), which makes the coefficients continuous in time.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3Cutoff

open QD.Lib.CutoffMultiplier

lemma forall_mem_pair {P : ℂ → Prop} {z : ℂ} (h : P z) : ∀ w ∈ ({z, z} : Set ℂ), P w := by
  intro w hw
  rcases hw with rfl | rfl <;> exact h

lemma norm_le_of_entry_bound {Λ : Finset (Fin 3 → ℤ)} {A : Matrix Λ Λ ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y : Λ, ‖A‖ + ∑ y', ‖A x y'‖ + ∑ x', ‖A x' y‖ ≤ B) : ‖A‖ ≤ B := by
  rcases isEmpty_or_nonempty Λ with hΛ | ⟨⟨x⟩⟩
  · rw [Subsingleton.elim A 0, norm_zero]
    exact hB
  · have h1 := h x x
    have h2 : 0 ≤ ∑ y', ‖A x y'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h3 : 0 ≤ ∑ x', ‖A x' x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith

/-- **The bounds at one live time** from (7.26), (7.30) and (7.7), with their constants. -/
theorem point_bounds (hN : QD.M3Noise.Stmt) (hRes : QD.M3Residual.Stmt) (hWard : QD.M3Ward.Stmt) {cstar a b : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ Kn Kr L₀ ε₂₀ : ℝ, 0 < Kn ∧ 0 < Kr ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ g : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g → ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
    M3.FourthPowerHyp υ (heightLength (1 - t) η) (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g) →
    M3.DataBounds (walkMatrix c Λ) t η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) n L (M3.lengthR L ν₀) ε₂
      (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g) g →
    familyVariance (fun ι => pairNoise (walkMatrix c Λ) t (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)
        (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)ᴴ ι) ≤
      Kn * M3.lengthR L ν₀ ^ 12 * υ * heightLength (1 - t) η ^ 6 ∧
    ‖M3.residualDrift (walkMatrix c Λ) t (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)
        (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)ᴴ Finset.univ‖ ≤
      Kr * M3.lengthR L ν₀ ^ 1000 * υ * heightLength (1 - t) η ^ 4 ∧
    ∀ G' ∈ ({shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g, (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)ᴴ} :
        Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G' G' * cplx (walkMatrix c Λ))) := by
  obtain ⟨Kn, Ln, hKn, hLn, hnoise⟩ := hN cstar hc0 hc1 a b ha hab hb
  obtain ⟨CV, Kr, Lr, εr, -, hKr, hLr, hεr, hres⟩ := hRes a b ha hab hb cstar hc0 hc1
  obtain ⟨Cw, Lw, εw, -, hLw, hεw, hward⟩ := hWard cstar hc0 hc1 a b ha hab hb
  refine ⟨Kn, Kr, max Ln (max Lr Lw), min εr εw, hKn, hKr, hLn.trans (le_max_left _ _), lt_min hεr hεw, ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε0 hε n Λ hΛ c hc hdeg M hM H hH t ht0 ht1 E η hE hη0 hη1 g hbr υ hυ0 hυ1 h4 hdata
  have hLn' : Ln ≤ L := (le_max_left _ _).trans hL
  have hLr' : Lr ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLw' : Lw ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hεr' : ε₂ ≤ εr := hε.trans (min_le_left _ _)
  have hεw' : ε₂ ≤ εw := hε.trans (min_le_right _ _)
  have hsol := (hward ν₀ hν0 hν1 L hLw' ε₂ hε0 hεw' n Λ hΛ c hc hdeg M hM H hH t ht0 ht1 E η hE hη0 hη1 g hbr).2.1 hdata
  have ⟨_, _, hblock, him, hXp, _⟩ := hdata
  have hG : shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g ∈
      ({shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g, (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)ᴴ} :
        Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := Set.mem_insert _ _
  have hX := (hnoise ν₀ hν0 hν1 L hLn' n Λ hΛ c hc hdeg M hM H hH t ht0 ht1 E E η hE hE hη0 hη1 true false (by simp)
    (fun _ => g) υ hυ0 hυ1 (forall_mem_pair hbr)
    (forall_mem_pair ⟨hblock, him, hXp, (hsol _ hG).1, (hsol _ hG).2.1, h4⟩) Finset.univ).1
  have hR := (hres ν₀ hν0 hν1 L hLr' ε₂ hε0 hεr' n Λ hΛ c hc hdeg M hM H hH t ht0 ht1 E E η hE hE hη0 hη1 true false
    (by simp) (fun _ => g) υ hυ0 hυ1 (forall_mem_pair hbr) (forall_mem_pair ⟨h4, hdata⟩)).2.1 Finset.univ
  classical
  refine ⟨familyVariance_le_of_forms _ (by positivity) fun f => hX f, ?_, fun G' hG' => (hsol G' hG').1⟩
  exact norm_le_of_entry_bound (by positivity) fun x y => hR x y

end QD.M3Cutoff
