module

public import QD.Lib.BranchRegularity.Thresholds
public import QD.Defs.M4.Setting

/-!
# Persistence: the input is right-continuous; the premise of (8.11) switches once

Proposition 8.11, Definition 8.10. Between the inserted corrections `H'_s - H^Λ_s` is constant
and `H^Λ` has the continuous paths of `W`, so the input path is right-continuous at every time of `[s_in, s_fin)` (the value at a
correction is the value after the jump). The premise `h̃ ≤ h L^{10⁻⁸}` of (8.11) is an equality at most at one time, which is
put in the countable set of times where the exit is read directly.
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped NNReal

namespace QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `H^Λ_s` is continuous along a path on which the Brownian motions of the cube are continuous. -/
lemma continuous_hermitianBM {Ω : Type*} {S : Matrix Λ Λ ℝ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) :
    Continuous fun t => hermitianBM S W t ω := by
  unfold hermitianBM
  exact continuous_finsetSum _ fun ι _ => (Complex.continuous_ofReal.comp (hW ι)).smul continuous_const

/-- **The input path is right-continuous** at the times of `[s_in, s_fin)`, along a path with continuous Brownian motions. -/
theorem tendsto_input_right {Ω : Type*} {S : Matrix Λ Λ ℝ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sIn sFin : ℝ≥0} {T : Finset ℝ≥0} {ω : Ω}
    (hrel : ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ T, ¬ (s < u ∧ u ≤ t)) →
      H' t ω - hermitianBM S W t ω = H' s ω - hermitianBM S W s ω)
    (hW : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) {t : ℝ≥0} (hin : sIn ≤ t) (hfin : t < sFin) :
    Tendsto (fun u => H' u ω) (𝓝[>] t) (𝓝 (H' t ω)) := by
  have hBM := continuous_hermitianBM (S := S) hW
  have hlim : Tendsto (fun u => H' t ω - hermitianBM S W t ω + hermitianBM S W u ω) (𝓝[>] t) (𝓝 (H' t ω)) := by
    have := ((hBM.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))).const_add (H' t ω - hermitianBM S W t ω)
    rwa [sub_add_cancel] at this
  refine hlim.congr' ?_
  have hT : ∀ v ∈ T.filter (fun v => t < v), ∀ᶠ u in 𝓝[>] t, u < v := fun v hv =>
    nhdsWithin_le_nhds (gt_mem_nhds (Finset.mem_filter.1 hv).2)
  filter_upwards [(Finset.eventually_all (T.filter fun v => t < v)).2 hT, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hfin)] with u hu htu hufin
  have h := hrel t u hin (le_of_lt htu) hufin.le fun v hv ⟨htv, hvu⟩ =>
    absurd hvu (not_le.2 (hu v (Finset.mem_filter.2 ⟨hv, htv⟩)))
  rw [← h]
  abel

/-- **The premise of (8.11) is an equality at most at one time** before `1`, for `L > 1`. -/
lemma subsingleton_premise_eq {η L : ℝ} (hη : 0 ≤ η) (hL : 1 < L) :
    {t : ℝ | t < 1 ∧ heightLength (1 - t) 0 = heightLength (1 - t) η * L ^ (1 / 10 ^ 8 : ℝ)}.Subsingleton := by
  set K := L ^ (1 / 10 ^ 8 : ℝ) with hK
  have hK1 : 1 < K := Real.one_lt_rpow hL (by norm_num)
  -- at a solution, `1 - t = (1 - t + η) K⁻²`
  have key : ∀ t : ℝ, t < 1 → heightLength (1 - t) 0 = heightLength (1 - t) η * K →
      (1 - t) * K ^ 2 = 1 - t + η := by
    intro t ht h
    have ha : 0 < 1 - t := by linarith
    have hb : 0 < 1 - t + η := by linarith
    unfold heightLength at h
    rw [add_zero] at h
    have hsq : ∀ x : ℝ, 0 < x → (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
      intro x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num [Real.rpow_neg_one]
    have h2 := congrArg (· ^ 2) h
    simp only [mul_pow, hsq _ ha, hsq _ hb] at h2
    field_simp at h2
    linarith
  rintro t₁ ⟨h1, e1⟩ t₂ ⟨h2, e2⟩
  have k1 := key t₁ h1 e1
  have k2 := key t₂ h2 e2
  have hK2 : K ^ 2 - 1 ≠ 0 := by nlinarith
  have : ((1 - t₁) - (1 - t₂)) * (K ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hK2

end QD.Lib.BranchRegularity
