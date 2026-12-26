module

public import QD.Proofs.PHomresp.Sample
public import QD.Defs.M11.Response
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Proposition 16.3: the cut-off continuum solution `Ψ̃`

"Let `Ψ̃` be `ū` multiplied by a smooth cutoff equal to one on the ball of radius `r^{1/4}` about zero and vanishing outside twice
that ball, obtained by rescaling a fixed cutoff."

We cut off at radius `ρ` (used with `ρ = r`: any radius between the support of the tests and a fixed fraction of the cube works,
and the tail estimate (16.35) only improves). `cutoff ρ` is a fixed bump rescaled by `ρ`; `cutPsi ρ u = u · cutoff ρ`.
* `decayBound_cutPsi`: for `ρ ≥ 1`, the derivatives of order `≤ N` of `cutPsi ρ u` are bounded by `2^N C_χ P (1 + |y|)^{-10}` when
  those of `u` are bounded by `P (1 + |y|)^{-10}`;
* `cutPsi_eq_near`: `cutPsi ρ u = u` near every point of the open ball of radius `ρ`; `cutPsi_eq_zero`: it vanishes outside the
  ball of radius `2ρ`;
* `secondPartial_eq_dd`: the second partials `∂ᵢ∂ⱼu` are the directional derivatives `D²u(eᵢ, eⱼ)`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.PHomresp


/-- The fixed bump: one on the unit ball, zero outside the ball of radius two. -/
noncomputable def bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at radius `ρ`: `χ(y/ρ)`. -/
noncomputable def cutoff (ρ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bump0 (ρ⁻¹ • y)

/-- The cut-off function `u · χ(·/ρ)`. -/
noncomputable def cutPsi (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  u y * (cutoff ρ y : ℂ)

lemma contDiff_cutoff (ρ : ℝ) : ContDiff ℝ ∞ (cutoff ρ) :=
  bump0.contDiff.comp (contDiff_const_smul _)

lemma cutoff_eq_one {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ ρ) : cutoff ρ y = 1 := by
  refine bump0.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_le_iff₀ hρ]
  simpa [bump0] using hy

lemma cutoff_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanSpace ℝ (Fin 3)} (hy : 2 * ρ ≤ ‖y‖) : cutoff ρ y = 0 := by
  unfold cutoff
  by_contra h
  have hm : ρ⁻¹ • y ∈ Function.support bump0 := h
  rw [bump0.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
    inv_mul_lt_iff₀ hρ] at hm
  have : bump0.rOut = 2 := rfl
  rw [this] at hm
  linarith

lemma cutoff_nonneg (ρ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cutoff ρ y :=
  bump0.nonneg

lemma cutoff_le_one (ρ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : cutoff ρ y ≤ 1 :=
  bump0.le_one

/-- The derivatives of the fixed bump of order at most `N` are bounded. -/
lemma exists_bound_bump (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ N, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ C := by
  have h : ∀ k : ℕ, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ C := fun k =>
    ((bump0.contDiff (n := ⊤)).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (bump0.hasCompactSupport.iteratedFDeriv k)
  choose C hC using h
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), |C k|, ?_, fun k hk y => ?_⟩
  · have : 0 ≤ ∑ k ∈ Finset.range (N + 1), |C k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h1 : |C k| ≤ ∑ k ∈ Finset.range (N + 1), |C k| :=
      Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    linarith [hC k y, le_abs_self (C k)]

/-- The derivatives of the rescaled cutoff are bounded uniformly in `ρ ≥ 1`. -/
lemma norm_iteratedFDeriv_cutoff_le {N : ℕ} {C : ℝ} (hC : ∀ k ≤ N, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ C)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {k : ℕ} (hk : k ≤ N) (y : EuclideanSpace ℝ (Fin 3)) : ‖iteratedFDeriv ℝ k (cutoff ρ) y‖ ≤ C := by
  set g : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ρ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) with hg
  have hcomp : cutoff ρ = (⇑bump0) ∘ g := by
    funext z
    simp [cutoff, hg]
  have hgn : ‖g‖ ≤ 1 := by
    rw [hg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
    calc ρ⁻¹ * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))‖ ≤ ρ⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ ≤ 1 := by rw [mul_one]; exact inv_le_one_of_one_le₀ hρ
  rw [hcomp, g.iteratedFDeriv_comp_right (bump0.contDiff (n := ⊤)) y (by exact_mod_cast le_top)]
  calc ‖(iteratedFDeriv ℝ k bump0 (g y)).compContinuousLinearMap fun _ => g‖
      ≤ ‖iteratedFDeriv ℝ k bump0 (g y)‖ * ∏ _i : Fin k, ‖g‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * 1 := by
        refine mul_le_mul (hC k hk _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          ((norm_nonneg _).trans (hC k hk (g y)))
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hgn
    _ = C := mul_one C

lemma norm_iteratedFDeriv_ofReal_cutoff (ρ : ℝ) (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖iteratedFDeriv ℝ k (fun z => (cutoff ρ z : ℂ)) y‖ = ‖iteratedFDeriv ℝ k (cutoff ρ) y‖ := by
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := cutoff ρ) (x := y) (n := ∞)
    ((contDiff_cutoff ρ).contDiffAt) (i := k) (by exact_mod_cast le_top)
  exact h

lemma contDiff_ofReal_cutoff (ρ : ℝ) : ContDiff ℝ ∞ (fun z => (cutoff ρ z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_cutoff ρ)

/-- **The decay bound of the cut-off function.** -/
lemma decayBound_cutPsi {N : ℕ} {C P ρ : ℝ} (hC : ∀ k ≤ N, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ C)
    (hρ : 1 ≤ ρ) {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : ContDiff ℝ N u) (hD : DecayBound N P u) :
    DecayBound N (2 ^ N * C * P) (cutPsi ρ u) := by
  intro m hm y
  have hP : 0 ≤ P := by
    have h := hD 0 (Nat.zero_le _) 0
    have : 0 ≤ P * (1 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖) ^ (-10 : ℤ) := (norm_nonneg _).trans h
    simpa using this
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _) 0)
  have hw : 0 ≤ (1 + ‖y‖) ^ (-10 : ℤ) := by positivity
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := u) (g := fun z => (cutoff ρ z : ℂ)) hu
    ((contDiff_ofReal_cutoff ρ).of_le (by exact_mod_cast le_top)) y (n := m) (by exact_mod_cast hm)
  calc ‖iteratedFDeriv ℝ m (cutPsi ρ u) y‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i u y‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun z => (cutoff ρ z : ℂ)) y‖ := h
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (P * (1 + ‖y‖) ^ (-10 : ℤ)) * C := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_iteratedFDeriv_ofReal_cutoff]
        gcongr
        · exact hD i (hi'.trans hm) y
        · exact norm_iteratedFDeriv_cutoff_le hC hρ (by omega) y
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * C * P * (1 + ‖y‖) ^ (-10 : ℤ) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 2 ^ m * C * P * (1 + ‖y‖) ^ (-10 : ℤ) := by
        congr 3
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ N * C * P * (1 + ‖y‖) ^ (-10 : ℤ) := by
        gcongr
        norm_num

lemma contDiff_cutPsi {N : ℕ} {ρ : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : ContDiff ℝ N u) : ContDiff ℝ N (cutPsi ρ u) :=
  hu.mul ((contDiff_ofReal_cutoff ρ).of_le (by exact_mod_cast le_top))

lemma cutPsi_eq_near {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin 3) → ℂ) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < ρ) : cutPsi ρ u =ᶠ[nhds y] u := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 3) | ‖z‖ < ρ} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hy] with z hz
  simp [cutPsi, cutoff_eq_one hρ (le_of_lt hz)]

lemma cutPsi_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin 3) → ℂ) {y : EuclideanSpace ℝ (Fin 3)} (hy : 2 * ρ ≤ ‖y‖) : cutPsi ρ u y = 0 := by
  simp [cutPsi, cutoff_eq_zero hρ hy]

lemma norm_cutPsi_sub_le {ρ : ℝ} (u : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) : ‖cutPsi ρ u y - u y‖ ≤ ‖u y‖ := by
  have e : cutPsi ρ u y - u y = u y * ((cutoff ρ y : ℂ) - 1) := by
    unfold cutPsi
    ring
  rw [e, norm_mul]
  have h0 := cutoff_nonneg ρ y
  have h1 := cutoff_le_one ρ y
  have : ‖(cutoff ρ y : ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖u y‖ * ‖(cutoff ρ y : ℂ) - 1‖ ≤ ‖u y‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖u y‖ := mul_one _

/-- The second partials are the second directional derivatives. -/
lemma secondPartial_eq_dd {N : ℕ} {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : ContDiff ℝ N u) (hN : 2 ≤ N) (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    secondPartial u i j x =
      dd u 2 (Fin.cons (EuclideanSpace.single i 1) ![EuclideanSpace.single j 1]) x := by
  have e : (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) = dd u 1 ![EuclideanSpace.single j 1] := by
    funext y
    rw [dd, iteratedFDeriv_one_apply]
    rfl
  rw [secondPartial, e, fderiv_dd_apply hu (by omega)]

end QD.PHomresp
