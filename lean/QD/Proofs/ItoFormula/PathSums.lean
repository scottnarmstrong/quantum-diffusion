module

public import QD.Proofs.ItoFormula.Riemann
public import QD.Proofs.ItoFormula.Taylor
public import QD.Proofs.ItoFormula.Path
public import QD.Lib.ItoTools

/-!
# The pathwise terms of the discretized Itô formula

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

Along one sample path `x = x(s₀) + (N - N(s₀)) + ∫ D` on `[s₀, t]` and a compactly supported `C²` function `ψ'`, the second-order
Taylor expansion of `ψ'(x(t)) - ψ'(x(s₀))` along the grid `QD.ItoFormula.grid s₀ t m` is split
(`QD.ItoFormula.decomp`) into the martingale sums, the drift Riemann sum `QD.ItoFormula.Pd`, the bracket Riemann sum
`QD.ItoFormula.Pq`, the cross terms `QD.ItoFormula.Pc` and the Taylor remainders `QD.ItoFormula.Rm`. The first three go to `0`
and the remainders are small compared to the discrete quadratic variation (`QD.ItoFormula.path_limits`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset intervalIntegral
open scoped NNReal

namespace QD.ItoFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Fintype κ]

/-- The increment of the integral of `D` on the `k`-th step. -/
noncomputable def dA (s₀ t : ℝ≥0) (Df : ℝ≥0 → E) (m k : ℕ) : E :=
  ∫ s in (grid s₀ t m k : ℝ)..(grid s₀ t m (k + 1) : ℝ), Df s.toNNReal

/-- The bracket term on the `k`-th step, with the second derivative frozen at its left end. -/
noncomputable def qk (ψ' : E → ℝ) (s₀ t : ℝ≥0) (x : ℝ≥0 → E) (σf : κ → ℝ≥0 → E) (m k : ℕ) : ℝ :=
  ∫ s in (grid s₀ t m k : ℝ)..(grid s₀ t m (k + 1) : ℝ),
    ∑ i, fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (σf i s.toNNReal) (σf i s.toNNReal)

/-- The drift Riemann sum minus the drift integral. -/
noncomputable def Pd (ψ' : E → ℝ) (s₀ t : ℝ≥0) (x Df : ℝ≥0 → E) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), fderiv ℝ ψ' (x (grid s₀ t m k)) (dA s₀ t Df m k) -
    ∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ' (x s.toNNReal) (Df s.toNNReal)

/-- The bracket Riemann sum minus the bracket integral. -/
noncomputable def Pq (ψ' : E → ℝ) (s₀ t : ℝ≥0) (x : ℝ≥0 → E) (σf : κ → ℝ≥0 → E) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), qk ψ' s₀ t x σf m k -
    ∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ ψ') (x s.toNNReal) (σf i s.toNNReal) (σf i s.toNNReal)

/-- The cross terms of the second-order expansion. -/
noncomputable def Pc (ψ' : E → ℝ) (s₀ t : ℝ≥0) (x Nf Df : ℝ≥0 → E) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), (fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))
      (dA s₀ t Df m k) +
    fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (dA s₀ t Df m k) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) +
    fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (dA s₀ t Df m k) (dA s₀ t Df m k))

/-- The second-order Taylor remainder between `y` and `z`. -/
noncomputable def rem (ψ' : E → ℝ) (y z : E) : ℝ :=
  ψ' z - ψ' y - fderiv ℝ ψ' y (z - y) - (1 / 2) * fderiv ℝ (fderiv ℝ ψ') y (z - y) (z - y)

/-- The sum of the Taylor remainders along the grid. -/
noncomputable def Rm (ψ' : E → ℝ) (s₀ t : ℝ≥0) (x : ℝ≥0 → E) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), rem ψ' (x (grid s₀ t m k)) (x (grid s₀ t m (k + 1)))

/-- **The decomposition** (pure algebra). -/
theorem decomp (ψ' : E → ℝ) {s₀ t : ℝ≥0} (hst : s₀ ≤ t) (x Nf Df : ℝ≥0 → E) (σf : κ → ℝ≥0 → E) (Jf : ℝ≥0 → ℝ)
    (m : ℕ) (hΔ : ∀ k, x (grid s₀ t m (k + 1)) - x (grid s₀ t m k) =
      (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) + dA s₀ t Df m k) :
    ψ' (x t) - ψ' (x s₀) - (Jf t - Jf s₀) - ((∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ' (x s.toNNReal) (Df s.toNNReal)) +
      (1 / 2) * ∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ ψ') (x s.toNNReal) (σf i s.toNNReal) (σf i s.toNNReal)) =
    (∑ k ∈ range (m + 1), fderiv ℝ ψ' (x (grid s₀ t m k)) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) -
        (Jf t - Jf s₀)) +
      (1 / 2) * (∑ k ∈ range (m + 1), fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k))
        (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) -
        ∑ k ∈ range (m + 1), qk ψ' s₀ t x σf m k) +
      Pd ψ' s₀ t x Df m + (1 / 2) * Pq ψ' s₀ t x σf m + (1 / 2) * Pc ψ' s₀ t x Nf Df m + Rm ψ' s₀ t x m := by
  have htel : ψ' (x t) - ψ' (x s₀) =
      ∑ k ∈ range (m + 1), (ψ' (x (grid s₀ t m (k + 1))) - ψ' (x (grid s₀ t m k))) := by
    rw [Finset.sum_range_sub (fun k => ψ' (x (grid s₀ t m k))), grid_last hst, grid_zero]
  have hk : ∀ k, ψ' (x (grid s₀ t m (k + 1))) - ψ' (x (grid s₀ t m k)) =
      fderiv ℝ ψ' (x (grid s₀ t m k)) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) +
      fderiv ℝ ψ' (x (grid s₀ t m k)) (dA s₀ t Df m k) +
      (1 / 2) * (fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))
        (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) +
        (fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))
          (dA s₀ t Df m k) +
        fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (dA s₀ t Df m k) (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) +
        fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k)) (dA s₀ t Df m k) (dA s₀ t Df m k))) +
      rem ψ' (x (grid s₀ t m k)) (x (grid s₀ t m (k + 1))) := by
    intro k
    simp only [rem, hΔ k, map_add, add_apply]
    ring
  rw [htel, Finset.sum_congr rfl fun k _ => hk k]
  simp only [Pd, Pq, Pc, Rm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable {ι : Type*} [Fintype ι] (bE : Module.Basis ι ℝ E)

lemma intervalIntegrable_quad {a b : ℝ} (L : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (hL : ContinuousOn L (uIcc a b))
    (σf : κ → ℝ≥0 → E)
    (hσ : ∀ i j j', IntervalIntegrable (fun s : ℝ => bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal))
      volume a b) :
    IntervalIntegrable (fun s : ℝ => ∑ i, L s (σf i s.toNNReal) (σf i s.toNNReal)) volume a b := by
  have h : (fun s : ℝ => ∑ i, L s (σf i s.toNNReal) (σf i s.toNNReal)) = fun s => ∑ i, ∑ j, ∑ j',
      L s (bE j) (bE j') * (bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)) := by
    funext s
    exact Finset.sum_congr rfl fun i _ => bilin_expand bE _ _ _
  rw [h]
  have hc (j j' : ι) : ContinuousOn (fun s => L s (bE j) (bE j')) (uIcc a b) :=
    (hL.clm_apply continuousOn_const).clm_apply continuousOn_const
  have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
    (f := fun i (s : ℝ) => ∑ j, ∑ j', L s (bE j) (bE j') * (bE.coord j (σf i s.toNNReal) *
      bE.coord j' (σf i s.toNNReal))) fun i _ => by
      have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
        (f := fun j (s : ℝ) => ∑ j', L s (bE j) (bE j') * (bE.coord j (σf i s.toNNReal) *
          bE.coord j' (σf i s.toNNReal))) fun j _ => by
          have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
            (f := fun j' (s : ℝ) => L s (bE j) (bE j') * (bE.coord j (σf i s.toNNReal) *
              bE.coord j' (σf i s.toNNReal))) fun j' _ => (hσ i j j').continuousOn_mul (hc j j')
          rw [Finset.sum_fn] at this
          exact this
      rw [Finset.sum_fn] at this
      exact this
  rw [Finset.sum_fn] at this
  exact this

section Aux

variable {s₀ t : ℝ≥0}

lemma toNNReal_mem {s : ℝ} (hs : s ∈ Icc (s₀ : ℝ) t) : s.toNNReal ∈ Icc s₀ t :=
  ⟨by rw [← Real.toNNReal_coe (r := s₀)]; exact Real.toNNReal_le_toNNReal hs.1, Real.toNNReal_le_iff_le_coe.2 hs.2⟩

lemma continuousOn_comp_toNNReal {α : Type*} [TopologicalSpace α] {f : ℝ≥0 → α} (hst : s₀ ≤ t)
    (hf : ContinuousOn f (Icc s₀ t)) : ContinuousOn (fun s : ℝ => f s.toNNReal) (uIcc (s₀ : ℝ) t) := by
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)]
  exact hf.comp continuous_real_toNNReal.continuousOn fun s hs => toNNReal_mem hs

lemma intervalIntegrable_of_mem {G : Type*} [NormedAddCommGroup G] {g : ℝ → G} (hst : s₀ ≤ t)
    (hg : IntervalIntegrable g volume s₀ t) {u : ℝ≥0} (hu : u ∈ Icc s₀ t) : IntervalIntegrable g volume s₀ u :=
  hg.mono_set (by
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hst), uIcc_of_le (NNReal.coe_le_coe.2 hu.1)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hu.2))

lemma tendsto_zero_of_forall_le {f : ℕ → ℝ} (K : ℝ) (h : ∀ η > 0, ∀ᶠ m in atTop, |f m| ≤ K * η) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  filter_upwards [h (ε / (2 * (|K| + 1))) (by positivity)] with m hm
  rw [Real.dist_eq, sub_zero]
  have h1 : |K| * (ε / (2 * (|K| + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg K]
  calc |f m| ≤ K * (ε / (2 * (|K| + 1))) := hm
    _ ≤ |K| * (ε / (2 * (|K| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ < ε := by linarith

variable {Df : ℝ≥0 → E}

lemma dA_eq (hst : s₀ ≤ t) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) (m k : ℕ) :
    dA s₀ t Df m k = (∫ s in (s₀ : ℝ)..(grid s₀ t m (k + 1)), Df s.toNNReal) -
      ∫ s in (s₀ : ℝ)..(grid s₀ t m k), Df s.toNNReal :=
  (integral_interval_sub_left (intervalIntegrable_of_mem hst hD (grid_mem hst m _))
    (intervalIntegrable_of_mem hst hD (grid_mem hst m _))).symm

lemma continuousOn_prim (hst : s₀ ≤ t) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) :
    ContinuousOn (fun u : ℝ≥0 => ∫ s in (s₀ : ℝ)..u, Df s.toNNReal) (Icc s₀ t) := by
  have h := continuousOn_primitive_interval' hD left_mem_uIcc
  refine h.comp NNReal.continuous_coe.continuousOn fun u hu => ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)]
  exact ⟨NNReal.coe_le_coe.2 hu.1, NNReal.coe_le_coe.2 hu.2⟩

lemma eventually_norm_dA_le (hst : s₀ ≤ t) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ m in atTop, ∀ k, ‖dA s₀ t Df m k‖ ≤ η := by
  filter_upwards [eventually_dist_grid_le hst (continuousOn_prim hst hD) hη] with m hm k
  rw [dA_eq hst hD, ← dist_eq_norm]
  exact hm k

lemma sum_norm_dA_le (hst : s₀ ≤ t) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) (m : ℕ) :
    ∑ k ∈ range (m + 1), ‖dA s₀ t Df m k‖ ≤ ∫ s in (s₀ : ℝ)..t, ‖Df s.toNNReal‖ :=
  sum_norm_integral_le hst hD m

lemma incr_eq (hst : s₀ ≤ t) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) {x Nf : ℝ≥0 → E}
    (hrep : ∀ u ∈ Icc s₀ t, x u = x s₀ + (Nf u - Nf s₀) + ∫ s in (s₀ : ℝ)..u, Df s.toNNReal) (m k : ℕ) :
    x (grid s₀ t m (k + 1)) - x (grid s₀ t m k) =
      (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) + dA s₀ t Df m k := by
  rw [hrep _ (grid_mem hst m (k + 1)), hrep _ (grid_mem hst m k), dA_eq hst hD]
  abel

end Aux

variable {ψ' : E → ℝ} {s₀ t : ℝ≥0} {x Nf Df : ℝ≥0 → E} {σf : κ → ℝ≥0 → E}

omit [Fintype κ] in
theorem tendsto_Pd [FiniteDimensional ℝ E] (hψc : ContDiff ℝ 2 ψ') (hst : s₀ ≤ t) (hx : ContinuousOn x (Icc s₀ t))
    (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) :
    Tendsto (Pd ψ' s₀ t x Df) atTop (𝓝 0) := by
  have hc1 : Continuous (fderiv ℝ ψ') := hψc.continuous_fderiv (by norm_num)
  have hL : ContinuousOn (fun r => fderiv ℝ ψ' (x r)) (Icc s₀ t) := hc1.comp_continuousOn hx
  have key := tendsto_riemann hst (fun r s => fderiv ℝ ψ' (x r) (Df s.toNNReal))
    (fun s => fderiv ℝ ψ' (x s.toNNReal) (Df s.toNNReal)) (fun s => ‖Df s.toNNReal‖)
    (fun r => QD.Lib.ItoTools.intervalIntegrable_clm_apply continuousOn_const hD)
    (QD.Lib.ItoTools.intervalIntegrable_clm_apply (continuousOn_comp_toNNReal hst hL) hD) hD.norm ?_
  · have heq : ∀ m, Pd ψ' s₀ t x Df m = ∑ k ∈ range (m + 1),
        (∫ s in (grid s₀ t m k : ℝ)..(grid s₀ t m (k + 1) : ℝ), fderiv ℝ ψ' (x (grid s₀ t m k)) (Df s.toNNReal)) -
        ∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ' (x s.toNNReal) (Df s.toNNReal) := by
      intro m
      simp only [Pd, dA]
      congr 1
      exact Finset.sum_congr rfl fun k _ =>
        ((fderiv ℝ ψ' (x _)).intervalIntegral_comp_comm (intervalIntegrable_grid hst hD m k)).symm
    have := key.sub_const (∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ' (x s.toNNReal) (Df s.toNNReal))
    rw [sub_self] at this
    exact this.congr fun m => (heq m).symm
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := exists_modulus hL hε
    refine ⟨δ, hδ, fun r hr s hs hrs => ?_⟩
    have hs0 : (0 : ℝ) ≤ s := (NNReal.coe_nonneg s₀).trans hs.1
    have := h r hr s.toNNReal (toNNReal_mem hs) (by rwa [Real.coe_toNNReal _ hs0])
    rw [dist_eq_norm] at this
    calc |fderiv ℝ ψ' (x r) (Df s.toNNReal) - fderiv ℝ ψ' (x s.toNNReal) (Df s.toNNReal)|
        = ‖(fderiv ℝ ψ' (x r) - fderiv ℝ ψ' (x s.toNNReal)) (Df s.toNNReal)‖ := by
          rw [sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ ψ' (x r) - fderiv ℝ ψ' (x s.toNNReal)‖ * ‖Df s.toNNReal‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖Df s.toNNReal‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem tendsto_Pq (hψc : ContDiff ℝ 2 ψ') (hst : s₀ ≤ t) (hx : ContinuousOn x (Icc s₀ t))
    (hσ : ∀ i j j', IntervalIntegrable (fun s : ℝ => bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal))
      volume s₀ t) :
    Tendsto (Pq ψ' s₀ t x σf) atTop (𝓝 0) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ') := hψc.fderiv_right (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ ψ')) := h1.continuous_fderiv (by norm_num)
  have hL : ContinuousOn (fun r => fderiv ℝ (fderiv ℝ ψ') (x r)) (Icc s₀ t) := hc2.comp_continuousOn hx
  have hH : IntervalIntegrable (fun s : ℝ => ∑ i, ∑ j, ∑ j', ‖bE j‖ * ‖bE j'‖ *
      |bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)|) volume s₀ t := by
    have := IntervalIntegrable.sum (μ := volume) (a := (s₀ : ℝ)) (b := (t : ℝ)) Finset.univ
      (f := fun i (s : ℝ) => ∑ j, ∑ j', ‖bE j‖ * ‖bE j'‖ *
        |bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)|) fun i _ => by
        have := IntervalIntegrable.sum (μ := volume) (a := (s₀ : ℝ)) (b := (t : ℝ)) Finset.univ
          (f := fun j (s : ℝ) => ∑ j', ‖bE j‖ * ‖bE j'‖ *
            |bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)|) fun j _ => by
            have := IntervalIntegrable.sum (μ := volume) (a := (s₀ : ℝ)) (b := (t : ℝ)) Finset.univ
              (f := fun j' (s : ℝ) => ‖bE j‖ * ‖bE j'‖ *
                |bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)|) fun j' _ =>
                (hσ i j j').abs.const_mul _
            rw [Finset.sum_fn] at this
            exact this
        rw [Finset.sum_fn] at this
        exact this
    rw [Finset.sum_fn] at this
    exact this
  have key := tendsto_riemann hst
    (fun r s => ∑ i, fderiv ℝ (fderiv ℝ ψ') (x r) (σf i s.toNNReal) (σf i s.toNNReal))
    (fun s => ∑ i, fderiv ℝ (fderiv ℝ ψ') (x s.toNNReal) (σf i s.toNNReal) (σf i s.toNNReal)) _
    (fun r => intervalIntegrable_quad bE _ continuousOn_const σf hσ)
    (intervalIntegrable_quad bE _ (continuousOn_comp_toNNReal hst hL) σf hσ) hH ?_
  · have := key.sub_const
      (∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ ψ') (x s.toNNReal) (σf i s.toNNReal) (σf i s.toNNReal))
    rw [sub_self] at this
    exact this.congr fun m => rfl
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := exists_modulus (α := E →L[ℝ] E →L[ℝ] ℝ) hL hε
    refine ⟨δ, hδ, fun r hr s hs hrs => ?_⟩
    have hs0 : (0 : ℝ) ≤ s := (NNReal.coe_nonneg s₀).trans hs.1
    have hd := h r hr s.toNNReal (toNNReal_mem hs) (by rwa [Real.coe_toNNReal _ hs0])
    rw [dist_eq_norm (E := E →L[ℝ] E →L[ℝ] ℝ)] at hd
    set B := fderiv ℝ (fderiv ℝ ψ') (x r) - fderiv ℝ (fderiv ℝ ψ') (x s.toNNReal)
    have hexp : (∑ i, fderiv ℝ (fderiv ℝ ψ') (x r) (σf i s.toNNReal) (σf i s.toNNReal)) -
        ∑ i, fderiv ℝ (fderiv ℝ ψ') (x s.toNNReal) (σf i s.toNNReal) (σf i s.toNNReal) =
        ∑ i, ∑ j, ∑ j', B (bE j) (bE j') * (bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← bilin_expand bE B]
      simp only [B, sub_apply]
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j' _ => ?_
    rw [abs_mul]
    have hB : |B (bE j) (bE j')| ≤ ε * (‖bE j‖ * ‖bE j'‖) := by
      rw [← Real.norm_eq_abs]
      calc ‖B (bE j) (bE j')‖ ≤ ‖B‖ * ‖bE j‖ * ‖bE j'‖ := B.le_opNorm₂ _ _
        _ ≤ ε * ‖bE j‖ * ‖bE j'‖ := by gcongr
        _ = _ := by ring
    calc |B (bE j) (bE j')| * |bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)|
        ≤ ε * (‖bE j‖ * ‖bE j'‖) * |bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal)| :=
          mul_le_mul_of_nonneg_right hB (abs_nonneg _)
      _ = _ := by ring

omit [Fintype κ] in
theorem tendsto_Pc (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') (hst : s₀ ≤ t)
    (hN : ContinuousOn Nf (Icc s₀ t)) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) :
    Tendsto (Pc ψ' s₀ t x Nf Df) atTop (𝓝 0) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ') := hψc.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ ψ')) := h1.continuous_fderiv (by norm_num)
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ ψ')) := (hψs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖fderiv ℝ (fderiv ℝ ψ') y‖ ≤ C :=
    Continuous.bounded_above_of_compact_support (E := E →L[ℝ] E →L[ℝ] ℝ) (α := E)
      (f := fderiv ℝ (fderiv ℝ ψ')) h2 hs2
  have hC0 : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hC 0)
  refine tendsto_zero_of_forall_le (3 * C * ∫ s in (s₀ : ℝ)..t, ‖Df s.toNNReal‖) fun η hη => ?_
  filter_upwards [eventually_dist_grid_le hst hN hη, eventually_norm_dA_le hst hD hη] with m hNm hAm
  have h3 : 0 ≤ 3 * C * η := mul_nonneg (mul_nonneg (by norm_num) hC0) hη.le
  calc |Pc ψ' s₀ t x Nf Df m| ≤ ∑ k ∈ range (m + 1), 3 * C * η * ‖dA s₀ t Df m k‖ := by
        unfold Pc
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        set B := fderiv ℝ (fderiv ℝ ψ') (x (grid s₀ t m k))
        set v := Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k) with hv_def
        set w := dA s₀ t Df m k
        have hv : ‖v‖ ≤ η := by rw [hv_def, ← dist_eq_norm]; exact hNm k
        have hw : ‖w‖ ≤ η := hAm k
        have hB : ‖B‖ ≤ C := hC _
        have e1 : |B v w| ≤ C * η * ‖w‖ := by
          rw [← Real.norm_eq_abs]
          calc ‖B v w‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := B.le_opNorm₂ v w
            _ ≤ C * η * ‖w‖ := by gcongr
        have e2 : |B w v| ≤ C * η * ‖w‖ := by
          rw [← Real.norm_eq_abs]
          calc ‖B w v‖ ≤ ‖B‖ * ‖w‖ * ‖v‖ := B.le_opNorm₂ w v
            _ ≤ C * ‖w‖ * η := by gcongr
            _ = C * η * ‖w‖ := by ring
        have e3 : |B w w| ≤ C * η * ‖w‖ := by
          rw [← Real.norm_eq_abs]
          calc ‖B w w‖ ≤ ‖B‖ * ‖w‖ * ‖w‖ := B.le_opNorm₂ w w
            _ ≤ C * ‖w‖ * η := by gcongr
            _ = C * η * ‖w‖ := by ring
        calc |B v w + B w v + B w w| ≤ |B v w| + |B w v| + |B w w| := abs_add_three _ _ _
          _ ≤ _ := by linarith
    _ = 3 * C * η * ∑ k ∈ range (m + 1), ‖dA s₀ t Df m k‖ := by rw [Finset.mul_sum]
    _ ≤ 3 * C * η * ∫ s in (s₀ : ℝ)..t, ‖Df s.toNNReal‖ :=
        mul_le_mul_of_nonneg_left (sum_norm_dA_le hst hD m) h3
    _ = _ := by ring

omit [Fintype κ] in
theorem eventually_abs_Rm_le (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') (hst : s₀ ≤ t)
    (hx : ContinuousOn x (Icc s₀ t)) (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t)
    (hrep : ∀ u ∈ Icc s₀ t, x u = x s₀ + (Nf u - Nf s₀) + ∫ s in (s₀ : ℝ)..u, Df s.toNNReal) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, |Rm ψ' s₀ t x m| ≤ ε * (2 * (∑ j, ‖bE j‖ ^ 2) * ∑ j, ∑ k ∈ range (m + 1),
      (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2 + 1) := by
  obtain ⟨δ, hδ, hT⟩ := taylor_two hψc hψs hε
  have hI : 0 ≤ ∫ s in (s₀ : ℝ)..t, ‖Df s.toNNReal‖ :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun _ _ => norm_nonneg _
  set I := ∫ s in (s₀ : ℝ)..t, ‖Df s.toNNReal‖
  filter_upwards [eventually_dist_grid_le hst hx hδ,
    eventually_norm_dA_le hst hD (η := 1 / (2 * (I + 1))) (by positivity)] with m hxm hAm
  set CE := ∑ j, ‖bE j‖ ^ 2
  have hsumA : ∑ k ∈ range (m + 1), ‖dA s₀ t Df m k‖ ^ 2 ≤ 1 / 2 := by
    calc _ ≤ ∑ k ∈ range (m + 1), 1 / (2 * (I + 1)) * ‖dA s₀ t Df m k‖ :=
          Finset.sum_le_sum fun k _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hAm k) (norm_nonneg _)
      _ = 1 / (2 * (I + 1)) * ∑ k ∈ range (m + 1), ‖dA s₀ t Df m k‖ := by rw [Finset.mul_sum]
      _ ≤ 1 / (2 * (I + 1)) * I := mul_le_mul_of_nonneg_left (sum_norm_dA_le hst hD m) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hcomm : ∑ j, ∑ k ∈ range (m + 1), (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2 =
      ∑ k ∈ range (m + 1), ∑ j, (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2 :=
    Finset.sum_comm
  calc |Rm ψ' s₀ t x m| ≤ ∑ k ∈ range (m + 1), ε * ‖x (grid s₀ t m (k + 1)) - x (grid s₀ t m k)‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact hT _ _ (by rw [← dist_eq_norm]; exact hxm k)
    _ ≤ ∑ k ∈ range (m + 1), (ε * (2 * CE) *
          ∑ j, (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2 +
          ε * 2 * ‖dA s₀ t Df m k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [incr_eq hst hD hrep m k]
        have h1 := norm_sq_le_coord bE (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))
        have h2 := norm_add_le (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)) (dA s₀ t Df m k)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h4 : ‖Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k) + dA s₀ t Df m k‖ ^ 2 ≤
            2 * (CE * ∑ j, (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2) +
            2 * ‖dA s₀ t Df m k‖ ^ 2 := by
          nlinarith [sq_nonneg (‖Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k)‖ - ‖dA s₀ t Df m k‖)]
        calc ε * ‖Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k) + dA s₀ t Df m k‖ ^ 2
            ≤ ε * (2 * (CE * ∑ j, (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2) +
              2 * ‖dA s₀ t Df m k‖ ^ 2) := mul_le_mul_of_nonneg_left h4 hε.le
          _ = _ := by ring
    _ = ε * (2 * CE * ∑ j, ∑ k ∈ range (m + 1),
          (bE.coord j (Nf (grid s₀ t m (k + 1)) - Nf (grid s₀ t m k))) ^ 2 +
          2 * ∑ k ∈ range (m + 1), ‖dA s₀ t Df m k‖ ^ 2) := by
        rw [hcomm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le

end QD.ItoFormula
