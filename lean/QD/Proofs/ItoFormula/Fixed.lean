module

public import QD.Proofs.ItoFormula.Core

/-!
# The setting of the real Itô formula and the pathwise identification of the discretized sums

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.Setting`: a real `C²` function `ψ` on an open set `U`, an Itô process `X = X_{s₀} + (N - N_{s₀}) + ∫ D` on
  `[s₀, τ]` staying in `U`, and a joint Itô family `(M, b)` indexed by `Option ι`: the coordinates of `N` (and of `σ`) in a
  basis of `E`, and a process `J = M none` whose integrand is `Dψ(X)σ` on `[s₀, τ]`.
* On `{t ≤ R}` the stopped sums `QD.ItoFormula.Q1R`, `QD.ItoFormula.Q2R`, `QD.ItoFormula.SR` are the unstopped
  discretized sums of the Taylor decomposition (`QD.ItoFormula.Q1R_eq`, `QD.ItoFormula.Q2R_eq`, `QD.ItoFormula.SR_eq`).
* The stopped brackets are monotone on the diagonal and of bounded variation along the grid.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type*} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The setting of the real Itô formula. -/
structure Setting (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (bE : Module.Basis ι ℝ E)
    (U : Set E) (ψ : E → ℝ) (s₀ : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (X N D : ℝ≥0 → Ω → E)
    (σ : κ → ℝ≥0 → Ω → E) (b : Option ι → κ → ℝ≥0 → Ω → ℝ) (M : Option ι → ℝ≥0 → Ω → ℝ) : Prop where
  hU : IsOpen U
  hψ : ContDiffOn ℝ 2 ψ U
  hτ : IsStoppingTime ℱ τ
  hX : IsStronglyProgressive ℱ X
  hJ : JointIto P ℱ W b M
  hb : ∀ j i s ω, b (some j) i s ω = bE.coord j (σ i s ω)
  hM : ∀ j t ω, M (some j) t ω = bE.coord j (N t ω)
  hbJ : ∀ᵐ ω ∂P, ∀ i s, s₀ ≤ s → (s : WithTop ℝ≥0) ≤ τ ω → b none i s ω = fderiv ℝ ψ (X s ω) (σ i s ω)
  hD : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume s₀ T
  hrep : ∀ᵐ ω ∂P, ∀ u ∈ tset s₀ (τ ω),
    X u ω = X s₀ ω + (N u ω - N s₀ ω) + (∫ s in (s₀ : ℝ)..u, D s.toNNReal ω) ∧ X u ω ∈ U


variable {bE : Module.Basis ι ℝ E} {U : Set E} {ψ : E → ℝ} {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {X N D : ℝ≥0 → Ω → E}
  {σ : κ → ℝ≥0 → Ω → E} {b : Option ι → κ → ℝ≥0 → Ω → ℝ} {M : Option ι → ℝ≥0 → Ω → ℝ}

namespace Setting

variable (S : Setting P ℱ W bE U ψ s₀ τ X N D σ b M)
include S

lemma ae_contM : ∀ᵐ ω ∂P, ∀ a, Continuous fun u => M a u ω :=
  ae_all_iff.2 fun a => (S.hJ.single a).2.2.2.2.1.1

lemma ae_contN : ∀ᵐ ω ∂P, Continuous fun u => N u ω := by
  filter_upwards [S.ae_contM] with ω hω
  have e : (fun u => N u ω) = fun u => ∑ j, M (some j) u ω • bE j := by
    funext u
    simp only [S.hM, Module.Basis.coord_apply]
    exact (bE.sum_repr (N u ω)).symm
  rw [e]
  exact continuous_finsetSum _ fun j _ => (hω (some j)).smul continuous_const

lemma ae_contX : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (tset s₀ (τ ω)) ∧ ∀ v ∈ tset s₀ (τ ω), X v ω ∈ U := by
  filter_upwards [S.ae_contN, S.hD, S.hrep] with ω hN hD hrep
  exact ⟨continuousOn_of_rep (Df := fun s => D s ω) hN hD fun u hu => (hrep u hu).1, fun v hv => (hrep v hv).2⟩

end Setting

section Brk

variable {A : Type*} [Fintype A] [DecidableEq A] {β : A → κ → ℝ≥0 → Ω → ℝ} {ω : Ω}

lemma BrkPath.brk_sub_nonneg (h : BrkPath β ω) (a : A) {u v : ℝ≥0} (huv : u ≤ v) :
    0 ≤ brk β a a v ω - brk β a a u ω := by
  rw [h.brk_sub]
  exact intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 huv) fun s _ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma BrkPath.abs_brk_sub_le (h : BrkPath β ω) (a a' : A) {u v : ℝ≥0} (huv : u ≤ v) :
    |brk β a a' v ω - brk β a a' u ω| ≤
      (1 / 2) * (brk β a a v ω - brk β a a u ω) + (1 / 2) * (brk β a' a' v ω - brk β a' a' u ω) := by
  rw [h.brk_sub, h.brk_sub, h.brk_sub]
  have huv' : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 huv
  have hi := h.intervalIntegrable_sum a a' u v
  have hg := ((h.intervalIntegrable_sum a a u v).const_mul (1 / 2)).add
    ((h.intervalIntegrable_sum a' a' u v).const_mul (1 / 2))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((h.intervalIntegrable_sum a a u v).const_mul (1 / 2))
      ((h.intervalIntegrable_sum a' a' u v).const_mul (1 / 2))]
  refine (intervalIntegral.abs_integral_le_integral_abs huv').trans ?_
  refine intervalIntegral.integral_mono_on huv' hi.abs hg fun s _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set x := β a i s.toNNReal ω
  set y := β a' i s.toNNReal ω
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

end Brk

variable {R : Ω → WithTop ℝ≥0} {n : ℕ}

lemma ae_mono_stopped (hBrk : ∀ᵐ ω ∂P, BrkPath b ω) :
    ∀ᵐ ω ∂P, ∀ a, Monotone fun u => stoppedProcess (brk b a a) R u ω := by
  filter_upwards [hBrk] with ω hω a u v huv
  simp only [stoppedProcess_eq_clampTime]
  exact sub_nonneg.1 (hω.brk_sub_nonneg a (clampTime_zero_mono _ huv))

lemma ae_var_stopped (hBrk : ∀ᵐ ω ∂P, BrkPath b ω)
    (hbdd : ∀ᵐ ω ∂P, ∀ a a' u, |stoppedProcess (brk b a a') R u ω| ≤ n) (s₀ t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ a a' (m : ℕ), ∑ k ∈ range (m + 1),
      |stoppedProcess (brk b a a') R (grid s₀ t m (k + 1)) ω - stoppedProcess (brk b a a') R (grid s₀ t m k) ω| ≤
        2 * n := by
  filter_upwards [hBrk, hbdd] with ω hω hb a a' m
  have hk : ∀ k, |stoppedProcess (brk b a a') R (grid s₀ t m (k + 1)) ω -
      stoppedProcess (brk b a a') R (grid s₀ t m k) ω| ≤
      (1 / 2) * (stoppedProcess (brk b a a) R (grid s₀ t m (k + 1)) ω -
        stoppedProcess (brk b a a) R (grid s₀ t m k) ω) +
      (1 / 2) * (stoppedProcess (brk b a' a') R (grid s₀ t m (k + 1)) ω -
        stoppedProcess (brk b a' a') R (grid s₀ t m k) ω) := fun k => by
    simp only [stoppedProcess_eq_clampTime]
    exact hω.abs_brk_sub_le a a' (clampTime_zero_mono _ (grid_mono m (Nat.le_succ k)))
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun k => stoppedProcess (brk b a a) R (grid s₀ t m k) ω),
    Finset.sum_range_sub (fun k => stoppedProcess (brk b a' a') R (grid s₀ t m k) ω)]
  have h1 := hb a a (grid s₀ t m (m + 1))
  have h2 := hb a a (grid s₀ t m 0)
  have h3 := hb a' a' (grid s₀ t m (m + 1))
  have h4 := hb a' a' (grid s₀ t m 0)
  rw [abs_le] at h1 h2 h3 h4
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

section Identities

variable (bE) {ψ' : E → ℝ} {G' : Set Ω} {s₀ t : ℝ≥0} {ω : Ω}

lemma stopped_eq_of_le {Z : ℝ≥0 → Ω → ℝ} {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ R ω) :
    stoppedProcess Z R u ω = Z u ω := by
  rw [stoppedProcess_eq_clampTime, clampTime_zero_of_le hu]

lemma grid_le_R (hst : s₀ ≤ t) (htR : (t : WithTop ℝ≥0) ≤ R ω) (m k : ℕ) :
    ((grid s₀ t m k : ℝ≥0) : WithTop ℝ≥0) ≤ R ω :=
  (WithTop.coe_le_coe.2 (grid_le hst m k)).trans htR

omit [Fintype κ] [DecidableEq ι] in
lemma Q1R_eq (hM : ∀ j t ω, M (some j) t ω = bE.coord j (N t ω)) (hG : ω ∈ G') (hst : s₀ ≤ t)
    (htR : (t : WithTop ℝ≥0) ≤ R ω) (m : ℕ) :
    Q1R bE ψ' G' X s₀ t M R m ω = ∑ k ∈ range (m + 1),
      fderiv ℝ ψ' (X (grid s₀ t m k) ω) (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω) -
        (M none t ω - M none s₀ ω) := by
  unfold Q1R
  simp only [stopped_eq_of_le (grid_le_R hst htR m _)]
  have hk : ∀ k, ∑ a, w1 bE ψ' G' X s₀ t m k a ω * (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) =
      fderiv ℝ ψ' (X (grid s₀ t m k) ω) (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω) -
        (M none (grid s₀ t m (k + 1)) ω - M none (grid s₀ t m k) ω) := by
    intro k
    rw [sum_w1_mul bE ψ' X s₀ t hG m k (fun a => M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω)]
    simp only [hM, ← map_sub]
    rw [← clm_expand bE]
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k => M none (grid s₀ t m k) ω), grid_last hst, grid_zero]

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
lemma SR_eq (hM : ∀ j t ω, M (some j) t ω = bE.coord j (N t ω)) (hst : s₀ ≤ t) (htR : (t : WithTop ℝ≥0) ≤ R ω)
    (j : ι) (m : ℕ) :
    SR s₀ t M R j m ω = ∑ k ∈ range (m + 1), (bE.coord j (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω)) ^ 2 := by
  unfold SR
  simp only [stopped_eq_of_le (grid_le_R hst htR m _), hM, map_sub]

lemma Q2R_eq (hb : ∀ j i s ω, b (some j) i s ω = bE.coord j (σ i s ω))
    (hM : ∀ j t ω, M (some j) t ω = bE.coord j (N t ω)) (hω : BrkPath b ω) (hG : ω ∈ G') (hst : s₀ ≤ t)
    (htR : (t : WithTop ℝ≥0) ≤ R ω) (m : ℕ) :
    Q2R bE ψ' G' X s₀ t b M R m ω = ∑ k ∈ range (m + 1), fderiv ℝ (fderiv ℝ ψ') (X (grid s₀ t m k) ω)
        (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω) (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω) -
      ∑ k ∈ range (m + 1), qk ψ' s₀ t (fun u => X u ω) (fun i u => σ i u ω) m k := by
  unfold Q2R
  simp only [stopped_eq_of_le (grid_le_R hst htR m _)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∑ a, ∑ a', g2 bE ψ' G' X s₀ t m k a a' ω * ((M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) *
      (M a' (grid s₀ t m (k + 1)) ω - M a' (grid s₀ t m k) ω)) = fderiv ℝ (fderiv ℝ ψ') (X (grid s₀ t m k) ω)
        (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω) (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω) := by
    rw [sum_g2_mul bE ψ' X s₀ t hG m k (fun a a' => (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) *
      (M a' (grid s₀ t m (k + 1)) ω - M a' (grid s₀ t m k) ω))]
    simp only [hM, ← map_sub]
    rw [bilin_expand bE]
  have h2 : ∑ a, ∑ a', g2 bE ψ' G' X s₀ t m k a a' ω * (brk b a a' (grid s₀ t m (k + 1)) ω -
      brk b a a' (grid s₀ t m k) ω) = qk ψ' s₀ t (fun u => X u ω) (fun i u => σ i u ω) m k := by
    rw [hω.sum_g (g2 bE ψ' G' X s₀ t m k · · ω)]
    unfold qk
    congr 1
    funext s
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_g2_mul bE ψ' X s₀ t hG m k (fun a a' => b a i s.toNNReal ω * b a' i s.toNNReal ω)]
    simp only [hb]
    rw [bilin_expand bE]
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a' _ => mul_sub _ _ _

end Identities

end QD.ItoFormula
