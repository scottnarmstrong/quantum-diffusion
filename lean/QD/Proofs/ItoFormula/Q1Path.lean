module

public import QD.Proofs.ItoFormula.Variance
public import QD.Proofs.ItoFormula.Riemann
public import Mathlib.Data.Fintype.BigOperators

/-!
# The weights of the discretized Itô integral and the pathwise form of its variance

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

The martingales are indexed by `Option ι`: `some j` is the `j`-th coordinate of `N` in a basis of `E`, and `none` is the
candidate Itô integral `J` of `Dψ(X)σ`. The first-order weights `QD.ItoFormula.w1` (on an event `G'` known at `s₀`) are
`Dψ'(X_{t_k}) e_j` and `-1`, the second-order weights `QD.ItoFormula.g2` are `D²ψ'(X_{t_k})(e_j, e_j')`.
`QD.ItoFormula.Fvar` is the conditional variance `∑ₖ ∑ w w Δβ` of the first-order sum, written as a sum of time integrals of
squares (`QD.ItoFormula.Fvar_eq`) and bounded by the oscillation of `Dψ'(X)` times the bracket of `N` (`QD.ItoFormula.Fvar_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset intervalIntegral
open scoped NNReal

namespace QD.ItoFormula

variable {Ω : Type*} {κ : Type*} [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order weights. -/
noncomputable def w1 (bE : Module.Basis ι ℝ E) (ψ' : E → ℝ) (G' : Set Ω) (X : ℝ≥0 → Ω → E) (s₀ t : ℝ≥0) (m k : ℕ)
    (a : Option ι) (ω : Ω) : ℝ :=
  G'.indicator (fun _ => (1 : ℝ)) ω * a.elim (-1) fun j => fderiv ℝ ψ' (X (grid s₀ t m k) ω) (bE j)

/-- Second-order weights. -/
noncomputable def g2 (bE : Module.Basis ι ℝ E) (ψ' : E → ℝ) (G' : Set Ω) (X : ℝ≥0 → Ω → E) (s₀ t : ℝ≥0) (m k : ℕ)
    (a a' : Option ι) (ω : Ω) : ℝ :=
  G'.indicator (fun _ => (1 : ℝ)) ω *
    a.elim 0 fun j => a'.elim 0 fun j' => fderiv ℝ (fderiv ℝ ψ') (X (grid s₀ t m k) ω) (bE j) (bE j')

variable (bE : Module.Basis ι ℝ E) (ψ' : E → ℝ) {G' : Set Ω} (X : ℝ≥0 → Ω → E) (s₀ t : ℝ≥0)

omit [DecidableEq ι] in
lemma sum_w1_mul {ω : Ω} (hG : ω ∈ G') (m k : ℕ) (y : Option ι → ℝ) :
    ∑ a, w1 bE ψ' G' X s₀ t m k a ω * y a =
      -y none + ∑ j, fderiv ℝ ψ' (X (grid s₀ t m k) ω) (bE j) * y (some j) := by
  simp [w1, Fintype.sum_option, indicator_of_mem hG]

omit [Fintype ι] [DecidableEq ι] in
lemma w1_of_notMem {ω : Ω} (hG : ω ∉ G') (m k : ℕ) (a : Option ι) : w1 bE ψ' G' X s₀ t m k a ω = 0 := by
  simp [w1, indicator_of_notMem hG]

omit [DecidableEq ι] in
lemma sum_g2_mul {ω : Ω} (hG : ω ∈ G') (m k : ℕ) (y : Option ι → Option ι → ℝ) :
    ∑ a, ∑ a', g2 bE ψ' G' X s₀ t m k a a' ω * y a a' =
      ∑ j, ∑ j', fderiv ℝ (fderiv ℝ ψ') (X (grid s₀ t m k) ω) (bE j) (bE j') * y (some j) (some j') := by
  simp [g2, Fintype.sum_option, indicator_of_mem hG]

omit [DecidableEq ι] in
lemma abs_w1_le {C1 : ℝ} (hC1 : ∀ y, ‖fderiv ℝ ψ' y‖ ≤ C1) (m k : ℕ) (a : Option ι) (ω : Ω) :
    |w1 bE ψ' G' X s₀ t m k a ω| ≤ C1 * ∑ j, ‖bE j‖ + 1 := by
  have hC0 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hS : 0 ≤ ∑ j, ‖bE j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hind : |G'.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
    by_cases h : ω ∈ G' <;> simp [h]
  rw [w1, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hind).trans ?_
  cases a with
  | none => simp only [Option.elim_none, abs_neg, abs_one]; nlinarith
  | some j =>
    simp only [Option.elim_some]
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ ψ' (X (grid s₀ t m k) ω) (bE j)‖ ≤ ‖fderiv ℝ ψ' (X (grid s₀ t m k) ω)‖ * ‖bE j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C1 * ∑ j, ‖bE j‖ := mul_le_mul (hC1 _) (Finset.single_le_sum (fun j _ => norm_nonneg (bE j))
          (Finset.mem_univ j)) (norm_nonneg _) hC0
      _ ≤ _ := le_add_of_nonneg_right zero_le_one

omit [DecidableEq ι] in
lemma abs_g2_le {C2 : ℝ} (hC2 : ∀ y, ‖fderiv ℝ (fderiv ℝ ψ') y‖ ≤ C2) (m k : ℕ) (a a' : Option ι) (ω : Ω) :
    |g2 bE ψ' G' X s₀ t m k a a' ω| ≤ C2 * (∑ j, ‖bE j‖) ^ 2 := by
  have hC0 : 0 ≤ C2 := (ContinuousLinearMap.opNorm_nonneg _).trans (hC2 0)
  have hS : 0 ≤ ∑ j, ‖bE j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hind : |G'.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
    by_cases h : ω ∈ G' <;> simp [h]
  rw [g2, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hind).trans ?_
  cases a with
  | none => simp only [Option.elim_none, abs_zero]; positivity
  | some j =>
    cases a' with
    | none => simp only [Option.elim_some, Option.elim_none, abs_zero]; positivity
    | some j' =>
      simp only [Option.elim_some]
      rw [← Real.norm_eq_abs]
      have h1 := Finset.single_le_sum (fun j _ => norm_nonneg (bE j)) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (fun j _ => norm_nonneg (bE j)) (Finset.mem_univ j')
      calc ‖fderiv ℝ (fderiv ℝ ψ') (X (grid s₀ t m k) ω) (bE j) (bE j')‖
          ≤ ‖fderiv ℝ (fderiv ℝ ψ') (X (grid s₀ t m k) ω)‖ * ‖bE j‖ * ‖bE j'‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C2 * (∑ j, ‖bE j‖) * (∑ j, ‖bE j‖) := by gcongr; exact hC2 _
        _ = _ := by ring

variable {b : Option ι → κ → ℝ≥0 → Ω → ℝ} (R : Ω → WithTop ℝ≥0)

/-- The conditional variance of the first-order sum. -/
noncomputable def Fvar (b : Option ι → κ → ℝ≥0 → Ω → ℝ) (G' : Set Ω) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range (m + 1), ∑ a, ∑ a', w1 bE ψ' G' X s₀ t m k a ω * w1 bE ψ' G' X s₀ t m k a' ω *
    (stoppedProcess (brk b a a') R (grid s₀ t m (k + 1)) ω - stoppedProcess (brk b a a') R (grid s₀ t m k) ω)

/-- The stopped grid times. -/
noncomputable def cgrid (s₀ t : ℝ≥0) (R : Ω → WithTop ℝ≥0) (m : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  (clampTime 0 (grid s₀ t m k) (R ω) : ℝ)

omit [Fintype κ] [NormedSpace ℝ E] in
lemma cgrid_mono (m : ℕ) (ω : Ω) : Monotone (cgrid (Ω := Ω) s₀ t R m ω) := fun _ _ h =>
  NNReal.coe_le_coe.2 (clampTime_zero_mono _ (grid_mono m h))

lemma Fvar_eq {ω : Ω} (hω : BrkPath b ω) (m : ℕ) :
    Fvar bE ψ' X s₀ t R b G' m ω = ∑ k ∈ range (m + 1), ∫ s in cgrid s₀ t R m ω k..cgrid s₀ t R m ω (k + 1),
      ∑ i, ∑ a, ∑ a', w1 bE ψ' G' X s₀ t m k a ω * w1 bE ψ' G' X s₀ t m k a' ω *
        (b a i s.toNNReal ω * b a' i s.toNNReal ω) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [stoppedProcess_eq_clampTime]
  exact hω.sum_g (fun a a' => w1 bE ψ' G' X s₀ t m k a ω * w1 bE ψ' G' X s₀ t m k a' ω) _ _

omit [DecidableEq ι] in
lemma sum_sum_eq_sq (w : Option ι → ℝ) (y : Option ι → ℝ) :
    ∑ a, ∑ a', w a * w a' * (y a * y a') = (∑ a, w a * y a) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

lemma Fvar_nonneg {ω : Ω} (hω : BrkPath b ω) (m : ℕ) : 0 ≤ Fvar bE ψ' X s₀ t R b G' m ω := by
  rw [Fvar_eq bE ψ' X s₀ t R hω]
  refine sum_integral_nonneg (cgrid_mono s₀ t R m ω) _ fun k s => Finset.sum_nonneg fun i _ => ?_
  rw [sum_sum_eq_sq]
  exact sq_nonneg _

omit [DecidableEq ι] in
lemma sq_apply_le_coord (L : E →L[ℝ] ℝ) (v : E) :
    (L v) ^ 2 ≤ ‖L‖ ^ 2 * ((∑ j, ‖bE j‖ ^ 2) * ∑ j, (bE.coord j v) ^ 2) := by
  have h1 : |L v| ≤ ‖L‖ * ‖v‖ := by rw [← Real.norm_eq_abs]; exact L.le_opNorm v
  have h2 := norm_sq_le_coord bE v
  calc (L v) ^ 2 = |L v| ^ 2 := (sq_abs _).symm
    _ ≤ (‖L‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ‖L‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- **The variance bound.** Along a path where the integrand of `J` is `Dψ'(X)σ` up to `R`, the variance is at most the squared
oscillation of `Dψ'(X)` on the grid steps times the bracket of `N`. -/
theorem Fvar_le {σ : κ → ℝ≥0 → Ω → E} {ω : Ω} (hω : BrkPath b ω) (hG : ω ∈ G')
    (hb : ∀ j i s, b (some j) i s ω = bE.coord j (σ i s ω)) (hst : s₀ ≤ t)
    (hkey : ∀ u ∈ Icc s₀ t, (u : WithTop ℝ≥0) ≤ R ω → ∀ i, b none i u ω = fderiv ℝ ψ' (X u ω) (σ i u ω))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (m : ℕ)
    (hθ : ∀ k, ∀ u ∈ Icc s₀ t, grid s₀ t m k ≤ u → u ≤ grid s₀ t m (k + 1) → (u : WithTop ℝ≥0) ≤ R ω →
      ‖fderiv ℝ ψ' (X (grid s₀ t m k) ω) - fderiv ℝ ψ' (X u ω)‖ ^ 2 ≤ θ)
    {n : ℝ} (hβ : ∀ j u, |brk b (some j) (some j) (clampTime 0 u (R ω)) ω| ≤ n) :
    Fvar bE ψ' X s₀ t R b G' m ω ≤ θ * (∑ j, ‖bE j‖ ^ 2) * (Fintype.card ι * (2 * n)) := by
  set CE := ∑ j, ‖bE j‖ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hgsi : ∀ u v : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => ∑ j, ∑ i, b (some j) i s.toNNReal ω * b (some j) i s.toNNReal ω) volume u v := fun u v =>
    intervalIntegrable_fun_sum _ fun j _ => hω.intervalIntegrable_sum _ _ u v
  rw [Fvar_eq bE ψ' X s₀ t R hω]
  have hstep := sum_integral_le (cgrid_mono s₀ t R m ω) (m + 1)
    (f := fun k s => ∑ i, ∑ a, ∑ a', w1 bE ψ' G' X s₀ t m k a ω * w1 bE ψ' G' X s₀ t m k a' ω *
        (b a i s.toNNReal ω * b a' i s.toNNReal ω)) (g := fun s => θ * CE * ∑ j, ∑ i, b (some j) i s.toNNReal ω * b (some j) i s.toNNReal ω)
    (fun k => intervalIntegrable_fun_sum _ fun i _ => intervalIntegrable_fun_sum _ fun a _ =>
      intervalIntegrable_fun_sum _ fun a' _ => (hω.intervalIntegrable a a' i _ _).const_mul _)
    ((hgsi _ _).const_mul _) ?_
  · refine hstep.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hθ0 hCE0)
    have e : ∫ s in cgrid s₀ t R m ω 0..cgrid s₀ t R m ω (m + 1),
        ∑ j, ∑ i, b (some j) i s.toNNReal ω * b (some j) i s.toNNReal ω = ∑ j, (brk b (some j) (some j) (clampTime 0 (grid s₀ t m (m + 1)) (R ω)) ω -
        brk b (some j) (some j) (clampTime 0 (grid s₀ t m 0) (R ω)) ω) := by
      simp only [cgrid]
      rw [integral_finsetSum fun j _ => hω.intervalIntegrable_sum _ _ _ _]
      exact Finset.sum_congr rfl fun j _ => (hω.brk_sub _ _ _ _).symm
    rw [e]
    calc ∑ j, (brk b (some j) (some j) (clampTime 0 (grid s₀ t m (m + 1)) (R ω)) ω -
          brk b (some j) (some j) (clampTime 0 (grid s₀ t m 0) (R ω)) ω) ≤ ∑ _j : ι, 2 * n :=
          Finset.sum_le_sum fun j _ => by
            have h1 := hβ j (grid s₀ t m (m + 1))
            have h2 := hβ j (grid s₀ t m 0)
            rw [abs_le] at h1 h2
            linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro k _ hlt s hs
    have hck := clampTime_zero_of_lt (NNReal.coe_lt_coe.1 hlt)
    have hs0 : 0 ≤ s := (NNReal.coe_nonneg _).trans hs.1
    set u := s.toNNReal with hu
    have hus : (u : ℝ) = s := Real.coe_toNNReal _ hs0
    have hku : grid s₀ t m k ≤ u := by
      rw [← NNReal.coe_le_coe, hus, ← hck]
      exact hs.1
    have huc : u ≤ clampTime 0 (grid s₀ t m (k + 1)) (R ω) := by
      rw [← NNReal.coe_le_coe, hus]
      exact hs.2
    have huk1 : u ≤ grid s₀ t m (k + 1) := huc.trans (clampTime_zero_le _ _)
    have huR : (u : WithTop ℝ≥0) ≤ R ω := (WithTop.coe_le_coe.2 huc).trans (coe_clampTime_zero_le _ _)
    have huI : u ∈ Icc s₀ t := ⟨(grid_ge m k).trans hku, huk1.trans (grid_le hst m _)⟩
    have hsq : ∀ i, ∑ a, ∑ a', w1 bE ψ' G' X s₀ t m k a ω * w1 bE ψ' G' X s₀ t m k a' ω *
        (b a i u ω * b a' i u ω) = ((fderiv ℝ ψ' (X (grid s₀ t m k) ω) - fderiv ℝ ψ' (X u ω)) (σ i u ω)) ^ 2 := by
      intro i
      rw [sum_sum_eq_sq, sum_w1_mul bE ψ' X s₀ t hG m k (fun a => b a i u ω), hkey u huI huR i]
      simp only [hb]
      rw [← clm_expand bE, sub_apply]
      ring
    rw [Finset.sum_congr rfl fun i _ => hsq i]
    calc ∑ i, ((fderiv ℝ ψ' (X (grid s₀ t m k) ω) - fderiv ℝ ψ' (X u ω)) (σ i u ω)) ^ 2
        ≤ ∑ i, θ * (CE * ∑ j, (bE.coord j (σ i u ω)) ^ 2) := Finset.sum_le_sum fun i _ =>
          (sq_apply_le_coord bE _ _).trans (mul_le_mul_of_nonneg_right (hθ k u huI hku huk1 huR)
            (mul_nonneg hCE0 (Finset.sum_nonneg fun j _ => sq_nonneg _)))
      _ = θ * CE * ∑ j, ∑ i, b (some j) i s.toNNReal ω * b (some j) i s.toNNReal ω := by
          simp only [hb, ← sq, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end QD.ItoFormula
