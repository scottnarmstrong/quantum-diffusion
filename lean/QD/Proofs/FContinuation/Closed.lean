module

public import QD.Defs.M1.Transforms
public import QD.Lib.RelNormForms
public import QD.Lib.BranchRegularity.Branch
public import QD.Lib.BranchRegularity.Limit
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Proposition 11.5: the distance bounds are closed

Source: ("a common stop up to which the distances to the references of each pair and conjugate pair
... are at most `ε₂`"). The stop of the proof is the exit of a closed condition; this file shows that the distance conditions
are closed. A relative norm at most `e_k` along `Φ_k → Φ`, `Y_k → Y`, `e_k → e` is at most `e` at the limit
(`relNorm_le_of_tendsto`), and the opposite-sign distance `dist_τ` at most `ε` along converging data is at most `ε` at the limit,
where the transform's denominator `Δ + τ v_*` does not vanish and the energy form's inverse exists (`distOpp_le_of_tendsto`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ENNReal

namespace QD.FContinuation

open QD.Lib.RelNormForms QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
lemma tendsto_pairing {Yk : ℕ → Matrix σ σ ℂ} {Y : Matrix σ σ ℂ} (hY : Tendsto Yk atTop (𝓝 Y)) (f w : σ → ℂ) :
    Tendsto (fun k => ‖star f ⬝ᵥ (Yk k *ᵥ w)‖) atTop (𝓝 ‖star f ⬝ᵥ (Y *ᵥ w)‖) := by
  have hc : Continuous fun Z : Matrix σ σ ℂ => ‖star f ⬝ᵥ (Z *ᵥ w)‖ :=
    continuous_norm.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  exact (hc.tendsto Y).comp hY

omit [DecidableEq σ] in
lemma tendsto_formLen {Φk : ℕ → Matrix σ σ ℂ} {Φ : Matrix σ σ ℂ} (hΦ : Tendsto Φk atTop (𝓝 Φ)) (f : σ → ℂ) :
    Tendsto (fun k => formLen (Φk k) f) atTop (𝓝 (formLen Φ f)) := by
  have hc : Continuous fun Z : Matrix σ σ ℂ => formLen Z f := by
    unfold formLen
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
  exact (hc.tendsto Φ).comp hΦ

omit [DecidableEq σ] in
/-- **A bound on the relative norm passes to limits.** -/
theorem relNorm_le_of_tendsto {Φk Yk : ℕ → Matrix σ σ ℂ} {Φ Y : Matrix σ σ ℂ} {ek : ℕ → ℝ} {e : ℝ}
    (hΦ : Tendsto Φk atTop (𝓝 Φ)) (hY : Tendsto Yk atTop (𝓝 Y)) (he : Tendsto ek atTop (𝓝 e)) (hek : ∀ k, 0 ≤ ek k)
    (h : ∀ k, relNorm (Φk k) (Yk k) ≤ ENNReal.ofReal (ek k)) : relNorm Φ Y ≤ ENNReal.ofReal e :=
  relNorm_le_of_norm_form_le (ge_of_tendsto' he hek) fun f w =>
    le_of_tendsto_of_tendsto' (tendsto_pairing hY f w) ((he.mul (tendsto_formLen hΦ f)).mul (tendsto_formLen hΦ w))
      fun k => norm_form_le_of_relNorm_le (hek k) (h k) f w

/-- Splitting a bound `A + B + r ≤ ε` with `A, B` real. -/
lemma split_le_ofReal {A B ε : ℝ} {r : ℝ≥0∞} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h : ENNReal.ofReal A + ENNReal.ofReal B + r ≤ ENNReal.ofReal ε) : A + B ≤ ε ∧ r ≤ ENNReal.ofReal (ε - A - B) := by
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self h)
  rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff hε] at h
  have h0 := ENNReal.toReal_nonneg (a := r)
  refine ⟨by linarith, ?_⟩
  rw [← ENNReal.ofReal_toReal hr]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma le_ofReal_of_split {A B ε : ℝ} {r : ℝ≥0∞} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A + B ≤ ε)
    (hr : r ≤ ENNReal.ofReal (ε - A - B)) : ENNReal.ofReal A + ENNReal.ofReal B + r ≤ ENNReal.ofReal ε := by
  calc ENNReal.ofReal A + ENNReal.ofReal B + r ≤ ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal (ε - A - B) := by
        gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) (by linarith)]
        congr 1
        ring

section Inverse

open scoped Matrix.Norms.L2Operator

lemma matOpNorm_nonneg (A : Matrix σ σ ℂ) : 0 ≤ matOpNorm A := by
  rw [matOpNorm_eq_norm]
  exact norm_nonneg _

/-- The matrix inverse converges where the limit is invertible. -/
lemma tendsto_inv_of_isUnit {Ak : ℕ → Matrix σ σ ℂ} {A : Matrix σ σ ℂ} (hA : Tendsto Ak atTop (𝓝 A)) (hu : IsUnit A) :
    Tendsto (fun k => (Ak k)⁻¹) atTop (𝓝 A⁻¹) := by
  obtain ⟨u, rfl⟩ := hu
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (NormedRing.inverse_continuousAt u).tendsto.comp hA

end Inverse

/-- The energy form converges with the time where its inverse exists. -/
lemma tendsto_energyForm (S : Matrix σ σ ℝ) (a : ℝ) {τk : ℕ → ℝ} {τ : ℝ} (hτ : Tendsto τk atTop (𝓝 τ))
    (hu : IsUnit (1 - cplx S + (((a + τ : ℝ)) : ℂ) • (1 : Matrix σ σ ℂ))) :
    Tendsto (fun k => energyForm S (τk k) a) atTop (𝓝 (energyForm S τ a)) := by
  have h1 : Tendsto (fun k => 1 - cplx S + (((a + τk k : ℝ)) : ℂ) • (1 : Matrix σ σ ℂ)) atTop
      (𝓝 (1 - cplx S + (((a + τ : ℝ)) : ℂ) • (1 : Matrix σ σ ℂ))) :=
    tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add hτ) |>.smul_const _)
  exact tendsto_const_nhds.mul (tendsto_inv_of_isUnit h1 hu)

/-- The transform `T_τ` converges with the time and the trace gap where `Δ + τ v_* ≠ 0`. -/
lemma tendsto_transformT (𝒬 : Matrix σ σ ℂ) (Δ vStar : ℂ) {τk : ℕ → ℝ} {τ : ℝ} {vk : ℕ → σ → ℂ} {v : σ → ℂ}
    (hτ : Tendsto τk atTop (𝓝 τ)) (hv : Tendsto vk atTop (𝓝 v)) (hden : Δ + (τ : ℂ) * vStar ≠ 0) :
    Tendsto (fun k => transformT 𝒬 (τk k) Δ vStar (vk k)) atTop (𝓝 (transformT 𝒬 τ Δ vStar v)) := by
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) atTop (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hd : Continuous fun u : σ → ℂ => (Matrix.diagonal (fun x => u x - vStar) * 𝒬 : Matrix σ σ ℂ) :=
    (Continuous.matrix_diagonal (continuous_pi fun x => (continuous_apply x).sub continuous_const)).matrix_mul
      continuous_const
  unfold transformT
  exact tendsto_const_nhds.add ((hτc.div (tendsto_const_nhds.add (hτc.mul tendsto_const_nhds)) hden).smul
    ((hd.tendsto v).comp hv))

lemma tendsto_centredC (S : Matrix σ σ ℝ) {τk : ℕ → ℝ} {τ : ℝ} {Xk Tk : ℕ → Matrix σ σ ℂ} {X T : Matrix σ σ ℂ}
    (hτ : Tendsto τk atTop (𝓝 τ)) (hX : Tendsto Xk atTop (𝓝 X)) (hT : Tendsto Tk atTop (𝓝 T)) :
    Tendsto (fun k => centredC S (τk k) (Xk k) (Tk k)) atTop (𝓝 (centredC S τ X T)) := by
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) atTop (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hS : Tendsto (fun k => transformS S (Tk k)) atTop (𝓝 (transformS S T)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hT.sub tendsto_const_nhds))
  unfold centredC
  exact (((continuous_id.matrix_transpose.tendsto _).comp hS).mul
    (tendsto_const_nhds.sub (hτc.smul (hX.mul tendsto_const_nhds)))).mul hT

/-- **The opposite-sign distance bound is closed**: along converging times and data, where the transform's denominator does
not vanish and the energy form's inverse exists at the limit. -/
theorem distOpp_le_of_tendsto (S : Matrix σ σ ℝ) (𝒬 : Matrix σ σ ℂ) (Δ vStar : ℂ) {τk : ℕ → ℝ} {τ : ℝ}
    {vk v'k : ℕ → σ → ℂ} {v v' : σ → ℂ} {Xk X'k : ℕ → Matrix σ σ ℂ} {X X' : Matrix σ σ ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hτ : Tendsto τk atTop (𝓝 τ)) (hv : Tendsto vk atTop (𝓝 v)) (hv' : Tendsto v'k atTop (𝓝 v'))
    (hX : Tendsto Xk atTop (𝓝 X)) (hX' : Tendsto X'k atTop (𝓝 X')) (hden : Δ + (τ : ℂ) * vStar ≠ 0)
    (hu : IsUnit (1 - cplx S + (((‖Δ‖ + τ : ℝ)) : ℂ) • (1 : Matrix σ σ ℂ))) (hτ0 : ∀ k, 0 ≤ τk k)
    (h : ∀ k, distOpp S 𝒬 (τk k) Δ vStar (vk k) (Xk k) (v'k k) (X'k k) ≤ ENNReal.ofReal ε) :
    distOpp S 𝒬 τ Δ vStar v X v' X' ≤ ENNReal.ofReal ε := by
  unfold distOpp at h ⊢
  have hA0 : ∀ k, 0 ≤ matOpNorm (Matrix.diagonal (fun x => vk k x - v'k k x) * 𝒬) := fun k => matOpNorm_nonneg _
  have hB0 : ∀ k, 0 ≤ (τk k + ‖Δ‖) * matOpNorm (Xk k - X'k k) := fun k =>
    mul_nonneg (add_nonneg (hτ0 k) (norm_nonneg _)) (matOpNorm_nonneg _)
  have hsplit := fun k => split_le_ofReal (hA0 k) (hB0 k) hε (h k)
  have hw : Tendsto (fun k => fun x => vk k x - v'k k x) atTop (𝓝 fun x => v x - v' x) :=
    tendsto_pi_nhds.2 fun x => (tendsto_pi_nhds.1 hv x).sub (tendsto_pi_nhds.1 hv' x)
  have hD : Tendsto (fun k => (Matrix.diagonal (fun x => vk k x - v'k k x) * 𝒬 : Matrix σ σ ℂ)) atTop
      (𝓝 (Matrix.diagonal (fun x => v x - v' x) * 𝒬)) :=
    (((Continuous.matrix_diagonal continuous_id).tendsto _).comp hw).mul tendsto_const_nhds
  have hA : Tendsto (fun k => matOpNorm (Matrix.diagonal (fun x => vk k x - v'k k x) * 𝒬)) atTop
      (𝓝 (matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬))) :=
    (continuous_matOpNorm.tendsto _).comp hD
  have hB : Tendsto (fun k => (τk k + ‖Δ‖) * matOpNorm (Xk k - X'k k)) atTop
      (𝓝 ((τ + ‖Δ‖) * matOpNorm (X - X'))) :=
    (hτ.add tendsto_const_nhds).mul ((continuous_matOpNorm.tendsto _).comp (hX.sub hX'))
  have hAB : matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬) + (τ + ‖Δ‖) * matOpNorm (X - X') ≤ ε :=
    le_of_tendsto' (hA.add hB) fun k => (hsplit k).1
  have hY := (tendsto_centredC S hτ hX (tendsto_transformT 𝒬 Δ vStar hτ hv hden)).sub
    (tendsto_centredC S hτ hX' (tendsto_transformT 𝒬 Δ vStar hτ hv' hden))
  have hΦ := tendsto_energyForm S ‖Δ‖ hτ hu
  have hr := relNorm_le_of_tendsto hΦ hY ((tendsto_const_nhds.sub hA).sub hB) (fun k => by linarith [(hsplit k).1])
    fun k => (hsplit k).2
  exact le_ofReal_of_split (matOpNorm_nonneg _) (ge_of_tendsto' hB hB0) hAB hr

end QD.FContinuation
