module

public import QD.Proofs.Propagation.DistOppClosed
public import QD.Proofs.Propagation.RelErr

/-!
# Proposition 11.1: the conditions of the stop at a real parameter are closed

Source: (the common stop at a real parameter: the distance to the reference, the relative error,
the largest cell root mean square, and "loss of a defining inverse"; "(11.8) also keeps the inverse in
(11.3) bounded"). At `η = 0` and `z = E`, a small distance `𝖽 ≤ ε_d` gives `‖T - 1‖ ≤ 1/8` (from
`‖diag(v - v_*)𝒬‖ ≤ ε_d ≤ v_*/8`) and `τ‖X⁺ - K⁺‖ ≤ ε_d ≤ 1/256`, so `T`, `𝒦 + τ` and `1 + τX⁺(1 - S)` are invertible at every
limit (`QD.Lib.ContinuationInverses.transfer_inverse_bounds`), and the relative error passes to limits.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.DistOppLimit

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The conditions of the stop at the real parameter `z` (`Im z = 0`): the distance from the walk, the two inverses and the
relative error. -/
def RealConds (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (εd εr t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℂ → Λ → ℂ) (z : ℂ) : Prop :=
  distFromWalk S 𝒬 t z (conj z) (mscOf z) (mscLowOf z) (g z) (fun x => conj (g z x))
      (twoRes (shiftedResolvent H S t z (g z)) (shiftedResolvent H S t z (g z))ᴴ) ≤ ENNReal.ofReal εd ∧
    IsUnit (realT 𝒬 t z.re (g z)) ∧
    IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H S t z (g z)) (shiftedResolvent H S t z (g z))ᴴ *
      (1 - cplx S))) ∧
    relError S (1 - t) (realT 𝒬 t z.re (g z))
      (twoRes (shiftedResolvent H S t z (g z)) (shiftedResolvent H S t z (g z))ᴴ) ≤ ENNReal.ofReal εr

lemma ofReal_le_of_distOpp_le {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Matrix σ σ ℝ} {𝒬 : Matrix σ σ ℂ} {τ : ℝ}
    {Δ vS : ℂ} {v : σ → ℂ} {X K : Matrix σ σ ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : distOpp S 𝒬 τ Δ vS v X (fun _ => vS) K ≤ ENNReal.ofReal ε) :
    matOpNorm (Matrix.diagonal (fun x => v x - vS) * 𝒬) ≤ ε ∧ (τ + ‖Δ‖) * matOpNorm (X - K) ≤ ε := by
  unfold distOpp at h
  constructor
  · exact (ENNReal.ofReal_le_ofReal_iff hε).1 (le_trans (le_trans le_self_add le_self_add) h)
  · exact (ENNReal.ofReal_le_ofReal_iff hε).1 (le_trans (le_trans le_add_self le_self_add) h)

/-- The values at a real parameter `z = E`: `conj z = z`, `m(z) = m_sc(E + i0)`, `m(z̄)` its conjugate, `Δ = 0`,
`|v_*| ≥ Im m_sc(E + i0)`, and the walk kernel `K⁺_s = (1 - sS)⁻¹`. -/
lemma real_values {z : ℂ} (hz : z.im = 0) (hE : z.re ^ 2 ≤ 4) :
    conj z = z ∧ ((z.re : ℝ) : ℂ) = z ∧ mscOf z = mscBoundary z.re ∧ mscLowOf z = conj (mscBoundary z.re) ∧
      specGap z z = 0 ∧ (mscBoundary z.re).im ≤ ‖vStarPair (mscBoundary z.re) (conj (mscBoundary z.re))‖ ∧
      ∀ (S : Matrix Λ Λ ℝ) (t : ℝ), walkKernel S t (mscBoundary z.re) (conj (mscBoundary z.re)) = walkKernel S t 1 1 := by
  have p : ¬ 0 < z.im := by rw [hz]; exact lt_irrefl 0
  refine ⟨Complex.conj_eq_iff_im.2 hz, Complex.ext rfl (by simp [hz]), ite_eq_right p, ite_eq_right p, by
    simp [specGap], ?_, fun S t => ?_⟩
  · refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    unfold vStarPair
    rw [re_div_two_I, Complex.sub_im, Complex.conj_im, mscBoundary_im]
    have := Real.sqrt_nonneg (4 - z.re ^ 2)
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e : (mscBoundary z.re * conj (mscBoundary z.re))⁻¹ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mscBoundary hE]
      simp
    unfold walkKernel walkLambda
    rw [e, mul_one, inv_one]

/-- **The conditions of the stop at a real parameter pass to limits.** -/
theorem realConds_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ)
    {εd εr : ℝ} (hεd : 0 ≤ εd) (hεd1 : εd ≤ 1 / 256) {z : ℂ} (hz : z.im = 0) (hE : z.re ^ 2 < 4)
    (hεv : 8 * εd ≤ (mscBoundary z.re).im) {tk : ℕ → ℝ} {t : ℝ} (ht : Tendsto tk atTop (𝓝 t)) (ht0 : 0 ≤ t)
    (ht1 : t < 1) {gk : ℕ → ℂ → Λ → ℂ} {g : ℂ → Λ → ℂ} (hg : Tendsto (fun k => gk k z) atTop (𝓝 (g z)))
    {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : Tendsto (fun k => shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) z (gk k z)) atTop
      (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z (g z))))
    (h : ∀ k, RealConds (walkMatrix c Λ) 𝒬 εd εr (tk k) (Hk k) (gk k) z) :
    RealConds (walkMatrix c Λ) 𝒬 εd εr t H g z := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  have hS := norm_cplx_le_one hSB hB
  obtain ⟨hconj, hre, hm, hml, hΔ, hvS, hK1⟩ := real_values (Λ := Λ) hz hE.le
  set S := walkMatrix c Λ
  set G := shiftedResolvent H S t z (g z)
  set X := twoRes G Gᴴ
  set vS := vStarPair (mscBoundary z.re) (conj (mscBoundary z.re))
  set v := traceGap (g z) fun x => conj (g z x)
  -- the distance at the limit
  have hd : distFromWalk S 𝒬 t z (conj z) (mscOf z) (mscLowOf z) (g z) (fun x => conj (g z x)) X ≤
      ENNReal.ofReal εd :=
    distFromWalk_le_of_tendsto hc hdeg 𝒬 hz hz le_rfl ht ht0 ht1.le (fun _ => ⟨rfl, hE, ht1⟩) hg hg hG hG
      fun k => (h k).1
  have hd' := hd
  unfold distFromWalk at hd'
  rw [hconj, hm, hml, hΔ, hK1 S t] at hd'
  obtain ⟨hD, hXK⟩ := ofReal_le_of_distOpp_le hεd hd'
  rw [norm_zero, add_zero] at hXK
  have hτ0 : 0 < 1 - t := by linarith
  have hvpos : 0 < ‖vS‖ := by
    have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 4 - z.re ^ 2)
    rw [mscBoundary_im] at hvS
    linarith
  have hv0 : vS ≠ 0 := norm_pos_iff.1 hvpos
  -- the transform at the limit is near the identity
  have hT : realT 𝒬 t z.re (g z) = transformT 𝒬 (1 - t) 0 vS v := by
    unfold realT pairT
    rw [hre, hΔ]
  have hT1 : ‖realT 𝒬 t z.re (g z) - 1‖ ≤ 1 / 8 := by
    rw [hT, transformT_sub_one 𝒬 hτ0.ne' hv0, norm_smul, norm_inv]
    rw [matOpNorm_eq_norm] at hD
    rw [inv_mul_le_iff₀ hvpos]
    linarith
  have hTu := QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hT1 (by norm_num)
  have hKu := isUnit_refK_add hS hT1 hτ0
  -- the transfer inverse at the limit
  have hXK' : ‖X - walkKernel S t 1 1‖ ≤ εd * (1 - t)⁻¹ := by
    rw [matOpNorm_eq_norm] at hXK
    rw [le_mul_inv_iff₀ hτ0]
    linarith
  have hKn : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹ := by
    have := QD.Lib.ContinuationInverses.norm_walkKernel_le hS ht0 (η := 0) (by linarith) le_rfl
      (m₁ := 1) (m₂ := 1) (by simp) (by simp) one_ne_zero one_ne_zero
    rwa [add_zero] at this
  have hAu := (QD.Lib.ContinuationInverses.transfer_inverse_bounds hS ht0 le_rfl ht1 (by norm_num) hXK' hKn hεd1 hεd).1
  have ec : continuation S ((t : ℝ) - t) X = X := by
    simp [continuation]
  rw [ec] at hAu
  -- the relative error at the limit
  have hτ : Tendsto (fun k => 1 - tk k) atTop (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hTk : Tendsto (fun k => realT 𝒬 (tk k) z.re (gk k z)) atTop (𝓝 (realT 𝒬 t z.re (g z))) := by
    have hvk : Tendsto (fun k => traceGap (gk k z) fun x => conj (gk k z x)) atTop (𝓝 v) := by
      unfold v traceGap
      refine tendsto_pi_nhds.2 fun x => ?_
      refine Tendsto.div_const (Tendsto.sub ((continuous_apply x).tendsto _ |>.comp hg) ?_) _
      exact (Complex.continuous_conj.tendsto _).comp ((continuous_apply x).tendsto _ |>.comp hg)
    have e : ∀ k, realT 𝒬 (tk k) z.re (gk k z) = transformT 𝒬 (1 - tk k) 0 vS
        (traceGap (gk k z) fun x => conj (gk k z x)) := fun k => by
      unfold realT pairT
      rw [hre, hΔ]
    simp only [e, hT]
    refine tendsto_transformT 𝒬 hτ ?_ hvk
    rw [zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hτ0.ne') hv0
  have hXk : Tendsto (fun k => twoRes (shiftedResolvent (Hk k) S (tk k) z (gk k z))
      (shiftedResolvent (Hk k) S (tk k) z (gk k z))ᴴ) atTop (𝓝 (twoRes G Gᴴ)) :=
    ((continuous_twoRes_adj (Λ := Λ) (M := M)).tendsto _).comp hG
  exact ⟨hd, hTu, hAu, relError_le_of_tendsto S hτ hTk hXk hTu hKu hAu fun k => (h k).2.2.2⟩

/-- **The conditions of the stop at a real parameter are closed** (`η = 0`, `|E| < 2`, `s_fin < 1`). -/
lemma limitClosed_real {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {U : List ℂ}
    {η : ℝ} {n : ℕ} {R ε₂ sJ sF : ℝ} (𝒬 : Matrix Λ Λ ℂ) {εd εr : ℝ} (hεd : 0 ≤ εd) (hεd1 : εd ≤ 1 / 256)
    (hU : η = 0 → ∀ z ∈ U, z.im = 0 ∧ z.re ^ 2 < 4 ∧ 8 * εd ≤ (mscBoundary z.re).im) (hsJ : 0 ≤ sJ)
    (hsF1 : η = 0 → sF < 1) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H _ g _ =>
      η = 0 → ∀ z ∈ U, RealConds (walkMatrix c Λ) 𝒬 εd εr t H g z := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ ht _ _ h1 h2 hconv _ _ _ _ _ hQ h0 z hz
  obtain ⟨hzi, hE, hεv⟩ := hU h0 z hz
  exact realConds_of_tendsto hc hdeg 𝒬 hεd hεd1 hzi hE hεv ht (hsJ.trans h1) (h2.trans_lt (hsF1 h0))
    (hconv z hz).1 (hconv z hz).2.2.1 fun k => hQ k h0 z hz

end QD.Propagation
