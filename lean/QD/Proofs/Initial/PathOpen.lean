module

public import QD.Lib.M8TailShared
public import QD.Proofs.Initial.PathData
public import QD.Proofs.Initial.PathKer
public import QD.Lib.CellAverage

/-!
# Proposition 10.3: the strict distance and relative-error bounds persist

The distance and the relative error are upper semicontinuous along continuous data (`QD.Initial.upperSemicontinuousOn_relNorm`):
at `η > 0` the distance form is positive definite; at `η = 0` the forms and the compared matrices annihilate the constants
(Ward identity, `QD.Initial.centredC_kill`, `QD.Initial.comparisonC_kill`) and are positive on their complement (walk kernel
on a box). So a strict bound at a point holds near it.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder ENNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

section Open

variable {X : Type*} [TopologicalSpace X] {U : Set X} {sf : X → ℝ} {Hf : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {gf : X → Λ → ℂ}

lemma eventually_of_usc {f : X → ℝ≥0∞} (hf : UpperSemicontinuousOn f U) {x₀ : X} (hU : U ∈ 𝓝 x₀) {r : ℝ≥0∞}
    (hr : f x₀ < r) : ∀ᶠ x in 𝓝 x₀, f x ≤ r := by
  have h := hf x₀ (mem_of_mem_nhds hU) r hr
  rw [nhdsWithin_eq_nhds.2 hU] at h
  exact h.mono fun x hx => hx.le

/-- **Open step, distance.** -/
theorem eventually_distFromWalk {cstar : ℝ} (hc0 : 0 < cstar) (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {z m : ℂ} (hz0 : 0 ≤ z.im) (him : 0 < m.im)
    (hm1 : z.im = 0 → ‖m‖ = 1) {x₀ : X} (hU : U ∈ 𝓝 x₀)
    (hs : ContinuousOn sf U) (hH : ContinuousOn Hf U) (hg : ContinuousOn gf U) (hs01 : ∀ x ∈ U, 0 ≤ sf x ∧ sf x < 1)
    (hu : ∀ x ∈ U, IsUnit (shiftedArg (Hf x) (walkMatrix c Λ) (sf x) z (gf x)))
    (hK : ContinuousOn (fun x => walkKernel (walkMatrix c Λ) (sf x) m (conj m)) U)
    (hW : z.im = 0 → ∀ x ∈ U, WardPair (walkMatrix c Λ) (1 - sf x) 0 (fun a => ((gf x a).im : ℂ))
      (twoRes (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))
        (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))ᴴ))
    {r : ℝ≥0∞}
    (hr : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) (sf x₀) z (conj z) m (conj m) (gf x₀) (fun a => conj (gf x₀ a))
      (twoRes (shiftedResolvent (Hf x₀) (walkMatrix c Λ) (sf x₀) z (gf x₀))
        (shiftedResolvent (Hf x₀) (walkMatrix c Λ) (sf x₀) z (gf x₀))ᴴ) < r) :
    ∀ᶠ x in 𝓝 x₀, distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) (sf x) z (conj z) m (conj m) (gf x)
      (fun a => conj (gf x a)) (twoRes (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))
        (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))ᴴ) ≤ r := by
  set S := walkMatrix c Λ with hSdef
  obtain ⟨B, hSB, hB, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg
  refine eventually_of_usc ?_ hU hr
  simp only [distFromWalk_eq]
  set Xf := fun x => twoRes (shiftedResolvent (Hf x) S (sf x) z (gf x)) (shiftedResolvent (Hf x) S (sf x) z (gf x))ᴴ
    with hXf
  have hXc : ContinuousOn Xf U := fun x hx => tendsto_resolvent (hs x hx) (hH x hx) (hg x hx) (hu x hx)
  have hτc : ContinuousOn (fun x => 1 - sf x) U := continuousOn_const.sub hs
  have hvc : ContinuousOn (fun x => fun a => ((gf x a).im : ℂ)) U := fun x hx => tendsto_im (hg x hx)
  have hden : ∀ x ∈ U, (z.im : ℂ) + ((1 - sf x : ℝ) : ℂ) * (m.im : ℂ) ≠ 0 := by
    intro x hx
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos_of_nonneg_of_pos hz0 (mul_pos (by linarith [(hs01 x hx).2]) him)).ne'
  have hTc : ∀ v : X → Λ → ℂ, ContinuousOn v U → ContinuousOn (fun x => transformT (cellAverage 𝒢) (1 - sf x)
      (z.im : ℂ) (m.im : ℂ) (v x)) U := fun v hv x hx =>
    QD.Lib.DistOppLimit.tendsto_transformT (cellAverage 𝒢) (hτc x hx) (hden x hx) (hv x hx)
  have hCc : ∀ Y T : X → Matrix Λ Λ ℂ, ContinuousOn Y U → ContinuousOn T U →
      ContinuousOn (fun x => centredC S (1 - sf x) (Y x) (T x)) U := fun Y T hY hT x hx =>
    QD.Lib.DistOppLimit.tendsto_centredC S (hτc x hx) (hY x hx) (hT x hx)
  have hnorm : ‖(z.im : ℂ)‖ = z.im := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]
  have hΦc : ContinuousOn (fun x => energyForm S (1 - sf x) ‖(z.im : ℂ)‖) U := by
    intro x hx
    refine QD.Lib.DistOppLimit.tendsto_energyForm hSB hB (hτc x hx) ?_
    rw [hnorm]
    linarith [(hs01 x hx).2]
  have hYc := (hCc _ _ hXc (hTc _ hvc)).sub (hCc _ _ hK (hTc (fun _ _ => (m.im : ℂ)) continuousOn_const))
  have hrel : UpperSemicontinuousOn (fun x => relNorm (energyForm S (1 - sf x) ‖(z.im : ℂ)‖)
      (centredC S (1 - sf x) (Xf x) (transformT (cellAverage 𝒢) (1 - sf x) (z.im : ℂ) (m.im : ℂ)
        (fun a => ((gf x a).im : ℂ))) - centredC S (1 - sf x) (walkKernel S (sf x) m (conj m))
          (transformT (cellAverage 𝒢) (1 - sf x) (z.im : ℂ) (m.im : ℂ) (fun _ => (m.im : ℂ))))) U := by
    rcases hz0.lt_or_eq with hpos | h0
    · refine upperSemicontinuousOn_relNorm hΦc hYc 0 (fun x _ => by simp) fun x hx f hf => ?_
      rw [star_zero, Matrix.vecMulVec_zero, add_zero, hnorm]
      have hτ0 : 0 ≤ 1 - sf x := by linarith [(hs01 x hx).2]
      refine lt_of_lt_of_le (mul_pos (div_pos hpos (by linarith)) ?_) (QD.Lib.energyForm_lower hL hpos hτ0 f)
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.2 ha) 2⟩
    · have hz : z.im = 0 := h0.symm
      have hE : ∀ τ, energyForm S τ ‖(z.im : ℂ)‖ = energyForm S τ 0 := fun τ => by rw [hnorm, hz]
      have hsymm := QD.Lib.M8TailShared.walk_symm (Λ := Λ) c
      have hone := cplx_walk_one (Λ := Λ) c
      have h𝒬 : cellAverage 𝒢 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := QD.Lib.cellAverage_mulVec_one 𝒢
      have hmi : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 him.ne'
      refine upperSemicontinuousOn_relNorm hΦc hYc (fun _ => 1) (fun x hx => ?_) fun x hx f hf => ?_
      · have hτ0 : 0 < 1 - sf x := by linarith [(hs01 x hx).2]
        rw [star_one_fun, hE]
        obtain ⟨k1, k2⟩ := energyForm_zero_kill hsymm hone hL hτ0
        have hT1 := transformT_mulVec_one h𝒬 hτ0.ne' hmi (fun a => ((gf x a).im : ℂ))
        rw [hz, Complex.ofReal_zero]
        obtain ⟨w1, w2⟩ := ward_zero (hW hz x hx)
        obtain ⟨c1, c2⟩ := centredC_kill hsymm hone hT1 w1 w2
        obtain ⟨K1, K2⟩ := walkKernel_one (fun x j => hc0.le.trans (hc x j)) hdeg (hs01 x hx).1 (hs01 x hx).2 (hm1 hz)
        obtain ⟨r1, r2⟩ := centredC_ref_kill hsymm hone hτ0.ne' K1 K2
        rw [transformT_const]
        refine ⟨k1, k2, ?_, ?_⟩
        · rw [Matrix.sub_mulVec, c1, r1, sub_self]
        · rw [Matrix.vecMul_sub, c2, r2, sub_self]
      · have hτ0 : 0 < 1 - sf x := by linarith [(hs01 x hx).2]
        rw [hE]
        exact posDef_add_proj hc0 hΛ hc hdeg (energyForm_zero_pos hL hτ0) f hf
  unfold distOpp
  have h1 : ContinuousOn (fun x => matOpNorm (Matrix.diagonal (fun a => ((gf x a).im : ℂ) - (m.im : ℂ)) *
      cellAverage 𝒢)) U := by
    have hcm : Continuous fun v : Λ → ℂ => matOpNorm (Matrix.diagonal (fun a => v a - (m.im : ℂ)) * cellAverage 𝒢) :=
      QD.Lib.BranchRegularity.continuous_matOpNorm.comp
        (Continuous.matrix_mul (continuous_id.sub continuous_const).matrix_diagonal continuous_const)
    exact hcm.comp_continuousOn hvc
  have h2 : ContinuousOn (fun x => (1 - sf x + ‖(z.im : ℂ)‖) * matOpNorm (Xf x - walkKernel S (sf x) m (conj m))) U :=
    (hτc.add continuousOn_const).mul (QD.Lib.BranchRegularity.continuous_matOpNorm.comp_continuousOn (hXc.sub hK))
  exact ((ENNReal.continuous_ofReal.comp_continuousOn h1).add
    (ENNReal.continuous_ofReal.comp_continuousOn h2)).upperSemicontinuousOn.add hrel

/-- **Open step, relative error** (at a real energy). -/
theorem eventually_relError {cstar : ℝ} (hc0 : 0 < cstar) (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {z m : ℂ} (hz : z.im = 0) (him : 0 < m.im) {x₀ : X}
    (hU : U ∈ 𝓝 x₀)
    (hs : ContinuousOn sf U) (hH : ContinuousOn Hf U) (hg : ContinuousOn gf U) (hs01 : ∀ x ∈ U, 0 ≤ sf x ∧ sf x < 1)
    (hu : ∀ x ∈ U, IsUnit (shiftedArg (Hf x) (walkMatrix c Λ) (sf x) z (gf x)))
    (hW : ∀ x ∈ U, WardPair (walkMatrix c Λ) (1 - sf x) 0 (fun a => ((gf x a).im : ℂ))
      (twoRes (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))
        (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))ᴴ))
    (hgim : ∀ x ∈ U, ∀ a, 0 < (gf x a).im)
    (hN : ∀ x ∈ U, IsUnit (1 + ((1 - sf x : ℝ) : ℂ) • (twoRes (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))
        (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))ᴴ * (1 - cplx (walkMatrix c Λ)))))
    {r : ℝ≥0∞}
    (hr : relError (walkMatrix c Λ) (1 - sf x₀)
      (pairT (cellAverage 𝒢) (sf x₀) z (conj z) m (conj m) (gf x₀) (fun a => conj (gf x₀ a)))
      (twoRes (shiftedResolvent (Hf x₀) (walkMatrix c Λ) (sf x₀) z (gf x₀))
        (shiftedResolvent (Hf x₀) (walkMatrix c Λ) (sf x₀) z (gf x₀))ᴴ) < r) :
    ∀ᶠ x in 𝓝 x₀, relError (walkMatrix c Λ) (1 - sf x)
      (pairT (cellAverage 𝒢) (sf x) z (conj z) m (conj m) (gf x) (fun a => conj (gf x a)))
      (twoRes (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))
        (shiftedResolvent (Hf x) (walkMatrix c Λ) (sf x) z (gf x))ᴴ) ≤ r := by
  set S := walkMatrix c Λ with hSdef
  obtain ⟨B, hSB, hB, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg
  refine eventually_of_usc ?_ hU hr
  have hTe : ∀ (s' : ℝ) (g' : Λ → ℂ), pairT (cellAverage 𝒢) s' z (conj z) m (conj m) g' (fun x => conj (g' x)) =
      transformT (cellAverage 𝒢) (1 - s') 0 ((m.im : ℝ) : ℂ) (fun x => (((g' x).im : ℝ) : ℂ)) := by
    intro s' g'
    rw [pairT_eq, hz, Complex.ofReal_zero]
  simp only [hTe]
  unfold relError
  set Xf := fun x => twoRes (shiftedResolvent (Hf x) S (sf x) z (gf x)) (shiftedResolvent (Hf x) S (sf x) z (gf x))ᴴ
    with hXf
  set Tf := fun x => transformT (cellAverage 𝒢) (1 - sf x) 0 ((m.im : ℝ) : ℂ) (fun a => (((gf x a).im : ℝ) : ℂ))
    with hTf
  have hXc : ContinuousOn Xf U := fun x hx => tendsto_resolvent (hs x hx) (hH x hx) (hg x hx) (hu x hx)
  have hτc : ContinuousOn (fun x => 1 - sf x) U := continuousOn_const.sub hs
  have hTc : ContinuousOn Tf U := by
    intro x hx
    refine QD.Lib.DistOppLimit.tendsto_transformT (cellAverage 𝒢) (hτc x hx) ?_ (tendsto_im (hg x hx))
    rw [zero_add, ← Complex.ofReal_mul, Complex.ofReal_ne_zero]
    exact (mul_pos (by linarith [(hs01 x hx).2]) him).ne'
  have hTu : ∀ x ∈ U, IsUnit (Tf x) := fun x hx =>
    QD.Lib.RealTransformUnit.isUnit_transformT_zero 𝒢 him (hgim x hx) (by linarith [(hs01 x hx).2])
  have hTr : ∀ x, (Tf x)ᴴ = (Tf x)ᵀ := fun x => QD.Lib.InitialShared.conjTranspose_transformT 𝒢 _ m.im fun a => (gf x a).im
  have hUc : ContinuousOn (fun x => refU S (1 - sf x) (Tf x)) U := fun x hx =>
    tendsto_refU (hτc x hx) (hTc x hx) (hTu x hx)
      (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc (refK_posSemidef hL (hTr x)) 0 (by linarith [(hs01 x hx).2])).1
  have hCc : ContinuousOn (fun x => comparisonC (Tf x) (transfer S (1 - sf x) (Xf x))) U := by
    intro x hx
    unfold comparisonC
    exact ((tendsto_transpose (hTc x hx)).mul (tendsto_transfer (hτc x hx) (hXc x hx) (hN x hx))).mul (hTc x hx)
  have hsymm := QD.Lib.M8TailShared.walk_symm (Λ := Λ) c
  have hone := cplx_walk_one (Λ := Λ) c
  have h𝒬 : cellAverage 𝒢 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := QD.Lib.cellAverage_mulVec_one 𝒢
  have hmi : ((m.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 him.ne'
  refine upperSemicontinuousOn_relNorm hUc (hCc.sub hUc) (fun _ => 1) (fun x hx => ?_) fun x hx f hf => ?_
  · have hτ0 : 0 < 1 - sf x := by linarith [(hs01 x hx).2]
    rw [star_one_fun]
    obtain ⟨k1, k2⟩ := refU_kill hsymm hone hL hτ0 (hTu x hx) (hTr x)
    have hT1 := transformT_mulVec_one h𝒬 hτ0.ne' hmi (fun a => (((gf x a).im : ℝ) : ℂ))
    obtain ⟨F1, F2⟩ := transfer_kill hsymm hτ0.ne' (hW x hx) (hN x hx)
    obtain ⟨c1, c2⟩ := comparisonC_kill hT1 F1 F2
    refine ⟨k1, k2, ?_, ?_⟩
    · rw [Matrix.sub_mulVec, c1, k1, sub_self]
    · rw [Matrix.vecMul_sub, c2, k2, sub_self]
  · have hτ0 : 0 < 1 - sf x := by linarith [(hs01 x hx).2]
    exact posDef_add_proj hc0 hΛ hc hdeg (refU_pos hL hτ0 (hTu x hx) (hTr x)) f hf

end Open

end QD.Initial
