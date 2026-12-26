module

public import QD.Proofs.Initial.PathUnit
public import QD.Proofs.Initial.PathForms
public import QD.Lib.DistOppLimit
public import QD.Lib.RealTEq
public import QD.Lib.RealTransformUnit
public import QD.Lib.InitialShared

/-!
# Proposition 10.3: the forms of the distance and of the relative error along converging data (§10.2, proof of Proposition
10.3)

The transform at `(z, z̄)` is `T = 1 + τ/(η + τ Im m) diag(Im g - Im m)𝒬`; the distance is lower semicontinuous
(`QD.Lib.DistOppLimit.distOpp_le_of_tendsto`), and at `η = 0` the transfer, the transform and the reference form are
continuous where they are defined (the transfer by `QD.Initial.isUnit_transfer_of_distFromWalk`), so the relative error is
lower semicontinuous too (`QD.Lib.DistOppLimit.relNorm_le_of_tendsto`). This is the closed step for these clauses.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma sub_conj_div' (w : ℂ) : (w - conj w) / (2 * Complex.I) = (w.im : ℂ) := QD.Lib.RealTEq.sub_conj_div w

/-- The transform at `(z, z̄)` in terms of imaginary parts. -/
lemma pairT_eq (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z m : ℂ) (g : Λ → ℂ) :
    pairT 𝒬 s z (conj z) m (conj m) g (fun x => conj (g x)) =
      transformT 𝒬 (1 - s) (z.im : ℂ) (m.im : ℂ) (fun x => ((g x).im : ℂ)) := by
  rw [pairT, specGap, vStarPair, sub_conj_div', sub_conj_div', QD.Lib.RealTEq.traceGap_conj]

/-- The distance from the walk at `(z, z̄)` in terms of imaginary parts. -/
lemma distFromWalk_eq (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z m : ℂ) (g : Λ → ℂ) (X : Matrix Λ Λ ℂ) :
    distFromWalk S 𝒬 s z (conj z) m (conj m) g (fun x => conj (g x)) X =
      distOpp S 𝒬 (1 - s) (z.im : ℂ) (m.im : ℂ) (fun x => ((g x).im : ℂ)) X (fun _ => (m.im : ℂ))
        (walkKernel S s m (conj m)) := by
  rw [distFromWalk, specGap, vStarPair, sub_conj_div', sub_conj_div', QD.Lib.RealTEq.traceGap_conj]

section Tendsto

variable {α : Type*} {l : Filter α} {S : Matrix Λ Λ ℝ}

lemma tendsto_transpose {Ak : α → Matrix Λ Λ ℂ} {A : Matrix Λ Λ ℂ} (h : Tendsto Ak l (𝓝 A)) :
    Tendsto (fun k => (Ak k)ᵀ) l (𝓝 Aᵀ) := by
  have h3 := ((continuous_id.matrix_transpose).tendsto A).comp h
  rw [Function.comp_def] at h3
  exact h3

lemma tendsto_refU {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ)) {Tk : α → Matrix Λ Λ ℂ} {T : Matrix Λ Λ ℂ}
    (hT : Tendsto Tk l (𝓝 T)) (hTu : IsUnit T) (hKu : IsUnit (refK S T + (τ : ℂ) • 1)) :
    Tendsto (fun k => refU S (τk k) (Tk k)) l (𝓝 (refU S τ T)) := by
  have hTi := QD.Lib.DistOppLimit.tendsto_inv_of_isUnit hT hTu
  have hK : Tendsto (fun k => refK S (Tk k)) l (𝓝 (refK S T)) := by
    unfold refK
    exact ((tendsto_transpose hTi).mul tendsto_const_nhds).mul hTi
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hKτ : Tendsto (fun k => refK S (Tk k) + ((τk k : ℝ) : ℂ) • 1) l (𝓝 (refK S T + (τ : ℂ) • 1)) :=
    hK.add (hτc.smul tendsto_const_nhds)
  have hF : Tendsto (fun k => refF (τk k) (refK S (Tk k))) l (𝓝 (refF τ (refK S T))) := by
    unfold refF
    exact hK.mul (QD.Lib.DistOppLimit.tendsto_inv_of_isUnit hKτ hKu)
  unfold refU
  exact ((tendsto_transpose hT).mul hF).mul hT

lemma tendsto_transfer {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ)) {Xk : α → Matrix Λ Λ ℂ} {X : Matrix Λ Λ ℂ}
    (hX : Tendsto Xk l (𝓝 X)) (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    Tendsto (fun k => transfer S (τk k) (Xk k)) l (𝓝 (transfer S τ X)) := by
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hA : Tendsto (fun k => 1 + ((τk k : ℝ) : ℂ) • (Xk k * (1 - cplx S))) l
      (𝓝 (1 + (τ : ℂ) • (X * (1 - cplx S)))) :=
    tendsto_const_nhds.add (hτc.smul (hX.mul tendsto_const_nhds))
  unfold transfer
  exact tendsto_const_nhds.sub ((QD.Lib.DistOppLimit.tendsto_inv_of_isUnit hA hu).mul (hτc.smul hX))

end Tendsto

lemma tendsto_resolvent {α : Type*} {l : Filter α} {S : Matrix Λ Λ ℝ} {z : ℂ} {sk : α → ℝ} {s : ℝ}
    {Hk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gk : α → Λ → ℂ} {g : Λ → ℂ}
    (hs : Tendsto sk l (𝓝 s)) (hH : Tendsto Hk l (𝓝 H)) (hg : Tendsto gk l (𝓝 g))
    (hu : IsUnit (shiftedArg H S s z g)) :
    Tendsto (fun k => twoRes (shiftedResolvent (Hk k) S (sk k) z (gk k)) (shiftedResolvent (Hk k) S (sk k) z (gk k))ᴴ) l
      (𝓝 (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)ᴴ)) := by
  have h3 := ((QD.Lib.BranchRegularity.continuousAt_shiftedResolvent (S := S) (z := z) (q := (H, s, g))
    hu).tendsto).comp (hH.prodMk_nhds (hs.prodMk_nhds hg))
  rw [Function.comp_def] at h3
  have h4 := (QD.Lib.BranchRegularity.continuous_twoRes_adj.tendsto _).comp h3
  rw [Function.comp_def] at h4
  exact h4

lemma tendsto_im {α : Type*} {l : Filter α} {gk : α → Λ → ℂ} {g : Λ → ℂ} (hg : Tendsto gk l (𝓝 g)) :
    Tendsto (fun k => fun x => ((gk k x).im : ℂ)) l (𝓝 fun x => ((g x).im : ℂ)) := by
  have hc : Continuous fun f : Λ → ℂ => fun x => ((f x).im : ℂ) := by fun_prop
  have h3 := (hc.tendsto g).comp hg
  rw [Function.comp_def] at h3
  exact h3

/-- `𝒦 = T⁻ᵗ(1 - S)T⁻¹` is positive semidefinite for a real `T`. -/
lemma refK_posSemidef {S : Matrix Λ Λ ℝ} (hL : (1 - cplx S).PosSemidef) {T : Matrix Λ Λ ℂ} (hreal : Tᴴ = Tᵀ) :
    (refK S T).PosSemidef := by
  have hinvH : (T⁻¹)ᴴ = (T⁻¹)ᵀ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv, hreal]
  rw [refK, ← hinvH]
  exact hL.conjTranspose_mul_mul_same _

/-- **Closed step, distance and relative error**: the distance bound passes to the limit; at `η = 0` so does the relative
error bound, and the transfer is defined at the limit. -/
theorem forms_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {z m : ℂ} (hz0 : 0 ≤ z.im) (him : 0 < m.im) (hm1 : z.im = 0 → ‖m‖ = 1)
    {sk : ℕ → ℝ} {s : ℝ} (hs : Tendsto sk atTop (𝓝 s)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs1' : z.im = 0 → s < 1)
    {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gk : ℕ → Λ → ℂ} {g : Λ → ℂ}
    (hH : Tendsto Hk atTop (𝓝 H)) (hg : Tendsto gk atTop (𝓝 g))
    (hu : IsUnit (shiftedArg H (walkMatrix c Λ) s z g))
    (hK : Tendsto (fun k => walkKernel (walkMatrix c Λ) (sk k) m (conj m)) atTop
      (𝓝 (walkKernel (walkMatrix c Λ) s m (conj m))))
    (hgim : z.im = 0 → ∀ x, 0 < (g x).im) {μ : ℝ} (hμ : μ < 1 / 2)
    (hev : ∀ k,
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) (sk k) z (conj z) m (conj m) (gk k) (fun x => conj (gk k x))
        (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (sk k) z (gk k))
          (shiftedResolvent (Hk k) (walkMatrix c Λ) (sk k) z (gk k))ᴴ) ≤ ENNReal.ofReal μ ∧
      (z.im = 0 → relError (walkMatrix c Λ) (1 - sk k)
        (pairT (cellAverage 𝒢) (sk k) z (conj z) m (conj m) (gk k) (fun x => conj (gk k x)))
        (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (sk k) z (gk k))
          (shiftedResolvent (Hk k) (walkMatrix c Λ) (sk k) z (gk k))ᴴ) ≤ ENNReal.ofReal μ)) :
    distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) s z (conj z) m (conj m) g (fun x => conj (g x))
        (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ) ≤
      ENNReal.ofReal μ ∧
    (z.im = 0 →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g)
        (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
      relError (walkMatrix c Λ) (1 - s)
        (pairT (cellAverage 𝒢) s z (conj z) m (conj m) g (fun x => conj (g x)))
        (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ) ≤
          ENNReal.ofReal μ) := by
  set S := walkMatrix c Λ with hSdef
  obtain ⟨B, hSB, hB, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hX := tendsto_resolvent (z := z) hs hH hg hu
  have hτ : Tendsto (fun k => 1 - sk k) atTop (𝓝 (1 - s)) := tendsto_const_nhds.sub hs
  have hden : (z.im : ℂ) + ((1 - s : ℝ) : ℂ) * (m.im : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    rcases hz0.lt_or_eq with h | h
    · exact (add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith) him.le)).ne'
    · have := hs1' h.symm
      rw [← h]
      exact (add_pos_of_nonneg_of_pos le_rfl (mul_pos (by linarith) him)).ne'
  have hdist : distFromWalk S (cellAverage 𝒢) s z (conj z) m (conj m) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)ᴴ) ≤ ENNReal.ofReal μ := by
    rw [distFromWalk_eq]
    refine QD.Lib.DistOppLimit.distOpp_le_of_tendsto hSB hB (cellAverage 𝒢) hτ (by linarith) hden (tendsto_im hg) hX hK
      fun k => ?_
    have := (hev k).1
    rwa [distFromWalk_eq] at this
  refine ⟨hdist, fun hz => ?_⟩
  have hs1'' := hs1' hz
  have hτ0 : 0 < 1 - s := by linarith
  have hunit := isUnit_transfer_of_distFromWalk hc hdeg hs0 hs1'' (cellAverage 𝒢) hz (hm1 hz) g _ _ hμ hdist
  refine ⟨hunit, ?_⟩
  -- the transform at `Δ = 0`
  have hTe : ∀ (s' : ℝ) (g' : Λ → ℂ), pairT (cellAverage 𝒢) s' z (conj z) m (conj m) g' (fun x => conj (g' x)) =
      transformT (cellAverage 𝒢) (1 - s') 0 ((m.im : ℝ) : ℂ) (fun x => (((g' x).im : ℝ) : ℂ)) := by
    intro s' g'
    rw [pairT_eq, hz, Complex.ofReal_zero]
  have hT : Tendsto (fun k => transformT (cellAverage 𝒢) (1 - sk k) 0 ((m.im : ℝ) : ℂ)
      (fun x => (((gk k x).im : ℝ) : ℂ))) atTop
      (𝓝 (transformT (cellAverage 𝒢) (1 - s) 0 ((m.im : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)))) := by
    refine QD.Lib.DistOppLimit.tendsto_transformT (cellAverage 𝒢) hτ ?_ (tendsto_im hg)
    rw [zero_add, ← Complex.ofReal_mul, Complex.ofReal_ne_zero]
    exact (mul_pos hτ0 him).ne'
  set T := transformT (cellAverage 𝒢) (1 - s) 0 ((m.im : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) with hTdef
  have hTu : IsUnit T := QD.Lib.RealTransformUnit.isUnit_transformT_zero 𝒢 him (hgim hz) hτ0
  have hTr : Tᴴ = Tᵀ := QD.Lib.InitialShared.conjTranspose_transformT 𝒢 (1 - s) m.im fun x => (g x).im
  have hKu : IsUnit (refK S T + ((1 - s : ℝ) : ℂ) • 1) :=
    (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc (refK_posSemidef hL hTr) 0 hτ0).1
  have hU := tendsto_refU hτ hT hTu hKu
  have hC : Tendsto (fun k => comparisonC (transformT (cellAverage 𝒢) (1 - sk k) 0 ((m.im : ℝ) : ℂ)
      (fun x => (((gk k x).im : ℝ) : ℂ))) (transfer S (1 - sk k)
        (twoRes (shiftedResolvent (Hk k) S (sk k) z (gk k)) (shiftedResolvent (Hk k) S (sk k) z (gk k))ᴴ))) atTop
      (𝓝 (comparisonC T (transfer S (1 - s) (twoRes (shiftedResolvent H S s z g)
        (shiftedResolvent H S s z g)ᴴ)))) := by
    unfold comparisonC
    exact ((tendsto_transpose hT).mul (tendsto_transfer hτ hX hunit)).mul hT
  rw [hTe]
  unfold relError
  refine QD.Lib.DistOppLimit.relNorm_le_of_tendsto hU (hC.sub hU) (Eventually.of_forall fun k => ?_)
  have := (hev k).2 hz
  rwa [hTe] at this

end QD.Initial
