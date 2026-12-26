module

public import QD.Proofs.Propagation.DistOppClosed
public import QD.Defs.M7.Continuation

/-!
# Proposition 11.1: the remaining conditions of the common stop are closed

Source: (the common stop: "the largest cell root mean square of `g_s - msc` at a real parameter",
"the change of each block of `G_s` from `s_J` by `J^{-1/4}`", "each displacement error by one", the path norms (11.7)).
Each is an inequality between continuous functions of the time, the input, the trace fields and the resolvents (the walk kernel
`K⁺_s` is continuous in `s`), so it passes to limits.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The path norms (11.7) pass to limits. -/
lemma limitClosed_pathNorm {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF R' : ℝ} :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun _ H _ _ _ => M7.PathNormBound R' H :=
  limitClosed_input fun _ _ hH hk =>
    ⟨le_of_tendsto' ((continuous_matOpNorm.tendsto _).comp hH) fun k => (hk k).1,
      offDiagonalBound_of_tendsto hH fun k => (hk k).2⟩

/-- The block change bound from `s_J` passes to limits. -/
lemma limitClosed_blockChange {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF ε : ℝ} :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H H₀ g g₀ => ∀ z ∈ U,
      M7.BlockChangeBound ε (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
        (shiftedResolvent H (walkMatrix c Λ) t z (g z)) := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ _ _ _ _ _ hconv _ _ _ _ _ hQ z hz x y
  have hG := ((hconv z hz).2.2.1).sub (hconv z hz).2.2.2
  exact le_of_tendsto' (((continuous_matOpNorm.comp (continuous_block x y)).tendsto _).comp hG)
    fun k => hQ k z hz x y

lemma continuous_boxMean (Q : Finset (Fin 3 → ℤ)) : Continuous fun f : Λ → ℝ => boxMean Q f := by
  unfold boxMean
  exact (continuous_finsetSum _ fun x _ => continuous_apply x).div_const _

/-- The cell root mean square of `Im g - Im m` is continuous in `g`. -/
lemma continuous_cellRmsIm (Q : Finset (Fin 3 → ℤ)) (m : ℂ) :
    Continuous fun g : Λ → ℂ => √(boxMean Q (fun x => ‖(g x).im - m.im‖ ^ 2)) := by
  refine Real.continuous_sqrt.comp ((continuous_boxMean Q).comp (continuous_pi fun x => ?_))
  exact ((Complex.continuous_im.comp (continuous_apply x)).sub continuous_const).norm.pow 2

/-- The cell root mean square of `g - m` is continuous in `g`. -/
lemma continuous_rmsDeviation (Q : Finset (Fin 3 → ℤ)) (m : ℂ) :
    Continuous fun g : Λ → ℂ => rmsDeviation Q g m := by
  unfold rmsDeviation
  refine Real.continuous_sqrt.comp ((continuous_boxMean Q).comp (continuous_pi fun x => ?_))
  exact ((continuous_apply x).sub continuous_const).norm.pow 2

/-- The cell conditions at a real parameter pass to limits. -/
lemma limitClosed_cells {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF : ℝ} (𝒢 : Finpartition Λ) (ε : ℝ) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun _ _ _ g _ => ∀ z ∈ U, ∀ Q ∈ 𝒢.parts,
      √(boxMean Q (fun x => ‖(g z x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε ∧
        rmsDeviation Q (g z) (mscBoundary z.re) ≤ ε := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ _ _ _ _ _ hconv _ _ _ _ _ hQ z hz Q hQ'
  exact ⟨le_of_tendsto' (((continuous_cellRmsIm Q _).tendsto _).comp (hconv z hz).1) fun k => (hQ k z hz Q hQ').1,
    le_of_tendsto' (((continuous_rmsDeviation Q _).tendsto _).comp (hconv z hz).1) fun k => (hQ k z hz Q hQ').2⟩

/-- The displacement error is continuous in `(h, X)` for `h > 0` (the reference `K` converging as well). -/
lemma tendsto_displacementError {τk : ℕ → ℝ} {τ η : ℝ} (hτ : Tendsto τk atTop (𝓝 τ)) (hpos : 0 < τ + η) (i : Fin 3)
    {Xk Kk : ℕ → Matrix Λ Λ ℂ} {X K : Matrix Λ Λ ℂ} (hX : Tendsto Xk atTop (𝓝 X)) (hK : Tendsto Kk atTop (𝓝 K)) :
    Tendsto (fun k => displacementError (τk k) η i (Xk k) (Kk k)) atTop (𝓝 (displacementError τ η i X K)) := by
  unfold displacementError
  have hh : Tendsto (fun k => heightLength (τk k) η) atTop (𝓝 (heightLength τ η)) := by
    unfold heightLength
    exact ((hτ.add_const η).rpow_const (Or.inl hpos.ne'))
  have hh0 : 0 < heightLength τ η := by
    unfold heightLength
    exact Real.rpow_pos_of_pos hpos _
  have hhc : Tendsto (fun k => (heightLength (τk k) η : ℂ)) atTop (𝓝 (heightLength τ η : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hh
  have hM : Tendsto (fun k => (Matrix.of fun x y : Λ =>
      ((((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength (τk k) η : ℂ)) ^ Numbers.displacementPower * (Xk k - Kk k) x y)))
      atTop (𝓝 (Matrix.of fun x y : Λ =>
        ((((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength τ η : ℂ)) ^ Numbers.displacementPower * (X - K) x y))) := by
    refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
    simp only [Matrix.of_apply]
    refine ((tendsto_const_nhds.div hhc (Complex.ofReal_ne_zero.2 hh0.ne')).pow _).mul ?_
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hX.sub hK) x)) y
  exact (hh.rpow_const (Or.inl hh0.ne')).mul ((continuous_matOpNorm.tendsto _).comp hM)

/-- **The displacement errors pass to limits** (`|E| ≤ 2` and `s_fin < 1` at `η = 0`). -/
lemma limitClosed_displacement {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {U : List ℂ}
    {η : ℝ} {n : ℕ} {R ε₂ sJ sF b : ℝ} (hη : 0 ≤ η) (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 < 4) (hsJ : 0 ≤ sJ)
    (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H _ g _ => ∀ z ∈ U, ∀ i : Fin 3,
      displacementError (1 - t) η i (twoRes (shiftedResolvent H (walkMatrix c Λ) t z (g z))
          (shiftedResolvent H (walkMatrix c Λ) t z (g z))ᴴ) (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ b := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ ht _ _ h1 h2 hconv _ _ _ _ _ hQ z hz i
  have hK := (continuousAt_walkKernel_opp (Λ := Λ) hc hdeg (hU z hz).1 (hU z hz).1 hη (hsJ.trans h1) (h2.trans hsF)
    fun h0 => ⟨rfl, (hU z hz).2.le, h2.trans_lt (hsF1 h0)⟩).tendsto.comp ht
  have hX := ((continuous_twoRes_adj (Λ := Λ) (M := M)).tendsto _).comp (hconv z hz).2.2.1
  exact le_of_tendsto' (tendsto_displacementError (tendsto_const_nhds.sub ht)
    (by linarith [one_sub_add_pos hη hsF hsF1 h2]) i hX hK) fun k => hQ k z hz i

end QD.Propagation
