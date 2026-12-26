module

public import QD.Proofs.M14Exterior.Prescribed
public import QD.Statements.M5.M5Minors
public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Lib.PrincipalMinors
public import QD.Lib.GammaImaginary
public import QD.Lib.MinorTools

/-!
# Lemma 19.6, Step 3 for one candidate region

Fix the region `Ω` and the orbitals `I` of `𝒜`, with disjoint paths from `I` to any `q₂`
orbitals of `Ω`. Outside an event of small probability, `ς(Y), ς(𝒦) ≤ T₀` ((9.2) and Markov's inequality) and, if the
`q₂`-th eigenvalue of `Φ` is at least `λ₀`, then `det (Im Y)_{𝒜𝒜} ≥ λ₀^k ε₀² / T₀²` (the leading frame of `Φ`, chosen from
the exterior; its rows with a large minor; the polynomial `p` of `exists_cols_small`; and `Φ ⪰ λ₀ Υ'Υ'^*`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

open QD.Lib.PrescribedMinor QD.Lib.ExteriorProb QD.Lib.PrincipalMinors

section Constants

variable (h : QD.M5Minors.Stmt) {cg Cg : ℝ} (Cz : ℝ) (hcg : 0 < cg) (hC : cg ≤ Cg) (Δ : ℕ)

/-- The constant of (9.2). -/
noncomputable def momConst : ℝ :=
  (h cg Cg Cz hcg hC Δ).choose

/-- The number of orbitals from which (9.2) holds. -/
noncomputable def momStart : ℕ :=
  (h cg Cg Cz hcg hC Δ).choose_spec.2.choose

lemma momConst_pos : 0 < momConst h Cz hcg hC Δ :=
  (h cg Cg Cz hcg hC Δ).choose_spec.1

end Constants

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- **Step 3 for one region.** -/
theorem candidate (hPoly : QD.M5Polynomial.Stmt) (hMatch : QD.M5MatchingClaim.Stmt) (hCB : QD.CauchyBinet.Stmt)
    (hMin : QD.M5Minors.Stmt) (hE : QD.ExteriorPowerFormula.Stmt) {cg Cg Cz : ℝ} (hcg : 0 < cg) (hC : cg ≤ Cg)
    {Δ : ℕ} (hMp : polyStart hPoly hcg hC Δ ≤ M) (hMm : momStart hMin Cz hcg hC Δ ≤ M) (G : SimpleGraph σ)
    [DecidableRel G.Adj] (hΔ : ∀ x, G.degree x ≤ Δ) (sd : σ × Fin M → σ × Fin M → ℝ)
    (hlaw : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd)) {z : ℂ} (hz : 0 < z.im) (hzn : ‖z‖ ≤ Cz)
    (Ω : Finset σ) (I : Finset (orbitalsOf M Ω)) {q₂ : ℕ} (hq₂ : q₂ ≤ M * Ω.card)
    (hpaths : ∀ J₀ : Finset (orbitalsOf M Ω), J₀.card = q₂ → HasDisjointPaths (orbitalGraph G Ω M) I J₀)
    {T₀ ε₀ lam : ℝ} (hT₀ : 0 < T₀) (hε₀ : 0 < ε₀) (hlam : 0 ≤ lam) :
    ∃ Bad : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ),
      gaussMatLaw sd Bad ≤ ENNReal.ofReal (2 * Real.exp (momConst hMin Cz hcg hC Δ * (M * Ω.card)) / T₀ ^ (1 / 8 : ℝ) +
        (q₂ : ℝ) ^ I.card * (Real.exp (polyConst hPoly hcg hC Δ * (M * Ω.card)) * ε₀ ^ (1 / 4 : ℝ))) ∧
      ∀ H : Matrix (σ × Fin M) (σ × Fin M) ℂ, H.IsHermitian → H ∉ Bad →
        varsigma (compressedResolvent H z (orbitalsOf M Ω)) ≤ T₀ ∧
        varsigma (compressionInverse H z (orbitalsOf M Ω)) ≤ T₀ ∧
        (lam ≤ eigDesc (compressionGamma H z (orbitalsOf M Ω)) q₂ →
          lam ^ I.card * ε₀ ^ 2 / T₀ ^ 2 ≤
            (principalMinor (matImPart (compressedResolvent H z (orbitalsOf M Ω))) I).re) := by
  classical
  set μ := gaussMatLaw sd with hμ
  have hn : Fintype.card (orbitalsOf M Ω) = M * Ω.card := card_orbitalsOf Ω
  have hqO : q₂ ≤ (orbitalsOf M Ω).card := by rwa [← Fintype.card_coe, hn]
  obtain ⟨U, hUm, hUmix, hU⟩ := exists_exterior_frame (orbitalsOf M Ω) hz hqO
  set β := Real.exp (polyConst hPoly hcg hC Δ * (M * Ω.card)) * ε₀ ^ (1 / 4 : ℝ) with hβ
  set p : (I ↪ Fin q₂) → Matrix (σ × Fin M) (σ × Fin M) ℂ → ℂ := fun f H =>
    prescribedPoly (compressionInverse H z (orbitalsOf M Ω)) (compressedResolvent H z (orbitalsOf M Ω)) I ((U H).submatrix id f) with hp
  have hpm : ∀ f, Measurable (p f) := fun f =>
    measurable_prescribedPoly (measurable_compressionInverse (F := fun H => H) measurable_id z (orbitalsOf M Ω))
      (measurable_compressedResolvent (F := fun H => H) measurable_id z (orbitalsOf M Ω)) I
      (QD.Lib.MeasurableFrame.measurable_matrix fun a b => QD.Lib.MeasurableFrame.measurable_entry hUm a (f b))
  set B : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) :=
    {H | T₀ < varsigma (compressedResolvent H z (orbitalsOf M Ω)) ∨ T₀ < varsigma (compressionInverse H z (orbitalsOf M Ω))} with hB
  set Cf : (I ↪ Fin q₂) → Set (Matrix (σ × Fin M) (σ × Fin M) ℂ) := fun f =>
    {H | μ {H' | ‖p f (mixMat (orbitalsOf M Ω) H' H)‖ < ε₀} ≤ ENNReal.ofReal β ∧ ‖p f H‖ < ε₀} with hCf
  refine ⟨B ∪ ⋃ f, Cf f, ?_, fun H hH hBad => ?_⟩
  · have hβ0 : 0 ≤ β := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hε₀.le _)
    have hBle : μ B ≤ ENNReal.ofReal (2 * Real.exp (momConst hMin Cz hcg hC Δ * (M * Ω.card)) / T₀ ^ (1 / 8 : ℝ)) :=
      measure_varsigma_le μ z (orbitalsOf M Ω) hT₀
        ((hMin cg Cg Cz hcg hC Δ).choose_spec.2.choose_spec M hMm σ G hΔ μ hlaw z hz hzn Ω).1
    have hCle : μ (⋃ f, Cf f) ≤ ENNReal.ofReal ((q₂ : ℝ) ^ I.card * β) := by
      refine (measure_iUnion_fintype_le μ Cf).trans ?_
      refine (Finset.sum_le_card_nsmul Finset.univ _ (ENNReal.ofReal β) fun f _ =>
        measure_small_le sd (orbitalsOf M Ω) (hpm f) ε₀ _).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hβ0)
      have h1 : Fintype.card (I ↪ Fin q₂) ≤ q₂ ^ I.card := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
        exact Nat.descFactorial_le_pow _ _
      exact_mod_cast h1
    refine (measure_union_le _ _).trans ((add_le_add hBle hCle).trans_eq ?_)
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (Real.rpow_nonneg hT₀.le _)) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hβ0)]
  rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hBad
  obtain ⟨hHB, hHC⟩ := hBad
  rw [hB, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hHB
  refine ⟨hHB.1, hHB.2, fun hlamq => ?_⟩
  -- the rows, the paths and the columns
  obtain ⟨hUU, hΓU⟩ := hU H hH
  obtain ⟨J₀, hJ₀, e, he⟩ := exists_rows hE (U H) hUU
  rw [hn] at he
  obtain ⟨f, hsmall⟩ := exists_cols_small hPoly hMatch hCB hcg hC hMp G hΔ sd hlaw hz Ω H hH hq₂ I (U H) hUU J₀ e
    he (hpaths J₀ hJ₀)
  have hpf : ε₀ ≤ ‖p f H‖ := by
    by_contra hcon
    refine hHC f ⟨le_trans (le_of_eq (congrArg μ (Set.ext fun H' => ?_))) (hsmall ε₀ hε₀), not_le.1 hcon⟩
    simp only [Set.mem_ofPred_eq, hp, hUmix]
  -- `Φ ⪰ λ₀ Υ'Υ'^*`
  obtain ⟨hΓz, hN, -⟩ := QD.Lib.GammaImaginary.imaginary (orbitalsOf M Ω) hH hz
  set Γ := compressionGamma H z (orbitalsOf M Ω) with hΓd
  have hΓ : Γ.PosSemidef := by
    have h1 : (((z.im : ℝ) : ℂ) • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hz.le)
    simpa using hΓz.add h1
  set U' : Matrix (orbitalsOf M Ω) I ℂ := (U H).submatrix id f with hU'
  set d : I → ℝ := fun i => eigDesc Γ ((f i).1 + 1) with hd
  have hU'U' : U'ᴴ * U' = 1 := by
    have h1 : U'ᴴ * U' = ((U H)ᴴ * U H).submatrix f f := rfl
    rw [h1, hUU, Matrix.submatrix_one _ f.injective]
  have hΓU' : Γ * U' = U' * Matrix.diagonal fun i => (d i : ℂ) := by
    have h1 : Γ * U' = (Γ * U H).submatrix id f := rfl
    rw [h1, hΓU]
    ext a i
    rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
    rfl
  have hqc : q₂ ≤ Fintype.card (orbitalsOf M Ω) := by rw [hn]; exact hq₂
  have hdl : ∀ i, lam ≤ d i := fun i =>
    hlamq.trans (QD.Lib.PosProducts.eigDesc_nonneg_antitone hΓ (Nat.le_add_left 1 _) (f i).2 hqc).2
  have hsub : (Γ - ((lam : ℝ) : ℂ) • (U' * U'ᴴ)).PosSemidef := by
    have h1 := QD.Lib.MinorTools.posSemidef_sub_frame hΓ U' d hU'U' hΓU'
    have h2 : (U' * Matrix.diagonal (fun i => ((d i - lam : ℝ) : ℂ)) * U'ᴴ).PosSemidef :=
      (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.2 (sub_nonneg.2 (hdl i))).mul_mul_conjTranspose_same U'
    have e : Γ - ((lam : ℝ) : ℂ) • (U' * U'ᴴ) = (Γ - U' * Matrix.diagonal (fun i => (d i : ℂ)) * U'ᴴ) +
        U' * Matrix.diagonal (fun i => ((d i - lam : ℝ) : ℂ)) * U'ᴴ := by
      have h3 : (Matrix.diagonal fun i => ((d i - lam : ℝ) : ℂ)) =
          (Matrix.diagonal fun i => (d i : ℂ)) - ((lam : ℝ) : ℂ) • 1 := by
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
        simp only [Complex.ofReal_sub]
      rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      abel
    rw [e]
    exact h1.add h2
  have hlow := minor_lower (K := compressionInverse H z (orbitalsOf M Ω)) hN I U' hlam hsub
  refine le_trans ?_ hlow
  have hς1 : 1 ≤ varsigma (compressionInverse H z (orbitalsOf M Ω)) := QD.Lib.VarsigmaCont.one_le_vs _
  have hlk : 0 ≤ lam ^ I.card := pow_nonneg hlam _
  calc lam ^ I.card * ε₀ ^ 2 / T₀ ^ 2 ≤ lam ^ I.card * ‖p f H‖ ^ 2 / T₀ ^ 2 := by
        gcongr
    _ ≤ lam ^ I.card * ‖p f H‖ ^ 2 / varsigma (compressionInverse H z (orbitalsOf M Ω)) ^ 2 := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) 2)
          (pow_le_pow_left₀ (by linarith) hHB.2 2)
    _ = _ := rfl

end QD.M14Exterior
