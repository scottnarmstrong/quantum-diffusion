module

public import QD.Lib.PairIncrement
public import QD.Lib.M6Path
public import QD.Lib.ResidualAlgebra
public import QD.Defs.M3.Drift

/-!
# Algebra and integrability for the Itô decomposition of `X = 𝒳(G, G*)` (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "Write the differential of `X_s` as `X_sSX_s ds + dN_s + Y_s ds`". With no input drift, the Itô drift of
the bilinear `𝒳` (`QD.Lib.PairIncrement.pairCLM`) at two resolvents is the drift `M3.pairDriftOn` over all roots
(`drift_pairCLM`), so `Y = M3.residualDrift` with all roots by definition. A process cut off outside the stopped interval
`[s_in, τ]` is integrable from `s_in` (`intervalIntegrable_cut`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal
open QD.Lib.PairIncrement

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Itô drift of `X = 𝒳(A, B)` with all roots and no input drift is `M3.pairDriftOn` over all roots. -/
lemma pairDriftOn_univ (S : Matrix Λ Λ ℝ) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes (resolventDrift S s A + inputDrift S s A 0) B + twoRes A (resolventDrift S s B + inputDrift S s B 0) +
      ∑ ι, twoRes (resolventNoise S s A ι) (resolventNoise S s B ι) = M3.pairDriftOn S s A B Finset.univ := by
  have hD : ∀ C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      resolventDrift S s C = M3.resolventDriftOn S s C Finset.univ := by
    intro C
    rw [QD.Lib.ResidualAlgebra.resolventDriftOn_eq_sum, resolventDrift, Matrix.mul_sum, Matrix.sum_mul]
    rfl
  have hl : ∀ A₁ A₂ C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes (A₁ + A₂) C = twoRes A₁ C + twoRes A₂ C := by
    intro A₁ A₂ C
    simp only [← QD.Lib.ContinuationMap.twoResLin_apply, map_add, LinearMap.add_apply]
  have hr : ∀ A₁ A₂ C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes C (A₁ + A₂) = twoRes C A₁ + twoRes C A₂ := by
    intro A₁ A₂ C
    simp only [← QD.Lib.ContinuationMap.twoResLin_apply, map_add]
  have h0 := QD.Lib.M6Path.inputDrift_zero_right S s A B
  rw [hl, hr, M3.pairDriftOn, ← hD, ← hD, Finset.sum_fiberwise]
  calc twoRes (resolventDrift S s A) B + twoRes (inputDrift S s A 0) B +
        (twoRes A (resolventDrift S s B) + twoRes A (inputDrift S s B 0)) +
        ∑ ι, twoRes (resolventNoise S s A ι) (resolventNoise S s B ι)
      = twoRes (resolventDrift S s A) B + twoRes A (resolventDrift S s B) +
          ∑ ι, twoRes (resolventNoise S s A ι) (resolventNoise S s B ι) +
          (twoRes (inputDrift S s A 0) B + twoRes A (inputDrift S s B 0)) := by abel
    _ = _ := by rw [h0, add_zero]

/-- The drift in Itô's formula for `𝒳` on the entries (`fderiv_bilin_diag`), at two resolvents with no input drift. -/
lemma drift_pairCLM (S : Matrix Λ Λ ℝ) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    pairCLM (Matrix.of.symm A) (Matrix.of.symm (resolventDrift S s B + inputDrift S s B 0)) +
        pairCLM (Matrix.of.symm (resolventDrift S s A + inputDrift S s A 0)) (Matrix.of.symm B) +
        (1 / 2 : ℝ) • ∑ ι, (2 : ℝ) • pairCLM (Matrix.of.symm (resolventNoise S s A ι))
          (Matrix.of.symm (resolventNoise S s B ι)) =
      Matrix.of.symm (M3.pairDriftOn S s A B Finset.univ) := by
  rw [← pairDriftOn_univ, ← Finset.smul_sum, smul_smul]
  norm_num only [one_smul]
  simp only [pairCLM_apply, Equiv.apply_symm_apply]
  funext x y
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.of_symm_apply, Matrix.add_apply, Matrix.sum_apply]
  ring

/-- A process cut off outside the stopped interval `[s_in, τ]` (`τ` bounded) is integrable from `s_in` if it is integrable on
every stopped interval. -/
lemma intervalIntegrable_cut {Ω E : Type*} [NormedAddCommGroup E] (sIn T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (hτT : ∀ ω, τ ω ≤ T) (F : ℝ≥0 → Ω → E) (ω : Ω)
    (h : ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      IntervalIntegrable (fun r : ℝ => F r.toNNReal ω) volume sIn t) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => {ω' | sIn ≤ r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ τ ω'}.indicator
      (F r.toNNReal) ω) volume sIn t := by
  have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
  set ρ : ℝ≥0 := (τ ω).untop hne with hρd
  have hρ : τ ω = (ρ : WithTop ℝ≥0) := (WithTop.coe_untop _ hne).symm
  have hi := intervalIntegrable_live sIn ρ (fun r : ℝ => F r.toNNReal ω)
    (fun hle => h ρ hle (le_of_eq hρ.symm)) t
  refine hi.congr fun r _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hρ, WithTop.coe_le_coe]

/-- The stopped interval is an interval. -/
lemma live_of_mem_uIcc {sIn t : ℝ≥0} {x : WithTop ℝ≥0} (h1 : sIn ≤ t) (h2 : (t : WithTop ℝ≥0) ≤ x) {r : ℝ}
    (hr : r ∈ Set.uIcc (sIn : ℝ) t) :
    (sIn ≤ r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ x) ∧ (r.toNNReal : ℝ) = r := by
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hr
  have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
  exact ⟨⟨NNReal.le_toNNReal_of_coe_le hr.1,
    (WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans h2⟩, Real.coe_toNNReal r hr0⟩

/-- The time integral of a pair is the pair of time integrals. -/
lemma timeIntegral_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (f : ℝ≥0 → E) (g : ℝ≥0 → F) (a b : ℝ≥0) (hf : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume a b)
    (hg : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume a b) :
    timeIntegral (fun s => (f s, g s)) a b = (timeIntegral f a b, timeIntegral g a b) := by
  have hp : IntervalIntegrable (fun r : ℝ => (f r.toNNReal, g r.toNNReal)) volume a b :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  refine Prod.ext ?_ ?_
  · exact ((ContinuousLinearMap.fst ℝ E F).intervalIntegral_comp_comm hp).symm
  · exact ((ContinuousLinearMap.snd ℝ E F).intervalIntegral_comp_comm hp).symm

end QD.M8Tail
