module

public import QD.Lib.M8Stretch.ItoMart
public import QD.Statements.Exist.ExistDampedMoment

/-!
# `QD.Lib.M8Stretch`: the Itô inputs of Lemma 7.12 on a stretch

On one stretch `[s_in, s_fin]` with the stop `σ`, with `G_t = G_t(z)` the shifted resolvent of the patched input `H'` on the
branch `g` and `X = 𝒳(G, G^*)`:

* `QD.Lib.M8Stretch.ItoSetup.isPairIncrement`: `X_{t ∧ σ} - X_{s_in}` is `QD.M3.IsPairIncrement` over all roots (the
  hypothesis of Lemma 7.12 named (7.20)), from Lemma 6.1 (`QD.M2Ito.Stmt`), Itô's formula (`QD.ItoFormula.Stmt`)
  and `ItoIntegralExists` (`QD.ItoIntegralExists.Stmt`; clauses (2) and (5) make the stopped integral constant after
  `σ`, proof of Proposition 7.1);
* `QD.Lib.M8Stretch.ItoSetup.exists_dampedMoment`: a solution of (7.47) on `[s_in, σ]` exists
  (`QD.M3.IsDampedMoment`), from `ExistDampedMoment` (`QD.ExistDampedMoment.Stmt`, clause (1)) and Lemma 6.1.

## Hypotheses, as provided by the stop (part (B))

`QD.Lib.M8Stretch.ItoParams Λ M c z`: the constants of Lemma 6.1 (`cstar ∈ (0, 1/12]`, `-2 < a ≤ b < 2`, `Λ` a cube, the
conductances `c` bounded below by `cstar` with degree `≤ 1/2`, `1 ≤ M`, `Re z ∈ [a, b]`, `0 ≤ Im z ≤ 1`), with
`S = walkMatrix c Λ`.

`QD.Lib.M8Stretch.ItoSetup P ℱ W S z sIn sFin σ H' g`, with the fields
* `brownian`: `W` is a Brownian family for `ℱ`; `continuous_W`: its paths are continuous for every `ω`;
* `start_le_fin`, `fin_le_one`: `s_in ≤ s_fin ≤ 1`;
* `stop`: `σ` is an `ℱ`-stopping time; `start_le`, `le_fin`: `s_in ≤ σ ≤ s_fin` for every `ω`;
* `measurable_start`, `hermitian_start`: `H'_{s_in}` is `ℱ_{s_in}`-measurable and Hermitian;
* `input`: `H'_t = H'_{s_in} + ∑_ι (W_ι(t) - W_ι(s_in)) V'_ι` for `t ≥ s_in`, every `ω`;
* `adapted_g`: `g` is adapted; `continuousOn_g`: `t ↦ g_t` is continuous on `[s_in, σ]` for every `ω`;
* `branch`: on `[s_in, σ]`, `g_t` is a stability branch at `(H'_t, S, t, z)` (`QD.M4.IsStabilityBranch`) and
  `1 - (1 - t) 𝒳(G_t, G_t) S` is invertible.

For the damped moment, also the positivity `0 < 1 - u + η` for `u ∈ [s_in, σ]`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

open QD.Lib.PairIncrement QD.Lib.ItoWindow

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

section Good

variable {S : Matrix Λ Λ ℝ} {z : ℂ} {sIn : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {g : ℝ≥0 → Ω → Λ → ℂ} {e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M} {n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M}
  {ω : Ω}

/-- The drift of `X` over all roots is integrable on a live interval of a good path. -/
lemma intervalIntegrable_pairDrift (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) {t : ℝ≥0} (h1 : sIn ≤ t)
    (h2 : t ≤ σ ω) :
    IntervalIntegrable (fun r : ℝ => Matrix.of.symm (M3.pairDriftOn S r.toNNReal
      (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))
      (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))ᴴ Finset.univ)) volume sIn t := by
  obtain ⟨⟨-, -, i1, -, c1, n1⟩, ⟨-, -, i2, -, c2, n2⟩⟩ := hg t h1 h2
  have hs := continuousOn_finsetSum Finset.univ fun ι _ =>
    (pairCLM.continuous.comp_continuousOn (n1 ι)).clm_apply (n2 ι)
  refine (((QD.Lib.ItoTools.intervalIntegrable_clm_apply (pairCLM.continuous.comp_continuousOn c1) i2).add
    (intervalIntegrable_bilin pairCLM i1 c2)).add hs.intervalIntegrable).congr fun r _ => ?_
  rw [pairDrift_eq_clm]
  rfl

/-- The noise of `X` is continuous on `[s_in, σ]` on a good path. -/
lemma continuousOn_pairNoise (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) (hσ : sIn ≤ σ ω)
    (ι : CubeDirection Λ M) :
    ContinuousOn (fun u : ℝ≥0 => Matrix.of.symm (pairNoise S u (shiftedResolvent (H' u ω) S u z (g u ω))
      (shiftedResolvent (H' u ω) S u z (g u ω))ᴴ ι)) (Set.Icc sIn (σ ω)) := by
  obtain ⟨⟨-, -, -, -, c1, n1⟩, ⟨-, -, -, -, c2, n2⟩⟩ := hg (σ ω) hσ le_rfl
  have hF : ContinuousOn (fun r : ℝ =>
      pairCLM (Matrix.of.symm (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))))
        (Matrix.of.symm (resolventNoise S r.toNNReal
          (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) ι)) +
      pairCLM (Matrix.of.symm (resolventNoise S r.toNNReal
          (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) ι))
        (Matrix.of.symm (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)))))
      (Set.uIcc (sIn : ℝ) (σ ω)) :=
    ((pairCLM.continuous.comp_continuousOn c1).clm_apply (n2 ι)).add
      ((pairCLM.continuous.comp_continuousOn (n1 ι)).clm_apply c2)
  refine (hF.comp NNReal.continuous_coe.continuousOn fun u hu =>
    Set.Icc_subset_uIcc ⟨NNReal.coe_le_coe.2 hu.1, NNReal.coe_le_coe.2 hu.2⟩).congr fun u _ => ?_
  simp only [Function.comp_apply, Real.toNNReal_coe]
  exact pairNoise_eq_clm S u _ _ ι

end Good

namespace ItoSetup

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c : Cond} {z : ℂ}
  {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

/-- Both factors `G` and `G^*` of `X`, from Lemma 6.1, on a full-measure set of paths. -/
lemma exists_legsGood (hIto : QD.M2Ito.Stmt) (hpar : ItoParams Λ M c z)
    (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g) :
    ∃ (e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M) (n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M),
      IsStronglyProgressive ℱ e₁ ∧ IsStronglyProgressive ℱ e₂ ∧
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n₁ N₁ ∧
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n₂ N₂ ∧
      ∀ᵐ ω ∂P, LegsGood (walkMatrix c Λ) z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω := by
  obtain ⟨e₁, N₁, n₁, he₁, hN₁, -, hl₁⟩ := h.exists_legs hIto hpar false
  obtain ⟨e₂, N₂, n₂, he₂, hN₂, -, hl₂⟩ := h.exists_legs hIto hpar true
  refine ⟨e₁, N₁, e₂, N₂, n₁, n₂, he₁, he₂, hN₁, hN₂, ?_⟩
  filter_upwards [hl₁, hl₂] with ω h1 h2 t ht1 ht2 using ⟨h1 t ht1 ht2, h2 t ht1 ht2⟩

/-- **The evolution of `X` ((7.20)).** On the stretch, `X_{t ∧ σ} - X_{s_in}` is the increment over all roots of
`X = 𝒳(G, G^*)` (`QD.M3.IsPairIncrement`), from Lemma 6.1, Itô's formula and `ItoIntegralExists`. -/
theorem isPairIncrement (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hEx : QD.ItoIntegralExists.Stmt)
    (hpar : ItoParams Λ M c z) (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g) :
    M3.IsPairIncrement P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) (walkMatrix c Λ) Finset.univ sIn σ
      (fun t ω => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (g t ω))
      (fun t ω => (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (g t ω))ᴴ)
      (fun t ω => twoRes (shiftedResolvent (H' (min t (σ ω)) ω) (walkMatrix c Λ) ((min t (σ ω) : ℝ≥0) : ℝ) z
            (g (min t (σ ω)) ω))
          (shiftedResolvent (H' (min t (σ ω)) ω) (walkMatrix c Λ) ((min t (σ ω) : ℝ≥0) : ℝ) z (g (min t (σ ω)) ω))ᴴ -
        twoRes (shiftedResolvent (H' sIn ω) (walkMatrix c Λ) sIn z (g sIn ω))
          (shiftedResolvent (H' sIn ω) (walkMatrix c Λ) sIn z (g sIn ω))ᴴ) := by
  obtain ⟨e₁, N₁, e₂, N₂, n₁, n₂, he₁, he₂, hN₁, hN₂, hg⟩ := h.exists_legsGood hIto hpar
  obtain ⟨Nφ, hNφ, hdec⟩ := h.exists_pairIto hFormula hEx he₁ he₂ hN₁ hN₂ hg
  refine h.isPairIncrement_of hEx hNφ ?_
  filter_upwards [hg, hdec] with ω hω hd t h1 h2 using ⟨intervalIntegrable_pairDrift hω h1 h2, hd t h1 h2⟩

/-- The noise of (7.47) is square integrable on every `[0, t]` on a good path. -/
lemma intervalIntegrable_dampedNoise {S : Matrix Λ Λ ℝ} {e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M}
    {n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M} {ω : Ω} {η : ℝ} (i : Fin 3)
    (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) (hσ : sIn ≤ σ ω)
    (hpos : ∀ u : ℝ≥0, sIn ≤ u → u ≤ σ ω → 0 < 1 - (u : ℝ) + η) (ι : CubeDirection Λ M) (t : ℝ≥0) (p q : Λ) :
    IntervalIntegrable (fun s : ℝ => ‖(if sIn < s.toNNReal ∧ s.toNNReal ≤ σ ω then
      (((heightLength (1 - s.toNNReal) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200)
        (pairNoise S s.toNNReal (shiftedResolvent (H' s.toNNReal ω) S s.toNNReal z (g s.toNNReal ω))
          (shiftedResolvent (H' s.toNNReal ω) S s.toNNReal z (g s.toNNReal ω))ᴴ ι) else 0) p q‖ ^ 2) volume 0 t := by
  have hh : ContinuousOn (fun u : ℝ≥0 => (((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ)) (Set.Icc sIn (σ ω)) := by
    intro u hu
    have hb := hpos u hu.1 hu.2
    refine (Complex.continuous_ofReal.continuousAt.comp ?_).continuousWithinAt
    refine ContinuousAt.inv₀ (ContinuousAt.pow ?_ 202) (pow_ne_zero _ (Real.rpow_pos_of_pos hb _).ne')
    exact ContinuousAt.rpow_const ((continuous_const.sub NNReal.continuous_coe).add continuous_const).continuousAt
      (Or.inl hb.ne')
  have hN := continuousOn_pairNoise hg hσ ι
  have hpq : ContinuousOn (fun u : ℝ≥0 => (Matrix.of.symm (pairNoise S u (shiftedResolvent (H' u ω) S u z (g u ω))
      (shiftedResolvent (H' u ω) S u z (g u ω))ᴴ ι)) p q) (Set.Icc sIn (σ ω)) :=
    (continuous_apply q).comp_continuousOn ((continuous_apply p).comp_continuousOn hN)
  have hf : ContinuousOn (fun u : ℝ≥0 => ‖(((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ) *
      ((displacementMonomial (Pi.single i 200) (p.1 - q.1) : ℂ) * (Matrix.of.symm (pairNoise S u
        (shiftedResolvent (H' u ω) S u z (g u ω)) (shiftedResolvent (H' u ω) S u z (g u ω))ᴴ ι)) p q)‖ ^ 2)
      (Set.Icc sIn (σ ω)) :=
    ((hh.mul (continuousOn_const.mul hpq)).norm).pow 2
  refine (intervalIntegrable_cut hf t).congr fun s _ => ?_
  by_cases hs : sIn < s.toNNReal ∧ s.toNNReal ≤ σ ω
  · simp only [hs, and_self, ite_true]
    rfl
  · simp only [hs, ite_false]
    simp

/-- **The damped moment (7.47) has a solution** on `[s_in, σ]` (`ExistDampedMoment`, clause (1)), for `X = 𝒳(G, G^*)` on
the stretch, if `0 < 1 - u + η` on `[s_in, σ]`. -/
theorem exists_dampedMoment (hDamped : QD.ExistDampedMoment.Stmt) (hIto : QD.M2Ito.Stmt) (hpar : ItoParams Λ M c z)
    (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g) (η : ℝ) (i : Fin 3)
    (hpos : ∀ ω (u : ℝ≥0), sIn ≤ u → u ≤ σ ω → 0 < 1 - (u : ℝ) + η) :
    ∃ Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsDampedMoment P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
      (walkMatrix c Λ) η i sIn σ (fun t ω => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (g t ω))
      (fun t ω => (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (g t ω))ᴴ) Y := by
  obtain ⟨e₁, N₁, e₂, N₂, n₁, n₂, -, -, -, -, hg⟩ := h.exists_legsGood hIto hpar
  refine (hDamped Λ M Ω mΩ P ℱ W h.brownian (walkMatrix c Λ) η i sIn σ
    (fun t ω => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (g t ω))
    (fun t ω => (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (g t ω))ᴴ) h.start_le hpos
    (fun ι => h.progressive_open (measurable_dampedNoiseAt (walkMatrix c Λ) z η i ι)) ?_).1
  filter_upwards [hg] with ω hω ι t p q
  exact intervalIntegrable_dampedNoise i hω (h.start_le ω) (hpos ω) ι t p q

end ItoSetup

end QD.Lib.M8Stretch
