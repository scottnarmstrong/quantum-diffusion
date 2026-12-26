module

public import QD.Proofs.M3Boxdrift.ItoBox
public import QD.Proofs.M3Boxdrift.Paths
public import QD.Statements.M2.M2Continuation
public import QD.Lib.Lattice
public import QD.Defs.M4.Setting
public import QD.Lib.FContinuationShared

/-!
# The Itô decomposition of `𝖰_f` on the stopped interval

proof of Lemma 7.9. (6.8) (`QD.M2Continuation.Stmt` with `l₁ = false`, `l₂ = true`, `z₁ = z₂ = z`,
`g₁ = g₂ = g`, no input drift, `s_fin = 1`) decomposes `X⁺ = 𝒳(G, G^*)`; its drift is `X S X + X_res`
(`QD.M3Boxdrift.pairDrift_eq`). Itô's formula for `(1 + η - t) B_f(X, X) = 𝖰_f` (`QD.M3Boxdrift.exists_ito_boxPhi`)
gives the martingale coefficients and the drift `driftQ`, which is integrable along the a.s. continuous paths.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Matrix ComplexConjugate

namespace QD.M3Boxdrift

open QD.Lib.PairIncrement (sideRes)

/-- The resolvent `G_t(z)` of the path. -/
@[expose] noncomputable def resPath {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (c : Cond) (z : ℂ)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω)

/-- One side `G_t(z)` (`l = false`) or `G_t(z̄)` with `ḡ` (`l = true`) of the pair along a path. -/
@[expose] noncomputable def pairPath {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (c : Cond) (z : ℂ)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (l : Bool) (t : ℝ≥0) (ω : Ω) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  sideRes (H t ω) (walkMatrix c Λ) t l z (g t ω)

/-- The drift of `X = 𝒳(G₁, G₂)` in (6.8) with all roots and no input drift. -/
@[expose] noncomputable def pairDriftPath {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (c : Cond) (z : ℂ)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (s : ℝ≥0) (ω : Ω) : Matrix Λ Λ ℂ :=
  ∑ r : Root Λ, (twoRes (pairPath c z H g false s ω) (pairPath c z H g true s ω) * cplx (rootMatrix (walkMatrix c Λ) r) *
      twoRes (pairPath c z H g false s ω) (pairPath c z H g true s ω) +
    pairRootDrift (walkMatrix c Λ) s (pairPath c z H g false s ω) (pairPath c z H g true s ω) r) +
  (twoRes (inputDrift (walkMatrix c Λ) s (pairPath c z H g false s ω) 0) (pairPath c z H g true s ω) +
    twoRes (pairPath c z H g false s ω) (inputDrift (walkMatrix c Λ) s (pairPath c z H g true s ω) 0))

lemma sides_eq {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (c : Cond) (z : ℂ)
    {H H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ} {t : ℝ≥0} {ω : Ω}
    (hH : (H t ω).IsHermitian) (e1 : H₀ t ω = H t ω) (e2 : g₁ t ω = g t ω) (e3 : g₂ t ω = g t ω) :
    pairPath c z H₀ g₁ false t ω = resPath c z H g t ω ∧ pairPath c z H₀ g₂ true t ω = (resPath c z H g t ω)ᴴ := by
  simp only [pairPath, resPath, e1, e2, e3, QD.Lib.PairIncrement.sideRes_eq hH]
  simp

/-- The integrand of the Itô formula is the drift `driftQ` at a live time. -/
lemma integrand_eq {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (f : Λ → ℂ) (cc : ℝ) (z : ℂ)
    {H H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ} {s : ℝ≥0} {ω : Ω}
    {p : Set Ω} (hω : ω ∈ p) (hH : (H s ω).IsHermitian) (e1 : H₀ s ω = H s ω) (e2 : g₁ s ω = g s ω)
    (e3 : g₂ s ω = g s ω) :
    (cc - s) * (boxForm f (Matrix.of.symm (twoRes (pairPath c z H₀ g₁ false s ω) (pairPath c z H₀ g₂ true s ω)))
        (Matrix.of.symm (pairDriftPath c z H g s ω)) + boxForm f (Matrix.of.symm (pairDriftPath c z H g s ω))
        (Matrix.of.symm (twoRes (pairPath c z H₀ g₁ false s ω) (pairPath c z H₀ g₂ true s ω)))) -
      boxForm f (Matrix.of.symm (twoRes (pairPath c z H₀ g₁ false s ω) (pairPath c z H₀ g₂ true s ω)))
        (Matrix.of.symm (twoRes (pairPath c z H₀ g₁ false s ω) (pairPath c z H₀ g₂ true s ω))) +
      (cc - s) * ∑ i : CubeDirection Λ M,
        boxForm f (Matrix.of.symm (p.indicator (fun ω' => pairNoise (walkMatrix c Λ) s (pairPath c z H₀ g₁ false s ω')
            (pairPath c z H₀ g₂ true s ω') i) ω))
          (Matrix.of.symm (p.indicator (fun ω' => pairNoise (walkMatrix c Λ) s (pairPath c z H₀ g₁ false s ω')
            (pairPath c z H₀ g₂ true s ω') i) ω)) =
    driftQ (walkMatrix c Λ) f cc s (resPath c z H g s ω) := by
  obtain ⟨k1, k2⟩ := sides_eq c z hH e1 e2 e3
  obtain ⟨o1, o2⟩ := sides_eq (g₁ := g) (g₂ := g) c z hH rfl rfl rfl
  simp only [Set.indicator_of_mem hω, k1, k2]
  rw [pairDriftPath, o1, o2, pairDrift_eq c hc hdeg]
  rfl

/-- The martingale coefficient at a live time. -/
lemma coeff_eq {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (c : Cond) (f : Λ → ℂ) (cc : ℝ) (z : ℂ)
    {H H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ} {s : ℝ≥0} {ω : Ω}
    {p : Set Ω} (hω : ω ∈ p) (hH : (H s ω).IsHermitian) (e1 : H₀ s ω = H s ω) (e2 : g₁ s ω = g s ω)
    (e3 : g₂ s ω = g s ω) (i : CubeDirection Λ M) :
    (cc - s) * (boxForm f (Matrix.of.symm (twoRes (pairPath c z H₀ g₁ false s ω) (pairPath c z H₀ g₂ true s ω)))
        (Matrix.of.symm (p.indicator (fun ω' => pairNoise (walkMatrix c Λ) s (pairPath c z H₀ g₁ false s ω')
            (pairPath c z H₀ g₂ true s ω') i) ω)) +
      boxForm f (Matrix.of.symm (p.indicator (fun ω' => pairNoise (walkMatrix c Λ) s (pairPath c z H₀ g₁ false s ω')
            (pairPath c z H₀ g₂ true s ω') i) ω))
        (Matrix.of.symm (twoRes (pairPath c z H₀ g₁ false s ω) (pairPath c z H₀ g₂ true s ω)))) =
    (cc - s) * (boxForm f (Matrix.of.symm (twoRes (resPath c z H g s ω) (resPath c z H g s ω)ᴴ))
        (Matrix.of.symm (pairNoise (walkMatrix c Λ) s (resPath c z H g s ω) (resPath c z H g s ω)ᴴ i)) +
      boxForm f (Matrix.of.symm (pairNoise (walkMatrix c Λ) s (resPath c z H g s ω) (resPath c z H g s ω)ᴴ i))
        (Matrix.of.symm (twoRes (resPath c z H g s ω) (resPath c z H g s ω)ᴴ))) := by
  obtain ⟨k1, k2⟩ := sides_eq c z hH e1 e2 e3
  simp only [Set.indicator_of_mem hω, k1, k2]

/-- The drift `driftQ` is continuous along a live path. -/
lemma continuousOn_driftPath {Ω : Type} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (f : Λ → ℂ) (cc : ℝ) (z : ℂ) {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hw : ∀ i, Continuous fun t => W i t ω) {sIn T : ℝ≥0}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
    (hHf : ∀ t, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hgc : ContinuousOn (fun t => g t ω) (Set.Icc sIn T))
    (hlive : ∀ t, sIn ≤ t → t ≤ T →
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t z (g t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resPath c z H' g t ω) (resPath c z H' g t ω) *
        cplx (walkMatrix c Λ))) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resPath c z H' g t ω)ᴴ (resPath c z H' g t ω)ᴴ *
        cplx (walkMatrix c Λ)))) :
    ContinuousOn (fun u : ℝ≥0 => driftQ (walkMatrix c Λ) f cc u (resPath c z H' g u ω)) (Set.Icc sIn T) := by
  have hH : ContinuousOn (fun u => H' u ω) (Set.Icc sIn T) := by
    refine ContinuousOn.congr (f := fun u => H' sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice u ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) ?_ fun u hu => hHf u hu.1
    exact (continuous_const.add (continuous_finsetSum _ fun ι _ =>
      (Complex.continuous_ofReal.comp ((hw ι.toLattice).sub continuous_const)).smul continuous_const)).continuousOn
  have hG : ContinuousOn (fun u => resPath c z H' g u ω) (Set.Icc sIn T) :=
    QD.Lib.CoeffContinuity.continuousOn_shiftedResolvent _ z hH hgc NNReal.continuous_coe.continuousOn
      fun u hu => QD.Lib.FContinuationShared.isUnit_of_branch (hlive u hu.1 hu.2).1
  exact continuousOn_driftQ c hc hdeg f cc NNReal.continuous_coe.continuousOn hG
    (fun u hu => (hlive u hu.1 hu.2).2.1) fun u hu => (hlive u hu.1 hu.2).2.2

theorem stoch (hCont : QD.M2Continuation.Stmt) (hIto : QD.ItoFormula.Stmt)
    {a b cstar : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) {E η : ℝ} (hE : E ∈ Set.Icc a b) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (f : Λ → ℂ)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {sIn : ℝ≥0} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hsσ : ∀ ω, sIn ≤ σ ω) (hσ1 : ∀ ω, (σ ω : ℝ) ≤ 1)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
    (hHm : Measurable[ℱ sIn] (H' sIn)) (hHh : ∀ ω, (H' sIn ω).IsHermitian)
    (hHf : ∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hgc : ∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (σ ω)))
    (hlive : ∀ t ω, sIn ≤ t → t ≤ σ ω →
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resPath c ⟨E, η⟩ H' g t ω) (resPath c ⟨E, η⟩ H' g t ω) *
        cplx (walkMatrix c Λ))) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resPath c ⟨E, η⟩ H' g t ω)ᴴ (resPath c ⟨E, η⟩ H' g t ω)ᴴ *
        cplx (walkMatrix c Λ)))) :
    ∃ (κ : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (Mart : ℝ≥0 → Ω → ℝ),
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι t ω => if sIn < t ∧ t ≤ σ ω then κ ι t ω else 0) Mart ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        IntervalIntegrable (fun u : ℝ => driftQ (walkMatrix c Λ) f (1 + η) (u.toNNReal : ℝ)
          (resPath c ⟨E, η⟩ H' g u.toNNReal ω)) volume sIn t ∧
        (1 + η - t) * boxForm f (Matrix.of.symm (twoRes (resPath c ⟨E, η⟩ H' g t ω) (resPath c ⟨E, η⟩ H' g t ω)ᴴ))
            (Matrix.of.symm (twoRes (resPath c ⟨E, η⟩ H' g t ω) (resPath c ⟨E, η⟩ H' g t ω)ᴴ)) =
          (1 + η - sIn) * boxForm f
              (Matrix.of.symm (twoRes (resPath c ⟨E, η⟩ H' g sIn ω) (resPath c ⟨E, η⟩ H' g sIn ω)ᴴ))
              (Matrix.of.symm (twoRes (resPath c ⟨E, η⟩ H' g sIn ω) (resPath c ⟨E, η⟩ H' g sIn ω)ᴴ)) +
            (Mart t ω - Mart sIn ω) +
            timeIntegral (fun u => driftQ (walkMatrix c Λ) f (1 + η) u (resPath c ⟨E, η⟩ H' g u ω)) sIn t ∧
        ∀ ι, κ ι t ω = (1 + η - t) *
          (boxForm f (Matrix.of.symm (twoRes (resPath c ⟨E, η⟩ H' g t ω) (resPath c ⟨E, η⟩ H' g t ω)ᴴ))
              (Matrix.of.symm (pairNoise (walkMatrix c Λ) t (resPath c ⟨E, η⟩ H' g t ω)
                (resPath c ⟨E, η⟩ H' g t ω)ᴴ ι)) +
            boxForm f (Matrix.of.symm (pairNoise (walkMatrix c Λ) t (resPath c ⟨E, η⟩ H' g t ω)
                (resPath c ⟨E, η⟩ H' g t ω)ᴴ ι))
              (Matrix.of.symm (twoRes (resPath c ⟨E, η⟩ H' g t ω) (resPath c ⟨E, η⟩ H' g t ω)ᴴ))) := by
  classical
  have hP : IsProbabilityMeasure P := hW.1
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hsIn1 : sIn ≤ 1 := by
    have := (NNReal.coe_le_coe.2 (hsσ hne.some)).trans (hσ1 hne.some)
    exact_mod_cast this
  have hHherm : ∀ t ω, sIn ≤ t → (H' t ω).IsHermitian := fun t ω ht => by
    rw [hHf t ω ht]
    exact isHermitian_input _ (hHh ω) _
  have key := hCont cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM ⟨E, η⟩ ⟨E, η⟩ false true hE hE hη0 hη1 rfl
    Ω mΩ P ℱ W hW sIn 1 (fun ω => (σ ω : WithTop ℝ≥0)) hsIn1 (by norm_num) hσ H' 0 g g hHm
    (ae_of_all _ hHh) (isStronglyProgressive_const _ _) (fun _ _ => Matrix.isHermitian_zero)
    (ae_of_all _ fun _ _ => by simp) (ae_of_all _ fun ω t h1 _ => by rw [hHf t ω h1]; simp [timeIntegral])
    (ae_of_all _ fun ω t ht zg hzg => ?_)
  · obtain ⟨H₀, g₁₀, g₂₀, hH₀, hg₁₀, hg₂₀, heq, ⟨NX, hNX, hdecX⟩, -⟩ := key
    have hle1 : ∀ t ω, t ≤ σ ω → t ≤ 1 := fun t ω h => by
      have := (NNReal.coe_le_coe.2 h).trans (hσ1 ω)
      exact_mod_cast this
    have hlv : ∀ t ω, sIn ≤ t → t ≤ σ ω → sIn ≤ t ∧ t ≤ 1 ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
      fun t ω h1 h2 => ⟨h1, hle1 t ω h2, WithTop.coe_le_coe.2 h2⟩
    let L : Matrix Λ Λ ℂ →ₗ[ℝ] (Λ → Λ → ℂ) :=
      { toFun := Matrix.of.symm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hN := QD.Lib.Ito.isItoIntegral_linearMap hNX L
    have hX₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (twoRes
        (pairPath c ⟨E, η⟩ H₀ g₁₀ false t ω) (pairPath c ⟨E, η⟩ H₀ g₂₀ true t ω))) := by
      refine QD.Lib.PairIncrement.progressive_of_measurable fun i => ?_
      let := ℱ i
      have hH : QD.Lib.PairIncrement.MeasM fun p : Set.Iic i × Ω => H₀ p.1 p.2 := fun x y =>
        ((QD.Lib.PairIncrement.measurable_of_progressive hH₀ i).eval (a := x)).eval (a := y)
      have h := QD.Lib.PairIncrement.measM_twoRes
        (QD.Lib.PairIncrement.measM_sideRes (walkMatrix c Λ) hH (QD.Lib.PairIncrement.measurable_time i) false
          ⟨E, η⟩ (QD.Lib.PairIncrement.measurable_of_progressive hg₁₀ i))
        (QD.Lib.PairIncrement.measM_sideRes (walkMatrix c Λ) hH (QD.Lib.PairIncrement.measurable_time i) true
          ⟨E, η⟩ (QD.Lib.PairIncrement.measurable_of_progressive hg₂₀ i))
      exact Measurable.of_eval fun x => Measurable.of_eval fun y => h x y
    have hdec : ∀ᵐ ω ∂P, IntervalIntegrable (fun r : ℝ => Matrix.of.symm (pairDriftPath c ⟨E, η⟩ H' g r.toNNReal ω))
        volume sIn (σ ω) ∧ ∀ t, sIn ≤ t → t ≤ σ ω →
        Matrix.of.symm (twoRes (pairPath c ⟨E, η⟩ H₀ g₁₀ false t ω) (pairPath c ⟨E, η⟩ H₀ g₂₀ true t ω)) =
          Matrix.of.symm (twoRes (pairPath c ⟨E, η⟩ H₀ g₁₀ false sIn ω) (pairPath c ⟨E, η⟩ H₀ g₂₀ true sIn ω)) +
          (L (NX t ω) - L (NX sIn ω)) +
          timeIntegral (fun s => Matrix.of.symm (pairDriftPath c ⟨E, η⟩ H' g s ω)) sIn t := by
      filter_upwards [hdecX, heq] with ω hd he
      have hd' : ∀ t, sIn ≤ t ∧ t ≤ 1 ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
          IntervalIntegrable (fun r : ℝ => Matrix.of.symm (pairDriftPath c ⟨E, η⟩ H' g r.toNNReal ω)) volume sIn t ∧
          twoRes (pairPath c ⟨E, η⟩ H' g false t ω) (pairPath c ⟨E, η⟩ H' g true t ω) =
            twoRes (pairPath c ⟨E, η⟩ H' g false sIn ω) (pairPath c ⟨E, η⟩ H' g true sIn ω) +
            (NX t ω - NX sIn ω) +
            Matrix.of (timeIntegral (fun s => Matrix.of.symm (pairDriftPath c ⟨E, η⟩ H' g s ω)) sIn t) := hd
      refine ⟨(hd' (σ ω) (hlv _ _ (hsσ ω) le_rfl)).1, fun t h1 h2 => ?_⟩
      obtain ⟨e1, e2, e3⟩ := he t (hlv t ω h1 h2)
      obtain ⟨f1, f2, f3⟩ := he sIn (hlv sIn ω le_rfl (hsσ ω))
      have h := congrArg Matrix.of.symm (hd' t (hlv t ω h1 h2)).2
      simp only [pairPath] at h ⊢
      rw [e1, e2, e3, f1, f2, f3]
      exact h
    obtain ⟨Mart, hMart, hbox⟩ := exists_ito_boxPhi hIto
      (QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective) (boxForm f) (1 + η) sIn σ hσ hsσ hX₀ hN
      (fun s ω => Matrix.of.symm (pairDriftPath c ⟨E, η⟩ H' g s ω)) hdec
    refine ⟨_, Mart, hMart, ?_⟩
    have hcw : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => W i t ω) := ae_all_iff.2 fun i => (hW.2.1 i).cont
    filter_upwards [hbox, heq, hcw] with ω hb he hw t h1 h2
    have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
    refine ⟨intervalIntegrable_of_continuousOn (continuousOn_driftPath hc' hdeg f (1 + η) ⟨E, η⟩ hw
      (fun t ht => hHf t ω ht) (hgc ω) fun t h1 h2 => hlive t ω h1 h2) h1 h2, ?_, ?_⟩
    · have hlt := hlv t ω h1 h2
      have hls := hlv sIn ω le_rfl (hsσ ω)
      obtain ⟨e1, e2, e3⟩ := he sIn hls
      obtain ⟨k1, k2⟩ := sides_eq c ⟨E, η⟩ (hHherm sIn ω le_rfl) e1 e2 e3
      obtain ⟨e1', e2', e3'⟩ := he t hlt
      obtain ⟨k1', k2'⟩ := sides_eq c ⟨E, η⟩ (hHherm t ω h1) e1' e2' e3'
      have hbt := hb t h1 h2
      rw [k1, k2, k1', k2'] at hbt
      rw [hbt]
      congr 1
      unfold timeIntegral
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hr
      have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
      have hs1 : sIn ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
        exact hr.1
      have hs2 : r.toNNReal ≤ σ ω := by
        refine le_trans ?_ h2
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
        exact hr.2
      obtain ⟨f1, f2, f3⟩ := he _ (hlv _ ω hs1 hs2)
      exact integrand_eq hc' hdeg f (1 + η) ⟨E, η⟩ (hlv _ ω hs1 hs2) (hHherm _ ω hs1) f1 f2 f3
    · obtain ⟨e1, e2, e3⟩ := he t (hlv t ω h1 h2)
      exact coeff_eq c f (1 + η) ⟨E, η⟩ (hlv t ω h1 h2) (hHherm t ω h1) e1 e2 e3
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzg
    subst hzg
    obtain ⟨hbr, hu, -⟩ := hlive t ω ht.1 (WithTop.coe_le_coe.1 ht.2.2)
    refine ⟨?_, hu⟩
    split_ifs with hpos
    · rcases hbr with h | ⟨h0, -⟩
      · exact h
      · exact absurd h0 hpos.ne'
    · rcases hbr with h | ⟨-, h⟩
      · exact absurd h.1 hpos
      · exact h

end QD.M3Boxdrift
