module

public import QD.Proofs.M3Cutoff.Path
public import QD.Lib.CoeffContinuity
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Statements.Exist.ExistResidualDrift

/-!
# Lemma 7.13: the damped moment on one path of the stopped interval

On one path, the equation of `QD.M3.IsDampedMoment` (times in `ℝ≥0`, entrywise time integrals) is the equation of
`QD.M3Cutoff.path_bound` on `[s_in, σ]` (real times, `b = 101 h²`, `R = h^{-202} X_res^{[200eᵢ]}`), once the residual drift is
continuous on the stopped interval (`continuousOn_residual`: by `ExistResidualDrift` it is the sum of the root drifts, polynomials in
`G`, `G^*` and the inverses of their solves, `QD.Lib.CoeffContinuity`). Hence `‖Yᵢ‖ ≤ 2 sup ‖Mart‖ + ∫_{s_in}^{σ} ‖R‖` there
(`live_bound`).
-/

public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M3Cutoff

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The residual drift is continuous along a path** on which the input and the trace field are continuous and the shifted
argument and the solves at `G`, `G^*` are invertible. -/
lemma continuousOn_residual (hResD : QD.ExistResidualDrift.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) (z : ℂ)
    {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ} {A : Set ℝ≥0} (hH : ContinuousOn H A)
    (hg : ContinuousOn g A) (hu : ∀ t ∈ A, IsUnit (shiftedArg (H t) (walkMatrix c Λ) t z (g t)))
    (hsolve : ∀ t ∈ A, ∀ G' ∈ ({shiftedResolvent (H t) (walkMatrix c Λ) t z (g t),
      (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G' G' * cplx (walkMatrix c Λ)))) :
    ContinuousOn (fun t : ℝ≥0 => M3.residualDrift (walkMatrix c Λ) t (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))
      (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))ᴴ Finset.univ) A := by
  have hs : ContinuousOn (fun t : ℝ≥0 => (t : ℝ)) A := NNReal.continuous_coe.continuousOn
  have hG := QD.Lib.CoeffContinuity.continuousOn_shiftedResolvent (walkMatrix c Λ) z hH hg hs hu
  have hG' := QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG
  have e : ∀ t : ℝ≥0, M3.residualDrift (walkMatrix c Λ) t (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))
      (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))ᴴ Finset.univ =
      ∑ r ∈ Finset.univ, pairRootDrift (walkMatrix c Λ) t (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))
        (shiftedResolvent (H t) (walkMatrix c Λ) t z (g t))ᴴ r := fun t =>
    (hResD cstar hc0 hc1 n Λ hΛ c hc hdeg M hM t _ _).1 Finset.univ
  simp only [e]
  exact continuousOn_finsetSum _ fun r _ => QD.Lib.CoeffContinuity.continuousOn_pairRootDrift hs hG hG'
    (fun t ht => hsolve t ht _ (Set.mem_insert _ _)) (fun t ht => hsolve t ht _ (Set.mem_insert_of_mem _ rfl)) r

lemma mapsTo_toNNReal (sIn σω : ℝ≥0) : MapsTo Real.toNNReal (Icc (sIn : ℝ) σω) (Icc sIn σω) := fun _ hv =>
  ⟨(Real.le_toNNReal_iff_coe_le (sIn.2.trans hv.1)).2 hv.1, Real.toNNReal_le_iff_le_coe.2 hv.2⟩

lemma continuousOn_height {η : ℝ} {sIn σω : ℝ≥0} (hpos : ∀ t ∈ Icc sIn σω, 0 < 1 - (t : ℝ) + η) :
    ContinuousOn (fun t : ℝ≥0 => heightLength (1 - (t : ℝ)) η) (Icc sIn σω) := fun t ht =>
  ((QD.Lib.BranchRegularity.continuousAt_heightLength (hpos t ht)).comp
    NNReal.continuous_coe.continuousAt).continuousWithinAt

/-- The displaced residual drift `h^{-202} X_res^{[200eᵢ]}` is continuous in real time on the stopped interval. -/
lemma continuousOn_fullDrift {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sIn σω : ℝ≥0}
    (hpos : ∀ t ∈ Icc sIn σω, 0 < 1 - (t : ℝ) + η) {G : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hX : ContinuousOn (fun t : ℝ≥0 => M3.residualDrift S t (G t) (G t)ᴴ Finset.univ) (Icc sIn σω)) :
    ContinuousOn (fun v : ℝ => (((heightLength (1 - (v.toNNReal : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
      siteDisplace (Pi.single i 200) (M3.residualDrift S v.toNNReal (G v.toNNReal) (G v.toNNReal)ᴴ Finset.univ))
      (Icc (sIn : ℝ) σω) := by
  have hinv : ContinuousOn (fun t : ℝ≥0 => (heightLength (1 - (t : ℝ)) η ^ 202)⁻¹) (Icc sIn σω) :=
    ((continuousOn_height hpos).pow 202).inv₀ fun t ht =>
      pow_ne_zero _ (QD.Lib.BranchRegularity.heightLength_pos (hpos t ht)).ne'
  have hSD : ContinuousOn (fun t : ℝ≥0 => siteDisplace (Pi.single i 200) (M3.residualDrift S t (G t) (G t)ᴴ Finset.univ))
      (Icc sIn σω) :=
    QD.Lib.CoeffContinuity.continuousOn_of_entries fun x y =>
      continuousOn_const.mul (QD.Lib.CoeffContinuity.continuousOn_entry hX x y)
  exact ((Complex.continuous_ofReal.comp_continuousOn hinv).smul hSD).comp continuous_real_toNNReal.continuousOn
    (mapsTo_toNNReal sIn σω)

/-- **The damped moment on one path**: on `[s_in, σ]`, `‖Yᵢ‖ ≤ 2m + ∫_{s_in}^{σ} ‖h^{-202} X_res^{[200eᵢ]}‖` when
`‖Mart‖ ≤ m` there. -/
lemma live_bound {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sIn σω : ℝ≥0} (hσ : sIn ≤ σω)
    (hpos : ∀ t ∈ Icc sIn σω, 0 < 1 - (t : ℝ) + η) {G : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hX : ContinuousOn (fun t : ℝ≥0 => M3.residualDrift S t (G t) (G t)ᴴ Finset.univ) (Icc sIn σω))
    {Y Mart : ℝ≥0 → Matrix Λ Λ ℂ} (hMc : ContinuousOn Mart (Icc sIn σω)) (hM0 : Mart sIn = 0)
    (hY : ∀ t, sIn ≤ t → Y t = Mart t + M3.matTimeIntegral (fun u => if u ≤ σω then
        ((-(101 * heightLength (1 - u) η ^ 2) : ℝ) : ℂ) • Y u +
          (((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ) •
            siteDisplace (Pi.single i 200) (M3.residualDrift S u (G u) (G u)ᴴ Finset.univ) else 0) sIn t)
    {m : ℝ} (hm : ∀ t ∈ Icc sIn σω, ‖Mart t‖ ≤ m) :
    ∀ t ∈ Icc sIn σω, ‖Y t‖ ≤ 2 * m + ∫ v in (sIn : ℝ)..(σω : ℝ),
      ‖(((heightLength (1 - (v.toNNReal : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
        siteDisplace (Pi.single i 200) (M3.residualDrift S v.toNNReal (G v.toNNReal) (G v.toNNReal)ᴴ Finset.univ)‖ := by
  intro t ht
  have hs : (sIn : ℝ) ≤ σω := NNReal.coe_le_coe.2 hσ
  have hmaps := mapsTo_toNNReal sIn σω
  have hcoe : ∀ v ∈ Icc (sIn : ℝ) σω, ((v.toNNReal : ℝ)) = v := fun v hv => Real.coe_toNNReal v (sIn.2.trans hv.1)
  have hT := continuous_real_toNNReal.continuousOn (s := Icc (sIn : ℝ) σω)
  have hb : ContinuousOn (fun v : ℝ => 101 * heightLength (1 - (v.toNNReal : ℝ)) η ^ 2) (Icc (sIn : ℝ) σω) :=
    continuousOn_const.mul (((continuousOn_height hpos).comp hT hmaps).pow 2)
  have hpb := path_bound hs hb (fun v _ => by positivity) (hMc.comp hT hmaps) (by simpa using hM0)
    (continuousOn_fullDrift (i := i) hpos hX) (y := fun v => Y v.toNNReal) ?_ (fun v hv => hm _ (hmaps hv)) t
    ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩
  · simpa using hpb
  · intro u hu p q
    simp only [Function.comp_apply]
    rw [hY u.toNNReal (hmaps hu).1, Matrix.add_apply, QD.Lib.Moment.matTimeIntegral_apply, hcoe u hu]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    have hvσ := (hmaps ⟨hv.1, hv.2.trans hu.2⟩).2
    simp only [hvσ, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

/-- **`Δᵢ` on one path**: with `‖Mart‖ ≤ m` on `[s_in, σ]` and the full drift at most `K₂` plus the complementary drift `D_c`,
`Δᵢ ≤ 2m + K₂(σ - s_in) + ∫_{s_in}^{σ} ‖D_c‖`. -/
lemma omega_bound {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sIn σω : ℝ≥0} (hσ : sIn ≤ σω)
    (hpos : ∀ t ∈ Icc sIn σω, 0 < 1 - (t : ℝ) + η) {G : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hX : ContinuousOn (fun t : ℝ≥0 => M3.residualDrift S t (G t) (G t)ᴴ Finset.univ) (Icc sIn σω))
    {Y Mart : ℝ≥0 → Matrix Λ Λ ℂ} (hMc : ContinuousOn Mart (Icc sIn σω)) (hM0 : Mart sIn = 0)
    (hY : ∀ t, sIn ≤ t → Y t = Mart t + M3.matTimeIntegral (fun u => if u ≤ σω then
        ((-(101 * heightLength (1 - u) η ^ 2) : ℝ) : ℂ) • Y u +
          (((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ) •
            siteDisplace (Pi.single i 200) (M3.residualDrift S u (G u) (G u)ᴴ Finset.univ) else 0) sIn t)
    {m : ℝ} (hm : ∀ t ∈ Icc sIn σω, ‖Mart t‖ ≤ m) {K₂ u₂ : ℝ} {Dc : ℝ≥0 → Matrix Λ Λ ℂ}
    (hdrift : ∀ t ∈ Icc sIn σω, ‖(((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) •
      siteDisplace (Pi.single i 200) (M3.residualDrift S t (G t) (G t)ᴴ Finset.univ)‖ ≤ K₂ + matOpNorm (Dc t))
    (hDc : IntervalIntegrable (fun u : ℝ => matOpNorm (Dc u.toNNReal)) volume sIn σω ∧
      timeIntegral (fun t => matOpNorm (Dc t)) sIn σω ≤ u₂) :
    (⨆ t ∈ Icc sIn σω, ENNReal.ofReal (matOpNorm (Y t))) ≤ ENNReal.ofReal (2 * m + K₂ * ((σω : ℝ) - sIn) + u₂) := by
  have hs : (sIn : ℝ) ≤ σω := NNReal.coe_le_coe.2 hσ
  have hL := live_bound hσ hpos hX hMc hM0 hY hm
  have hint : ∫ v in (sIn : ℝ)..(σω : ℝ), ‖(((heightLength (1 - (v.toNNReal : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
      siteDisplace (Pi.single i 200) (M3.residualDrift S v.toNNReal (G v.toNNReal) (G v.toNNReal)ᴴ Finset.univ)‖ ≤
      K₂ * ((σω : ℝ) - sIn) + u₂ := by
    refine (intervalIntegral.integral_mono_on hs ((continuousOn_fullDrift hpos hX).norm.intervalIntegrable_of_Icc hs)
      (intervalIntegrable_const.add hDc.1) fun v hv => hdrift _ (mapsTo_toNNReal sIn σω hv)).trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const hDc.1, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
    exact add_le_add_right hDc.2 _
  refine iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
  exact (hL t ht).trans (by linarith)

end QD.M3Cutoff
