module

public import QD.Proofs.M6Relative.RealTime
public import QD.Proofs.M6Relative.RealCont
public import QD.Proofs.M6Relative.GenericRun
public import QD.Lib.ItoTools
public import QD.Lib.Lattice

/-!
# Lemma 10.7 at `η = 0`, Steps 2–4 on one horizon `s'`

"All the preceding estimates hold up to every mesh horizon, with the indicated joint exceptional probability."

`real_horizon`: on `[s₀, s']` (`s' < 1`, `(s' - s₀)(1 - s₀)⁻¹ ≤ 3/4`) along a stopped path where a.s. `RealPt` and `LocHyps` at
both scales hold at every time, the comparison matrices `𝒞_{1-s'}` of the data at `t` and at `s₀`, continued to `s'`, differ in
the relative norm of `ℰ_{1-s',0}` by at most `runBound` with the uncut increments `u√((s' - s₀)a) + d(t - s₀)` (`a = realVar`,
`d = realDrift` at `h_max`) and the cut increments of `real_cuts`, outside an event of probability `3|cells|·2|Λ|e^{-u²/2}`
(`real_boxes` with the cells `rootCell ℓ`, `real_time`, `horizon_run` with `U_j = cellBox ℓ D_j`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

/-- **One horizon at `η = 0`, Steps 2–4.** -/
theorem real_horizon (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hCanc : QD.M2Cancellation.Stmt) (hEnt : QD.M2Entries.Stmt)
    (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) :
    ∃ Ch : ℝ, 0 < Ch ∧ ∀ {K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ}, RealLoc cstar a b' K A p₁ q₁ Cp₁ C₁ →
    RealLoc cstar a b' K A p₂ q₂ Cp₂ C₂ →
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ}, 1 ≤ M → ∀ {E : ℝ}, E ∈ Set.Icc a b' →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ W →
    ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → ∀ (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0),
      s₀ ≤ s' → (s' : ℝ) < 1 → ((s' : ℝ) - s₀) * (1 - (s₀ : ℝ))⁻¹ ≤ 3 / 4 →
    ∀ {C ε K₀ CH Cpos Cpr q hmax : ℝ}, 0 ≤ ε → ε ≤ 1 / 256 → ε ≤ (mscOf ⟨E, 0⟩).im → 1 ≤ K₀ →
      heightLength (1 - s') 0 ≤ hmax →
    ∀ {Wt₁ Wt₂ w₁ w₂ : ℝ}, 2 ≤ Wt₁ → 2 ≤ Wt₂ → (M : ℝ) ≤ Wt₁ ^ K → (M : ℝ) ≤ Wt₂ ^ K → 1 ≤ w₁ → 1 ≤ w₂ →
    ∀ {ℓ D₁ D₂ : ℕ}, 0 < ℓ → D₁ ≤ D₂ →
      Cp₁ * (w₁ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₁) ^ C₁ ≤ D₁ →
      Cp₂ * (w₂ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₂) ^ C₂ ≤ D₂ →
      heightLength (1 - s₀) 0 ≤ (ℓ : ℝ) + 2 * D₁ →
    ∀ {u : ℝ}, 0 < u →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        RealPt cd Λ E t C ε K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
        LocHyps cd Λ Wt₁ K A q₁ w₁ E t s' (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
        LocHyps cd Λ Wt₂ K A q₂ w₂ E t s' (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω)) →
    ∃ E' : Set Ω, P E' ≤ ENNReal.ofReal (3 * (Fintype.card (Cell Λ ℓ) * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ E' → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - s') 0)
          (compData cd Λ (M6.singletonGrid Λ) E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s' -
            compData cd Λ (M6.singletonGrid Λ) E s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) s') ≤
        ENNReal.ofReal (runBound Ch (1 - s') n (Fintype.card (Cell Λ ℓ)) (Fintype.card Λ)
          (((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ((ℓ : ℝ) + 2 * D₁)
          ((ℓ : ℝ) + 2 * D₂) (heightLength (1 - s₀) 0) (((ℓ : ℝ) + 2 * D₂) ^ 3)
          (u * √(((s' : ℝ) - s₀) * realVar (mscOf ⟨E, 0⟩).im K₀ hmax M) +
            realDrift (mscOf ⟨E, 0⟩).im K₀ hmax M * ((t : ℝ) - s₀))
          (u * √(((s' : ℝ) - s₀) * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₁ ^ (-p₁)) ^ 2)) +
            4 * ℓ ^ 3 * (2 * Wt₁ ^ (-p₁)) * ((t : ℝ) - s₀))
          (u * √(((s' : ℝ) - s₀) * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₂ ^ (-p₂)) ^ 2)) +
            4 * ℓ ^ 3 * (2 * Wt₂ ^ (-p₂)) * ((t : ℝ) - s₀))) := by
  obtain ⟨Ch, hCh, hrun⟩ := horizon_run hEnt hFl hMax hcs hcs'
  refine ⟨Ch, hCh, fun {K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂} h₁ h₂ {n Λ} hΛ hn {cd} hcd hdeg {M} hM {E} hE {Ω mΩ P ℱ W} hW σ
    hσ gs s₀ s' hs hs1 hδH {C ε K₀ CH Cpos Cpr q hmax} hε0 hε hεc hK₀ hhm {Wt₁ Wt₂ w₁ w₂} hW₁ hW₂ hM₁ hM₂ hw₁ hw₂
    {ℓ D₁ D₂} hℓ hD hL₁ hL₂ hn₁ {u} hu hpt => ?_⟩
  set S := walkMatrix cd Λ with hS
  set z : ℂ := ⟨E, 0⟩ with hz
  set 𝒬 := cellAverage (M6.singletonGrid Λ) with h𝒬
  have hs₀1 : (s₀ : ℝ) < 1 := lt_of_le_of_lt (NNReal.coe_le_coe.2 hs) hs1
  have hpos₀ : 0 < 1 - (s₀ : ℝ) := by linarith
  have hhmono : ∀ t : ℝ≥0, t ≤ s' → heightLength (1 - t) 0 ≤ hmax := fun t ht => by
    refine le_trans ?_ hhm
    unfold heightLength
    have h1 : (1 - (s' : ℝ) + 0) ≤ 1 - t + 0 := by linarith [NNReal.coe_le_coe.2 ht]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  -- the inputs of `real_boxes`
  have hrt := fun (ω : Ω) (t : ℝ≥0) (h0 : s₀ ≤ t) (h1 : t ≤ s')
      (hp : RealPt cd Λ E t C ε K₀ CH Cpos Cpr q (hermitianBM S W t ω) (gs t ω))
      (l₁ : LocHyps cd Λ Wt₁ K A q₁ w₁ E t s' (hermitianBM S W t ω) (gs t ω))
      (l₂ : LocHyps cd Λ Wt₂ K A q₂ w₂ E t s' (hermitianBM S W t ω) (gs t ω)) =>
    real_time hCanc h₁ h₂ hcs hcs' ha hab hb' hΛ hcd hdeg hM hE s₀.coe_nonneg (NNReal.coe_le_coe.2 h0)
      (NNReal.coe_le_coe.2 h1) hs1 hδH hε0 hε hεc hK₀ (hhmono t h1) hp hW₁ hW₂ hM₁ hM₂ hw₁ hw₂ l₁ l₂ hℓ hD hL₁ hL₂
  have hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM S W t ω) S t z (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG S W z gs t ω) (pathG S W z gs t ω) * cplx S)) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG S W z gs t ω) (pathG S W z gs t ω)ᴴ * cplx S)) ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) (twoRes (pathG S W z gs t ω) (pathG S W z gs t ω)ᴴ) *
        (1 - cplx S))) := by
    filter_upwards [hpt] with ω hω t h0 h1 h2
    obtain ⟨hp, l₁, l₂⟩ := hω t h0 h1 h2
    refine ⟨?_, hp.jac, (hrt ω t h0 h1 hp l₁ l₂).1⟩
    rw [show z.im = 0 from rfl, ite_eq_right (lt_irrefl 0)]
    exact hp.branch
  have hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (∀ ι, HasZeroSums (Matrix.of (compNoiseAt S 𝒬 z s' W gs ι t ω))) ∧
      ∀ r, HasZeroSums (Matrix.of (compRootDriftAt S 𝒬 z s' W gs r t ω)) := by
    filter_upwards [hpt] with ω hω t h0 h1 h2
    obtain ⟨hp, l₁, l₂⟩ := hω t h0 h1 h2
    exact (hrt ω t h0 h1 hp l₁ l₂).2.1
  have hint := compRootDrift_integrable hIto hcs hcs' ha hab hb' hΛ cd hcd hdeg hM 𝒬 z hE le_rfl zero_le_one hW σ hσ gs
    s₀ s' hs hs1.le hgood
  obtain ⟨B, J, hJ, hB, hdec⟩ := real_boxes hIto hCont hFormula hEx hcs hcs' ha hab hb' hΛ cd hcd hdeg hM
    (M6.singletonGrid Λ) z hE le_rfl zero_le_one hW σ hσ gs s₀ s' hs hs1.le (rootCell ℓ) hgood hzero hint
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hint' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ b : Cell Λ ℓ,
      IntervalIntegrable (fun r : ℝ => compBoxDrift S 𝒬 z s' W gs (rootCell ℓ) b r.toNNReal ω) volume s₀ t := by
    filter_upwards [hint] with ω hω t h0 h1 h2 b
    have h3 := IntervalIntegrable.sum (Finset.univ.filter fun r => rootCell ℓ r = b) fun r _ => hω t h0 h1 h2 r
    convert h3 using 1
    funext x
    simp only [compBoxDrift, Finset.sum_apply]
    rfl
  have hτ : 0 < 1 - (s' : ℝ) := by linarith
  have hh₀ : 0 < heightLength (1 - s₀) 0 := Real.rpow_pos_of_pos (by linarith) _
  have hh₀h : heightLength (1 - s₀) 0 ≤ heightLength (1 - (s' : ℝ)) 0 := by
    unfold heightLength
    have h1 : (1 - (s' : ℝ) + 0) ≤ 1 - s₀ + 0 := by linarith [NNReal.coe_le_coe.2 hs]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  have hhmax : 0 < hmax := hh₀.trans_le (hh₀h.trans hhm)
  have hm := (mscOf_facts (z := z) (abs_lt.2 ⟨ha.trans_le hE.1, hE.2.trans_lt hb'⟩) le_rfl zero_le_one).2
  have hK0 : 0 < K₀ := by linarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hW₁p : 0 < Wt₁ ^ (-p₁) := Real.rpow_pos_of_pos (by linarith) _
  have hW₂p : 0 < Wt₂ ^ (-p₂) := Real.rpow_pos_of_pos (by linarith) _
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hr := hrun n Λ hΛ hn cd hcd hdeg (1 - s') 0 (heightLength (1 - s₀) 0) hτ (by linarith [s'.coe_nonneg]) le_rfl
    hh₀ hh₀h (Cell Λ ℓ) (rootCell ℓ) (fun b => cellBox ℓ D₁ b.1) (fun b => cellBox ℓ D₂ b.1) (cellAnchor ℓ)
    ((ℓ : ℝ) + 2 * D₁) ((ℓ : ℝ) + 2 * D₂) ((2 * (D₁ / ℓ + 1) + 1) ^ 3) ((2 * (D₂ / ℓ + 1) + 1) ^ 3)
    (fun b => cellBox_anchor hℓ hD b)
    (fun b => ⟨isBoxWithSidesAtMost_cellBox hℓ D₁ b.1, isBoxWithSidesAtMost_cellBox hℓ D₂ b.1⟩)
    (hasOverlapAtMost_cellBox hℓ D₁) (hasOverlapAtMost_cellBox hℓ D₂) hn₁
    (by have : (D₁ : ℝ) ≤ D₂ := by exact_mod_cast hD
        linarith)
    (((ℓ : ℝ) + 2 * D₂) ^ 3) (fun b => card_sites_cellBox_le hℓ D₂ b.1) M hWc B (compNoiseAt S 𝒬 z s' W gs) J
    (compBoxDrift S 𝒬 z s' W gs (rootCell ℓ)) (compAt S 𝒬 z s' W gs) σ s₀ s' hs hJ hB hdec hint'
    (realVar (mscOf z).im K₀ hmax M) (realDrift (mscOf z).im K₀ hmax M)
    (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₁ ^ (-p₁)) ^ 2) (4 * ℓ ^ 3 * (2 * Wt₁ ^ (-p₁)))
    (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₂ ^ (-p₂)) ^ 2) (4 * ℓ ^ 3 * (2 * Wt₂ ^ (-p₂))) u
    (by unfold realVar; positivity) (by unfold realDrift; positivity) (by positivity) (by positivity) (by positivity) hu
    (by
      filter_upwards [hpt] with ω hω t h0 h1 h2 b
      obtain ⟨hp, l₁, l₂⟩ := hω t h0 h1 h2
      exact (hrt ω t h0 h1 hp l₁ l₂).2.2 b)
  obtain ⟨E', hE', hbd⟩ := hr
  refine ⟨E', hE', ?_⟩
  filter_upwards [hbd, hpt] with ω hω hp hnot t h0 h1 h2
  have k := hω hnot t h0 h1 h2
  have hg : ∀ v : ℝ≥0, s₀ ≤ v → v ≤ s' → v ≤ σ ω → ∀ x, gs v ω x = siteTrace (pathG S W z gs v ω) x :=
    fun v a1 a2 a3 => (hp v a1 a2 a3).1.at'.sol.2
  rw [compAt_eq cd _ E s' W gs t ω (hg t h0 h1 h2),
    compAt_eq cd _ E s' W gs s₀ ω (hg s₀ le_rfl hs ((NNReal.coe_le_coe.2 h0).trans (NNReal.coe_le_coe.2 h2)))] at k
  exact k

end QD.M6Relative
