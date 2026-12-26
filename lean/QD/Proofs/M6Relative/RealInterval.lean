module

public import QD.Proofs.M6Relative.RealHorizon
public import QD.Proofs.M6Relative.RealStep5
public import QD.Proofs.M6Relative.GenericMesh
public import QD.Proofs.M6Relative.CentredInterval

/-!
# Lemma 10.7 at `η = 0`: one interval, over a mesh of horizons

"We keep `s'` fixed … For a time reached in the interval use the next mesh point as horizon."

* `realData_of_pt`: `RealPt` gives the data `RealData` of Step 5 (`|g| ≤ 2` from `|g - m| ≤ ε`, the Ward pair from
  `WardPairClaim`, `ward_real`).
* `real_interval`: on `[s₀, s₁]` (`s₁ < 1`, `(s₁ - s₀)(1 - s₀)⁻¹ ≤ 3/4`), along a stopped path where a.s. `RealPt` holds at every
  time and `LocHyps` at both scales at every time and horizon, if the bound `runBound` of `real_horizon` is at most `β` for
  all horizons and times, then off an event of probability `|𝒩|·3|cells|·2|Λ|e^{-u²/2}` the difference of `𝒞_{1-t}` of the
  data at `t` and at `s₀` is at most `(1 + C_mn²δ)β + (1 + C_mn²)2C_d(10L + 4)^κδ` at every time `t ≤ σ` of the interval
  (`real_horizon` at each horizon, `mesh_run`, Step 5 = `real_mesh`); its conclusion is `RealIntervalProp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data of Step 5 from the data along the stopped path. -/
lemma realData_of_pt (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {E : ℝ} (hE : |E| < 2) {t C ε K CH Cpos Cpr q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : ε ≤ 1 / 256)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hp : RealPt cd Λ E t C ε K CH Cpos Cpr q H g) :
    RealData cd Λ E ε t H g := by
  have hbx : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have hm := (mscOf_facts (z := ⟨E, 0⟩) hE le_rfl zero_le_one).1
  refine ⟨hp.herm, hp.branch, hp.jac, hp.at'.dist, fun x => ?_, ?_⟩
  · have h1 := hp.at'.close x
    calc ‖g x‖ = ‖(g x - mscOf ⟨E, 0⟩) + mscOf ⟨E, 0⟩‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - mscOf ⟨E, 0⟩‖ + ‖mscOf ⟨E, 0⟩‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  · exact ward_real hward hcs hcs' hbx hcd hdeg ht0 ht1 (by exact_mod_cast hM) hp.herm hp.at'.sol

/-- The conclusion of `real_interval` for the constants `C_h, κ, C_d, C_m`. -/
def RealIntervalProp (cstar a b' Ch κ Cd Cm : ℝ) : Prop :=
    ∀ {K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ}, RealLoc cstar a b' K A p₁ q₁ Cp₁ C₁ →
    RealLoc cstar a b' K A p₂ q₂ Cp₂ C₂ →
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ}, 1 ≤ M → ∀ {E : ℝ}, E ∈ Set.Icc a b' →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ W →
    ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → ∀ (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s₁ : ℝ≥0),
      s₀ < s₁ → (s₁ : ℝ) < 1 → ((s₁ : ℝ) - s₀) * (1 - (s₀ : ℝ))⁻¹ ≤ 3 / 4 →
    ∀ {δ L : ℝ}, 0 < δ → (1 - (s₁ : ℝ))⁻¹ ≤ L → ∀ {𝒩 : Finset ℝ}, IsHorizonMesh δ s₀ s₁ 𝒩 →
    ∀ {C ε K₀ CH Cpos Cpr q hmax : ℝ}, 0 ≤ ε → ε ≤ 1 / 256 → ε ≤ (mscOf ⟨E, 0⟩).im → 1 ≤ K₀ →
      heightLength (1 - s₁) 0 ≤ hmax →
    ∀ {Wt₁ Wt₂ w₁ w₂ : ℝ}, 2 ≤ Wt₁ → 2 ≤ Wt₂ → (M : ℝ) ≤ Wt₁ ^ K → (M : ℝ) ≤ Wt₂ ^ K → 1 ≤ w₁ → 1 ≤ w₂ →
    ∀ {ℓ D₁ D₂ : ℕ}, 0 < ℓ → D₁ ≤ D₂ →
      Cp₁ * (w₁ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₁) ^ C₁ ≤ D₁ →
      Cp₂ * (w₂ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₂) ^ C₂ ≤ D₂ →
      heightLength (1 - s₀) 0 ≤ (ℓ : ℝ) + 2 * D₁ →
    ∀ {u β : ℝ}, 0 < u → 0 ≤ β →
      (∀ s' t : ℝ, (s₀ : ℝ) ≤ t → t ≤ s' → s' ≤ s₁ →
        runBound Ch (1 - s') n (Fintype.card (Cell Λ ℓ)) (Fintype.card Λ)
          (((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ((ℓ : ℝ) + 2 * D₁)
          ((ℓ : ℝ) + 2 * D₂) (heightLength (1 - s₀) 0) (((ℓ : ℝ) + 2 * D₂) ^ 3)
          (u * √((s' - s₀) * realVar (mscOf ⟨E, 0⟩).im K₀ hmax M) +
            realDrift (mscOf ⟨E, 0⟩).im K₀ hmax M * (t - s₀))
          (u * √((s' - s₀) * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₁ ^ (-p₁)) ^ 2)) +
            4 * ℓ ^ 3 * (2 * Wt₁ ^ (-p₁)) * (t - s₀))
          (u * √((s' - s₀) * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₂ ^ (-p₂)) ^ 2)) +
            4 * ℓ ^ 3 * (2 * Wt₂ ^ (-p₂)) * (t - s₀)) ≤ β) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
        RealPt cd Λ E t C ε K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
        ∀ s' : ℝ≥0, t ≤ s' → s' ≤ s₁ →
          LocHyps cd Λ Wt₁ K A q₁ w₁ E t s' (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
          LocHyps cd Λ Wt₂ K A q₂ w₂ E t s' (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω)) →
    ∃ E' : Set Ω, P E' ≤ ENNReal.ofReal (𝒩.card *
        (3 * (Fintype.card (Cell Λ ℓ) * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2)))) ∧
      ∀ᵐ ω ∂P, ω ∉ E' → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - t) 0)
          (compData cd Λ (M6.singletonGrid Λ) E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) t -
            compData cd Λ (M6.singletonGrid Λ) E s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) t) ≤
        ENNReal.ofReal ((1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 4) ^ κ)) * δ)

/-- **One interval at `η = 0`**, over a mesh of horizons. -/
theorem real_interval (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hCanc : QD.M2Cancellation.Stmt) (hEnt : QD.M2Entries.Stmt)
    (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hMesh : QD.M2Mesh.Stmt) (hDer : QD.M2Derivatives.Stmt)
    (hward : QD.WardPairClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) :
    ∃ Ch κ Cd Cm : ℝ, 0 < Ch ∧ 0 < κ ∧ 0 < Cd ∧ 0 < Cm ∧ RealIntervalProp cstar a b' Ch κ Cd Cm := by
  obtain ⟨Ch, hCh, hH⟩ := real_horizon hIto hCont hFormula hEx hCanc hEnt hFl hMax hcs hcs' ha hab hb'
  obtain ⟨κ, Cd, Cm, hκ, hCd, hCm, hmesh⟩ := real_mesh hMesh hDer hCanc hcs hcs' ha hab hb'
  refine ⟨Ch, κ, Cd, Cm, hCh, hκ, hCd, hCm, fun {K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂} h₁ h₂ {n Λ} hΛ hn {cd} hcd hdeg {M}
    hM {E} hE {Ω mΩ P ℱ W} hW σ hσ gs s₀ s₁ hs01 hs1 hlen {δ L} hδ hL {𝒩} h𝒩 {C ε K₀ CH Cpos Cpr q hmax} hε0 hε hεc
    hK₀ hhm {Wt₁ Wt₂ w₁ w₂} hW₁ hW₂ hM₁ hM₂ hw₁ hw₂ {ℓ D₁ D₂} hℓ hD hL₁ hL₂ hn₁ {u β} hu hβ0 hβ hpt => ?_⟩
  have hEabs : |E| < 2 := abs_lt.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hs₀1 : (s₀ : ℝ) < 1 := lt_trans (NNReal.coe_lt_coe.2 hs01) hs1
  -- Steps 2–4 at every horizon
  have hrun : ∀ s' ∈ 𝒩, ∃ E' : Set Ω, P E' ≤ ENNReal.ofReal
      (3 * (Fintype.card (Cell Λ ℓ) * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ E' → ∀ t : ℝ≥0, s₀ ≤ t → (t : ℝ) ≤ s' → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - s') 0)
          (compData cd Λ (M6.singletonGrid Λ) E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s' -
            compData cd Λ (M6.singletonGrid Λ) E s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) s') ≤
          ENNReal.ofReal β := by
    intro x hx
    obtain ⟨hs'0, hs'1⟩ := h𝒩.1 x hx
    obtain ⟨s', rfl⟩ : ∃ s' : ℝ≥0, (s' : ℝ) = x := ⟨x.toNNReal, Real.coe_toNNReal _ (s₀.coe_nonneg.trans hs'0)⟩
    have hs₀s' : s₀ ≤ s' := NNReal.coe_le_coe.1 hs'0
    have hs's₁ : s' ≤ s₁ := NNReal.coe_le_coe.1 hs'1
    have hδH : ((s' : ℝ) - s₀) * (1 - (s₀ : ℝ))⁻¹ ≤ 3 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (by linarith))) hlen
    have hhm' : heightLength (1 - s') 0 ≤ hmax := by
      refine le_trans ?_ hhm
      unfold heightLength
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hpt' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        RealPt cd Λ E t C ε K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
        LocHyps cd Λ Wt₁ K A q₁ w₁ E t s' (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
        LocHyps cd Λ Wt₂ K A q₂ w₂ E t s' (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) := by
      filter_upwards [hpt] with ω hω t h0 h1 h2
      obtain ⟨hp, hl⟩ := hω t h0 (h1.trans hs's₁) h2
      exact ⟨hp, hl s' h1 hs's₁⟩
    obtain ⟨E', hP, hE'⟩ := hH h₁ h₂ hΛ hn hcd hdeg hM hE hW σ hσ gs s₀ s' hs₀s' (lt_of_le_of_lt hs'1 hs1) hδH hε0
      hε hεc hK₀ hhm' hW₁ hW₂ hM₁ hM₂ hw₁ hw₂ hℓ hD hL₁ hL₂ hn₁ hu hpt'
    refine ⟨E', hP, ?_⟩
    filter_upwards [hE'] with ω hω hnot t h0 h1 h2
    exact (hω hnot t h0 (NNReal.coe_le_coe.1 h1) h2).trans
      (ENNReal.ofReal_le_ofReal (hβ s' t (NNReal.coe_le_coe.2 h0) h1 hs'1))
  -- Step 5 from the next horizon
  have hstep : ∀ᵐ ω ∂P, ∀ s : ℝ, (s₀ : ℝ) ≤ s → s ≤ s₁ →
      (∀ t : ℝ≥0, s₀ ≤ t → (t : ℝ) ≤ nextHorizon 𝒩 s → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - nextHorizon 𝒩 s) 0)
          (compData cd Λ (M6.singletonGrid Λ) E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) (nextHorizon 𝒩 s) -
            compData cd Λ (M6.singletonGrid Λ) E s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω)
              (nextHorizon 𝒩 s)) ≤ ENNReal.ofReal β) →
      ∀ t : ℝ≥0, (t : ℝ) = s → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - t) 0)
          (compData cd Λ (M6.singletonGrid Λ) E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) t -
            compData cd Λ (M6.singletonGrid Λ) E s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) t) ≤
        ENNReal.ofReal ((1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 4) ^ κ)) * δ) := by
    filter_upwards [hpt] with ω hω s h0 h1 hB t hts htσ
    subst hts
    have ht0 : s₀ ≤ t := NNReal.coe_le_coe.1 h0
    have ht1 : t ≤ s₁ := NNReal.coe_le_coe.1 h1
    obtain ⟨hsn, -, -⟩ := nextHorizon_mem h𝒩 h1
    have hd₁ := realData_of_pt hward hcs hcs' hΛ hn hcd hdeg hM hEabs t.coe_nonneg (by linarith) hε
      (hω t ht0 ht1 htσ).1
    have hd₀ := realData_of_pt hward hcs hcs' hΛ hn hcd hdeg hM hEabs s₀.coe_nonneg hs₀1.le hε
      (hω s₀ le_rfl hs01.le (ht0.trans htσ)).1
    exact hmesh n Λ hΛ cd hcd hdeg M hM (M6.singletonGrid Λ) E hE δ s₀ s₁ L ε hδ s₀.coe_nonneg
      (NNReal.coe_lt_coe.2 hs01) hs1 hL hlen hε0 hε 𝒩 h𝒩 t h0 h1 _ _ _ _ hd₁ hd₀ β hβ0 (hB t ht0 hsn htσ)
  obtain ⟨E', hP, hE'⟩ := mesh_run h𝒩 _ _ hrun hstep
  refine ⟨E', hP, ?_⟩
  filter_upwards [hE'] with ω hω hnot t h0 h1 h2
  exact hω hnot t (NNReal.coe_le_coe.2 h0) (NNReal.coe_le_coe.2 h1) t rfl h2

end QD.M6Relative
