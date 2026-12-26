module

public import QD.Proofs.M6Relative.CentredRun
public import QD.Proofs.M6Relative.CentredPathAt
public import QD.Proofs.M6Relative.CentredGood
public import QD.Proofs.M6Relative.CentredZero
public import QD.Proofs.M6Relative.CentredCont
public import QD.Lib.HeightLength

/-!
# Lemma 10.7, Steps 1–4 for `C°_{τ'}` at one horizon on the stopped path

"We keep `s'` fixed … simultaneously for every box and all integration endpoints up to `s'` and the stopping time"
. `circ_horizon`: on the stopped path of a `PathData` whose closed set lies in `circCond ∩ locCond ∩ normCond`
(`circ_good`), at a horizon `s'` of an interval `[s₀, s']` with `(s' - s₀)(1 - s₀ + η)⁻¹ ≤ 3/4`, `circ_run` holds with the
inputs read at every time up to `σ`: the branch, the Jacobian and the distance (`circ_hyps`, `rootDrift_integrable`) and the six
coefficient bounds of `circ_hco_cond` for the cells of side `ℓ`. The conclusion is stated for the data (`circData`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- On a quarter of the remaining time the length at most doubles. -/
lemma height_le_double {η t s₀ : ℝ} (h0 : 0 < 1 - s₀ + η) (h : 4 * (t - s₀) ≤ 3 * (1 - s₀ + η)) :
    heightLength (1 - t) η ≤ 2 * heightLength (1 - s₀) η := by
  have hx : 0 < 1 - t + η := by linarith
  have e₁ := QD.Lib.HeightLength.heightLength_sq hx
  have e₀ := QD.Lib.HeightLength.heightLength_sq h0
  have hp : 0 ≤ heightLength (1 - t) η := Real.rpow_nonneg hx.le _
  have hp0 : 0 ≤ heightLength (1 - s₀) η := Real.rpow_nonneg h0.le _
  refine (pow_le_pow_iff_left₀ hp (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, e₁, e₀]
  rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ hx h0]
  linarith

/-- The relative norm of the run, as `circ_run` states it. -/
noncomputable def circRunBound (C m₁ n₁ m₂ n₂ N₂ h₀ τ nn cβ cΛ ε₀ e₁ e₂ : ℝ) : ℝ :=
  C * m₁ * (n₁ / h₀) ^ 2 * (ε₀ + N₂ ^ 2 * e₁ + cβ * cΛ ^ 2 * e₂) + C * m₂ * (n₂ / h₀) ^ 2 * (N₂ ^ 2 * e₁) +
    C * (1 + τ * nn ^ 2) * (cβ * cΛ ^ 2 * e₂)

/-- The increment bound `u√((s'-s₀)a) + d(t-s₀)`. -/
noncomputable def incr (u δ a d dt : ℝ) : ℝ := u * √(δ * a) + d * dt

/-- **Steps 1–4 for `C°_{τ'}` at one horizon on the stopped path.** -/
theorem circ_horizon (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hCanc : QD.M2Cancellation.Stmt) (hE7 : QD.M7aExpConjClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) :
    ∃ Cr cF : ℝ, 0 < Cr ∧ 0 < cF ∧ ∀ {b C p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ},
    CircLoc cstar a b' (2 * b + 1) (8 + C) p₁ q₁ Cp₁ C₁ → CircLoc cstar a b' (2 * b + 1) (8 + C) p₂ q₂ Cp₂ C₂ →
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ} {z : ℂ}, z.re ∈ Set.Icc a b' → 0 ≤ z.im → z.im ≤ 1 →
    ∀ {T ε c₀ C₀ K CH Cpos Cpr q : ℝ}, T ≤ 1 → (z.im = 0 → T < 1) → 0 < 1 - T + z.im → 0 < c₀ →
    ∀ {F : Set (Unknowns Λ M)},
    F ⊆ circCond (walkMatrix cd Λ) z.im (mscOf z) T ε K (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∩
      locCond (walkMatrix cd Λ) T CH Cpos Cpr q (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∩
      normCond T C (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ.rightCont W →
    ∀ {gp : ℝ≥0 → Ω → Λ → ℂ} {Live : ℝ≥0 → Ω → Prop}
      (pd : PathData P ℱ W gp Live (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) F),
    ∀ {s₀ s' : ℝ≥0}, s₀ ≤ s' → (s' : ℝ) ≤ T → ((s' : ℝ) - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 →
    ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → heightLength (1 - s₀) z.im ≤ heightLength τ z.im →
    0 ≤ ε → ε ≤ 1 / 256 → ε ≤ (mscOf z).im → 1 ≤ K → heightLength (1 - s₀) z.im ≤ (M : ℝ) ^ b →
    0 < b → 0 < Cpr → 40 ≤ q → 2000 * (q₁ + 4 * b + 2) ≤ q → 0 ≤ q₂ → 0 ≤ CH → 0 ≤ Cpos →
    2 ≤ (M : ℝ) → 20 + 4 * C + 1 ≤ (M : ℝ) → 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) →
    2 * (q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M →
    Real.log ((n : ℝ) + 1) ≤ M → 1 ≤ heightLength (1 - s₀) z.im * (M : ℝ) ^ (0.001 : ℝ) →
    ∀ {ℓ D₁ D₂ : ℕ}, 0 < ℓ → D₁ ≤ D₂ → heightLength (1 - s₀) z.im ≤ ℓ →
    Cp₁ * (heightLength (1 - s₀) z.im * (M : ℝ) ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁ ≤ D₁ →
    Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ D₂ → ∀ {u : ℝ}, 0 < u →
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (3 * (Fintype.card (Cell Λ ℓ) * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ pd.σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ z.im)
          (circData cd Λ (M6.singletonGrid Λ) z t (hermitianBM (walkMatrix cd Λ) W t ω) (pd.gs t ω) s' -
            circData cd Λ (M6.singletonGrid Λ) z s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (pd.gs s₀ ω) s') ≤
        ENNReal.ofReal (circRunBound Cr (((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ((ℓ : ℝ) + 2 * D₁)
          (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ((ℓ : ℝ) + 2 * D₂) (((ℓ : ℝ) + 2 * D₂) ^ 3)
          (heightLength (1 - s₀) z.im) τ n (Fintype.card (Cell Λ ℓ)) (Fintype.card Λ)
          (incr u ((s' : ℝ) - s₀) (circVar (mscOf z).im K (2 * heightLength (1 - s₀) z.im) M)
            (circDrift (mscOf z).im K (2 * heightLength (1 - s₀) z.im) M) ((t : ℝ) - s₀))
          (incr u ((s' : ℝ) - s₀) (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * (M : ℝ) ^ (-p₁)) ^ 2)
            (4 * ℓ ^ 3 * (2 * (M : ℝ) ^ (-p₁))) ((t : ℝ) - s₀))
          (incr u ((s' : ℝ) - s₀) (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ((n : ℝ) + M) ^ (-p₂)) ^ 2)
            (4 * ℓ ^ 3 * (2 * ((n : ℝ) + M) ^ (-p₂))) ((t : ℝ) - s₀))) := by
  obtain ⟨Cr, hCr, hrun⟩ := circ_run hEnt hFl hMax hIto hCont hFormula hEx hcs hcs' ha hab hb'
  obtain ⟨cF, hcF, hhco⟩ := circ_hco_cond hE7 hcs ha hb'
  refine ⟨Cr, cF, hCr, hcF, fun {b C p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂} h₁ h₂ {n Λ} hΛ hn {cd} hcd hdeg {M z} hz hη0 hη1
    {T ε c₀ C₀ K CH Cpos Cpr q} hT1 hTη hTb hc₀ {F} hF {Ω mΩ P ℱ W} hW {gp Live} pd {s₀ s'} hs hs'T hδ {τ} hτ hτ1
    hh₀τ hε0 hε hεc hK hh₀b hb hCpr hq40 hq hq₂ hCH hCpos hM2 hMC hMn hMf hnM hw₁ {ℓ D₁ D₂} hℓ hD₁₂ hh₀ℓ hL₁ hL₂ {u}
    hu => ?_⟩
  have hzA : |z.re| < 2 := abs_lt.2 ⟨ha.trans_le hz.1, hz.2.trans_lt hb'⟩
  obtain ⟨-, hmc⟩ := mscOf_facts hzA hη0 hη1
  have hMr : (0 : ℝ) < M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ M by linarith)
  have hss : (s₀ : ℝ) ≤ s' := NNReal.coe_le_coe.2 hs
  have hs1 : (s' : ℝ) ≤ 1 := hs'T.trans hT1
  have hpos₀ : 0 < 1 - (s₀ : ℝ) + z.im := by linarith
  have hpos' : 0 < z.im + (1 - (s' : ℝ)) := by linarith
  have hs0 : z.im = 0 → (s' : ℝ) < 1 := fun h0 => lt_of_le_of_lt hs'T (hTη h0)
  have hquart : 4 * ((s' : ℝ) - s₀) ≤ 3 * (1 - s₀ + z.im) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos₀] at hδ
    linarith
  set h₀ := heightLength (1 - (s₀ : ℝ)) z.im with hh₀def
  have hh₀2 : h₀ ^ 2 = (1 - s₀ + z.im)⁻¹ := QD.Lib.HeightLength.heightLength_sq hpos₀
  have hh₀0 : 0 ≤ h₀ := Real.rpow_nonneg hpos₀.le _
  have hh₀ : 1 / 2 ≤ h₀ := by
    have h2 : 1 - (s₀ : ℝ) + z.im ≤ 2 := by linarith [s₀.coe_nonneg]
    have h3 : (1 / 2 : ℝ) ≤ h₀ ^ 2 := by
      rw [hh₀2, ← one_div, div_le_div_iff₀ (by norm_num) hpos₀]
      linarith
    nlinarith
  have hh₀pos : 0 < h₀ := by linarith
  have hK0 : 0 < K := by linarith
  -- the data at each time up to `σ`
  have key : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ pd.σ ω → (t : ℝ) ≤ T → ∃ J : Matrix Λ Λ ℂ,
      Setup.Base (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) t (hermitianBM (walkMatrix cd Λ) W t ω)
        (pd.gs t ω) (pathG (walkMatrix cd Λ) W z pd.gs t ω) J ∧
      ((t : ℝ), coords W t ω, pd.gs t ω, pathG (walkMatrix cd Λ) W z pd.gs t ω, J) ∈
        circCond (walkMatrix cd Λ) z.im (mscOf z) T ε K
            (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∩
          locCond (walkMatrix cd Λ) T CH Cpos Cpr q (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∩
          normCond T C (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z pd.gs t ω)
        (pathG (walkMatrix cd Λ) W z pd.gs t ω) * cplx (walkMatrix cd Λ))) ∧
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (pd.gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (pd.gs t ω)) := by
    filter_upwards [pd.ae] with ω hω t htσ htT
    obtain ⟨G, J, hB, hFm⟩ := pd.sol t ω (hω.2.2 t htσ)
    obtain ⟨hG, -, -, hU, hbr⟩ := hB.spec _ hη0 hc₀ (Setup.len_pos _ hTb t) (htT.trans hT1)
      fun h0 => lt_of_le_of_lt htT (hTη h0)
    subst hG
    exact ⟨J, hB, hF hFm, hU, hbr⟩
  have hlive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ pd.σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (pd.gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (pd.gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z pd.gs t ω)
        (pathG (walkMatrix cd Λ) W z pd.gs t ω) * cplx (walkMatrix cd Λ))) ∧
      (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (pathG (walkMatrix cd Λ) W z pd.gs t ω)
        (pathG (walkMatrix cd Λ) W z pd.gs t ω)ᴴ - walkKernel (walkMatrix cd Λ) t
          (if 0 < z.im then scStieltjes z else mscBoundary z.re)
          (conj (if 0 < z.im then scStieltjes z else mscBoundary z.re))) ≤ ε := by
    filter_upwards [key] with ω hk t _ h2 h3
    obtain ⟨J, -, hm, hU, hbr⟩ := hk t h3 ((NNReal.coe_le_coe.2 h2).trans hs'T)
    refine ⟨hbr, hU, ?_⟩
    rw [norm_specGap_conj hη0]
    exact hm.1.1.1.2.2.1
  obtain ⟨hgood, hzero⟩ := circ_hyps hCanc hcs hcs' ha hab hb' hΛ cd hcd hdeg hM1 (M6.singletonGrid Λ) z hz hη0 hη1 W
    pd.σ pd.gs hs1 hs0 hδ hε0 hε hlive
  have hint := rootDrift_integrable hIto hcs hcs' ha hab hb' hΛ cd hcd hdeg hM1 (cellAverage (M6.singletonGrid Λ)) z hz
    hη0 hη1 hW pd.σ pd.isStop pd.gs s₀ s' hs hs1 hgood
  have hco : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ pd.σ ω → ∀ b₀ : Cell Λ ℓ,
      familyVariance (fun ι => (Matrix.of (if rootCell ℓ ι.root = b₀ then
        noiseAt (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) z s' W pd.gs ι t ω else 0) : Matrix Λ Λ ℂ)) ≤
        circVar (mscOf z).im K (2 * h₀) M ∧
      ‖(Matrix.of (boxDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) z s' W pd.gs (rootCell ℓ) b₀ t ω) :
        Matrix Λ Λ ℂ)‖ ≤ circDrift (mscOf z).im K (2 * h₀) M ∧
      familyVariance (fun ι => (Matrix.of (midCut (cellBox ℓ D₁ b₀.1) (cellBox ℓ D₂ b₀.1) (if rootCell ℓ ι.root = b₀ then
        noiseAt (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) z s' W pd.gs ι t ω else 0)) : Matrix Λ Λ ℂ)) ≤
        5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * (M : ℝ) ^ (-p₁)) ^ 2 ∧
      ‖(Matrix.of (midCut (cellBox ℓ D₁ b₀.1) (cellBox ℓ D₂ b₀.1)
        (boxDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) z s' W pd.gs (rootCell ℓ) b₀ t ω)) :
        Matrix Λ Λ ℂ)‖ ≤ 4 * ℓ ^ 3 * (2 * (M : ℝ) ^ (-p₁)) ∧
      familyVariance (fun ι => (Matrix.of (outCut (cellBox ℓ D₂ b₀.1) (if rootCell ℓ ι.root = b₀ then
        noiseAt (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) z s' W pd.gs ι t ω else 0)) : Matrix Λ Λ ℂ)) ≤
        5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ((n : ℝ) + M) ^ (-p₂)) ^ 2 ∧
      ‖(Matrix.of (outCut (cellBox ℓ D₂ b₀.1)
        (boxDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) z s' W pd.gs (rootCell ℓ) b₀ t ω)) :
        Matrix Λ Λ ℂ)‖ ≤ 4 * ℓ ^ 3 * (2 * ((n : ℝ) + M) ^ (-p₂)) := by
    filter_upwards [key] with ω hk t h1 h2 h3 b₀
    have h1' : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
    have h2' : (t : ℝ) ≤ s' := NNReal.coe_le_coe.2 h2
    have htT : (t : ℝ) ≤ T := h2'.trans hs'T
    obtain ⟨J, hB, hm, -, hbr⟩ := hk t h3 htT
    have hpt : 0 < 1 - (t : ℝ) + z.im := by linarith
    have hlen : Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) t = heightLength (1 - t) z.im :=
      Setup.len_eq _ htT
    have hlen2 : Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) t ^ 2 = (1 - t + z.im)⁻¹ := by
      rw [hlen]
      exact QD.Lib.HeightLength.heightLength_sq hpt
    have hhh : Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) t ≤ 2 * h₀ := by
      rw [hlen]
      exact height_le_double hpos₀ (by linarith)
    have hUa : IsUnit (shiftedArg (input (walkMatrix cd Λ) (coords W t ω)) (walkMatrix cd Λ) t z (pd.gs t ω)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hB.inv)
    exact hhco h₁ h₂ hΛ hcd hdeg hz hη0 hη1 s₀.coe_nonneg h1' h2' hs1 hpos' hδ hε0 hε hεc hK hlen2
      (Setup.len_pos _ hTb t) hhh hh₀ hh₀b hbr hB.solves hB.close hUa hm.2.2.2 hm.2.2.1 hm.1 hb hCpr hq40 hq hq₂ hCH
      hCpos hM2 hMC hMn hMf hnM hw₁ hℓ hD₁₂ hL₁ hL₂ b₀
  have hr : h₀ ≤ (ℓ : ℝ) + 2 * D₁ := by
    have : (0 : ℝ) ≤ D₁ := Nat.cast_nonneg D₁
    linarith
  have hn₁₂ : (ℓ : ℝ) + 2 * D₁ ≤ ℓ + 2 * D₂ := by
    have : (D₁ : ℝ) ≤ D₂ := by exact_mod_cast hD₁₂
    linarith
  have ha' : 0 < circVar (mscOf z).im K (2 * h₀) M := by unfold circVar; positivity
  have hd' : 0 ≤ circDrift (mscOf z).im K (2 * h₀) M := by unfold circDrift; positivity
  obtain ⟨E, hPE, hE⟩ := hrun n Λ hΛ hn cd hcd hdeg τ z.im h₀ hτ hτ1 hη0 hh₀pos hh₀τ (Cell Λ ℓ) (rootCell ℓ)
    (fun b => cellBox ℓ D₁ b.1) (fun b => cellBox ℓ D₂ b.1) (cellAnchor ℓ) ((ℓ : ℝ) + 2 * D₁) ((ℓ : ℝ) + 2 * D₂)
    ((2 * (D₁ / ℓ + 1) + 1) ^ 3) ((2 * (D₂ / ℓ + 1) + 1) ^ 3) (fun b => cellBox_anchor hℓ hD₁₂ b)
    (fun b => ⟨isBoxWithSidesAtMost_cellBox hℓ D₁ b.1, isBoxWithSidesAtMost_cellBox hℓ D₂ b.1⟩)
    (hasOverlapAtMost_cellBox hℓ D₁) (hasOverlapAtMost_cellBox hℓ D₂) hr hn₁₂ (((ℓ : ℝ) + 2 * D₂) ^ 3)
    (fun b => card_sites_cellBox_le hℓ D₂ b.1) M hM1 (M6.singletonGrid Λ) z hz hη0 hη1 hW pd.σ pd.isStop pd.gs s₀ s' hs hs1
    hgood hzero hint _ _ _ _ _ _ u ha' hd' (by positivity) (by positivity) (by positivity) hu hco
  refine ⟨E, hPE, ?_⟩
  filter_upwards [hE, key] with ω hω hk hnot t h1 h2 h3
  have hg : ∀ v : ℝ≥0, v ≤ pd.σ ω → (v : ℝ) ≤ T →
      ∀ x, pd.gs v ω x = siteTrace (pathG (walkMatrix cd Λ) W z pd.gs v ω) x := fun v hv hvT => by
    obtain ⟨J, hB, -⟩ := hk v hv hvT
    exact hB.solves
  have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 h2).trans hs'T
  have h := hω hnot t h1 h2 h3
  rw [circAt_eq cd (M6.singletonGrid Λ) z s' W pd.gs t ω (hg t h3 htT),
    circAt_eq cd (M6.singletonGrid Λ) z s' W pd.gs s₀ ω (hg s₀ (h1.trans h3) ((NNReal.coe_le_coe.2 h1).trans htT))] at h
  exact h

end QD.M6Relative
