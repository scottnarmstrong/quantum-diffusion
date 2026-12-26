module

public import QD.Statements.M17.Blocks
public import QD.Statements.P1.Boundaryvalues
public import QD.Statements.P1.Coefficients
public import QD.Statements.M12.PLimit
public import QD.Statements.P1.DMIndepClaim
public import QD.Statements.P1.Evolution
public import QD.Proofs.Evolution.Block
public import QD.Lib.BlocksExponents
public import QD.Lib.CoeffLimitRate
public import QD.Lib.CompactInterval
public import QD.Lib.CoeffLimitTools

/-!
# Proof of Proposition 3.7 (Evolution between two sites)

Statement; proof Proposition 3.7.

Library modules used:
`QD.Lib.BlocksExponents`, `QD.Lib.CoeffLimitRate`, `QD.Lib.CompactInterval`.

## Map of the paper's proof onto the inputs
* "Let `I⁰ ⊂ (-2,2)` be a compact interval containing `supp F`": `tsupport F` is compact in `(-2,2)`, so
  `tsupport F ⊆ [a,b] ⊂ (a₀,b₀) ⊂ (-2,2)`; the same `[a,b]` feeds `Blocks` (`I⁰`), `Coefficients` and `Boundaryvalues`.
* "Use Proposition 21.1 with `δ=1`, `T=C_supp=1`, `I⁰` and the list `{F}`, at the admissible center `E=0`":
  `QD.Blocks.Stmt` with `L = [F]`. Its prefix (the Theorem 3.3 parameters `p`, `C_emp`, and the exponents `ν₁ ν₂ σ β`) is
  instantiated by existence: `QD.Lib.CoeffLimitTools.eventually_exists_admissible` (with `p.B` also in the eventual set of
  `QD.Coefficients.Stmt`) and an explicit choice of `ν₁ ν₂ σ β` (library module `QD.Lib.BlocksExponents`).
  `IsBlocksAdmissible [a,b] β r F F 0 1`: `r^{-2+β} ≤ 1` for `r ≥ 1`, `tsupport F ⊆ [a,b]`.
* "Then `δΥ_q(t)_{xy} = P_xF(H)e^{ir²tH}𝗆_qe^{-ir²tH}F(H)P_y`": `upsilonOp Φ F F 0 1 r q t` unfolds to the
  operator of the target once `Φ(F)† = Φ(F̄) = Φ(F)` (`F` real, bounded, measurable): `QD.Lib.CalcAdjoint.adjoint_calc`.
* "(21.1) is the assertion with `b = β/80` and `c = β/16`": the bound `δ r^{-β/16} = r^{-c} ≤ C_M r^{-c}`,
  the probability `C r^{-3}` of `HoldsWHP`; the integrand of `Blocks` with `χ₁ = χ₂ = F` equals the target's on `tsupport F`
  and both vanish off it (so the integral over `ℝ` is the integral over `tsupport F`).
* `𝒟_M` ((3.4), §3.5): `Blocks` reads `𝒟_M = diffusionMatrixOf v_* ρ a` for `IsCoeffLimit μc M p.B` pairs; the
  target reads every `D` with `IsDiffusionMatrix P Φ s (D s)`. `QD.Coefficients.Stmt` (at `B = p.B`) gives `aM, ρM` with
  the rate `‖a_J - aM‖ + |ρ_J - ρM| ≤ CJ^{-c}` (hence `IsCoeffLimit`, since `J_j → ∞`, `QD.Lib.LagPowers.tendsto_lengthJ`) and
  `AreLimitCoefficients P Φ s (aM s) (ρM s)` (hence `IsDiffusionMatrix`); `QD.DMIndepClaim.Stmt` gives `D s = 𝒟_M(s)` on
  `tsupport F` ("it does not depend on the interval" ).
* `G(λ+i0)` "given by Proposition 3.4 on a compact interval containing `supp F`": the target's
  existence of `G0` for all sites, a.s., from the random-field form of `QD.Boundaryvalues.Stmt` (`TendstoUniformlyOn` gives
  `IsBoundaryBlock` pointwise). `Blocks` needs boundary blocks `Gb` on `[a,b]` for `|x|,|y| ≤ r`: `G0` on `tsupport F`, a
  block from `Blocks`' own existence clause elsewhere.
* Failure set: the `Blocks` failure set, plus two null sets (`Φ w` not a calculus; `Boundaryvalues` fails): outer measure
  `≤ C r^{-3}`. Constants: `b, c` from `β`; `M₀ = max` of the thresholds of `Blocks`, `Coefficients`, `Boundaryvalues`, `1`;
  `C_M = max (C of HoldsWHP) 1`; `r₀ = ⌈C_M⌉₊`.
* Unused input: `QD.PLimit.Stmt` (the `IsCoeffLimit` pair is obtained from the rate of `QD.Coefficients.Stmt` directly).
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix

open QD.Evolution in
/-- **Proposition 3.7** :
Proposition 21.1 with `δ = 1`, `T = C_supp = 1`, `E = 0` and the list `{F}`, `b = β/80`, `c = β/16`. -/
theorem QD.Evolution.proof : QD.Blocks.Stmt → QD.Boundaryvalues.Stmt → QD.Coefficients.Stmt → QD.PLimit.Stmt →
    QD.DMIndepClaim.Stmt → QD.Evolution.Stmt := by
  intro hBl hBV hCo _hPL hDI μc cstar R hμ F hF hsupp
  have hμ' := hμ
  obtain ⟨-, hc0, hc12, -⟩ := hμ'
  have hcs : HasCompactSupport F :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport F) (Metric.isBounded_Ioo (-2 : ℝ) 2 |>.subset hsupp)
  have hFc : Continuous F := hF.continuous
  obtain ⟨a, b, ha, hab, hb, hK⟩ :=
    QD.Lib.CompactInterval.exists_Icc_of_subset_Ioo hcs.isCompact (by norm_num : (-2 : ℝ) < 2) hsupp
  -- the outer interval `[a₀, b₀]` of Proposition 21.1
  obtain ⟨ν₀max, γ₂max, hν₀, hγ₂, Cemp₀, qStar₀, m₀, hBl1⟩ :=
    hBl μc cstar R hμ ((a - 2) / 2) ((b + 2) / 2) (by linarith only [ha]) (by linarith only [hab])
      (by linarith only [hb])
  -- the structural parameters, with `p.B` in the eventual set of Proposition 3.6
  obtain ⟨B, ⟨p, hpB, hp, h1, h2, h3, h4, h5, h6, Cemp, hC1, hC2, hC3, hC4⟩, hCoB, hB1⟩ :=
    ((QD.Lib.CoeffLimitTools.eventually_exists_admissible ν₀max γ₂max hν₀ hγ₂ Cemp₀ qStar₀ m₀).and
      ((hCo μc cstar R hμ a b ha hab hb).and (eventually_gt_atTop 1))).exists
  subst hpB
  obtain ⟨cD, ν, hcD, hν, hBl2⟩ := hBl1 p hp h1 h2 h3 h4 h5 h6 Cemp hC1 hC2 hC3 hC4
  obtain ⟨ν₁, ν₂, σ, β, hRE, hMP, hBC⟩ := QD.Lib.BlocksExponents.exists_exponents hcD hν hB1.le
  obtain ⟨Mb, hMb⟩ := hBl2 ν₁ ν₂ σ β hRE hMP hBC 1 1 one_pos one_pos a b (by linarith only [ha]) hab
    (by linarith only [hb]) [F] (by
      intro χ hχ
      rw [List.mem_singleton] at hχ
      exact hχ ▸ ⟨hF, hcs⟩)
  obtain ⟨cc, Cc, Mc, hcc, hCoM⟩ := hCoB
  obtain ⟨Mv, hBVM⟩ := hBV cstar hc0 hc12 a b ha hab hb
  obtain ⟨hβ0, hβ1, -⟩ := hBC
  classical
  refine ⟨β / 80, β / 16, max (max (Mb : ℝ) Mc) (max Mv 1), by positivity, by positivity,
    fun M => if h : Mb ≤ M then max (hMb M h).choose 1 else 1, fun M hM => ?_⟩
  have hMbM : Mb ≤ M := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMcM : Mc ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMvM : Mv ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  set C := (hMb M hMbM).choose with hCd
  have hC := (hMb M hMbM).choose_spec
  beta_reduce
  rw [dite_eq_left hMbM]
  refine ⟨⌈max C 1⌉₊, fun r hr => ?_⟩
  have hCr : max C 1 ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans hCr
  intro Ω _ P _ cf H hmap hCH Φ hΦ D hD FC IsBV
  obtain ⟨aM, ρM, -, -, -, hrate, -, hALC⟩ := hCoM M hMcM
  set DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => diffusionMatrixOf (vStarReal s) (ρM s) (aM s) with hDMd
  have hDMlim : ∀ s ∈ Set.Icc a b, ∃ (aM' : Matrix (Fin 3) (Fin 3) ℝ) (ρM' : ℝ),
      IsCoeffLimit μc M p.B s aM' ρM' ∧ DM s = diffusionMatrixOf (vStarReal s) ρM' aM' := fun s hs =>
    ⟨aM s, ρM s, QD.Lib.CoeffLimitRate.isCoeffLimit_of_rate hM1 hB1 hcc fun j sol hsol => hrate s hs j sol hsol, rfl⟩
  have hDeq : ∀ s ∈ tsupport F, DM s = D s := fun s hs =>
    ((hDI μc cstar R hμ M Ω P cf H hmap hCH Φ hΦ s (hsupp hs).1 (hsupp hs).2).2 _ _
      ⟨aM s, ρM s, hALC Ω P cf H hmap hCH Φ hΦ s (hK hs), rfl⟩ (hD s hs))
  have hGood := (hBVM M hMvM).2 μc R hμ Ω P cf H hmap hCH
  have hFb : ∃ C' : ℝ, ∀ s, ‖(F s : ℂ)‖ ≤ C' :=
    (Complex.continuous_ofReal.comp hFc).bounded_above_of_compact_support (hcs.comp_left Complex.ofReal_zero)
  refine (measure_mono_ae ?_).trans ((hC Ω P cf H ⟨inferInstance, hmap, hCH⟩ r ((le_max_left _ _).trans hCr)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  filter_upwards [hΦ, hGood] with w hΦw hGw
  intro hbad hA
  apply hbad
  obtain ⟨-, hAll⟩ := hA
  obtain ⟨-, hbb, hmain⟩ := hAll (Φ w) hΦw
  obtain ⟨-, -, -, hGΦ⟩ := hGw
  refine ⟨?_, fun G0 hG0 t ht q hq x y hx hy => ?_⟩
  · obtain ⟨G0, hG0, -⟩ := hGΦ (Φ w) hΦw
    exact ⟨G0, fun x y s hs => (hG0 x y).1.tendsto_at (hK hs)⟩
  intro integrand
  -- the boundary blocks of Proposition 21.1: `G0` on `tsupport F`, a boundary block elsewhere on
-- `[a, b]`
  let Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ := fun s x' y' =>
    if s ∈ tsupport F then G0 x' y' s else Classical.epsilon (IsBoundaryBlock (Φ w) s x' y')
  have hGb : ∀ s ∈ Set.Icc a b, ∀ x' y' : Site, Site.norm x' ≤ 1 * r → Site.norm y' ≤ 1 * r →
      IsBoundaryBlock (Φ w) s x' y' (Gb s x' y') := by
    intro s hs x' y' hx' hy'
    by_cases h : s ∈ tsupport F
    · simp only [Gb, ite_eq_left h]
      exact hG0 x' y' s h
    · simp only [Gb, ite_eq_right h]
      exact Classical.epsilon_spec (hbb s hs x' y' hx' hy')
  have hadm : IsBlocksAdmissible (Set.Icc a b) β r F F 0 1 := by
    refine ⟨Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hβ1]), le_rfl, fun θ hθ => ?_⟩
    rw [Set.union_self] at hθ
    simpa only [zero_add, one_mul] using hK hθ
  have hx1 : Site.norm x ≤ 1 * r := by rwa [one_mul]
  have hy1 : Site.norm y ≤ 1 * r := by rwa [one_mul]
  obtain ⟨hint, hbound⟩ := hmain DM hDMlim Gb hGb F (List.mem_singleton_self F) F (List.mem_singleton_self F) 0 1 hadm
    t ht q hq x y hx1 hy1
  have hg := blocks_integrand_eq (Gb := Gb) (G0 := G0) (x := x) (y := y) t q hDeq (fun s hs => ite_eq_left hs)
    (fun s hs => ite_eq_left hs)
  have hzero : ∀ o o', ∀ s ∉ tsupport F, integrand s o o' = 0 := fun o o' s hs => by
    simp only [integrand, image_eq_zero_of_notMem_tsupport hs, zero_pow two_ne_zero, zero_mul, Complex.ofReal_zero]
  simp only [hg] at hint hbound
  refine ⟨fun o o' => (hint o o').integrableOn, ?_⟩
  have hIeq : (Matrix.of fun o o' => ∫ s in tsupport F, integrand s o o') = Matrix.of fun o o' => ∫ s, integrand s o o' := by
    ext o o'
    simp only [Matrix.of_apply]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hzero o o')
  rw [upsilon_one_eq hΦw hFc hFb] at hbound
  rw [hIeq]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
