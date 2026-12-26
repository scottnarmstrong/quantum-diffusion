module

public import QD.Statements.M16.Wide
public import QD.Statements.M14.Mass
public import QD.Statements.M10.M10Density
public import QD.Statements.M16.M16Tails
public import QD.Statements.M17.Blocks
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.CsImGClaim
public import QD.Statements.M13.LagEventClaim
public import QD.Statements.M13.LagGeneralClaim
public import UnboundedSpectral.Statements.BorelCalculusFourier
public import QD.Lib.HoldsWHPOps
public import QD.Lib.ExponentTools
public import QD.Proofs.Wide.Core
public import QD.Proofs.Wide.Step6

/-!
# Proof of Proposition 22.3 (Wide widths), proof Proposition 22.2

## Route (helper modules `QD.Proofs.Wide.*`)
* Step 1–3 (events ): `proof` below intersects the events of Corollary 19.5, Lemma 22.6 (`ε = β/4000`, `N = 1`, `m = 4`) and
  Proposition 21.1 (`I⁰ = [a - δ_max, b + δ_max]`, radius `(C_supp + 1) r`, time `T + 1`, profiles `χ_k = θ^kχ`, `k ≤ l + 1`;
  `profiles`) with `QD.Lib.HoldsWHPOps`, prefixes with `QD.Lib.L1Prefix`. `DMData`: the measurable diffusion matrix `𝒟` from
  Proposition 17.2 (limits, uniqueness, Hölder; `DM`: clamped extension) and Proposition 16.1 (bounds, via `QD.Lib.DMGood`).
* Step 4: `PosLaw` (`charπ = Z⁻¹⟨φ, 𝗆_q φ⟩`), `Blocks` (expansion of `φ_t` by Proposition 19.3 (a) and
  `QD.Lib.ShellExpansion`, block form of `⟨φ, 𝗆_q φ⟩`), `Entry` (identification of the blocks of Proposition 21.1 with `Y(s)` of
  Corollary 19.5, phase moved to `x₀`), `Main` (main terms sum to `δ∫χ²g P*YP`, change of variables), `Mix` (`Π_t` as a Gaussian
  kernel
  composed with `1_{[E±δ]}χ²μ`, its mass and characteristic function), `Form`, `Char`, `CharEvent`:
  `|charπ - charΠ| ≤ A r^{-β/16+β/10⁶}` for `|q| ≤ r^{β/80}`, `A` uniform in `x₀` (`Card`).
* Step 5: `Dist`, Lemma 22.5 at `R = r^{β/200}` with `QD.Lib.FourierCompare` (`N = 7`): `d_BL ≤ K r^{-β/200}`.
* Step 6: `Moments`, `Step6` with `QD.Lib.MomentCutoff`; `Core.wide_point` assembles; `c = β/2000`.
* Shared libraries used instead of local copies: `QD.Lib.BlockForm` (`blockMat`), `QD.Lib.BallCount`, `QD.Lib.HolderContinuity`,
  `QD.Lib.VStarQuad`, `QD.Lib.M11CorrectorFields.Setup` (`mem_intervalSym_of_mem`), `QD.Lib.ExponentTools`, `QD.Lib.TailMoments`,
  `QD.Lib.FilterExpansion` (`window_filterFn`, `filterFn_monomial`).

## Inputs not used
M10Density (the paper's Lemma 15.6 bound on `‖w_k‖` is replaced by Corollary 19.5 (∗)), PBoundary, CsImGClaim, LagEventClaim,
LagGeneralClaim (the lag bound on `[Im G]` is replaced by `‖Y(s)‖ ≤ K ≤ r^{β/10⁷}` of Corollary 19.5, so no `ExistLag` is
needed),
BorelCalculusFourier.
-/

public section

open MeasureTheory Complex UnboundedSpectral

namespace QD.Wide

open QD.Lib.L1Prefix QD.Lib.HoldsWHPOps QD.Lib.ExponentTools

lemma DMProps.mono {μc : Measure Cond} {M : ℕ} {B lo hi lo' hi' : ℝ} {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (h : DMProps μc M B lo hi D) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : DMProps μc M B lo' hi' D :=
  ⟨h.1, h.2.1, h.2.2.1, fun s hs => h.2.2.2.1 s ⟨hlo.trans hs.1, hs.2.trans hhi⟩,
    fun s hs => h.2.2.2.2 s ⟨hlo.trans hs.1, hs.2.trans hhi⟩⟩

/-- **Proposition 22.3.** -/
theorem proof : QD.Mass.Stmt → QD.M10Density.Stmt → QD.M16Partition.Stmt → QD.M16Tails.Stmt → QD.Blocks.Stmt →
    QD.PBoundary.Stmt → QD.PHomog.Stmt → QD.PLimit.Stmt → QD.Shells.Stmt → QD.CsImGClaim.Stmt →
    QD.LagEventClaim.Stmt → QD.LagGeneralClaim.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt →
    UnboundedSpectral.BorelCalculusFourier.Stmt → UnboundedSpectral.BorelCalculusMeasures.Stmt → QD.Wide.Stmt := by
  intro hMass _ hPart hTails hBlocks _ hPH hPL hSh _ _ _ hAlg _ hMeas μc cstar Rdep hadm a₀ b₀ ha₀ hab hb₀
  have hL := L1.and (L1.and (hMass μc cstar Rdep hadm a₀ b₀ ha₀ hab hb₀) (hTails μc cstar Rdep hadm a₀ b₀ ha₀ hab hb₀))
    (L1.and (hBlocks μc cstar Rdep hadm a₀ b₀ ha₀ hab hb₀) (dm_data hPL hPH hadm ha₀ hab hb₀))
  refine L1.mono hL fun p _ _ hp => ?_
  obtain ⟨⟨⟨cD₁, ν₁', hc₁, hν₁, hM⟩, ⟨cD₂, ν₂', hc₂, hν₂, hT⟩⟩, ⟨⟨cD₃, ν₃', hc₃, hν₃, hB⟩, ⟨MD, hDM⟩⟩⟩ := hp
  refine ⟨min cD₁ (min cD₂ cD₃), min ν₁' (min ν₂' ν₃'), lt_min hc₁ (lt_min hc₂ hc₃), lt_min hν₁ (lt_min hν₂ hν₃),
    fun ν₁ ν₂ σ β hRE hMP hBC a b δmax hab' hδ0 hδ1 ha hb χ hχ hsupp hχ0 l Csupp T hCs hT0 => ?_⟩
  have hRE₁ := rowExponents_mono hRE (min_le_left _ _) (min_le_left _ _)
  have hRE₂ := rowExponents_mono hRE ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
  have hRE₃ := rowExponents_mono hRE ((min_le_right _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  have hβ := hBC.1
  have hβ1 := hBC.2.1
  refine ⟨β / 2000, by positivity, ?_⟩
  have hMev := hM ν₁ ν₂ σ β hRE₁ hMP hBC a b δmax hab' hδ0 hδ1 ha hb χ hχ.continuous hsupp hχ0 l Csupp hCs
  have hTev := hT ν₁ ν₂ σ β hRE₂ hMP hBC a b δmax hab' hδ0 hδ1 ha hb χ hχ hsupp hχ0 l Csupp T hCs hT0
    (β / 4000) 1 4 (by positivity) one_pos (by norm_num)
  have hcs : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans Set.Ioo_subset_Icc_self)
  have hBev := hB ν₁ ν₂ σ β hRE₃ hMP hBC (T + 1) (Csupp + 1) (by linarith) (by linarith) (a - δmax) (b + δmax) ha
    (by linarith) hb (profiles l χ) (fun χ' hχ' => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hχ'
      exact ⟨contDiff_monomialProfile hχ k, hasCompactSupport_monomialProfile hcs k⟩)
  refine holdsWHP_mono (holdsWHP_and (holdsWHP_and hMev hTev) hBev) ⟨MD, fun M hM => ?_⟩
  obtain ⟨D, hDP⟩ := hDM M hM
  have hDP' : DMProps μc M p.B (a - δmax) (b + δmax) D := hDP.mono ha.le hb.le
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hcs
  have hC' : ∀ θ, |χ θ| ≤ C := fun θ => by rw [← Real.norm_eq_abs]; exact hC θ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' 0)
  have hA : 0 ≤ charConst l M C := by unfold charConst; positivity
  obtain ⟨K₂, R₁, hK₂, hDist⟩ := dBL_event hPart hβ (B := mixMoment Csupp T) hA
  obtain ⟨R₂, hMom⟩ := moment_event hβ hβ1 (B := mixMoment Csupp T) hK₂
  refine ⟨max (max R₁ R₂) (max 1 ((l : ℝ) + 1)), fun r hr c H ⟨⟨hMr, hTr⟩, hBr⟩ => ?_⟩
  have hrR₁ : R₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrR₂ : R₂ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr1 : (1 : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrl : (l : ℝ) + 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  obtain ⟨hH, hΦex, hMΦ⟩ := hMr
  refine ⟨hΦex, fun Φ hΦ E hE x₀ hx₀ ψ hψ δ hδ₁ hδ₂ => ?_⟩
  obtain ⟨K, hK1, hKr, hX⟩ := hMΦ Φ hΦ
  obtain ⟨-, hBΦ⟩ := hBr
  obtain ⟨-, hGbEx, hBlk⟩ := hBΦ Φ hΦ
  exact wide_point hAlg hMeas hSh hβ hβ1 hδ1 (by linarith) (by linarith) hχ hsupp hC' hCs hDP' hr1 hrl
    (hDist r hrR₁) (hMom r hrR₂) hH hΦ hK1 hKr (fun x₀ hx₀ => (hX x₀ hx₀).1)
    (fun x₀ hx₀ E hE δ hδ hδm ψ hψ => (hX x₀ hx₀).2 E hE δ hδ hδm ψ hψ) (hTr.2 Φ hΦ) hGbEx hBlk hE hx₀ hψ hδ₁ hδ₂

end QD.Wide
