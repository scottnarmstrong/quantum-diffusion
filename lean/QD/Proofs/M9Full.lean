module

public import QD.Proofs.M9Full.Det
public import QD.Proofs.M9Full.SubGrid
public import QD.Lib.M9FullCore.FullProb
public import QD.Lib.LengthLarge
public import QD.Statements.M9.M9Full
public import QD.Statements.M9.Endnorm
public import QD.Statements.M1.M1Variational
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Agreement
public import QD.Statements.M2.M2Boxes
public import QD.Statements.M9.M9Change
public import QD.Statements.M9.M9Corrected
public import QD.Statements.M9.M9Directions
public import QD.Statements.M9.M9Removal
public import QD.Statements.M9.M9Tails
public import QD.Statements.M7.Paramchange
public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Statements.M9.M9ChangeformsClaim
public import QD.Statements.M9.M9WalkClaim
public import QD.Statements.M8.PolyinverseClaim

/-!
# Lemma 14.20 (lemma 14.20, §14.15)

`QD.M9Full.proof` composes, with `M9Prefix.and`,
* `QD.Lib.M9FullCore.full_prob` (Lemma 14.16, Lemma 14.9, `M7aBlockNetsClaim`): any event implied by the good event
  `GoodEv` has probability at least `1 - δn^{-D_raw}`;
* `QD.M9Full.det` (`Det.lean`; Lemma 14.2, Lemma 5.11, Lemma 6.17, (6.26), Lemma 14.19,
  Lemma 14.17, Lemma 14.18, Proposition 12.1, (14.34), `M9WalkClaim`, `PolyinverseClaim`): on `GoodEv`, the positive
  branch at `E` with all the clauses of `M9FullClauses`.
The grids of the subcubes are those of `SubGrid.exists_inward_grid` (the cells of `𝒢` near the site). Constants: `N₀ = 0`,
`D_raw,0 = 0`, `C_full` the constant of `det`; `ε_c` the threshold of `det` at `ε`, `q₁ = max(q₁₀, 1)`.

Helper modules (namespace `QD.M9Full`): `SubGrid` (subcube grids), `G1`, `G2`, `RealG` ((G1), (G2), invertibility), `Ord`,
`OrdAt` ((14.38)), `Forms`, `Supp`, `SuppAt` ((14.37)), `AgrSite`, `AgrFull` (agreement of the banded
transfers and forms), `Step`, `Z0`, `Glue`, `AtE` (the errors at `E`), `Num`, `NumJ`, `NumM`, `NumN` (the numerical
conditions), `Det` (the full cube on the good event).

Unused input: `QD.M1Walk.Stmt`.
-/

@[expose] public section

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- The subcube side `⌈J^{80}⌉` against the cells and the cube. -/
lemma side_facts {J : ℝ} {n : ℕ} (hJ : 2 ≤ J) (hn : J ^ (90 : ℝ) ≤ n) :
    0 < ellOf J ∧ 13 * ellOf J ≤ ⌈J ^ (80 : ℝ)⌉₊ ∧ ⌈J ^ (80 : ℝ)⌉₊ ≤ n := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have e80 : J ^ (80 : ℝ) = J ^ 80 := by rw [← Real.rpow_natCast]; norm_num
  refine ⟨Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _), ?_, ?_⟩
  · have h1 := ell_le hJ1
    have h2 : (2 : ℝ) ^ 5 ≤ J ^ 5 := pow_le_pow_left₀ (by norm_num) hJ 5
    have h3 : J ^ 5 ≤ J ^ 79 := pw hJ1 (by norm_num)
    have h4 : J ^ 80 = J * J ^ 79 := by ring
    have h5 : 32 * J ≤ J * J ^ 79 := by nlinarith
    have h6 : ((13 * ellOf J : ℕ) : ℝ) ≤ J ^ (80 : ℝ) := by push_cast; rw [e80, h4]; linarith
    exact_mod_cast h6.trans (Nat.le_ceil _)
  · rw [Nat.ceil_le]; exact (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hn

theorem proof : QD.Endnorm.Stmt → QD.M1Variational.Stmt → QD.M1Walk.Stmt → QD.M2Agreement.Stmt → QD.M2Boxes.Stmt →
    QD.M9Change.Stmt → QD.M9Corrected.Stmt → QD.M9Directions.Stmt → QD.M9Removal.Stmt → QD.M9Tails.Stmt →
    QD.Paramchange.Stmt → QD.M7aBlockNetsClaim.Stmt → QD.M9ChangeformsClaim.Stmt → QD.M9WalkClaim.Stmt →
    QD.PolyinverseClaim.Stmt → QD.M9Full.Stmt := by
  intro hEnd hVar _ hAgr hBoxes hChg hCor hDir hRem hTails hPar hNet hCF hWalk hPoly
  have h : M9Prefix _ := (full_prob hCor hDir hNet).and
    (det hEnd hVar hAgr hBoxes hChg hRem hTails hPar hCF hWalk hPoly)
  refine h.mono fun a b cstar Cpr Cbulk p Cemp hf hPD => ?_
  obtain ⟨⟨Ccor, hP⟩, hD⟩ := hPD
  have hB : 1 ≤ p.B := (params_of hf).2.2.2.2.2.1
  refine ⟨0, fun N _ => ?_⟩
  obtain ⟨Cfull, q₁₀, hD⟩ := hD Ccor N
  refine ⟨Cfull, fun CG => ?_⟩
  obtain ⟨D₀min, hP⟩ := hP CG
  refine ⟨D₀min, fun D₀ hD₀ => ⟨0, fun Draw hDraw Ca Ce hCe ε hε δ hδ => ?_⟩⟩
  obtain ⟨εc₀, hεc₀, hD⟩ := hD ε hε
  obtain ⟨M₁, hP⟩ := hP D₀ hD₀ Ca Ce hCe εc₀ hεc₀ (max q₁₀ 1) (le_max_right _ _) Draw hDraw δ hδ
  obtain ⟨M₂, hD⟩ := hD εc₀ hεc₀ le_rfl (max q₁₀ 1) (le_max_left _ _) Ca Ce hCe
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.1
    (QD.Lib.LengthLarge.eventually_forall_lengthJ hB (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨max (max M₁ M₂) M₃, fun M hM c hc hdeg Ω mΩ P ℱ W hW j hj hIH Λ n E 𝒢 hdat => ?_⟩
  obtain ⟨⟨a₀, rfl⟩, hn1, hn2, hE, h𝒢, -⟩ := hdat
  have hn1' : lengthJ M p.B j ^ (90 : ℝ) ≤ n := hn1
  obtain ⟨hℓ, hm, hmn⟩ := side_facts (hM₃ M (le_of_max_le_right hM) j) hn1'
  choose 𝒢s h𝒢s hpart using fun x => exists_inward_grid hℓ h𝒢 x hm hmn
  exact hP M ((le_max_left _ _).trans (le_of_max_le_left hM)) c hc hdeg Ω mΩ P ℱ W hW j hj hIH a₀ n hn1' hn2 E hE 𝒢s
    (fun x _ => h𝒢s x) _ fun ω hω => hD M ((le_max_right _ _).trans (le_of_max_le_left hM)) c hc hdeg j hj a₀ n hn1'
      hn2 E hE 𝒢 h𝒢 𝒢s (fun x _ => h𝒢s x) (fun x _ y hy hyx => hpart x y hy (by exact_mod_cast hyx)) Ω W ω hω

end QD.M9Full
