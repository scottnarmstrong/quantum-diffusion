module

public import QD.Lib.M9FullCore.FullPkg
public import QD.Lib.M9FullCore.FullProb
public import QD.Lib.LevelGrid
public import QD.Lib.AdmissibleLength
public import QD.Statements.M9.M9FullextraClaim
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
# `M9FullextraClaim` (proof of Lemma 14.20, Step 2 of the proof of Lemma 14.20)

`QD.M9FullextraClaim.proof` composes two library theorems with `M9Prefix.and`:
* `QD.Lib.M9FullCore.full_prob` (Lemma 14.16, Lemma 14.9, `M7aBlockNetsClaim`): any event implied by the good event
  `GoodEv` (the norm bounds of the input on the cube and on the inward subcube of side `⌈J^{80}⌉` of every site, and the
  conclusions of Lemma 14.9 and Lemma 14.16 on every such subcube) has probability at least `1 - δn^{-D_raw}`;
* `QD.Lib.M9FullCore.full_det` (Lemma 14.2, Lemma 6.17, Lemma 14.17, Lemma 14.18, Lemma 14.19,
  Proposition 12.1, `M9WalkClaim`): on `GoodEv`, the positive branch at `E`, the normalized conjugate error `≤ ε`, and the
  middle
  profile with constant `C_full` and the tails `n^{-N}` beyond `J^{1+γ₄/4}` at every stability branch within `2J^{-10}` of `E`.
The grids of level `ℓ_J` on the subcubes are those of `QD.Lib.LevelGrid.exists_isGridOfLevel`. Constants: `N₀ = 0`,
`D_raw,0 = 0`, `C_full` the constant of Lemma 14.19 (pair `(J^{1+γ₄/5}, J^{1+γ₄/4})`, `C₁ = 2C_z`); `ε_c` the threshold of
`full_det` at `ε`, `q₁ = max(q₁₀, 1)`.

Unused inputs: `QD.M1Variational.Stmt`, `QD.M1Walk.Stmt`, `QD.M2Boxes.Stmt`, `QD.M9ChangeformsClaim.Stmt`,
`QD.PolyinverseClaim.Stmt` (used by the other conclusions of Lemma 14.20).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M9FullextraClaim

open QD.Lib.M9FullCore

theorem proof : QD.Endnorm.Stmt → QD.M1Variational.Stmt → QD.M1Walk.Stmt → QD.M2Agreement.Stmt → QD.M2Boxes.Stmt →
    QD.M9Change.Stmt → QD.M9Corrected.Stmt → QD.M9Directions.Stmt → QD.M9Removal.Stmt → QD.M9Tails.Stmt →
    QD.Paramchange.Stmt → QD.M7aBlockNetsClaim.Stmt → QD.M9ChangeformsClaim.Stmt → QD.M9WalkClaim.Stmt →
    QD.PolyinverseClaim.Stmt → QD.M9FullextraClaim.Stmt := by
  intro hEnd _ _ hAgr _ hChg hCor hDir hRem hTails hPar hNet _ hWalk _
  have h : M9Prefix _ := (full_prob hCor hDir hNet).and (full_det hEnd hAgr hRem hTails hChg hPar hWalk)
  refine h.mono fun a b cstar Cpr Cbulk p Cemp hf hPD => ?_
  obtain ⟨⟨Ccor, hP⟩, hD⟩ := hPD
  refine ⟨0, fun N _ => ?_⟩
  obtain ⟨Cfull, q₁₀, hD⟩ := hD Ccor N
  refine ⟨Cfull, fun CG => ?_⟩
  obtain ⟨D₀min, hP⟩ := hP CG
  refine ⟨D₀min, fun D₀ hD₀ => ⟨0, fun Draw hDraw Ca Ce hCe ε hε δ hδ => ?_⟩⟩
  obtain ⟨εc₀, hεc₀, hD⟩ := hD ε hε
  obtain ⟨M₁, hP⟩ := hP D₀ hD₀ Ca Ce hCe εc₀ hεc₀ (max q₁₀ 1) (le_max_right _ _) Draw hDraw δ hδ
  obtain ⟨M₂, hD⟩ := hD εc₀ hεc₀ le_rfl (max q₁₀ 1) (le_max_left _ _) Ca Ce
  refine ⟨max M₁ M₂, fun M hM c hc hdeg Ω mΩ P ℱ W hW j hj hIH Λ n E 𝒢 hdat => ?_⟩
  obtain ⟨⟨a₀, rfl⟩, hn1, hn2, hE, h𝒢, -⟩ := hdat
  have hn1' : lengthJ M p.B j ^ (90 : ℝ) ≤ n := hn1
  have hJ1 : 1 ≤ lengthJ M p.B j := QD.Lib.AdmissibleLength.one_le_lengthJ hf.2.2.2.2.2.2.2.1 M j
  have hℓ : 0 < ellOf (lengthJ M p.B j) := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)
  have hℓm : ellOf (lengthJ M p.B j) ≤ ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num [Numbers.cellExp]))
  have hgr : ∀ x : Fin 3 → ℤ, ∃ 𝒢' : Finpartition (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊),
      IsGridOfLevel (ellOf (lengthJ M p.B j)) _ 𝒢' := fun x =>
    QD.Lib.LevelGrid.exists_isGridOfLevel _ hℓ hℓm
  choose 𝒢s h𝒢s using hgr
  exact hP M (le_of_max_le_left hM) c hc hdeg Ω mΩ P ℱ W hW j hj hIH a₀ n hn1' hn2 E hE 𝒢s (fun x _ => h𝒢s x) _
    fun ω hω => hD M (le_of_max_le_right hM) c hc hdeg j hj a₀ n hn1' hn2 E hE 𝒢 h𝒢 𝒢s (fun x _ => h𝒢s x) Ω W ω hω

end QD.M9FullextraClaim
