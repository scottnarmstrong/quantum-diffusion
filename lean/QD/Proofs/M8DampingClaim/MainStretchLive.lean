module

public import QD.Proofs.M8DampingClaim.MainStretchQ
public import QD.Proofs.M8DampingClaim.MainStretchInt

/-!
# Main part of (13.21): the live facts at a state of the stretch good set

The good set of the stretch stop at the level `v` is `stretchSet` (`goodSet` with `Q₀ ∧ levelQ v`, `Q₀ = stretchQ`). At every
state of it, the selected branch `branchSel` is the upper solution with the bounds of the evolution (`liveAt_branchSel`), and with
the numeric data `StretchNum` of the stretch it carries everything Lemma 7.12 and Lemma 7.13 ask pathwise up to the stop:
`IsUnit (1 - τX⁺⁺S)` (`tau_twoRes_le_half`), `FarCoeffData` (`‖G‖ ≤ η⁻¹ ≤ K`, `‖𝓘‖ ≤ 2` by `norm_traceSolve_le_two_of_liveAt`),
the far blocks with the value `F_c`, the fourth-power bound, the bounded drift (`norm_pairDrift_le`), and the cut bounds of
`FarCut` absorbed in `b_T` (`far_cut_familyVariance_le`, `far_cut_drift_le`).

**Names.**
-/

@[expose] public section

open Set
open scoped Matrix NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.M8Stretch

open QD.Lib.BranchSel

open QD.Lib.BulkHalf

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The numeric data of one stretch** `[s_a, s_b]` at the parameter `z = E' + iη` (all deterministic; see `Numeric*`):
`K` the size bound, `d` the far distance, `n' ≥ 2d + 1` the cutoff scale, `F_c` the far value, `b_T` the tail bound, `R` the
radius, `χ` the cube cutoff. -/
structure StretchNum (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (n : ℕ) (ℓin E' η A' μ R K d Fc n' bT : ℝ)
    (χ : (Fin 3 → ℝ) → ℝ) (qstar : ℕ) (sa sb : ℝ≥0) : Prop where
  one_le_M : 1 ≤ M
  eta_pos : 0 < η
  eta_le : η ≤ 1
  re_le : |E'| ≤ A'
  A_lt : A' < 2
  bulk : 1024 / (4 - A' ^ 2) ≤ ℓin
  ell_pos : 0 < ℓin
  mu_pos : 0 < μ
  mu_le : μ ≤ 1 / 4
  start_le : M8.startTime ℓin ≤ sa
  sa_le : sa ≤ sb
  sb_lt : (sb : ℝ) < 1
  R_pos : 0 < R
  one_le_K : 1 ≤ K
  card_le : (Λ.card : ℝ) ≤ K
  card_dir_le : (Fintype.card (CubeDirection Λ M) : ℝ) ≤ K
  inv_eta_le : η⁻¹ ≤ K
  diam_le : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ K
  cut_le : ∀ v, |1 - χ v| ≤ K
  d_pos : 0 < d
  n'_ge : 2 * d + 1 ≤ n'
  far_le : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb →
    M4.bJump ℓin * M3.jumpDenominators ℓin (heightLength (1 - u) 0) qstar qstar / d ^ qstar ≤ Fc
  Fc_nonneg : 0 ≤ Fc
  var_le : 36 * K ^ 417 * Fc ^ 2 ≤ bT
  drift_le : 86 * K ^ 218 * Fc ≤ bT
  one_le_h : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → 1 ≤ heightLength (1 - u) η
  h_le_two : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) η ≤ 2 * heightLength (1 - sa) η
  h_le_n : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) η ≤ n
  half_le_h : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) η
  log_le : Real.log ((n : ℝ) + M) ≤ R
  h_le_n' : heightLength (1 - sa) η ≤ n'

/-- The good set of the stretch stop at the level `v`. -/
abbrev stretchSet (c : Cond) (sa sb : ℝ≥0) (E' η : ℝ) (n : ℕ) (R μ ℓin d : ℝ) (qstar : ℕ) (v : ℝ) :
    Set (StateSpace Λ M) :=
  goodSet c sa sb E' η n R μ fun u A A₀ g => stretchQ c E' η ℓin d qstar u A A₀ g ∧ levelQ c E' η v u A A₀ g

variable {cstar : ℝ} {c : Cond} {n : ℕ} {ℓin E' η A' μ R K d Fc n' bT : ℝ} {χ : (Fin 3 → ℝ) → ℝ} {qstar : ℕ}
  {sa sb : ℝ≥0}

/-- **The live facts at a state of the stretch good set**, for the selected branch. -/
theorem live_facts (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT χ qstar sa sb) {v u : ℝ}
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
      stretchSet c sa sb E' η n R μ ℓin d qstar v) :
    let g := branchSel (walkMatrix c Λ) u ⟨E', η⟩ A
    let G := shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g
    A.IsHermitian ∧ (sa : ℝ) ≤ u ∧ u ≤ sb ∧ IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g ∧
      IsUnit (1 - ((1 - u : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) ∧
      M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n R μ G g ∧ levelQ c E' η v u A A₀ g ∧
      M3.FourthPowerHyp (M4.upsilonJump ℓin) (heightLength (1 - u) η) G ∧
      FarCoeffData (walkMatrix c Λ) u G K ∧ FarBlocks d Fc G := by
  intro g G
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hM : 0 < M := hn.one_le_M
  have hI := hp.1
  have hu1 : u < 1 := hI.2.trans_lt hn.sb_lt
  have hs : M8.startTime ℓin ≤ u := hn.start_le.trans hI.1
  have hl := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hn.sb_lt.le hp
  have hA := hl.1
  have hlive := hl.2
  obtain ⟨hup, hev, hQ, hlev⟩ := hl.2
  have hη := hn.eta_pos
  obtain ⟨h4, hfar⟩ := hQ hu1
  have hτ : 0 ≤ 1 - u := by linarith
  have hu0 : 0 ≤ u := sa.2.trans hI.1
  have hz : (⟨E', η⟩ : ℂ).re = E' := rfl
  have hzi : (⟨E', η⟩ : ℂ).im = η := rfl
  have hhalf := tau_twoRes_le_half (walk_facts c hc' hdeg).2.2 hτ hn.eta_pos.le
    (distSame_le_of_evolutionCore (by linarith) hev)
    (tau_walkKernel_le (z := ⟨E', η⟩) hn.A_lt hn.re_le hn.eta_pos hn.eta_le hc' hdeg hn.bulk hs hu1.le) hn.mu_le
  have hunit := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) hhalf (by norm_num)).1
  rw [one_smul] at hunit
  have hG : ‖G‖ ≤ K := (norm_shifted_le_inv_im hc' hdeg hA hu1.le hup).trans (by rw [hzi]; exact hn.inv_eta_le)
  have hd : FarCoeffData (walkMatrix c Λ) u G K :=
    { one_le_M := hn.one_le_M, nonneg := (walk_facts c hc' hdeg).1, le_one := (walk_facts c hc' hdeg).2.1,
      norm_S := (walk_facts c hc' hdeg).2.2, tau_nonneg := hτ, tau_le_one := by linarith,
      one_le_K := hn.one_le_K, card_le := hn.card_le, card_dir_le := hn.card_dir_le, norm_G := hG,
      solve := norm_traceSolve_le_two_of_liveAt hc' hdeg hn.A_lt hn.re_le hn.eta_pos hn.eta_le hn.bulk hn.mu_le hs
        hu1.le hlive }
  exact ⟨hA, hI.1, hI.2, hup, hunit, hev, hlev, h4, hd, hfar.mono le_rfl (hn.far_le u hI.1 hI.2)⟩

/-- **The cut coefficients at a live state** are bounded by `b_T`, and the drift of `X` is bounded. -/
theorem live_cut (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT χ qstar sa sb) (hχ : M3.IsCubeCutoff χ) {v u : ℝ}
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
      stretchSet c sa sb E' η n R μ ℓin d qstar v) (i : Fin 3) :
    let G := shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)
    familyVariance (fun ι => cutCoeff (heightLength (1 - u) η) χ n' i (pairNoise (walkMatrix c Λ) u G Gᴴ ι)) ≤ bT ∧
      matOpNorm (cutCoeff (heightLength (1 - u) η) χ n' i (M3.residualDrift (walkMatrix c Λ) u G Gᴴ Finset.univ)) ≤
        bT ∧
      ‖M3.pairDriftOn (walkMatrix c Λ) u G Gᴴ Finset.univ‖ ≤ 60 * K ^ 17 + 9 * K ^ 13 := by
  intro G
  obtain ⟨-, h1, h2, -, -, -, -, -, hd, hfar⟩ := live_facts hstab hc0 hc1 hbox hc hdeg hn hp
  have hh := hn.one_le_h u h1 h2
  refine ⟨(far_cut_familyVariance_le hd hn.Fc_nonneg hn.d_pos.le hfar hh hn.n'_ge hχ hn.cut_le hn.diam_le i).trans
    hn.var_le, (far_cut_drift_le hd hn.Fc_nonneg hn.d_pos.le hfar hh hn.n'_ge hχ hn.cut_le hn.diam_le i).trans
    hn.drift_le, norm_pairDrift_le hd⟩

end QD.M8DampingClaim
