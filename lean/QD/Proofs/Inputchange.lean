module

public import QD.Statements.M7.Inputchange
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.M1Sums
public import QD.Statements.M1.M1Two
public import QD.Statements.M2.M2Boxes
public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Statements.M2.M2AnchorFactsClaim
public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Statements.M7.M7bTraceEndsClaim
public import QD.Statements.M1.FormsCompareClaim
public import QD.Proofs.Inputchange.Assemble
public import QD.Proofs.Inputchange.Single
public import QD.Proofs.Inputchange.Zero
public import QD.Proofs.Inputchange.OppBound
public import QD.Proofs.Inputchange.RealClause

/-!
# Proposition 12.3 (Change of the input)

Source: §12.2 (normalized units), proof of Proposition 12.3 (proof). Target `QD.Inputchange.Stmt`;
inputs, in this order: Lemma 5.13, Lemma 5.8, Lemma 5.14, Lemma 6.8, Proposition 5.1, `M1TransfersumsClaim`,
`M2AnchorFactsClaim`, `M7aFourierCutoffClaim`, `M7bTraceEndsClaim`, `FormsCompareClaim`.

The helper files:
* `Lattice.lean`: `card_ball_le`, `sum_exp_le` (`∑_y e^{-κ|x-y|} ≤ (2r+1)³ + |Λ| e^{-κr}`).
* `Decay.lean`: weights `wt κ o`, `wt' κ o`; `norm_conj_sub_le` (conjugation defect of a decaying matrix),
  `inv_entry_le` (decay of an inverse), `row_sum_le`, `col_sum_le`.
* `QD.Lib.ExcessLipschitz` : `abs_excessNorm_sub_le`, `abs_rmsDeviation_sub_le` (step 4).
* `Perturb.lean`: `inv_add_facts` (inverse of `A + D`), `norm_orbDiag_le`, `norm_cplx_mulVec_le`, `norm_mulVec_le_rows`,
  `row_twoRes_le` (`∑_y |𝒳(Z,Z')_{xy}| ≤ ‖Z‖‖Z'‖`), `twoRes_sub`, `shiftedArg_add`.
* `Fixed.lean`: structure `Base` and **`exists_perturbed`** (step 3: existence of the solution at `H + E`, `‖b‖_∞`,
  `‖G'‖ ≤ 2N`, `‖G' - G‖`); also `siteTrace_sub`, `siteTrace_smul`, `trace_diff`, `jac_step`, `norm_siteTraces_le`.
* `Blocks.lean`: `norm_twoRes_apply_le` (`|𝒳(Z,Z')_{xy}| ≤ ‖Z_{xy}‖‖Z'_{yx}‖`), `mul_walk_entry_le` (entries of `YS`),
  `jac_inv_entry_le` (step 2: decay of `(1 - τYS)⁻¹`). The decay of the blocks of `G` is `QD.Lib.BlockDecay.exp_block_le`
  applied to `QD.Lib.ExpConj.proof` (take `b₁ = 2‖H‖`, `QD.Lib.BlockDecay.norm_blockDiagonal_le`).
* `Roots.lean`: `maskBlocks`, `canon`, `piece V ι` (`ι : Λ × Λ`), `sum_piece` (partial sums are masks), `sum_piece_univ`,
  `norm_maskBlocks_le` (`≤ 27‖V‖` for range one), `isHermitian_sum_piece`, `isRangeOne_maskBlocks`, `block_piece_eq_zero`,
  `canon_eq_cases` (step 6, the decomposition).
Further:
* `Conj.lean`: orbital weights `owt`, `owt'`; `offPart`; structure `ConjData Z κ b₁ b₂` with `norm_block_inv_le`
  (`‖(Z⁻¹)_{xy}‖ ≤ 2b₂ e^{-κd}`), `ConjData.norm_jac_sub_le`, `ConjData.jac_rows_le` (step 2, entries and rows of `𝓘`).
  The exponential decay is proved here from the helpers `QD.Lib.ExpConj.norm_conj_sub_le`, `norm_conj_inv_le` only; the
  theorem `QD.Lib.ExpConj.proof` and `QD.Lib.BlockDecay.exp_block_le` are NOT used (`M7aExpConjClaim` is not an input).
* `Setup.lean` (step 0): structure `WalkFacts S` (`walkFacts_walkMatrix`), `tauOf_eq`, `timeOf_le_one`; structure
  `Old H S J z g` (Hermitian, range one, `‖H‖ ≤ J`, solves, `Im z ≥ 0`, `Im g ≥ (2J)⁻¹`, `‖τX⁺⁺S‖ ≤ 1/2`);
  `Old.norm_res_le` (`‖G‖ ≤ 2J³`), `Old.jac`; `radius J = ⌈J^{11}⌉`, `rowBound J ≤ J^{35}`; **`Old.base`** (needs `0 < M`,
  `4000 ≤ J`, `|Λ| ≤ e^{3J}`): the `Base` of `Fixed.lean` with `κ = J^{-9}`.
* `Persist.lean` (step 3 at fixed powers): `Old.perturb`; structure `Strict` (`‖H‖ ≤ J/2`, `Im g ≥ J⁻¹`, `‖τX⁺⁺S‖ ≤ 1/4`);
  **`Strict.perturb`**: `‖E‖J^{100} ≤ 1` gives a solution `g + b` at `H + E`, `‖b‖ ≤ J^{42}‖E‖`, `Old` there, and
  `‖G' - G‖ ≤ J^{50}‖E‖`.
* `Start.lean`: `setup_numbers` (from `IsInitialSetup`: `1 ≤ J^{ν₀} ≤ J/2`, `M ≤ J`, `|Λ| ≤ e^{3J}`),
  `norm_walkKernel_real_le` (`‖K⁺⁺‖ ≤ 8/(4 - A²)` at a real energy, proved directly), **`strict_of_crude`**.
* `Branch.lean`: structure `StartNumbers`; `strict_upper`, `strict_real` (from `InitialEstimateUpper/Real` and uniqueness);
  structure `Moved H V S J z g g'` (`Old` at `H + V`, `‖g' - g‖ ≤ J^{42}‖V‖`, `‖G' - G‖ ≤ J^{50}‖V‖`); `persist_upper`,
  `persist_real` (existence of the new solution and `Moved` for every new solution, given uniqueness for `H + V`).
* `Tails.lean`: `pow_mul_exp_le`, `profile_ge`, `weighted_row_le` (Schur rows with polynomial weights), `Old.conjData`,
  **`Old.block_le`** (`‖G_{xy}‖ ≤ 4J³ e^{-J^{-9} d}`).
* `Single.lean` (step 4): `small_of`, `Moved.block_sub_le`, `Moved.profile_le`, `Moved.imPart_le`,
  `Moved.excess_le`, `Moved.twoResAdj_entry_le`, `Moved.disp_le`, and **`Moved.changes`**: all six clauses of `Changes` at
  `J^{-100}` (needs `4000 ≤ J`, `|Λ| ≤ e^{3J}`, `1 ≤ Cpr q₀ J`, `24(2q₀+2)! ≤ J`, `24·200!·2^{200} ≤ J`,
  `‖V‖J^{2000+18(q₀+1)} ≤ 1`, `0 ≤ Im z ≤ 1/2`). The displacement uses the decay of both `G` and `G'` with polynomial weights
  and Schur's test, so `M7aFourierCutoffClaim` is not needed (it may stay unused).
Further:
* `Zero.lean` (item 1, `M = 0`): `finZero_eq` (`H + V = H`), `eq_zero_of_solves` (`g = 0`),
  `not_isPositiveBranch_finZero` (the real clause is vacuous: `Λ` is a nonempty cube), `isUpperSolution_finZero` (existence);
  **`changes_of_eq`** (the six clauses of `Changes`, same shape as `Moved.changes`, from `H + V = H`, `g' = g`; needs
  `0 < Cpr q₀ J`), `distOpp_self`, `distSame_self`, `profile_nonneg`, `matOpNorm_zero'`.
* `Pairs.lean` : `norm_twoRes_sub_le'`, `Moved.twoRes_sub_le`,
  `Moved.twoRes_adj_sub_le` (`‖𝒳(G₁', G₂'^{(*)}) - 𝒳(G₁, G₂^{(*)})‖ ≤ 4J^{53}‖V‖`, the second term of `distOpp` with
  `τ + ‖Δ‖`), **`Moved.distSame_le`** (both `distSame` clauses, `η ≤ 1`, `‖V‖J^N ≤ 1`, `N ≥ 154`), `pair_small`,
  `Moved.diag_traceGap_le` (first term of `distOpp`: `≤ J^{42}‖V‖`), **`norm_transformT_sub_le`** (`‖T - T'‖ ≤ ‖v - v'‖_∞/c`
  at `Δ = 0` when `Re v_* ≥ c`; `c = √((4-A₀²)/64)` from `QD.Lib.PairBounds.msc_bounds` at `η = 0`, and
  `vStarPair m (conj m) = Im m`). The real `rmsDeviation` clause is `Lipschitz.abs_rmsDeviation_sub_le` applied to the second
  clause of `Changes`.
* `Local.lean`: localization at a root `o`: `OLoc κ o K Y := ‖D̃_o Y D̃_o‖ ≤ K` (orbital), `SLoc` (sites);
  `add`/`sub`/`smul`/`mono`, `mul_left` (with `‖D_o Z D_o⁻¹‖ ≤ L`), `mul_right` (with `‖D_o⁻¹ Z D_o‖ ≤ L`), `SLoc.transpose`,
  `OLoc.block_le`/`SLoc.entry_le` (`≤ K e^{-κ(|x-o|+|y-o|)}`), `SLoc.twoRes_left/right`, and
  `ConjData.norm_owt'_conj_inv_le` (`‖D̃_o⁻¹ G D̃_o‖ ≤ 2b₂`, via the adjoint). 
* `Piece.lean`: `piece_eq_mask`, `block_piece_of_eq`, `owt_piece_owt` (`D̃_u P D̃_u = e^{κ|w-u|} P` for `ι = (u, w)`),
  `piece_eq_zero_of_far`, **`oLoc_piece`** (`OLoc κ ι.1 (e^κ·27‖V‖) (piece V ι)`), **`oLoc_res_piece_res`**
  (`G'(piece V ι)G` localized with `2b₂·e^κ27‖V‖·2b₂`, from `ConjData` of both arguments), `OLoc.siteTrace_le`
  (`|⟨Y⟩ₓ| ≤ K e^{-2κ|x-o|}`).
The localization argument (no volume factor enters any constant):
* `Telescope.lean`: pieces `piece V ι` (`Roots.lean`) in the order of `Fintype.equivFin (Λ × Λ)`; partial sums `E_k` have
  `‖E_k‖ ≤ 27‖V‖`; `Strict.perturb` from the base `H` with `E = E_k` gives `Old (H + E_k)` solutions `g_k` (uniqueness by
  Proposition 5.1 identifies `g_N` with the given new solution) and `‖G_k - G‖ ≤ 27J^{50}‖V‖`.
* `Root.lean` (one step `k → k+1`, `V_k = piece V ι`, root `o = ι.1`, `κ' = J^{-9}/2`): resolvent identity
  `δG = -G_{k+1}V_kG_k + τ G_{k+1} orbDiag(S δg) G_k`, trace `δg = 𝓘ₘ b`, `b = -⟨G_{k+1}V_kG_k⟩ = siteTraces`, with the mixed
  Jacobian `𝓘ₘ = (1 - τ𝒳(G_{k+1}, G_k)S)⁻¹` (`‖τ𝒳(G_{k+1},G_k)S‖ ≤ 1/2 + small` from `Old.jacS` and `norm_twoRes_sub_le'`;
  conjugation defect as in `ConjData.norm_jac_sub_le`, then `QD.Lib.ExpConj.norm_conj_inv_le`). Weighted `ℓ²` for `δg`:
  `‖D_o b‖₂² ≤ K² ∑ₓ e^{-2κ|x-o|} ≤ K²((2r+1)³ + |Λ|e^{-2κr})` (`Lattice.sum_exp_le`, `|⟨Y⟩ₓ| ≤ ‖Y_{xx}‖ ≤ Ke^{-2κ|x-o|}` from
  `OLoc.block_le`), so `|δgₓ| ≤ K'e^{-κ|x-o|}` and `OLoc (κ/2)` of `orbDiag(S δg)`, hence `OLoc (κ/2)` of `δG`
  (`OLoc.mul_left/right` with `norm_owt_conj_inv_le`, `norm_owt'_conj_inv_le`; `‖D̃ V_k D̃‖ ≤ e^{2κ}‖V_k‖`, range one).
  Then `SLoc` of `δX` for every pair (`twoRes_sub`, `SLoc.twoRes_left/right`, adjoints) and of `diag(δv)`.
* `Centred.lean`: `C°(k+1) - C°(k)` and `𝒞(k+1) - 𝒞(k)` as sums of products with one localized factor and decaying factors
  (`T`, `transformS`, `S`, `𝒬` of range `C_grid J`, `X`, the transfer inverses); zero sums of each from Lemma 5.8 (Ward pairs
  at every `k`), resp. `QD.Lib.TransferSums`.
* `Boxes.lean`: split by `M2AnchorFactsClaim` (a),(b) into pairs within `D = J^{11}` of the root (boxes `U_k`, (6.26) with
  overlap `≤ 27(2D+1)³`, `n' = 2D+1`, `r = J/2`, floor `QD.Lib.EnergyForm.isEnergyFloor_cfc`) and the rest (single box `Λ`,
  entries `≤ K e^{-κD}`, `κD = J²/2 ≫ 3J ≥ log|Λ|`); relative norm subadditive.
* `Step.lean`: `arg_step`, `inv_sub_inv`, `res_step`, `trace_step` (`(1 - τ𝒳(G₁,G₀)S)(g₁ - g₀) = -⟨G₁PG₀⟩`), `mixed_jac`
  (the mixed Jacobian is invertible with inverse `≤ 4`), `jac_conj_sub_le`, `ConjData.mono`, `vec_decay`, `walk_vec_decay`,
  `oLoc_orbDiag`.
* `Root.lean`: **`step_loc`** (one piece `P = piece V ι` added: `|δgₓ| ≤ J^{43}‖V‖e^{-J^{-9}|x-ι.1|}`,
  `OLoc (J^{-9}/2) ι.1 (J^{48}‖V‖) δG`).
* `Telescope.lean`: `bonds`, `bondList`, `partSum` (`partSum_length`: `= V`), **`chain`** (solutions `gs k` at every
  `H + E_k`, `gs 0 = g`, `gs N = g'`), **`chain_step`**, `overlap` helpers (`nodup_bondList`, `length_bondList_le`).
* `Ward.lean`: `ward_pair`, **`ward_pair_adj`** (`WardPair` of `(traceGap g₁ (conj g₂), 𝒳(G₁, G₂*))` at one `H`).
* `Boxes.lean`: **`boxes_sum`** (Lemma 6.8 + `M2AnchorFactsClaim` (a),(b): relative norm of a sum of zero-sum matrices
  localized at roots `o i`, boxes of radius `D`, overlap `m`, remainder with a single box `Λ`).
* `Factors.lean`: `CB κ L Y` (conjugation bounded both ways at every root) and its calculus; `cb_of_rows` (Schur),
  `cb_stochastic`, `cb_cellAverage`, `cb_diagonal`, `sLoc_diagonal`, `mulVec_loc`.
* `Centred.lean`: `transformT_sub`, `diag_colsum_sub`, `circ_sub_eq`, **`circ_loc`** (product rule for `δC°`).
* `PairStep.lean`: `OLoc.conjTranspose`, `cb_twoRes`, `Old.res_conj`, `cb_res_pair` (`CB (J^{-9}/2) (8J⁶) 𝒳(G₁,G₂*)`),
  `dX_loc`, `dv_le`, `cellAverage_col_le`.
* `StepCirc.lean`: `cb_walk`, `cb_transformT_sub`, `Old.norm_g_le`, `Old.v_sub_le`, **`step_circ`** (`δC°` of one step is
  `SLoc (J^{-9}/2)` at the root with `4C_c(17C_cJ⁶)⁴·4J^{51}‖V‖`; `C_c` bounds `|τ/(Δ+τv_*)|`, `|α_τ|`).
* `Numbers.lean`: `overlap_le` (`≤ (2D+1)³(2D+3)³`), `sum_numbers` (`D = ⌈J^{11}⌉`, `r = J`: `≤ 10⁷CJ^{152}K`).
* `CircSum.lean`: `circAt`, `circAt_eq`, `hasZeroSums_sub'`, **`circ_sum`**: `‖C°(N) - C°(0)‖_{ℰ_{τ,a}} ≤ C·10⁷J^{152}·K`
  along two chains, given zero sums of every `circAt k`.
* `SumsFacts.lean`: `conj_mk`, **`sums_facts`** (Lemma 5.8 at a pair of solutions at one `H`, via `ward_pair_adj`: zero sums
  of `C°`, and `‖[C - C°]‖ ≤ C₁‖𝒬[v]‖`; for `η ∈ [0,1]`, `m₂` in the `if` form of the statement).
* `PairNumbers.lean`: `pairConst a b = (κ+2)/κ`, `ratio_le`, **`pair_numbers`** (`|τ/(Δ+τv_*)|, |α_τ| ≤ pairConst`,
  `|v_*| ≤ 1`, `|Δ| ≤ 3`, `1 ≤ pairConst`).
* `OppBound.lean`: `conj_msc`, `tauOf_rpow` (`J ≤ τ^{-1/2}`), **`opp_bound`**: `distOpp ≤ C₂J^{227}‖V‖` for
  `z₁ = ⟨E₁,η⟩`, `z₂ = ⟨E₂,η⟩`, `η ∈ [0,1]` (`Δ = specGap ⟨E₁,η⟩ ⟨E₂,-η⟩`, `v_* = vStarPair m₁ (conj m₂)`), from `Strict`
  and `Moved` at both parameters. Covers the upper `distOpp` clause (`conj_mk`, `scStieltjes_conj`) and the real one
  (`η = 0`, `E₁ = E₂ = E`, `specGap ⟨E,0⟩ ⟨E,-0⟩ = 0`, `⟨E,0⟩ = ↑E`). Inputs used so far: Lemma 6.8, `M2AnchorFactsClaim`,
  Lemma 5.8, Proposition 5.1 (in `Branch`).
* `TransferCB.lean`: `defect_mul`, `conj_inv`, **`cb_inv`** (an inverse whose matrix and transpose have conjugation defect
  `≤ 1/(2b)` is `CB κ (2b)`), `walk_facts'`, `defect_walk_mul`, **`transfer_cb`** (`(1 + τX(1-S))⁻¹`, `(1 + τ(1-S)X)⁻¹` are
  `CB κ 4` when their norms are `≤ 2` and `τ(5a + 4κ(c+a)) ≤ 1/4`), `ConjData.conjT`, `Old.defect` (`G`, `G*`: `≤ 32J^{-2}`),
  `Old.twoRes_defect` (`X`, `Xᵀ`: `≤ 64J`).
* `StepReal.lean`: `TSmall S τ X` (`‖τX(1-S)‖, ‖τ(1-S)X‖ ≤ 1/2`), `TSmall.facts`, **`transfer_sub`**
  (`𝓕' - 𝓕 = -τA'⁻¹(X' - X)B⁻¹`), `comparisonC_sub`, `small_numbers`, `Old.transfer_inv_cb`, `cb_transfer`,
  **`step_real`** (`𝒞(k+1) - 𝒞(k)` is `SLoc (J^{-9}/2)` at the root with `21000Cc²J^{63}‖V‖`, `Δ = 0`).
* `RealSum.lean`: **`tele_sum`** (the summation of `circ_sum` for any sequence with zero sums and localized steps),
  `realAt`, `tsmall_of_near`, **`chain_tsmall`** (the transfer inverses persist along the chain from a `1/4` bound at `H`).
* `RealData.lean`: **`real_data`**: `M7.realDataDiff ≤ (Cb·10⁷·21000Cc² + c₁⁻¹ + 16)J^{215}‖V‖` (item 3), from `Strict`,
  `Moved`, the `1/4` bound of `τX(1-S)`, `τ(1-S)X` at `H`, and a hypothesis `hz`: every intermediate `𝒞` has zero sums.
The hypothesis `hz` is supplied by `real_zero_sums` (`RealZero.lean`, from `M1TransfersumsClaim`). The real clauses are proved in
`RealT`, `RealOld`, `RealRecover`, `RelBoth`, `RealCont`, `RealPrep`, `RealStep` and `RealClause`.
Unused inputs: `M7aFourierCutoffClaim`, `M7bTraceEndsClaim`. The assembly is in `Inputchange.lean` (`M = 0` in `Zero.lean`).
The outline below uses `R`-powers; the code uses `J`-powers (`R ≤ J/2`), `κ = J^{-9}`, `r = ⌈J^{11}⌉`.

## Why the proof cannot pass through operator norms alone

`n` is only bounded by `log(n + M) ≤ R = J^{ν₀}`, so `n` is not bounded by any power of `J`, while `‖V‖ ≤ J^{-B₀}` is a fixed power.
Every bound must therefore be polynomial in `J` alone (no factor `n` or `|Λ| = n³`), except in terms that are multiplied by
`e^{-c J^{a}}` with `a > ν₀`, which absorbs any factor `|Λ|^k ≤ e^{3k J^{ν₀}}` (`Lattice.sum_exp_le`). Two places need this:
* the profile and displacement estimates far from the diagonal (proof of Proposition 12.3): the old and the new blocks are each
  exponentially small there (exponential conjugation, `QD.Lib.BlockDecay.exp_block_le`), the difference is not used;
* the relative norms `‖·‖_τ` of `distOpp`, `relError`, `realDataDiff`: the energy form has smallest
  nonzero eigenvalue about `J²/n²`, so the change must be cut into pieces localized near one site or bond ((6.27),
  (6.26)).

## Outline (finite differences instead of derivatives)

The paper integrates derivatives along the segment `H + tV`. Here the same estimates are applied to finite differences, which
needs no smoothness of the branch and gives existence at the end point directly. `B₀ ≥ 10⁶(q₀+201) > 10³³` leaves room for crude
exponents; every constant below is a fixed power of `J`.

0. `Setup.lean`. `J ≥ J₀` gives `R = J^{ν₀} ≤ J^{1/100}`, `|Λ| = n³ ≤ e^{3R}` (`QD.Lib.SiteFacts.card_of_isCubeOfSide`),
   `τ = J^{-2}`. `M = 0` is trivial (all orbital matrices coincide, `H₂ = H`). At an old solution (`QD.M6.InitialEstimateUpper`
   / `InitialEstimateReal` give one; Proposition 5.1 identifies every other with it):
   `‖H‖ ≤ R`; `Im g ≥ R⁻¹` (`QD.Lib.SiteFacts.im_g_bounds`); weight `η + τ S Im g ≥ τ/R`, so `‖G‖ ≤ R J²`
   (`QD.Lib.BlockDecay.norm_shifted_le`); `‖τ X⁺⁺ S‖ ≤ μ + τ‖K⁺⁺‖ ≤ 1/4` from the initial distance `distSame` and
   `‖K⁺⁺‖ ≤ 256/(4 - A²)`, `A = max(|a|, |b|)`: at an upper parameter this is
   `QD.Lib.WalkKernelSame.norm_walkKernel_same_le` (`1/2 ≤ s_J ≤ 1`); at a real energy the same argument with
   `QD.Lib.Moment.mval_facts` at `η = 0` (`mval E 0 = mscBoundary E`), or directly: `K⁺⁺ = (m⁻² - sS)⁻¹`, `0 ⪯ S ⪯ 1`,
   `Im m ≥ c₀`, `|m| ≤ 1` give `|1 - t m²| ≥ 2c₀²` for `t ∈ [0,1]`.
1. `Decay.lean` (done). Exponential conjugation of site matrices: entries `≤ K e^{-β d}` give a small conjugation defect;
   small defects give `|A⁻¹_{xy}| ≤ 2‖A⁻¹‖ e^{-κ d}`; row sums `≤ K((2r+1)³ + |Λ| e^{-κ r})`.
2. `Blocks.lean`. `‖G_{xy}‖ ≤ 2RJ² e^{-β_G d}` with `β_G ≥ J^{-3}` (`exp_block_le`, range one of `H` and of `H + V`);
   `|𝒳(A,B)_{xy}| ≤ ‖A_{xy}‖‖B_{yx}‖`; hence `|(τX⁺⁺S)_{xy}| ≤ J⁴ e^{-2β_G (d-1)}`, and with `κ = J^{-20}`, `r = J^{3.1}`:
   `|𝓘_{xy}| ≤ 3 e^{-κ d}`, `‖𝓘‖_{∞→∞} ≤ J^{61}` (`Decay.inv_entry_le`, `Decay.row_sum_le`, `r' = J^{20.1}`).
3. `Perturb.lean`. Perturbation at a base `(H', g)` with `‖G‖ ≤ N`, `‖P_x G‖, ‖G P_x‖ ≤ N`, `‖𝓘‖_{∞→∞} ≤ K` by a Hermitian
   `E`, `‖E‖ ≤ ε`, `K N⁴ ε` small: the contraction `b ↦ b - 𝓘(g + b - ⟨G(b)⟩)` on `‖b‖_∞ ≤ 4KN²ε` (Mathlib
   `ContractingWith`), `G(b) = (A - E - τ diag(S b))⁻¹`; the Lipschitz constant is `τ‖𝓘‖_{∞→∞}‖𝒳(G(b),G(b')) - X⁺⁺‖_{∞→∞}`,
   bounded with `M7bTraceEndsClaim` and Schur's test. Output: a solution `g'` of `H' + E` with `‖g' - g‖_∞ ≤ 4KN²ε`,
   `‖G' - G‖ ≤ 2N²(ε + τ‖g' - g‖_∞)`, `Im g' ≥ Im g - …`, `1 - τ X'⁺⁺ S` invertible; so `g'` is the upper solution, resp. the
   positive branch, and by Proposition 5.1 it is the only one. NOTE: Proposition 12.1 (`Proofs/Paramchange/Step.lean`,
   `one_step`) contains this argument for `E = (z' - z)·1` with fixed powers of `h`.
4. `Single.lean`. The `Changes` of one parameter from 3 with `E = V`: `|‖H₂‖ - ‖H‖| ≤ ‖V‖`; `‖g' - g‖_∞`; blocks within
   `|x-y|_∞ ≤ J⁵` by `‖G' - G‖` and `p_J ≥ J^{-3-2q₀}/C`, beyond by 2 at both endpoints; imaginary parts by `‖G' - G‖`
   (`QD.Lib.MatImPart`); excesses by `Lipschitz.lean` with `|‖G'_{xx}‖ - ‖G_{xx}‖| ≤ ‖G' - G‖` and
   `|(Im g'_x)⁻¹ - (Im g_x)⁻¹| ≤ 4R²‖g' - g‖_∞`; displacements: smooth cutoff at `J⁵` (`M7aFourierCutoffClaim` with `r = 2J⁵`,
   `ℓ = h`, `k = 200 e_i`) on `X' - X`, `‖X' - X‖ ≤ 2N‖G' - G‖` (`QD.Lib.Approx.norm_twoRes_le_mul`), and beyond `J⁵` the entries
   of `X`, `X'` from 2; at a real parameter also `rmsDeviation` (`Lipschitz.lean`) and `‖T' - T‖ ≤ ‖g' - g‖_∞/v_*`.
5. `Pairs.lean`. `distSame` and the first two terms of `distOpp`: `𝒳` is bilinear, `‖𝒳(A,B)‖ ≤ ‖A‖‖B‖`.
6. `Roots.lean`, `Telescope.lean`. Index the sites and bonds by `ι = Λ × Fin 4` (`(x,0)`: `P_x V P_x`; `(x,j)`: the bond
   `x, x + e_j` with both orientations). `V = ∑_ι V_ι`, each `V_ι` Hermitian with `‖V_ι‖ ≤ 2‖V‖`, and every partial sum has norm
   `≤ 27‖V‖` (`QD.Lib.BlockSchur`, `QD.Lib.SiteBounds.card_supDist_le_one`). Order `ι` by `Fintype.equivFin`; `H_k = H + ∑_{j<k} V_j`.
   By 3 (from the base `H`) every `H_k` has its solution `g_k` with the base bounds doubled; by 3 again (from the base `H_k`)
   consecutive solutions differ by `O(J^{a}‖V_k‖)` in `‖·‖_∞` and in operator norm. The finite-difference identity
   `(1 - τ𝒳(G_{k+1}, G_k) S)(g_{k+1} - g_k) = -⟨G_{k+1} V_k G_k⟩` and 1-2 give the localization: every entry of
   `g_{k+1} - g_k`, `G_{k+1} - G_k` (blocks), `X_{k+1} - X_k` with an index at distance `≥ D = J^{30}` from the root is at most
   `|Λ|^4 J^{a} e^{-J^{-20} D / 4}‖V‖`.
7. `Centred.lean`. `D_k = C°(k+1) - C°(k)` (opposite pair, Lemma 5.8: both have zero sums, so `D_k` has) and, at a real
   parameter, `𝒞(k+1) - 𝒞(k)` (zero sums by `QD.Lib.TransferSums`; the two inverses of the transfer decay by 1 since
   `‖τX⁺(1 - S)‖ ≤ τ + Cμ₀ < 1/2`, Lemma 5.13): `‖D_k‖ ≤ J^{a}‖V‖`, and entries with an index far from the root are tiny
   (products of factors of range `≤ C_grid J`: `S`, `𝒬`, `T`, `transformS`, with the decaying `X`, `𝓘`, inverses).
8. `Boxes.lean`. `D_k = anchoredPart D_k o_k univ` (`M2AnchorFactsClaim` (a)) splits into the part with both indices in the box
   `U_k` of radius `D` around the root and the rest; (6.26) (Lemma 6.8, boxes `U_k ∩ Λ`, overlap `≤ 4(2D+1)³`,
   `n' = 2D+1`, `r = J/2`, energy floor `QD.Lib.EnergyForm.isEnergyFloor_cfc`) bounds the first sum, and (6.26) with the
   single box `Λ` bounds each remainder (`|Λ|²` entries, each tiny). Result: `‖∑_k D_k‖_τ ≤ J^{a}‖V‖ ≤ J^{-100}/C`.
9. Assembly. Upper parameters: `distOpp` = 5 + (8 for `C°`) + (Lemma 5.8: `C - C°` changes by `C‖𝒬(v' - v)‖`). Real
   parameter: `realDataDiff` from 8 and 4; `relError` both ways by `FormsCompareClaim` (`dT = ‖T' - T‖`); `IsUnit T'` from
   `‖T' - 1‖ < 1`; the transfer inverses by Lemma 5.13; the continuation `𝓕` by Lemma 5.14 (`s = s_J`, `s' = 1 - τ'`),
   whose right side is the relative change of `𝒞` (8) and `‖T - T'‖` (4).

`μ₀` is chosen after `q₀` only (from the `c₀` of Lemma 5.13, Lemma 5.14, the bulk constants of `[a, b]`); `J₀` after `ν₀`
and `B₀`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open QD.Inputchange QD.Lib.ExcessLipschitz in
/-- **Proposition 12.3**, from its ten inputs (`M7aFourierCutoffClaim`, `M7bTraceEndsClaim` unused). -/
theorem QD.Inputchange.proof : QD.M1Recover.Stmt → QD.M1Sums.Stmt → QD.M1Two.Stmt → QD.M2Boxes.Stmt →
    QD.Stability.Stmt → QD.M1TransfersumsClaim.Stmt → QD.M2AnchorFactsClaim.Stmt → QD.M7aFourierCutoffClaim.Stmt →
    QD.M7bTraceEndsClaim.Stmt → QD.FormsCompareClaim.Stmt → QD.Inputchange.Stmt := by
  intro hR hSums hTwo hB hStab hTS hA _ _ hF cstar hc0 hc a b ha hab hb Cpr hCpr Cgrid _ Cemp _
  obtain ⟨C₂, -, hopp⟩ := opp_bound hB hA hSums hc0 hc ha hab hb
  obtain ⟨μ₂, C, L, hμ₂, hC, -, hreal⟩ := real_clause hR hTwo hB hA hTS hF hc0 hc ha hab hb
  refine ⟨0, fun qStar _ _ => ⟨0, fun _ _ _ q₀ hq₀ => ⟨min (1 / 8) μ₂, lt_min (by norm_num) hμ₂,
    (min_le_left _ _).trans (by norm_num), fun ν₀ _ _ B₀ hB₀ =>
      ⟨C, bigJ q₀ (max (8 * bulkConst a b) (max (2 * Cgrid) (max C₂ L))), hC,
        fun M J hJ n hset Λ hΛ c hcs hdeg 𝒢 hgd μ hμ hμ₀ H V hVh hVr hV => ?_⟩⟩⟩⟩
  dsimp only
  obtain ⟨hJ8, hJk, hJd, hKJ, hV27, hVq, hV227, hV215⟩ := large_facts (x := ‖V‖) hJ hB₀ (norm_nonneg V) hV
  have h8b : 8 * bulkConst a b ≤ J := (le_max_left _ _).trans hKJ
  have h2g : 2 * Cgrid ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hKJ)
  have hC₂J : C₂ ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKJ))
  have hLJ : L ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKJ))
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hnJ : J ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 90 by norm_num)
    rw [Real.rpow_one] at h
    exact h.trans hset.2.2.2.1
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hq1 : (1 : ℝ) ≤ q₀ := by
    have h := (Nat.cast_nonneg qStar : (0 : ℝ) ≤ qStar)
    norm_num at hq₀
    linarith
  have hq : 1 ≤ Cpr * q₀ * J := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpr hq1) hJ1
  obtain ⟨hR1, hRJ, -, hcard⟩ := setup_numbers hset (by linarith) hΛ
  obtain ⟨hg1, hg2⟩ := grid_facts hJ1 h2g hgd
  have hμ2 : μ ≤ μ₂ := hμ₀.trans (min_le_right _ _)
  have hN : StartNumbers J ν₀ μ (bulkConst a b) := start_facts (by linarith) (hμ₀.trans (min_le_left _ _)) h8b hR1 hRJ
  have hV100 : ‖V‖ * J ^ 100 ≤ 1 := by
    have := mul_nonneg (norm_nonneg V) (pow_nonneg hJ0.le 100)
    linarith [show 27 * ‖V‖ * J ^ 100 = 27 * (‖V‖ * J ^ 100) by ring]
  have hS : WalkFacts (walkMatrix c Λ) := walkFacts_walkMatrix (fun x j => hc0.le.trans (hcs x j)) hdeg
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · -- no orbitals
    have hH : H + V = H := finZero_eq _ _
    refine ⟨fun η _ U _ _ _ hI => ?_, fun E _ hI => ?_⟩
    · obtain ⟨g₀, hsol, -⟩ := hI.2.2
      refine ⟨fun z hz => ⟨g₀ z, isUpperSolution_finZero (hsol z hz)⟩, fun gU gU' hg hg' => ?_⟩
      have e : ∀ z ∈ U, gU' z = gU z := fun z hz =>
        (eq_zero_of_solves (hg' z hz).2.1).trans (eq_zero_of_solves (hg z hz).2.1).symm
      refine ⟨fun z hz => changes_of_eq hH (e z hz) hJ0 (by linarith) Cemp _, fun z₁ h₁ z₂ h₂ => ?_⟩
      rw [hH, e z₁ h₁, e z₂ h₂, distOpp_self, distSame_self]
      exact ⟨zero_le, Real.rpow_nonneg hJ0.le _⟩
    · obtain ⟨g₀, hbr, -⟩ := hI.2.2
      have : Nonempty Λ := Fintype.card_pos_iff.1 (by
        rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
        exact pow_pos hn1 3)
      exact absurd hbr not_isPositiveBranch_finZero
  refine ⟨fun η hη U hU hUim hUre hI => ?_, fun E hE hI => ?_⟩
  · -- upper parameters
    have h10 : J ^ (-10 : ℝ) ≤ 1 / 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 (show (-10 : ℝ) ≤ -1 by norm_num)).trans ?_
      rw [Real.rpow_neg_one, inv_le_comm₀ hJ0 (by norm_num)]
      linarith
    have hzim : ∀ z ∈ U, 0 < z.im ∧ z.im ≤ 1 / 2 := by
      obtain ⟨-, η', -, hη', hU', -⟩ := hU
      exact fun z hz => ⟨by rw [hUim z hz]; exact hη, by rw [hU' z hz]; exact hη'.trans h10⟩
    have key := fun z (hz : z ∈ U) => upper_moved hStab hc0 hc ha hab hb hΛ hn1 hcs hdeg hM (by linarith) hcard hI hN
      hVh hVr hV100 hz (hzim z hz).1 ((hzim z hz).2.trans (by norm_num)) (hUre z hz)
    refine ⟨fun z hz => (key z hz).1, fun gU gU' hg hg' => ?_⟩
    have km := fun z (hz : z ∈ U) => (key z hz).2 _ _ (hg z hz) (hg' z hz)
    refine ⟨fun z hz => (km z hz).2.changes (km z hz).1.old hS (by linarith) hcard hq hJk hJd hVq (hzim z hz).1.le
      (hzim z hz).2 Cemp _, fun z₁ h₁ z₂ h₂ => ⟨?_, ?_⟩⟩
    · obtain ⟨st₁, mv₁⟩ := km z₁ h₁
      obtain ⟨st₂, mv₂⟩ := km z₂ h₂
      have hη1 : η ≤ 1 := by linarith [hUim z₁ h₁ ▸ (hzim z₁ h₁).2]
      have hE₁ := hUre z₁ h₁
      have hE₂ := hUre z₂ h₂
      obtain ⟨E₁, rfl⟩ : ∃ E₁ : ℝ, z₁ = ⟨E₁, η⟩ := ⟨z₁.re, Complex.ext rfl (hUim z₁ h₁)⟩
      obtain ⟨E₂, rfl⟩ : ∃ E₂ : ℝ, z₂ = ⟨E₂, η⟩ := ⟨z₂.re, Complex.ext rfl (hUim z₂ h₂)⟩
      have h := hopp n Λ hΛ c hcs hdeg 𝒢 hM hJ8 hcard hnJ hg1 hg2 hVh hVr hV27 hE₁ hE₂ hη.le hη1
        (ite_eq_left hη).symm (ite_eq_left hη).symm st₁ st₂ mv₁ mv₂
      rw [QD.Lib.Semicircle.scStieltjes_conj, conj_mk]
      exact h.trans (ENNReal.ofReal_le_ofReal (hV227 C₂ hC₂J))
    · have hη1 : η ≤ 1 := by linarith [hUim z₁ h₁ ▸ (hzim z₁ h₁).2]
      exact Moved.distSame_le hM hS (by linarith) (km z₁ h₁).1.old (km z₁ h₁).2 (km z₂ h₂).2 hη.le hη1 hVq
        (by omega)
  · -- a real parameter
    obtain ⟨hex, hall⟩ := real_moved hStab hc0 hc ha hab hb hΛ hn1 hcs hdeg hM (by linarith) hcard hI hN hVh hVr hV100 hE
    refine ⟨hex, fun g g' hg hg' => ?_⟩
    obtain ⟨st, mv, hU, hrel, hrms⟩ := hall g g' hg hg'
    have hch := mv.changes st.old hS (by linarith) hcard hq hJk hJd hVq (by simp) (by simp) Cemp
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E)))
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hreal n Λ hΛ c hcs hdeg 𝒢 hM hJ8 hcard hnJ hg1 hg2 hVh hVr hV27
      (hV215 L hLJ) hE hμ.le hμ2 st mv hU hrel hrms
    have h := hopp n Λ hΛ c hcs hdeg 𝒢 hM hJ8 hcard hnJ hg1 hg2 hVh hVr hV27 hE hE le_rfl zero_le_one
      (ite_eq_right (lt_irrefl 0)).symm (ite_eq_right (lt_irrefl 0)).symm st st mv mv
    have h0 : specGap (⟨E, 0⟩ : ℂ) ⟨E, -0⟩ = 0 := by simp [specGap]
    rw [h0] at h
    exact ⟨hch, r1, r2, r3, r4, fun Q _ => abs_rmsDeviation_sub_le Q _ (Real.rpow_nonneg hJ0.le _) hch.2.1,
      h.trans (ENNReal.ofReal_le_ofReal (hV227 C₂ hC₂J)),
      Moved.distSame_le hM hS (by linarith) st.old mv mv le_rfl zero_le_one hVq (by omega), r5, r6⟩
