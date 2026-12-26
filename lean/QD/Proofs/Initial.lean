module

public import QD.Proofs.Initial.Assembly
public import QD.Statements.M6.Initial
public import QD.Statements.M1.M1RealChain
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Interp
public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M6.M6Relative
public import QD.Statements.M1.Continuation
public import QD.Statements.M6.Short

/-!
# Proposition 10.3

`QD.Initial.proof` is below.

The deterministic core of Steps 1–2 (proof of Proposition 10.3), the improvement of `X⁺ ≤ C_pos f`:
* `Far`: `∂_u f_{h(u)} ≥ (q h²/4) f` in the far interval and `∫₀ˢ h² f ≤ (4/q) f_s`;
* `Entry`: entry bounds through the walk; Step 2, `far_entry_le`: `|X_s(x,y)| ≤ (4CκC_pos²/q + e) f_s(x,y)`;
* `NearInt`, `Near`: the two time integrals, the split integral, profile bounds;
* `NearEntry`: Step 1, `near_entry_le`: `|Z_s(x,y)| ≤ (e + (1+q)^q (4εR(a+1) + B(2/q)(2C_pr q/a)^q)) f_s(x,y)`.

* `HamVar`: the scalar test `u^*(H_s)_{xy}u' = ∑_ι W_ι(s) c_ι` (`test_sum_direction`), `∑_ι |c_ι|² = M⁻¹S_{xy}‖u‖²‖u'‖²`
  (`sum_normSq_blockTest`).
* `HamNorm`: Step 3 (proof of Proposition 10.3). `ham_norm_bound`:
  `P{∃ s ≤ 1, ‖H_s‖ > 648} ≤ 4|Λ|² e^{-3M}` (inputs `M6MaximumClaim`, `M2NetsClaim` (a), (c)). So take `C_H = 1296`
  (the bound is `C_H/2`, strict). Pieces: `test_tail` (one test, `2e^{-18M}`), `block_le_of_net` (`‖Z‖ ≤ 24`), `net_count_le`.
* `Induction`: `forall_Icc_of_closed_open`, the continuity argument on `[0, T]` (closed step: `Q` on `[0,t)` ⇒ `Q t`;
  open step: `Q` on `[0,t]`, `t < T` ⇒ `Q` on `(t, t+δ)`). Use it with `Q u := Branch u (gp u) ∧ StoppingBounds u`.
* `PoleLimit`: `poleLevel_le_of_tendsto` (the clause `λ_{xy} ≤ C_op` passes to limits of `(G, h)`, via the smooth level
  function and uniqueness of `M6PoleLevelClaim`), `block_le_of_poleLevel` (`λ ≤ C_op ⇒ ‖G_{xy}‖ ≤ C_op p`, §10.2: the
  block clause of `Bounds`).

`QD.Initial.stmt_of_first (h5 : QD.M5Directions.Stmt) (h1 : First) :
QD.Initial.Stmt` in `Initial/Second.lean` (helpers `Initial/SecondDet.lean`), where `First` is the
first conjunct word for word (`first_of_stmt` is `And.left`). 

Inputs: `M6ToStopClaim` clause 2 (start and continuation),
Proposition 5.1, `M6PoleLevelClaim`. `M₀ = max M₁ 17` with `M₁` from `M6ToStopClaim` clause 2; the empty cube (`n = 0`) is handled.

The remaining steps and the assembly: `StrictPos`, `StrictKernel`,
`StrictAux`, `StrictLive`, `StrictGood` (`strict_of_good`), `AssemblyBounds` (`bounds_of_live`), `AssemblyBranch`,
`AssemblyOmega` (`good_path`, `step_constants`, `rep_le`, `large_M`), `UnionNum`, `UnionProb`, `Assembly`
(`first_holds`, the first conjunct). `QD.Initial.proof` below is `stmt_of_first h5 (first_holds …)`. 

Unused inputs: Proposition 10.1 (`QD.Short.Stmt`).
Also unused: `M1RealChain`, `M1Walk`, `M2Interp`, `M2Ito`, `M2Maximal`, `M6Relative`, `Continuation`.
-/

@[expose] public section

namespace QD.Initial

/-- **Proposition 10.3** (§10), from the inputs it uses. -/
theorem proof_core (hMom : QD.M6Moment.Stmt) (hPole : QD.M6Pole.Stmt) (hProf : QD.M6Profiles.Stmt)
    (hRep : QD.M6Repeated.Stmt) (hRows : QD.M6Rows.Stmt) (h5 : QD.M5Directions.Stmt) (hstab : QD.Stability.Stmt)
    (hNets : QD.M2NetsClaim.Stmt) (hDist : QD.M6DistanceClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hMono : QD.M6MonotoneClaim.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) (hRefb : QD.M6RefboundClaim.Stmt)
    (hstop : QD.M6ToStopClaim.Stmt) (hTrace : QD.M6TraceClaim.Stmt) : QD.Initial.Stmt :=
  stmt_of_first h5 (first_holds hTrace hRep hDist hMom hPole hRows hRefb hProf hMono hMax hNets hPL hstop hstab)

/-- **Proposition 10.3** (§10). Proposition 10.1 is unused. -/
theorem proof (_hRC : QD.M1RealChain.Stmt) (_hWalk : QD.M1Walk.Stmt) (_hInterp : QD.M2Interp.Stmt)
    (_hIto : QD.M2Ito.Stmt) (_hMaximal : QD.M2Maximal.Stmt) (hMom : QD.M6Moment.Stmt) (hPole : QD.M6Pole.Stmt)
    (hProf : QD.M6Profiles.Stmt) (_hRel : QD.M6Relative.Stmt) (hRep : QD.M6Repeated.Stmt) (hRows : QD.M6Rows.Stmt)
    (h5 : QD.M5Directions.Stmt) (_hCont : QD.Continuation.Stmt) (_hShort : QD.Short.Stmt) (hstab : QD.Stability.Stmt)
    (hNets : QD.M2NetsClaim.Stmt) (hDist : QD.M6DistanceClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hMono : QD.M6MonotoneClaim.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) (hRefb : QD.M6RefboundClaim.Stmt)
    (hstop : QD.M6ToStopClaim.Stmt) (hTrace : QD.M6TraceClaim.Stmt) : QD.Initial.Stmt :=
  proof_core hMom hPole hProf hRep hRows h5 hstab hNets hDist hMax hMono hPL hRefb hstop hTrace

end QD.Initial
