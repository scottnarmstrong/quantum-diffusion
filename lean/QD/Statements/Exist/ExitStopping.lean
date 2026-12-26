module

public import QD.Defs.M4.Bounds
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Claim `ExitStopping` (exit times are stopping times): the exact statement: "Exit times are stopping times
(right-continuous filtration)", Definition 8.10).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace QD.ExitStopping

/-- **Claim `ExitStopping`**, Definition 8.10, §8.2 (Definition 8.10): "We stop at the infimum of the times in
`[s_in, s_fin]` at which one of the bounds … fails … The exit time `s_ex` is this infimum capped at `s_fin`, with `inf ∅ = +∞`. At
a correction we test the value after the jump … The test maxima are continuous between the finitely many changes of data and
tests, by compactness of the unit spheres. Testing for strict violations at rational times on these intervals and separately at
their endpoints gives a stopping time in the right-continuous filtration." With §11.2 (C3's common
stop `σ`, "the first contact with one of the following bounds … Within each interval the maxima in the tests are continuous") and
§13.2 (§13: "stop at the first time, including either side of a correction, at which one of the
following bounds reaches its threshold or is violated").

The paper's argument is generic in the tested quantities, and so is the statement: the quantities form one process `X` with values
in a metric space `E` (Borel), adapted to the filtration `ℱ` of the Brownian family; a bound fails when `X` enters the failure set.
Neither completeness nor right-continuity of `ℱ` is available from the definitions (`QD.IsBrownianFamily` asks neither, and
`QD.Background.BrownianRightCont.Stmt` passes to `ℱ.rightCont` without completion); the paper asks neither, and states the
conclusion for the right-continuous filtration `ℱ.rightCont` (Mathlib's `Filtration.rightCont`).

Clause map (paper clause; Lean form; difference and reason):
* "the infimum of the times in `[s_in, s_fin]` at which one of the bounds fails … capped at `s_fin`": `QD.M4.exitTime s_in s_fin
  ok` with `ok t` the statement that the bounds hold at `t` (used by Proposition 8.11, Proposition 5.9); as a time
  in `ℝ≥0` (it lies in `[s_in, s_fin]`), read in `WithTop ℝ≥0` as Mathlib's stopping times are.
* (1) Definition 8.10, C1 and C3 (C3's `σ` is assembled from `QD.M4.exitTime`, `QD.FContinuation.Stmt`): "strict violations" — the
  failure
  set `O` is open (a quantity strictly above its threshold); "at a correction we test the value after the jump", "continuous between
  the finitely many changes": the paths of `X` are right-continuous on `[s_in, s_fin)` (this is all the argument uses; continuity
  between the changes is stronger). Conclusion: a stopping time of `ℱ.rightCont`.
* (2) §13 ("reaches its threshold or is violated", "including either side of a correction") and C3's "first contact": the
  failure set `F` is closed; the data and tests change at finitely many deterministic times `T` (the correction times, the doubling
  times of the boxes); between them the paths are continuous (right-continuous on `[s_in, s_fin)`, left-continuous at the other
  times of `(s_in, s_fin]`); at a time of `T` both the value after the jump `X_t` and the left limit `XL_t` (an `ℱ_t`-measurable
  process, the limit of `X_u` as `u ↑ t`) are tested. Conclusion: a stopping time of `ℱ` itself (hence of `ℱ.rightCont`).

Not vacuous: constant processes satisfy the hypotheses.

Uses: every statement that takes a stopping time `σ` with `IsStoppingTime` and whose users set `σ` to an exit time: Lemma 7.12,
`M3MomentconsClaim`, Lemma 7.13, the increment predicates of §7 ("a stopping time of the
RIGHT-CONTINUOUS filtration: that is all the exit time gives"), Proposition 8.11, Proposition 5.9, and the stopping of §13
(Proposition 13.2). They are used with `ℱ.rightCont`, for which the Brownian family stays Brownian
(`QD.Background.BrownianRightCont`).

Words of the justification: (1) `{τ < t} = ⋃_{q ∈ ℚ ∩ [s_in, t)} {X_q ∈ O}` by right-continuity and openness, so `τ` is an
optional time, a stopping time of `ℱ_{t+}`; (2) on each compact piece of an interval of continuity the hitting of the closed set is
`inf_q dist(X_q, F) = 0` over rationals and endpoints, the left limits at the finitely many times of `T` are tested separately, and
the infimum is attained (right-continuity, closedness). -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (E : Type) [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (X : ℝ≥0 → Ω → E) (sIn sFin : ℝ≥0), sIn ≤ sFin → (∀ t, Measurable[ℱ t] (X t)) →
    (∀ ω (t : ℝ≥0), sIn ≤ t → t < sFin → ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) →
    -- (1) strict violations (open failure set): a stopping time of the right-continuous filtration
    (∀ O : Set E, IsOpen O →
      IsStoppingTime ℱ.rightCont
        (fun ω => ((M4.exitTime sIn sFin (fun t : ℝ => X t.toNNReal ω ∉ O)).toNNReal : WithTop ℝ≥0))) ∧
    -- (2) thresholds reached (closed failure set), finitely many deterministic changes, both sides tested there
    ∀ (F : Set E) (T : Finset ℝ≥0) (XL : ℝ≥0 → Ω → E), IsClosed F → (∀ t, Measurable[ℱ t] (XL t)) →
      (∀ ω (t : ℝ≥0), sIn < t → t ≤ sFin → t ∉ T → ContinuousWithinAt (fun u => X u ω) (Set.Iic t) t) →
      (∀ ω (t : ℝ≥0), t ∈ T → sIn < t → t ≤ sFin → Tendsto (fun u => X u ω) (𝓝[<] t) (𝓝 (XL t ω))) →
      IsStoppingTime ℱ
        (fun ω => ((M4.exitTime sIn sFin (fun t : ℝ =>
          X t.toNNReal ω ∉ F ∧ (t.toNNReal ∈ T → sIn < t.toNNReal → XL t.toNNReal ω ∉ F))).toNNReal : WithTop ℝ≥0))

end QD.ExitStopping
