module

public import QD.Statements.M3.M3Moment
public import QD.Statements.M3.M3Cutoff
public import QD.Lib.CubeCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Main part of (13.21): the constants of Lemma 7.12 and Lemma 7.13

The constants of the two lemmas depend only on `c_*, a, b` (and, for Lemma 7.12, on `C₀ = 1`; for the `C_200` of
Lemma 7.13, on a fixed cube cutoff `χ`). They are named here (chosen from the existential statements, `Exists.choose`), so
that the stretch bound (`MainStretch`) can state its probability `C n³ e^{-c'w}` and its numeric side conditions with them, and
the union bound can use the same constants before choosing `μ_max` and `M₀`.

**Names.** `momC200`, `momEps` (Lemma 7.12 with `C₀ = 1`) and `momC200_pos`, `momEps_pos`; `cutC`, `cutc`, `cutL`, `cutEps`
(Lemma 7.13) and `cutC_pos`, `cutc_pos`, `two_le_cutL`, `cutEps_pos`; `exists_cubeCutoff`, `stdCutoff`,
`isCubeCutoff_stdCutoff`; `cutC200` (the `C_200` of Lemma 7.13 at `stdCutoff`), `cutC200_pos`.
-/

@[expose] public section

namespace QD.M8DampingClaim

variable {cstar a b : ℝ}

/-- The constant `C_200` of Lemma 7.12 (`C₀ = 1`). -/
noncomputable def momC200 (hmom : QD.M3Moment.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  (hmom cstar hc0 hc1 a b ha hab hb 1 le_rfl).choose

/-- The smallness `ε₂₀` of Lemma 7.12 (`C₀ = 1`). -/
noncomputable def momEps (hmom : QD.M3Moment.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  (hmom cstar hc0 hc1 a b ha hab hb 1 le_rfl).choose_spec.choose

lemma momC200_pos (hmom : QD.M3Moment.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : 0 < momC200 hmom hc0 hc1 ha hab hb :=
  (hmom cstar hc0 hc1 a b ha hab hb 1 le_rfl).choose_spec.choose_spec.1

lemma momEps_pos (hmom : QD.M3Moment.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : 0 < momEps hmom hc0 hc1 ha hab hb :=
  (hmom cstar hc0 hc1 a b ha hab hb 1 le_rfl).choose_spec.choose_spec.2.1

/-- The constant `C` of Lemma 7.13. -/
noncomputable def cutC (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose

/-- The constant `c` of Lemma 7.13. -/
noncomputable def cutc (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose

/-- The threshold `L₀` of Lemma 7.13. -/
noncomputable def cutL (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose

/-- The smallness `ε₂₀` of Lemma 7.13. -/
noncomputable def cutEps (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose

lemma cutC_pos (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : 0 < cutC hcut hc0 hc1 ha hab hb :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose_spec.1

lemma cutc_pos (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : 0 < cutc hcut hc0 hc1 ha hab hb :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose_spec.2.1

lemma cutEps_pos (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : 0 < cutEps hcut hc0 hc1 ha hab hb :=
  (hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1

/-- A cube cutoff exists (a smooth bump equal to one on the unit ball and supported in the ball of radius two of the sup
norm). -/
lemma exists_cubeCutoff : ∃ χ : (Fin 3 → ℝ) → ℝ, M3.IsCubeCutoff χ :=
  QD.Lib.CubeCutoff.exists_cubeCutoff.imp fun _ h => h.1

/-- The fixed cube cutoff of the stretch bound. -/
noncomputable def stdCutoff : (Fin 3 → ℝ) → ℝ :=
  exists_cubeCutoff.choose

lemma isCubeCutoff_stdCutoff : M3.IsCubeCutoff stdCutoff :=
  exists_cubeCutoff.choose_spec

/-- The constant `C_200` of Lemma 7.13 at the cutoff `stdCutoff`. -/
noncomputable def cutC200 (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : ℝ :=
  ((hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2 stdCutoff
    isCubeCutoff_stdCutoff).choose

lemma cutC200_pos (hcut : QD.M3Cutoff.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) : 0 < cutC200 hcut hc0 hc1 ha hab hb :=
  ((hcut cstar hc0 hc1 a b ha hab hb).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2 stdCutoff
    isCubeCutoff_stdCutoff).choose_spec.1

end QD.M8DampingClaim
