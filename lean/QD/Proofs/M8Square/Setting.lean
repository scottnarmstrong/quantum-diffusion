module

public import QD.Proofs.M8Square.ChainBound
public import QD.Proofs.M8Square.StretchPack
public import QD.Statements.M8.M8Square

/-!
# Lemma 13.10, item (9): the data of the statement, bundled

`Det` bundles the constants and the deterministic data of `QD.M8Square.Stmt` (from `c_*` to `𝒢`), `Setting d` its
probabilistic data (from `Ω` to the correction rule). On a setting: the conditioned law `P'`, the paths, the reached sides,
the hypothesis on the last reached side `pst` (`PstSpec`) and the stopped value `fval` (the statement's `f`), all written
exactly as the statement's `let`s, so that they unfold to them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Square

/-- The constants and deterministic data of the statement. -/
structure Det where
  cstar : ℝ
  a : ℝ
  b : ℝ
  Cpr : ℝ
  c₁ : ℝ
  C₁ : ℝ
  μ : ℝ
  μ₀ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  Cvol : ℝ
  qpol : ℕ
  qStar : ℕ
  qin : ℕ
  cbox : ℝ
  Cgrid : ℝ
  C : ℝ
  M : ℕ
  Θ : ℝ
  ℓ : ℝ
  E : ℝ
  Λ : Finset (Fin 3 → ℤ)
  ne : Nonempty Λ
  Λobs : Finset (Fin 3 → ℤ)
  c : Cond
  𝒢 : Finpartition Λ

attribute [instance] Det.ne

namespace Det

variable (d : Det)

/-- `ℓ_in`. -/
noncomputable abbrev ℓin : ℝ := M8.ellIn d.M d.Θ
/-- `S`. -/
noncomputable abbrev S : Matrix d.Λ d.Λ ℝ := walkMatrix d.c d.Λ
/-- `𝒬`. -/
noncomputable abbrev 𝒬 : Matrix d.Λ d.Λ ℂ := cellAverage d.𝒢
/-- `s₀`. -/
noncomputable abbrev s₀ : ℝ := M8.startTime d.ℓin
/-- `s_fin`. -/
noncomputable abbrev sFin : ℝ := M8.finTime d.ℓ
/-- `j_fin`. -/
noncomputable abbrev jfin : ℕ := M8.jFin d.ℓ d.ℓin
/-- `n_obs` as a real number. -/
noncomputable abbrev nobs : ℝ := (M8.nObs d.M d.Θ d.cbox : ℝ)
/-- The bound `C R⁸ n_obs⁵` of the statement. -/
noncomputable abbrev Tgt : ℝ := d.C * M8.radius d.ℓin ^ (8 : ℕ) * d.nobs ^ (5 : ℕ)

end Det

/-- The probabilistic data of the statement. -/
structure Setting (d : Det) : Type 1 where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  ℱ : Filtration ℝ≥0 mΩ
  W : LatticeDirection d.M → ℝ≥0 → Ω → ℝ
  hW : IsBrownianFamily P ℱ W
  sF : ℝ≥0
  hsF : (sF : ℝ) = M8.finTime d.ℓ
  F : Set Ω
  hFm : MeasurableSet F
  hPF : P F ≠ 0
  ℱ' : Filtration ℝ≥0 mΩ
  What : LatticeDirection d.M → ℝ≥0 → Ω → ℝ
  Hdot : ℝ → Ω → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ
  hLaw : M8.IsLawDrift P[|F] ℱ ℱ' (walkMatrix d.c d.Λ) W What Hdot sF
  g₀ : Ω → ℕ → d.Λ → ℂ
  Ytilde : Ω → ℝ → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ
  hY : ∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))
  hrule : ∀ ω, M8.IsCorrectionRule (walkMatrix d.c d.Λ) (cellAverage d.𝒢) d.Cpr d.qin d.μ₀ d.μ d.E d.ℓ
    (M8.ellIn d.M d.Θ) d.Λobs d.qpol d.qStar d.c₁ d.C₁ (fun s => hermitianBM (walkMatrix d.c d.Λ) What s.toNNReal ω)
    (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)

attribute [instance] Setting.mΩ

namespace Setting

variable {d : Det} (X : Setting d)

/-- The conditioned law `P'`. -/
noncomputable abbrev P' : Measure X.Ω := X.P[|X.F]

/-- The path `Ĥ`. -/
noncomputable abbrev Hhat : X.Ω → ℝ → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ :=
  fun ω s => hermitianBM (walkMatrix d.c d.Λ) X.What s.toNNReal ω

/-- The left side of `t` is reached. -/
abbrev RL : X.Ω → ℝ → Prop := fun ω t =>
  M8.IsReachedLeft (walkMatrix d.c d.Λ) (cellAverage d.𝒢) d.Cpr d.qin d.μ₀ d.μ d.E d.ℓ (M8.ellIn d.M d.Θ) d.Λobs d.qpol
    d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) t

/-- The right side of `t` is reached. -/
abbrev RR : X.Ω → ℝ → Prop := fun ω t =>
  M8.IsReachedRight (walkMatrix d.c d.Λ) (cellAverage d.𝒢) d.Cpr d.qin d.μ₀ d.μ d.E d.ℓ (M8.ellIn d.M d.Θ) d.Λobs d.qpol
    d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) t

/-- The side `(t, side)` is reached. -/
abbrev Reached : X.Ω → ℝ → Bool → Prop := fun ω t side => if side = true then X.RR ω t else X.RL ω t

/-- The input at the side `(t, side)`. -/
noncomputable abbrev Hside : X.Ω → ℝ → Bool → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ := fun ω t side =>
  if side = true then M8.comparisonPath d.ℓ (M8.ellIn d.M d.Θ) (X.Hhat ω) (X.Ytilde ω) t
  else M8.comparisonPathLeft d.ℓ (M8.ellIn d.M d.Θ) (X.Hhat ω) (X.Ytilde ω) t

/-- The statement's hypothesis on the last reached side `pst` and the upper solution `gst` there. -/
def PstSpec (j : ℕ) (s : ℝ) (side : Bool) (pst : X.Ω → ℝ × Bool) (gst : X.Ω → d.Λ → ℂ) : Prop :=
  ∀ ω, X.RL ω (M8.startTime (M8.ellIn d.M d.Θ)) →
    (fun p q : ℝ × Bool => p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 = true → q.2 = true))) (pst ω) (s, side) ∧
    M8.startTime (M8.ellIn d.M d.Θ) ≤ (pst ω).1 ∧ X.Reached ω (pst ω).1 (pst ω).2 ∧
    (∀ q : ℝ × Bool, (fun p q : ℝ × Bool => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true)) (pst ω) q →
      (fun p q : ℝ × Bool => p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 = true → q.2 = true))) q (s, side) →
      ¬ X.Reached ω q.1 q.2) ∧
    IsUpperSolution (X.Hside ω (pst ω).1 (pst ω).2) (walkMatrix d.c d.Λ) (pst ω).1 (M8.param d.E d.ℓ j) (gst ω)

/-- The statement's stopped value `f` (zero on failed initialization). -/
noncomputable def fval (j : ℕ) (pst : X.Ω → ℝ × Bool) (gst : X.Ω → d.Λ → ℂ) : X.Ω → ℝ :=
  Set.indicator {ω | X.RL ω (M8.startTime (M8.ellIn d.M d.Θ))} fun ω =>
    M8.boxdataMass d.Λobs (shiftedResolvent (X.Hside ω (pst ω).1 (pst ω).2) (walkMatrix d.c d.Λ) (pst ω).1
      (M8.param d.E d.ℓ j) (gst ω)) +
    M8.boxdataQf (heightLength (1 - (pst ω).1) (M8.eta d.ℓ j)) d.Λobs
      (shiftedResolvent (X.Hside ω (pst ω).1 (pst ω).2) (walkMatrix d.c d.Λ) (pst ω).1 (M8.param d.E d.ℓ j) (gst ω))

lemma isProbabilityMeasure_P' : IsProbabilityMeasure X.P' := by
  have := X.hW.1
  exact cond_isProbabilityMeasure X.hPF

end Setting

end QD.M8Square
