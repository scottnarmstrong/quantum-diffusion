module

public import QD.Lib.BranchRegularity.Branch
public import QD.Defs.M8.Setup
public import QD.Proofs.M9Transport.Compare
public import QD.Lib.Walk
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Lemma 14.8: the conclusion is a closed condition on the Hermitian matrix

The time normalization (`QD.M9Transport.prob_scaled_eq`, §14.3) transfers probabilities of measurable sets of matrices.
The event of the lemma is `∃ Y` with closed conditions on `(H, Y)`, and `Y` lies in a compact set
(`0 ⪯ Y ⪯ L[Im G]_{QQ} + εP_Q`, `‖G‖ ≤ (Im z)⁻¹`). So on the closed set of Hermitian matrices the event is closed. This is
measurability bookkeeping which the paper leaves implicit.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace QD.M9Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusion of Lemma 14.8 for one matrix `H` (`G₁ = (H - z)⁻¹`), with the constants of the statement. -/
def TransportGood (L ε ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop) (z : ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
    ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent H z) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q - Y).PosSemidef ∧
    ctr / 2 * M * (nobs : ℝ) ^ 3 ≤ (Y.trace).re ∧
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3 ∧
    ((Y * Y).trace).re ≤ L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5 ∧
    (¬ small → M8.BoxDiagBound Cdiag Q Y)

/-- The conditions on `Y` alone. -/
def YClauses (L ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop)
    (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
    ctr / 2 * M * (nobs : ℝ) ^ 3 ≤ (Y.trace).re ∧
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3 ∧
    ((Y * Y).trace).re ≤ L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5 ∧
    (¬ small → M8.BoxDiagBound Cdiag Q Y)

lemma continuous_block (x y : Λ) : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => block Y x y :=
  continuous_pi fun _ => continuous_pi fun _ => (continuous_apply_apply _ _)

lemma isClosed_yClauses (L ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop) :
    IsClosed {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | YClauses L ctr Ctr Cdiag nobs Q small Y} := by
  have hc : Continuous fun Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => orbProjSet M Q * Y * orbProjSet M Q :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h1 := isClosed_eq hc continuous_id
  have h2 := Matrix.posSemidef_is_closed (n := Λ × Fin M) (𝕜 := ℂ)
  have h3 : IsClosed {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ctr / 2 * M * (nobs : ℝ) ^ 3 ≤ (Y.trace).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_id.matrix_trace)
  have h4 : IsClosed {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ |
      ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3} :=
    isClosed_le (continuous_finsetSum _ fun x _ =>
      ((Complex.continuous_re.comp (continuous_block x x).matrix_trace).pow 2)) continuous_const
  have h5 : IsClosed {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ((Y * Y).trace).re ≤ L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.matrix_mul continuous_id).matrix_trace) continuous_const
  have h6 : IsClosed {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ¬ small → M8.BoxDiagBound Cdiag Q Y} := by
    by_cases hs : small
    · simp only [hs, not_true_eq_false, IsEmpty.forall_iff, Set.ofPred_true]
      exact isClosed_univ
    · simp only [hs, not_false_eq_true, forall_const, M8.BoxDiagBound, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (QD.Lib.BranchRegularity.continuous_matOpNorm.comp (continuous_block x x)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

end QD.M9Transport
