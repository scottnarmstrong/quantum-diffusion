module

public import QD.Proofs.M8Tail.LiveSet
public import QD.Proofs.M8Tail.FlatInput
public import QD.Lib.M6Path
public import QD.Lib.BranchRegularity.PathRight
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The state on a continuous stretch and its trace field (proof of Lemma 13.9)

On a stretch from `c`, the input is `H_b + Ĥ_u - Ĥ_c` (`H_b` the input at `c`, known at `c`), and the state for the exit time is
`(u, H_b + Ĥ_u - Ĥ_c, H_r)` (`stretchState`), `H_r` a reference input known at `c`. It is adapted from `c` on
(`measurable_stretchState`), Hermitian if `H_b` is, and continuous along a path with continuous Brownian motions.

The trace field `stretchBranch` is a branch (`BranchAt`: upper solution with `1 - τX⁺⁺S` invertible) chosen at the states of a set
`F` all of whose states have one, and the flat upper solution of `flat_upper` elsewhere. The flat one is used only at the start
of a stretch whose start is not live, where the input is replaced by `Re z` and the stretch is stopped at once.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

/-- Complex matrices with finite index types are second countable (the topology is the product topology). -/
instance secondCountable_matrix {m n : Type*} [Finite m] [Finite n] : SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*}

/-- The state `(u, H_b + Ĥ_u - Ĥ_c, H_r)` on a stretch from `c`. -/
noncomputable def stretchState (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (c : ℝ≥0)
    (Hb Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u : ℝ≥0) (ω : Ω) : LiveState Λ M :=
  ((u : ℝ), Hb ω + (hermitianBM S W u ω - hermitianBM S W c ω), Hr ω)

/-- `g` is a branch at the state `p`: the upper solution of its input, with `1 - τX⁺⁺S` invertible. -/
def BranchAt (S : Matrix Λ Λ ℝ) (z : ℂ) (p : LiveState Λ M) (g : Λ → ℂ) : Prop :=
  IsUpperSolution p.2.1 S p.1 z g ∧ IsUnit (1 - ((1 - p.1 : ℝ) : ℂ) •
    (twoRes (shiftedResolvent p.2.1 S p.1 z g) (shiftedResolvent p.2.1 S p.1 z g) * cplx S))

open Classical in
/-- The trace field: a chosen branch at the states of `F`, the flat upper solution elsewhere. -/
noncomputable def stretchBranch (S : Matrix Λ Λ ℝ) (z : ℂ) (F : Set (LiveState Λ M))
    (hbr : ∀ p ∈ F, ∃ g, BranchAt S z p g) (p : LiveState Λ M) : Λ → ℂ :=
  if h : p ∈ F then Classical.choose (hbr p h) else fun _ => Complex.I * flatLen z.im (1 - p.1)

lemma stretchBranch_mem {S : Matrix Λ Λ ℝ} {z : ℂ} {F : Set (LiveState Λ M)} (hbr : ∀ p ∈ F, ∃ g, BranchAt S z p g)
    {p : LiveState Λ M} (hp : p ∈ F) : BranchAt S z p (stretchBranch S z F hbr p) := by
  simp only [stretchBranch, hp, ↓reduceDIte]
  exact Classical.choose_spec (hbr p hp)

/-- At the flat input `Re z` the trace field is a branch (chosen or flat). -/
lemma stretchBranch_flat (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {z : ℂ}
    (him : 0 < z.im) {F : Set (LiveState Λ M)} (hbr : ∀ p ∈ F, ∃ g, BranchAt (walkMatrix cf Λ) z p g)
    {p : LiveState Λ M} (hH : p.2.1 = (z.re : ℂ) • 1) (ht : p.1 ≤ 1) :
    BranchAt (walkMatrix cf Λ) z p (stretchBranch (walkMatrix cf Λ) z F hbr p) := by
  by_cases hp : p ∈ F
  · exact stretchBranch_mem hbr hp
  simp only [stretchBranch, hp, ↓reduceDIte]
  obtain ⟨-, h1, h2⟩ := flat_upper (Λ := Λ) hM hcf hdeg him ht
  unfold BranchAt
  rw [hH]
  exact ⟨h1, h2⟩

variable {S : Matrix Λ Λ ℝ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

lemma measurable_hermitianBM {m : MeasurableSpace Ω} {u : ℝ≥0} (hW : ∀ ι, Measurable[m] (W ι u)) :
    Measurable[m] (hermitianBM S W u) := by
  have h : Measurable[m] (QD.Lib.M6Path.coords (Λ := Λ) W u) := Measurable.of_eval fun ι => hW ι.toLattice
  exact (QD.Lib.M6Path.continuous_input S).measurable.comp h

/-- The state is adapted from `c` on. -/
lemma measurable_stretchState {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (hW : ∀ ι t, Measurable[ℱ t] (W ι t))
    {c u : ℝ≥0} (hcu : c ≤ u) {Hb Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHb : Measurable[ℱ c] Hb)
    (hHr : Measurable[ℱ c] Hr) : Measurable[ℱ u] (stretchState S W c Hb Hr u) := by
  have hb : Measurable[ℱ u] Hb := hHb.mono (ℱ.mono hcu) le_rfl
  have hr : Measurable[ℱ u] Hr := hHr.mono (ℱ.mono hcu) le_rfl
  have h1 : Measurable[ℱ u] (hermitianBM S W u) := measurable_hermitianBM fun ι => hW ι u
  have h2 : Measurable[ℱ u] (hermitianBM S W c) :=
    (measurable_hermitianBM fun ι => hW ι c).mono (ℱ.mono hcu) le_rfl
  have hφ : Continuous fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ ×
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ => q.1 + (q.2.1 - q.2.2) := by fun_prop
  exact measurable_const.prodMk ((hφ.measurable.comp (hb.prodMk (h1.prodMk h2))).prodMk hr)

lemma isHermitian_stretchState {c u : ℝ≥0} {Hb Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    (h : (Hb ω).IsHermitian) : (stretchState S W c Hb Hr u ω).2.1.IsHermitian :=
  h.add ((QD.Lib.M6Path.isHermitian_input S _).sub (QD.Lib.M6Path.isHermitian_input S _))

lemma continuous_stretchState {c : ℝ≥0} {Hb Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    (hW : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) :
    Continuous fun u => stretchState S W c Hb Hr u ω :=
  NNReal.continuous_coe.prodMk ((continuous_const.add
    ((QD.Lib.BranchRegularity.continuous_hermitianBM hW).sub continuous_const)).prodMk continuous_const)

lemma stretchState_start {c : ℝ≥0} {Hb Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω} :
    (stretchState S W c Hb Hr c ω).2.1 = Hb ω := by
  simp [stretchState]

end QD.M8Tail
