module

public import QD.Statements.M1.Stability
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Statements.M2.M2InverseClaim
public import QD.Statements.M2.M2Ito
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.ItoTools
public import QD.Lib.Direction
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import QD.Lib.TraceCalculus

/-!
# Lemma 6.1: the differential of the shifted resolvent

The trace field is the `C²` function of time and input which solves the trace equation (implicit function theorem, glued along the
unique branch of Proposition 5.1), so Itô's formula applies to it and to the resolvent. `M2CovarianceClaim` identifies the drifts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ComplexConjugate Topology
open QD.Lib.ItoTools QD.Lib.Direction QD.Lib.TraceCalculus

namespace QD.M2Ito

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (z : ℂ)

/-! ### The drifts -/

lemma drifts_eq {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} {x : State Λ M}
    (h : Formulas S z φ Ψ x)
    (hcov : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ b : Root Λ, ∑ ι : CubeDirection Λ M with ι.root = b, direction S ι * Z * direction S ι =
        orbDiag (cplx S *ᵥ siteTraces Z))
    (Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    fderiv ℝ φ x (1, Matrix.of.symm Hdr) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (direction S ι)) (0, Matrix.of.symm (direction S ι)) =
      ∑ r : Root Λ, rootTraceDrift S x.1 (resAt S z x (φ x)) r + inputTraceDrift S x.1 (resAt S z x (φ x)) Hdr ∧
    fderiv ℝ Ψ x (1, Matrix.of.symm Hdr) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ Ψ) x (0, Matrix.of.symm (direction S ι)) (0, Matrix.of.symm (direction S ι)) =
      Matrix.of.symm (resolventDrift S x.1 (resAt S z x (φ x)) + inputDrift S x.1 (resAt S z x (φ x)) Hdr) := by
  obtain ⟨-, hfix, -, hD, hV⟩ := h
  set G := resAt S z x (φ x) with hG
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => direction S ι with hVdef
  set V' : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => modDirection S x.1 G (V ι) with hV'
  set Q := ∑ ι, G * V' ι * G * V' ι * G with hQ
  -- the root sum
  have hroot : ∑ r : Root Λ, upsilonZero S x.1 G r = ∑ ι, V' ι * G * V' ι - orbDiag (cplx S *ᵥ φ x) := by
    simp only [upsilonZero, Finset.sum_sub_distrib]
    rw [hcov, ← hfix, Finset.sum_fiberwise]
  have hsum : ∑ r : Root Λ, rootTraceDrift S x.1 G r =
      traceSolve S x.1 G *ᵥ siteTraces (G * (∑ r : Root Λ, upsilonZero S x.1 G r) * G) := by
    have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTraces Z = traceL Z := fun _ => rfl
    simp only [rootTraceDrift, Finset.mul_sum, Finset.sum_mul, e, map_sum, Matrix.mulVec_sum]
  have hQsum : G * (∑ ι, V' ι * G * V' ι) * G = Q := by
    simp only [hQ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  have htr : ∑ r : Root Λ, rootTraceDrift S x.1 G r + inputTraceDrift S x.1 G Hdr =
      traceSolve S x.1 G *ᵥ (siteTraces Q - siteTraces (G * (Hdr + orbDiag (cplx S *ᵥ φ x)) * G)) := by
    rw [hsum, hroot, inputTraceDrift, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
    congr 1
    have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTraces Z = traceL Z := fun _ => rfl
    simp only [e]
    rw [← map_sub, ← map_sub, ← hQsum]
    refine congrArg traceL ?_
    noncomm_ring
  have hA : fderiv ℝ φ x (1, Matrix.of.symm Hdr) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) =
      ∑ r : Root Λ, rootTraceDrift S x.1 G r + inputTraceDrift S x.1 G Hdr := by
    have h2 : (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) =
          traceSolve S x.1 G *ᵥ siteTraces Q := by
      have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTraces Z = traceL Z := fun _ => rfl
      rw [Finset.sum_congr rfl fun ι _ => (hV (V ι)).2.2.1]
      simp only [Matrix.mulVec_smul, ← Finset.smul_sum, ← Matrix.mulVec_sum, smul_smul, e, ← map_sum]
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    rw [h2, (hD Hdr).1, htr, Matrix.mulVec_sub]
    abel
  refine ⟨hA, ?_⟩
  have h2 : (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
      fderiv ℝ (fderiv ℝ Ψ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) =
        Matrix.of.symm (Q + ((1 - x.1 : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ ((1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
          fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)))) * G)) := by
    have e : ∀ f : Λ → ℂ, orbDiag (cplx S *ᵥ f) = diagL (M := M) S f := fun _ => rfl
    rw [Finset.sum_congr rfl fun ι _ => (hV (V ι)).2.2.2]
    change _ = toPiL (M := M) _
    have e' : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Matrix.of.symm Z = toPiL Z := fun _ => rfl
    simp only [e', e, ← map_sum, ← map_smul]
    refine congrArg toPiL ?_
    simp only [Complex.coe_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, map_smul, map_sum,
      mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, hQ, hV']
    congr 1
    · rw [smul_smul]
      norm_num
    · rw [smul_comm]
  rw [h2, (hD Hdr).2]
  have hadd : ∀ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      Matrix.of.symm A + Matrix.of.symm B = Matrix.of.symm (A + B) := fun _ _ => rfl
  rw [hadd]
  refine congrArg Matrix.of.symm ?_
  have hd : fderiv ℝ φ x (1, Matrix.of.symm Hdr) = ∑ r : Root Λ, rootTraceDrift S x.1 G r +
      inputTraceDrift S x.1 G Hdr - (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) := eq_sub_of_add_eq hA
  set d2 := (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) with hd2
  rw [hd, resolventDrift, inputDrift]
  simp only [upsilon, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hroot]
  have e : ∀ f : Λ → ℂ, orbDiag (cplx S *ᵥ f) = diagL (M := M) S f := fun _ => rfl
  simp only [e, ← map_sum, map_sub, map_add]
  rw [← hQsum]
  simp only [Complex.coe_smul]
  generalize 1 - x.1 = τ
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
  abel

/-! ### Measurability -/

lemma measurable_matmul {α : Type*} [MeasurableSpace α] {l m n : Type*} [Fintype m]
    {A : α → Matrix l m ℂ} {B : α → Matrix m n ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun a => A a * B a := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ =>
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hB))

lemma measurable_resAt : Measurable fun p : State Λ M × (Λ → ℂ) => resAt S z p.1 p.2 := by
  have h : Measurable fun p : State Λ M × (Λ → ℂ) => argAt S z p.1 p.2 := by
    have hc : Continuous fun p : State Λ M × (Λ → ℂ) => Matrix.of.symm (argAt S z p.1 p.2) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [argAt, shiftedArg, orbDiag, Matrix.of_symm_apply, Matrix.sub_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine Continuous.sub (Continuous.sub (by fun_prop) continuous_const) (Continuous.mul (by fun_prop) ?_)
      split_ifs
      · fun_prop
      · exact continuous_const
    exact hc.measurable
  exact measurable_matinv h

lemma measurable_coeff (ι : CubeDirection Λ M) : Measurable fun p : State Λ M × (Λ → ℂ) =>
    traceCoeff S p.1.1 (resAt S z p.1 p.2) (direction S ι) := by
  have hres := measurable_resAt S z (Λ := Λ) (M := M)
  have htau : Measurable fun p : State Λ M × (Λ → ℂ) => ((1 - p.1.1 : ℝ) : ℂ) := by fun_prop
  have hsolve : Measurable fun p : State Λ M × (Λ → ℂ) => traceSolve S p.1.1 (resAt S z p.1 p.2) := by
    refine measurable_matinv (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, twoRes]
    have he : ∀ a b, Measurable fun p : State Λ M × (Λ → ℂ) => resAt S z p.1 p.2 a b := fun a b =>
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hres)
    exact measurable_const.sub (htau.smul (Finset.measurable_fun_sum _ fun k _ =>
      (measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
        (he _ _).mul (he _ _))).mul measurable_const))
  have htr : Measurable fun p : State Λ M × (Λ → ℂ) =>
      siteTraces (resAt S z p.1 p.2 * direction S ι * resAt S z p.1 p.2) := by
    have h := measurable_matmul (measurable_matmul hres (measurable_const (a := direction S ι))) hres
    refine Measurable.of_eval fun x => ?_
    simp only [siteTraces, siteTrace]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun a _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp h))
  refine Measurable.of_eval fun x => ?_
  simp only [traceCoeff, Pi.neg_apply, Matrix.mulVec, dotProduct]
  exact (Finset.measurable_fun_sum _ fun y _ =>
    ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp hsolve)).mul
      ((measurable_pi_apply y).comp htr)).neg

lemma measurable_noise (ι : CubeDirection Λ M) :
    Measurable fun p : State Λ M × (Λ → ℂ) => resolventNoise S p.1.1 (resAt S z p.1 p.2) ι := by
  have hres := measurable_resAt S z (Λ := Λ) (M := M)
  have htau : Measurable fun p : State Λ M × (Λ → ℂ) => ((1 - p.1.1 : ℝ) : ℂ) := by fun_prop
  have hcoeff := measurable_coeff S z ι
  have hmod : Measurable fun p : State Λ M × (Λ → ℂ) =>
      modDirection S p.1.1 (resAt S z p.1 p.2) (direction S ι) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [modDirection, orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    refine measurable_const.sub (htau.mul ?_)
    split_ifs
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_fun_sum _ fun y _ => measurable_const.mul ((measurable_pi_apply y).comp hcoeff)
    · exact measurable_const
  have h := measurable_matmul (measurable_matmul hres hmod) hres
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)).neg

/-! ### The branch -/

/-- The branch of Proposition 5.1 at the parameter `z`. -/
def OnBranch (s : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  if 0 < z.im then IsUpperSolution H' S s z g else IsPositiveBranch H' S s z.re g

lemma branch_facts (hSt : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hz : 0 ≤ z.im)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian)
    {g : Λ → ℂ} (hg : OnBranch (walkMatrix c Λ) z s H' g) :
    SolvesShifted H' (walkMatrix c Λ) s z g ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s z g)
        (shiftedResolvent H' (walkMatrix c Λ) s z g) * cplx (walkMatrix c Λ))) ∧
      (0 < z.im → ∀ x, 0 < (g x).im) ∧
      ∀ g', OnBranch (walkMatrix c Λ) z s H' g' → g' = g := by
  obtain ⟨hex, hup, hreal⟩ := hSt cstar hc0 hc1 Λ hbox c hc hdeg M hM H' hH s hs0 hs1
  unfold OnBranch at hg ⊢
  split_ifs at hg ⊢ with h
  · have h' := hup z g hg
    exact ⟨hg.2.1, h'.2.2, fun _ => h'.2.1, fun g' hg' => (hex z h).unique hg' hg⟩
  · have hzr : (z.re : ℂ) = z := Complex.ext rfl (by
      rw [Complex.ofReal_im]
      exact (le_antisymm (not_lt.1 h) hz).symm)
    have h' := hreal (sub_pos.2 hg.1) z.re g hg
    obtain ⟨-, hsol, -, hunit⟩ := hg
    rw [hzr] at hsol hunit
    exact ⟨hsol, hunit, fun h0 => absurd h0 h, h'.1⟩

/-- The `C²` solution along the branch, on the states with `0 ≤ s ≤ 1` and Hermitian input. -/
lemma exists_branch_solution (hSt : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hz : 0 ≤ z.im) :
    ∃ (U : Set (State Λ M)) (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ),
      IsOpen U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 2 Ψ U ∧ (∀ x ∈ U, Formulas (walkMatrix c Λ) z φ Ψ x) ∧
        ∀ x : State Λ M, 0 ≤ x.1 → x.1 ≤ 1 → (Matrix.of x.2).IsHermitian →
          ∀ g, OnBranch (walkMatrix c Λ) z x.1 (Matrix.of x.2) g → x ∈ U ∧ φ x = g := by
  classical
  set S := walkMatrix c Λ with hS
  let K : Set (State Λ M) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ (Matrix.of x.2).IsHermitian ∧
    ∃ g, OnBranch S z x.1 (Matrix.of x.2) g}
  let b : State Λ M → Λ → ℂ := fun x => if h : ∃ g, OnBranch S z x.1 (Matrix.of x.2) g then h.choose else 0
  have hbspec : ∀ x ∈ K, OnBranch S z x.1 (Matrix.of x.2) (b x) := by
    intro x hx
    simp only [b, dite_eq_left hx.2.2.2]
    exact hx.2.2.2.choose_spec
  have facts := fun x (hx : x ∈ K) =>
    branch_facts z hSt hc0 hc1 hbox c hc hdeg hM hz hx.1 hx.2.1 hx.2.2.1 (hbspec x hx)
  have hb : ∀ x ∈ K, (x, b x) ∈ goodSet S z ∧ b x = siteTraces (resAt S z x (b x)) := by
    intro x hx
    obtain ⟨h1, h2, -, -⟩ := facts x hx
    exact ⟨⟨h1.1, h2⟩, funext h1.2⟩
  have huniq : ∀ p ∈ K, ∀ ψ : State Λ M → Λ → ℂ, ContinuousAt ψ p → ψ p = b p →
      (∀ᶠ y in 𝓝 p, (y, ψ y) ∈ goodSet S z ∧ ψ y = siteTraces (resAt S z y (ψ y))) →
      ∀ᶠ y in 𝓝 p, y ∈ K → ψ y = b y := by
    intro p hp ψ hcont h0 hev
    have hu : ∀ y ∈ K, OnBranch S z y.1 (Matrix.of y.2) (ψ y) → ψ y = b y := fun y hy h =>
      (facts y hy).2.2.2 _ h
    have hpb := hbspec p hp
    by_cases him : 0 < z.im
    · have hpos : ∀ᶠ y in 𝓝 p, ∀ x, 0 < (ψ y x).im := by
        refine eventually_all.2 fun x => ?_
        have h : ContinuousAt (fun y => (ψ y x).im) p :=
          Complex.continuous_im.continuousAt.comp ((continuous_apply x).continuousAt.comp hcont)
        refine h.eventually (lt_mem_nhds ?_)
        change 0 < (ψ p x).im
        rw [h0]
        exact (facts p hp).2.2.1 him x
      filter_upwards [hev, hpos] with y h1 h2 hy
      refine hu y hy ?_
      unfold OnBranch
      rw [ite_eq_left him]
      exact ⟨him, ⟨h1.1.1, fun x => congrFun h1.2 x⟩, fun x => (h2 x).le⟩
    · have hzr : (z.re : ℂ) = z := Complex.ext rfl (by
        rw [Complex.ofReal_im]
        exact (le_antisymm (not_lt.1 him) hz).symm)
      unfold OnBranch at hpb
      rw [ite_eq_right him] at hpb
      have hpos : ∀ᶠ y in 𝓝 p, ∀ x, 0 < (S *ᵥ fun w => (ψ y w).im) x := by
        refine eventually_all.2 fun x => ?_
        have h : ContinuousAt (fun y => (S *ᵥ fun w => (ψ y w).im) x) p := by
          simp only [Matrix.mulVec, dotProduct]
          exact tendsto_finsetSum _ fun w _ => tendsto_const_nhds.mul
            (Complex.continuous_im.continuousAt.comp ((continuous_apply w).continuousAt.comp hcont))
        refine h.eventually (lt_mem_nhds ?_)
        change 0 < (S *ᵥ fun w => (ψ p w).im) x
        rw [h0]
        exact hpb.2.2.1 x
      filter_upwards [hev, hpos] with y h1 h2 hy
      refine hu y hy ?_
      have hy' := hbspec y hy
      unfold OnBranch at hy' ⊢
      rw [ite_eq_right him] at hy' ⊢
      refine ⟨hy'.1, ?_, h2, ?_⟩ <;> rw [hzr]
      · exact ⟨h1.1.1, fun x => congrFun h1.2 x⟩
      · exact h1.1.2
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, hF⟩ := exists_solution S z K b hb huniq
  refine ⟨U, φ, Ψ, hU, hφ, hΨ, hF, fun x h0 h1 hH g hg => ?_⟩
  have hx : x ∈ K := ⟨h0, h1, hH, g, hg⟩
  exact ⟨hKU hx, (hK x hx).trans ((facts x hx).2.2.2 g hg).symm⟩

lemma shiftedResolvent_lower {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) (s : ℝ) (g : Λ → ℂ) :
    shiftedResolvent H' S s (conj z) (fun x => conj (g x)) = (shiftedResolvent H' S s z g)ᴴ := by
  rw [shiftedResolvent, shiftedResolvent, Matrix.conjTranspose_nonsing_inv]
  congr 1
  have hd : (orbDiag (M := M) (cplx S *ᵥ g))ᴴ = orbDiag (cplx S *ᵥ fun x => conj (g x)) := by
    rw [orbDiag, Matrix.diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', cplx, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
  simp only [shiftedArg, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq, hd,
    Complex.star_def, Complex.conj_ofReal]

/-! ### The lemma -/

theorem proof : QD.Stability.Stmt → QD.M2CovarianceClaim.Stmt → QD.M2InverseClaim.Stmt → QD.ItoFormula.Stmt →
    QD.ItoIntegralExists.Stmt → QD.M2Ito.Stmt := by
  intro hSt hCov _ hIto _ cstar hc0 hc1 a b _ _ _ n Λ hΛ c hc hdeg M hM z _ hz _ Ω mΩ P ℱ W hW sIn sFin σ _ hsFin
    hσ H Hdr g S Wc G live hmeas hherm hprog hdherm hint hrel hbr Gdrift gdrift
  classical
  have hWc : IsBrownianFamily P ℱ Wc := by
    refine brownian_subfamily hW (f := CubeDirection.toLattice) fun p q h => ?_
    rcases p with ⟨x, a⟩ | ⟨⟨⟨x, a, a'⟩, ha⟩, r⟩ | ⟨⟨⟨x, i⟩, hx⟩, a, a', r⟩ <;>
      rcases q with ⟨y, d⟩ | ⟨⟨⟨y, d, d'⟩, hd⟩, t⟩ | ⟨⟨⟨y, j⟩, hy⟩, d, d', t⟩ <;>
      simp only [CubeDirection.toLattice, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq,
        reduceCtorEq] at h
    · obtain ⟨h1, rfl⟩ := h
      obtain rfl := Subtype.ext h1
      rfl
    · obtain ⟨⟨h1, rfl, rfl⟩, rfl⟩ := h
      obtain rfl := Subtype.ext h1
      rfl
    · obtain ⟨⟨h1, rfl⟩, rfl, rfl, rfl⟩ := h
      obtain rfl := Subtype.ext h1
      rfl
  obtain ⟨V, hV⟩ := exists_version hWc
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hem : IsEmpty Λ := by
      obtain ⟨a₀, ha₀⟩ := hΛ
      refine ⟨fun x => ?_⟩
      have hx : x.1 ∈ cube a₀ n := ha₀ ▸ x.2
      rw [hn, cube, box, Finset.mem_Icc] at hx
      have h1 := hx.1 0
      have h2 := hx.2 0
      simp only [Nat.cast_zero, add_zero] at h1 h2
      omega
    have hsub : Subsingleton (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := ⟨fun _ _ => Matrix.ext fun i => isEmptyElim i.1⟩
    have hz1 : IsItoIntegral P ℱ Wc (fun _ _ _ => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (fun _ _ => 0) := by
      simpa only [smul_zero, Finset.sum_const_zero] using
        isItoIntegral_const hWc hV (fun _ => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
    have hz2 : IsItoIntegral P ℱ Wc (fun _ _ _ => (0 : Λ → ℂ)) (fun _ _ => 0) := by
      simpa only [smul_zero, Finset.sum_const_zero] using isItoIntegral_const hWc hV (fun _ => (0 : Λ → ℂ))
    refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, isStronglyProgressive_const ℱ 0,
      ae_of_all _ fun _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => 0, fun _ _ => 0, ?_, ?_,
      ae_of_all _ fun ω t _ => ?_⟩
    · exact isStronglyProgressive_const ℱ (0 : Λ × Fin M → Λ × Fin M → ℂ)
    · convert hz1 using 1
    · convert hz2 using 1
    have h1 : IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Gdrift s.toNNReal ω)) volume sIn t := by
      have e : (fun s : ℝ => Matrix.of.symm (Gdrift s.toNNReal ω)) = fun _ => 0 :=
        funext fun _ => funext fun i => isEmptyElim i.1
      rw [e]
      exact intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ => gdrift s.toNNReal ω) volume sIn t := by
      have e : (fun s : ℝ => gdrift s.toNNReal ω) = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
      rw [e]
      exact intervalIntegrable_const
    exact ⟨h1, h2, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hbox : IsBox Λ := by
    obtain ⟨a₀, ha₀⟩ := hΛ
    refine ⟨_, _, fun i => ?_, ha₀⟩
    change a₀ i + 1 ≤ a₀ i + (n : ℤ)
    omega
  obtain ⟨U, φ, Ψ, hU, hφ, hΨ, hF, hK⟩ := exists_branch_solution z hSt hc0 hc1 hbox c hc hdeg hM hz
  have hcov : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ r : Root Λ, ∑ ι : CubeDirection Λ M with ι.root = r, direction S ι * Z * direction S ι =
        orbDiag (cplx S *ᵥ siteTraces Z) := by
    intro Z
    obtain ⟨h1, h4, -⟩ := hCov cstar hc0 hc1 n Λ hΛ c hc hdeg M hM
    rw [Finset.sum_congr rfl fun r _ => (h1 r Z).1]
    have e : ∀ A : Matrix Λ Λ ℝ, orbDiag (cplx A *ᵥ siteTraces Z) = diagL (M := M) A (siteTraces Z) := fun _ => rfl
    simp only [e]
    have hs : ∑ r : Root Λ, cplx (rootMatrix S r) = cplx S := by
      ext i j
      rw [Matrix.sum_apply]
      have hij := congrFun (congrFun h4 i) j
      rw [Matrix.sum_apply] at hij
      change ∑ r : Root Λ, ((rootMatrix S r i j : ℝ) : ℂ) = ((S i j : ℝ) : ℂ)
      rw [← Complex.ofReal_sum]
      exact congrArg _ hij
    change ∑ r : Root Λ, orbDiag (cplx (rootMatrix S r) *ᵥ siteTraces Z) = orbDiag (cplx S *ᵥ siteTraces Z)
    rw [← hs, Matrix.sum_mulVec]
    unfold orbDiag
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.diagonal_apply, Finset.sum_apply]
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  set v : CubeDirection Λ M → Λ × Fin M → Λ × Fin M → ℂ := fun ι => Matrix.of.symm (direction S ι) with hv
  set Hp : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun t ω => Matrix.of.symm (Hdr t ω) with hHp
  -- the integral of the input drift
  set J : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun t ω =>
    ∫ s in (sIn : ℝ)..(max sIn t : ℝ≥0), Hp s.toNNReal ω with hJ
  have hJad : StronglyAdapted ℱ J := by
    intro t
    rcases le_total t sIn with h | h
    · have : J t = fun _ => 0 := by
        funext ω
        simp only [hJ, max_eq_left h, intervalIntegral.integral_same]
      rw [this]
      exact stronglyMeasurable_const
    have : J t = fun ω => ∫ s in Set.Ioc (sIn : ℝ) t, Hp (min s.toNNReal t) ω := by
      funext ω
      simp only [hJ, max_eq_right h]
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 h)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
      simp only [min_eq_left this]
    rw [this]
    let : MeasurableSpace Ω := ℱ t
    have hm : Measurable fun p : ℝ × Ω => ((⟨min p.1.toNNReal t, min_le_right _ _⟩ : Set.Iic t), p.2) :=
      ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
    have h2 : StronglyMeasurable fun p : ℝ × Ω => Hp (min p.1.toNNReal t) p.2 := (hprog t).comp_measurable hm
    exact h2.integral_prod_left' (μ := volume.restrict (Set.Ioc (sIn : ℝ) t))
  obtain ⟨J', hJ'prog, hJ'eq⟩ := QD.Lib.Ito.exists_progressive_version hJad
  have hJint : ∀ ω, (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Hp s.toNNReal ω) volume sIn t) →
      (Continuous fun t => J t ω) := by
    intro ω h
    have hbase : ∀ r : ℝ, IntervalIntegrable (fun s : ℝ => Hp s.toNNReal ω) volume sIn r := by
      intro r
      rcases le_total 0 r with hr | hr
      · have := h r.toNNReal
        rwa [Real.coe_toNNReal r hr] at this
      · refine (h 0).trans ?_
        refine (intervalIntegrable_const (c := Hp 0 ω)).congr fun s hs => ?_
        rw [NNReal.coe_zero, Set.uIoc_of_ge hr] at hs
        simp only [Real.toNNReal_of_nonpos hs.2]
    have hc := intervalIntegral.continuous_primitive (fun a b => (hbase a).symm.trans (hbase b)) (sIn : ℝ)
    exact hc.comp (NNReal.continuous_coe.comp (continuous_const.max continuous_id))
  -- the progressive version of the input
  set H₀ : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun t ω =>
    if sIn ≤ t then Matrix.of.symm (H sIn ω) + ∑ ι, (V ι t ω - V ι sIn ω) • v ι + J' t ω else 0 with hH₀
  have hH₀prog : IsStronglyProgressive ℱ H₀ := by
    intro T
    rcases le_or_gt sIn T with hT | hT
    swap
    · have : (fun p : Set.Iic T × Ω => H₀ p.1 p.2) = fun _ => 0 := by
        funext p
        exact ite_eq_right (not_le.2 (lt_of_le_of_lt p.1.2 hT))
      rw [this]
      exact stronglyMeasurable_const
    have hH : @StronglyMeasurable Ω _ _ (ℱ T) fun ω => Matrix.of.symm (H sIn ω) := by
      let : MeasurableSpace Ω := ℱ T
      have h : Measurable (H sIn) := hmeas.mono (ℱ.mono hT) le_rfl
      exact Measurable.stronglyMeasurable (β := Λ × Fin M → Λ × Fin M → ℂ) h
    have hVs : ∀ ι, @StronglyMeasurable Ω _ _ (ℱ T) (V ι sIn) := fun ι =>
      ((hV.prog ι).stronglyAdapted sIn).mono (ℱ.mono hT)
    have hVp := fun ι => hV.prog ι T
    have hJp := hJ'prog T
    let : MeasurableSpace Ω := ℱ T
    refine StronglyMeasurable.ite ?_ (((hH.comp_measurable measurable_snd).add
      (Finset.stronglyMeasurable_fun_sum _ fun ι _ =>
        ((hVp ι).sub ((hVs ι).comp_measurable measurable_snd)).smul_const (v ι))).add hJp) stronglyMeasurable_const
    exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  set X : ℝ≥0 → Ω → State Λ M := fun t ω => ((t : ℝ), H₀ t ω) with hX
  have hXprog : IsStronglyProgressive ℱ X := fun T =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hH₀prog T)
  set g₀ : ℝ≥0 → Ω → Λ → ℂ := fun t ω => U.indicator φ (X t ω) with hg₀
  have hφm : Measurable (U.indicator φ) := by
    have h := ContinuousOn.measurable_piecewise (s := U) hφ.continuousOn
      (continuousOn_const (c := (0 : Λ → ℂ))) hU.measurableSet
    convert h using 1
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.indicator_of_notMem hx, Set.piecewise_eq_of_notMem _ _ _ hx]
  have hg₀prog : IsStronglyProgressive ℱ g₀ := fun T =>
    (hφm.comp (hXprog T).measurable).stronglyMeasurable
  -- the Itô decomposition of the state
  have hN : IsItoIntegral P ℱ Wc (fun ι _ _ => (((0 : ℝ), v ι) : State Λ M))
      (fun t ω => ((0 : ℝ), ∑ ι, V ι t ω • v ι)) := by
    have h := isItoIntegral_const hWc hV (fun ι => (((0 : ℝ), v ι) : State Λ M))
    have e : (fun (t : ℝ≥0) ω => ∑ ι, V ι t ω • (((0 : ℝ), v ι) : State Λ M)) =
        fun t ω => ((0 : ℝ), ∑ ι, V ι t ω • v ι) := by
      funext t ω
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rwa [e] at h
  set τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (sFin : WithTop ℝ≥0) with hτ
  have hτst : IsStoppingTime ℱ τ := hσ.min_const sFin
  have hτle : ∀ (t : ℝ≥0) ω, (sIn ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω) ↔ live t ω := by
    intro t ω
    simp only [hτ, le_min_iff, WithTop.coe_le_coe, live]
    tauto
  set D : ℝ≥0 → Ω → State Λ M := fun t ω => (1, Hp t ω) with hD
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume sIn t := by
    filter_upwards [hint] with ω h t
    exact ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk (h t).1,
      (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk (h t).2⟩
  -- the facts on a good path
  have good : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Hp s.toNNReal ω) volume sIn t) ∧
      (∀ t, live t ω → H₀ t ω = Matrix.of.symm (H t ω) ∧ (H t ω).IsHermitian ∧ X t ω ∈ U ∧ φ (X t ω) = g t ω) ∧
      (∀ t : ℝ≥0, sIn ≤ t → X t ω = X sIn ω + ((((0 : ℝ), ∑ ι, V ι t ω • v ι) : State Λ M) -
        ((0 : ℝ), ∑ ι, V ι sIn ω • v ι)) + timeIntegral (fun s => D s ω) sIn t) ∧
      (∀ t : ℝ≥0, ContinuousOn (fun s : ℝ => X s.toNNReal ω) (Set.uIcc (sIn : ℝ) t) ∨ t < sIn) := by
    filter_upwards [hV.eq, hherm, hint, hrel, hbr] with ω hVω hHs hI hR hB
    have hJc := hJint ω hI
    have hJ'J : ∀ t, J' t ω = J t ω := hJ'eq ω hJc
    have hJ0 : J sIn ω = 0 := by simp only [hJ, max_self, intervalIntegral.integral_same]
    have hH₀eq : ∀ t, sIn ≤ t → H₀ t ω = Matrix.of.symm (H sIn ω) + ∑ ι, (V ι t ω - V ι sIn ω) • v ι + J t ω := by
      intro t ht
      simp only [hH₀, ite_eq_left ht, hJ'J]
    have hH₀s : H₀ sIn ω = Matrix.of.symm (H sIn ω) := by
      rw [hH₀eq sIn le_rfl, hJ0]
      simp only [sub_self, zero_smul, Finset.sum_const_zero, add_zero]
    refine ⟨hI, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
    · have htF : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 ht.2.1).trans hsFin
      have hJt : J t ω = timeIntegral (fun s => Hp s ω) sIn t := by
        simp only [hJ, max_eq_right ht.1, timeIntegral]
      have hrelt := hR t ht.1 ht.2.1
      have heq : H₀ t ω = Matrix.of.symm (H t ω) := by
        rw [hH₀eq t ht.1, hJt, hrelt]
        have e : ∑ ι, (V ι t ω - V ι sIn ω) • v ι = Matrix.of.symm (∑ ι : CubeDirection Λ M,
            ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι) := by
          funext i j
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_symm_apply, Matrix.sum_apply, Matrix.smul_apply, hv,
            (hVω _).2, Complex.coe_smul]
        rw [e]
        rfl
      have hherm' : (H t ω).IsHermitian := by
        rw [hrelt]
        refine (hHs.add ?_).add ?_
        · refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h1 h2 => h1.add h2) Matrix.isHermitian_zero
            fun ι _ => ?_
          exact Matrix.IsHermitian.smul (isHermitian_direction S ι) (Complex.conj_ofReal _)
        · let T : (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun A i j => conj (A j i)
                map_add' := fun A B => by
                  funext i j
                  simp only [Pi.add_apply, map_add]
                map_smul' := fun r A => by
                  funext i j
                  simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal] }
          have h := T.intervalIntegral_comp_comm (hI t)
          have e : (fun s : ℝ => T (Hp s.toNNReal ω)) = fun s : ℝ => Hp s.toNNReal ω := by
            funext s i j
            exact (hdherm s.toNNReal ω).apply i j
          rw [e] at h
          refine Matrix.IsHermitian.ext fun i j => ?_
          exact (congrFun (congrFun h i) j).symm
      have hbranch : OnBranch S z (X t ω).1 (Matrix.of (X t ω).2) (g t ω) := by
        change OnBranch S z t (Matrix.of (H₀ t ω)) (g t ω)
        rw [heq]
        exact (hB t ht).1
      have hXh : (Matrix.of (X t ω).2).IsHermitian := by
        change (Matrix.of (H₀ t ω)).IsHermitian
        rw [heq]
        exact hherm'
      obtain ⟨h1, h2⟩ := hK (X t ω) t.coe_nonneg htF hXh _ hbranch
      exact ⟨heq, hherm', h1, h2⟩
    · have hDi : IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume sIn t :=
        ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk (hI t).1,
          (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk (hI t).2⟩
      have hti : timeIntegral (fun s => D s ω) sIn t = ((t : ℝ) - sIn, J t ω) := by
        refine Prod.ext ?_ ?_
        · have h := (ContinuousLinearMap.fst ℝ ℝ (Λ × Fin M → Λ × Fin M → ℂ)).intervalIntegral_comp_comm hDi
          refine h.symm.trans ?_
          simp [hD]
        · have h := (ContinuousLinearMap.snd ℝ ℝ (Λ × Fin M → Λ × Fin M → ℂ)).intervalIntegral_comp_comm hDi
          refine h.symm.trans ?_
          simp only [hJ, max_eq_right ht]
          rfl
      rw [hti]
      refine Prod.ext ?_ ?_
      · change (t : ℝ) = (sIn : ℝ) + (0 - 0) + ((t : ℝ) - sIn)
        ring
      · change H₀ t ω = H₀ sIn ω + (∑ ι, V ι t ω • v ι - ∑ ι, V ι sIn ω • v ι) + J t ω
        rw [hH₀s, hH₀eq t ht]
        simp only [sub_smul, Finset.sum_sub_distrib]
    · rcases lt_or_ge t sIn with h | h
      · exact Or.inr h
      refine Or.inl ?_
      have hc : Continuous fun s : ℝ => (((s.toNNReal : ℝ), Matrix.of.symm (H sIn ω) +
          ∑ ι, (V ι s.toNNReal ω - V ι sIn ω) • v ι + J s.toNNReal ω) : State Λ M) := by
        refine (NNReal.continuous_coe.comp continuous_real_toNNReal).prodMk ?_
        refine (continuous_const.add (continuous_finsetSum _ fun ι _ => ?_)).add (hJc.comp continuous_real_toNNReal)
        exact (((hVω ι).1.comp continuous_real_toNNReal).sub continuous_const).smul continuous_const
      refine hc.continuousOn.congr fun s hs => ?_
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h)] at hs
      have : sIn ≤ s.toNNReal := Real.le_toNNReal_iff_coe_le (sIn.coe_nonneg.trans hs.1) |>.2 hs.1
      simp only [hX, hH₀eq _ this]
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X sIn ω + ((((0 : ℝ), ∑ ι, V ι t ω • v ι) : State Λ M) - ((0 : ℝ), ∑ ι, V ι sIn ω • v ι)) +
        timeIntegral (fun s => D s ω) sIn t ∧ X t ω ∈ U := by
    filter_upwards [good] with ω h t h1 h2
    exact ⟨h.2.2.1 t h1, (h.2.1 t ((hτle t ω).1 ⟨h1, h2⟩)).2.2.1⟩
  obtain ⟨Nφ, hNφ, hφform⟩ := hIto Ω mΩ P ℱ _ Wc hWc (State Λ M) (Λ → ℂ) U φ hU hφ sIn τ hτst X _ _ D hXprog hN
    hDint hdec
  obtain ⟨NΨ, hNΨ, hΨform⟩ := hIto Ω mΩ P ℱ _ Wc hWc (State Λ M) (Λ × Fin M → Λ × Fin M → ℂ) U Ψ hU hΨ sIn τ hτst
    X _ _ D hXprog hN hDint hdec
  -- progressive measurability of the indicator of the live times
  have hlive : ∀ {E : Type} [TopologicalSpace E] [Zero E] (f : ℝ≥0 → Ω → E), IsStronglyProgressive ℱ f →
      IsStronglyProgressive ℱ (fun s ω => {ω' | live s ω'}.indicator (f s) ω) := by
    intro E _ _ f hf T
    have h1 := measurableSet_le_stoppingTime hτst T
    have h2 := hf T
    let : MeasurableSpace Ω := ℱ T
    have h3 : MeasurableSet {p : Set.Iic T × Ω | sIn ≤ (p.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have e : (fun p : Set.Iic T × Ω => {ω' | live p.1 ω'}.indicator (f p.1) p.2) =
        ({p : Set.Iic T × Ω | sIn ≤ (p.1 : ℝ≥0)} ∩ {p | ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ τ p.2}).indicator
          (fun p => f p.1 p.2) := by
      funext p
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_inter_iff, hτle]
    rw [e]
    exact h2.indicator (h3.inter h1)
  have hnoise : ∀ ι : CubeDirection Λ M, IsStronglyProgressive ℱ (fun s ω =>
      Matrix.of.symm (resolventNoise S s (resAt S z (X s ω) (g₀ s ω)) ι)) := by
    intro ι T
    have h1 := (hXprog T).measurable
    have h2 := (hg₀prog T).measurable
    let : MeasurableSpace Ω := ℱ T
    have h : Measurable fun p : State Λ M × (Λ → ℂ) =>
        Matrix.of.symm (resolventNoise S p.1.1 (resAt S z p.1 p.2) ι) := measurable_noise S z ι
    exact (h.comp (h1.prodMk h2)).stronglyMeasurable
  have hNG : IsItoIntegral P ℱ Wc (fun ι s ω => {ω' | live s ω'}.indicator
      (fun ω' => resolventNoise S s (resAt S z (X s ω') (g₀ s ω')) ι) ω) (fun t ω => Matrix.of (NΨ t ω)) := by
    refine isItoIntegral_congr
      (QD.Lib.Ito.isItoIntegral_linearMap hNΨ (Matrix.ofLinearEquiv ℝ).toLinearMap) (fun ℓ ι => ?_) ?_
    · have h := hlive _ (hnoise ι)
      let L : (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap (ℓ.comp (Matrix.ofLinearEquiv ℝ).toLinearMap)
      have e : (fun (s : ℝ≥0) ω => ℓ ({ω' | live s ω'}.indicator
          (fun ω' => resolventNoise S s (resAt S z (X s ω') (g₀ s ω')) ι) ω)) = fun s ω =>
            L ({ω' | live s ω'}.indicator
              (fun ω' => Matrix.of.symm (resolventNoise S s (resAt S z (X s ω') (g₀ s ω')) ι)) ω) := by
        funext s ω
        by_cases hs : ω ∈ {ω' | live s ω'}
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
          rfl
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, map_zero, map_zero]
      rw [e]
      exact fun T => L.continuous.comp_stronglyMeasurable (h T)
    · filter_upwards [good] with ω h ι s
      have hset : ω ∈ {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} ↔ ω ∈ {ω' | live s ω'} := hτle s ω
      by_cases hs : ω ∈ {ω' | live s ω'}
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hset.2 hs)]
        obtain ⟨-, -, hmem, -⟩ := h.2.1 s hs
        have hg : g₀ s ω = φ (X s ω) := Set.indicator_of_mem hmem _
        have e := ((hF _ hmem).2.2.2.2 (direction S ι)).2.1
        rw [hg]
        exact congrArg Matrix.of e
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hset.1 hs), map_zero]
  have hNg : IsItoIntegral P ℱ Wc (fun ι s ω => {ω' | live s ω'}.indicator
      (fun ω' => traceCoeff S s (resAt S z (X s ω') (g₀ s ω')) (direction S ι)) ω) Nφ := by
    have hm : ∀ ι : CubeDirection Λ M, IsStronglyProgressive ℱ (fun s ω =>
        traceCoeff S s (resAt S z (X s ω) (g₀ s ω)) (direction S ι)) := by
      intro ι T
      have h1 := (hXprog T).measurable
      have h2 := (hg₀prog T).measurable
      let : MeasurableSpace Ω := ℱ T
      have h : Measurable fun p : State Λ M × (Λ → ℂ) =>
          traceCoeff S p.1.1 (resAt S z p.1 p.2) (direction S ι) := measurable_coeff S z ι
      exact (h.comp (h1.prodMk h2)).stronglyMeasurable
    refine isItoIntegral_congr hNφ (fun ℓ ι => ?_) ?_
    · have h := hlive _ (hm ι)
      let L : (Λ → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
      exact fun T => L.continuous.comp_stronglyMeasurable (h T)
    · filter_upwards [good] with ω h ι s
      have hset : ω ∈ {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} ↔ ω ∈ {ω' | live s ω'} := hτle s ω
      by_cases hs : ω ∈ {ω' | live s ω'}
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hset.2 hs)]
        obtain ⟨-, -, hmem, -⟩ := h.2.1 s hs
        have hg : g₀ s ω = φ (X s ω) := Set.indicator_of_mem hmem _
        rw [hg]
        exact ((hF _ hmem).2.2.2.2 (direction S ι)).1
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hset.1 hs)]
  refine ⟨fun t ω => Matrix.of (H₀ t ω), g₀, hH₀prog, hg₀prog, ?_,
    fun t ω => Matrix.of (NΨ t ω), Nφ, hNG, hNg, ?_⟩
  · filter_upwards [good] with ω h t ht
    obtain ⟨h1, -, hmem, h2⟩ := h.2.1 t ht
    refine ⟨?_, (Set.indicator_of_mem hmem _).trans h2⟩
    rw [h1]
    rfl
  filter_upwards [good, hφform, hΨform, hDint] with ω h hφf hΨf hDi t ht
  have hsIn : live sIn ω := ⟨le_rfl, ht.1.trans ht.2.1, (WithTop.coe_le_coe.2 ht.1).trans ht.2.2⟩
  have hsτ := ((hτle sIn ω).2 hsIn).2
  have htτ := ((hτle t ω).2 ht).2
  have hcont : ContinuousOn (fun s : ℝ => X s.toNNReal ω) (Set.uIcc (sIn : ℝ) t) :=
    (h.2.2.2 t).resolve_right (not_lt.2 ht.1)
  have hlives : ∀ s ∈ Set.uIcc (sIn : ℝ) t, live s.toNNReal ω ∧ (s.toNNReal : ℝ) = s := by
    intro s hs
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hs
    have h0 : 0 ≤ s := sIn.coe_nonneg.trans hs.1
    have h1 : sIn ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le h0).2 hs.1
    have h2 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact ⟨⟨h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩, Real.coe_toNNReal s h0⟩
  have hmaps : Set.MapsTo (fun s : ℝ => X s.toNNReal ω) (Set.uIcc (sIn : ℝ) t) U := fun s hs =>
    (h.2.1 _ (hlives s hs).1).2.2.1
  -- integrability of the Itô drifts
  have hint' : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : State Λ M → F), ContDiffOn ℝ 2 f U →
      IntervalIntegrable (fun s : ℝ => fderiv ℝ f (X s.toNNReal ω) (D s.toNNReal ω) +
        (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ f) (X s.toNNReal ω) (0, v ι) (0, v ι)) volume sIn t := by
    intro F _ _ f hf
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
    refine (intervalIntegrable_clm_apply (h1.continuousOn.comp hcont hmaps) (hDi t)).add ?_
    refine ContinuousOn.intervalIntegrable (ContinuousOn.const_smul ?_ (1 / 2 : ℝ))
    have h2 : ContinuousOn (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (X s.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) :=
      (h1.continuousOn_fderiv_of_isOpen hU le_rfl).comp hcont hmaps
    exact continuousOn_finsetSum _ fun ι _ => (h2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hpt : ∀ s ∈ Set.uIcc (sIn : ℝ) t,
      (fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω) + (1 / 2 : ℝ) • ∑ ι,
          fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (0, v ι) (0, v ι)) = gdrift s.toNNReal ω ∧
      (fderiv ℝ Ψ (X s.toNNReal ω) (D s.toNNReal ω) + (1 / 2 : ℝ) • ∑ ι,
          fderiv ℝ (fderiv ℝ Ψ) (X s.toNNReal ω) (0, v ι) (0, v ι)) = Matrix.of.symm (Gdrift s.toNNReal ω) := by
    intro s hs
    obtain ⟨h1, -, hmem, h2⟩ := h.2.1 _ (hlives s hs).1
    have hG : resAt S z (X s.toNNReal ω) (φ (X s.toNNReal ω)) = G s.toNNReal ω := by
      change shiftedResolvent (Matrix.of (H₀ s.toNNReal ω)) S _ z _ = _
      rw [h1, h2]
      rfl
    have hd := drifts_eq S z (hF _ hmem) hcov (Hdr s.toNNReal ω)
    rw [hG] at hd
    exact hd
  have hgi : IntervalIntegrable (fun s : ℝ => gdrift s.toNNReal ω) volume sIn t :=
    (hint' φ hφ).congr fun s hs => (hpt s (Set.uIoc_subset_uIcc hs)).1
  have hGi : IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Gdrift s.toNNReal ω)) volume sIn t :=
    (hint' Ψ hΨ).congr fun s hs => (hpt s (Set.uIoc_subset_uIcc hs)).2
  have hval : ∀ s : ℝ≥0, live s ω → G s ω = Matrix.of (Ψ (X s ω)) ∧ g s ω = φ (X s ω) ∧ (H s ω).IsHermitian := by
    intro s hs
    obtain ⟨h1, h3, hmem, h2⟩ := h.2.1 s hs
    refine ⟨?_, h2.symm, h3⟩
    rw [(hF _ hmem).1]
    change _ = shiftedResolvent (Matrix.of (H₀ s ω)) S s z (φ (X s ω))
    rw [h1, h2]
    rfl
  have h0 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ≥0 → F), timeIntegral f sIn sIn = 0 :=
    fun f => intervalIntegral.integral_same
  have hN0 : Nφ sIn ω = 0 := by
    have h := hφf sIn le_rfl hsτ
    rw [h0, add_zero] at h
    exact left_eq_add.1 h
  have hN0' : NΨ sIn ω = 0 := by
    have h := hΨf sIn le_rfl hsτ
    rw [h0, add_zero] at h
    exact left_eq_add.1 h
  have heqg : g t ω = g sIn ω + (Nφ t ω - Nφ sIn ω) + timeIntegral (fun s => gdrift s ω) sIn t := by
    rw [(hval t ht).2.1, (hval sIn hsIn).2.1, hN0, sub_zero, hφf t ht.1 htτ]
    congr 1
    exact intervalIntegral.integral_congr fun s hs => (hpt s hs).1
  have heqG : G t ω = G sIn ω + (Matrix.of (NΨ t ω) - Matrix.of (NΨ sIn ω)) +
      Matrix.of (timeIntegral (fun s => Matrix.of.symm (Gdrift s ω)) sIn t) := by
    have e : timeIntegral (fun s => Matrix.of.symm (Gdrift s ω)) sIn t =
        timeIntegral (fun s => fderiv ℝ Ψ (X s ω) (D s ω) + (1 / 2 : ℝ) • ∑ ι,
          fderiv ℝ (fderiv ℝ Ψ) (X s ω) (0, v ι) (0, v ι)) sIn t :=
      intervalIntegral.integral_congr fun s hs => (hpt s hs).2.symm
    have e0 : Matrix.of (NΨ sIn ω) = 0 := by
      rw [hN0']
      rfl
    rw [(hval t ht).1, (hval sIn hsIn).1, e0, sub_zero, e, hΨf t ht.1 htτ]
    rfl
  refine ⟨hGi, hgi, heqG, heqg, ?_, ?_⟩
  · rw [shiftedResolvent_lower S z (hval t ht).2.2, shiftedResolvent_lower S z (hval sIn hsIn).2.2]
    have h := congrArg Matrix.conjTranspose heqG
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add] at h
    exact h
  · funext x
    have h := congrArg conj (congrFun heqg x)
    simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub] at h ⊢
    exact h

end QD.M2Ito
