module

public import QD.Defs.M11.Forms
public import QD.Lib.BranchMeasurable
public import QD.Lib.PairIncrement
public import QD.Lib.CoordHerm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix

/-!
# Library: measurability of the walk, the cube input and the upper solution over random inputs

The walk matrix and the cube input `H^Λ_s` are measurable in the conductances and the Gaussian directions, the cube input is
Hermitian, and the upper solution of (5.1) is measurable when it is unique on every sample (its graph is closed inside an
open set).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix
open QD.Lib.PairIncrement

namespace QD.Lib.UpperMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The upper solution over a random walk is measurable**: if on every sample `g a` is the only upper solution for the walk
`S a` and the input `H a`, and `S`, `H` are measurable, then `g` is measurable. -/
lemma measurable_upper {α : Type*} [MeasurableSpace α] {s : ℝ} {z : ℂ} {S : α → Matrix Λ Λ ℝ}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : α → Λ → ℂ} (hS : ∀ x y, Measurable fun a => S a x y)
    (hH : ∀ p q, Measurable fun a => H a p q) (hg : ∀ a, IsUpperSolution (H a) (S a) s z (g a))
    (huniq : ∀ a g', IsUpperSolution (H a) (S a) s z g' → g' = g a) : Measurable g := by
  refine measurable_of_isOpen fun O hO => ?_
  let X := (Λ → Λ → ℝ) × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ))
  let arg : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun p => shiftedArg (Matrix.of p.2.1) (Matrix.of p.1) s z p.2.2
  have harg : Continuous arg := by
    have h1 : Continuous fun p : X => (Matrix.of p.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      continuous_fst.comp continuous_snd
    have h2 : Continuous fun p : X => (cplx (Matrix.of p.1) : Matrix Λ Λ ℂ) :=
      (show Continuous fun p : X => (Matrix.of p.1 : Matrix Λ Λ ℝ) from continuous_fst).matrix_map
        Complex.continuous_ofReal
    have h3 : Continuous fun p : X => (orbDiag (cplx (Matrix.of p.1) *ᵥ p.2.2) :
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      have h4 : Continuous fun p : X => cplx (Matrix.of p.1) *ᵥ p.2.2 :=
        h2.matrix_mulVec (continuous_snd.comp continuous_snd)
      exact Continuous.matrix_diagonal (continuous_pi fun q => (continuous_apply q.1).comp h4)
    exact (h1.sub continuous_const).sub (Continuous.const_smul h3 (((1 - s : ℝ)) : ℂ))
  let V : Set X := {p | IsUnit (arg p)} ∩ {p | p.2.2 ∈ O}
  let A : Set X := {p | IsUpperSolution (Matrix.of p.2.1) (Matrix.of p.1) s z p.2.2 ∧ p.2.2 ∈ O}
  have hV : IsOpen V := by
    refine IsOpen.inter ?_ (hO.preimage (continuous_snd.comp continuous_snd))
    have e : {p | IsUnit (arg p)} = (fun p => (arg p).det) ⁻¹' {0}ᶜ := by
      ext p
      rw [mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rfl
    rw [e]
    exact isOpen_compl_singleton.preimage harg.matrix_det
  let π : X → (Λ → Λ → ℝ) × (Λ × Fin M → Λ × Fin M → ℂ) := fun p => (p.1, p.2.1)
  have hπ : Continuous π := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hA : MeasurableSet (π '' A) := by
    refine QD.Lib.BranchMeasurable.measurableSet_image_of_seqClosed hV (fun p hp => ⟨hp.1.2.1.1, hp.2⟩) ?_ hπ
    intro x p hx hxp hpV
    refine ⟨⟨(hx 0).1.1, ⟨hpV.1, fun y => ?_⟩, fun y => ?_⟩, hpV.2⟩
    · have hinv : ContinuousAt (fun q => (arg q)⁻¹) p := by
        have hdet : (arg p).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hpV.1).ne_zero
        refine (continuousAt_matrix_inv _ ?_).comp harg.continuousAt
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet
      have htr : ContinuousAt (fun q => siteTrace ((arg q)⁻¹) y) p := by
        have hc : Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => siteTrace G y := by
          unfold siteTrace
          exact continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_id.matrix_elem _ _))
        exact hc.continuousAt.comp hinv
      have hgy : Continuous fun q : X => q.2.2 y := (continuous_apply y).comp (continuous_snd.comp continuous_snd)
      exact tendsto_nhds_unique ((hgy.tendsto p).comp hxp)
        ((htr.tendsto.comp hxp).congr fun k => ((hx k).1.2.1.2 y).symm)
    · have hgy : Continuous fun q : X => (q.2.2 y).im :=
        Complex.continuous_im.comp ((continuous_apply y).comp (continuous_snd.comp continuous_snd))
      exact ge_of_tendsto' ((hgy.tendsto p).comp hxp) fun k => (hx k).1.2.2 y
  have hφ : Measurable fun a => ((Matrix.of.symm (S a) : Λ → Λ → ℝ),
      (Matrix.of.symm (H a) : Λ × Fin M → Λ × Fin M → ℂ)) :=
    (Measurable.of_eval fun x => Measurable.of_eval fun y => hS x y).prodMk
      (Measurable.of_eval fun p => Measurable.of_eval fun q => hH p q)
  refine (hφ hA).congr ?_
  ext a
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨p, ⟨hp, hpO⟩, hpe⟩
    have e1 : Matrix.of p.1 = S a := congrArg (fun q => Matrix.of q.1) hpe
    have e2 : Matrix.of p.2.1 = H a := congrArg (fun q => Matrix.of q.2) hpe
    rw [e1, e2] at hp
    rwa [huniq a _ hp] at hpO
  · intro h
    exact ⟨(Matrix.of.symm (S a), (Matrix.of.symm (H a), g a)), ⟨hg a, h⟩, rfl⟩

variable {α : Type*} [MeasurableSpace α]

lemma measurable_bond {c : α → Cond} (hc : Measurable c) (x y : Site) : Measurable fun a => (c a).bond x y := by
  have h : ∀ (z : Site) (j : Fin 3), Measurable fun a => c a z j := fun z j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply z).comp hc)
  unfold Cond.bond
  exact Finset.measurable_sum _ fun j _ => (Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const).add
    (Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const)

lemma measurable_walkMatrix {c : α → Cond} (hc : Measurable c) (x y : Λ) :
    Measurable fun a => walkMatrix (c a) Λ x y := by
  unfold walkMatrix
  split_ifs
  · exact measurable_const.sub (Finset.measurable_sum _ fun y' _ => measurable_bond hc _ _)
  · exact measurable_bond hc _ _

lemma measM_direction {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y) (ι : CubeDirection Λ M) :
    MeasM fun a => direction (S a) ι := by
  have hsq : ∀ (x y : Λ) (k : ℝ), Measurable fun a => ((√(S a x y / k) : ℝ) : ℂ) := fun x y k =>
    Complex.continuous_ofReal.measurable.comp ((hS x y).div_const k).sqrt
  have hpair : ∀ (p q : Λ × Fin M) (w : α → ℂ), Measurable w → MeasM fun a => hermPair p q (w a) := by
    intro p q w hw r t
    unfold hermPair
    exact (Measurable.ite (MeasurableSet.const _) hw measurable_const).add
      (Measurable.ite (MeasurableSet.const _) (continuous_star.measurable.comp hw) measurable_const)
  rcases ι with ⟨x, i⟩ | ⟨p, im⟩ | ⟨b, i, i', im⟩
  · intro r t
    exact Measurable.ite (MeasurableSet.const _) (hsq x x _) measurable_const
  · exact hpair _ _ _ ((hsq _ _ _).mul_const _)
  · exact hpair _ _ _ ((hsq _ _ _).mul_const _)

lemma measM_cubeInput {c : α → Cond} (hc : Measurable c) {w : α → LatticeDirection M → ℝ} (hw : Measurable w) (s : ℝ) :
    MeasM fun a => cubeInputOf (c a) (w a) Λ s := by
  intro p q
  simp only [cubeInputOf, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun ι _ =>
    (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply ι.toLattice).comp hw)).mul
      (measM_direction (fun x y => measurable_walkMatrix hc x y) ι p q))

lemma isHermitian_cubeInput (c : Cond) (w : LatticeDirection M → ℝ) (s : ℝ) : (cubeInputOf c w Λ s).IsHermitian := by
  have h := QD.Lib.CoordHerm.coordMatrix_herm (M := M) (walkMatrix c Λ) fun ι => w ι.toLattice
  unfold Matrix.IsHermitian
  change (((√s : ℝ) : ℂ) • coordMatrix (walkMatrix c Λ) fun ι : CubeDirection Λ M => w ι.toLattice)ᴴ =
    ((√s : ℝ) : ℂ) • coordMatrix (walkMatrix c Λ) fun ι : CubeDirection Λ M => w ι.toLattice
  rw [Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

end QD.Lib.UpperMeasurable
