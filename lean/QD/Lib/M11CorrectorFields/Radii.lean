module

public import QD.Lib.M11CorrectorFields.Construct

/-!
# Library: the input radii of the corrector fields (proof of Lemma 16.9)

"The input radii of all the constructed fields are at most `C(k_prj + 1)(R + J^{101})`": with `step = 2⌈J^{101}⌉ + 4R + 4`,
the fields built from `p̃_{k+1}` have input radius at most `(k + 4)·step` (`rad_corr`), and `Σ_0`, `Y_0` at most
`J^{101} + 4R + 2` (`rad_corr0`).
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {r : ℝ}

lemma rad_tensorDiv {Sig : Input M → Fin 3 → Fin 3 → ℝ} (h : HasInputRadius r Sig) :
    HasInputRadius (r + 1) (tensorDiv inputShift Sig) := by
  refine hasInputRadius_pi.2 fun l => ?_
  change HasInputRadius (r + 1) fun ω => ∑ i : Fin 3, (Sig (inputShift (-coordVec i) ω) i l - Sig ω i l)
  have e : (fun ω => ∑ i : Fin 3, (Sig (inputShift (-coordVec i) ω) i l - Sig ω i l)) =
      ∑ i : Fin 3, fun ω => Sig (inputShift (-coordVec i) ω) i l - Sig ω i l := by
    funext ω
    simp
  rw [e]
  exact hasInputRadius_sum _ fun i _ =>
    rad_sub (rad_comp (rad_negCoordVec h i) fun w => w i l) (rad_mono (rad_comp h fun w => w i l) (by linarith))

variable {R : ℕ}

lemma rad_fluxTensor (hdeg : (phiRPoly R).natDegree ≤ 2 * R) {y : Input M → Fin 3 → ℝ} (h : HasInputRadius r y) :
    HasInputRadius (r + 1 + 4 * R) (fluxTensor R y) := by
  intro ω ω' hω
  funext k l
  have hk := hasInputRadius_fieldGrad (rad_comp h fun v => v k)
  have hl := hasInputRadius_fieldGrad (rad_comp h fun v => v l)
  exact hasInputRadius_upsilonROp hdeg (rad_sub (rad_comp hl fun v => v k) (rad_comp hk fun v => v l)) ω ω' hω

variable {sol : UpperSolMap M} {E J : ℝ} (α : ℝ) (hJ : 18 ≤ J) (hsol : SolLocal sol)
  (hdeg : (phiRPoly R).natDegree ≤ 2 * R)

include hJ hsol hdeg in
/-- **The input radii of `v`, `w`, `Σ_i`, `Y_i` and `p̃`.** -/
lemma rad_corr (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    let s := ((k : ℝ) + 4) * step J R
    HasInputRadius s (corrV sol E J α R i k) ∧ HasInputRadius s (corrW sol E J α R i k) ∧
      HasInputRadius s (corrSig sol E J α R a i k) ∧ HasInputRadius s (corrRes sol E J α R a i k) ∧
      HasInputRadius s (corrPt sol E J α R i k) := by
  intro s
  have hs := step_nonneg (J := J) (R := R)
  have hrow : (0 : ℝ) ≤ rowRange J := Nat.cast_nonneg _
  have hst : 2 * (rowRange J : ℝ) + 4 * R + 4 = step J R := rfl
  have hu : ∀ r, HasInputRadius r (unitField (M := M) i) := fun r => rad_constField _ _ r
  have hk := rad_iterF α R hJ hsol hdeg (E := E) (unitField i) hu k
  have hG : HasInputRadius (k * step J R + 2 * rowRange J) (corrG sol E J α R i k) :=
    rad_kF α hJ hsol (by positivity) hk
  have hpt : HasInputRadius ((k + 1 : ℕ) * step J R) (corrPt sol E J α R i k) :=
    rad_iterF α R hJ hsol hdeg (E := E) (unitField i) hu (k + 1)
  have hB : HasInputRadius ((k + 1 : ℕ) * step J R + 2 * rowRange J) (statApply sol E J (corrPt sol E J α R i k)) :=
    hasInputRadius_statApply hJ hsol (by positivity) hpt
  have hy : HasInputRadius ((k + 1 : ℕ) * step J R + 2 * rowRange J) (corrY' sol E J α R a i k) := by
    refine hasInputRadius_pi.2 fun j => ?_
    change HasInputRadius _ fun ω => statApply sol E J (corrPt sol E J α R i k) ω (some j) - a j
    exact rad_sub (rad_comp hB fun v => v (some j)) (hasInputRadius_const _)
  have hSig : HasInputRadius ((k + 1 : ℕ) * step J R + 2 * rowRange J + 1 + 4 * R) (corrSig sol E J α R a i k) :=
    rad_fluxTensor hdeg hy
  push_cast at hpt hB hSig
  refine ⟨?_, ?_, rad_mono hSig ?_, ?_, rad_mono hpt ?_⟩
  · have hv : HasInputRadius (k * step J R + 2 * rowRange J) (edgeF (corrG sol E J α R i k)) :=
      hasInputRadius_pi.2 fun j => rad_comp hG fun v => v (some j)
    refine rad_mono (hasInputRadius_upsilonROp hdeg (hasInputRadius_fieldDiv hv)) ?_
    simp only [s]
    nlinarith
  · exact rad_mono (rad_comp hG fun v => v none) (by simp only [s]; nlinarith)
  · simp only [s]
    nlinarith
  · have hT := rad_tensorDiv hSig
    refine hasInputRadius_pi.2 fun c => ?_
    rcases c with _ | j
    · change HasInputRadius s fun ω => statApply sol E J (corrPt sol E J α R i k) ω none - 0
      exact rad_sub (rad_mono (rad_comp hB fun v => v none) (by simp only [s]; nlinarith)) (hasInputRadius_const _)
    · change HasInputRadius s fun ω => statApply sol E J (corrPt sol E J α R i k) ω (some j) -
        (a j + tensorDiv inputShift (corrSig sol E J α R a i k) ω j)
      refine rad_sub (rad_mono (rad_comp hB fun v => v (some j)) (by simp only [s]; nlinarith))
        (rad_add (hasInputRadius_const _) (rad_mono (rad_comp hT fun v => v j) (by simp only [s]; nlinarith)))
  · simp only [s]
    nlinarith

include hJ hsol hdeg in
/-- **The input radii of `Σ_0` and `Y_0`.** -/
lemma rad_corr0 (ρ : ℝ) :
    HasInputRadius (J ^ (101 : ℝ) + 4 * R + 2) (corrSig0 sol E J R ρ) ∧
      HasInputRadius (J ^ (101 : ℝ) + 4 * R + 2) (corrRes0 sol E J R ρ) := by
  have hg : HasInputRadius (J ^ (101 : ℝ)) fun ω => auxMass sol E J ω 0 - ρ :=
    rad_sub (hasInputRadius_auxMass hJ hsol) (hasInputRadius_const _)
  have hS : HasInputRadius (J ^ (101 : ℝ) + 4 * R + 1) (corrSig0 sol E J R ρ) :=
    hasInputRadius_fieldGrad (hasInputRadius_upsilonROp hdeg hg)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  refine ⟨rad_mono hS (by linarith), ?_⟩
  have hD := hasInputRadius_fieldDiv hS
  rw [add_assoc _ (1 : ℝ) 1, one_add_one_eq_two] at hD
  exact rad_sub (rad_mono hg (by linarith)) hD

end QD.Lib.M11CorrectorFields
