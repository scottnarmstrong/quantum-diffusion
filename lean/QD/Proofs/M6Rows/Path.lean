module

public import QD.Statements.M1.Stability
public import QD.Defs.M2.Directions
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.CoeffContinuity

/-!
# Lemma 10.11: continuity of `X⁺` along the stopped path

The path `H_t = hermitianBM S W t` is continuous when the Brownian paths are; the branch (upper solution, resp. positive branch)
is unique (Proposition 5.1), so the trace field of `Live` is the continuous one of `QD.M6TostopClaim`, and `X⁺_t` is continuous.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch of `Live` at the time `t`. -/
def Branch (S : Matrix Λ Λ ℝ) (E η : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (g : Λ → ℂ) : Prop :=
  if 0 < η then IsUpperSolution H' S t ⟨E, η⟩ g else IsPositiveBranch H' S t E g

lemma Branch.isUnit {S : Matrix Λ Λ ℝ} {E η : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {g : Λ → ℂ}
    (hη : 0 ≤ η) (h : Branch S E η H' t g) : IsUnit (shiftedArg H' S t ⟨E, η⟩ g) := by
  unfold Branch at h
  split_ifs at h with hp
  · exact h.2.1.1
  · have e : η = 0 := le_antisymm (not_lt.1 hp) hη
    have ez : (⟨E, η⟩ : ℂ) = (E : ℂ) := Complex.ext (by simp) (by simp [e])
    rw [ez]
    exact h.2.1.1

/-- Uniqueness of the branch (Proposition 5.1). -/
lemma Branch.unique (hStab : QD.Stability.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 0 < M) {E η : ℝ} (hη : 0 ≤ η)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : η = 0 → t < 1) {g₁ g₂ : Λ → ℂ} (h₁ : Branch (walkMatrix cd Λ) E η H' t g₁)
    (h₂ : Branch (walkMatrix cd Λ) E η H' t g₂) : g₁ = g₂ := by
  obtain ⟨hU, -, hP⟩ := hStab cstar hcs hcs' Λ hbox cd hcd hdeg M hM H' hH t ht0 ht1
  unfold Branch at h₁ h₂
  split_ifs at h₁ h₂ with hp
  · exact (hU ⟨E, η⟩ hp).unique h₁ h₂
  · have e : η = 0 := le_antisymm (not_lt.1 hp) hη
    have hτ : 0 < 1 - t := by linarith [ht e]
    exact ((hP hτ E g₂ h₂).1 g₁ h₁)

/-- The path `t ↦ H_t` is continuous when the Brownian paths are. -/
lemma continuous_path {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hW : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) :
    Continuous fun t : ℝ => hermitianBM S W t.toNNReal ω := by
  have e : (fun t : ℝ => hermitianBM S W t.toNNReal ω) =
      (fun v => QD.Lib.M6Path.input S v) ∘ fun t : ℝ => QD.Lib.M6Path.coords W t.toNNReal ω := rfl
  rw [e]
  exact (QD.Lib.M6Path.continuous_input S).comp
    (continuous_pi fun ι => (hW ι).comp continuous_real_toNNReal)

lemma path_hermitian {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    (hermitianBM S W t ω).IsHermitian ∧ IsRangeOne (hermitianBM S W t ω) :=
  ⟨QD.Lib.M6Path.isHermitian_input S _, QD.Lib.RangeOne.isRangeOne_sum_direction S _⟩

/-- `X⁺_t` is continuous along a continuous path of inputs and trace fields. -/
lemma continuousOn_twoRes_path {S : Matrix Λ Λ ℝ} {E η : ℝ} (hη : 0 ≤ η) {Hp : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : ℝ → Λ → ℂ} {s : ℝ} (hH : ContinuousOn Hp (Icc 0 s)) (hg : ContinuousOn g (Icc 0 s))
    (hb : ∀ t ∈ Icc 0 s, Branch S E η (Hp t) t (g t)) :
    ContinuousOn (fun t => twoRes (shiftedResolvent (Hp t) S t ⟨E, η⟩ (g t))
      (shiftedResolvent (Hp t) S t ⟨E, η⟩ (g t))ᴴ) (Icc 0 s) := by
  have hG := QD.Lib.CoeffContinuity.continuousOn_shiftedResolvent (s := fun t => t) S ⟨E, η⟩ hH hg continuousOn_id
    fun t ht => (hb t ht).isUnit hη
  exact QD.Lib.CoeffContinuity.continuousOn_twoRes hG (QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG)

end QD.M6Rows
