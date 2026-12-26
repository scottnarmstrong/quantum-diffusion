module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M1.Transforms
public import QD.Lib.CrudeMono

/-!
# Lemma 14.8, Step 1 at a level

"Apply (G5) at the level of `J_-` to the two data on this larger cube with the energy `E_*`, one grid and the single
parameters at the two imaginary parts. For the strict and relaxed bounds of Lemma 14.6 take `M^{-0.40}` …,
`J_-^{0.8ν₀}` … for the matrix, profile and diagonal bounds, and `1/5` … for the displacement errors."

`StrictAt` is the strict family of Lemma 14.6 at one upper parameter, exactly as it is written inside
`QD.M9Imaginary.Stmt` (the `let Strict`). `strictAt_of_good` derives it from a good input whose datum has the single
parameter `z` (clause (G5) of Definition 3.2).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.M9Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The strict family of Lemma 14.6 at the single upper parameter `z` (proof of Lemma 14.8), the `Strict z`
of
`QD.M9Imaginary.Stmt`, with `s = s_{J_-}`, `τ = J_-^{-2}`, crude constant `J_-^{0.8ν₀}` and threshold `μ`. -/
def StrictAt (S : Matrix Λ Λ ℝ) (Cpr q₀ Cemp ν₀ Jm μ : ℝ) (𝒢 : Finpartition Λ) (z : ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧ ∃ g : Λ → ℂ, IsUpperSolution H' S (timeOf Jm) z g ∧
    CrudeBoundsCore Cpr q₀ Jm (Jm ^ (0.8 * ν₀)) H' (shiftedResolvent H' S (timeOf Jm) z g) ∧
    (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q → ExcessesAtMost Cemp μ Q (shiftedResolvent H' S (timeOf Jm) z g) g) ∧
    distFromWalk S (cellAverage 𝒢) (timeOf Jm) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
        (twoRes (shiftedResolvent H' S (timeOf Jm) z g) (shiftedResolvent H' S (timeOf Jm) z g)ᴴ) ≤ ENNReal.ofReal μ ∧
    distSame (tauOf Jm) z.im (twoRes (shiftedResolvent H' S (timeOf Jm) z g) (shiftedResolvent H' S (timeOf Jm) z g))
        (walkKernel S (timeOf Jm) (scStieltjes z) (scStieltjes z)) ≤ μ ∧
    ∀ i, displacementError (tauOf Jm) z.im i
        (twoRes (shiftedResolvent H' S (timeOf Jm) z g) (shiftedResolvent H' S (timeOf Jm) z g)ᴴ)
        (walkKernel S (timeOf Jm) (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 5

/-- **(G5) gives the strict family** at the single parameter of the datum (proof of Lemma 14.8): the crude constant
`J^{3ν₀/4}`
is at most `J^{0.8ν₀}`, and the two errors `C_G M^{-0.41}`, `C_G M^{-0.43}` of (G5) are at most the threshold `μ`. -/
theorem strictAt_of_good {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ γ₃ CG J E μ a e : ℝ} {𝒢 : Finpartition Λ} {z : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hgood : Good S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [z] a e H) (hJ : 1 ≤ J)
    (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀)
    (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ) (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    StrictAt S Cpr q₀ Cemp ν₀ J μ 𝒢 z H := by
  obtain ⟨hH, hr, g, -, -, gZ, hsol, hG⟩ := hgood
  have hz : z ∈ [z] := List.mem_singleton_self z
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hprofile : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1 := by
    intro x y
    unfold profile
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hmono : J ^ (3 * ν₀ / 4) ≤ J ^ (0.8 * ν₀) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hν])
  have htau : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  refine ⟨hH, hr, gZ z, hsol z hz, ?_, ?_, ?_, ?_, ?_⟩
  · exact QD.Lib.CrudeMono.crude_mono (hG.1 z hz) hprofile (Real.rpow_pos_of_pos hJ0 _) hmono
  · intro Q hQ hsides
    obtain ⟨hfirst, hsecond⟩ := hG.2.1 z hz Q hQ hsides
    exact ⟨hfirst.trans hform, hsecond.trans hform⟩
  · exact (hG.2.2.1 z hz z hz).1.trans (ENNReal.ofReal_le_ofReal hform)
  · have herr := (hG.2.2.1 z hz z hz).2
    have him : 0 ≤ tauOf J + z.im := add_nonneg htau.le (hsol z hz).1.le
    have hinv : heightLength (tauOf J) z.im ^ (-2 : ℝ) = tauOf J + z.im := by
      rw [heightLength, ← Real.rpow_mul him, show (-(1 / 2 : ℝ)) * -2 = 1 by norm_num, Real.rpow_one]
    rw [sameSignError, hinv] at herr
    rw [distSame]
    exact herr.trans hsame
  · intro i
    refine (hG.2.2.2.1 z hz i).trans ?_
    unfold Numbers.displacementBound
    norm_num

end QD.M9Transport
