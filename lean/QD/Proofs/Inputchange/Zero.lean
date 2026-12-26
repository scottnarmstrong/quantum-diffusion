module

public import QD.Defs.M6.Initial
public import QD.Defs.M7.Continuation
public import QD.Lib.Transforms
public import QD.Lib.RealDataDiff

/-!
# Proposition 12.3: no orbitals, and unchanged data

With `M = 0` the orbital space `ℓ²(Λ; ℂ⁰)` is zero: every orbital matrix is `0`, so `H + V = H`, every trace field solving
(5.1) is `0` (`gₓ = M⁻¹ Tr(Pₓ G) = 0`), and there is no positive branch on a nonempty `Λ` (`S Im g > 0` fails).
In that case every change of the statement is the change between equal data, which is `0` (`changes_of_eq`, `distOpp_self`,
`distSame_self`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

open QD.Lib.RealDataDiff

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Every two orbital matrices without orbitals coincide. -/
lemma finZero_eq (A B : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ) : A = B :=
  Matrix.ext fun p _ => p.2.elim0

lemma siteTrace_finZero (Z : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ) (x : Λ) : siteTrace Z x = 0 := by
  simp [siteTrace]

/-- Without orbitals, a solution of (5.1) is `0`. -/
lemma eq_zero_of_solves {H : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : SolvesShifted H S s z g) : g = 0 := by
  funext x
  rw [h.2 x, siteTrace_finZero]
  rfl

/-- Without orbitals, there is no positive branch on a nonempty set of sites. -/
lemma not_isPositiveBranch_finZero [Nonempty Λ] {H : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ}
    {g : Λ → ℂ} : ¬ IsPositiveBranch H S s E g := by
  intro h
  have e := eq_zero_of_solves h.2.1
  subst e
  have hx := h.2.2.1 (Classical.arbitrary Λ)
  simp [Matrix.mulVec, dotProduct] at hx

/-- Without orbitals, an upper solution of `H` is one of `H + V`, and every upper solution is `0`. -/
lemma isUpperSolution_finZero {H V : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : IsUpperSolution H S s z g) : IsUpperSolution (H + V) S s z g := by
  rwa [finZero_eq (H + V) H]

lemma matOpNorm_zero' {n : Type*} [Fintype n] [DecidableEq n] : matOpNorm (0 : Matrix n n ℂ) = 0 := by
  simp [matOpNorm]

lemma profile_nonneg {Cpr q J : ℝ} (hq : 0 < Cpr * q * J) (x y : Fin 3 → ℤ) : 0 ≤ profile Cpr q J x y := by
  unfold profile
  have h0 : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have h1 : 0 ≤ (supDist x y : ℝ) / (Cpr * q * J) := div_nonneg h0 hq.le
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

/-- **Unchanged data.** When `H + V = H` and `g' = g`, all six clauses of `Changes` hold (every change is `0`). -/
theorem changes_of_eq {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hV : H + V = H) (hg : g' = g) (hJ : 0 < J) {Cpr : ℝ} {q₀ : ℕ} (hq : 0 < Cpr * q₀ * J) (Cemp : ℝ)
    (K : Matrix Λ Λ ℂ) :
    |matOpNorm (H + V) - matOpNorm H| ≤ J ^ (-100 : ℝ) ∧
      (∀ x, ‖g' x - g x‖ ≤ J ^ (-100 : ℝ)) ∧
      (∀ x y, matOpNorm (block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y) ≤
        J ^ (-100 : ℝ) * profile Cpr q₀ J x.1 y.1) ∧
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent (H + V) S (timeOf J) z g') x x) -
        matImPart (block (shiftedResolvent H S (timeOf J) z g) x x)) ≤ J ^ (-100 : ℝ)) ∧
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
        |excessNorm Q Cemp (fun x => matOpNorm (block (shiftedResolvent (H + V) S (timeOf J) z g') x x)) -
            excessNorm Q Cemp (fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x x))| ≤
          J ^ (-100 : ℝ) ∧
        |excessNorm Q Cemp (fun x => ((g' x).im)⁻¹) - excessNorm Q Cemp (fun x => ((g x).im)⁻¹)| ≤ J ^ (-100 : ℝ)) ∧
      (∀ i : Fin 3,
        |displacementError (tauOf J) z.im i
              (twoRes (shiftedResolvent (H + V) S (timeOf J) z g') (shiftedResolvent (H + V) S (timeOf J) z g')ᴴ) K -
            displacementError (tauOf J) z.im i
              (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ) K| ≤
          J ^ (-100 : ℝ)) := by
  subst hg
  rw [hV]
  have hp : 0 ≤ J ^ (-100 : ℝ) := Real.rpow_nonneg hJ.le _
  have hb : ∀ x y : Λ, block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = 0 := fun _ _ => rfl
  simp only [sub_self, abs_zero, norm_zero, hb, matOpNorm_zero']
  exact ⟨hp, fun _ => hp, fun x y => mul_nonneg hp (profile_nonneg hq _ _), fun _ => hp, fun _ _ _ => ⟨hp, hp⟩,
    fun _ => hp⟩

/-- The distance between equal data is `0`. -/
lemma distOpp_self {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vStar : ℂ)
    (v : n → ℂ) (X : Matrix n n ℂ) : distOpp S 𝒬 τ Δ vStar v X v X = 0 := by
  simp [distOpp, matOpNorm_zero', QD.Lib.Transforms.relNorm_zero]

lemma distSame_self {n : Type*} [Fintype n] [DecidableEq n] (τ η : ℝ) (X : Matrix n n ℂ) : distSame τ η X X = 0 := by
  simp [distSame, matOpNorm_zero']

end QD.Inputchange
