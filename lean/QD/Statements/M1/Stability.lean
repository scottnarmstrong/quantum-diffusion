module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Proposition 5.1 (The shifted resolvent): the exact statement

Source: §5 to §5.1 (standing assumptions of §5 and the objects), proof Proposition 5.1.
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace QD.Stability

/-- **Proposition 5.1 (The shifted resolvent)**.

Standing assumptions of §5: a field `c` satisfying (C3) with a constant `c_* ∈ (0, 1/12]` (§1.2), a cube
of side `n` — also a coordinate box — and its walk `S`. Lean: `c_*` with `0 < c_* ≤ 1/12`, `Λ` with `IsBox Λ` (a
cube is a box), `c : Cond` with `∀ x j, c_* ≤ c x j` and `∀ x, c.degree x ≤ 1/2`, `S = walkMatrix c Λ`; `M ≥ 1` orbitals (the
paper's `M` is a number of orbitals; `M⁻¹` in the trace field needs it).

Clause map (paper clause; Lean form; difference and reason):
* "Let `H'` be Hermitian on `ℓ²(Λ; ℂ^M)` and let `s ∈ [0,1]`": `H'.IsHermitian`, `0 ≤ s ≤ 1`; `τ = 1 - s`.
* "For `Im z > 0`, there is a unique solution of (5.1) with `Im g ≥ 0`": `∀ z, 0 < z.im → ∃! g, IsUpperSolution H' S s z g`
  (`IsUpperSolution` = `Im z > 0`, `SolvesShifted` (invertibility and the trace equation), `Im g ≥ 0`: the uniqueness
  clauses are stated with exactly this predicate).
* "It satisfies (5.3): `Im gₓ = ∑_y X_s(z, z̄)ₓᵧ (Im z + τ (S Im g)_y)`": for every upper solution, with `G = G_s(z)`,
  `X_s(z, z̄) = twoRes G Gᴴ` (`G_s(z̄) = G_s(z)^*`, §5.1), as an identity of complex numbers.
  Added conclusion (proved at the proof of Proposition 5.1 "Lemma 5.2 gives (5.3) and `Im g > 0` for every solution with
  `Im g ≥ 0`"): `Im g > 0`. It is used by Lemma 5.4 (`ϱ = max v / min v`), Lemma 5.7 (the weight `Im g`) and §6.
* "The matrix `Id - τ X_s^{++} S` is invertible": for every upper solution, `IsUnit (1 - τ • (twoRes G G * S))`.
* "For `z = E` real and `τ > 0`, a solution with `τ S Im g > 0` and `Id - τ X_s^{++} S` invertible is unique among such solutions":
  for `τ > 0` the hypotheses are exactly `IsPositiveBranch H' S s E g` (`s < 1`, solution at `z = E`, `S Im g > 0`, the Jacobian
  invertible); uniqueness: every `g'` with `IsPositiveBranch H' S s E g'` equals `g`.
* "and is the limit from the upper half-plane": for every family `gU η` of upper solutions at `E + iη`, `η > 0` (unique by the
  first clause), `gU η → g` and `G_s(E + iη) → G_s(E)` as `η ↓ 0` (`𝓝[>] 0`). The convergence of the resolvents is the meaning of
  "the branch is the limit" used at the proof of Proposition 12.1 (estimates pass to the limit) and follows from that of `g` by
  continuity of the
  inverse; it is stated so that users need not redo it.
  Added conclusion (by Lemma 5.2 at `η = 0` ): `Im g > 0` on the positive branch.

Uses of the statement (paper lines read): Lemma 5.3, Lemma 5.4, Lemma 5.7 (the branches and `Im g > 0`);
Lemma 6.17 (`-Im G⁻¹ ⪰ η`, immediate from the equation and `Im g ≥ 0`); proof of Lemma 15.4, proof of Lemma 19.9,
proof of Corollary 12.2, §13.2, proof of Lemma 13.7, proof of Lemma 14.17, proof of Lemma 14.19, proof of Lemma 15.5 (identification
by uniqueness: the two uniqueness clauses) (limit from the upper half-plane, with the resolvents); proof of Lemma 14.6, proof of Lemma
14.10; §10.2; §11.2; proof of Proposition 12.3
(uniqueness after compactness and the implicit function theorem); §16.3 (existence of the upper solution); §6–§9 generally
(the Jacobian clause). The definitions Definition 3.1, Definition 3.2, Definition 8.1 presuppose the uniqueness clauses.

Not vacuous: at `H' = 0`, `s = 0` the upper solution is `msc(z) 𝟙` (`ShiftedZeroClaim`); all hypotheses are satisfiable (one-site
box, `c = constCond (1/12)`, `c_* = 1/12`, `H' = 0`; see the `example` below). No junk value: the resolvents are read only at
solutions, where `SolvesShifted` asserts invertibility; the Jacobian clause asserts invertibility. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    let S := walkMatrix c Λ
    let τ : ℝ := 1 - s
    -- existence and uniqueness of the upper solution
    (∀ z : ℂ, 0 < z.im → ∃! g : Λ → ℂ, IsUpperSolution H' S s z g) ∧
    -- (5.3), `Im g > 0` and the invertible Jacobian, for every upper solution
    (∀ z : ℂ, ∀ g : Λ → ℂ, IsUpperSolution H' S s z g →
      let G := shiftedResolvent H' S s z g
      (∀ x, (((g x).im : ℝ) : ℂ) =
          ∑ y, twoRes G Gᴴ x y * ((z.im : ℂ) + (τ : ℂ) * (cplx S *ᵥ fun y' => (((g y').im : ℝ) : ℂ)) y)) ∧
        (∀ x, 0 < (g x).im) ∧
        IsUnit (1 - (τ : ℂ) • (twoRes G G * cplx S))) ∧
    -- at a real energy: uniqueness of the positive branch, `Im g > 0`, and the limit from the upper half-plane
    (0 < τ → ∀ E : ℝ, ∀ g : Λ → ℂ, IsPositiveBranch H' S s E g →
      (∀ g' : Λ → ℂ, IsPositiveBranch H' S s E g' → g' = g) ∧
        (∀ x, 0 < (g x).im) ∧
        ∀ gU : ℝ → Λ → ℂ, (∀ η : ℝ, 0 < η → IsUpperSolution H' S s ⟨E, η⟩ (gU η)) →
          Tendsto gU (𝓝[>] 0) (𝓝 g) ∧
            Tendsto (fun η : ℝ => shiftedResolvent H' S s ⟨E, η⟩ (gU η)) (𝓝[>] 0)
              (𝓝 (shiftedResolvent H' S s (E : ℂ) g)))

/-- The standing hypotheses are satisfiable: a one-site box and the constant field `1/12` satisfy (C3) with `c_* = 1/12`. -/
example : IsBox ({0} : Finset (Fin 3 → ℤ)) ∧ (∀ x j, (1 / 12 : ℝ) ≤ constCond (1 / 12) x j) ∧
    ∀ x, (constCond (1 / 12)).degree x ≤ 1 / 2 := by
  refine ⟨⟨0, 0, le_rfl, ?_⟩, fun _ _ => le_rfl, fun x => ?_⟩
  · simp [box]
  · simp only [Cond.degree, constCond, Fin.sum_univ_three]
    norm_num

end QD.Stability
