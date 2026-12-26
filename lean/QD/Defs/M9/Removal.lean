module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Shifted

/-!
# Subcubes, the inverse on the support of a correction, the trial series (§§14.8–14.10)

Source: §14.11 ( the subcube of side `⌈J^{80}⌉` centered at a site and shifted inwards at
the physical faces), proof of Lemma 14.17 ((14.29): `Ψ = (Id + VG̃_{𝒜𝒜})⁻¹V`) (the trial series and the trial
trace map of Step 3 of Lemma 14.17). The objects of the proof of Lemma 14.17 used again in Lemma 14.18 are defined here.

The resolvent with the fixed corrected trace, `G' = (H^Λ_{s_J} - E - τ diag(S g̃))⁻¹`, is `QD.shiftedResolvent H' S s_J E g̃`;
the subcube matrix is `QD.hermitianBM` with the walk matrix of the subcube.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The subcube of side `m` centered at the site `x` and shifted inwards at the faces of the cube `cube a₀ n`
(§14.11; also proof of Lemma 14.5, proof of Lemma 14.8, proof of Lemma 14.9): in each coordinate the interval
`{xᵢ - ⌈m/2⌉ + 1, …, xᵢ - ⌈m/2⌉ + m}` (centered at
`xᵢ`; for even `m` one site more on the right), translated by the least amount that puts it inside `{a₀ᵢ + 1, …, a₀ᵢ + n}`.
Meaningful for `m ≤ n`. -/
def inwardSubcube (a₀ : Fin 3 → ℤ) (n : ℕ) (x : Fin 3 → ℤ) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  cube (fun i => max (a₀ i) (min (x i - ((m + 1) / 2 : ℕ)) (a₀ i + n - m))) m

/-- The matrix `Ψ = (Id + V G̃_{𝒜𝒜})⁻¹ V` on the support `𝒜` of the correction `V`, extended by zero (proof of Lemma 14.17,
(14.29); also `Ψᵢ` of the proof of Lemma 14.7). Written on the whole space as `(Id + V G̃)⁻¹ V`: for `V = P_𝒜 V P_𝒜` the matrix
`Id + V G̃` is block triangular with diagonal blocks `Id + V_{𝒜𝒜} G̃_{𝒜𝒜}` and `Id`, so the two are invertible together and the
formula is the paper's `Ψ` extended by zero. Statements assert the invertibility. -/
noncomputable def supportInverse (V Gt : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 + V * Gt)⁻¹ * V

/-- The partial sums `∑_{a < K} G (D G)^a` of the series expanding `(G⁻¹ - D)⁻¹` from `G` with the insertion `D` (the trial
series of the proof of Lemma 14.17, with `G = G'` and `D = τ diag(S w)`; truncated in Lemma 14.18 ). -/
noncomputable def neumannPartial (G D : Matrix ι ι ℂ) (K : ℕ) : Matrix ι ι ℂ :=
  ∑ a ∈ Finset.range K, G * (D * G) ^ a

/-- The trial trace map of the proof of Lemma 14.17: `w ↦ ⟨(H' - E - τ diag(S(g̃ + w)))⁻¹⟩ - g̃`, the normalized diagonal block
traces
of the shifted resolvent with the trial trace `g̃ + w` minus `g̃`. Its fixed point `w` gives the positive branch `g = g̃ + w`
. -/
noncomputable def trialTraceMap (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s E : ℝ) (gt w : Λ → ℂ) : Λ → ℂ :=
  fun x => siteTrace (shiftedResolvent H' S s (E : ℂ) (gt + w)) x - gt x

end QD
