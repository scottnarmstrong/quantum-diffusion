module

public import QD.Defs.M11.Forms

/-!
# Claim `MeansClaim` (§16.3, the expansion (16.13)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.MeansClaim

/-- **Claim `MeansClaim`**, §16.3 ("The cancellation used in (16.12) gives (16.13) …
Indeed, expand `u` as the fluctuation and the constant on each cell. Symmetry gives twice the mixed term, in which the row sum
permits subtracting `v_Q` from `v_{Q'}`. The two zero sums cancel the squares of the individual means in the last term."), with
  ("Both constructions agree with the preceding ones when `p_e = ∂v`").

Clause map (paper clause; Lean form; difference and reason):

* "the cancellation used in (16.12)": `𝓡` is real symmetric with zero row sums (hence zero column sums): `𝓡 = 𝓡ᵗ`, `𝓡𝟙 = 0`
  ("since `𝓡𝟙 = 0`"; `𝓡` is the symmetric part, §16.2). The claim is deterministic: for every such matrix.
* "For a fixed partition": the merged partition `QD.cubeBox a n t ⌈J⌉` of `Λ = cube a n` (translate `t`), `J ≥ 1`.
* (16.13) for `u = v + Jw`: `⟨u, 𝓡u⟩ = ∑_{Q,Q'} (…)`, the sum over ordered pairs of boxes (indices `m, m'`, `∑ᶠ`: only
  finitely many boxes are nonempty), with the terms written through the reconstruction of the field `p = (∂v, w)` (`QD.meansTerm`,
  `QD.reconU`, `QD.reconB`): these agree with `u_Q° = (u - v_Q)|_Q` and `b_{QQ'} = v_{Q'} - v_Q` when `p_e = ∂v`, so the
  claim states (16.13) and the agreement at once. `∂v` is taken on the internal bonds of `Λ` (zero on the others).

Satisfiable: `𝓡 = 0`.

Uses: Lemma 16.6 ("the terms on the right of (16.13)"), Proposition 16.1 (226: `B^Λ` and `B_J`
are defined from the right side).

Words of the paper's justification: fluctuation plus constant on each cell; symmetry; row sums; zero sums. -/
def Stmt : Prop :=
  ∀ J : ℝ, 1 ≤ J → ∀ (a t : Site) (n : ℕ),
    let Λ := cube a n
    ∀ R : Matrix Λ Λ ℝ, R.IsSymm → R *ᵥ (fun _ => 1) = 0 →
    ∀ v w : Λ → ℝ,
      let u : Λ → ℝ := v + J • w
      let p : EdgeScalarField Site := fun x c =>
        match c with
        | some i => if x ∈ Λ ∧ x + coordVec i ∈ Λ then siteValue v (x + coordVec i) - siteValue v x else 0
        | none => siteValue w x
      u ⬝ᵥ (R *ᵥ u) = ∑ᶠ mm : Site × Site, meansTerm J (cubeBox a n t ⌈J⌉₊) (matOnSites R) p mm.1 mm.2

end QD.MeansClaim
