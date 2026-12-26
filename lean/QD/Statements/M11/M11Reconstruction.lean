module

public import QD.Defs.M11.Forms

/-!
# Lemma 16.6: the exact statement
-/

@[expose] public section

namespace QD.M11Reconstruction

/-- **Lemma 16.6** (constructions §16.3; proof Lemma 16.6).

Clause map (paper clause; Lean form; difference and reason):

* Partitions: the translate `t` of the partition of `ℤ³` into cubes of side `L = ⌈J⌉` (`J ≥ 1`); on a cube `Λ = cube a n`
  the merged partition `QD.cubeBox a n t L` ("On `Λ` intersect the coordinate intervals with the cube and merge each nonempty
  short end interval with its neighbor"); "on the infinite partition": `QD.latticeBox t L`. Boxes are indexed by `m ∈ ℤ³`, so `Q +
  k` is the box of index `m + k`.
* Reconstruction: `u_Q°`, `b_{QQ'}` are `QD.reconU`, `QD.reconB`; the terms of (16.13) are `QD.meansTerm` with the
  blocks `Rblk` (on the cube the real entries of `𝓡`; "with arbitrary blocks in place of `𝓡_{Q,Q+k}`" on the infinite partition:
  the statement is for arbitrary `Rblk : ℤ³ × ℤ³ → ℝ` in both cases, which contains the cube case).
* "For each offset `k`, the terms … with `Q' = Q + k`, multiplied by `J^{-2}`, define by polarization a form on all fields of norm
  at most `C(1+|k|)² sup_Q ‖𝓡_{Q,Q+k}‖`": the quadratic form `q_k(p) = J^{-2} ∑_m meansTerm(m, m+k)` (`∑ᶠ`: for finitely supported
  `p` and fixed `k` only finitely many terms are nonzero, and on the cube only finitely many boxes are nonempty) and its
  polarization `QD.polarize q_k p p'`; for every `K` bounding all block norms `‖Rblk|_{Q_m × Q_{m+k}}‖` (operator norm of the
  block, as a square matrix on `Q_m ∪ Q_{m+k}` vanishing off `Q_m × Q_{m+k}`), `|q_k(p, p')| ≤ C(1+|k|)²K‖p‖‖p'‖`. The `sup` is
  replaced by any bound `K` (equivalent, and no junk supremum). The norm of a field is its `ℓ²` norm; on the cube, over the
  components the cube form reads (sites of `Λ`, their scalar and the internal bonds from them). Fields are finitely supported (the
  infinite case; the form extends by continuity, §16.3). `C` is absolute (Poincaré; `∃ C` first).

Satisfiable: `p = 0`.

Uses: Lemma 16.7 ((16.14) on the whole finite partition), Proposition 16.1 (through (16.18) ), Proposition 16.3 ((16.15)).

Words of the paper's proof: Poincaré inequality, contraction of orthogonal projections, difference of means on adjacent pairs,
bounded overlap along paths, triangle inequality, `‖𝟙_Q‖ ≤ CJ^{3/2}`, Cauchy–Schwarz. -/
def Stmt : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 1 ≤ J → ∀ (t k : Site) (Rblk : Site → Site → ℝ) (K : ℝ),
    let L : ℕ := ⌈J⌉₊
    let blockNorm : Finset Site → Finset Site → ℝ := fun Q Q' =>
      matOpNorm (Matrix.of fun x y : (Q ∪ Q' : Finset Site) => if x.1 ∈ Q ∧ y.1 ∈ Q' then Rblk x.1 y.1 else 0)
    let qForm : (Site → Finset Site) → EdgeScalarField Site → ℝ := fun boxes p =>
      J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J boxes Rblk p m (m + k)
    -- the cube `cube a n` with its merged partition
    (∀ (a : Site) (n : ℕ), (∀ m, blockNorm (cubeBox a n t L m) (cubeBox a n t L (m + k)) ≤ K) →
      let Λ := cube a n
      let cubeNorm : EdgeScalarField Site → ℝ := fun p =>
        √(∑ x ∈ Λ, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0))
      ∀ p p' : EdgeScalarField Site,
        |polarize (qForm (cubeBox a n t L)) p p'| ≤ C * (1 + Site.norm k) ^ 2 * K * cubeNorm p * cubeNorm p') ∧
    -- the infinite partition with arbitrary blocks
    ((∀ m, blockNorm (latticeBox t L m) (latticeBox t L (m + k)) ≤ K) →
      ∀ p p' : EdgeScalarField Site, (Function.support fun x => ∑ c, p x c ^ 2).Finite →
        (Function.support fun x => ∑ c, p' x c ^ 2).Finite →
        |polarize (qForm (latticeBox t L)) p p'| ≤
          C * (1 + Site.norm k) ^ 2 * K * √(∑ᶠ x : Site, ∑ c, p x c ^ 2) * √(∑ᶠ x : Site, ∑ c, p' x c ^ 2))

end QD.M11Reconstruction
