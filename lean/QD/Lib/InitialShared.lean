module

public import QD.Lib.Transforms
public import QD.Lib.Resolvent
public import QD.Lib.SupDist
public import QD.Defs.M6.Stopping

/-!
# Library: small facts shared with Proposition 10.3

The transform of a real site function at `Δ = 0` and real `v_*` is equal to its transpose after conjugation (general form of
`QD.M1Grid.conjTranspose_transformT`, `QD/Proofs/M1Grid.lean`), and the entries of `𝒳(G, G^*)` have modulus equal to their real
part (general form of `QD.M6Rows.norm_twoRes_eq`, `QD/Proofs/M6Rows/Facts.lean`, over any finite site type). Also the
symmetry of the profile `f_h` (`QD.M6Rows.sqProfile_symm`, `QD/Proofs/M6Rows/Glue.lean`).
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.InitialShared

/-- The transform of a real site function at `Δ = 0` and real `v_*` is real: `Tᴴ = Tᵀ`. -/
lemma conjTranspose_transformT {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ) (τ a : ℝ) (v : Λ → ℝ) :
    (transformT (cellAverage 𝒢) τ 0 (a : ℂ) (fun x => (v x : ℂ)))ᴴ =
      (transformT (cellAverage 𝒢) τ 0 (a : ℂ) (fun x => (v x : ℂ)))ᵀ := by
  ext x y
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact Complex.conj_eq_iff_im.2 (QD.Lib.Transforms.transformT_im 𝒢 τ a v y x)

/-- `𝒳(G, G^*)` is real and nonnegative: its modulus is its real part. -/
lemma norm_twoRes_conjTranspose {σ : Type*} [Fintype σ] {M : ℕ} (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖twoRes G Gᴴ x y‖ = (twoRes G Gᴴ x y).re := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  positivity

/-- The profile `f_h(x, y)` is symmetric in `x, y`. -/
lemma sqProfile_symm (Cpr q h : ℝ) (x y : Fin 3 → ℤ) : M6.sqProfile Cpr q h x y = M6.sqProfile Cpr q h y x := by
  unfold M6.sqProfile
  rw [QD.Lib.SupDist.supDist_comm]

end QD.Lib.InitialShared
