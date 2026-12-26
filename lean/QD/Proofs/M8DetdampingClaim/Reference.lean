module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Lib.MomentForcing
public import QD.Lib.Walk
public import QD.Lib.VStarConj
public import QD.Lib.WardRef
public import QD.Lib.OrbSiteFacts

/-!
# The reference pair along the deterministic continuation, and displacements in a cube

§13.4: "Proposition 5.9 keeps the normalized operator error at most `Cμ`." The Lipschitz bound
of Proposition 5.9 compares the data `(v, X)` with the reference `(v_* 𝟙, K⁺_{s₁})`, which is a Ward pair (the scalar identity
`Δ = (λ - 1) v_*`, `λ = |m|⁻²`, with `S𝟙 = 𝟙`) whose continuation is the reference at the later time (`K⁺_t = (λ - tS)⁻¹`). The
distance `distOpp` bounds the normalized operator error `(τ + |Δ|)‖X - X'‖`.

For `h > n` the walk moments (7.45) follow from `‖Z^{[keᵢ]}‖ ≤ (2n)ᵏ‖Z‖` in a cube of side `n`
(`Z^{[(k+1)eᵢ]} = DZ^{[keᵢ]} - Z^{[keᵢ]}D` with `D = diag(xᵢ - aᵢ)`, `‖D‖ ≤ n`).
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8DetdampingClaim

open QD.Lib.Moment QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The continuation of the reference** is the reference at the later time: `(1 - (t - s)K_sS)⁻¹K_s = K_t`. -/
lemma continuation_ref (S : Matrix Λ Λ ℝ) {m₁ m₂ : ℂ} {s t : ℝ}
    (hs : IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S))
    (ht : IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S)) :
    continuation S (t - s) (walkKernel S s m₁ m₂) = walkKernel S t m₁ m₂ := by
  set As := walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S with hAs
  set At := walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S with hAt
  have hds : IsUnit As.det := (Matrix.isUnit_iff_isUnit_det As).1 hs
  have hdt : IsUnit At.det := (Matrix.isUnit_iff_isUnit_det At).1 ht
  have hKs : walkKernel S s m₁ m₂ = As⁻¹ := rfl
  have hKt : walkKernel S t m₁ m₂ = At⁻¹ := rfl
  have hfac : 1 - (((t - s : ℝ)) : ℂ) • (As⁻¹ * cplx S) = As⁻¹ * At := by
    have h1 : As⁻¹ * As = 1 := Matrix.nonsing_inv_mul As hds
    have h2 : At = As - (((t - s : ℝ)) : ℂ) • cplx S := by
      rw [hAt, hAs]
      push_cast
      rw [sub_smul]
      abel
    rw [h2, Matrix.mul_sub, h1, Matrix.mul_smul]
  have hdu : IsUnit (As⁻¹ * At).det := by
    rw [Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det As hds)).mul hdt
  rw [continuation, hKs, hfac, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv As hds, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv As hds, Matrix.mul_one, hKt]

/-- The distance bounds the normalized operator error. -/
lemma le_distOpp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ) :
    ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X - X')) ≤ distOpp S 𝒬 τ Δ vs v X v' X' := by
  rw [distOpp]
  exact (le_add_self).trans (le_self_add)

/-- One more displacement in a cube: `Z^{[(k+1)eᵢ]} = DZ^{[keᵢ]} - Z^{[keᵢ]}D`, `D = diag(xᵢ - aᵢ)`. -/
lemma dsp_succ (a : Fin 3 → ℤ) (i : Fin 3) (k : ℕ) (Z : Matrix Λ Λ ℂ) :
    dsp i (k + 1) Z = Matrix.diagonal (fun p : Λ => (((p.1 i - a i : ℤ)) : ℂ)) * dsp i k Z -
      dsp i k Z * Matrix.diagonal (fun p : Λ => (((p.1 i - a i : ℤ)) : ℂ)) := by
  ext p q
  simp only [dsp, siteDisplace, QD.Lib.displacementMonomial_single, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Pi.sub_apply]
  push_cast
  ring

/-- **Displacements in a cube of side `n`**: `‖Z^{[keᵢ]}‖ ≤ (2n)ᵏ‖Z‖`. -/
lemma norm_dsp_le_cube {n : ℕ} (hΛ : IsCubeOfSide Λ n) (i : Fin 3) (k : ℕ) (Z : Matrix Λ Λ ℂ) :
    ‖dsp i k Z‖ ≤ (2 * n) ^ k * ‖Z‖ := by
  obtain ⟨a, ha⟩ := hΛ
  set D := Matrix.diagonal (fun p : Λ => (((p.1 i - a i : ℤ)) : ℂ)) with hD
  have hDn : ‖D‖ ≤ n := by
    rw [hD, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun p => ?_
    have hp : p.1 ∈ cube a n := ha ▸ p.2
    rw [cube, box, Finset.mem_Icc] at hp
    have h1 : a i + 1 ≤ p.1 i := hp.1 i
    have h2 : p.1 i ≤ a i + n := hp.2 i
    have h3 : |p.1 i - a i| ≤ (n : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast h3
  induction k with
  | zero => simp [dsp_zero]
  | succ k ih =>
    rw [dsp_succ a, ← hD]
    calc ‖D * dsp i k Z - dsp i k Z * D‖ ≤ ‖D‖ * ‖dsp i k Z‖ + ‖dsp i k Z‖ * ‖D‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ n * ((2 * n) ^ k * ‖Z‖) + (2 * n) ^ k * ‖Z‖ * n := by
          gcongr
      _ = (2 * n) ^ (k + 1) * ‖Z‖ := by ring

end QD.M8DetdampingClaim
