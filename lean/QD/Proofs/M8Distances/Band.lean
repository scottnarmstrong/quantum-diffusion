module

public import QD.Defs.M8.Stopping
public import QD.Lib.Displacement
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 13.8, Step 1: the band bound (13.19) (proof of Lemma 13.8)

"the block test at order `q_* eᵢ` in the largest coordinate of `x - y` gives
`‖G_{xy}‖ ≤ 2ℓ_in^{-0.01}(h̃ℓ_in^{2·10⁻⁸}/|x-y|_∞)^{q_*} ≤ ℓ_in^{-10⁻⁸q_*}` for `|x-y|_∞ > h̃ℓ_in^{3·10⁻⁸}`."

At an unstopped time-side the strict block test of (8.2) holds at order `q_* eᵢ` (tested since `q_* ≤ q_max`), with the
denominator `γ_{q_*} = h̃^{q_*}ℓ_in^{2·10⁻⁸q_*}` of (7.16). So the block bound holds at that side itself, without the
factor `2` (which the paper needs only when it passes a jump with (13.17)). The coordinate `i` is any coordinate with
`|xᵢ - yᵢ| > h̃ℓ_in^{3·10⁻⁸}` (the largest one when `|x-y|_∞` exceeds the threshold).

* `block_orbDisplaceNorm`: the block of a normalized displacement is a scalar multiple of the block.
* `jumpDenominators_single`: `γ_{q_*} = (h̃ℓ_in^{2·10⁻⁸})^{q_*}`.
* `band_of_test`: the deterministic inequality.
* `band_of_stopClauses`: (13.19) for `G` and `G^*` at a side where the clauses of the stopping rule hold.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The block of `Z^{(k)}` at `(x, y)` is `γ_{|k|}⁻¹ (x - y)^k Z_{xy}`. -/
lemma block_orbDisplaceNorm (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (orbDisplaceNorm γ k Z) x y =
      (((γ (multiIndexAbs k))⁻¹ : ℝ) * (displacementMonomial k (x.1 - y.1) : ℂ)) • block Z x y := by
  funext a b
  simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  ring

/-- `|q eᵢ| = q`. -/
lemma multiIndexAbs_single (i : Fin 3) (q : ℕ) : multiIndexAbs (Pi.single i q) = q := by
  simp [multiIndexAbs]

/-- The denominator of (7.16) at order `q_*` is `(h̃ ℓ_in^{2·10⁻⁸})^{q_*}`. -/
lemma jumpDenominators_self {L ht : ℝ} (hL : 0 ≤ L) (q : ℕ) :
    QD.M3.jumpDenominators L ht q q = (ht * L ^ (2 / 10 ^ 8 : ℝ)) ^ q := by
  simp only [QD.M3.jumpDenominators, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, lt_irrefl, ite_false,
    pow_zero, mul_one]
  rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL]

/-- The block test at order `q eᵢ`: `‖γ_q⁻¹ (xᵢ - yᵢ)^q Z_{xy}‖ < b` with `γ_q = (h̃ L^{2·10⁻⁸})^q` gives
`|xᵢ - yᵢ|^q ‖Z_{xy}‖ ≤ b (h̃ L^{2·10⁻⁸})^q`. -/
lemma pow_mul_le_of_test {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht b : ℝ} {q : ℕ} (hL : 0 ≤ L) (hht : 0 < ht)
    (hL0 : 0 < L) (i : Fin 3) {x y : Λ}
    (htest : ‖block (orbDisplaceNorm (QD.M3.jumpDenominators L ht q) (Pi.single i q) Z) x y‖ < b) :
    |((x.1 i - y.1 i : ℤ) : ℝ)| ^ q * ‖block Z x y‖ ≤ b * (ht * L ^ (2 / 10 ^ 8 : ℝ)) ^ q := by
  have hγ : 0 < (ht * L ^ (2 / 10 ^ 8 : ℝ)) ^ q := pow_pos (mul_pos hht (Real.rpow_pos_of_pos hL0 _)) q
  rw [block_orbDisplaceNorm, multiIndexAbs_single, jumpDenominators_self hL, QD.Lib.displacementMonomial_single,
    norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hγ] at htest
  have e : ‖(((x.1 - y.1) i ^ q : ℤ) : ℂ)‖ = |((x.1 i - y.1 i : ℤ) : ℝ)| ^ q := by
    rw [Complex.norm_intCast, Int.cast_pow, abs_pow, Pi.sub_apply]
  rw [e, mul_assoc, inv_mul_lt_iff₀ hγ] at htest
  linarith

/-- The deterministic band bound: if `|xᵢ - yᵢ| > h̃ L^{3·10⁻⁸}` and the block test at order `q eᵢ` holds with threshold
`b ≤ 1`, then `‖Z_{xy}‖ ≤ L^{-10⁻⁸ q}`, for `L ≥ 1`. -/
lemma band_of_test {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht b : ℝ} {q : ℕ} (hL : 1 ≤ L) (hht : 0 < ht)
    (hb : b ≤ 1) (i : Fin 3) {x y : Λ}
    (htest : ‖block (orbDisplaceNorm (QD.M3.jumpDenominators L ht q) (Pi.single i q) Z) x y‖ < b)
    (hfar : ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)|) :
    ‖block Z x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * q) := by
  have hL0 : 0 < L := by linarith
  have key := pow_mul_le_of_test hL0.le hht hL0 i htest
  set d := |((x.1 i - y.1 i : ℤ) : ℝ)|
  have hA : 0 < ht * L ^ (3 / 10 ^ 8 : ℝ) := mul_pos hht (Real.rpow_pos_of_pos hL0 _)
  have hd : 0 < d := hA.trans hfar
  -- `h̃ L^{2·10⁻⁸} = L^{-10⁻⁸} · h̃ L^{3·10⁻⁸} ≤ L^{-10⁻⁸} d`
  have hsplit : ht * L ^ (2 / 10 ^ 8 : ℝ) = L ^ (-(1 / 10 ^ 8 : ℝ)) * (ht * L ^ (3 / 10 ^ 8 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hL0]
    norm_num
  have hle : ht * L ^ (2 / 10 ^ 8 : ℝ) ≤ L ^ (-(1 / 10 ^ 8 : ℝ)) * d := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hfar.le (Real.rpow_nonneg hL0.le _)
  have hpow : (ht * L ^ (2 / 10 ^ 8 : ℝ)) ^ q ≤ (L ^ (-(1 / 10 ^ 8 : ℝ))) ^ q * d ^ q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_pos hht (Real.rpow_pos_of_pos hL0 _)).le hle q
  have hb0 : 0 ≤ b := (norm_nonneg _).trans htest.le
  have hdq : 0 < d ^ q := pow_pos hd q
  have h1 : d ^ q * ‖block Z x y‖ ≤ d ^ q * (L ^ (-(1 / 10 ^ 8 : ℝ))) ^ q := by
    calc d ^ q * ‖block Z x y‖ ≤ b * (ht * L ^ (2 / 10 ^ 8 : ℝ)) ^ q := key
      _ ≤ 1 * ((L ^ (-(1 / 10 ^ 8 : ℝ))) ^ q * d ^ q) :=
          mul_le_mul hb hpow (pow_nonneg (mul_pos hht (Real.rpow_pos_of_pos hL0 _)).le q) zero_le_one
      _ = d ^ q * (L ^ (-(1 / 10 ^ 8 : ℝ))) ^ q := by ring
  have h2 := le_of_mul_le_mul_left h1 hdq
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hL0.le] at h2

/-- `𝖻 = ℓ_in^{-0.01} ≤ 1` for `ℓ_in ≥ 1`. -/
lemma bJump_le_one {L : ℝ} (hL : 1 ≤ L) : QD.M4.bJump L ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

/-- (13.19) at a time-side where the clauses of the stopping rule hold with top order `q_max ≥ q_*`: for the upper solution
`g` they provide at `z_j`, both `G = G_t(z_j)` and `G^*` satisfy `‖G_{xy}‖ ≤ ℓ_in^{-10⁻⁸q_*}` whenever some coordinate has
`|xᵢ - yᵢ| > h̃ℓ_in^{3·10⁻⁸}`. -/
lemma band_of_stopClauses {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin μ : ℝ} {qpol qstar qmax : ℕ}
    {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {t : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hcl : M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t H qmax) (hq : qstar ≤ qmax) (hL : 1 ≤ ℓin)
    (hht : 0 < heightLength (1 - t) 0) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) :
    ∃ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g ∧
      ∀ G' ∈ ({shiftedResolvent H S t (M8.param E ℓ j) g, (shiftedResolvent H S t (M8.param E ℓ j) g)ᴴ} :
          Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        ∀ (i : Fin 3) (x y : Λ), heightLength (1 - t) 0 * ℓin ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| →
          ‖block G' x y‖ ≤ ℓin ^ (-(1 / 10 ^ 8 : ℝ) * qstar) := by
  obtain ⟨g, hg, hrest⟩ := hcl j hj
  refine ⟨g, hg, fun G' hG' i x y hfar => ?_⟩
  obtain ⟨-, -, -, -, htests, -, -⟩ := hrest
  have hp : (QD.M3.jumpDenominators ℓin (heightLength (1 - t) 0) qstar, Pi.single i qstar) ∈
      QD.M4.jumpTested ℓin (heightLength (1 - t) 0) qstar qmax :=
    ⟨rfl, (multiIndexAbs_single i qstar).ge, (multiIndexAbs_single i qstar).le.trans hq⟩
  have htest := ((htests G' hG').2 _ hp).1 x y
  exact band_of_test hL hht (bJump_le_one hL) i htest hfar

end QD.M8Distances
