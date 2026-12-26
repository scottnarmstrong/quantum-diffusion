module

public import QD.Lib.M6Path
public import QD.Lib.CoeffContinuity
public import QD.Defs.M6.Stopping

/-!
# Lemma 10.7, Step 3 (generic): the closed conditions read by Lemma 7.10 up to the stopping time (proof of Lemma 10.7)

"We apply Lemma 7.10 … with `‖G‖ ≤ Ch₀²` and bounded off-diagonal blocks of `H^Λ_s` … shell summation using
`‖G_{xy}‖ ≤ C_op p(x, y)`."

Up to the exit time the path is only in the closure of the good unknowns, so every bound read by Step 3 at a time `t` must be a
closed condition on the unknowns `(t, v, g, G, J)`. The basic conditions of `QD.Lib.M6Path.Setup.Base` already give
`‖G‖ ≤ Ch²`, the inverse `J` of the Jacobian with `‖J‖ ≤ C` and the closeness `|g - m| ≤ ε`; `matrixCond` gives the distance
`(1 - t + η)‖X⁺ - K_t‖ ≤ ε`. The remaining two are collected in `locCond` (closed by `isClosed_locCond`):
* `‖H‖ ≤ C_H` (the first stopping bound; bounded off-diagonal blocks for `M7aExpConjClaim`, the band at `W = n + M`);
* `Re X⁺_{xy} ≤ C_pos p(x, y)²` at the length `len t` (the positivity stopping bound; the band at `W = M`, `band_of_profile`).
Both hold at the unknowns of a time with the stopping bounds (`mem_locCond_of_stopping`). Not specific to `𝒞`: the same set
serves `C°`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closed conditions of Step 3 on the unknowns `(t, v, g, G, J)`: `‖H‖ ≤ C_H` and `Re X⁺ ≤ C_pos p²` at the length
`len t`. -/
def locCond (S : Matrix Λ Λ ℝ) (T CH Cpos Cpr q : ℝ) (len : ℝ → ℝ) : Set (Unknowns Λ M) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ matOpNorm (input S p.2.1) ≤ CH ∧
    ∀ x y : Λ, (twoRes p.2.2.2.1 p.2.2.2.1ᴴ x y).re ≤ Cpos * M6.sqProfile Cpr q (len p.1) x.1 y.1}

/-- The profile at a continuous positive length is continuous in the time. -/
lemma continuous_sqProfile_len {Cpr q : ℝ} (hL : 0 < Cpr * q) {len : ℝ → ℝ} (hlen : Continuous len)
    (hpos : ∀ t, 0 < len t) (x y : Fin 3 → ℤ) : Continuous fun t => M6.sqProfile Cpr q (len t) x y := by
  unfold M6.sqProfile
  refine continuous_const.mul (Continuous.rpow_const ?_ fun t => Or.inl ?_)
  · exact continuous_const.add (continuous_const.div (continuous_const.mul hlen) fun t => (mul_pos hL (hpos t)).ne')
  · have : 0 ≤ (supDist x y : ℝ) / (Cpr * q * len t) := div_nonneg (Nat.cast_nonneg _) (mul_pos hL (hpos t)).le
    exact (show (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * len t) by linarith).ne'

/-- The conditions of Step 3 form a closed set. -/
lemma isClosed_locCond (S : Matrix Λ Λ ℝ) (T CH Cpos Cpr q : ℝ) (hL : 0 < Cpr * q) {len : ℝ → ℝ}
    (hlen : Continuous len) (hpos : ∀ t, 0 < len t) : IsClosed (locCond (M := M) S T CH Cpos Cpr q len) := by
  have ht : Continuous fun p : Unknowns Λ M => p.1 := continuous_fst
  have hG : Continuous fun p : Unknowns Λ M => p.2.2.2.1 := continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))
  have hv : Continuous fun p : Unknowns Λ M => p.2.1 := continuous_fst.comp continuous_snd
  have hX : Continuous fun p : Unknowns Λ M => twoRes p.2.2.2.1 p.2.2.2.1ᴴ :=
    continuousOn_univ.1 (Lib.CoeffContinuity.continuousOn_twoRes hG.continuousOn hG.matrix_conjTranspose.continuousOn)
  have hm : Continuous fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => matOpNorm A := continuous_norm
  have hH : Continuous fun p : Unknowns Λ M => matOpNorm (input S p.2.1) := hm.comp ((continuous_input S).comp hv)
  have e : locCond (M := M) S T CH Cpos Cpr q len = (fun p : Unknowns Λ M => p.1) ⁻¹' Set.Icc 0 T ∩
      ({p | matOpNorm (input S p.2.1) ≤ CH} ∩ ⋂ x : Λ, ⋂ y : Λ,
        {p : Unknowns Λ M | (twoRes p.2.2.2.1 p.2.2.2.1ᴴ x y).re ≤ Cpos * M6.sqProfile Cpr q (len p.1) x.1 y.1}) := by
    ext p
    simp only [locCond, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
  rw [e]
  refine (isClosed_Icc.preimage ht).inter ((isClosed_le hH continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le ?_ ?_))
  · exact Complex.continuous_re.comp ((continuous_apply y).comp ((continuous_apply x).comp hX))
  · exact continuous_const.mul ((continuous_sqProfile_len hL hlen hpos x.1 y.1).comp ht)

/-- The conditions of Step 3 at the unknowns of a time with the stopping bounds. -/
lemma mem_locCond_of_stopping {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop T η : ℝ} {z m : ℂ} {len : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hlen : len t = heightLength (1 - t) η) (v : CubeDirection Λ M → ℝ) (g : Λ → ℂ)
    (J : Matrix Λ Λ ℂ) (h : M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m (input S v) g) :
    (t, v, g, shiftedResolvent (input S v) S t z g, J) ∈ locCond (M := M) S T CH Cpos Cpr q len := by
  refine ⟨ht, h.1, fun x y => ?_⟩
  rw [hlen]
  exact h.2.2.2.2.2.1 x y

end QD.M6Relative
