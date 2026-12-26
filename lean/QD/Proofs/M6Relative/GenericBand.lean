module

public import QD.Proofs.M6Relative.CentredBand
public import QD.Lib.Shells
public import QD.Lib.SupDist
public import QD.Lib.Profile
public import QD.Lib.MatrixNorms
public import QD.Lib.Resolvent
public import QD.Lib.InvSqSum

/-!
# Lemma 10.7, Step 3 (generic): the band approximation at the smaller distance (proof of Lemma 10.7)

"For the smaller distance, shell summation using `‖G_{xy}‖ ≤ C_op p(x, y)` gives
`sup_x ∑_{|x-y|_∞ > h₀M^{0.001}} ‖G_{xy}‖ ≤ C_q h₀^{5/2} M^{-0.001(q-5)/2}`, and the same bound for the columns."

The block bound used here is the one from the positivity stopping bound `Re X⁺_{xy} ≤ C_pos p(x,y)²` (`M6.StoppingBounds`):
`‖G_{xy}‖² ≤ M Re X⁺_{xy}` (`norm_block_sq_le`), so `‖G_{xy}‖ ≤ √(M C_pos) p(x, y)` (`norm_block_le_profile`); the factor `√M`
is absorbed by the order `q` as the paper's `C_op` is. Shell summation (`QD.Lib.Shells.sum_radial_le`) of the profile `p` of
order `q ≥ 7` at the length `L = C_pr q h` beyond `w ≥ 0` gives at most `54(1 + L)^{q/2}(1 + w)^{(7-q)/2}` per row and column
(`sum_profile_tail_le`), hence `band_of_profile`: `M3.HasBlockSumBandApprox w (B·54(1 + L)^{q/2}(1 + w)^{(7-q)/2}) G` when
`‖G_{xy}‖ ≤ B p(x, y)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.BandApprox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The profile beyond `w`, weighted by the shell size `(1 + j)²`. -/
lemma profile_tail_le {L q w : ℝ} (hL : 0 < L) (hq : 7 ≤ q) (hw : 0 ≤ w) (j : ℕ) (hj : w < j) :
    (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 + (j : ℝ) / L) ^ (-(q / 2))) ≤
      (1 + L) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹ := by
  set a : ℝ := 1 + (j : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have hL1 : 0 < 1 + L := by linarith
  have s1 : (1 + (j : ℝ) / L) ^ (-(q / 2)) ≤ (a / (1 + L)) ^ (-(q / 2)) := by
    refine Real.rpow_le_rpow_of_nonpos (div_pos ha0 hL1) ?_ (by linarith)
    rw [div_le_iff₀ hL1]
    have : 0 ≤ (j : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hL.le
    have e : (1 + (j : ℝ) / L) * (1 + L) = 1 + L + (j : ℝ) / L + (j : ℝ) / L * L := by ring
    rw [e, div_mul_cancel₀ _ hL.ne']
    linarith
  have s2 : (a / (1 + L)) ^ (-(q / 2)) = (1 + L) ^ (q / 2) * a ^ (-(q / 2)) := by
    rw [Real.div_rpow ha0.le hL1.le, Real.rpow_neg hL1.le, div_inv_eq_mul, mul_comm]
  have s3 : a ^ 2 * (a ^ (-(1 / 2 : ℝ)) * a ^ (-(q / 2))) = a ^ ((7 - q) / 2) * (a ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha0, ← Real.rpow_add ha0, ← Real.rpow_neg ha0.le, ← Real.rpow_add ha0]
    congr 1
    push_cast
    ring
  have s4 : a ^ ((7 - q) / 2) ≤ (1 + w) ^ ((7 - q) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [ha]; linarith) (by linarith)
  have hp : 0 ≤ a ^ 2 * a ^ (-(1 / 2 : ℝ)) := by positivity
  calc a ^ 2 * (a ^ (-(1 / 2 : ℝ)) * (1 + (j : ℝ) / L) ^ (-(q / 2)))
      = a ^ 2 * a ^ (-(1 / 2 : ℝ)) * (1 + (j : ℝ) / L) ^ (-(q / 2)) := by ring
    _ ≤ a ^ 2 * a ^ (-(1 / 2 : ℝ)) * ((1 + L) ^ (q / 2) * a ^ (-(q / 2))) := by
        rw [← s2]
        exact mul_le_mul_of_nonneg_left s1 hp
    _ = (1 + L) ^ (q / 2) * (a ^ 2 * (a ^ (-(1 / 2 : ℝ)) * a ^ (-(q / 2)))) := by ring
    _ = (1 + L) ^ (q / 2) * (a ^ ((7 - q) / 2) * (a ^ 2)⁻¹) := by rw [s3]
    _ ≤ (1 + L) ^ (q / 2) * ((1 + w) ^ ((7 - q) / 2) * (a ^ 2)⁻¹) := by
        gcongr
    _ = (1 + L) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2) * (a ^ 2)⁻¹ := by ring

/-- **Shell summation of the profile beyond `w`** about a site `x`, over any finite set of sites. -/
lemma sum_profile_tail_le (T : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) {Cpr q h w : ℝ} (hL : 0 < Cpr * q * h) (hq : 7 ≤ q)
    (hw : 0 ≤ w) :
    ∑ y ∈ T, (if w < (supDist y x : ℝ) then profile Cpr q h y x else 0) ≤
      54 * (1 + Cpr * q * h) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2) := by
  set L := Cpr * q * h with hLdef
  set F : ℕ → ℝ := fun j => if w < (j : ℝ) then (1 + (j : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 + (j : ℝ) / L) ^ (-(q / 2)) else 0
    with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => by
    simp only [hF]
    split_ifs <;> positivity
  obtain ⟨N, hN⟩ := Lib.Shells.sum_radial_le T x F hF0
  have e : ∑ y ∈ T, (if w < (supDist y x : ℝ) then profile Cpr q h y x else 0) = ∑ y ∈ T, F (supDist y x) := rfl
  rw [e]
  refine hN.trans ?_
  set K := (1 + L) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2) with hK
  have hpt : ∀ j ∈ Finset.range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * K * ((1 + (j : ℝ)) ^ 2)⁻¹ := by
    intro j _
    simp only [hF]
    split_ifs with hj
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (profile_tail_le hL hq hw j hj) (by norm_num)
    · simp only [mul_zero]
      positivity
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hK0 : 0 ≤ K := by positivity
  nlinarith [QD.Lib.InvSqSum.sum_range_inv_sq_le N]

/-- `‖G_{xy}‖² ≤ M Re 𝒳(G, G^*)_{xy}`. -/
lemma norm_block_sq_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖block G x y‖ ^ 2 ≤ M * (twoRes G Gᴴ x y).re := by
  rw [Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
  refine (Lib.MatrixNorms.norm_sq_le_sum _).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rfl

/-- **The block bound from the positivity stopping bound**: `Re X⁺_{xy} ≤ C_pos p(x,y)²` gives `‖G_{xy}‖ ≤ √(M C_pos) p(x,y)`. -/
lemma norm_block_le_profile {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Cpr q h Cpos : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q)
    (hh : 0 < h) (hCpos : 0 ≤ Cpos) (hpos : ∀ x y : Λ, (twoRes G Gᴴ x y).re ≤ Cpos * M6.sqProfile Cpr q h x.1 y.1)
    (x y : Λ) : ‖block G x y‖ ≤ √(M * Cpos) * profile Cpr q h x.1 y.1 := by
  have hp : 0 ≤ profile Cpr q h x.1 y.1 := by unfold profile; positivity
  have h1 : ‖block G x y‖ ^ 2 ≤ (√(M * Cpos) * profile Cpr q h x.1 y.1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq (profile _ _ _ _ _),
      Lib.Profile.profile_mul_self hC hq hh, mul_assoc]
    exact (norm_block_sq_le G x y).trans (mul_le_mul_of_nonneg_left (hpos x y) (Nat.cast_nonneg _))
  exact le_of_sq_le_sq (by simpa using h1) (by positivity)

/-- **The band approximation beyond `w`** from a profile bound `‖G_{xy}‖ ≤ B p(x, y)` of order `q ≥ 7`. -/
theorem band_of_profile {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {B Cpr q h w : ℝ} (hB : 0 ≤ B) (hL : 0 < Cpr * q * h)
    (hq : 7 ≤ q) (hw : 0 ≤ w) (hb : ∀ x y : Λ, ‖block G x y‖ ≤ B * profile Cpr q h x.1 y.1) :
    M3.HasBlockSumBandApprox w (B * (54 * (1 + Cpr * q * h) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2))) G := by
  have hsymm : ∀ x y : Fin 3 → ℤ, profile Cpr q h x y = profile Cpr q h y x := fun x y => by
    unfold profile
    rw [Lib.SupDist.supDist_comm]
  have hcol : ∀ y : Λ, ∑ x : Λ, (if w < (supDist x.1 y.1 : ℝ) then B * profile Cpr q h x.1 y.1 else 0) ≤
      B * (54 * (1 + Cpr * q * h) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2)) := by
    intro y
    simp_rw [← mul_ite_zero]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hB
    have e := Finset.sum_coe_sort Λ (fun x => if w < (supDist x y.1 : ℝ) then profile Cpr q h x y.1 else 0)
    rw [e]
    exact sum_profile_tail_le Λ y.1 hL hq hw
  refine hasBlockSumBandApprox_of_block_le (fun x y => B * profile Cpr q h x.1 y.1)
    (fun x y _ => hb x y) (fun x => ?_) hcol
  have e : ∀ y : Λ, (if w < (supDist x.1 y.1 : ℝ) then B * profile Cpr q h x.1 y.1 else 0) =
      (if w < (supDist y.1 x.1 : ℝ) then B * profile Cpr q h y.1 x.1 else 0) := fun y => by
    rw [Lib.SupDist.supDist_comm, hsymm]
  simp_rw [e]
  exact hcol x

end QD.M6Relative
