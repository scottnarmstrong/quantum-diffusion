module

public import QD.Proofs.Propagation.ClauseTCore
public import QD.Proofs.Propagation.ClauseTEvol

/-!
# Proposition 11.1: the remaining strict bounds at a contact time (item C1)

Source: ("every inequality that could cause an exit is strict"). At every time `s` of `[s_J, T]` of a
tracked path, with `R = J^{ν₀}`, `R' = J^{10⁻¹⁶}`:

* the basic bounds Definition 8.6: `‖(G_s - G_{s_J})_{xx}‖ ≤ J^{-1/4} < R'^{-2}/10 ≤ R^{-2}/10` (`contactT_diag`);
* the block change: `‖(G_s - G_{s_J})_{xy}‖ ≤ J^{0.00004} h(s_J)^{-1/2} < J^{-1/4}` (`clause_blocks`, `rpow_mul_lt_quarter`;
  `contactT_blockChange`);
* the path norms and the off-diagonal bound: `≤ R²/2 < R²` (Tracked (v), `contactT_pathNorm`);
* the displacement errors: `< 1/2 < 1` (Tracked (iii) at `T`, read directly by the assembly).

The moment condition (8.10) is not a strict bound of its own: it follows from the displacement errors at most one
(`momentHyp_of_disp`), which hold just after the contact time by continuity.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J ν₀ R' ε₂ εd μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF T : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- `J^{0.00004} h^{-1/2} < J^{-1/4}` for `h ≥ J/2` and `J ≥ 32` (`h ≥ J^{0.6}`). -/
lemma rpow_mul_lt_quarter {J h : ℝ} (hJ : 32 ≤ J) (hh : J / 2 ≤ h) :
    J ^ (0.00004 : ℝ) * h ^ (-(1 / 2 : ℝ)) < J ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : 0 < J := by linarith only [hJ]
  have hJ1 : 1 < J := by linarith only [hJ]
  have h4 : (2 : ℝ) ≤ J ^ (0.4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hJ (by norm_num : (0 : ℝ) ≤ 0.4)
    have e : (32 : ℝ) ^ (0.4 : ℝ) = 4 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith only [h, e]
  have e6 : J ^ (0.6 : ℝ) * J ^ (0.4 : ℝ) = J := by
    rw [← Real.rpow_add hJ0]
    norm_num
  have hp : 0 < J ^ (0.6 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have h6 : J ^ (0.6 : ℝ) ≤ h := by
    have := mul_le_mul_of_nonneg_left h4 hp.le
    linarith only [this, e6, hh]
  have hm := Real.rpow_le_rpow_of_nonpos hp h6 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  rw [← Real.rpow_mul hJ0.le] at hm
  calc J ^ (0.00004 : ℝ) * h ^ (-(1 / 2 : ℝ)) ≤ J ^ (0.00004 : ℝ) * J ^ (0.6 * -(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hJ0.le _)
    _ = J ^ (-0.29996 : ℝ) := by
        rw [← Real.rpow_add hJ0]
        norm_num
    _ < J ^ (-(1 / 4 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hJ1 (by norm_num)

/-- `10^5 ≤ J` and `32 ≤ J` for `J ≥ J₀`. -/
lemma big_ten_five (hy : Hyps) (B : Base) {q₀ : ℕ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) :
    (10 : ℝ) ^ (5 : ℕ) ≤ J ∧ (32 : ℝ) ≤ J := by
  have hJ8 := big_of_jZero hy B qStar Cd q₀ further ν₀ hJ
  have h6 : (8 : ℝ) ^ (6 : ℕ) ≤ 8 ^ (100000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have k := h6.trans hJ8
  exact ⟨(show (10 : ℝ) ^ (5 : ℕ) ≤ 8 ^ (6 : ℕ) by norm_num).trans k,
    (show (32 : ℝ) ≤ 8 ^ (6 : ℕ) by norm_num).trans k⟩

/-- **The diagonal block changes are strictly below `R'^{-2}/10 ≤ R^{-2}/10`** along a tracked path (Definition
8.6). -/
theorem contactT_diag (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T)
    {z : ℂ} (hz : z ∈ U) (x : Λ) :
    matOpNorm (block (resOf (walkMatrix c Λ) (H s) s z) x x - block (resOf (walkMatrix c Λ) (H sJ) sJ z) x x) <
        ((J ^ (10 ^ (-16 : ℝ) : ℝ)) ^ 2)⁻¹ / 10 ∧
      matOpNorm (block (resOf (walkMatrix c Λ) (H s) s z) x x - block (resOf (walkMatrix c Λ) (H sJ) sJ z) x x) <
        ((J ^ ν₀) ^ 2)⁻¹ / 10 := by
  have hb := tracked_block_change hy hst hM hTF hT h1 h2 hz x x
  have hq := rpow_quarter_lt (big_ten_five hy B hJ).1
  have hJ1 : (1 : ℝ) ≤ J := by linarith only [hst.two_le]
  have hRR : J ^ ν₀ ≤ J ^ (10 ^ (-16 : ℝ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hst.setup.2.2.1
  have hR := hst.one_le_R
  have hsq : ((J ^ (10 ^ (-16 : ℝ) : ℝ)) ^ 2)⁻¹ ≤ ((J ^ ν₀) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith only [hR]) hRR 2)
  have e : block (resOf (walkMatrix c Λ) (H s) s z - resOf (walkMatrix c Λ) (H sJ) sJ z) x x =
      block (resOf (walkMatrix c Λ) (H s) s z) x x - block (resOf (walkMatrix c Λ) (H sJ) sJ z) x x := rfl
  rw [e] at hb
  exact ⟨hb.trans_lt hq, by linarith only [hb, hq, hsq]⟩

/-- **The block changes from `s_J` are strictly below `J^{-1/4}`** along a tracked path. -/
theorem contactT_blockChange (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    {q₀ : ℕ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T)
    {z : ℂ} (hz : z ∈ U) (x y : Λ) :
    matOpNorm (block (resOf (walkMatrix c Λ) (H s) s z - resOf (walkMatrix c Λ) (H sJ) sJ z) x y) <
      J ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨-, -, g, g₀, eg, eg₀, hcore, hcore₀, -⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hb₁ : ∀ z ∈ U, M4.IsStabilityBranch (H sJ) (walkMatrix c Λ) sJ z (branchOf (walkMatrix c Λ) (H sJ) sJ z) :=
    fun z hz => eg₀ z hz ▸ (hcore₀ z hz).1
  have hb₂ : ∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (branchOf (walkMatrix c Λ) (H s) s z) :=
    fun z hz => eg z hz ▸ (hcore z hz).1
  have hk := (clause_blocks hy hst hM (big_of_jZero hy B qStar Cd q₀ further ν₀ hJ) hTF hT sJ s le_rfl h1 h2 _ _ hb₁ hb₂
    z hz x y).1
  exact hk.trans_lt (rpow_mul_lt_quarter (big_ten_five hy B hJ).2 (half_le_heightLength_sJ hst))

/-- **The path norms and the off-diagonal bound are strictly below `R²`** along a tracked path. -/
theorem contactT_pathNorm {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T) :
    matOpNorm (H s) < (J ^ ν₀) ^ 2 ∧
      matOpNorm (H s - ∑ x, siteProj M x * H s * siteProj M x) < (J ^ ν₀) ^ 2 := by
  obtain ⟨k1, k2⟩ := hT.2.2.2.2.2 s h1 h2
  have hR := hst.one_le_R
  have hR2 : 0 < (J ^ ν₀) ^ 2 := by positivity
  exact ⟨by linarith only [k1, hR2], by linarith only [k2, hR2]⟩

end QD.Propagation
