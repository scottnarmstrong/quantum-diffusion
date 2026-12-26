module

public import QD.Proofs.M6Pole.Good
public import QD.Proofs.M6Pole.NearRun
public import QD.Proofs.M6Pole.Blocks
public import QD.Lib.Approx
public import QD.Lib.BlockRunDrift
public import QD.Lib.BlockRunDeter

/-!
# Lemma 10.10: the bounds at one time, the start and the level of the block (proof of Lemma 10.10)

* `poleBounds_of_bracket`: the conclusions of Lemma 10.8 and the moment bound give `PoleBounds`.
* `pole_point`: `PoleBounds` at a time `t ≤ T` give the inputs of `far_run` and `near_run` (with `∑ f f ≤ C_q' min(h, h²f)`).
* `start_level`: at time zero `G = m·1`, so the scaled block is `c₀ m 1` (`x = y`, `p = 1`) or `0`, and `λ₀ ≤ C_op/16 + 1 < C_op/4`.
* `level_eq`: the level of `𝒦_{xy} = p⁻¹𝒟(G_{xy}) = 𝒟(c G_{xy})` is `F(c G_{xy})` (uniqueness of the level).
-/

@[expose] public section

open Matrix QD.Lib QD.Lib.BlockRun QD.Lib.M6Path
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of Lemma 10.8, the moment bound and the position of the time relative to the far interval give the
bounds of the pole level. -/
lemma poleBounds_of_bracket (D : Setup Λ M) (K : Consts) (x y : Λ) {t : ℝ} (htT : t ≤ D.T)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hfar : t < K.Tf → M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t)
    (hnear : K.Tf < t → ¬ M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t)
    (hmom : M6.blockMoment G x y ≤ K.Cmom * M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)
    (hbf : M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t →
      matOpNorm (brL (noise D.S t G x y)) ≤ K.CB * K.Cop ^ 2 * heightLength (1 - t) D.z.im ^ 2 *
          M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1 ∧
        matOpNorm (brR (noise D.S t G x y)) ≤ K.CB * K.Cop ^ 2 * heightLength (1 - t) D.z.im ^ 2 *
          M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)
    (hbn : ¬ M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t →
      matOpNorm (brL (noise D.S t G x y)) ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - t) D.z.im ∧
        matOpNorm (brR (noise D.S t G x y)) ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - t) D.z.im)
    (hsc : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤ K.CB * K.Cop ^ 4 / M *
        ∑ w : Λ, M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 w.1 *
          M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) w.1 y.1)
    (hdr : matOpNorm (∑ b : Root Λ, block (rootDrift D.S t G b) x y) ≤ K.CqB / (M : ℝ) ^ 2 *
      min (heightLength (1 - t) D.z.im ^ (3 / 2 : ℝ))
        (heightLength (1 - t) D.z.im ^ 2 * profile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)) :
    PoleBounds D K x y t G := by
  have hlen : D.len t = heightLength (1 - t) D.z.im := D.len_eq htT
  have e : ∀ a b : Λ, prof D K t a b = M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) a.1 b.1 := by
    intro a b
    unfold prof
    rw [hlen]
  refine ⟨by rw [e]; exact hmom, fun ψ ψ' h1 h2 => by simp only [e]; exact hsc ψ ψ' h1 h2,
    by rw [hlen]; exact hdr, ?_, ?_⟩
  · rw [e, hlen]
    rcases le_or_gt K.Tf t with h | h
    · exact Or.inl h
    · exact Or.inr (hbf (hfar h))
  · rw [hlen]
    rcases le_or_gt t K.Tf with h | h
    · exact Or.inl h
    · exact Or.inr (hbn (hnear h))

/-- The inputs of the two runs at one time. -/
lemma pole_point (D : Setup Λ M) (K : Consts) (x y : Λ) {t : ℝ} (htT : t ≤ D.T)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hB : PoleBounds D K x y t G) {Cq' : ℝ} (hCq' : 0 ≤ Cq') (hCB : 0 ≤ K.CB)
    (hCqB : 0 ≤ K.CqB)
    (hconv : ∑ w : Λ, M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 w.1 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) w.1 y.1 ≤
      Cq' * min (heightLength (1 - t) D.z.im) (heightLength (1 - t) D.z.im ^ 2 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)) :
    (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of (blockL x y (Matrix.of.symm G))) ^ 2 ≤
      K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 t ∧
    (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤
        K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - t) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 t) ∧
    (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤
        K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - t) D.z.im) ∧
    ‖Matrix.of ((∑ b : Root Λ, block (rootDrift D.S t G b) x y : Matrix (Fin M) (Fin M) ℂ) : Fin M → Fin M → ℂ)‖ ≤
      K.CqB / (M : ℝ) ^ 2 * (heightLength (1 - t) D.z.im ^ 2 *
        profile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1) ∧
    ‖Matrix.of ((∑ b : Root Λ, block (rootDrift D.S t G b) x y : Matrix (Fin M) (Fin M) ℂ) : Fin M → Fin M → ℂ)‖ ≤
      K.CqB / (M : ℝ) ^ 2 * heightLength (1 - t) D.z.im ^ (3 / 2 : ℝ) ∧
    (t < K.Tf →
      ‖∑ i, noise D.S t G x y i * (noise D.S t G x y i)ᴴ‖ ≤
        K.CB * K.Cop ^ 2 * heightLength (1 - t) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 t ∧
      ‖∑ i, (noise D.S t G x y i)ᴴ * noise D.S t G x y i‖ ≤
        K.CB * K.Cop ^ 2 * heightLength (1 - t) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 t) ∧
    (K.Tf < t →
      ‖∑ i, noise D.S t G x y i * (noise D.S t G x y i)ᴴ‖ ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - t) D.z.im ∧
      ‖∑ i, (noise D.S t G x y i)ᴴ * noise D.S t G x y i‖ ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - t) D.z.im) := by
  obtain ⟨hmom, hsc, hdr, hfar, hnr⟩ := hB
  have hlen : D.len t = heightLength (1 - t) D.z.im := D.len_eq htT
  simp only [prof, hlen] at hmom hsc hdr hfar hnr
  have hk0 : 0 ≤ K.CB * K.Cop ^ 4 / M := by
    have := pow_nonneg (sq_nonneg K.Cop) 2
    rw [← pow_mul] at this
    positivity
  have hsc' : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤ K.CB * K.Cop ^ 4 / M * (Cq' * min (heightLength (1 - t) D.z.im)
        (heightLength (1 - t) D.z.im ^ 2 * M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)) :=
    fun ψ ψ' h1 h2 => (hsc ψ ψ' h1 h2).trans (mul_le_mul_of_nonneg_left hconv hk0)
  refine ⟨hmom, fun ψ ψ' h1 h2 => ?_, fun ψ ψ' h1 h2 => ?_, ?_, ?_, fun ht => ?_, fun ht => ?_⟩
  · refine (hsc' ψ ψ' h1 h2).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hCq') hk0) ?_)
    simp only [profAt]
    ring
  · refine (hsc' ψ ψ' h1 h2).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hCq') hk0) ?_)
    ring
  · exact hdr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  · exact hdr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  · rcases hfar with h | h
    · exact absurd h (not_le.2 ht)
    · exact h
  · rcases hnr with h | h
    · exact absurd h (not_le.2 ht)
    · exact h

/-- The block of `m·1`. -/
lemma block_smul_one (m : ℂ) (x y : Λ) :
    Matrix.of (blockL x y (Matrix.of.symm (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)))) =
      if x = y then m • (1 : Matrix (Fin M) (Fin M) ℂ) else 0 := by
  split_ifs with hxy
  · subst hxy
    ext a b
    simp [blockL, Matrix.one_apply]
  · ext a b
    simp [blockL, hxy]

variable {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- **The start.** At time zero the level is below `C_op/4`. -/
lemma start_level (hup : ∀ B, F B ≤ Cop / 16 + ‖dilation B‖) (hCop : 16 < Cop) {m : ℂ} (hm : ‖m‖ ≤ 1)
    {Cpr q η : ℝ} (hCpr : 0 < Cpr) (hq : 40 ≤ q) (hb : 0 < 1 - 0 + η) (x y : Λ) :
    F (cInv Cpr q η x.1 y.1 0 • Matrix.of (blockL x y (Matrix.of.symm (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))))) <
      Cop / 4 := by
  refine lt_of_le_of_lt (hup _) ?_
  have hn := norm_dilation_le (cInv Cpr q η x.1 y.1 0 •
    Matrix.of (blockL x y (Matrix.of.symm (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)))))
  have hle : ‖cInv Cpr q η x.1 y.1 0 •
      Matrix.of (blockL x y (Matrix.of.symm (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))))‖ ≤ 1 := by
    rw [block_smul_one]
    split_ifs with hxy
    · subst hxy
      have hp : profile Cpr q (heightLength (1 - 0) η) x.1 x.1 = 1 := by
        simp [profile, supDist_self']
      have hc := cInv_mul_profile (x := x.1) (y := x.1) hCpr hq hb
      rw [hp, mul_one] at hc
      rw [hc, one_smul]
      refine (norm_smul_le m (1 : Matrix (Fin M) (Fin M) ℂ)).trans ?_
      have h1 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 1 := QD.Lib.Approx.norm_one_le
      calc ‖m‖ * ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 1 * 1 :=
            mul_le_mul hm h1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [smul_zero, norm_zero]
      exact zero_le_one
  linarith

/-- **The level of the block.** -/
lemma level_eq (huniq : ∀ (B : Matrix (Fin M) (Fin M) ℂ) (l₁ l₂ : ℝ), M6.IsPoleLevel Cop (dilation B) l₁ →
      M6.IsPoleLevel Cop (dilation B) l₂ → l₁ = l₂) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B))
    {Cpr q h c : ℝ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (hc : c * profile Cpr q h x.1 y.1 = 1) {lam : ℝ}
    (hl : M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y) lam) :
    lam = F (c • Matrix.of (blockL x y (Matrix.of.symm G))) := by
  have hcp : c = (profile Cpr q h x.1 y.1)⁻¹ := eq_inv_of_mul_eq_one_left hc
  have e : M6.scaledDilation Cpr q h G x y = dilation (c • Matrix.of (blockL x y (Matrix.of.symm G))) := by
    rw [dilation_smul, M6.scaledDilation, ← hcp]
    ext a b
    simp only [Matrix.smul_apply, Complex.real_smul]
    rfl
  rw [e] at hl
  exact huniq _ _ _ hl (hF _)

end QD.M6Pole
