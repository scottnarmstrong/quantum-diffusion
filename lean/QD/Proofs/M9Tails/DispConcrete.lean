module

public import QD.Proofs.M9Tails.Displacement
public import QD.Proofs.M9Tails.TailsConcrete
public import QD.Statements.M9.M9MultiplierClaim

/-!
# Lemma 14.18, second conclusion: the displacement errors

`QD.M9Tails.displacement_le` with `h = J`, the cutoff `R = 2J^{1+γ₄/4}`, the multiplier constant of the fixed `φ`
(`M9MultiplierClaim`, first part), `τ‖X - X̃‖ ≤ J^{-1/2+γ₁}` from (14.28), and beyond the cutoff the entries of `X - X̃`
bounded by the squares of the tails of `G` (`QD.M9Tails.tails_bound` at a fixed precision) and of the far corrected profile.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ContDiff FourierTransform
open Filter MeasureTheory

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The multiplier bound for the fixed `φ`. -/
lemma phi_mult (hmult : QD.M9MultiplierClaim.Stmt) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ), 0 < a →
      ‖entryMultiplier phi a i Y‖ ≤ Cφ * ‖Y‖ := by
  obtain ⟨C, hC⟩ := hmult.1
  refine ⟨max 0 (C * ∫ ξ, ‖𝓕 (fun t : ℝ => (phi t : ℂ)) ξ‖), le_max_left _ _, fun Λ a i Y ha => ?_⟩
  exact (hC phi phi_contDiff phi_hasCompactSupport Λ a i Y ha).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- `heightLength (J^{-2}) 0 = J`. -/
lemma heightLength_tau {J : ℝ} (hJ : 0 < J) : heightLength (J ^ (-2 : ℝ)) 0 = J := by
  rw [heightLength, add_zero, ← Real.rpow_mul hJ.le]
  norm_num

/-- The entries of `𝒳(G, G^*) - 𝒳(G̃, G̃^*)` at far pairs. -/
lemma norm_twoRes_sub_apply_le {G Gt : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t e : ℝ} {x y : Λ}
    (hG : ‖block G x y‖ ≤ t) (hGt : ‖block Gt x y‖ ≤ e) :
    ‖(twoRes G Gᴴ - twoRes Gt Gtᴴ) x y‖ ≤ t ^ 2 + e ^ 2 := by
  rw [Matrix.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (QD.Lib.M9RemovalBlocks.norm_twoRes_apply_le _ _ x y).trans ?_
    rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hG 2
  · refine (QD.Lib.M9RemovalBlocks.norm_twoRes_apply_le _ _ x y).trans ?_
    rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hGt 2

/-- The two error terms of `QD.M9Tails.displacement_le` are at most `δ/2` for `J` large. -/
lemma disp_numbers {γ1 γ4 Cφ δ : ℝ} (hγ1' : γ1 ≤ 1 / 1000) (hγ4' : γ4 ≤ 1 / 1000) (hCφ : 0 ≤ Cφ)
    (hδ : 0 < δ) : ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J → ∀ Λc D β : ℝ, 0 ≤ Λc → Λc ≤ J ^ (241 : ℝ) → 0 ≤ D →
      D ≤ 2 * J ^ (80 : ℝ) → 0 ≤ β → β ≤ 2 * J ^ (-40000 : ℝ) →
      (2 * J ^ (1 + γ4 / 4) / J) ^ Numbers.displacementPower * Cφ * J ^ (-1 / 2 + γ1) +
        J ^ (-2 : ℝ) * (Λc * ((D / J) ^ Numbers.displacementPower * β)) ≤ δ / 2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ 200 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    ((eventually_le_rpow (P * Cφ * 4 / δ) (by norm_num : (0 : ℝ) < 2 / 5)).and
      (eventually_le_rpow (P * 2 * 4 / δ) (by norm_num : (0 : ℝ) < 20000))))
  refine ⟨J₀, fun J hJ Λc D β hΛ0 hΛ hD0 hD hβ0 hβ => ?_⟩
  obtain ⟨hJ1, hC1, hC2⟩ := hJ₀ J hJ
  have hJ0 : 0 < J := by linarith
  have hp : Numbers.displacementPower = 200 := rfl
  rw [hp]
  -- the multiplier term
  have e1 : (2 * J ^ (1 + γ4 / 4) / J) ^ 200 = P * J ^ (50 * γ4) := by
    rw [Real.rpow_add hJ0, Real.rpow_one, mul_comm J, ← mul_assoc, mul_div_assoc, div_self hJ0.ne', mul_one,
      mul_pow, ← Real.rpow_mul_natCast hJ0.le, hP]
    congr 2
    push_cast
    ring
  have h2 : (2 * J ^ (1 + γ4 / 4) / J) ^ 200 * Cφ * J ^ (-1 / 2 + γ1) ≤ δ / 4 := by
    rw [e1]
    have e2 : P * J ^ (50 * γ4) * Cφ * J ^ (-1 / 2 + γ1) = P * Cφ * J ^ (50 * γ4 + (-1 / 2 + γ1)) := by
      rw [Real.rpow_add hJ0 (50 * γ4), Real.rpow_add hJ0 (-1 / 2)]; ring
    rw [e2]
    have h3 : J ^ (50 * γ4 + (-1 / 2 + γ1)) ≤ J ^ (-(2 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have h4 : P * Cφ * J ^ (-(2 / 5 : ℝ)) ≤ δ / 4 := by
      have h5 : J ^ (-(2 / 5 : ℝ)) * J ^ (2 / 5 : ℝ) = 1 := by
        rw [← Real.rpow_add hJ0]; norm_num
      have h6 : 0 < J ^ (-(2 / 5 : ℝ)) := Real.rpow_pos_of_pos hJ0 _
      rw [div_le_iff₀ hδ] at hC1
      have h7 := mul_le_mul_of_nonneg_left hC1 h6.le
      have h8 : J ^ (-(2 / 5 : ℝ)) * (P * Cφ * 4) = 4 * (P * Cφ * J ^ (-(2 / 5 : ℝ))) := by ring
      have h9 : J ^ (-(2 / 5 : ℝ)) * (J ^ (2 / 5 : ℝ) * δ) = δ := by rw [← mul_assoc, h5, one_mul]
      linarith
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  -- the far term
  have hDJ : D / J ≤ 2 * J ^ (79 : ℝ) := by
    rw [div_le_iff₀ hJ0, mul_assoc, ← Real.rpow_add_one hJ0.ne', show (79 : ℝ) + 1 = 80 by norm_num]
    exact hD
  have hDJ200 : (D / J) ^ 200 ≤ P * J ^ (15800 : ℝ) := by
    have := pow_le_pow_left₀ (by positivity) hDJ 200
    rwa [mul_pow, ← Real.rpow_mul_natCast hJ0.le, ← hP, show (79 : ℝ) * ((200 : ℕ) : ℝ) = 15800 by norm_num] at this
  have h7 : J ^ (-2 : ℝ) * (Λc * ((D / J) ^ 200 * β)) ≤
      J ^ (-2 : ℝ) * (J ^ (241 : ℝ) * ((P * J ^ (15800 : ℝ)) * (2 * J ^ (-40000 : ℝ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hΛ (mul_le_mul hDJ200 hβ hβ0 (mul_nonneg hP0 (Real.rpow_nonneg hJ0.le _)))
      (mul_nonneg (pow_nonneg (div_nonneg hD0 hJ0.le) _) hβ0) (Real.rpow_nonneg hJ0.le _)) (Real.rpow_nonneg hJ0.le _)
  have e3 : J ^ (-2 : ℝ) * (J ^ (241 : ℝ) * ((P * J ^ (15800 : ℝ)) * (2 * J ^ (-40000 : ℝ)))) =
      P * 2 * J ^ (-23961 : ℝ) := by
    have : J ^ (-23961 : ℝ) = J ^ (-2 : ℝ) * J ^ (241 : ℝ) * J ^ (15800 : ℝ) * J ^ (-40000 : ℝ) := by
      rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]; norm_num
    rw [this]; ring
  have h8 : P * 2 * J ^ (-23961 : ℝ) ≤ δ / 4 := by
    have h9 : J ^ (-23961 : ℝ) ≤ J ^ (-(20000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h5 : J ^ (-(20000 : ℝ)) * J ^ (20000 : ℝ) = 1 := by
      rw [← Real.rpow_add hJ0]; norm_num
    have h6 : 0 < J ^ (-(20000 : ℝ)) := Real.rpow_pos_of_pos hJ0 _
    rw [div_le_iff₀ hδ] at hC2
    have h10 := mul_le_mul_of_nonneg_left hC2 h6.le
    have h11 : J ^ (-(20000 : ℝ)) * (J ^ (20000 : ℝ) * δ) = δ := by rw [← mul_assoc, h5, one_mul]
    have h12 : P * 2 * J ^ (-(20000 : ℝ)) ≤ δ / 4 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h9 (by positivity)).trans h12
  linarith

/-- `⌈J^{80}⌉^{-1000} ≤ J^{-80000}` and `⌈J^{80}⌉ ≤ J^{B³}` for `J ≥ 2`, `B³ ≥ 81`. -/
lemma ceil_bounds {J B : ℝ} (hJ : 2 ≤ J) (hB3 : 81 ≤ B ^ 3) :
    ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ^ (-(1000 : ℝ)) ≤ J ^ (-80000 : ℝ) ∧
      ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ≤ J ^ (B ^ 3) ∧ ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * J ^ (80 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have h80 : 0 < J ^ (80 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have h1 : (1 : ℝ) ≤ J ^ (80 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hc : J ^ (80 : ℝ) ≤ ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hc2 : ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * J ^ (80 : ℝ) := by
    have := (Nat.ceil_lt_add_one h80.le).le
    linarith
  refine ⟨?_, ?_, hc2⟩
  · calc ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ^ (-(1000 : ℝ)) ≤ (J ^ (80 : ℝ)) ^ (-(1000 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos h80 hc (by norm_num)
      _ = J ^ (-80000 : ℝ) := by rw [← Real.rpow_mul hJ0.le]; norm_num
  · refine hc2.trans ?_
    calc 2 * J ^ (80 : ℝ) ≤ J * J ^ (80 : ℝ) := mul_le_mul_of_nonneg_right hJ h80.le
      _ = J ^ (81 : ℝ) := by rw [← Real.rpow_one_add' hJ0.le (by norm_num)]; norm_num
      _ ≤ J ^ (B ^ 3) := Real.rpow_le_rpow_of_exponent_le (by linarith) hB3

/-- **The displacement errors of `G`** from those of `G̃` in the setting of Lemma 14.18. -/
theorem disp_bound (hmult : QD.M9MultiplierClaim.Stmt) {B Bs γ1 γ4 qm Cpr : ℝ} (hB : 0 < B) (hBs : 0 ≤ Bs)
    (hσ : (3 * Bs + 100) / B ≤ 1 / 1000) (hγ1 : 0 < γ1) (hγ1' : γ1 ≤ 1 / 1000) (hγ4 : 0 < γ4)
    (hγ4' : γ4 ≤ 1 / 1000) (hqm : 40 ≤ qm) (hC : 1 ≤ Cpr) (hB3 : 81 ≤ B ^ 3) :
    ∃ q₁₀ : ℝ, ∀ q₁ : ℝ, q₁₀ ≤ q₁ → ∀ δ : ℝ, 0 < δ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J → ∀ Jm : ℝ, J = Jm ^ B → 1 ≤ Jm →
    ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}, IsCubeOfSide Λ ⌈J ^ (80 : ℝ)⌉₊ →
    ∀ (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (z : ℂ) (g gt : Λ → ℂ), ‖cplx S‖ ≤ 1 →
    IsSmallCorrection Bs Jm V → IsUnit (shiftedArg H S (timeOf J) z g) →
    IsUnit (shiftedArg (H - V) S (timeOf J) z gt) →
    (∀ x y : Λ, matOpNorm (block (shiftedResolvent (H - V) S (timeOf J) z gt) x y) ≤
      Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) →
    (∀ x y : Λ, matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x y) ≤ J ^ γ1 * profile Cpr qm J x.1 y.1) →
    (∀ x, g x = siteTrace (shiftedResolvent H S (timeOf J) z g) x) →
    (∀ x, gt x = siteTrace (shiftedResolvent (H - V) S (timeOf J) z gt) x) →
    √(∑ x : Λ, matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x x -
      block (shiftedResolvent (H - V) S (timeOf J) z gt) x x) ^ 2) ≤ J ^ (1 / 2 + γ1) →
    J ^ (-2 : ℝ) * matOpNorm (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ -
      twoRes (shiftedResolvent (H - V) S (timeOf J) z gt) (shiftedResolvent (H - V) S (timeOf J) z gt)ᴴ) ≤
      J ^ (-1 / 2 + γ1) →
    ∀ (K : Matrix Λ Λ ℂ) (ε : ℝ) (k : Fin 3),
    displacementError (J ^ (-2 : ℝ)) 0 k
      (twoRes (shiftedResolvent (H - V) S (timeOf J) z gt) (shiftedResolvent (H - V) S (timeOf J) z gt)ᴴ) K ≤ ε →
    displacementError (J ^ (-2 : ℝ)) 0 k
      (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ) K ≤ ε + δ / 2 := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := phi_mult hmult
  obtain ⟨q₁₀a, hq⟩ := tails_bound (N := 1000) hB hBs hσ hγ1 hγ1' hγ4 hqm hC
  refine ⟨max q₁₀a (80 * 20001 / γ4), fun q₁ hq₁ δ hδ => ?_⟩
  obtain ⟨J₀a, hJ₀a⟩ := hq q₁ ((le_max_left _ _).trans hq₁)
  obtain ⟨J₀b, hJ₀b⟩ := disp_numbers (Cφ := Cφ) hγ1' hγ4' hCφ0 hδ
  have hq₁e : 20001 ≤ γ4 * q₁ / 80 := by
    have := (le_max_right _ _).trans hq₁
    rw [div_le_iff₀ hγ4] at this
    linarith
  have hq₁0 : 0 < q₁ := by
    have : 0 < 80 * 20001 / γ4 := by positivity
    linarith [le_max_right q₁₀a (80 * 20001 / γ4)]
  obtain ⟨J₀c, hJ₀c⟩ := eventually_atTop.1 (eventually_le_rpow (Cpr * q₁) (by positivity : 0 < γ4 / 40))
  refine ⟨max (max J₀a J₀b) (max J₀c 8), fun J hJ Jm hJJ hJm1 Λ M hΛ H V S z g gt hS hV hA hAt hGt hG hg hgt hdiag
    hX K ε k hXt => ?_⟩
  have hJa : J₀a ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJb : J₀b ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJc : J₀c ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJ8 : 8 ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ2 : 2 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨hcN, hcB, hc2⟩ := ceil_bounds hJ2 hB3
  have hV' := hV
  have hT := hJ₀a J hJa Jm hJJ hJm1 hΛ ⌈J ^ (80 : ℝ)⌉₊ le_rfl hcB H V S z g gt hS hV' hA hAt hGt hG hg hgt hdiag
  set R : ℝ := 2 * J ^ (1 + γ4 / 4) with hRdef
  have hR0 : 0 < R := by positivity
  have hR1 : J ^ (1 + γ4 / 10) ≤ R := by
    have : J ^ (1 + γ4 / 10) ≤ J ^ (1 + γ4 / 4) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have h0 : 0 ≤ J ^ (1 + γ4 / 4) := Real.rpow_nonneg hJ0.le _
    linarith
  have hR2 : J ^ (1 + γ4 / 20) ≤ R := by
    have : J ^ (1 + γ4 / 20) ≤ J ^ (1 + γ4 / 4) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have h0 : 0 ≤ J ^ (1 + γ4 / 4) := Real.rpow_nonneg hJ0.le _
    linarith
  have hJm25 : Jm ^ (25 : ℝ) ≤ J ^ (1 : ℝ) :=
    sizes_Jm hB hJ1 hJJ hJm1 (by
      have : (25 : ℝ) / B ≤ (3 * Bs + 100) / B := by gcongr; linarith
      linarith)
  have hfar : ∀ x y : Λ, R < |(((x.1 k - y.1 k : ℤ) : ℝ))| →
      ‖(twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ -
        twoRes (shiftedResolvent (H - V) S (timeOf J) z gt) (shiftedResolvent (H - V) S (timeOf J) z gt)ᴴ) x y‖ ≤
        2 * J ^ (-40000 : ℝ) := by
    intro x y hxy
    have hd := hxy.trans_le (QD.Lib.OrbSiteFacts.natAbs_le_supDist x.1 y.1 k)
    have h1 : ‖block (shiftedResolvent H S (timeOf J) z g) x y‖ ≤ J ^ (-80000 : ℝ) :=
      (block_le_of_tails hT (hR1.trans_lt hd)).trans hcN
    have h2 : ‖block (shiftedResolvent (H - V) S (timeOf J) z gt) x y‖ ≤ J ^ (-20000 : ℝ) := by
      refine (hGt x y).trans ?_
      have h3 := profile_le_far (by linarith : (0 : ℝ) ≤ Cpr) hq₁0.le hJ0.le (hR2.trans_lt hd)
        (Real.rpow_nonneg hJ0.le _)
      have h4 := far_profile_le hJ1 (by positivity : 0 < Cpr * q₁) hq₁0.le (hJ₀c J hJc)
      have h5 : J ^ (-(γ4 * q₁ / 80)) ≤ J ^ (-20001 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
      have h6 := jp_mul hJ0 hJm25 ((h3.trans h4).trans h5) (Real.rpow_nonneg (by linarith) _)
      exact h6.trans_eq (by norm_num)
    refine (norm_twoRes_sub_apply_le h1 h2).trans ?_
    have e1 : (J ^ (-80000 : ℝ)) ^ 2 = J ^ (-160000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    have e2 : (J ^ (-20000 : ℝ)) ^ 2 = J ^ (-40000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    rw [e1, e2]
    have : J ^ (-160000 : ℝ) ≤ J ^ (-40000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    linarith
  have hD : ∀ x y : Λ, |(((x.1 k - y.1 k : ℤ) : ℝ))| ≤ ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) := fun x y =>
    (QD.Lib.OrbSiteFacts.natAbs_le_supDist x.1 y.1 k).trans (QD.Lib.CubeDist.supDist_le_of_cube hΛ x y)
  have key := displacement_le (Real.rpow_pos_of_pos hJ0 (-2 : ℝ)) hR0 k hXt hX (by positivity) hfar hD
    (Nat.cast_nonneg _) hCφ0 (hCφ Λ R k _ hR0)
  rw [heightLength_tau hJ0] at key
  have hnum := hJ₀b J hJb Λ.card _ (2 * J ^ (-40000 : ℝ)) (Nat.cast_nonneg _) (card_le_rpow hJ8 hΛ)
    (Nat.cast_nonneg _) hc2 (by positivity) le_rfl
  linarith

end QD.M9Tails
