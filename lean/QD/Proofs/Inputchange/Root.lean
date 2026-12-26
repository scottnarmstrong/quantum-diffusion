module

public import QD.Proofs.Inputchange.Step
public import QD.Proofs.Inputchange.Tails
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 12.3: localization of one step at its root

"By (12.6), replacing the factors by the band approximations of Step 1 makes `ġ` supported within distance
`J⁵ + J⁷` of the site or bond. The two outside factors of `Ġ` add at most `2J⁵ + 1` to the width."

For two old solutions `g₀` at `H` and `g₁` at `H + piece V ι` with close resolvents, with `κ₀ = J^{-9}` and the root `o = ι.1`
(`step_loc`):
* `|g₁ₓ - g₀ₓ| ≤ J^{43}‖V‖ e^{-κ₀|x-o|_∞}` (the mixed Jacobian decays at slope `κ₀`, `⟨G₁PG₀⟩` at slope `2κ₀`);
* `G₁ - G₀` is localized at `o` with slope `κ₀/2` and constant `J^{48}‖V‖` (`OLoc`).
Exponential decay replaces the band approximations of the paper; no volume factor enters the constants.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The numerical conditions of one step at `J ≥ 8000`. -/
lemma root_numbers {J : ℝ} (hJ : 8000 ≤ J) :
    (J ^ 2)⁻¹ * (2 * (2 * J ^ 3) * (4 * (J ^ 9)⁻¹ * (2 * J)) * (2 * J ^ 3) * (2 * J ^ 3) * 5 +
      2 * J ^ 3 * (2 * J ^ 3) * (4 * (J ^ 9)⁻¹)) ≤ 1 / (2 * 4) ∧
    Real.exp (J ^ 9)⁻¹ ≤ 3 ∧ Real.exp ((J ^ 9)⁻¹ / 2) ≤ 3 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hκ1 : (J ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  refine ⟨?_, (Real.exp_le_exp.2 hκ1).trans he, (Real.exp_le_exp.2 (by linarith [inv_nonneg.2 (pow_nonneg hJ0.le 9)])).trans he⟩
  have e : (J ^ 2)⁻¹ * (2 * (2 * J ^ 3) * (4 * (J ^ 9)⁻¹ * (2 * J)) * (2 * J ^ 3) * (2 * J ^ 3) * 5 +
      2 * J ^ 3 * (2 * J ^ 3) * (4 * (J ^ 9)⁻¹)) = 640 / J + 16 / J ^ 5 := by
    field_simp
    ring
  rw [e]
  have h1 : 640 / J ≤ 1 / 10 := by rw [div_le_iff₀ hJ0]; linarith
  have h5 : 8000 ≤ J ^ 5 := le_trans hJ (le_self_pow₀ hJ1 (by norm_num))
  have h2 : 16 / J ^ 5 ≤ 1 / 50 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The constant of the trace change: `8 K_b L ≤ J^{43}‖V‖`. -/
lemma dg_const_le {J v L : ℝ} (hJ : 8000 ≤ J) (hv : 0 ≤ v) (hL : 4 * L ≤ J ^ 35) (hL0 : 0 ≤ L) {e : ℝ}
    (he : e ≤ 3) :
    8 * (2 * (2 * J ^ 3) * (e * (27 * v) * (2 * (2 * J ^ 3)))) * L ≤ J ^ 43 * v := by
  have hJ1 : 1 ≤ J := by linarith
  have h1 : 8 * (2 * (2 * J ^ 3) * (e * (27 * v) * (2 * (2 * J ^ 3)))) * L = (3456 * e) * (J ^ 6 * v * L) := by ring
  rw [h1]
  have h2 : J ^ 6 * v * L ≤ J ^ 6 * v * (J ^ 35 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 3456 * e ≤ 4 * J ^ 2 := by nlinarith
  calc 3456 * e * (J ^ 6 * v * L) ≤ (4 * J ^ 2) * (J ^ 6 * v * (J ^ 35 / 4)) :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = J ^ 43 * v := by ring

/-- The constant of the resolvent change: `2b₂((e·27‖V‖ + J^{-2}·3J^{43}‖V‖)2b₂) ≤ J^{48}‖V‖`. -/
lemma dG_const_le {J v e : ℝ} (hJ : 8000 ≤ J) (hv : 0 ≤ v) (he : e ≤ 3) {t : ℝ} (ht : t ≤ (J ^ 2)⁻¹)
    {f : ℝ} (hf : f ≤ 3) (hf0 : 0 ≤ f) :
    2 * (2 * J ^ 3) * ((e * (27 * v) + t * (J ^ 43 * v * f)) * (2 * (2 * J ^ 3))) ≤ J ^ 48 * v := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h1 : t * (J ^ 43 * v * f) ≤ 3 * J ^ 41 * v := by
    calc t * (J ^ 43 * v * f) ≤ (J ^ 2)⁻¹ * (J ^ 43 * v * 3) :=
          mul_le_mul ht (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity) (by positivity)
      _ = 3 * J ^ 41 * v := by field_simp
  have h2 : e * (27 * v) ≤ 81 * v := by nlinarith
  have h41 : 81 ≤ J ^ 41 := le_trans (by norm_num) (le_trans hJ (le_self_pow₀ hJ1 (by norm_num)))
  have h3 : e * (27 * v) + t * (J ^ 43 * v * f) ≤ 4 * J ^ 41 * v := by nlinarith
  calc 2 * (2 * J ^ 3) * ((e * (27 * v) + t * (J ^ 43 * v * f)) * (2 * (2 * J ^ 3))) =
        16 * J ^ 6 * (e * (27 * v) + t * (J ^ 43 * v * f)) := by ring
    _ ≤ 16 * J ^ 6 * (4 * J ^ 41 * v) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 64 * J ^ 47 * v := by ring
    _ ≤ J * J ^ 47 * v := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hv
    _ = J ^ 48 * v := by ring

/-- `L = (2r+1)³ + |Λ|e^{-κ₀ r} ≤ J^{35}/4` at `r = ⌈J^{11}⌉`. -/
lemma lattice_le {J : ℝ} (hJ : 4000 ≤ J) (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) :
    4 * ((((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-((J ^ 9)⁻¹ * radius J))) ≤ J ^ 35 := by
  have h1 := card_mul_exp_le hcard (conj_numbers hJ).2.2.2
  have h2 := rowBound_le hJ
  rw [rowBound_eq] at h2
  linarith

/-- **Localization of one step at its root.** -/
theorem step_loc (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {J : ℝ} (hJ : 8000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V)
    (ι : Λ × Λ) {z : ℂ} {g₀ g₁ : Λ → ℂ} (h₀ : Old H S J z g₀) (h₁ : Old (H + piece V ι) S J z g₁)
    (hclose : 8 * J ^ 5 * ‖shiftedResolvent (H + piece V ι) S (timeOf J) z g₁ - shiftedResolvent H S (timeOf J) z g₀‖ ≤
      1) :
    (∀ x, ‖g₁ x - g₀ x‖ ≤ J ^ 43 * ‖V‖ * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 ι.1.1))) ∧
      OLoc ((J ^ 9)⁻¹ / 2) ι.1 (J ^ 48 * ‖V‖)
        (shiftedResolvent (H + piece V ι) S (timeOf J) z g₁ - shiftedResolvent H S (timeOf J) z g₀) := by
  have hJ0 : 0 < J := by linarith
  have hJ4 : 4000 ≤ J := by linarith
  obtain ⟨n1, n2, n3⟩ := root_numbers hJ
  set κ₀ : ℝ := (J ^ 9)⁻¹ with hκ₀
  have hκ0 : 0 ≤ κ₀ := by positivity
  set G₀ := shiftedResolvent H S (timeOf J) z g₀ with hG₀
  set G₁ := shiftedResolvent (H + piece V ι) S (timeOf J) z g₁ with hG₁
  set o := ι.1
  have c₀ := h₀.conjData hS hJ4
  have c₁ := h₁.conjData hS hJ4
  have hτ : ((1 - timeOf J : ℝ) : ℂ) = (((J ^ 2)⁻¹ : ℝ) : ℂ) := by rw [one_sub_timeOf, tauOf_eq hJ0]
  have hτn : ‖((1 - timeOf J : ℝ) : ℂ)‖ = (J ^ 2)⁻¹ := by
    rw [hτ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn₀ : ‖G₀‖ ≤ 2 * J ^ 3 := c₀.inv
  have hn₁ : ‖G₁‖ ≤ 2 * J ^ 3 := c₁.inv
  -- the mixed Jacobian
  obtain ⟨hu₀, hi₀⟩ := h₀.jac
  have hXd : ‖((1 - timeOf J : ℝ) : ℂ)‖ * ‖twoRes G₁ G₀ - twoRes G₀ G₀‖ ≤ 1 / 4 := by
    rw [hτn]
    have h1 : ‖twoRes G₁ G₀ - twoRes G₀ G₀‖ ≤ ‖G₁ - G₀‖ * ‖G₀‖ := by
      rw [QD.Lib.Approx.twoRes_sub_tel, sub_self]
      have e : twoRes G₀ (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
        ext x y
        simp [twoRes]
      rw [e, add_zero]
      exact QD.Lib.Approx.norm_twoRes_le_mul hM _ _
    have h2 : ‖G₁ - G₀‖ * ‖G₀‖ ≤ ‖G₁ - G₀‖ * (2 * J ^ 3) := mul_le_mul_of_nonneg_left hn₀ (norm_nonneg _)
    calc (J ^ 2)⁻¹ * ‖twoRes G₁ G₀ - twoRes G₀ G₀‖ ≤ (J ^ 2)⁻¹ * (‖G₁ - G₀‖ * (2 * J ^ 3)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (8 * J ^ 5 * ‖G₁ - G₀‖) / (4 * J ^ 4) := by field_simp; ring
      _ ≤ 1 / (4 * J ^ 4) := div_le_div_of_nonneg_right hclose (by positivity)
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ (n := 4) (by linarith : 1 ≤ J)])
  obtain ⟨hum, him⟩ := mixed_jac hu₀ hi₀ hS.norm hXd
  have hdef : ∀ o' : Λ, ‖wt κ₀ o' * (1 - ((1 - timeOf J : ℝ) : ℂ) • (twoRes G₁ G₀ * cplx S)) * wt' κ₀ o' -
      (1 - ((1 - timeOf J : ℝ) : ℂ) • (twoRes G₁ G₀ * cplx S))‖ ≤ 1 / (2 * 4) := by
    intro o'
    have hXn : ‖twoRes G₁ G₀‖ ≤ 2 * J ^ 3 * (2 * J ^ 3) :=
      (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul hn₁ hn₀ (norm_nonneg _) (by positivity))
    have hX := c₁.norm_twoRes_mixed_sub_le hM c₀ o'
    have h := jac_conj_sub_le hS.range hS.norm hκ0 c₀.κ1 (tauOf_pos hJ0).le (by positivity) (by positivity) hXn o' hX
    rw [one_sub_timeOf]
    refine h.trans ?_
    rw [tauOf_eq hJ0]
    exact n1
  have hent := fun x y => inv_entry_le hum (by norm_num : (0 : ℝ) < 4) him hdef x y
  -- the trace change
  have htr := trace_step h₀.sol h₁.sol
  have hloc := oLoc_res_piece_res c₀ c₁ hV ι
  have hb : ∀ y, ‖(-fun x => siteTrace (G₁ * (piece V ι * G₀)) x) y‖ ≤
      2 * (2 * J ^ 3) * (Real.exp κ₀ * (27 * ‖V‖) * (2 * (2 * J ^ 3))) * Real.exp (-(2 * κ₀ * supDist y.1 o.1)) := by
    intro y
    rw [Pi.neg_apply, norm_neg]
    exact hloc.siteTrace_le y
  set Jm := 1 - ((1 - timeOf J : ℝ) : ℂ) • (twoRes G₁ G₀ * cplx S) with hJm
  have hdg : g₁ - g₀ = Jm⁻¹ *ᵥ (-fun x => siteTrace (G₁ * (piece V ι * G₀)) x) := by
    rw [← htr, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hum),
      Matrix.one_mulVec]
  have hL := lattice_le hJ4 hcard
  have hLn : 0 ≤ (((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-((J ^ 9)⁻¹ * radius J)) := by
    positivity
  have hδ : ∀ x, ‖g₁ x - g₀ x‖ ≤ J ^ 43 * ‖V‖ * Real.exp (-(κ₀ * supDist x.1 o.1)) := by
    intro x
    have h := vec_decay (by norm_num) (by positivity) hκ0 hent o hb (radius J) x
    rw [← hdg, Pi.sub_apply] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have := dg_const_le hJ (norm_nonneg V) hL hLn n2
    calc 2 * 4 * (2 * (2 * J ^ 3) * (Real.exp κ₀ * (27 * ‖V‖) * (2 * (2 * J ^ 3)))) *
          ((((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-(κ₀ * radius J))) =
        8 * (2 * (2 * J ^ 3) * (Real.exp κ₀ * (27 * ‖V‖) * (2 * (2 * J ^ 3)))) *
          ((((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-((J ^ 9)⁻¹ * radius J))) := by ring
      _ ≤ J ^ 43 * ‖V‖ := this
  refine ⟨hδ, ?_⟩
  -- the resolvent change
  set κ := κ₀ / 2 with hκ
  have hκ0' : 0 ≤ κ := by positivity
  have c₀' := c₀.mono hκ0' (by linarith)
  have c₁' := c₁.mono hκ0' (by linarith)
  have hSg : ∀ x, ‖(cplx S *ᵥ (g₁ - g₀)) x‖ ≤
      J ^ 43 * ‖V‖ * Real.exp κ₀ * Real.exp (-(2 * κ * supDist x.1 o.1)) := by
    intro x
    have h := walk_vec_decay hS.nonneg hS.row hS.range (by positivity) hκ0 o (fun y => hδ y) x
    have e : 2 * κ = κ₀ := by rw [hκ]; ring
    rwa [e]
  have hD := oLoc_orbDiag (M := M) (by positivity) o hSg
  have hP := oLoc_piece hV hκ0' ι
  have hPD := hP.sub (hD.smul ((1 - timeOf J : ℝ) : ℂ))
  have hres := res_step h₀.sol h₁.sol
  have hY := (hPD.mul_right (c₀'.norm_owt'_conj_inv_le o)).mul_left
    (norm_owt_conj_inv_le c₁'.range c₁'.unit c₁'.κ0 c₁'.κ1 c₁'.b₂0 c₁'.off c₁'.inv c₁'.small o)
  have hneg := hY.smul (-1 : ℂ)
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at hneg
  rw [← hG₀, ← hG₁] at hres
  rw [hres]
  refine hneg.mono ?_
  rw [hτn]
  exact dG_const_le hJ (norm_nonneg V) n3 le_rfl n2 (Real.exp_pos _).le

end QD.Inputchange
