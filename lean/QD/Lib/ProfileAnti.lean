module

public import QD.Defs.Setting.Inputs

/-!
# Library: the profile decreases in the order
-/

@[expose] public section

namespace QD.Lib.ProfileAnti

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- `(1 + a/q')^{q'} ≤ (1 + a/q)^q` for `0 < q' ≤ q`, `a ≥ 0`. -/
lemma one_add_div_rpow_le {a q q' : ℝ} (ha : 0 ≤ a) (hq' : 0 < q') (hqq : q' ≤ q) :
    (1 + a / q') ^ q' ≤ (1 + a / q) ^ q := by
  have hq : 0 < q := hq'.trans_le hqq
  have hs : 0 ≤ a / q := div_nonneg ha hq.le
  have hp : 1 ≤ q / q' := (one_le_div hq').2 hqq
  have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ a / q by linarith) hp
  have e : q / q' * (a / q) = a / q' := by field_simp
  rw [e] at hb
  calc (1 + a / q') ^ q' ≤ ((1 + a / q) ^ (q / q')) ^ q' :=
        Real.rpow_le_rpow (by positivity) hb hq'.le
    _ = (1 + a / q) ^ q := by
        rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ q hq'.ne']

/-- **The profile decreases in the order.** -/
lemma profile_anti {Cpr q q' J : ℝ} (hC : 0 < Cpr) (hJ : 0 < J) (hq' : 0 < q') (hqq : q' ≤ q)
    (x y : Fin 3 → ℤ) : profile Cpr q J x y ≤ profile Cpr q' J x y := by
  have hq : 0 < q := hq'.trans_le hqq
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have ha : 0 ≤ (supDist x y : ℝ) / (Cpr * J) := div_nonneg hd (mul_pos hC hJ).le
  have e : ∀ p : ℝ, 0 < p → (supDist x y : ℝ) / (Cpr * p * J) = (supDist x y : ℝ) / (Cpr * J) / p := by
    intro p hp
    rw [div_div]
    ring_nf
  unfold profile
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
  rw [e q hq, e q' hq']
  set a := (supDist x y : ℝ) / (Cpr * J)
  have hu : 0 < 1 + a / q := by positivity
  have hu' : 0 < 1 + a / q' := by positivity
  have h1 := one_add_div_rpow_le ha hq' hqq
  have e1 : ∀ (u p : ℝ), 0 < u → u ^ (-(p / 2)) = (u ^ p) ^ (-(1 / 2 : ℝ)) := by
    intro u p hu
    rw [← Real.rpow_mul hu.le]
    ring_nf
  rw [e1 _ q hu, e1 _ q' hu']
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)

/-- The crude bounds at the order `q` give them at every smaller positive order. -/
lemma crude_anti {Cpr q q' J R : ℝ} (hC : 0 < Cpr) (hJ : 0 < J) (hq' : 0 < q') (hqq : q' ≤ q) (hR : 0 ≤ R)
    {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G) : CrudeBoundsCore Cpr q' J R H G :=
  ⟨h.1, h.2.1, fun x y => (h.2.2 x y).trans (mul_le_mul_of_nonneg_left (profile_anti hC hJ hq' hqq _ _) hR)⟩

end QD.Lib.ProfileAnti
