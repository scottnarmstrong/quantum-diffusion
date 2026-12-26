module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M5.Linear
public import QD.Lib.ProfileAnti
public import QD.Lib.M9CellsTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The auxiliary estimates at time one

proof of Lemma 14.5: on the auxiliary cube, at `E_* + ik^{-2}` and time one, "for every fixed `ε > 0` we obtain
`‖X⁺_aux - ((Id - S_aux) + k^{-2}v_*^{-1}Id)^{-1}‖ ≤ εk²`" (the term `(τ + |Δ|)‖X - K‖` of the conjugate distance with `τ = 0`,
`|Δ| = k^{-2}`; `K = K_1(z, z̄)`), and "From either cell to `∂Ω` or its exterior neighbors the block norms of `G_aux` are at most
`k^{-100}` by the profile at order `30000`, since the distance is at least `k^{1.02} - 2`". `QD.M9Cells.AuxGood` records the two
bounds in the form of the hypotheses of Lemma 9.13.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace QD.M9Cells

variable {Λa : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The parameter `E + ik^{-2}` in the form of `QD.GPairs.Stmt`. -/
noncomputable def zk (E : ℝ) (k : ℕ) : ℂ :=
  (E : ℂ) + Complex.I * ((k : ℂ) ^ 2)⁻¹

/-- The two hypotheses of Lemma 9.13 on the auxiliary cube: the `X⁺` estimate with constant `c` and the block bound `k^{-100}`
at distances at least `r`. -/
def AuxGood (Sa : Matrix Λa Λa ℝ) (H : Matrix (Λa × Fin M) (Λa × Fin M) ℂ) (E : ℝ) (k : ℕ) (c : ℝ) (r : ℕ) : Prop :=
  matOpNorm (twoRes (matResolvent H (zk E k)) (matResolvent H (zk E k))ᴴ -
      walkKernel Sa 1 (scStieltjes (zk E k)) (conj (scStieltjes (zk E k)))) ≤ c * (k : ℝ) ^ 2 ∧
    ∀ x y : Λa, r ≤ supDist x.1 y.1 → matOpNorm (block (matResolvent H (zk E k)) x y) ≤ (k : ℝ) ^ (-100 : ℝ)

lemma zk_eq (E : ℝ) {k : ℕ} (hk : 0 < k) : zk E k = ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2 : ((k : ℂ) ^ 2)⁻¹ = (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_neg hk'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rfl
  unfold zk
  rw [h2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring

lemma heightLength_one {k : ℕ} (hk : 0 < k) : heightLength (1 - 1) ((k : ℝ) ^ (-2 : ℝ)) = k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold heightLength
  rw [sub_self, zero_add, ← Real.rpow_mul hk'.le]
  norm_num

/-- The conjugate distance at time one bounds `η ‖X⁺ - K⁺‖`. -/
lemma norm_sub_le_of_dist {S : Matrix Λa Λa ℝ} {𝒬 : Matrix Λa Λa ℂ} {E η c : ℝ} (hη : 0 < η) (hc : 0 ≤ c) {g : Λa → ℂ}
    {X : Matrix Λa Λa ℂ}
    (hd : distFromWalk S 𝒬 1 ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩)) g
      (fun x => conj (g x)) X ≤ ENNReal.ofReal c) :
    η * matOpNorm (X - walkKernel S 1 (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩))) ≤ c := by
  unfold distFromWalk distOpp at hd
  have h1 := le_trans (le_add_right (le_add_left le_rfl)) hd
  rw [ENNReal.ofReal_le_ofReal_iff hc] at h1
  have hΔ : ‖specGap (⟨E, η⟩ : ℂ) (conj (⟨E, η⟩ : ℂ))‖ = η := by
    unfold specGap
    have e : (⟨E, η⟩ : ℂ) - conj (⟨E, η⟩ : ℂ) = 2 * Complex.I * η := by
      apply Complex.ext
      · simp
      · simp
        ring
    rw [e, mul_div_cancel_left₀ _ (by simp), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  rw [sub_self, zero_add, hΔ] at h1
  exact h1

/-- The two bounds at one solution `g` give `AuxGood`. -/
lemma auxGood_of_bounds {Sa : Matrix Λa Λa ℝ} {H : Matrix (Λa × Fin M) (Λa × Fin M) ℂ} {E c : ℝ} {k r : ℕ} (hk : 0 < k)
    (hc : 0 ≤ c) {𝒬 : Matrix Λa Λa ℂ} {g : Λa → ℂ}
    (hd : distFromWalk Sa 𝒬 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ (conj (⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ : ℂ))
      (scStieltjes ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩) (conj (scStieltjes ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩)) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g) (shiftedResolvent H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g)ᴴ) ≤
        ENNReal.ofReal c)
    (hb : ∀ x y : Λa, r ≤ supDist x.1 y.1 →
      matOpNorm (block (shiftedResolvent H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g) x y) ≤ (k : ℝ) ^ (-100 : ℝ)) :
    AuxGood Sa H E k c r := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hη : 0 < (k : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hk' _
  rw [QD.Lib.M9CellsTools.shiftedResolvent_one] at hd hb
  unfold AuxGood
  rw [zk_eq E hk]
  refine ⟨?_, hb⟩
  have h := norm_sub_le_of_dist hη hc hd
  have e : (k : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ 2 = 1 := by
    rw [Real.rpow_neg hk'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (k : ℝ))
  rw [← mul_assoc, mul_comm ((k : ℝ) ^ 2), e, one_mul] at h'
  linarith

/-- The profile of order at least `30000` at the length `k`, times a prefactor at most `k`, is at most `k^{-100}` at distances
at least `k^{1.02}`, for large `k`. -/
lemma far_profile {Cpr : ℝ} (hC : 0 < Cpr) : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ q : ℝ, 30000 ≤ q → ∀ A : ℝ, A ≤ k →
    ∀ x y : Fin 3 → ℤ, (k : ℝ) ^ (1.02 : ℝ) ≤ supDist x y → A * profile Cpr q k x y ≤ (k : ℝ) ^ (-100 : ℝ) := by
  set C' : ℝ := Cpr * 30000 with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨⌈C' ^ (15000 / 199 : ℝ)⌉₊ + 1, fun k hk q hq A hA x y hd => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := le_trans (Nat.le_add_left _ _) hk
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by linarith
  have hkC : C' ^ (15000 / 199 : ℝ) ≤ k := by
    have h1 := Nat.le_ceil (C' ^ (15000 / 199 : ℝ))
    have h2 : (⌈C' ^ (15000 / 199 : ℝ)⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    linarith
  set D : ℝ := (supDist x y : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hp0 : 0 ≤ profile Cpr q k x y := by
    unfold profile
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have h1 : profile Cpr q k x y ≤ profile Cpr 30000 k x y :=
    QD.Lib.ProfileAnti.profile_anti hC hk0 (by norm_num) hq x y
  -- the second factor at order `30000`
  have hX : (k : ℝ) ^ (0.02 : ℝ) / C' ≤ 1 + D / (Cpr * 30000 * k) := by
    have e : (k : ℝ) ^ (0.02 : ℝ) = (k : ℝ) ^ (1.02 : ℝ) / k := by
      rw [show (1.02 : ℝ) = 0.02 + 1 by norm_num, Real.rpow_add hk0, Real.rpow_one, mul_div_cancel_right₀ _ hk0.ne']
    rw [e, div_div, mul_comm (k : ℝ), ← hC']
    have : (k : ℝ) ^ (1.02 : ℝ) / (C' * k) ≤ D / (C' * k) := div_le_div_of_nonneg_right hd (by positivity)
    linarith [div_nonneg hD0 (by positivity : (0 : ℝ) ≤ C' * k)]
  have hXpos : 0 < (k : ℝ) ^ (0.02 : ℝ) / C' := div_pos (Real.rpow_pos_of_pos hk0 _) hC'0
  have h2 : profile Cpr 30000 k x y ≤ ((k : ℝ) ^ (0.02 : ℝ) / C') ^ (-(30000 / 2 : ℝ)) := by
    unfold profile
    have ha : (1 + D) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hb : (1 + D / (Cpr * 30000 * k)) ^ (-((30000 : ℝ) / 2)) ≤ ((k : ℝ) ^ (0.02 : ℝ) / C') ^ (-(30000 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hXpos hX (by norm_num)
    have hb0 : 0 ≤ (1 + D / (Cpr * 30000 * k)) ^ (-((30000 : ℝ) / 2)) := Real.rpow_nonneg (by positivity) _
    calc (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / (Cpr * 30000 * k)) ^ (-((30000 : ℝ) / 2))
        ≤ 1 * (1 + D / (Cpr * 30000 * k)) ^ (-((30000 : ℝ) / 2)) := mul_le_mul_of_nonneg_right ha hb0
      _ ≤ _ := by rw [one_mul]; exact hb
  have e3 : ((k : ℝ) ^ (0.02 : ℝ) / C') ^ (-(30000 / 2 : ℝ)) = C' ^ (15000 : ℝ) * (k : ℝ) ^ (-300 : ℝ) := by
    rw [Real.div_rpow (Real.rpow_nonneg hk0.le _) hC'0.le, ← Real.rpow_mul hk0.le, Real.rpow_neg hC'0.le,
      div_inv_eq_mul, mul_comm, show (0.02 : ℝ) * -(30000 / 2) = -300 by norm_num,
      show (30000 / 2 : ℝ) = 15000 by norm_num]
  have h4 : C' ^ (15000 : ℝ) ≤ (k : ℝ) ^ (199 : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hC'0.le _) hkC (show (0 : ℝ) ≤ 199 by norm_num)
    rwa [← Real.rpow_mul hC'0.le, show (15000 / 199 : ℝ) * 199 = 15000 by norm_num] at this
  have e5 : (k : ℝ) * ((k : ℝ) ^ (199 : ℝ) * (k : ℝ) ^ (-300 : ℝ)) = (k : ℝ) ^ (-100 : ℝ) := by
    rw [← Real.rpow_add hk0]
    conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk0]
    norm_num
  have hk300 : 0 ≤ (k : ℝ) ^ (-300 : ℝ) := Real.rpow_nonneg hk0.le _
  calc A * profile Cpr q k x y ≤ k * profile Cpr q k x y := mul_le_mul_of_nonneg_right hA hp0
    _ ≤ k * (C' ^ (15000 : ℝ) * (k : ℝ) ^ (-300 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hk0.le
        rw [← e3]
        exact h1.trans h2
    _ ≤ k * ((k : ℝ) ^ (199 : ℝ) * (k : ℝ) ^ (-300 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hk300) hk0.le
    _ = _ := e5

end QD.M9Cells
