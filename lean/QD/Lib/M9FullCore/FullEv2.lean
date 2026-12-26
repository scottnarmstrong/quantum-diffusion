module

public import QD.Lib.M9FullCore.FullEv

/-!
# Lemma 14.20: the numerical conditions of Step 2 on the full cube

`eta_facts`: the agreement error `η = C_N n^{-N'}` of Lemma 6.17 is at most
`n^{-1}`, below the block profile `C_z(1 + n)^{-a}`, and the full-cube tails `n^{-N_b} + n³η` are at most `n^{-N₀}`, once `n` is
large and `N', N_b` exceed `N₀, a` by margins. `half_ge`: the inward radius `⌊(m + 1)/2⌋` of the subcubes of side
`m = ⌈J^{80}⌉`. `full_ev_J`: all conditions on one length `J`.
-/

@[expose] public section

open Filter

namespace QD.Lib.M9FullCore

/-- **The agreement error and the tails.** -/
lemma eta_facts {n CN N' Nb N₀ a Cz : ℝ} (hCz : 0 < Cz) (ha : 0 ≤ a) (hN₀ : 0 ≤ N₀) (hN'₀ : N₀ + 5 ≤ N')
    (hN'a : a + 2 ≤ N') (hNb : N₀ + 1 ≤ Nb) (hn2 : 2 ≤ n) (hnC : CN ≤ n) (hnz : 2 ^ a ≤ Cz * n) :
    CN * n ^ (-N') ≤ n ^ (-1 : ℝ) ∧ CN * n ^ (-N') ≤ Cz * (1 + n) ^ (-a) ∧
      n ^ (-Nb) + n ^ 3 * (CN * n ^ (-N')) ≤ n ^ (-N₀) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have key : CN * n ^ (-N') ≤ n ^ (1 - N') := by
    rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hnC (Real.rpow_nonneg hn0.le _)
  have mono : ∀ u v : ℝ, u ≤ v → n ^ u ≤ n ^ v := fun u v h => Real.rpow_le_rpow_of_exponent_le hn1 h
  refine ⟨key.trans (mono _ _ (by linarith)), ?_, ?_⟩
  · have h1 : (2 * n) ^ (-a) ≤ (1 + n) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : (2 * n) ^ (-a) = (2 ^ a)⁻¹ * n ^ (-a) := by
      rw [Real.mul_rpow (by norm_num) hn0.le, Real.rpow_neg (by norm_num)]
    have h3 : n ^ (1 - N') ≤ n ^ (-1 : ℝ) * n ^ (-a) := by
      rw [← Real.rpow_add hn0]; exact mono _ _ (by linarith)
    have h4 : n ^ (-1 : ℝ) ≤ Cz * (2 ^ a)⁻¹ := by
      rw [Real.rpow_neg_one, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ hn0]
      linarith
    calc CN * n ^ (-N') ≤ n ^ (-1 : ℝ) * n ^ (-a) := key.trans h3
      _ ≤ Cz * (2 ^ a)⁻¹ * n ^ (-a) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hn0.le _)
      _ = Cz * (2 * n) ^ (-a) := by rw [h2]; ring
      _ ≤ Cz * (1 + n) ^ (-a) := mul_le_mul_of_nonneg_left h1 hCz.le
  · have h3 : n ^ 3 * (CN * n ^ (-N')) ≤ n ^ (-N₀ - 1) := by
      calc n ^ 3 * (CN * n ^ (-N')) ≤ n ^ 3 * n ^ (1 - N') :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = n ^ (4 - N') := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num; ring_nf
        _ ≤ n ^ (-N₀ - 1) := mono _ _ (by linarith)
    have h4 : n ^ (-Nb) ≤ n ^ (-N₀ - 1) := mono _ _ (by linarith)
    have h5 : n ^ (-N₀ - 1) = n ^ (-N₀) * n⁻¹ := by
      rw [Real.rpow_sub hn0, Real.rpow_one, div_eq_mul_inv]
    have h6 : n⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
    have h7 : 0 ≤ n ^ (-N₀) := Real.rpow_nonneg hn0.le _
    rw [h5] at h3 h4
    nlinarith

/-- The inward radius of a subcube of side `⌈J^{80}⌉`. -/
lemma half_ge (J : ℝ) : J ^ (80 : ℝ) / 2 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) := by
  have h1 : ⌈J ^ (80 : ℝ)⌉₊ ≤ 2 * ((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2) := by omega
  have h2 : J ^ (80 : ℝ) ≤ (⌈J ^ (80 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- **The conditions on one length.** -/
lemma full_ev_J {C₀ e₁ e₂ γ₁ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hγ₁ : 0 < γ₁) :
    ∀ᶠ J : ℝ in atTop, 2 ≤ J ∧ C₀ ≤ J ∧ C₀ ≤ J ^ γ₁ ∧ J ^ (-1 : ℝ) ≤ e₁ ∧ C₀ * J ^ (-89 : ℝ) ≤ e₂ ∧
      2 * (⌈J ^ 3⌉₊ : ℝ) + 2 * J ^ (52 : ℝ) + 6 * J + 4 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 2 C₀),
    (tendsto_rpow_atTop hγ₁).eventually_ge_atTop C₀,
    (tendsto_rpow_neg_atTop one_pos).eventually (ge_mem_nhds he₁),
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt C₀ (by norm_num : (-89 : ℝ) < 0) he₂] with J hJ h1 h2 h3
  have hJ2 : 2 ≤ J := (le_max_left _ _).trans hJ
  have hJ0 : 0 < J := by linarith
  refine ⟨hJ2, (le_max_right _ _).trans hJ, h1, h2, h3.le, ?_⟩
  refine le_trans ?_ (half_ge J)
  have hc : (⌈J ^ 3⌉₊ : ℝ) ≤ J ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have e52 : J ^ (80 : ℝ) = J ^ (52 : ℝ) * J ^ (28 : ℝ) := by rw [← Real.rpow_add hJ0]; norm_num
  have h28 : (28 : ℝ) ≤ J ^ (28 : ℝ) := by
    calc (28 : ℝ) ≤ 2 ^ (28 : ℝ) := by norm_num
      _ ≤ J ^ (28 : ℝ) := Real.rpow_le_rpow (by norm_num) hJ2 (by norm_num)
  have h3' : J ^ 3 ≤ J ^ (52 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1' : J ≤ J ^ (52 : ℝ) := by
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (52 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h0' : 1 ≤ J ^ (52 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hP : 0 ≤ J ^ (52 : ℝ) := by positivity
  rw [e52]
  nlinarith

end QD.Lib.M9FullCore
