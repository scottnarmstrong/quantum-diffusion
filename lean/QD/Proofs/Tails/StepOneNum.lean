module

public import QD.Proofs.Tails.Mesh

/-!
# Proposition 20.1, Step 1: the numbers

The annuli `2^j r^{1+ε} < |x - x₀| ≤ 2^{j+1} r^{1+ε}`, with `y_j = r/(2^j r^{1+ε}) = 2^{-j} r^{-ε}`, the mesh spacing
`h_j = (y_j/r²)^b = (r R_j)^{-b}`; the interpolation error is below the threshold, and the number of mesh cubes times the
failure probability at one point sums over `j` to `C r^{6b+N+1-εκ}`, `κ = 2k - m - 1 - 3b`
(proof of Proposition 20.1).
-/

@[expose] public section

namespace QD.Tails

/-- The ratio `y_j = r/R_j` for the annulus of inner radius `R_j = 2^j r^{1+ε}`. -/
noncomputable def yj (r ε : ℝ) (j : ℕ) : ℝ :=
  r / (2 ^ j * r ^ (1 + ε))

lemma yj_pos {r : ℝ} (hr : 0 < r) (ε : ℝ) (j : ℕ) : 0 < yj r ε j := by
  unfold yj
  positivity

lemma yj_eq {r : ℝ} (hr : 0 < r) (ε : ℝ) (j : ℕ) : yj r ε j = (1 / 2) ^ j * r ^ (-ε) := by
  unfold yj
  rw [Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le, one_div_pow]
  field_simp

lemma yj_le_one {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε) (j : ℕ) : yj r ε j ≤ 1 := by
  rw [yj_eq (by linarith) ε j]
  have h1 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : r ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  calc ((1 : ℝ) / 2) ^ j * r ^ (-ε) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- The mesh spacing on the annulus `j`. -/
noncomputable def hj (r ε : ℝ) (b j : ℕ) : ℝ :=
  (yj r ε j / r ^ 2) ^ b

lemma hj_pos {r : ℝ} (hr : 0 < r) (ε : ℝ) (b j : ℕ) : 0 < hj r ε b j := by
  unfold hj
  have := yj_pos hr ε j
  positivity

lemma hj_le {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε) {b : ℕ} (hb : 1 ≤ b) (j : ℕ) : hj r ε b j ≤ (r ^ 2)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hy := yj_le_one hr hε j
  have hy0 := yj_pos hr0 ε j
  have h1 : yj r ε j / r ^ 2 ≤ (r ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hy
  have h2 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  unfold hj
  calc (yj r ε j / r ^ 2) ^ b ≤ (yj r ε j / r ^ 2) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (h1.trans h2) hb
    _ ≤ (r ^ 2)⁻¹ := by rw [pow_one]; exact h1

/-- **The interpolation error is below the threshold** (proof of Proposition 20.1): for `δ ≥ r^{-2}`,
`2M (L r² h_j)² ≤ (c/2) δ r^{-N} y_j^{m+1}` once `r ≥ 4 M L²/c`, if `m + 1 ≤ 2b` and `N + 7 ≤ 4b`. -/
lemma interp_numeric {r ε m N δ c Llip Mr : ℝ} {b : ℕ} (j : ℕ) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hc : 0 < c)
    (hb1 : m + 1 ≤ 2 * b) (hb2 : N + 7 ≤ 4 * b) (hr₁ : 4 * Mr * Llip ^ 2 / c ≤ r)
    (hδ : r ^ (-2 : ℝ) ≤ δ) :
    2 * Mr * (Llip * r ^ 2 * hj r ε b j) ^ 2 ≤ c / 2 * δ * (r ^ (-N) * yj r ε j ^ (m + 1)) := by
  have hr0 : 0 < r := by linarith
  set y := yj r ε j with hy
  have hy0 : 0 < y := yj_pos hr0 ε j
  have hy1 : y ≤ 1 := yj_le_one hr hε j
  have hh : hj r ε b j ^ 2 = y ^ (2 * b) * r ^ (-(4 * b : ℝ)) := by
    have e : r ^ (-(4 * b : ℝ)) = (r ^ (4 * b))⁻¹ := by
      rw [Real.rpow_neg hr0.le, show (4 * b : ℝ) = ((4 * b : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [e]
    unfold hj
    rw [← hy, div_pow, ← pow_mul, div_pow, ← pow_mul, ← pow_mul]
    rw [show b * 2 = 2 * b by ring, show 2 * b * 2 = 4 * b by ring, div_eq_mul_inv]
  have hy2b : y ^ (2 * b) ≤ y ^ (m + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by push_cast; linarith)
  have hpow : r ≤ r ^ (4 * b - 6 - N) := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (4 * b - 6 - N) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hkey : 2 * Mr * Llip ^ 2 * r ^ (4 - 4 * b : ℝ) ≤ c / 2 * (r ^ (-2 : ℝ) * r ^ (-N)) := by
    have e1 : r ^ (-2 : ℝ) * r ^ (-N) = r ^ (4 - 4 * b : ℝ) * r ^ (4 * b - 6 - N) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      ring_nf
    rw [e1]
    have h4 : 4 * Mr * Llip ^ 2 / c ≤ r ^ (4 * b - 6 - N) := hr₁.trans hpow
    rw [div_le_iff₀ hc] at h4
    have hp : 0 < r ^ (4 - 4 * b : ℝ) := by positivity
    nlinarith
  have e2 : (Llip * r ^ 2 * hj r ε b j) ^ 2 = Llip ^ 2 * r ^ (4 : ℝ) * hj r ε b j ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [e2, hh]
  have e3 : r ^ (4 : ℝ) * r ^ (-(4 * b : ℝ)) = r ^ (4 - 4 * b : ℝ) := by
    rw [← Real.rpow_add hr0]
    ring_nf
  calc 2 * Mr * (Llip ^ 2 * r ^ (4 : ℝ) * (y ^ (2 * b) * r ^ (-(4 * b : ℝ))))
      = 2 * Mr * Llip ^ 2 * (r ^ (4 : ℝ) * r ^ (-(4 * b : ℝ))) * y ^ (2 * b) := by ring
    _ = 2 * Mr * Llip ^ 2 * r ^ (4 - 4 * b : ℝ) * y ^ (2 * b) := by rw [e3]
    _ ≤ c / 2 * (r ^ (-2 : ℝ) * r ^ (-N)) * y ^ (m + 1) := by
        refine mul_le_mul hkey hy2b (by positivity) (by positivity)
    _ ≤ c / 2 * (δ * r ^ (-N)) * y ^ (m + 1) := by gcongr
    _ = c / 2 * δ * (r ^ (-N) * y ^ (m + 1)) := by ring

/-- The number of mesh cubes on the annulus `j`. -/
lemma card_mesh_le {r ε B : ℝ} {b : ℕ} (j : ℕ) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hb : 1 ≤ b) (hB : 0 ≤ B) :
    ((meshBox 3 (hj r ε b j) B).card : ℝ) ≤ (2 * B + 2) ^ 3 * (r ^ 2 / yj r ε j) ^ (3 * b) := by
  have hr0 : 0 < r := by linarith
  have hh0 := hj_pos hr0 ε b j
  have hh1 : hj r ε b j ≤ 1 := (hj_le hr hε hb j).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hr))
  refine (card_meshBox_le 3 hh0 hB).trans ?_
  have e : (r ^ 2 / yj r ε j) ^ (3 * b) = ((hj r ε b j)⁻¹) ^ 3 := by
    unfold hj
    rw [inv_pow, ← pow_mul, ← inv_pow, inv_div, mul_comm]
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  rw [← div_eq_mul_inv, le_div_iff₀ hh0, add_mul, div_mul_cancel₀ _ hh0.ne']
  linarith

/-- The term of the annulus `j`: mesh cubes times the failure probability at one point. -/
lemma shell_term_le {r ε m N K : ℝ} {b k : ℕ} (j : ℕ) (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hκ : 1 ≤ (2 * k : ℝ) - m - 1 - 3 * b) :
    (r ^ 2 / yj r ε j) ^ (3 * b) * (K * (r ^ (N + 1) * yj r ε j ^ ((2 * k : ℝ) - m - 1))) ≤
      K * r ^ (6 * b + N + 1 - ε * ((2 * k : ℝ) - m - 1 - 3 * b)) * (1 / 2) ^ j := by
  have hr0 : 0 < r := by linarith
  set κ : ℝ := (2 * k : ℝ) - m - 1 - 3 * b with hκdef
  set y := yj r ε j with hy
  have hy0 : 0 < y := yj_pos hr0 ε j
  have e0 : y ^ κ = y ^ ((2 * k : ℝ) - m - 1) / y ^ (3 * b) := by
    rw [hκdef, show (2 * k : ℝ) - m - 1 - 3 * b = ((2 * k : ℝ) - m - 1) - ((3 * b : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_sub hy0 ((2 * k : ℝ) - m - 1) ((3 * b : ℕ) : ℝ), Real.rpow_natCast]
  have e1 : (r ^ 2 / y) ^ (3 * b) * y ^ ((2 * k : ℝ) - m - 1) = r ^ (6 * b) * y ^ κ := by
    rw [e0, div_pow, ← pow_mul, show 2 * (3 * b) = 6 * b by ring]
    field_simp
  have e2 : y ^ κ = ((2 : ℝ) ^ j) ^ (-κ) * r ^ (-(ε * κ)) := by
    rw [hy, yj_eq hr0, Real.mul_rpow (by positivity) (by positivity), one_div_pow, one_div,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_mul hr0.le]
    ring_nf
  have e3 : ((2 : ℝ) ^ j) ^ (-κ) ≤ (1 / 2) ^ j := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    calc ((2 : ℝ) ^ j) ^ (-κ) ≤ ((2 : ℝ) ^ j) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (1 / 2) ^ j := by rw [Real.rpow_neg_one, one_div_pow, one_div]
  have e4 : r ^ (6 * b) * r ^ (N + 1) * r ^ (-(ε * κ)) = r ^ (6 * b + N + 1 - ε * κ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    push_cast
    ring_nf
  calc (r ^ 2 / y) ^ (3 * b) * (K * (r ^ (N + 1) * y ^ ((2 * k : ℝ) - m - 1)))
      = K * r ^ (N + 1) * ((r ^ 2 / y) ^ (3 * b) * y ^ ((2 * k : ℝ) - m - 1)) := by ring
    _ = K * (r ^ (6 * b) * r ^ (N + 1) * r ^ (-(ε * κ))) * ((2 : ℝ) ^ j) ^ (-κ) := by
        rw [e1, e2]
        ring
    _ ≤ K * (r ^ (6 * b) * r ^ (N + 1) * r ^ (-(ε * κ))) * (1 / 2) ^ j := by gcongr
    _ = K * r ^ (6 * b + N + 1 - ε * κ) * (1 / 2) ^ j := by rw [e4]

end QD.Tails
