module

public import QD.Defs.M1.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 14.7: the elementary inequalities at a long previous length `x = J_-`

The margins of Lemma 14.6 (proof of Lemma 14.7), the count of the sites of `𝒜 ∪ Q`, the sum of the minor
tails over all minors and the bound of the small part.
-/

@[expose] public section

open Filter

namespace QD.M9Imaginary

/-- The margins between the strict and the relaxed crude constants and errors. -/
lemma margins {x ν₀ : ℝ} {M : ℕ} (hx : 20 ≤ x) (hν : 0 < ν₀) (hν1 : ν₀ ≤ 1) (h2 : 2 ≤ x ^ (0.2 * ν₀)) (hM : 1 ≤ M)
    (hMx : (M : ℝ) ≤ x ^ ν₀) :
    1 ≤ x ^ (0.8 * ν₀) ∧ (x ^ (0.8 * ν₀))⁻¹ - (x ^ ν₀)⁻¹ ≥ x ^ (-90 : ℝ) ∧ x ^ ν₀ - x ^ (0.8 * ν₀) ≥ x ^ (-90 : ℝ) ∧
      2 * (M : ℝ) ^ (-0.40 : ℝ) - (M : ℝ) ^ (-0.40 : ℝ) ≥ x ^ (-90 : ℝ) ∧ (1 : ℝ) / 4 - 1 / 5 ≥ x ^ (-90 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h80 : 1 ≤ x ^ (0.8 * ν₀) := Real.one_le_rpow hx1 (by positivity)
  have hsplit : x ^ ν₀ = x ^ (0.8 * ν₀) * x ^ (0.2 * ν₀) := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have h90 : ∀ e : ℝ, -90 ≤ e → x ^ (-90 : ℝ) ≤ x ^ e := fun e he => Real.rpow_le_rpow_of_exponent_le hx1 he
  have hinv : (x ^ ν₀)⁻¹ = x ^ (-ν₀) := (Real.rpow_neg hx0.le _).symm
  refine ⟨h80, ?_, ?_, ?_, ?_⟩
  · have h3 : 2 * (x ^ ν₀)⁻¹ ≤ (x ^ (0.8 * ν₀))⁻¹ := by
      rw [hsplit, mul_inv, mul_left_comm]
      refine mul_le_of_le_one_right (inv_nonneg.2 (by linarith)) ?_
      rw [← div_eq_mul_inv, div_le_one (by linarith)]
      exact h2
    have h4 : x ^ (-90 : ℝ) ≤ (x ^ ν₀)⁻¹ := hinv ▸ h90 _ (by linarith)
    linarith
  · have h3 : 2 * x ^ (0.8 * ν₀) ≤ x ^ ν₀ := by
      rw [hsplit, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : x ^ (-90 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    linarith
  · have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h3 : x ^ (ν₀ * (-0.40)) ≤ (M : ℝ) ^ (-0.40 : ℝ) := by
      rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_nonpos hM0 hMx (by norm_num)
    have h4 := (h90 (ν₀ * (-0.40)) (by linarith)).trans h3
    linarith
  · have h3 : x ^ (-90 : ℝ) ≤ x ^ (-1 : ℝ) := h90 _ (by norm_num)
    rw [Real.rpow_neg_one] at h3
    have h4 : x⁻¹ ≤ 20⁻¹ := inv_anti₀ (by norm_num) hx
    linarith

/-- The sites of a box of `ℓ^∞` diameter at most `D` number at most `(2D + 1)^3`. -/
lemma card_le_of_supDist_le (Q : Finset (Fin 3 → ℤ)) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ D) : (Q.card : ℝ) ≤ (2 * D + 1) ^ 3 := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity
  set r := ⌊D⌋₊ with hr
  have hsub : Q ⊆ Fintype.piFinset fun i => Finset.Icc (x₀ i - r) (x₀ i + r) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    have h1 : supDist x₀ y ≤ r := Nat.le_floor (h x₀ hx₀ y hy)
    have h2 : (x₀ i - y i).natAbs ≤ r :=
      (Finset.le_sup (f := fun i => (x₀ i - y i).natAbs) (Finset.mem_univ i)).trans h1
    rw [Finset.mem_Icc]
    omega
  have hcard : Q.card ≤ (2 * r + 1) ^ 3 := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Fintype.card_piFinset]
    have h1 : ∀ i : Fin 3, (Finset.Icc (x₀ i - r) (x₀ i + r)).card = 2 * r + 1 := by
      intro i
      rw [Int.card_Icc]
      omega
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : (Q.card : ℝ) ≤ (2 * r + 1) ^ 3 := by exact_mod_cast hcard
  refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  have h4 : (r : ℝ) ≤ D := Nat.floor_le hD
  linarith

/-- The threshold of the previous length used for `Θ`: `Θ ≤ x^{10^{-21}}` gives the bounds needed. -/
lemma theta_facts {x Θ b₀ : ℝ} (hx : 1 ≤ x) (hΘ : 1 ≤ Θ) (hb : (10 : ℝ) ^ 21 ≤ b₀) (h : Θ ^ b₀ ≤ x)
    (h4 : 4 ≤ x ^ (0.00002 : ℝ)) (h125 : 125 ≤ x ^ (0.5 : ℝ)) :
    4 * Θ ≤ x ^ (0.00003 : ℝ) ∧ (2 * (2 * Θ ^ (1.05 : ℝ)) + 1) ^ 3 ≤ x := by
  have hx0 : 0 < x := by linarith
  have hΘx : Θ ≤ x ^ (0.00001 : ℝ) := by
    have h1 : Θ ^ ((10 : ℝ) ^ 21) ≤ x := (Real.rpow_le_rpow_of_exponent_le hΘ hb).trans h
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (z := ((10 : ℝ) ^ 21)⁻¹) (by positivity)
    rw [Real.rpow_rpow_inv (by linarith) (by positivity)] at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  constructor
  · have h1 : x ^ (0.00003 : ℝ) = x ^ (0.00002 : ℝ) * x ^ (0.00001 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    rw [h1]
    exact mul_le_mul h4 hΘx (by linarith) (by linarith)
  · have h1 : 1 ≤ Θ ^ (1.05 : ℝ) := Real.one_le_rpow hΘ (by norm_num)
    have h2 : (2 * (2 * Θ ^ (1.05 : ℝ)) + 1) ^ 3 ≤ 125 * (Θ ^ (1.05 : ℝ)) ^ 3 := by
      have h3 := pow_le_pow_left₀ (by positivity) (show 2 * (2 * Θ ^ (1.05 : ℝ)) + 1 ≤ 5 * Θ ^ (1.05 : ℝ) by linarith) 3
      exact h3.trans_eq (by ring)
    have h4 : (Θ ^ (1.05 : ℝ)) ^ 3 ≤ x ^ (0.5 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by linarith)]
      refine (Real.rpow_le_rpow (by linarith) hΘx (by norm_num)).trans ?_
      rw [← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have h5 : x ^ (0.5 : ℝ) * x ^ (0.5 : ℝ) = x := by
      rw [← Real.rpow_add hx0]
      norm_num
    refine h2.trans (le_of_le_of_eq (mul_le_mul h125 h4 (by positivity) (by positivity)) h5)

/-- The small part: `ε (1 + νβ)² ≤ h_*^{-0.1}` (proof of Lemma 14.7). -/
lemma small_part {x b Bs R K ν₀ : ℝ} (hx : 48 ≤ x) (hBs : 1 ≤ Bs) (hb : 10 ^ 7 * Bs < b) (hK0 : 1 ≤ K)
    (hK : K ≤ x ^ (Bs + 1)) (hR : R = x ^ ν₀ + 1) (hν : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 2) :
    K * (3 * (x ^ b) ^ (-(1 / 4 : ℝ))) *
        (1 + (2 * x + (2 * x) ^ 2 * (x ^ b) ^ (0.01 : ℝ)) * (K * R)) ^ 2 ≤ (x ^ b) ^ (-0.1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hb7 : (10 : ℝ) ^ 7 ≤ b := by nlinarith
  set hs := x ^ b with hhs
  have hs0 : 0 < hs := Real.rpow_pos_of_pos hx0 _
  have hs1 : 1 ≤ hs := Real.one_le_rpow hx1 (by linarith)
  have hsx : ∀ n : ℕ, (n : ℝ) ≤ b * 0.01 → x ^ n ≤ hs ^ (0.01 : ℝ) := by
    intro n hn
    rw [hhs, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hn
  have h3 : x ^ 3 ≤ hs ^ (0.01 : ℝ) := hsx 3 (by push_cast; linarith)
  have h001 : 1 ≤ hs ^ (0.01 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  have hR1 : 1 ≤ R := by
    have := Real.one_le_rpow hx1 hν.le
    linarith
  have hRx : R ≤ 2 * x := by
    have h1 : x ^ ν₀ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  set ν := 2 * x + (2 * x) ^ 2 * hs ^ (0.01 : ℝ) with hνdef
  have hν1' : 1 ≤ ν := by
    have : 0 ≤ (2 * x) ^ 2 * hs ^ (0.01 : ℝ) := by positivity
    linarith
  have hνle : ν ≤ 6 * x ^ 2 * hs ^ (0.01 : ℝ) := by
    have h1 : 2 * x ≤ 2 * x ^ 2 * hs ^ (0.01 : ℝ) := by
      have : x ≤ x ^ 2 * hs ^ (0.01 : ℝ) :=
        (le_self_pow₀ hx1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity) h001)
      linarith
    rw [hνdef]
    nlinarith
  set X := x ^ (Bs + 1) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hx1 (by linarith)
  have hKR : K * R ≤ X * (2 * x) := mul_le_mul hK hRx (by linarith) (by linarith)
  have hKR1 : 1 ≤ K * R := one_le_mul_of_one_le_of_one_le hK0 hR1
  have hνKR : 1 ≤ ν * (K * R) := one_le_mul_of_one_le_of_one_le hν1' hKR1
  have h1 : 1 + ν * (K * R) ≤ 2 * ((6 * x ^ 2 * hs ^ (0.01 : ℝ)) * (X * (2 * x))) := by
    have : ν * (K * R) ≤ (6 * x ^ 2 * hs ^ (0.01 : ℝ)) * (X * (2 * x)) :=
      mul_le_mul hνle hKR (by linarith) (by positivity)
    linarith
  have h2 : K * (3 * hs ^ (-(1 / 4 : ℝ))) * (1 + ν * (K * R)) ^ 2 ≤
      X * (3 * hs ^ (-(1 / 4 : ℝ))) * (2 * ((6 * x ^ 2 * hs ^ (0.01 : ℝ)) * (X * (2 * x)))) ^ 2 := by
    have h3 := pow_le_pow_left₀ (by linarith) h1 2
    exact mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) h3 (by positivity) (by positivity)
  refine h2.trans ?_
  have h4 : X * (3 * hs ^ (-(1 / 4 : ℝ))) * (2 * ((6 * x ^ 2 * hs ^ (0.01 : ℝ)) * (X * (2 * x)))) ^ 2 =
      (1728 * x ^ 6 * X ^ 3) * (hs ^ (-(1 / 4 : ℝ)) * (hs ^ (0.01 : ℝ)) ^ 2) := by ring
  have h5 : hs ^ (-(1 / 4 : ℝ)) * (hs ^ (0.01 : ℝ)) ^ 2 = hs ^ (-0.1 : ℝ) * hs ^ (-0.13 : ℝ) := by
    rw [← Real.rpow_mul_natCast hs0.le, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
    norm_num
  have h6 : 1728 * x ^ 6 * X ^ 3 ≤ hs ^ (0.13 : ℝ) := by
    have h7 : (1728 : ℝ) ≤ x ^ 2 := by nlinarith
    have h8 : 1728 * x ^ 6 * X ^ 3 ≤ x ^ 8 * X ^ 3 := by
      have : x ^ 8 = x ^ 2 * x ^ 6 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 (by positivity)) (by positivity)
    refine h8.trans ?_
    rw [hX, hhs, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_natCast, ← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    push_cast
    nlinarith
  rw [h4, h5]
  have h9 : hs ^ (0.13 : ℝ) * hs ^ (-0.13 : ℝ) = 1 := by
    rw [← Real.rpow_add hs0]
    norm_num
  calc 1728 * x ^ 6 * X ^ 3 * (hs ^ (-0.1 : ℝ) * hs ^ (-0.13 : ℝ))
      ≤ hs ^ (0.13 : ℝ) * (hs ^ (-0.1 : ℝ) * hs ^ (-0.13 : ℝ)) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = hs ^ (-0.1 : ℝ) * (hs ^ (0.13 : ℝ) * hs ^ (-0.13 : ℝ)) := by ring
    _ = hs ^ (-0.1 : ℝ) := by rw [h9, mul_one]

/-- The number of minors times the tail of one minor (proof of Lemma 14.7). -/
lemma minor_sum {x b Bs Θ : ℝ} {a : ℕ} (hx : 1 ≤ x) (hx0' : 0 < x) (hBs : 1 ≤ Bs) (hb : 10 ^ 7 * Bs < b)
    (ha : 10 ^ 5 * Θ / Real.log (x ^ b) ≤ a) (hlog : 0 < Real.log (x ^ b)) :
    (x ^ (Bs + 1)) ^ (2 * a) * ((x ^ 2) ^ (2 * a) / √((((x ^ b) ^ (0.01 : ℝ)) / x ^ (Bs + 1)) ^ a)) ≤
      Real.exp (-(300 * Θ)) := by
  have hx0 : 0 < x := hx0'
  have hsq : √((((x ^ b) ^ (0.01 : ℝ)) / x ^ (Bs + 1)) ^ a) = x ^ ((b * 0.01 - (Bs + 1)) * a * (1 / 2)) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_sub hx0, ← Real.rpow_mul_natCast hx0.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx0.le]
  have h1 : (x ^ (Bs + 1)) ^ (2 * a) = x ^ ((Bs + 1) * (2 * a : ℕ)) := (Real.rpow_mul_natCast hx0.le _ _).symm
  have h2 : (x ^ 2) ^ (2 * a) = x ^ ((4 * a : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ← pow_mul]
    ring_nf
  rw [hsq, h1, h2, ← Real.rpow_sub hx0, ← Real.rpow_add hx0]
  have h3 : x ^ ((Bs + 1) * (2 * a : ℕ) + (((4 * a : ℕ) : ℝ) - (b * 0.01 - (Bs + 1)) * a * (1 / 2))) ≤
      x ^ (b * (-(0.003 * a))) := by
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    have h4 : (Bs + 1) * 2 + 4 + (Bs + 1) / 2 ≤ b * 0.002 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) a)
    push_cast
    linear_combination h5
  refine h3.trans ?_
  have h6 : x ^ (b * (-(0.003 * a))) = Real.exp (Real.log (x ^ b) * (-(0.003 * a))) := by
    rw [Real.rpow_mul hx0.le, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 _)]
  rw [h6, Real.exp_le_exp]
  have h7 := (div_le_iff₀ hlog).1 ha
  nlinarith

end QD.M9Imaginary
