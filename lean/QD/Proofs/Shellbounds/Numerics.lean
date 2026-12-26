module

public import QD.Lib.LengthLarge
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Proposition 19.4: the numerical inequalities of the last paragraph of the proof

Proposition 19.4 ("the remaining numerical inequalities hold for `M ≥ M₀`"). With `n = ⌈L^{800}⌉`, the cut bound
`b_n ≤ B_c = C_D'(1 + √log n)`, the cut error `e₂` of Proposition 15.1 at `R = n/4`, `η = L^{-12}`, the mesh spacing
`δ = L^{-30}`, the
number `κ L^{1/1000}` of orbitals of `𝖢⁺` (`M ≤ L^{1/1000}`), the comparison errors `ε` and `ε₀`, the inequalities needed for
(i)–(iii) with `K = L^{1/50}` hold for all large `L`.
-/

@[expose] public section

open Filter Topology

namespace QD.Shellbounds

/-- The side `n = ⌈L^{800}⌉` of the coupled cube. -/
noncomputable def nOf (L : ℝ) : ℕ := ⌈L ^ (800 : ℝ)⌉₊

/-- The bound `C_D'(1 + √log n)` for the cut bound `b_n`. -/
noncomputable def bcOf (CDa L : ℝ) : ℝ := CDa * (1 + √(Real.log (nOf L)))

/-- The cut error of Proposition 15.1 at `R = n/4`, `η = L^{-12}`, `‖ψ‖ = 1`, with `b_n` replaced by
`B_c`. -/
noncomputable def e2Of (Ccut ccut CDa L : ℝ) : ℝ :=
  Ccut * (nOf L : ℝ) ^ 4 * bcOf CDa L * (L ^ (-12 : ℝ)) ^ (-2 : ℤ) *
    Real.exp (-(ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) / bcOf CDa L))

/-- The boundary error `ε` of (ii)–(iii). -/
noncomputable def epsOf (κ CB L : ℝ) : ℝ :=
  κ * L ^ (1 / 1000 : ℝ) * (2 * (|CB| * L ^ (-(1 / 4 : ℝ))) + L ^ (-30 : ℝ) * ((L ^ (-12 : ℝ))⁻¹ * (L ^ (-12 : ℝ))⁻¹))

/-- The comparison error `ε₀` at the mesh energies. -/
noncomputable def eps0Of (κ Cl Ccut ccut CDa L : ℝ) : ℝ :=
  |Cl| * L ^ (-(1 / 4 : ℝ)) + κ * L ^ (1 / 1000 : ℝ) * e2Of Ccut ccut CDa L

/-- **The numerical inequalities** at the length `L`. -/
structure NumFacts (κ CDa Ccut ccut Cl CB ν₅ : ℝ) (l : ℕ) (L : ℝ) : Prop where
  two_le : 2 ≤ L
  k1 : κ * L ^ (1 / 1000 : ℝ) * bcOf CDa L ≤ L ^ (1 / 50 : ℝ)
  k2 : (L ^ (1 / 50 : ℝ))⁻¹ ≤ L ^ (-ν₅) / 2
  k3 : 0 < (L ^ (1 / 100 : ℝ))⁻¹ - L ^ (-30 : ℝ) ∧ ((L ^ (1 / 100 : ℝ))⁻¹ - L ^ (-30 : ℝ))⁻¹ ≤ L ^ (1 / 50 : ℝ)
  k4 : L ^ (1 / 100 : ℝ) + 1 + epsOf κ CB L ≤ L ^ (1 / 50 : ℝ)
  k5 : eps0Of κ Cl Ccut ccut CDa L ≤ 1
  k6 : (L ^ (1 / 50 : ℝ))⁻¹ ≤ L ^ (-(1 / 100 : ℝ)) - (L ^ (1 / 100 : ℝ)) ^ 2 * eps0Of κ Cl Ccut ccut CDa L -
    (L ^ (1 / 100 : ℝ)) ^ 2 * epsOf κ CB L
  side : 4 * (l + 2) + 8 ≤ nOf L
  eta : (nOf L : ℝ) ^ (-2 : ℝ) ≤ L ^ (-12 : ℝ) ∧ L ^ (-12 : ℝ) ≤ L ^ (-10 : ℝ)
  le_n : L ≤ nOf L

/-- `A L^{-a} ≤ L^{-b}/k` once `kA ≤ L^{a-b}`. -/
lemma mul_rpow_neg_le {L A a b k : ℝ} (hL : 0 < L) (hk : 0 < k) (h : k * A ≤ L ^ (a - b)) :
    A * L ^ (-a) ≤ L ^ (-b) / k := by
  have h1 : L ^ (-a) = L ^ (-b) * (L ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg hL.le, ← Real.rpow_add hL]
    ring_nf
  have h2 : 0 < L ^ (a - b) := Real.rpow_pos_of_pos hL _
  rw [h1, le_div_iff₀ hk]
  have h3 : 0 < L ^ (-b) := Real.rpow_pos_of_pos hL _
  calc A * (L ^ (-b) * (L ^ (a - b))⁻¹) * k = (k * A) * (L ^ (a - b))⁻¹ * L ^ (-b) := by ring
    _ ≤ L ^ (a - b) * (L ^ (a - b))⁻¹ * L ^ (-b) := by gcongr
    _ = L ^ (-b) := by rw [mul_inv_cancel₀ h2.ne', one_mul]

lemma rpow_inv_eq {L a : ℝ} (hL : 0 < L) : (L ^ a)⁻¹ = L ^ (-a) := (Real.rpow_neg hL.le a).symm

lemma ev_const_le (A : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, A ≤ L ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop A

lemma ev_exp_small {c : ℝ} (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L ^ (3226 : ℝ) * Real.exp (-c * L ^ (787 : ℝ)) < ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3226 / 787) c hc).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 787 by norm_num))
  filter_upwards [(tendsto_order.1 h).2 ε hε, eventually_ge_atTop 0] with L hL hL0
  simp only [Function.comp] at hL
  rwa [← Real.rpow_mul hL0, show (787 : ℝ) * (3226 / 787) = 3226 by norm_num] at hL

section Pieces

variable {L : ℝ}

lemma radd' (hL : 0 < L) (a b : ℝ) : L ^ (a + b) = L ^ a * L ^ b := Real.rpow_add hL a b

lemma n_bounds (hL : 1 ≤ L) : L ^ (800 : ℝ) ≤ nOf L ∧ (nOf L : ℝ) ≤ 2 * L ^ (800 : ℝ) ∧ L ≤ L ^ (800 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hn2 : (nOf L : ℝ) < L ^ (800 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hL0 _).le
  have hL800 : 1 ≤ L ^ (800 : ℝ) := Real.one_le_rpow hL (by norm_num)
  refine ⟨Nat.le_ceil _, by linarith, ?_⟩
  simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 : ℝ) ≤ 800 by norm_num)

lemma bc_bounds {CDa : ℝ} (hL2 : 2 ≤ L) (hlog : 801 * Real.log L ≤ L ^ (1 / 1000 : ℝ)) (hCDa : 1 ≤ CDa) :
    CDa ≤ bcOf CDa L ∧ bcOf CDa L ≤ 2 * CDa * L ^ (1 / 2000 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hn1, hn2, -⟩ := n_bounds hL1
  have hL800 : 1 ≤ L ^ (800 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hlogn : Real.log (nOf L) ≤ L ^ (1 / 1000 : ℝ) := by
    have h1 : Real.log (nOf L) ≤ Real.log (2 * L ^ (800 : ℝ)) := Real.log_le_log (by linarith) hn2
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0] at h1
    have h2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
    linarith
  have hsq : √(Real.log (nOf L)) ≤ L ^ (1 / 2000 : ℝ) := by
    calc √(Real.log (nOf L)) ≤ √(L ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hlogn
      _ = L ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        norm_num
  have hL2000 : 1 ≤ L ^ (1 / 2000 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have h0 := Real.sqrt_nonneg (Real.log (nOf L))
  unfold bcOf
  constructor <;> nlinarith

lemma e2_le {Ccut ccut CDa : ℝ} (hL2 : 2 ≤ L) (hCcut : 0 < Ccut) (hccut : 0 < ccut) (hB1 : 1 ≤ bcOf CDa L)
    (hBL : bcOf CDa L ≤ L) (hexp : L ^ (3226 : ℝ) * Real.exp (-(ccut / 4) * L ^ (787 : ℝ)) < 1 / (16 * Ccut + 1)) :
    0 ≤ e2Of Ccut ccut CDa L ∧ e2Of Ccut ccut CDa L ≤ L ^ (-(1 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have rp : ∀ a : ℝ, 0 < L ^ a := fun a => Real.rpow_pos_of_pos hL0 a
  obtain ⟨hn1, hn2, -⟩ := n_bounds hL1
  set n := nOf L
  set B := bcOf CDa L
  have hB0 : 0 < B := by linarith
  have hx : ccut / 4 * L ^ (787 : ℝ) ≤ ccut * ((n : ℝ) / 4) * L ^ (-12 : ℝ) / B := by
    rw [le_div_iff₀ hB0]
    have h1 : L ^ (788 : ℝ) = L ^ (787 : ℝ) * L := by
      rw [show (788 : ℝ) = 787 + 1 by norm_num, radd' hL0, Real.rpow_one]
    have h2 : L ^ (788 : ℝ) = L ^ (800 : ℝ) * L ^ (-12 : ℝ) := by rw [← radd' hL0]; norm_num
    have h3 : L ^ (787 : ℝ) * B ≤ L ^ (788 : ℝ) := by rw [h1]; exact mul_le_mul_of_nonneg_left hBL (rp _).le
    have h4 : L ^ (788 : ℝ) ≤ n * L ^ (-12 : ℝ) := by rw [h2]; exact mul_le_mul_of_nonneg_right hn1 (rp _).le
    have h5 : 0 ≤ ccut / 4 := by positivity
    calc ccut / 4 * L ^ (787 : ℝ) * B = ccut / 4 * (L ^ (787 : ℝ) * B) := by ring
      _ ≤ ccut / 4 * (n * L ^ (-12 : ℝ)) := mul_le_mul_of_nonneg_left (h3.trans h4) h5
      _ = ccut * ((n : ℝ) / 4) * L ^ (-12 : ℝ) := by ring
  have hexp' : Real.exp (-(ccut * ((n : ℝ) / 4) * L ^ (-12 : ℝ) / B)) ≤ Real.exp (-(ccut / 4) * L ^ (787 : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  have hη : (L ^ (-12 : ℝ)) ^ (-2 : ℤ) = L ^ (24 : ℝ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hn4 : (n : ℝ) ^ 4 ≤ 16 * L ^ (3200 : ℝ) := by
    have h2 : (L ^ (800 : ℝ)) ^ 4 = L ^ (3200 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
    calc (n : ℝ) ^ 4 ≤ (2 * L ^ (800 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn2 4
      _ = 16 * L ^ (3200 : ℝ) := by rw [mul_pow, h2]; norm_num
  have hpow : L ^ (3200 : ℝ) * L * L ^ (24 : ℝ) = L ^ (3226 : ℝ) * L ^ (-(1 : ℝ)) := by
    have e1 : L ^ (3225 : ℝ) = L ^ (3200 : ℝ) * L * L ^ (24 : ℝ) := by
      rw [show (3225 : ℝ) = 3200 + 1 + 24 by norm_num, radd' hL0, radd' hL0, Real.rpow_one]
    have e2 : L ^ (3225 : ℝ) = L ^ (3226 : ℝ) * L ^ (-(1 : ℝ)) := by rw [← radd' hL0]; norm_num
    exact e1.symm.trans e2
  have hE0 := Real.exp_pos (-(ccut * ((n : ℝ) / 4) * L ^ (-12 : ℝ) / B))
  unfold e2Of
  rw [hη]
  refine ⟨by have := rp 24; positivity, ?_⟩
  have h0 : 0 ≤ L ^ (3226 : ℝ) * Real.exp (-(ccut / 4) * L ^ (787 : ℝ)) := by positivity
  have h1 : 16 * Ccut * (L ^ (3226 : ℝ) * Real.exp (-(ccut / 4) * L ^ (787 : ℝ))) ≤ 1 := by
    have h2 : 16 * Ccut * (1 / (16 * Ccut + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have h3 : 0 ≤ 16 * Ccut := by positivity
    exact (mul_le_mul_of_nonneg_left hexp.le h3).trans h2
  calc Ccut * (n : ℝ) ^ 4 * B * L ^ (24 : ℝ) * Real.exp (-(ccut * ((n : ℝ) / 4) * L ^ (-12 : ℝ) / B))
      ≤ Ccut * (16 * L ^ (3200 : ℝ)) * L * L ^ (24 : ℝ) * Real.exp (-(ccut / 4) * L ^ (787 : ℝ)) := by
        have := rp 24
        gcongr
    _ = (16 * Ccut) * (L ^ (3226 : ℝ) * Real.exp (-(ccut / 4) * L ^ (787 : ℝ))) * L ^ (-(1 : ℝ)) := by
        rw [show Ccut * (16 * L ^ (3200 : ℝ)) * L * L ^ (24 : ℝ) = 16 * Ccut * (L ^ (3200 : ℝ) * L * L ^ (24 : ℝ))
          by ring, hpow]
        ring
    _ ≤ 1 * L ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right h1 (rp _).le
    _ = L ^ (-(1 : ℝ)) := one_mul _

lemma small_le {E A : ℝ} (hL1 : 1 ≤ L) (hE : E ≤ A * L ^ (-(1 / 4 - 1 / 1000 : ℝ)))
    (hA : 8 * A ≤ L ^ (1 / 4 - 1 / 1000 - 1 / 50 - 1 / 100 : ℝ)) :
    L ^ (1 / 50 : ℝ) * E ≤ L ^ (-(1 / 100 : ℝ)) / 8 := by
  have hL0 : 0 < L := by linarith
  have h5 := mul_rpow_neg_le (A := A) (a := 1 / 4 - 1 / 1000 - 1 / 50) (b := 1 / 100) hL0
    (show (0 : ℝ) < 8 by norm_num) (by convert hA using 2)
  have h6 : L ^ (1 / 50 : ℝ) * L ^ (-(1 / 4 - 1 / 1000 : ℝ)) = L ^ (-(1 / 4 - 1 / 1000 - 1 / 50 : ℝ)) := by
    rw [← radd' hL0]; ring_nf
  calc L ^ (1 / 50 : ℝ) * E ≤ L ^ (1 / 50 : ℝ) * (A * L ^ (-(1 / 4 - 1 / 1000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hE (Real.rpow_pos_of_pos hL0 _).le
    _ = A * L ^ (-(1 / 4 - 1 / 1000 - 1 / 50 : ℝ)) := by rw [← h6]; ring
    _ ≤ _ := h5

lemma eps_le {κ CB : ℝ} (hL1 : 1 ≤ L) (hκ : 0 ≤ κ) :
    epsOf κ CB L ≤ (κ * (2 * |CB| + 1)) * L ^ (-(1 / 4 - 1 / 1000 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (-30 : ℝ) * ((L ^ (-12 : ℝ))⁻¹ * (L ^ (-12 : ℝ))⁻¹) ≤ L ^ (-(1 / 4 : ℝ)) := by
    rw [rpow_inv_eq hL0, ← radd' hL0, ← radd' hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h3 : L ^ (-(1 / 4 - 1 / 1000 : ℝ)) = L ^ (1 / 1000 : ℝ) * L ^ (-(1 / 4 : ℝ)) := by
    rw [← radd' hL0]; ring_nf
  have h4 : 2 * (|CB| * L ^ (-(1 / 4 : ℝ))) + L ^ (-30 : ℝ) * ((L ^ (-12 : ℝ))⁻¹ * (L ^ (-12 : ℝ))⁻¹) ≤
      (2 * |CB| + 1) * L ^ (-(1 / 4 : ℝ)) := by linarith
  have h5 : 0 ≤ κ * L ^ (1 / 1000 : ℝ) := mul_nonneg hκ (Real.rpow_pos_of_pos hL0 _).le
  unfold epsOf
  rw [h3]
  calc κ * L ^ (1 / 1000 : ℝ) * (2 * (|CB| * L ^ (-(1 / 4 : ℝ))) +
        L ^ (-30 : ℝ) * ((L ^ (-12 : ℝ))⁻¹ * (L ^ (-12 : ℝ))⁻¹))
      ≤ κ * L ^ (1 / 1000 : ℝ) * ((2 * |CB| + 1) * L ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left h4 h5
    _ = _ := by ring

lemma eps0_le {κ Cl Ccut ccut CDa : ℝ} (hL1 : 1 ≤ L) (hκ : 0 ≤ κ) (he2 : e2Of Ccut ccut CDa L ≤ L ^ (-(1 : ℝ))) :
    eps0Of κ Cl Ccut ccut CDa L ≤ (|Cl| + κ) * L ^ (-(1 / 4 - 1 / 1000 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (1 / 1000 : ℝ) * e2Of Ccut ccut CDa L ≤ L ^ (-(1 / 4 - 1 / 1000 : ℝ)) := by
    calc L ^ (1 / 1000 : ℝ) * e2Of Ccut ccut CDa L ≤ L ^ (1 / 1000 : ℝ) * L ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_left he2 (Real.rpow_pos_of_pos hL0 _).le
      _ = L ^ (1 / 1000 - 1 : ℝ) := by rw [← radd' hL0]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h3 : L ^ (-(1 / 4 : ℝ)) ≤ L ^ (-(1 / 4 - 1 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h4 := abs_nonneg Cl
  have h5 : κ * (L ^ (1 / 1000 : ℝ) * e2Of Ccut ccut CDa L) ≤ κ * L ^ (-(1 / 4 - 1 / 1000 : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 hκ
  have h6 : |Cl| * L ^ (-(1 / 4 : ℝ)) ≤ |Cl| * L ^ (-(1 / 4 - 1 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left h3 h4
  unfold eps0Of
  linarith

end Pieces

/-- **The numerical inequalities hold for all large `L`.** -/
theorem eventually_numFacts {κ CDa Ccut ccut Cl CB ν₅ : ℝ} (l : ℕ) (hκ : 0 ≤ κ) (hCDa : 1 ≤ CDa) (hCcut : 0 < Ccut)
    (hccut : 0 < ccut) (hν₀ : 0 < ν₅) (hν₁ : ν₅ ≤ 1 / 100) :
    ∀ᶠ L : ℝ in atTop, NumFacts κ CDa Ccut ccut Cl CB ν₅ l L := by
  filter_upwards [eventually_ge_atTop 2, QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 801
      (show (0 : ℝ) < 1 / 1000 by norm_num),
    ev_exp_small (show 0 < ccut / 4 by positivity) (1 / (16 * Ccut + 1)) (by positivity),
    ev_const_le 4 (show (0 : ℝ) < 1 / 100 by norm_num), ev_const_le 2 (show (0 : ℝ) < 30 - 1 / 100 by norm_num),
    ev_const_le (2 * κ * CDa) (show (0 : ℝ) < 37 / 2000 by norm_num),
    ev_const_le (2 * CDa) (show (0 : ℝ) < 1 - 1 / 2000 by norm_num),
    ev_const_le (8 * (κ * (2 * |CB| + 1))) (show (0 : ℝ) < 1 / 4 - 1 / 1000 - 1 / 50 - 1 / 100 by norm_num),
    ev_const_le (8 * (|Cl| + κ)) (show (0 : ℝ) < 1 / 4 - 1 / 1000 - 1 / 50 - 1 / 100 by norm_num),
    ev_const_le (4 * (l + 2) + 8) (show (0 : ℝ) < 800 by norm_num)]
    with L hL2 hlog hexp h100 h30 hk1 hBL hε hε₀ hside
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have rp : ∀ a : ℝ, 0 < L ^ a := fun a => Real.rpow_pos_of_pos hL0 a
  obtain ⟨hn1, -, hLn⟩ := n_bounds hL1
  obtain ⟨hBc0, hBc⟩ := bc_bounds hL2 hlog hCDa
  have hBL' : bcOf CDa L ≤ L := by
    have h1 : 2 * CDa * L ^ (1 / 2000 : ℝ) ≤ L ^ (1 - 1 / 2000 : ℝ) * L ^ (1 / 2000 : ℝ) :=
      mul_le_mul_of_nonneg_right hBL (rp _).le
    rw [← radd' hL0] at h1
    norm_num at h1
    linarith
  obtain ⟨-, he2⟩ := e2_le (Ccut := Ccut) hL2 hCcut hccut (by linarith) hBL' hexp
  have hq : (L ^ (1 / 100 : ℝ)) ^ 2 = L ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hinv100 : L ^ (-(1 / 100 : ℝ)) ≤ 1 / 4 := by
    rw [← rpow_inv_eq hL0, inv_eq_one_div, div_le_div_iff₀ (rp _) (by norm_num)]
    linarith
  have hθ : (L ^ (1 / 50 : ℝ))⁻¹ ≤ L ^ (-(1 / 100 : ℝ)) / 4 := by
    rw [rpow_inv_eq hL0, show (-(1 / 50 : ℝ)) = -(1 / 100) + -(1 / 100) by norm_num, radd' hL0]
    have := rp (-(1 / 100 : ℝ))
    nlinarith
  have hε' := small_le hL1 (eps_le (CB := CB) hL1 hκ) hε
  have hε0' := small_le hL1 (eps0_le (Cl := Cl) hL1 hκ he2) hε₀
  have h100' : L ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have h50' : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hle : ∀ x : ℝ, L ^ (1 / 50 : ℝ) * x ≤ L ^ (-(1 / 100 : ℝ)) / 8 → x ≤ 1 / 8 := fun x hx => by
    by_cases h : 0 ≤ x
    · nlinarith
    · linarith
  have h50 : L ^ (1 / 50 : ℝ) = L ^ (1 / 100 : ℝ) * L ^ (1 / 100 : ℝ) := by rw [← hq, sq]
  refine ⟨hL2, ?_, ?_, ?_, ?_, (hle _ hε0').trans (by norm_num), ?_, ?_, ?_, hLn.trans hn1⟩
  · calc κ * L ^ (1 / 1000 : ℝ) * bcOf CDa L ≤ κ * L ^ (1 / 1000 : ℝ) * (2 * CDa * L ^ (1 / 2000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hBc (mul_nonneg hκ (rp _).le)
      _ = (2 * κ * CDa) * (L ^ (1 / 1000 : ℝ) * L ^ (1 / 2000 : ℝ)) := by ring
      _ ≤ L ^ (37 / 2000 : ℝ) * (L ^ (1 / 1000 : ℝ) * L ^ (1 / 2000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (mul_nonneg (rp _).le (rp _).le)
      _ = L ^ (1 / 50 : ℝ) := by rw [← radd' hL0, ← radd' hL0]; norm_num
  · rw [rpow_inv_eq hL0, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h1 : L ^ (-(1 / 50 : ℝ)) * L ^ (1 / 100 : ℝ) ≤ L ^ (-ν₅) := by
      rw [← radd' hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have := rp (-(1 / 50 : ℝ))
    nlinarith
  · have h1 : L ^ (-30 : ℝ) ≤ L ^ (-(1 / 100 : ℝ)) / 2 := by
      have := mul_rpow_neg_le (A := 1) (a := 30) (b := 1 / 100) hL0 (show (0 : ℝ) < 2 by norm_num)
        (by rw [mul_one]; exact h30)
      rwa [one_mul] at this
    rw [rpow_inv_eq hL0]
    have h2 : 0 < L ^ (-(1 / 100 : ℝ)) - L ^ (-30 : ℝ) := by
      have := rp (-(1 / 100 : ℝ))
      linarith
    refine ⟨h2, ?_⟩
    rw [inv_le_comm₀ h2 (rp _)]
    linarith
  · have h1 : L ^ (1 / 100 : ℝ) + 2 ≤ L ^ (1 / 50 : ℝ) := by
      rw [h50]
      nlinarith
    linarith [hle _ hε']
  · rw [hq]
    have := rp (-(1 / 100 : ℝ))
    linarith
  · have h1 : (4 * ((l : ℝ) + 2) + 8 : ℝ) ≤ nOf L := hside.trans hn1
    exact_mod_cast h1
  · refine ⟨?_, Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)⟩
    have h1 : (nOf L : ℝ) ^ (-2 : ℝ) ≤ (L ^ (800 : ℝ)) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (rp _).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (rp _) _) (Real.rpow_le_rpow (rp _).le hn1 (by norm_num))
    rw [← Real.rpow_mul hL0.le] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))

end QD.Shellbounds
