module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 18.2, piece (a): the bound on the `ε` of `meshOk_of_inputs`

Source: ("… `≤ C J^{-ν₂/5} L^{ν₀}`"). The observation `MeshOk` of `meshOk_of_inputs` holds with
`ε = ε₀((c' + (e + β + 2δ)) + J^{-10^{-10}}) + r⁻²·F K(2η⁻¹ + K) + ‖κ‖(2e + β + δ)`; `goodSet` asks it with `J^{-ν₂/10}/2`.
`eps_first_le` bounds the first term for `ε₀ = C J^{-ν₂/5}`, `c' = 3L^{ν₀} ≤ 3J^{ν₂/20}` and `30C ≤ J^{ν₂/20}`; `meshEps_le`
adds the three terms.
-/

@[expose] public section

namespace QD.Rowslattice

/-- **The leading term of the mesh error**: `C J^{-ν₂/5}(c' + s) ≤ J^{-ν₂/10}/6` for `c' ≤ 3J^{ν₂/20}`, `s ≤ 2`,
`30C ≤ J^{ν₂/20}`. -/
lemma eps_first_le {C J ν₂ c' s : ℝ} (hC : 0 ≤ C) (hJ : 1 ≤ J) (hν₂ : 0 < ν₂) (hc'0 : 0 ≤ c')
    (hc' : c' ≤ 3 * J ^ (ν₂ / 20)) (hs : s ≤ 2) (hbig : 30 * C ≤ J ^ (ν₂ / 20)) :
    C * J ^ (-(ν₂ / 5)) * (c' + s) ≤ J ^ (-(ν₂ / 10)) / 6 := by
  have hJ0 : 0 < J := by linarith
  set X := J ^ (ν₂ / 20) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hJ (by positivity)
  have hX0 : 0 < X := by linarith
  have e4 : J ^ (-(ν₂ / 5)) = (X ^ 4)⁻¹ := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, ← Real.rpow_neg hJ0.le]
    norm_num
    ring_nf
  have e2 : J ^ (-(ν₂ / 10)) = (X ^ 2)⁻¹ := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, ← Real.rpow_neg hJ0.le]
    norm_num
    ring_nf
  rw [e4, e2]
  have hcs : c' + s ≤ 5 * X := by linarith
  have h1 : C * (c' + s) ≤ X ^ 2 / 6 := by
    calc C * (c' + s) ≤ C * (5 * X) := mul_le_mul_of_nonneg_left hcs hC
      _ ≤ X ^ 2 / 6 := by nlinarith
  have hX4 : 0 < X ^ 4 := by positivity
  rw [mul_comm C, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hX4]
  calc C * (c' + s) ≤ X ^ 2 / 6 := h1
    _ = (X ^ 2)⁻¹ / 6 * X ^ 4 := by field_simp

end QD.Rowslattice
