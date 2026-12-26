module

public import QD.Defs.M12.Coefficients
public import QD.Defs.Model.Semicircle
public import QD.Defs.M1.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proposition 18.2, piece (b): the diffusion matrix `(2v/ρ) a` moves little with its data

proof of Proposition 18.2 (Step 3: "`𝒟(E) - 𝒟(E')` by (17.7) and the first line of (17.6)"). The matrix
`diffusionMatrixOf v ρ a = (2v/ρ) a` is Lipschitz in `(v, ρ, a)` where `ρ` stays above a positive bound:
`‖(2v/ρ)a - (2v'/ρ')a'‖ ≤ (2K_v/ρ_lo)‖a - a'‖ + 2K_a(|v - v'|/ρ_lo + K_v|ρ - ρ'|/ρ_lo²)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Rowslattice

lemma matOpNorm_eq_norm_real (A : Matrix (Fin 3) (Fin 3) ℝ) : matOpNorm A = ‖A‖ :=
  (Matrix.cstar_norm_def A).symm

/-- `|v/ρ - v'/ρ'| ≤ |v - v'|/ρ_lo + K_v |ρ - ρ'|/ρ_lo²`. -/
lemma abs_div_sub_div_le {v v' ρ ρ' ρlo Kv : ℝ} (hlo : 0 < ρlo) (hρ : ρlo ≤ ρ) (hρ' : ρlo ≤ ρ') (hv : |v| ≤ Kv) :
    |v / ρ - v' / ρ'| ≤ |v - v'| / ρlo + Kv * |ρ - ρ'| / ρlo ^ 2 := by
  have h0 : 0 < ρ := hlo.trans_le hρ
  have h0' : 0 < ρ' := hlo.trans_le hρ'
  have e : v / ρ - v' / ρ' = (v - v') / ρ' + v * (ρ' - ρ) / (ρ * ρ') := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos h0']
    exact div_le_div_of_nonneg_left (abs_nonneg _) hlo hρ'
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos h0 h0'), abs_sub_comm ρ' ρ]
    have hsq : ρlo ^ 2 ≤ ρ * ρ' := by nlinarith
    calc |v| * |ρ - ρ'| / (ρ * ρ') ≤ Kv * |ρ - ρ'| / (ρ * ρ') :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) (mul_pos h0 h0').le
      _ ≤ Kv * |ρ - ρ'| / ρlo ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg ((abs_nonneg _).trans hv) (abs_nonneg _)) (by positivity) hsq

/-- **`(2v/ρ) a` is Lipschitz in its data** where `ρ ≥ ρ_lo > 0`. -/
lemma matOpNorm_diffusionMatrixOf_sub_le {v v' ρ ρ' ρlo Kv Ka : ℝ} {a a' : Matrix (Fin 3) (Fin 3) ℝ} (hlo : 0 < ρlo)
    (hρ : ρlo ≤ ρ) (hρ' : ρlo ≤ ρ') (hv : |v| ≤ Kv) (ha' : matOpNorm a' ≤ Ka) :
    matOpNorm (diffusionMatrixOf v ρ a - diffusionMatrixOf v' ρ' a') ≤
      2 * Kv / ρlo * matOpNorm (a - a') + 2 * Ka * (|v - v'| / ρlo + Kv * |ρ - ρ'| / ρlo ^ 2) := by
  have h0 : 0 < ρ := hlo.trans_le hρ
  have hKv : 0 ≤ Kv := (abs_nonneg _).trans hv
  have hKa : 0 ≤ Ka := (norm_nonneg _).trans ((matOpNorm_eq_norm_real a').symm.le.trans ha')
  have e : diffusionMatrixOf v ρ a - diffusionMatrixOf v' ρ' a' =
      (2 * v / ρ) • (a - a') + (2 * (v / ρ - v' / ρ')) • a' := by
    simp only [diffusionMatrixOf, smul_sub]
    rw [mul_sub, sub_smul]
    simp only [mul_div_assoc]
    abel
  rw [matOpNorm_eq_norm_real, matOpNorm_eq_norm_real] at *
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos h0, abs_two, mul_div_assoc]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (div_le_div_of_nonneg_right hv h0.le).trans (div_le_div_of_nonneg_left hKv hlo hρ)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have k := abs_div_sub_div_le (v' := v') hlo hρ hρ' hv
    have k2 : 0 ≤ |v / ρ - v' / ρ'| := abs_nonneg _
    calc 2 * |v / ρ - v' / ρ'| * ‖a'‖ ≤ 2 * (|v - v'| / ρlo + Kv * |ρ - ρ'| / ρlo ^ 2) * Ka := by gcongr
      _ = 2 * Ka * (|v - v'| / ρlo + Kv * |ρ - ρ'| / ρlo ^ 2) := by ring

/-- `v_*(E) = √(4 - E²)/2`. -/
lemma vStarReal_eq (E : ℝ) : vStarReal E = √(4 - E ^ 2) / 2 := by
  simp [vStarReal, mscBoundary]
  ring

lemma abs_vStarReal_le_one (E : ℝ) : |vStarReal E| ≤ 1 := by
  rw [vStarReal_eq, abs_div, abs_two, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : √(4 - E ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    nlinarith [sq_nonneg E]
  linarith

/-- **`v_*` is Lipschitz where `4 - E² ≥ m > 0`**: `|v_*(E) - v_*(E')| ≤ |E - E'|/√m` for `|E|, |E'| ≤ 2`. -/
lemma abs_vStarReal_sub_le {m E E' : ℝ} (hm : 0 < m) (hE : m ≤ 4 - E ^ 2) (hE' : m ≤ 4 - E' ^ 2) :
    |vStarReal E - vStarReal E'| ≤ |E - E'| / √m := by
  rw [vStarReal_eq, vStarReal_eq]
  set x := 4 - E ^ 2
  set y := 4 - E' ^ 2
  have hx : 0 ≤ x := hm.le.trans hE
  have hy : 0 ≤ y := hm.le.trans hE'
  have sm : 0 < √m := Real.sqrt_pos.2 hm
  have sx : √m ≤ √x := Real.sqrt_le_sqrt hE
  have sy : √m ≤ √y := Real.sqrt_le_sqrt hE'
  have hsum : 0 < √x + √y := by linarith
  have e : √x - √y = (x - y) / (√x + √y) := by
    field_simp
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hxy : x - y = (E' - E) * (E' + E) := by simp only [x, y]; ring
  have a1 : |E| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have a2 : |E'| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hE2 : |E' + E| ≤ 4 := (abs_add_le _ _).trans (by linarith)
  have e2 : √x / 2 - √y / 2 = (E' - E) * (E' + E) / (2 * (√x + √y)) := by
    rw [← hxy, ← sub_div, e]
    field_simp
  rw [e2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (√x + √y)), abs_sub_comm E' E,
    div_le_div_iff₀ (by positivity) sm]
  have h4 : |E - E'| * |E' + E| * √m ≤ |E - E'| * 4 * √m := by gcongr
  have h5 : |E - E'| * 4 * √m ≤ |E - E'| * (2 * (√x + √y)) := by
    have : 4 * √m ≤ 2 * (√x + √y) := by linarith
    nlinarith [abs_nonneg (E - E')]
  linarith

end QD.Rowslattice
