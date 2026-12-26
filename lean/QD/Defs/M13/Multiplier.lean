module

public import QD.Defs.Model.Lattice
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Multiplication by a function of the site

Paper: §18 ("For a smooth test `f` let `f_r(x) := f(x/r)`, also acting by multiplication at the
sites"), §20 ("where the middle factor acts by multiplication"), Proposition 3.7 (`𝗆_q`
"multiplies the fiber at each site `u` by `e^{i q·u/r}`").

`siteMultiplier M g` is the operator `(g v)(x, o) = g(x) v(x, o)` on `𝓗 = ℓ²(ℤ³ × Fin M; ℂ)` for a bounded `g : ℤ³ → ℂ`, of norm at
most `sup |g|`. **Side condition:** `g` bounded; for an unbounded `g` (no bounded operator) the value is `0`. Every use in the paper
(compactly supported tests, characters) is bounded.
-/

@[expose] public section

namespace QD

/-- `g · v` is square summable for bounded `g`. -/
theorem memℓp_siteMul {M : ℕ} (g : Site → ℂ) {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) (v : Hil M) :
    Memℓp (fun a : Site × Fin M => g a.1 * (v : Site × Fin M → ℂ) a) 2 := by
  refine Memℓp.mono (g := C • fun a => ‖(v : Site × Fin M → ℂ) a‖) ((lp.memℓp v).norm.const_smul C) fun a => ?_
  rw [norm_mul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hg a.1) (norm_nonneg _)

/-- Multiplication by a bounded site function, as a linear map. -/
noncomputable def siteMulLin {M : ℕ} (g : Site → ℂ) {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) : Hil M →ₗ[ℂ] Hil M where
  toFun v := ⟨fun a => g a.1 * (v : Site × Fin M → ℂ) a, memℓp_siteMul g hg v⟩
  map_add' v w := by
    ext a
    simp only [lp.coeFn_add, Pi.add_apply]
    change g a.1 * ((v : Site × Fin M → ℂ) a + (w : Site × Fin M → ℂ) a) =
      g a.1 * (v : Site × Fin M → ℂ) a + g a.1 * (w : Site × Fin M → ℂ) a
    ring
  map_smul' c v := by
    ext a
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change g a.1 * (c * (v : Site × Fin M → ℂ) a) = c * (g a.1 * (v : Site × Fin M → ℂ) a)
    ring

theorem norm_siteMulLin_le {M : ℕ} (g : Site → ℂ) {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) (hC : 0 ≤ C) (v : Hil M) :
    ‖siteMulLin g hg v‖ ≤ C * ‖v‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg v)) fun s => ?_
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  calc ∑ a ∈ s, ‖(siteMulLin g hg v : Site × Fin M → ℂ) a‖ ^ (2 : ENNReal).toReal
      ≤ ∑ a ∈ s, C ^ (2 : ENNReal).toReal * ‖(v : Site × Fin M → ℂ) a‖ ^ (2 : ENNReal).toReal := by
        refine Finset.sum_le_sum fun a _ => ?_
        change ‖g a.1 * (v : Site × Fin M → ℂ) a‖ ^ _ ≤ _
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hg a.1) (by rw [h2]; norm_num)) (by positivity)
    _ = C ^ (2 : ENNReal).toReal * ∑ a ∈ s, ‖(v : Site × Fin M → ℂ) a‖ ^ (2 : ENNReal).toReal := by
        rw [Finset.mul_sum]
    _ ≤ C ^ (2 : ENNReal).toReal * ‖v‖ ^ (2 : ENNReal).toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp v s) (by positivity)
    _ = (C * ‖v‖) ^ (2 : ENNReal).toReal := (Real.mul_rpow hC (norm_nonneg v)).symm

/-- **Multiplication by a site function** `g` on `𝓗` (§18, §20): `(g v)(x, o) = g(x) v(x, o)`; `0` if `g` is
unbounded. -/
noncomputable def siteMultiplier (M : ℕ) (g : Site → ℂ) : Hil M →L[ℂ] Hil M :=
  open Classical in
  if h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C then
    LinearMap.mkContinuous (siteMulLin g h.choose_spec.2) h.choose
      (norm_siteMulLin_le g h.choose_spec.2 h.choose_spec.1)
  else 0

end QD
