module

public import QD.Proofs.M8Tail.Step4Mesh
public import QD.Defs.M8.Stopping

/-!
# Step 4 of Lemma 13.9 at one reached point

* `point_bound`: at a reached time `t` with the preceding mesh point `t_k ≤ t`, the normalized far row mass of `X ≥ 0` is at
  most `e₃ + 2e` once the far mass of `X̄` is `≤ e₃h(t_k)²` (Steps 2–3), the row error `‖((Y - X̄)f)_y‖ ≤ eh(t_k)²`
  ((13.24)) and the oscillation `‖((X - Y)f)_y‖ ≤ eh(t_k)²`; `point_bound_orient` in either orientation, in the two forms
  of the statement (row sums `X_{yx}`, column sums `X_{xy}`).
* `thr_sum_le`: `ℓ_in^{-3·10^{-8}} + 2ℓ_in^{-0.015} ≤ ℓ_in^{-2·10^{-8}}` once `ℓ_in^{10^{-8}} ≥ 3`.
* `reachedLeft_mono`, `reachedRight_of_lt`, `unstoppedRight_of_lt`: a reached left side at `t` gives the reached right side and
  the unstopped right side at every `u ∈ [s₀, t)`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One reached point**: far mass of `X̄`, row error and oscillation give the normalized far row mass of `X`. -/
lemma point_bound {X Y Xb : Matrix Λ Λ ℂ} (hX : IsNonneg X) (y : Λ) {t tk η L e₃ e : ℝ} (htk : tk ≤ t) (ht1 : t < 1)
    (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hdet : (heightLength (1 - tk) η ^ 2)⁻¹ *
      wMass Xb (fun _ => 1) y (farSet y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) ≤ e₃)
    (hrow : ‖((Y - Xb) *ᵥ farInd y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) y‖ ≤ e * heightLength (1 - tk) η ^ 2)
    (hosc : ‖((X - Y) *ᵥ farInd y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) y‖ ≤ e * heightLength (1 - tk) η ^ 2) :
    (heightLength (1 - t) η ^ 2)⁻¹ * ∑ x ∈ Finset.univ.filter
        (fun x : Λ => heightLength (1 - t) 0 * L < (supDist x.1 y.1 : ℝ)), (X y x).re ≤ e₃ + 2 * e := by
  have hm := mesh_far_le (Y := Y) (Xb := Xb) hX y htk ht1 hη hL
  have hk : 0 < heightLength (1 - tk) η ^ 2 := pow_pos (heightLength_pos (by linarith)) 2
  have e1 : (heightLength (1 - tk) η ^ 2)⁻¹ * (e * heightLength (1 - tk) η ^ 2) = e := by
    rw [mul_comm e, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have h2 := mul_le_mul_of_nonneg_left hrow (inv_nonneg.2 hk.le)
  have h3 := mul_le_mul_of_nonneg_left hosc (inv_nonneg.2 hk.le)
  rw [e1] at h2 h3
  rw [mul_add, mul_add] at hm
  linarith

lemma transpose_apply_re (A : Matrix Λ Λ ℂ) (x y : Λ) : (orient true A y x).re = (A x y).re := by
  simp [orient]

/-- `point_bound` in the orientation `tr`, in the form of the statement: row sums (`tr = false`) or column sums (`tr = true`). -/
lemma point_bound_orient {X Y Xb : Matrix Λ Λ ℂ} (hX : IsNonneg X) (tr : Bool) (y : Λ) {t tk η L e₃ e : ℝ}
    (htk : tk ≤ t) (ht1 : t < 1) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hdet : (heightLength (1 - tk) η ^ 2)⁻¹ *
      wMass (orient tr Xb) (fun _ => 1) y (farSet y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) ≤ e₃)
    (hrow : ‖(orient tr (Y - Xb) *ᵥ farInd y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) y‖ ≤ e * heightLength (1 - tk) η ^ 2)
    (hosc : ‖(orient tr (X - Y) *ᵥ farInd y.1 ⌊heightLength (1 - tk) 0 * L⌋₊) y‖ ≤ e * heightLength (1 - tk) η ^ 2) :
    (heightLength (1 - t) η ^ 2)⁻¹ * ∑ x ∈ Finset.univ.filter
        (fun x : Λ => heightLength (1 - t) 0 * L < (supDist x.1 y.1 : ℝ)),
        (if tr = true then (X x y).re else (X y x).re) ≤ e₃ + 2 * e := by
  rw [orient_sub] at hrow hosc
  have h := point_bound (isNonneg_orient hX tr) y htk ht1 hη hL hdet hrow hosc
  cases tr with
  | false => simpa [orient] using h
  | true => simpa [transpose_apply_re] using h

/-- The thresholds: `ℓ_in^{-3·10^{-8}} + 2ℓ_in^{-0.015} ≤ ℓ_in^{-2·10^{-8}}` when `ℓ_in^{10^{-8}} ≥ 3`. -/
lemma thr_sum_le {L : ℝ} (hL : 1 ≤ L) (h3 : 3 ≤ L ^ ((10 : ℝ) ^ (-8 : ℤ))) :
    L ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) + 2 * L ^ (-0.015 : ℝ) ≤ L ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ))) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (-0.015 : ℝ) ≤ L ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have e : L ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ))) = L ^ ((10 : ℝ) ^ (-8 : ℤ)) * L ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hp : 0 ≤ L ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := Real.rpow_nonneg hL0.le _
  rw [e]
  have h4 := mul_le_mul_of_nonneg_right h3 hp
  set a := L ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) with ha
  set b := L ^ (-0.015 : ℝ) with hb
  set c := L ^ ((10 : ℝ) ^ (-8 : ℤ)) with hc
  change a + 2 * b ≤ c * a
  linarith

section Reach

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
  {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}

lemma reachedLeft_mono {u t : ℝ} (hut : u ≤ t)
    (h : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) :
    M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ u :=
  ⟨h.1, h.2.1, fun v hv1 hv2 => h.2.2 v hv1 (hv2.trans_le hut)⟩

lemma reachedRight_of_lt {u t : ℝ} (hu : M8.startTime ℓin ≤ u) (hut : u < t)
    (h : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) :
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ u :=
  ⟨reachedLeft_mono hut.le h, (h.2.2 u hu hut).1⟩

lemma unstoppedRight_of_lt {u t : ℝ} (hu : M8.startTime ℓin ≤ u) (hut : u < t)
    (h : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) :
    M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u :=
  (h.2.2 u hu hut).2

end Reach

end QD.M8Tail
