module

public import QD.Proofs.M14Exterior.CountEvent

/-!
# Lemma 19.6: the conditions for large `M`

Source: ("we can make `Cq` … smaller than `ν_*M log J/32` for `M` large, since `log J ≥ M^{0.9}`").
With `x = log J ≥ M^{0.9}` and the radius `R_c ≤ x/log(eM)`, every numerical condition of `count_event` and `entry_event` holds
once `M` is large (`numerics`).
-/

@[expose] public section

open Filter

namespace QD.M14Exterior

/-- The numerical conditions of the assembly, for `x = log J` and the radius `R_c`. -/
def NumOK (C₁ C₂ : ℝ) (l N : ℕ) (νe D : ℝ) (M : ℕ) (x : ℝ) (Rc : ℕ) : Prop :=
  16 ≤ M ∧ 1 ≤ x ∧ 4 * x + 8 * rZero l + 7 ≤ Real.exp (80 * x) ∧
    C₁ * ((regionConst N (rZero l) * (1 + Rc) : ℕ) : ℝ) ≤ nuStarOf l νe * x / 32 ∧
    C₂ * ((regionConst N (rZero l) * (1 + Rc) : ℕ) : ℝ) ≤ nuStarOf l νe * x / 32 ∧
    ((kOne l * M : ℕ) : ℝ) ^ shellBound l ≤ Real.exp (nuStarOf l νe * x / 32) ∧
    (((N + 1) * ((2 * Rc + 1) ^ 3 + 1) ^ N : ℕ) : ℝ) * (2 : ℝ) ^ shellBound l * 3 ≤ Real.exp x ∧
    (D + 1) * x ≤ nuStarOf l νe * M * x / 16 ∧
    4 * Real.exp 1 * (shellBound l : ℝ) ^ 2 * (M : ℝ) ^ 3 ≤ Real.exp (νe * x) ∧
    2 * (shellBound l : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ Real.exp x ∧ (D + 1) * x ≤ νe * x * M / 2

/-- One region condition: `C K (1 + R_c) ≤ νx/32`. -/
lemma region_cond {C Kr ν x L Rc : ℝ} (hC : 0 ≤ C) (hKr : 0 ≤ Kr) (hν : 0 < ν) (hL : 0 < L) (hRc0 : 0 ≤ Rc)
    (hRc : Rc ≤ x / L) (hx : 64 * C * Kr / ν ≤ x) (hLb : 64 * C * Kr / ν ≤ L) : C * (Kr * (1 + Rc)) ≤ ν * x / 32 := by
  rw [div_le_iff₀ hν] at hx hLb
  rw [le_div_iff₀ hL] at hRc
  have h1 := mul_le_mul_of_nonneg_right hLb hRc0
  have h2 := mul_le_mul_of_nonneg_left hRc hν.le
  have h3 : 0 ≤ C * Kr := mul_nonneg hC hKr
  nlinarith

/-- **The conditions for large `M`.** -/
lemma numerics {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (l N : ℕ) {νe : ℝ} (hνe : 0 < νe) (D : ℝ) :
    ∃ M₂ : ℕ, ∀ M : ℕ, M₂ ≤ M → ∀ x : ℝ, (M : ℝ) ^ (0.9 : ℝ) ≤ x → ∀ Rc : ℕ,
      (Rc : ℝ) ≤ x / Real.log (Real.exp 1 * M) → NumOK C₁ C₂ l N νe D M x Rc := by
  set ν := nuStarOf l νe with hνdef
  have hν := nuStarOf_pos l hνe
  set Kr : ℝ := (regionConst N (rZero l) : ℝ) with hKr
  have hKr0 : 0 ≤ Kr := Nat.cast_nonneg _
  set K : ℝ := (shellBound l : ℝ) with hK
  set A : ℝ := (N + 1) * 64 ^ N * 2 ^ shellBound l * 3 with hA
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 ((ev_pow_le_exp A (3 * N)).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (64 * C₁ * Kr / ν)).and ((eventually_ge_atTop (64 * C₂ * Kr / ν)).and
      (eventually_ge_atTop (((8 * rZero l + 6 : ℕ) : ℝ) / 76))))))
  have hlogM : Tendsto (fun M : ℕ => Real.log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowM : Tendsto (fun M : ℕ => (M : ℝ) ^ (0.9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hMlin : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 ((eventually_ge_atTop 16).and ((hpowM.eventually_ge_atTop X₀).and
    ((hlogM.eventually_ge_atTop (64 * C₁ * Kr / ν)).and ((hlogM.eventually_ge_atTop (64 * C₂ * Kr / ν)).and
      ((hMlin.eventually_ge_atTop (16 * (D + 1) / ν)).and ((hMlin.eventually_ge_atTop (2 * (D + 1) / νe)).and
        ((ev_poly_le_exp ((kOne l : ℝ) ^ shellBound l) (shellBound l) (c := ν / 32) (by positivity)).and
          ((ev_poly_le_exp (4 * Real.exp 1 * K ^ 2) 3 hνe).and (ev_poly_le_exp (2 * K ^ 2) 2 one_pos)))))))))
  refine ⟨M₂, fun M hM x hx Rc hRc => ?_⟩
  obtain ⟨h16, hX, hL1, hL2, hD1, hD2, hq, hg, hh⟩ := hM₂ M hM
  obtain ⟨hpx, hx1, hx2, hx3, hx4⟩ := hX₀ x (hX.trans hx)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlog : Real.log (Real.exp 1 * M) = 1 + Real.log M := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hLpos : 0 < Real.log (Real.exp 1 * M) := by rw [hlog]; linarith
  have hLge : Real.log M ≤ Real.log (Real.exp 1 * M) := by rw [hlog]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hRc0 : (0 : ℝ) ≤ Rc := Nat.cast_nonneg _
  have hRcx : (Rc : ℝ) ≤ x := by
    refine hRc.trans (div_le_self hx0 ?_)
    rw [hlog]
    linarith
  have hreg : ((regionConst N (rZero l) * (1 + Rc) : ℕ) : ℝ) = Kr * (1 + Rc) := by push_cast; rfl
  refine ⟨h16, hx1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (80 * x)
    have h8 : (8 * rZero l + 6 : ℝ) ≤ 76 * x := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 76)).1 hx4
      push_cast at this ⊢
      linarith
    linarith
  · rw [hreg]
    exact region_cond hC₁ hKr0 hν hLpos hRc0 hRc hx2 (hL1.trans hLge)
  · rw [hreg]
    exact region_cond hC₂ hKr0 hν hLpos hRc0 hRc hx3 (hL2.trans hLge)
  · calc ((kOne l * M : ℕ) : ℝ) ^ shellBound l = (kOne l : ℝ) ^ shellBound l * (M : ℝ) ^ shellBound l := by
          push_cast
          rw [mul_pow]
      _ ≤ Real.exp (ν / 32 * (M : ℝ) ^ (0.9 : ℝ)) := hq
      _ ≤ Real.exp (ν * x / 32) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hx hν.le
          linarith
  · have hb : (((2 * Rc + 1) ^ 3 + 1 : ℕ) : ℝ) ≤ 64 * x ^ 3 := by
      push_cast
      have h1 : (2 * (Rc : ℝ) + 1) ≤ 3 * x := by linarith
      have h2 : (2 * (Rc : ℝ) + 1) ^ 3 ≤ (3 * x) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      nlinarith
    calc (((N + 1) * ((2 * Rc + 1) ^ 3 + 1) ^ N : ℕ) : ℝ) * (2 : ℝ) ^ shellBound l * 3
        = ((N : ℝ) + 1) * ((((2 * Rc + 1) ^ 3 + 1 : ℕ) : ℝ)) ^ N * (2 : ℝ) ^ shellBound l * 3 := by push_cast; ring
      _ ≤ ((N : ℝ) + 1) * (64 * x ^ 3) ^ N * (2 : ℝ) ^ shellBound l * 3 := by gcongr
      _ = A * x ^ (3 * N) := by rw [hA, mul_pow, ← pow_mul]; ring
      _ ≤ Real.exp x := hpx
  · rw [div_le_iff₀ hν] at hD1
    nlinarith
  · calc 4 * Real.exp 1 * (shellBound l : ℝ) ^ 2 * (M : ℝ) ^ 3 ≤ Real.exp (νe * (M : ℝ) ^ (0.9 : ℝ)) := hg
      _ ≤ Real.exp (νe * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hνe.le)
  · calc 2 * (shellBound l : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ Real.exp (1 * (M : ℝ) ^ (0.9 : ℝ)) := hh
      _ ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  · rw [div_le_iff₀ hνe] at hD2
    nlinarith

end QD.M14Exterior
