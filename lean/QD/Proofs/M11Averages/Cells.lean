module

public import QD.Proofs.M11Averages.CellProb
public import QD.Proofs.M11Averages.Tail

/-!
# Lemma 16.10: one field on all cells of the partition

"Divide a partition cell into subboxes `Q'` of side lengths between `J^{125}` and `3J^{125}` … The weights `|Q'|/|Q|` in a
class have maximum and sum of squares at most `CJ^{-75}`. The exponential bound for independent bounded variables at deviation
`J^{-2c_av}` gives a failure probability at most `C exp(-cJ^{75-4c_av})`." For each cell (sides at least `J^{150}`) the
subboxes have sides between `ℓ = ⌈J^{125}⌉` and `2ℓ`, so the weights are at most `64J^{-75}`, and `‖Y‖_{2,Q} ≤ ‖Y‖_st + J^{-c_av}`
fails with probability at most `8 exp(-J^{75-4c_av}/(2048b⁴))` (`cell_bound` with `ε = J^{-2c_av}/8`).
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.HomogStat

variable {M : ℕ} {cstar : ℝ} {κ : Type*} [Fintype κ] {P : Measure (Input M)} [IsProbabilityMeasure P] {Rdep : ℕ}
  {Y : Input M → κ → ℝ} {J b cav : ℝ}

lemma isBox_mono {ℓ ℓ' : ℝ} {Q : Finset Site} (h : IsBoxWithSidesAtLeast ℓ' Q) (hℓ : ℓ ≤ ℓ') :
    IsBoxWithSidesAtLeast ℓ Q := by
  obtain ⟨lo, hi, h1, h2, h3⟩ := h
  exact ⟨lo, hi, h1, h2, fun i => hℓ.trans (h3 i)⟩

lemma rpow_nat_eq (J : ℝ) (n : ℕ) : J ^ (n : ℝ) = J ^ n := Real.rpow_natCast J n

lemma sideLen_cast {lo hi : Site} (hle : lo ≤ hi) (i : Fin 3) : (sideLen lo hi i : ℝ) = (boxSide lo hi i : ℝ) := by
  have h : ((sideLen lo hi i : ℕ) : ℤ) = boxSide lo hi i := by
    rw [sideLen, boxSide]
    have h0 : lo i ≤ hi i := hle i
    omega
  rw [← h]
  rfl

/-- The weights of the subboxes of a cell are at most `64 J^{-75}`. -/
lemma wt_le (hJ : 18 ≤ J) {lo hi : Site} (hle : lo ≤ hi) (hside : ∀ i, J ^ (150 : ℝ) ≤ (boxSide lo hi i : ℝ))
    (t : Fin 3 → ℕ) : wt lo hi ⌈J ^ (125 : ℝ)⌉₊ t ≤ 64 / J ^ 75 := by
  set ℓ := ⌈J ^ (125 : ℝ)⌉₊ with hℓdef
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have e125 : J ^ (125 : ℝ) = J ^ (125 : ℕ) := by rw [← rpow_nat_eq]; norm_num
  have e150 : J ^ (150 : ℝ) = J ^ (150 : ℕ) := by rw [← rpow_nat_eq]; norm_num
  have hℓ : (ℓ : ℝ) ≤ 2 * J ^ 125 := by
    have h : (ℓ : ℝ) ≤ J ^ (125 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [e125] at h
    have : (1 : ℝ) ≤ J ^ 125 := one_le_pow₀ hJ1
    linarith
  have hℓ0 : 0 < ℓ := Nat.ceil_pos.2 (by positivity)
  have hsub : ((sub lo hi ℓ t).card : ℝ) ≤ 64 * J ^ 375 := by
    have h := card_sub_le (lo := lo) (hi := hi) hℓ0 t
    have h' : ((sub lo hi ℓ t).card : ℝ) ≤ ((2 * ℓ) ^ 3 : ℕ) := Nat.cast_le.2 h
    push_cast at h'
    have h2 : (2 * (ℓ : ℝ)) ^ 3 ≤ (2 * (2 * J ^ 125)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have e : (2 * (2 * J ^ 125)) ^ 3 = 64 * J ^ 375 := by ring
    linarith
  have hbox : J ^ 450 ≤ ((box lo hi).card : ℝ) := by
    rw [card_box_lohi]
    push_cast
    rw [Fin.prod_univ_three]
    have h : ∀ i, J ^ 150 ≤ (sideLen lo hi i : ℝ) := fun i => by
      rw [sideLen_cast hle, ← e150]
      exact hside i
    have e : J ^ 450 = J ^ 150 * J ^ 150 * J ^ 150 := by ring
    rw [e]
    have h0 : (0 : ℝ) ≤ J ^ 150 := by positivity
    exact mul_le_mul (mul_le_mul (h 0) (h 1) h0 (h0.trans (h 0))) (h 2) h0 (by positivity)
  have hJ450 : (0 : ℝ) < J ^ 450 := by positivity
  rw [wt, div_le_div_iff₀ (hJ450.trans_le hbox) (by positivity)]
  calc ((sub lo hi ℓ t).card : ℝ) * J ^ 75 ≤ 64 * J ^ 375 * J ^ 75 := by gcongr
    _ = 64 * J ^ 450 := by ring
    _ ≤ 64 * (box lo hi).card := by gcongr

lemma hoeff_exp_eq (hJ : 18 ≤ J) (hb : 0 < b) :
    -(2 * ((J ^ (-cav)) ^ 2 / 8) ^ 2) / ((b ^ 2) ^ 2 * (64 / J ^ 75)) =
      -(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)) := by
  have hJ0 : 0 < J := by linarith
  have hx : ((J ^ (-cav)) ^ 2) ^ 2 = J ^ (-(4 * cav)) := by
    rw [← pow_mul, ← rpow_nat_eq, ← Real.rpow_mul hJ0.le]
    norm_num
    ring_nf
  have h75 : J ^ (75 - 4 * cav) = J ^ (-(4 * cav)) * J ^ 75 := by
    rw [← rpow_nat_eq, ← Real.rpow_add hJ0]
    norm_num
    ring_nf
  rw [div_pow, hx, h75]
  field_simp
  ring

/-- **One field on all cells.** -/
theorem field_cells (hInd : IndepHyp P Rdep) (hsh : ∀ z, MeasurePreserving (inputShift z) P P)
    (hC3 : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (hJ : 18 ≤ J) (hJR : (Rdep : ℝ) + 4 ≤ J)
    (hrad : HasInputRadius (J ^ (123 : ℝ)) Y) (hY : FMeas cstar Y) (hL2 : ∀ k, MemLp (fun ω => Y ω k) 2 P)
    (hb0 : 0 < b) (hb : ∀ ω ∈ C3Set cstar, ∀ Q, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      boxRms Q (fun x => Y (inputShift x ω)) ≤ b)
    {Λ : Finset Site} (Pt : Finpartition Λ) (hPt : ∀ Q ∈ Pt.parts, IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) Q) :
    P {ω | ∃ Q ∈ Pt.parts, ¬ boxRms Q (fun x => Y (inputShift x ω)) ≤ stNorm P Y + J ^ (-cav)} ≤
      Pt.parts.card * ENNReal.ofReal (8 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) := by
  set ℓ := ⌈J ^ (125 : ℝ)⌉₊ with hℓdef
  set x := J ^ (-cav) with hxdef
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hx0 : 0 < x := Real.rpow_pos_of_pos hJ0 _
  have e123 : J ^ (123 : ℝ) = J ^ (123 : ℕ) := by rw [← rpow_nat_eq]; norm_num
  have e125 : J ^ (125 : ℝ) = J ^ (125 : ℕ) := by rw [← rpow_nat_eq]; norm_num
  have e150 : J ^ (150 : ℝ) = J ^ (150 : ℕ) := by rw [← rpow_nat_eq]; norm_num
  have hℓ125 : J ^ (125 : ℝ) ≤ ℓ := Nat.le_ceil _
  have hℓ0 : 0 < ℓ := Nat.ceil_pos.2 (by positivity)
  have hsep : 2 * (J ^ (123 : ℝ) + 1) + Rdep < ℓ + 1 := by
    have h1 : J ≤ J ^ 123 := le_self_pow₀ hJ1 (by norm_num)
    have h2 : J ^ 125 = J ^ 2 * J ^ 123 := by ring
    have h3 : (18 : ℝ) * 18 ≤ J ^ 2 := by nlinarith
    rw [e123]
    rw [e125] at hℓ125
    nlinarith
  have hcell : ∀ Q ∈ Pt.parts, P {ω | ¬ boxRms Q (fun x => Y (inputShift x ω)) ≤ stNorm P Y + x} ≤
      ENNReal.ofReal (8 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) := by
    intro Q hQ
    obtain ⟨lo, hi, hle, rfl, hside⟩ := hPt Q hQ
    have hside' : ∀ i, ℓ ≤ sideLen lo hi i := fun i => by
      have h1 : (ℓ : ℝ) ≤ J ^ (150 : ℝ) := by
        have h : (ℓ : ℝ) ≤ J ^ (125 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        rw [e125] at h
        rw [e150]
        have h2 : (1 : ℝ) ≤ J ^ 125 := one_le_pow₀ hJ1
        have h3 : J ^ 150 = J ^ 25 * J ^ 125 := by ring
        have h4 : (2 : ℝ) ≤ J ^ 25 := le_trans (by norm_num) (hJ.trans (le_self_pow₀ hJ1 (by norm_num)))
        nlinarith
      have h2 : (ℓ : ℝ) ≤ sideLen lo hi i := by rw [sideLen_cast hle]; exact h1.trans (hside i)
      exact_mod_cast h2
    have hb' : ∀ ω ∈ C3Set cstar, ∀ t, boxRms (sub lo hi ℓ t) (fun x => Y (inputShift x ω)) ≤ b :=
      fun ω hω t => hb ω hω _ (isBox_mono (sub_isBox hℓ0 t) hℓ125)
    have h := cell_bound hInd hsh hC3 hrad hY hL2 hsep hb0 hb' hle hℓ0 hside' (wt_le hJ hle hside)
      (ε := x ^ 2 / 8) (by positivity)
    rw [hoeff_exp_eq hJ hb0] at h
    refine le_trans (measure_mono fun ω hω => ?_) h
    intro hsq
    apply hω
    have hs0 : 0 ≤ stNorm P Y := Real.sqrt_nonneg _
    rw [boxRms_eq_sqrt]
    refine (Real.sqrt_le_sqrt (hsq.trans_eq (by ring))).trans (sqrt_sq_add_le hs0 hx0.le)
  have e : {ω | ∃ Q ∈ Pt.parts, ¬ boxRms Q (fun x => Y (inputShift x ω)) ≤ stNorm P Y + x} =
      ⋃ Q ∈ Pt.parts, {ω | ¬ boxRms Q (fun x => Y (inputShift x ω)) ≤ stNorm P Y + x} := by
    ext ω
    simp
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end QD.M11Averages
