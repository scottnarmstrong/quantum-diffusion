module

public import QD.Proofs.M11Averages.Averages
public import QD.Proofs.M11Averages.Small

/-!
# Lemma 16.10: the pieces of the final assembly

The residuals are bounded by `c_avg` on every box with sides at least `J^{125}` of a (C3) sample (`rms_le_cAvg`, from
`sample_sum_le`); the partition of the cube of side `⌈r⁴⌉` has at most `8r^{12}` cells (`card_parts_le`); the final count
(`final_bound`, from `tail_bound`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatLattice QD.Lib.StatField QD.Lib.HomogStat QD.Lib.InputShift
open QD.Lib.M11CorrectorFields.L2Setting (al)

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {cstar Rmin Cp ε : ℝ}

lemma cAvg_pos (hc : 0 < cstar) : 0 < cAvg cstar := by
  have h := qrate_al_lt_one hc
  have h1 : 0 < 1 / (1 - qrate (al cstar) (cstar / 2)) := div_pos one_pos (by linarith)
  rw [cAvg]
  linarith

lemma parts_le {f g u w : Fin 3 → ℝ} {p q C : ℝ} (h : (∑ i, (f i + g i)) + (p + q) + ∑ i, (u i + w i) ≤ C)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) :
    p ≤ C ∧ ∀ i, u i ≤ C := by
  simp only [Fin.sum_univ_three] at h
  have := hf 0; have := hf 1; have := hf 2; have := hg 0; have := hg 1; have := hg 2
  have := hu 0; have := hu 1; have := hu 2; have := hw 0; have := hw 1; have := hw 2
  refine ⟨by linarith, fun i => ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The residuals are bounded by `c_avg` on boxes with sides at least `J^{125}` of a (C3) sample. -/
lemma rms_le_cAvg (hM : 1 ≤ M) (S : L2Setting P sol E J (rangeN J) cstar Rmin Cp) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCoeffMatrixJ P sol E J A) {R k : ℕ} (hR : 2 ≤ R) (hrad : ((k : ℝ) + 4) * step J R ≤ J ^ (123 : ℝ))
    {ω : Input M} (hell : EllipticAt sol E J cstar ε ω) {Q : Finset Site} (hQ : IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q) :
    boxRms Q (fun x (_ : Unit) => corrRes0 sol E J R (massJ P sol E J) (inputShift x ω)) ≤ cAvg cstar ∧
      ∀ i, boxRms Q (fun x => corrRes sol E J (al cstar) R (A *ᵥ Pi.single i 1) i k (inputShift x ω)) ≤ cAvg cstar := by
  have hR0 : (0 : ℝ) ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  exact parts_le (sample_sum_le hM S hA hR hrad hell hQ) (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg hR0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) (mul_nonneg hR0 (Real.sqrt_nonneg _))
    (fun _ => Real.sqrt_nonneg _) (fun _ => mul_nonneg hR0 (Real.sqrt_nonneg _))

lemma card_cube_eq (a : Site) (n : ℕ) : (cube a n).card = n ^ 3 := by
  rw [cube, card_box_eq, Fin.prod_univ_three]
  have h : ∀ i : Fin 3, (a i + (n : ℤ) + 1 - (a i + 1)).toNat = n := fun i => by omega
  rw [h 0, h 1, h 2]
  ring

/-- The partition of the cube of side `⌈r⁴⌉` has at most `8r^{12}` cells. -/
lemma card_parts_le {r : ℝ} (hr : 1 ≤ r) {a : Site} (Pt : Finpartition (cube a ⌈r ^ 4⌉₊)) :
    (Pt.parts.card : ℝ) ≤ 8 * r ^ 12 := by
  have h1 : (Pt.parts.card : ℝ) ≤ ((⌈r ^ 4⌉₊ ^ 3 : ℕ) : ℝ) := by
    rw [← card_cube_eq a]
    exact Nat.cast_le.2 Pt.card_parts_le_card
  have hr4 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ hr
  have h2 : (⌈r ^ 4⌉₊ : ℝ) ≤ 2 * r ^ 4 := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r ^ 4)).le
    linarith
  push_cast at h1
  have h3 : (⌈r ^ 4⌉₊ : ℝ) ^ 3 ≤ (2 * r ^ 4) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
  nlinarith

/-- **The final count.** -/
lemma final_bound {r B D cav b : ℝ} {N : ℕ} (hN : (N : ℝ) ≤ 8 * r ^ 12) (hJ : 18 ≤ J) (hr : 1 ≤ r)
    (hrB : r ≤ J ^ (200 * B)) (hB : 0 ≤ B) (hD : 0 < D) (hcav : cav < 1) (hb : 0 < b) :
    (N : ENNReal) * ENNReal.ofReal (32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) ≤
      ENNReal.ofReal (cTail B D (75 - 4 * cav) (1 / (2048 * b ^ 4)) * r ^ (-D)) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := tail_bound (J := J) (B := B) (D := D) (a := 75 - 4 * cav) (κ := 1 / (2048 * b ^ 4)) (by linarith) hr hrB hB
    hD (by linarith) (by positivity)
  have he : 0 ≤ 32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav))) := by positivity
  calc (N : ℝ) * (32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) ≤
        8 * r ^ 12 * (32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) := mul_le_mul_of_nonneg_right hN he
    _ = 256 * r ^ 12 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav))) := by ring
    _ ≤ _ := h

lemma timeOf_nonneg (hJ : 1 ≤ J) : 0 ≤ timeOf J := by
  rw [timeOf]
  linarith [Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num : (-2 : ℝ) ≤ 0)]

lemma timeOf_le_one (hJ : 0 < J) : timeOf J ≤ 1 := by
  rw [timeOf]
  linarith [Real.rpow_pos_of_pos hJ (-2 : ℝ)]

lemma auxParam_im_pos (hJ : 0 < J) : 0 < (auxParam E J).im := by
  simp only [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_zero, mul_one, zero_add, add_zero]
  exact Real.rpow_pos_of_pos hJ _

end QD.M11Averages
