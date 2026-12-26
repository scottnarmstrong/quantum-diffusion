module

public import QD.Defs.M9.Event
public import QD.Lib.EntryNorm
public import QD.Lib.HeightLength
public import QD.Lib.OrbSiteFacts
public import QD.Lib.ResidualBox.Basic
public import QD.Lib.Schur
public import QD.Lib.Walk

/-!
# The displacement errors at the nearby parameters (Lemma 14.23)

The displacement matrix weights the entry `(x, y)` by `((x_i - y_i)/J)^{200}`. Entries beyond `J^{1+γ₄/4}` are controlled by
the block tails of the event, and the two walk kernels differ by a finite geometric expansion: their difference is at most
`N (λ - 1)` times a part of the kernel at `E`, up to `s^N`.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Mixed

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The entries of `Y` weighted by `((x_i - y_i)/J)^{200}`. -/
@[expose] noncomputable def wmat (J : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => ((((x.1 i - y.1 i : ℤ) : ℝ) / J) ^ 200 : ℝ) * Y x y

/-- The weight. -/
@[expose] noncomputable def wgt (J : ℝ) (i : Fin 3) (x y : Λ) : ℝ :=
  (((x.1 i - y.1 i : ℤ) : ℝ) / J) ^ 200

lemma wmat_apply (J : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) (x y : Λ) : wmat J i Y x y = (wgt J i x y : ℂ) * Y x y :=
  rfl

lemma wgt_nonneg (J : ℝ) (i : Fin 3) (x y : Λ) : 0 ≤ wgt J i x y :=
  Even.pow_nonneg (by decide) _

lemma wgt_le {J r : ℝ} (hJ : 0 < J) (i : Fin 3) (x y : Λ) (h : (supDist x.1 y.1 : ℝ) ≤ r) :
    wgt J i x y ≤ (r / J) ^ 200 := by
  have h1 : |((x.1 i - y.1 i : ℤ) : ℝ) / J| ≤ r / J := by
    rw [abs_div, abs_of_pos hJ]
    exact div_le_div_of_nonneg_right ((QD.Lib.OrbSiteFacts.natAbs_le_supDist x.1 y.1 i).trans h) hJ.le
  rw [wgt, ← Even.pow_abs (by decide : Even 200)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 200

lemma norm_wmat_apply (J : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) (x y : Λ) : ‖wmat J i Y x y‖ = wgt J i x y * ‖Y x y‖ := by
  rw [wmat_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wgt_nonneg _ _ _ _)]

lemma wmat_add (J : ℝ) (i : Fin 3) (X Y : Matrix Λ Λ ℂ) : wmat J i (X + Y) = wmat J i X + wmat J i Y := by
  ext x y
  simp only [Matrix.add_apply, wmat_apply, mul_add]

lemma wmat_sub (J : ℝ) (i : Fin 3) (X Y : Matrix Λ Λ ℂ) : wmat J i (X - Y) = wmat J i X - wmat J i Y := by
  ext x y
  simp only [Matrix.sub_apply, wmat_apply, mul_sub]

/-- The displacement error at the height `η` in terms of the weight at the length `J`. -/
lemma displacementError_eq {J η : ℝ} (hJ : 0 < J) (hη : 0 ≤ η) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    displacementError (tauOf J) η i X K = tauOf J * (1 + η / tauOf J) ^ 101 * ‖wmat J i (X - K)‖ := by
  have hτ : tauOf J = (J ^ 2)⁻¹ := by
    rw [tauOf, Real.rpow_neg hJ.le, Real.rpow_two]
  have hτ0 : 0 < tauOf J := by
    rw [hτ]
    positivity
  have hpos : 0 < tauOf J + η := by linarith
  set h := heightLength (tauOf J) η with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hpos _
  have hsq : h ^ 2 = (tauOf J + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq hpos
  have h1 : h ^ (-2 : ℝ) = tauOf J + η := by
    rw [Real.rpow_neg hh0.le, Real.rpow_two, hsq, inv_inv]
  have hfac : tauOf J + η = tauOf J * (1 + η / tauOf J) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hτ0.ne']
  have h2 : (J / h) ^ 200 = (1 + η / tauOf J) ^ 100 := by
    have e : (J / h) ^ 2 = 1 + η / tauOf J := by
      rw [div_pow, hsq, div_inv_eq_mul, hfac, hτ]
      field_simp
    rw [← e, ← pow_mul]
  have h3 : (Matrix.of fun x y : Λ => ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * (X - K) x y)) =
      (((J / h) ^ 200 : ℝ) : ℂ) • wmat J i (X - K) := by
    ext x y
    have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
    have e : (((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) =
        (J : ℂ) / (h : ℂ) * ((((x.1 i - y.1 i : ℤ) : ℝ) : ℂ) / (J : ℂ)) := by
      rw [Complex.ofReal_intCast]
      field_simp
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, wmat_apply, wgt, Numbers.displacementPower, e, mul_pow,
      mul_assoc]
    simp only [Complex.ofReal_pow, Complex.ofReal_div]
  rw [displacementError, ← hh, h1, h3, QD.Lib.ResidualBox.matOpNorm_eq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (div_nonneg hJ.le hh0.le) _), h2, hfac]
  ring

/-- A weighted matrix whose entries are bounded by `e`. -/
lemma norm_wmat_le_of_entry {J e r : ℝ} (hJ : 0 < J) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hd : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ r) (i : Fin 3) {Y : Matrix Λ Λ ℂ} (hY : ∀ x y, ‖Y x y‖ ≤ e) :
    ‖wmat J i Y‖ ≤ (Fintype.card Λ : ℝ) * ((r / J) ^ 200 * e) := by
  have hb : 0 ≤ (r / J) ^ 200 * e := mul_nonneg (pow_nonneg (div_nonneg hr hJ.le) _) he
  have h : ∀ x y : Λ, ‖wmat J i Y x y‖ ≤ (r / J) ^ 200 * e := by
    intro x y
    rw [norm_wmat_apply]
    exact mul_le_mul (wgt_le hJ i x y (hd x y)) (hY x y) (norm_nonneg _) (pow_nonneg (div_nonneg hr hJ.le) _)
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ (mul_nonneg (Nat.cast_nonneg _) hb) (fun x => ?_) (fun y => ?_)
  · refine (Finset.sum_le_sum fun y _ => h x y).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine (Finset.sum_le_sum fun x _ => h x y).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The weighted matrix, split at the distance `R`: near entries by domination, far entries by their absolute sums. -/
lemma norm_wmat_le {J R F r : ℝ} (hJ : 0 < J) (hR : 0 ≤ R) (hF : 0 ≤ F) (hr : 0 ≤ r)
    (hd : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ r) (i : Fin 3) {Y : Matrix Λ Λ ℂ} {B : Matrix Λ Λ ℝ}
    (hY : ∀ x y, ‖Y x y‖ ≤ B x y)
    (hrow : ∀ x : Λ, ∑ y with R < (supDist x.1 y.1 : ℝ), B x y ≤ F)
    (hcol : ∀ y : Λ, ∑ x with R < (supDist x.1 y.1 : ℝ), B x y ≤ F) :
    ‖wmat J i Y‖ ≤ (R / J) ^ 200 * ‖cplx B‖ + (r / J) ^ 200 * F := by
  have hB : ∀ x y, 0 ≤ B x y := fun x y => (norm_nonneg _).trans (hY x y)
  set N : Matrix Λ Λ ℂ := Matrix.of fun x y => if R < (supDist x.1 y.1 : ℝ) then 0 else wmat J i Y x y with hN
  set W : Matrix Λ Λ ℂ := Matrix.of fun x y => if R < (supDist x.1 y.1 : ℝ) then wmat J i Y x y else 0 with hW
  have hsum : wmat J i Y = N + W := by
    ext x y
    simp only [hN, hW, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hc : 0 ≤ (R / J) ^ 200 := pow_nonneg (div_nonneg hR hJ.le) _
  have hNn : ‖N‖ ≤ (R / J) ^ 200 * ‖cplx B‖ := by
    have h := QD.Lib.EntryNorm.norm_le_of_entry_le N (((R / J) ^ 200) • B) fun x y => by
      simp only [hN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs with h
      · rw [norm_zero]
        exact mul_nonneg hc (hB x y)
      · rw [norm_wmat_apply]
        exact mul_le_mul (wgt_le hJ i x y (not_lt.1 h)) (hY x y) (norm_nonneg _) hc
    have e : cplx (((R / J) ^ 200) • B) = (((R / J) ^ 200 : ℝ) : ℂ) • cplx B := by
      ext x y
      simp only [cplx, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rwa [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] at h
  have hc' : 0 ≤ (r / J) ^ 200 := pow_nonneg (div_nonneg hr hJ.le) _
  have hfar : ∀ x y : Λ, ‖W x y‖ ≤ if R < (supDist x.1 y.1 : ℝ) then (r / J) ^ 200 * B x y else 0 := by
    intro x y
    simp only [hW, Matrix.of_apply]
    split_ifs
    · rw [norm_wmat_apply]
      exact mul_le_mul (wgt_le hJ i x y (hd x y)) (hY x y) (norm_nonneg _) hc'
    · rw [norm_zero]
  have hWn : ‖W‖ ≤ (r / J) ^ 200 * F := by
    refine QD.Lib.Schur.norm_le_of_row_col_sum _ (mul_nonneg hc' hF) (fun x => ?_) (fun y => ?_)
    · refine (Finset.sum_le_sum fun y _ => hfar x y).trans ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow x) hc'
    · refine (Finset.sum_le_sum fun x _ => hfar x y).trans ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol y) hc'
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add hNn hWn)

/-- **The two walk kernels.** For `λ ≥ 1` the difference `(1 - sS)⁻¹ - (λ - sS)⁻¹` is a real part `P`, with
`0 ≤ P ≤ N (λ - 1) Q`, plus a part with entries at most `2 s^N/(1 - s)`; here `Q` is `(1 - sS)⁻¹` up to entries at most
`s^N/(1 - s)`. -/
lemma kernel_split {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y) {s l : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) (hl : 1 ≤ l) (N : ℕ) :
    ∃ (P Q : Matrix Λ Λ ℝ) (R R₁ : Matrix Λ Λ ℂ),
      (∀ x y, 0 ≤ P x y ∧ P x y ≤ N * (l - 1) * Q x y) ∧
      (1 - (s : ℂ) • cplx S)⁻¹ - ((l : ℂ) • 1 - (s : ℂ) • cplx S)⁻¹ = cplx P + R ∧
      cplx Q = (1 - (s : ℂ) • cplx S)⁻¹ - R₁ ∧
      (∀ x y, ‖R x y‖ ≤ 2 * (s ^ N / (1 - s))) ∧ ∀ x y, ‖R₁ x y‖ ≤ s ^ N / (1 - s) := by
  set A := cplx S with hA
  have hl0 : 0 < l := by linarith
  have hsA : ‖(s : ℂ) • A‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hS hs0).trans (mul_one _).le
  -- the finite geometric identity with its remainder
  have geo : ∀ a : ℝ, 1 ≤ a → ‖(((a : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • A))⁻¹‖ ≤ (1 - s)⁻¹ ∧
      ((a : ℂ) • 1 - (s : ℂ) • A)⁻¹ = (∑ k ∈ Finset.range N, ((s ^ k / a ^ (k + 1) : ℝ) : ℂ) • A ^ k) +
        (((s / a : ℝ) : ℂ) • A) ^ N * ((a : ℂ) • 1 - (s : ℂ) • A)⁻¹ := by
    intro a ha
    have ha0 : 0 < a := by linarith
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have han : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
    obtain ⟨hu, hinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := (a : ℂ)) hsA (by rw [han]; linarith)
    set B := (a : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • A with hB
    refine ⟨hinv.trans (by rw [han]; exact inv_anti₀ (by linarith) (by linarith)), ?_⟩
    set y := (((s / a : ℝ) : ℂ) • A) with hy
    have hBy : B = (a : ℂ) • (1 - y) := by
      rw [hB, hy, smul_sub, smul_smul]
      congr 2
      push_cast
      rw [mul_div_cancel₀ _ hac]
    have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
    have h1 : (1 - y) * B⁻¹ = (a : ℂ)⁻¹ • 1 := by
      have h := congrArg (fun Z : Matrix Λ Λ ℂ => (a : ℂ)⁻¹ • Z) hBB
      rwa [hBy, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hac, one_smul, ← hBy] at h
    have h2 : (∑ k ∈ Finset.range N, y ^ k) * ((1 - y) * B⁻¹) = (1 - y ^ N) * B⁻¹ := by
      rw [← Matrix.mul_assoc, geom_sum_mul_neg]
    rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul] at h2
    have h3 : (∑ k ∈ Finset.range N, ((s ^ k / a ^ (k + 1) : ℝ) : ℂ) • A ^ k) =
        (a : ℂ)⁻¹ • ∑ k ∈ Finset.range N, y ^ k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy, smul_pow, smul_smul]
      congr 1
      push_cast
      rw [pow_succ, div_pow]
      field_simp
    rw [h3, h2, sub_add_cancel]
  have hpow : ∀ a : ℝ, 1 ≤ a → ∀ Z : Matrix Λ Λ ℂ, ‖Z‖ ≤ (1 - s)⁻¹ → ∀ x y : Λ,
      ‖((((s / a : ℝ) : ℂ) • A) ^ N * Z) x y‖ ≤ s ^ N / (1 - s) := by
    intro a ha Z hZ x y
    have ha0 : 0 < a := by linarith
    have h1 : ‖((s / a : ℝ) : ℂ) • A‖ ≤ s := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs0 ha0.le)]
      exact (mul_le_mul (div_le_self hs0 ha) hS (norm_nonneg _) hs0).trans (mul_one _).le
    have h2 : ‖(((s / a : ℝ) : ℂ) • A) ^ N‖ ≤ s ^ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, pow_zero, pow_zero, Matrix.cstar_norm_def, map_one]
        exact ContinuousLinearMap.norm_id_le
      · exact (norm_pow_le' _ h0).trans (pow_le_pow_left₀ (norm_nonneg _) h1 N)
    refine (QD.Lib.Walk.norm_entry_le_norm _ x y).trans ((norm_mul_le _ _).trans ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul h2 hZ (norm_nonneg _) (pow_nonneg hs0 _)
  obtain ⟨hn1, e1⟩ := geo 1 le_rfl
  obtain ⟨hnl, el⟩ := geo l hl
  rw [Complex.ofReal_one, one_smul] at hn1 e1
  set K₁ := (1 - (s : ℂ) • A)⁻¹ with hK1
  set Kl := ((l : ℂ) • 1 - (s : ℂ) • A)⁻¹ with hKl
  have hAk : ∀ k : ℕ, ∀ x y : Λ, (A ^ k) x y = (((S ^ k) x y : ℝ) : ℂ) := by
    intro k x y
    have e : A = Complex.ofRealHom.mapMatrix S := rfl
    rw [e, ← map_pow]
    rfl
  have hSk : ∀ k : ℕ, ∀ x y : Λ, 0 ≤ (S ^ k) x y := fun k => Matrix.pow_apply_nonneg hS0 k
  set Q : Matrix Λ Λ ℝ := ∑ k ∈ Finset.range N, s ^ k • S ^ k with hQ
  set P : Matrix Λ Λ ℝ := ∑ k ∈ Finset.range N, (s ^ k - s ^ k / l ^ (k + 1)) • S ^ k with hP
  have hQc : cplx Q = ∑ k ∈ Finset.range N, ((s ^ k / 1 ^ (k + 1) : ℝ) : ℂ) • A ^ k := by
    ext x y
    simp only [hQ, cplx, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, hAk, one_pow, div_one]
  have hPc : cplx P = cplx Q - ∑ k ∈ Finset.range N, ((s ^ k / l ^ (k + 1) : ℝ) : ℂ) • A ^ k := by
    ext x y
    simp only [hP, hQ, cplx, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, hAk, sub_mul, Finset.sum_sub_distrib]
  refine ⟨P, Q, (((s / 1 : ℝ) : ℂ) • A) ^ N * K₁ - (((s / l : ℝ) : ℂ) • A) ^ N * Kl,
    (((s / 1 : ℝ) : ℂ) • A) ^ N * K₁, fun x y => ?_, ?_, ?_, fun x y => ?_, fun x y => hpow 1 le_rfl K₁ hn1 x y⟩
  · have hk : ∀ k ∈ Finset.range N, 0 ≤ s ^ k - s ^ k / l ^ (k + 1) ∧
        s ^ k - s ^ k / l ^ (k + 1) ≤ N * (l - 1) * s ^ k := by
      intro k hk
      have hsk : 0 ≤ s ^ k := pow_nonneg hs0 _
      have hb : 1 - ((k + 1 : ℕ) : ℝ) * (l - 1) ≤ (l ^ (k + 1))⁻¹ := by
        have h1 := one_add_mul_le_pow (a := l⁻¹ - 1) (by have := inv_nonneg.2 hl0.le; linarith) (k + 1)
        rw [add_sub_cancel, inv_pow] at h1
        have h2 : 1 - l⁻¹ ≤ l - 1 := by
          have h3 := mul_le_mul_of_nonneg_left hl (sq_nonneg (l - 1))
          have e : (l - 1) - (1 - l⁻¹) = (l - 1) ^ 2 * l⁻¹ := by
            field_simp
          have h4 : 0 ≤ (l - 1) ^ 2 * l⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.2 hl0.le)
          linarith
        have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (k + 1))
        nlinarith
      have hle : (l ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
      have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Finset.mem_range.1 hk
      have h6 := mul_le_mul_of_nonneg_right hkN (sub_nonneg.2 hl)
      rw [div_eq_mul_inv]
      constructor
      · nlinarith
      · have h7 : 1 - (l ^ (k + 1))⁻¹ ≤ N * (l - 1) := by linarith
        have h8 := mul_le_mul_of_nonneg_left h7 hsk
        linarith
    simp only [hP, hQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine ⟨Finset.sum_nonneg fun k h => mul_nonneg (hk k h).1 (hSk k x y), ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k h => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk k h).2 (hSk k x y)
  · rw [hPc, hQc]
    conv_lhs => rw [e1, el]
    abel
  · rw [hQc, eq_sub_iff_add_eq]
    exact e1.symm
  · rw [Matrix.sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpow 1 le_rfl K₁ hn1 x y) (hpow l hl Kl hnl x y))

end QD.M9Mixed
