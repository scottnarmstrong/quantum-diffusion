module

public import QD.Proofs.M9Removal.Core
public import QD.Lib.Semicircle
public import QD.Lib.PropagationShared
public import QD.Statements.M9.M9Removal
public import QD.Lib.Walk
public import QD.Lib.WalkKernelReal
public import QD.Lib.ShiftedImPos
public import QD.Lib.ProfileAnti
public import QD.Lib.PositiveUnique
public import QD.Lib.PosSemidefShift

/-!
# Removing a correction: the parameters (proof of Lemma 14.17)

The scalar shift and the powers of `W = J^{γ₁/1000}` used to instantiate the deterministic theorem.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Removal

/-- Powers of `X` below the exponent of `W = (X^B)^c`. -/
lemma rpow_le_W {X B c e : ℝ} (hX : 1 ≤ X) (he : e ≤ B * c) : X ^ e ≤ (X ^ B) ^ c := by
  rw [← Real.rpow_mul (zero_le_one.trans hX)]
  exact Real.rpow_le_rpow_of_exponent_le hX he

/-- A natural power of a real power. -/
lemma rpow_pow' {J c : ℝ} (hJ : 0 < J) (n : ℕ) : (J ^ c) ^ n = J ^ ((n : ℝ) * c) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le, mul_comm]

/-- The powers of `W = J^{γ₁/1000}` against the bounds of (14.28). -/
lemma W_bounds {J γ₁ : ℝ} (hJ : 1 ≤ J) (hg0 : 0 < γ₁) (hg1 : γ₁ ≤ 1) :
    (J ^ (γ₁ / 1000)) ^ 36 ≤ J ^ γ₁ ∧ J ^ (-γ₁) ≤ ((J ^ (γ₁ / 1000)) ^ 9)⁻¹ ∧
      (J ^ (γ₁ / 1000)) ^ 91 * √J ≤ J ^ (1 / 2 + γ₁) ∧ (J ^ (γ₁ / 1000)) ^ 128 / √J ≤ J ^ (-1 / 2 + γ₁) ∧
      (J ^ (γ₁ / 1000)) ^ 200 ≤ √J ∧ J ^ (-6 * γ₁) * (J ^ (γ₁ / 1000)) ^ 200 ≤ 1 ∧
      J ^ (γ₁ / 10 ^ 5) ≤ J ^ (γ₁ / 1000) ∧ 1 / J ^ (γ₁ / 1000) ≤ J ^ (-(γ₁ / 10 ^ 5)) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hs : √J = J ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow J
  simp only [rpow_pow' hJ0, hs]
  push_cast
  refine ⟨Real.rpow_le_rpow_of_exponent_le hJ (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_neg hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  · rw [← Real.rpow_add hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  · rw [← Real.rpow_sub hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  · rw [← Real.rpow_add hJ0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  · rw [one_div, ← Real.rpow_neg hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)

/-- The scalar shift `z_* = E + iJ^{-10} + J^{-2} m_sc(E + iJ^{-10})` in the bulk: `Im z_* ∈ [τ/W, 2τ]` and `|E - z_*| ≤ 2τ`. -/
lemma shift_bounds {J E A W : ℝ} (hJ : 1 ≤ J) (hE : |E| ≤ A) (hA : A < 2) (hW1 : 1 ≤ W)
    (hc : 64 ≤ (4 - A ^ 2) * W) :
    J ^ (-2 : ℝ) / W ≤ (scalarShift J E).im ∧ (scalarShift J E).im ≤ 2 * J ^ (-2 : ℝ) ∧
      ‖(E : ℂ) - scalarShift J E‖ ≤ 2 * J ^ (-2 : ℝ) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hW0 : 0 < W := one_pos.trans_le hW1
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have h10 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have h2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have h102 : J ^ (-10 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  have h101 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hwim : w.im = J ^ (-10 : ℝ) := by
    simp only [hw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
  have hwre : w.re = E := by
    simp only [hw, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  have hw0 : 0 < w.im := hwim ▸ h10
  have hm := QD.Lib.PropagationShared.im_scStieltjes_pos' hw0
  obtain ⟨hroot, hm1⟩ := QD.Lib.Semicircle.scStieltjes_equation hw0
  have hrb := (QD.Lib.Semicircle.root_bounds hroot (by rwa [hwre]) hA
    (by rw [hwim, abs_of_pos h10]; exact h101) (mul_nonneg hw0.le hm.le) hm.ne').2.2
  have hmW : 1 / W ≤ (scStieltjes w).im := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hm.le (le_trans ?_ hrb)
    have h1 : (1 / W) ^ 2 ≤ 1 / W := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ hW1 hW0.le)
    refine h1.trans ?_
    rw [div_le_div_iff₀ hW0 (by norm_num), one_mul]
    exact hc
  have hmle : (scStieltjes w).im ≤ 1 := (Complex.im_le_norm _).trans hm1.le
  have e : scalarShift J E = w + ((J ^ (-2 : ℝ) : ℝ) : ℂ) * scStieltjes w := by rw [hw]; rfl
  have him : (scalarShift J E).im = J ^ (-10 : ℝ) + J ^ (-2 : ℝ) * (scStieltjes w).im := by
    rw [e, Complex.add_im, Complex.im_ofReal_mul, hwim]
  refine ⟨?_, ?_, ?_⟩
  · rw [him]
    have : J ^ (-2 : ℝ) / W ≤ J ^ (-2 : ℝ) * (scStieltjes w).im := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hmW h2.le
    linarith
  · rw [him]
    have : J ^ (-2 : ℝ) * (scStieltjes w).im ≤ J ^ (-2 : ℝ) := mul_le_of_le_one_right h2.le hmle
    linarith
  · have e2 : (E : ℂ) - scalarShift J E =
        -(Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) + ((J ^ (-2 : ℝ) : ℝ) : ℂ) * scStieltjes w) := by
      rw [e, hw]; ring
    rw [e2, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h10.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h2.le]
    have : J ^ (-2 : ℝ) * ‖scStieltjes w‖ ≤ J ^ (-2 : ℝ) := mul_le_of_le_one_right h2.le hm1.le
    linarith

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The facts on a correction used by Steps 1-2. -/
lemma corr_facts {Bs Jm : ℝ} {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsSmallCorrection Bs Jm V) :
    (∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ blockSupport V ∧ y.1 ∈ blockSupport V) ∧
      (∀ x y : Λ, block V x y ≠ 0 → supDist x.1 y.1 ≤ 1) ∧ ‖V‖ ≤ 2 * Jm ∧
      ((blockSupport V).card : ℝ) ≤ Jm ^ Bs := by
  refine ⟨fun x y h => ⟨?_, ?_⟩, fun x y h => ?_, hV.2.2.2.2, hV.2.2.2.1⟩
  · simp only [blockSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, ⟨y, Or.inl h⟩, rfl⟩
  · simp only [blockSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, ⟨x, Or.inr h⟩, rfl⟩
  · by_cases hxy : x = y
    · subst hxy
      simp [supDist]
    by_cases hb : IsNNBond x.1 y.1
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.single_le_sum (f := fun j => (x.1 j - y.1 j).natAbs) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
      exact this.trans_eq hb
    · exact absurd (hV.2.1 x y hxy hb) h

/-- The time and the step: `1 - s_J = τ = J^{-2}`, `(1 - s_J)J² = 1`, `0 ≤ s_J`. -/
lemma time_facts {J : ℝ} (hJ : 1 ≤ J) :
    1 - timeOf J = tauOf J ∧ (1 - timeOf J) * J ^ 2 = 1 ∧ 0 ≤ timeOf J ∧ timeOf J ≤ 1 := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have h1 : 1 - timeOf J = J ^ (-2 : ℝ) := by rw [timeOf]; ring
  have h2 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have h3 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1, Real.rpow_neg hJ0.le, Real.rpow_two, inv_mul_cancel₀ (by positivity)]
  · rw [timeOf]; linarith
  · rw [timeOf]; linarith

/-- The lower bound `Im g̃ ≥ (C_𝖾 + 8J₋³)⁻¹` from the excess bound (G2) on a box of side `ℓ_{J₋}` around each site. -/
lemma box_im_lower (hM : 0 < M) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH' : H'.IsHermitian) {S : Matrix Λ Λ ℝ}
    {s E Jm Cemp a' : ℝ} {gt : Λ → ℂ} {a : Fin 3 → ℤ} {n : ℕ} (hΛ : Λ = cube a n) (hJm : 1 ≤ Jm)
    (hn : ellOf Jm ≤ n) (hpb : IsPositiveBranch H' S s E gt)
    (hbox : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → ExcessesAtMost Cemp a' Q (shiftedResolvent H' S s E gt) gt)
    (ha' : a' ≤ 1) (x : Λ) : (Cemp + 8 * Jm ^ 3)⁻¹ ≤ (gt x).im := by
  have him : 0 < (gt x).im := by
    refine QD.Lib.ShiftedImPos.im_pos_of_solvesShifted hH' hM hpb.2.1 (fun y => ?_) x
    rw [Complex.ofReal_im, zero_add]
    exact mul_pos (sub_pos.2 hpb.1) (hpb.2.2.1 y)
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  have hpos : 0 < Jm ^ Numbers.cellExp := Real.rpow_pos_of_pos (one_pos.trans_le hJm) _
  have hℓ1 : 1 ≤ ellOf Jm := Nat.ceil_pos.2 hpos
  obtain ⟨Q, hQΛ, hxQ, hQbox, hQcard⟩ := exists_box_in_cube hℓ1 hn hx
  have hQ' : Q ⊆ Λ := hΛ ▸ hQΛ
  have hEx := (hbox Q hQ' hQbox).2
  have hf : ((gt x).im)⁻¹ ≤ Cemp + (Q.card : ℝ) ^ (1 / 1000 : ℝ) * max a' 0 :=
    le_of_excessNorm_le (f := fun x => ((gt x).im)⁻¹) (le_max_right _ _) (hEx.trans (le_max_left _ _)) hxQ
  have hℓ : (ellOf Jm : ℝ) ≤ 2 * Jm := by
    have h1 := Nat.ceil_lt_add_one hpos.le
    have h2 : Jm ^ Numbers.cellExp ≤ Jm := by
      have := Real.rpow_le_rpow_of_exponent_le hJm (by norm_num [Numbers.cellExp] : Numbers.cellExp ≤ 1)
      rwa [Real.rpow_one] at this
    have h3 : (ellOf Jm : ℝ) < Jm ^ Numbers.cellExp + 1 := h1
    linarith
  have hcard1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hxQ⟩
  have hc1 : (Q.card : ℝ) ^ (1 / 1000 : ℝ) ≤ Q.card := by
    have := Real.rpow_le_rpow_of_exponent_le hcard1 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hc2 : (Q.card : ℝ) ≤ 8 * Jm ^ 3 := by
    rw [hQcard, Nat.cast_pow]
    calc (ellOf Jm : ℝ) ^ 3 ≤ (2 * Jm) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ 3
      _ = 8 * Jm ^ 3 := by ring
  have hm : max a' 0 ≤ 1 := max_le ha' zero_le_one
  have h4 : (Q.card : ℝ) ^ (1 / 1000 : ℝ) * max a' 0 ≤ 8 * Jm ^ 3 :=
    (mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) hm).trans (hc1.trans hc2)
  exact inv_le_of_inv_le₀ him (hf.trans (by linarith))

/-- The smallness of `θ₀ = C_cor((J₋/J)² + J₋^{-0.1}) + 8τ/(4 - A²)`. -/
lemma theta_small {Jm B Ccor A : ℝ} (hJm : 1 ≤ Jm) (hB : 2 ≤ B) (hA : 0 < 4 - A ^ 2)
    (hsm : (2 * |Ccor| + 8 / (4 - A ^ 2)) * Jm ^ (-0.1 : ℝ) ≤ 1 / 4) :
    Ccor * ((Jm / Jm ^ B) ^ 2 + Jm ^ (-0.1 : ℝ)) + (Jm ^ B) ^ (-2 : ℝ) * (8 / (4 - A ^ 2)) ≤ 1 / 4 := by
  have hJm0 : 0 < Jm := one_pos.trans_le hJm
  have hu0 : 0 ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_nonneg hJm0.le _
  have hJB : Jm ^ 2 ≤ Jm ^ B := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hJm hB
  have hr0 : 0 ≤ Jm / Jm ^ B := div_nonneg hJm0.le (Real.rpow_nonneg hJm0.le _)
  have hr1 : Jm / Jm ^ B ≤ Jm ^ (-0.1 : ℝ) := by
    have h1 : Jm / Jm ^ B ≤ Jm / Jm ^ 2 := div_le_div_of_nonneg_left hJm0.le (by positivity) hJB
    have h2 : Jm / Jm ^ 2 = Jm ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, sq, div_mul_eq_div_div, div_self hJm0.ne', one_div]
    have h3 : Jm ^ (-1 : ℝ) ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJm (by norm_num)
    linarith
  have hr2 : (Jm / Jm ^ B) ^ 2 ≤ Jm ^ (-0.1 : ℝ) := by
    have h1 : Jm / Jm ^ B ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hJm0 _)]
      have : Jm ≤ Jm ^ 2 := by nlinarith
      linarith
    calc (Jm / Jm ^ B) ^ 2 = (Jm / Jm ^ B) * (Jm / Jm ^ B) := sq _
      _ ≤ 1 * (Jm / Jm ^ B) := mul_le_mul_of_nonneg_right h1 hr0
      _ ≤ Jm ^ (-0.1 : ℝ) := by rw [one_mul]; exact hr1
  have hτ : (Jm ^ B) ^ (-2 : ℝ) ≤ Jm ^ (-0.1 : ℝ) := by
    rw [← Real.rpow_mul hJm0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJm (by linarith)
  have hX0 : 0 ≤ (Jm / Jm ^ B) ^ 2 + Jm ^ (-0.1 : ℝ) := add_nonneg (sq_nonneg _) hu0
  have h8 : 0 ≤ 8 / (4 - A ^ 2) := div_nonneg (by norm_num) hA.le
  calc Ccor * ((Jm / Jm ^ B) ^ 2 + Jm ^ (-0.1 : ℝ)) + (Jm ^ B) ^ (-2 : ℝ) * (8 / (4 - A ^ 2))
      ≤ |Ccor| * (2 * Jm ^ (-0.1 : ℝ)) + Jm ^ (-0.1 : ℝ) * (8 / (4 - A ^ 2)) := by
        refine add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self _) hX0).trans ?_)
          (mul_le_mul_of_nonneg_right hτ h8)
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = (2 * |Ccor| + 8 / (4 - A ^ 2)) * Jm ^ (-0.1 : ℝ) := by ring
    _ ≤ 1 / 4 := hsm

/-- The support size and its powers are below `W = (J₋^B)^c`. -/
lemma card_pow_le {N Jm Bs q B c : ℝ} (hJm : 3 ≤ Jm) (hN0 : 0 ≤ N) (hN : N ≤ Jm ^ Bs) (hBs : 0 ≤ Bs) (hq : 0 ≤ q)
    (hexp : 10 ^ 4 * (Bs + 100) * (q + 100) ≤ B * c) :
    N ≤ (Jm ^ B) ^ c ∧ (1 + 2 * N) ^ ((q + 1) / 2) ≤ (Jm ^ B) ^ c ∧ N ^ ((q + 1) / 2) ≤ (Jm ^ B) ^ c := by
  have hJm1 : 1 ≤ Jm := by linarith
  have hJm0 : 0 < Jm := by linarith
  have key : ∀ e, e ≤ 10 ^ 4 * (Bs + 100) * (q + 100) → Jm ^ e ≤ (Jm ^ B) ^ c := fun e he =>
    rpow_le_W hJm1 (he.trans hexp)
  have hq1 : 0 ≤ (q + 1) / 2 := by linarith
  have hJs1 : 1 ≤ Jm ^ Bs := Real.one_le_rpow hJm1 hBs
  refine ⟨hN.trans (key Bs (by nlinarith)), ?_, ?_⟩
  · have h1 : 1 + 2 * N ≤ Jm ^ (Bs + 1) := by
      rw [Real.rpow_add_one hJm0.ne']
      nlinarith
    calc (1 + 2 * N) ^ ((q + 1) / 2) ≤ (Jm ^ (Bs + 1)) ^ ((q + 1) / 2) :=
          Real.rpow_le_rpow (by linarith) h1 hq1
      _ = Jm ^ ((Bs + 1) * ((q + 1) / 2)) := (Real.rpow_mul hJm0.le _ _).symm
      _ ≤ (Jm ^ B) ^ c := key _ (by nlinarith)
  · calc N ^ ((q + 1) / 2) ≤ (Jm ^ Bs) ^ ((q + 1) / 2) := Real.rpow_le_rpow hN0 hN hq1
      _ = Jm ^ (Bs * ((q + 1) / 2)) := (Real.rpow_mul hJm0.le _ _).symm
      _ ≤ (Jm ^ B) ^ c := key _ (by nlinarith)

/-- **Lemma 14.17 with the parameters fixed**: the hypotheses of `core` from those of the statement, with
`W = J^{γ₁/1000}`. -/
theorem main_core (hM : 0 < M) {c : Cond} (hc0 : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gt : Λ → ℂ} {a : Fin 3 → ℤ}
    {E J Jm B γ γ₁ Cpr qMid q₁ Cemp Ccor Bs A Cp a' : ℝ} (hΛ : Λ = cube a ⌈J ^ (80 : ℝ)⌉₊)
    (hJdef : J = Jm ^ B) (hγ : γ = γ₁ / 10 ^ 5) (hH : H.IsHermitian)
    (hJm : 10 ^ 4 ≤ Jm) (hB : 2 ≤ B) (hexp : 10 ^ 4 * (Bs + 100) * (qMid + 100) ≤ B * (γ₁ / 1000))
    (hBs : 0 ≤ Bs) (hq : 40 ≤ qMid) (hqq : qMid ≤ q₁) (hγ0 : 0 < γ₁) (hγ1 : γ₁ ≤ 1)
    (hC1 : 1 ≤ Cpr) (hCq : Cpr * qMid ≤ Jm) (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ Jm) (hCe0 : 0 ≤ Cemp)
    (hCe : Cemp ≤ Jm) (hE : |E| ≤ A) (hA : A < 2) (hAJ : 64 ≤ (4 - A ^ 2) * Jm)
    (hsm : (2 * |Ccor| + 8 / (4 - A ^ 2)) * Jm ^ (-0.1 : ℝ) ≤ 1 / 4) (ha' : a' ≤ 1)
    (hprod : ∀ x u y : Fin 3 → ℤ, profile Cpr qMid J x u * profile Cpr qMid J u y ≤
      Cp * profile Cpr qMid J x y * (profile Cpr qMid J x u + profile Cpr qMid J u y))
    (hDir : ∀ x : Λ, (∀ y : Λ, matOpNorm (block (scalarResolvent J E H) x y) ≤ J ^ γ) ∧
      Matrix.PosSemidef (block (matImPart (scalarResolvent J E H)) x x - ((J ^ (-γ) : ℝ) : ℂ) • 1))
    (hV : IsSmallCorrection Bs Jm V) (hpb : IsPositiveBranch (H - V) (walkMatrix c Λ) (timeOf J) E gt)
    (hXpp : tauOf J * matOpNorm (twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
      (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) -
      walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤
        Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)))
    (hKt : ∀ x y : Λ, matOpNorm (block (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) x y) ≤
      Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1)
    (hbox : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q →
      ExcessesAtMost Cemp a' Q (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) gt) :
    (∃ g : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g) ∧
    ∀ g : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
      (∀ x y : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤
        J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) -
        ((J ^ (-γ₁) : ℝ) : ℂ) • 1)) ∧
      Real.sqrt (∑ x : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x -
        block (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) x x) ^ 2) ≤ J ^ (1 / 2 + γ₁) ∧
      tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ -
        twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
          (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)ᴴ) ≤ J ^ (-1 / 2 + γ₁) ∧
      tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
        twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
          (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)) ≤ J ^ (-1 / 2 + γ₁) ∧
      Matrix.PosSemidef (matImPart (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
        ((J ^ (-6 * γ₁) : ℝ) : ℂ) • matImPart (scalarResolvent J E H)) := by
  subst hγ
  have hJm1 : 1 ≤ Jm := by linarith only [hJm]
  have hJm0 : 0 < Jm := by linarith only [hJm]
  have hJ1 : 1 ≤ J := hJdef ▸ Real.one_le_rpow hJm1 (by linarith only [hB])
  have hJ0 : 0 < J := by linarith only [hJ1]
  obtain ⟨hτeq, hτJ, hs0, hs1⟩ := time_facts hJ1
  have hXW : ∀ e, e ≤ B * (γ₁ / 1000) → Jm ^ e ≤ J ^ (γ₁ / 1000) := fun e he => hJdef ▸ rpow_le_W hJm1 he
  have hbig : (10 ^ 8 : ℝ) ≤ B * (γ₁ / 1000) := by
    have h1 : (100 : ℝ) ≤ Bs + 100 := by linarith only [hBs]
    have h2 : (140 : ℝ) ≤ qMid + 100 := by linarith only [hq]
    have h3 : (10 ^ 4 : ℝ) * 100 * 140 ≤ 10 ^ 4 * (Bs + 100) * (qMid + 100) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by norm_num) (by positivity)
    linarith only [h3, hexp]
  have hJmW : Jm ≤ J ^ (γ₁ / 1000) := by
    have := hXW 1 (by linarith only [hbig])
    rwa [Real.rpow_one] at this
  have hW : 10 ^ 4 ≤ J ^ (γ₁ / 1000) := hJm.trans hJmW
  have hW1 : 1 ≤ J ^ (γ₁ / 1000) := by linarith only [hW]
  obtain ⟨hb36, hb9, hb91, hb128, hJW, ht, hκ, hlam⟩ := W_bounds hJ1 hγ0 hγ1
  have h4A : 0 < 4 - A ^ 2 := by
    have h0 : 0 ≤ A := (abs_nonneg E).trans hE
    nlinarith only [h0, hA]
  have hAW : 64 ≤ (4 - A ^ 2) * J ^ (γ₁ / 1000) := hAJ.trans (mul_le_mul_of_nonneg_left hJmW h4A.le)
  have hτ' : J ^ (-2 : ℝ) = 1 - timeOf J := by rw [hτeq]; rfl
  obtain ⟨hz0lo, hz0hi, hz0E⟩ := shift_bounds hJ1 hE hA hW1 hAW
  rw [hτ'] at hz0lo hz0hi hz0E
  obtain ⟨hVA, hVr, hv, hN⟩ := corr_facts hV
  obtain ⟨hNW, hNe1, hNe2⟩ := card_pow_le (by linarith only [hJm]) (Nat.cast_nonneg _) hN hBs (by linarith only [hq]) hexp
  rw [← hJdef] at hNW hNe1 hNe2
  have hHV : (H - V).IsHermitian := hH.sub hV.1
  have hn : ellOf Jm ≤ ⌈J ^ (80 : ℝ)⌉₊ := by
    refine Nat.ceil_mono ?_
    rw [hJdef]
    exact rpow_le_W hJm1 (by norm_num [Numbers.cellExp]; linarith only [hB])
  have hgtim := box_im_lower hM hHV hΛ hJm1 hn hpb hbox ha'
  have hD₀ : 0 < Cemp + 8 * Jm ^ 3 := by positivity
  have hD₀W : Cemp + 8 * Jm ^ 3 ≤ J ^ (γ₁ / 1000) := by
    have h3 : 0 ≤ Jm ^ 3 := by positivity
    have h8 : 8 * Jm ^ 3 ≤ Jm ^ 4 := by
      rw [pow_succ, mul_comm 8]
      exact mul_le_mul_of_nonneg_left (by linarith only [hJm]) h3
    have h14 : Jm ≤ Jm ^ 4 := le_self_pow₀ hJm1 (by norm_num)
    have h45 : 2 * Jm ^ 4 ≤ Jm ^ 5 := by
      rw [pow_succ, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith only [hJm]) (by positivity)
    have h5 : Jm ^ 5 ≤ J ^ (γ₁ / 1000) := by
      have := hXW 5 (by linarith only [hbig])
      rwa [(by norm_num : (5 : ℝ) = ((5 : ℕ) : ℝ)), Real.rpow_natCast] at this
    linarith only [h8, h14, h45, h5, hCe]
  have hKtW : Jm ^ (25 : ℝ) ≤ J ^ (γ₁ / 1000) := hXW 25 (by linarith only [hbig])
  have hKt' : ∀ x y : Λ, ‖block (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) x y‖ ≤
      Jm ^ (25 : ℝ) * profile Cpr qMid J x.1 y.1 := fun x y =>
    (hKt x y).trans (mul_le_mul_of_nonneg_left
      (QD.Lib.ProfileAnti.profile_anti (by linarith only [hC1]) hJ0 (by linarith only [hq]) hqq _ _)
      (Real.rpow_nonneg hJm0.le _))
  have hvW : 2 * Jm ≤ J ^ (γ₁ / 1000) := by
    have h2 : 2 * Jm ≤ Jm ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith only [hJm]
    exact h2.trans (hXW 2 (by linarith only [hbig]))
  have hL : 1 ≤ Cpr * qMid * J :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 (by linarith only [hq])) hJ1
  have hK := QD.Lib.WalkKernelReal.norm_walkKernel_real_le (Λ := Λ) hE hA hc0 hdeg hs0 hs1
  have hθ : (1 - timeOf J) * ‖twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
      (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)‖ ≤
      Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) + J ^ (-2 : ℝ) * (8 / (4 - A ^ 2)) := by
    have h1 := norm_sub_norm_le (twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
      (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt))
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E))
    have hτ0 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJ0.le _
    rw [← hτ']
    have h2 := mul_le_mul_of_nonneg_left h1 hτ0
    have h3 := mul_le_mul_of_nonneg_left hK hτ0
    have h5 : J ^ (-2 : ℝ) * ‖twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
        (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤
        Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) := hXpp
    rw [mul_sub] at h2
    linarith only [h2, h3, h5]
  have hθ₀ := theta_small hJm1 hB h4A hsm
  rw [← hJdef] at hθ₀
  have hSn : ‖cplx (walkMatrix c Λ)‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _
    QD.Lib.Walk.walkMatrix_symm (QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg) QD.Lib.Walk.walkMatrix_row_sum
  have hcore := core hM hH hJ1 hτJ (QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg)
    (QD.Lib.Walk.half_le_walkMatrix_diag hc0 hdeg) QD.Lib.Walk.walkMatrix_row_sum hSn
    (by linarith only [hC1]) hq hL (hCq.trans hJmW) hCp0 (hCp.trans hJmW) hprod
    hz0lo hz0hi hz0E (Real.rpow_nonneg hJ0.le _) hκ (fun x y => (hDir x).1 y) hlam (fun x => (hDir x).2) hpb.2.1 hD₀
    hD₀W hgtim (Real.rpow_nonneg hJm0.le _) hKtW hKt' hVA hVr hv hvW hNW hNe1 hNe2 hθ hθ₀ hW hJW
    (Real.rpow_pos_of_pos hJ0 _) ht
  obtain ⟨g, hg, hb1, hb2, hb3, hb4, hb5, hb6⟩ := hcore
  refine ⟨⟨g, hg⟩, fun g' hg' => ?_⟩
  obtain rfl : g = g' := QD.Lib.PositiveUnique.positiveBranch_unique hM hH hc0 hdeg hs0 hg hg'
  refine ⟨fun x y => (hb1 x y).trans (mul_le_mul_of_nonneg_right hb36
    (QD.Lib.M9RemovalProfile.profile_pos (one_pos.trans_le hL) _ _).le),
    fun x => QD.Lib.PosSemidefShift.posSemidef_sub_smul_of_le (hb2 x) hb9, hb3.trans hb91, ?_, ?_, hb6⟩
  · rw [← hτeq]; exact hb4.trans hb128
  · rw [← hτeq]; exact hb5.trans hb128

end QD.M9Removal
