module

public import QD.Statements.M1.M1Majorization
public import QD.Defs.M13.RowsEvent
public import QD.Lib.Walk
public import QD.Lib.DiagonalBound

/-!
# Lemma 18.6, Step 1: the absolute row and column sums of `X̄₁`

"apply Lemma 5.7 from `s_b` to time one. By Cauchy–Schwarz in (5.23) each absolute row sum of `X̄₁` is
at most the geometric mean of the corresponding sums for the two conjugate pairs, which are `η^{-1}` times imaginary traces at
`s_b`." Here: by `√(ab) ≤ (a + b)/2`, every absolute row and column sum of `X̄₁` is at most `G/η` when the imaginary parts of both
trace fields at `s_b` are at most `G`.

Also the two facts on normalized traces used to bound those imaginary parts: `‖⟨Z⟩ₓ‖ ≤ ‖Z_{xx}‖` and `Im⟨G⟩ₓ ≤ R` when
`Im G_{xx} ⪯ R`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.RowsTestCore

open QD.M13 (signedRes)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The imaginary part of a normalized site trace is at most `R` when `Im G_{xx} ⪯ R`. -/
lemma im_siteTrace_le (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) {R : ℝ}
    (h : Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G x x))) : (siteTrace G x).im ≤ R := by
  have hd : ∀ a, (G (x, a) (x, a)).im ≤ R := fun a => by
    have h0 := h.diag_nonneg (i := a)
    rw [Complex.nonneg_iff] at h0
    have e : ((((R : ℝ) : ℂ) • 1 - matImPart (block G x x)) a a).re = R - (G (x, a) (x, a)).im := by
      rw [Matrix.sub_apply, Complex.sub_re, QD.Lib.DiagonalBound.re_matImPart_diag]
      simp [block]
    linarith [h0.1]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold siteTrace
  rw [show ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_sum]
  calc (M : ℝ)⁻¹ * ∑ a : Fin M, (G (x, a) (x, a)).im ≤ (M : ℝ)⁻¹ * ∑ _a : Fin M, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hd a) (inv_nonneg.2 hM'.le)
    _ = R := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

lemma signedRes_not (up : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    signedRes (!up) G = (signedRes up G)ᴴ := by
  cases up <;> simp [signedRes]

lemma sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (a - b)]⟩

/-- **The absolute row and column sums of `X̄₁`** (proof of Lemma 18.6), from Lemma 5.7 at `s' = 1`. -/
theorem xbar_sums (hMaj : QD.M1Majorization.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hΛ : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {η s : ℝ} (hη : 0 < η) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im = η) (hz₂ : z₂.im = η) {g₁ g₂ : Λ → ℂ}
    (hg₁ : IsUpperSolution H (walkMatrix c Λ) s z₁ g₁) (hg₂ : IsUpperSolution H (walkMatrix c Λ) s z₂ g₂)
    (up₁ up₂ : Bool) {Gm : ℝ} (hG₁ : ∀ x, (g₁ x).im ≤ Gm) (hG₂ : ∀ x, (g₂ x).im ≤ Gm) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (signedRes up₂ (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂))
      (signedRes up₁ (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁)) * cplx (walkMatrix c Λ))) ∧
    (∀ x, ∑ y, ‖continuation (walkMatrix c Λ) (1 - s) (twoRes (signedRes up₂ (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂))
      (signedRes up₁ (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁))) x y‖ ≤ Gm / η) ∧
    (∀ y, ∑ x, ‖continuation (walkMatrix c Λ) (1 - s) (twoRes (signedRes up₂ (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂))
      (signedRes up₁ (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁))) x y‖ ≤ Gm / η) := by
  have e₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := Complex.ext rfl hz₁.symm
  have e₂ : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl hz₂.symm
  have b₁ : IsUpperSolution H (walkMatrix c Λ) s ⟨z₁.re, η⟩ g₁ := e₁ ▸ hg₁
  have b₂ : IsUpperSolution H (walkMatrix c Λ) s ⟨z₂.re, η⟩ g₂ := e₂ ▸ hg₂
  have hA := hMaj cstar hc0 hc1 Λ hΛ c hc hdeg M hM H hH η hη.le s 1 hs0 hs1 le_rfl (by linarith) z₂.re z₁.re up₂ up₁
    g₂ g₁ (Or.inl ⟨hη, b₂⟩) (Or.inl ⟨hη, b₁⟩)
  have hB := hMaj cstar hc0 hc1 Λ hΛ c hc hdeg M hM H hH η hη.le s 1 hs0 hs1 le_rfl (by linarith) z₁.re z₂.re (!up₁) up₂
    g₁ g₂ (Or.inl ⟨hη, b₁⟩) (Or.inl ⟨hη, b₂⟩)
  dsimp only at hA hB
  rw [e₁, e₂] at hA hB
  obtain ⟨hu, -, -, hpos, hle, hsum⟩ := hA
  obtain ⟨-, -, -, hposB, -, hsumB⟩ := hB
  obtain ⟨hr₂, hc₂⟩ := hsum rfl hη
  obtain ⟨hr₁, hc₁⟩ := hsumB rfl hη
  set S := walkMatrix c Λ
  set G₁ := signedRes up₁ (shiftedResolvent H S s z₁ g₁)
  set G₂ := signedRes up₂ (shiftedResolvent H S s z₂ g₂)
  have eG₁ : (if up₁ then shiftedResolvent H S s z₁ g₁ else (shiftedResolvent H S s z₁ g₁)ᴴ) = G₁ := rfl
  have eG₂ : (if up₂ then shiftedResolvent H S s z₂ g₂ else (shiftedResolvent H S s z₂ g₂)ᴴ) = G₂ := rfl
  have eG₁' : (if (!up₁) = true then shiftedResolvent H S s z₁ g₁ else (shiftedResolvent H S s z₁ g₁)ᴴ) = G₁ᴴ :=
    signedRes_not up₁ _
  simp only [eG₁, eG₂, eG₁', Matrix.conjTranspose_conjTranspose] at hu hpos hle hr₂ hc₂ hr₁ hc₁ hposB
  have h1s : ((1 : ℝ) - s) = 1 - s := rfl
  set Y := continuation S (1 - s) (twoRes G₂ G₁)
  set Y₂ := continuation S (1 - s) (twoRes G₂ G₂ᴴ)
  set Y₁ := continuation S (1 - s) (twoRes G₁ᴴ G₁)
  have hentry : ∀ x y, ‖Y x y‖ ≤ ((Y₂ x y).re + (Y₁ x y).re) / 2 := fun x y =>
    (hle x y).trans (sqrt_mul_le_half_add (hpos x y).2.1 (hpos x y).2.2.2)
  have hGη : ∀ x, ((g₂ x).im / η + (g₁ x).im / η) / 2 ≤ Gm / η := fun x => by
    rw [← add_div, div_div, div_le_div_iff₀ (by positivity) hη]
    nlinarith [hG₁ x, hG₂ x]
  refine ⟨hu, fun x => ?_, fun y => ?_⟩
  · refine (Finset.sum_le_sum fun y _ => hentry x y).trans (le_of_eq_of_le ?_ (hGη x))
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, hr₂ x, hr₁ x,
      Complex.ofReal_re, Complex.ofReal_re]
  · refine (Finset.sum_le_sum fun x _ => hentry x y).trans (le_of_eq_of_le ?_ (hGη y))
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, hc₂ y, hc₁ y,
      Complex.ofReal_re, Complex.ofReal_re]

end QD.Lib.RowsTestCore
