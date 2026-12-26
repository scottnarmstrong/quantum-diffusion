module

public import QD.Proofs.Continuation.Spectral
public import QD.Proofs.Continuation.OppAlg

/-!
# Symbols for opposite signs (proof of Lemma 5.10, proof of Proposition 5.9)

In the eigenbasis of `S`, with the symbol bounds (5.8) `c(|Δ| + τ + 1 - u) ≤ |λ - su| ≤ C(|Δ| + τ + 1 - u)`:
`‖K_s‖ ≤ 1/(c(|Δ| + τ))`; the reference comparison matrix `1 - τK_sS` has symbol `(λ - u)/(λ - su)`; its continuation
`Φ_*𝒲_*⁻¹` has symbol `(λ - u)/(λ - s'u)`, bounded by `C/c` times the symbol of `ℰ_{τ'}`; `Υ ⪰ (|Δ| + τ')/(|Δ| + τ)`.
From `‖Υ^{1/2}𝒲⁻¹Υ^{1/2}‖ ≤ C` ((5.39)) follow `‖𝒲⁻¹‖ ≤ C‖Υ⁻¹‖` and the bound on `[𝒲⁻¹]`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.Continuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

section Symbols

variable {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} {m₁ m₂ : ℂ} {ρ c Cy : ℝ}

/-- The walk kernel for opposite signs in the eigenbasis, and its norm. -/
lemma kernel_opp (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ))
    (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) (hc : 0 < c)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → c * (ρ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpos : 0 < ρ + (1 - t)) :
    (∀ k, walkLambda m₁ m₂ - t * μ k ≠ 0) ∧
      walkKernel S t m₁ m₂ = (fc U fun k => (walkLambda m₁ m₂ - t * μ k)⁻¹) ∧
      ‖walkKernel S t m₁ m₂‖ ≤ (c * (ρ + (1 - t)))⁻¹ := by
  have hlow : ∀ k, c * (ρ + (1 - t)) ≤ ‖walkLambda m₁ m₂ - t * μ k‖ := fun k =>
    le_trans (mul_le_mul_of_nonneg_left (by linarith [(hμ k).2]) hc.le) (hsym t (μ k) ht0 ht1 (hμ k).1 (hμ k).2)
  have hne : ∀ k, walkLambda m₁ m₂ - t * μ k ≠ 0 := fun k h => by
    have := hlow k
    rw [h, norm_zero] at this
    nlinarith
  refine ⟨hne, walkKernel_fc hU1 hU2 hS hne, ?_⟩
  rw [walkKernel_fc hU1 hU2 hS hne]
  refine norm_fc_le hU2 (by positivity) fun k => ?_
  rw [norm_inv]
  exact inv_anti₀ (by positivity) (hlow k)

/-- The reference comparison matrix `1 - τK_sS` in the eigenbasis. -/
lemma phiRef_fc (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ)) {s : ℝ}
    (hne : ∀ k, walkLambda m₁ m₂ - s * μ k ≠ 0) :
    1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S) =
      fc U fun k => (walkLambda m₁ m₂ - μ k) / (walkLambda m₁ m₂ - s * μ k) := by
  rw [walkKernel_fc hU1 hU2 hS hne, hS, fc_mul hU1, fc_smul, ← fc_one hU2, fc_sub]
  congr 1
  funext k
  simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hne k]
  push_cast
  ring

/-- The energy form for opposite signs: its symbol lies in `[ρ/(ρ + t), 1]`. -/
lemma energy_bounds {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hpos : 0 < ρ + t) {u : ℝ} (hu1 : u ≤ 1) :
    ρ / (ρ + t) ≤ (1 - u + ρ) / (1 - u + ρ + t) ∧ (1 - u + ρ) / (1 - u + ρ + t) ≤ 1 ∧
      0 ≤ (1 - u + ρ) / (1 - u + ρ + t) := by
  have h1 : 0 < 1 - u + ρ + t := by linarith
  refine ⟨?_, (div_le_one h1).2 (by linarith), div_nonneg (by linarith) h1.le⟩
  rw [div_le_div_iff₀ hpos h1]
  nlinarith

/-- The continuation of the reference comparison matrix, `Φ_*𝒲_*⁻¹`, is bounded in `‖·‖_{τ'}` (Step 1 of
Lemma 5.10 ). -/
lemma gRef_relNorm (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ))
    (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) (hc : 0 < c) (hCy : 0 ≤ Cy) (hρ : 0 ≤ ρ)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      c * (ρ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖ ∧
        ‖walkLambda m₁ m₂ - t * u‖ ≤ Cy * (ρ + (1 - t) + 1 - u))
    {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hss' : s ≤ s') (hs'1 : s' ≤ 1) (hpos : 0 < ρ + (1 - s')) :
    relNorm (energyForm S (1 - s') ρ)
        ((1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S)) *
          (interpW ((1 - s') / (1 - s)) (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S)) 1)⁻¹ * 1) ≤
      ENNReal.ofReal (Cy / c) := by
  set lam := walkLambda m₁ m₂ with hlam
  have hτ : 0 < 1 - s := by linarith
  have hpos' : 0 < ρ + (1 - s) := by linarith
  obtain ⟨hne, -, -⟩ := kernel_opp hU1 hU2 hS hμ hc (fun t u h1 h2 h3 h4 => (hsym t u h1 h2 h3 h4).1) hs0 hs1.le hpos'
  obtain ⟨hne', -, -⟩ := kernel_opp hU1 hU2 hS hμ hc (fun t u h1 h2 h3 h4 => (hsym t u h1 h2 h3 h4).1)
    (hs0.trans hss') hs'1 hpos
  have hW : interpW ((1 - s') / (1 - s)) (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S)) 1 =
      fc U fun k => (lam - s' * μ k) / (lam - s * μ k) := by
    rw [interpW, phiRef_fc hU1 hU2 hS hne, ← fc_one hU2, fc_smul, fc_smul, fc_add]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [eq_div_iff (hne k), add_mul, mul_assoc, div_mul_cancel₀ _ (hne k)]
    have hι : (((1 - s') / (1 - s) : ℝ) : ℂ) * ((1 - s : ℝ) : ℂ) = ((1 - s' : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hτ.ne']
    push_cast at hι ⊢
    linear_combination (μ k : ℂ) * hι
  have hWne : ∀ k, (lam - s' * μ k) / (lam - s * μ k) ≠ 0 := fun k => div_ne_zero (hne' k) (hne k)
  rw [hW, fc_inv hU1 hU2 hWne, phiRef_fc hU1 hU2 hS hne, fc_mul hU1, Matrix.mul_one,
    energyForm_fc hU1 hU2 hS hμ (by linarith)]
  refine relNorm_fc_le (fun k => (energy_bounds hρ (by linarith) (by linarith) (hμ k).2).2.2)
    (div_nonneg hCy hc.le) fun k => ?_
  simp only [Pi.mul_apply, Pi.inv_apply, inv_div]
  rw [div_mul_div_comm, mul_comm (lam - s * μ k) (lam - s' * μ k), mul_div_mul_right _ _ (hne k)]
  have h1 := (hsym 1 (μ k) zero_le_one le_rfl (hμ k).1 (hμ k).2).2
  have h2 := (hsym s' (μ k) (hs0.trans hss') hs'1 (hμ k).1 (hμ k).2).1
  rw [Complex.ofReal_one, one_mul] at h1
  have hd : 0 < 1 - μ k + ρ + (1 - s') := by linarith [(hμ k).2]
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by nlinarith) h2)]
  calc ‖lam - μ k‖ ≤ Cy * (ρ + (1 - 1) + 1 - μ k) := h1
    _ = Cy / c * ((1 - μ k + ρ) / (1 - μ k + ρ + (1 - s'))) * (c * (ρ + (1 - s') + 1 - μ k)) := by
        field_simp
        ring
    _ ≤ Cy / c * ((1 - μ k + ρ) / (1 - μ k + ρ + (1 - s'))) * ‖lam - s' * μ k‖ := by
        refine mul_le_mul_of_nonneg_left h2 (mul_nonneg ?_ ?_)
        · exact div_nonneg hCy hc.le
        · exact div_nonneg (by linarith [(hμ k).2]) hd.le

end Symbols

section Inverse

variable {U : Matrix n n ℂ}

omit [DecidableEq n] in
lemma nv_nonneg (f : n → ℂ) : 0 ≤ nv f := norm_nonneg _

omit [DecidableEq n] in
lemma star_mulVec_dot (A : Matrix n n ℂ) (f w : n → ℂ) : star (A *ᵥ f) ⬝ᵥ w = star f ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma fc_conjTranspose_real (e : n → ℝ) : (fc U fun k => (e k : ℂ))ᴴ = fc U fun k => (e k : ℂ) := by
  have hd : (Matrix.diagonal fun k => (e k : ℂ))ᴴ = Matrix.diagonal fun k => (e k : ℂ) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp
  rw [fc, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd, ← Matrix.mul_assoc]

/-- `ι a b + (1 - ι) A B ≤ √(ι a² + (1 - ι) A²) √(ι b² + (1 - ι) B²)`. -/
lemma cs_two {ι a b A B : ℝ} (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) :
    ι * a * b + (1 - ι) * A * B ≤ √(ι * a ^ 2 + (1 - ι) * A ^ 2) * √(ι * b ^ 2 + (1 - ι) * B ^ 2) := by
  have h1 : 0 ≤ 1 - ι := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have : 0 ≤ ι * (1 - ι) * (a * B - A * b) ^ 2 := by positivity
  nlinarith

/-- The seminorm of `Υ = ι + (1 - ι)ℰ`. -/
lemma qf_ups_sq (hU : U * star U = 1) {e : n → ℝ} (he : ∀ k, 0 ≤ e k) {ι : ℝ} (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (g : n → ℂ) :
    qf (fc U fun k => ((ι + (1 - ι) * e k : ℝ) : ℂ)) g ^ 2 =
      ι * nv g ^ 2 + (1 - ι) * qf (fc U fun k => (e k : ℂ)) g ^ 2 := by
  have h0 : 0 ≤ ∑ k, e k * ‖(star U *ᵥ g) k‖ ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (he k) (sq_nonneg _)
  have h1 : 0 ≤ ∑ k, (ι + (1 - ι) * e k) * ‖(star U *ᵥ g) k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by nlinarith [he k]) (sq_nonneg _)
  have hnv : nv g ^ 2 = ∑ k, ‖(star U *ᵥ g) k‖ ^ 2 := by
    rw [nv, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _), sum_norm_sq_unitary hU]
  rw [qf, qf, re_dot_fc_real, re_dot_fc_real, Real.sq_sqrt h0, hnv, Real.sq_sqrt h1, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The pairing against `Υ`, for `Υ = ι + (1 - ι)ℰ`. -/
lemma dot_ups_le (hU : U * star U = 1) {e : n → ℝ} (he : ∀ k, 0 ≤ e k) {ι a b : ℝ} (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {P Z : Matrix n n ℂ} (hP : ‖P‖ ≤ a)
    (hZ : relNorm (fc U fun k => (e k : ℂ)) Z ≤ ENNReal.ofReal b) (g h : n → ℂ) :
    ‖star g ⬝ᵥ (((ι : ℂ) • P + ((1 - ι : ℝ) : ℂ) • Z) *ᵥ h)‖ ≤
      (a + b) * qf (fc U fun k => ((ι + (1 - ι) * e k : ℝ) : ℂ)) g *
        qf (fc U fun k => ((ι + (1 - ι) * e k : ℝ) : ℂ)) h := by
  have h1ι : 0 ≤ 1 - ι := by linarith
  have hsq : ∀ f, qf (fc U fun k => ((ι + (1 - ι) * e k : ℝ) : ℂ)) f =
      √(ι * nv f ^ 2 + (1 - ι) * qf (fc U fun k => (e k : ℂ)) f ^ 2) := fun f => by
    rw [← qf_ups_sq hU he hι0 hι1, Real.sqrt_sq (qf_nonneg _ _)]
  rw [hsq, hsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  set E := fc U fun k => (e k : ℂ)
  have hP' := (dot_le P g h).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (nv_nonneg g))
    (nv_nonneg h))
  have hZ' := dot_le_of_relNorm hb hZ g h
  calc _ ≤ ‖(ι : ℂ)‖ * ‖star g ⬝ᵥ (P *ᵥ h)‖ + ‖((1 - ι : ℝ) : ℂ)‖ * ‖star g ⬝ᵥ (Z *ᵥ h)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul]
    _ ≤ ι * (a * nv g * nv h) + (1 - ι) * (b * qf E g * qf E h) := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hι0, Real.norm_of_nonneg h1ι]
        exact add_le_add (mul_le_mul_of_nonneg_left hP' hι0) (mul_le_mul_of_nonneg_left hZ' h1ι)
    _ ≤ (a + b) * (ι * nv g * nv h + (1 - ι) * qf E g * qf E h) := by
        have h1 := mul_nonneg hb (mul_nonneg (mul_nonneg hι0 (nv_nonneg g)) (nv_nonneg h))
        have h2 := mul_nonneg ha (mul_nonneg (mul_nonneg h1ι (qf_nonneg E g)) (qf_nonneg E h))
        nlinarith
    _ ≤ _ := by
        rw [mul_assoc (a + b)]
        exact mul_le_mul_of_nonneg_left (cs_two (a := nv g) (b := nv h) (A := qf E g) (B := qf E h) hι0 hι1)
          (add_nonneg ha hb)

/-- From `relNorm Υ⁻¹ 𝒲⁻¹ ≤ C` ((5.39)) to `‖Υ^{1/2} 𝒲⁻¹ b‖ ≤ C ‖Υ^{-1/2} b‖`, on both sides. -/
lemma qf_inv_le (hU1 : star U * U = 1) (hU2 : U * star U = 1) {υ : n → ℝ} (hυ : ∀ k, 0 < υ k) {V : Matrix n n ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hV : relNorm (fc U fun k => (((υ k)⁻¹ : ℝ) : ℂ)) V ≤ ENNReal.ofReal C) (b : n → ℂ) :
    qf (fc U fun k => (υ k : ℂ)) (V *ᵥ b) ≤ C * qf (fc U fun k => (((υ k)⁻¹ : ℝ) : ℂ)) b ∧
      qf (fc U fun k => (υ k : ℂ)) (Vᴴ *ᵥ b) ≤ C * qf (fc U fun k => (((υ k)⁻¹ : ℝ) : ℂ)) b := by
  set Υ := fc U fun k => (υ k : ℂ) with hΥ
  set Υi := fc U fun k => (((υ k)⁻¹ : ℝ) : ℂ) with hΥi
  have hH : Υᴴ = Υ := fc_conjTranspose_real υ
  have hHi : Υiᴴ = Υi := fc_conjTranspose_real _
  have hprod : Υi * Υ = 1 := by
    rw [hΥ, hΥi, fc_mul hU1, ← fc_one hU2]
    congr 1
    funext k
    simp [(hυ k).ne']
  -- `qf Υi (Υ h) = qf Υ h`
  have hswap : ∀ h, qf Υi (Υ *ᵥ h) = qf Υ h := fun h => by
    rw [qf, qf, star_mulVec_dot, hH, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hprod,
      Matrix.mul_one]
  have hsq0 : ∀ h, qf Υ h ^ 2 = (star h ⬝ᵥ (Υ *ᵥ h)).re := fun h => by
    have h0 : 0 ≤ (star h ⬝ᵥ (Υ *ᵥ h)).re := by
      rw [hΥ, re_dot_fc_real]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hυ k).le (sq_nonneg _)
    rw [qf, Real.sq_sqrt h0]
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ C * y * x → x ≤ C * y := fun x y hx hy h => by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  constructor
  · refine key _ _ (qf_nonneg _ _) (qf_nonneg _ _) ?_
    have e : qf Υ (V *ᵥ b) ^ 2 = (star (Υ *ᵥ (V *ᵥ b)) ⬝ᵥ (V *ᵥ b)).re := by
      rw [hsq0, star_mulVec_dot Υ, hH]
    rw [e]
    refine (Complex.re_le_norm _).trans ?_
    have h1 : ‖star (Υ *ᵥ (V *ᵥ b)) ⬝ᵥ (V *ᵥ b)‖ ≤ C * qf Υi (Υ *ᵥ (V *ᵥ b)) * qf Υi b :=
      dot_le_of_relNorm hC hV _ b
    rw [hswap] at h1
    linarith
  · refine key _ _ (qf_nonneg _ _) (qf_nonneg _ _) ?_
    have e : qf Υ (Vᴴ *ᵥ b) ^ 2 = (star b ⬝ᵥ (V *ᵥ (Υ *ᵥ (Vᴴ *ᵥ b)))).re := by
      rw [hsq0, star_mulVec_dot, Matrix.conjTranspose_conjTranspose]
    rw [e]
    refine (Complex.re_le_norm _).trans ?_
    have h1 : ‖star b ⬝ᵥ (V *ᵥ (Υ *ᵥ (Vᴴ *ᵥ b)))‖ ≤ C * qf Υi b * qf Υi (Υ *ᵥ (Vᴴ *ᵥ b)) :=
      dot_le_of_relNorm hC hV b _
    rw [hswap] at h1
    exact h1

/-- `‖𝒲⁻¹‖ ≤ C‖Υ⁻¹‖` and the difference bound `‖[𝒲⁻¹]‖ ≤ C²‖Υ⁻¹‖(‖[Ψ]‖ + ‖[Φ]‖_τ)` (proof of Proposition
5.9). -/
lemma winv_bounds (hU1 : star U * U = 1) (hU2 : U * star U = 1) {e : n → ℝ} (he : ∀ k, 0 ≤ e k)
    {ι r C : ℝ} (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hυ : ∀ k, 0 < ι + (1 - ι) * e k) (hυr : ∀ k, (ι + (1 - ι) * e k)⁻¹ ≤ r)
    {W W' : Matrix n n ℂ} (hW : IsUnit W) (hW' : IsUnit W')
    (hV : relNorm (fc U fun k => (((ι + (1 - ι) * e k)⁻¹ : ℝ) : ℂ)) W⁻¹ ≤ ENNReal.ofReal C)
    (hV' : relNorm (fc U fun k => (((ι + (1 - ι) * e k)⁻¹ : ℝ) : ℂ)) W'⁻¹ ≤ ENNReal.ofReal C) :
    ‖W⁻¹‖ ≤ C * r ∧
      ∀ (P Z : Matrix n n ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → ‖P‖ ≤ a →
        relNorm (fc U fun k => (e k : ℂ)) Z ≤ ENNReal.ofReal b →
        W' - W = (ι : ℂ) • P + ((1 - ι : ℝ) : ℂ) • Z → ‖W⁻¹ - W'⁻¹‖ ≤ C ^ 2 * r * (a + b) := by
  set υ : n → ℝ := fun k => ι + (1 - ι) * e k with hυ_def
  have hυi : ∀ k, (υ k)⁻¹ ≤ r := hυr
  have hqi : ∀ f, qf (fc U fun k => (((υ k)⁻¹ : ℝ) : ℂ)) f ≤ √r * nv f := fun f => qf_le_nv hU2 hυi f
  have hqi0 : ∀ f, 0 ≤ qf (fc U fun k => (((υ k)⁻¹ : ℝ) : ℂ)) f := fun f => qf_nonneg _ _
  have hrr : √r * √r = r := Real.mul_self_sqrt hr
  constructor
  · refine norm_le_of_dot (by positivity) fun f w => ?_
    refine (dot_le_of_relNorm hC hV f w).trans ?_
    change C * qf _ f * qf _ w ≤ _
    calc C * qf _ f * qf _ w ≤ C * (√r * nv f) * (√r * nv w) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hqi f) hC) (hqi w) (hqi0 w)
            (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (nv_nonneg f)))
      _ = C * r * nv f * nv w := by linear_combination (C * nv f * nv w) * hrr
  · intro P Z a b ha hb hP hZ hWW
    refine norm_le_of_dot (by positivity) fun f w => ?_
    have e : star f ⬝ᵥ ((W⁻¹ * (W' - W) * W'⁻¹) *ᵥ w) =
        star (W⁻¹ᴴ *ᵥ f) ⬝ᵥ ((W' - W) *ᵥ (W'⁻¹ *ᵥ w)) := by
      rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [inv_sub_inv hW hW', e, hWW]
    refine (dot_ups_le hU2 he hι0 hι1 ha hb hP hZ _ _).trans ?_
    have h1 := (qf_inv_le hU1 hU2 hυ hC hV f).2
    have h2 := (qf_inv_le hU1 hU2 hυ hC hV' w).1
    calc (a + b) * qf _ (W⁻¹ᴴ *ᵥ f) * qf _ (W'⁻¹ *ᵥ w)
        ≤ (a + b) * (C * (√r * nv f)) * (C * (√r * nv w)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans ?_) (add_nonneg ha hb)) (h2.trans ?_)
            (qf_nonneg _ _) (mul_nonneg (add_nonneg ha hb)
              (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (nv_nonneg f))))
          · exact mul_le_mul_of_nonneg_left (hqi f) hC
          · exact mul_le_mul_of_nonneg_left (hqi w) hC
      _ = C ^ 2 * r * (a + b) * nv f * nv w := by
          linear_combination ((a + b) * C ^ 2 * nv f * nv w) * hrr

end Inverse

end QD.Continuation
