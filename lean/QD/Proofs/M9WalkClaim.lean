module

public import QD.Statements.M9.M9WalkClaim
public import QD.Statements.M1.M1Walk
public import QD.Statements.P1.MscEquationClaim
public import QD.Lib.Semicircle
public import QD.Lib.HeightLength
public import QD.Proofs.M9WalkClaim.Far

/-!
# Claim `M9WalkClaim` ((14.32)), §14.13

For `h ≍ J ≤ n` the walk estimate (5.11) of Lemma 5.5 (with `C₀ = 2A`) gives the decay of `K_s(z₁, z₂)` at
heights `η ≤ 1`; heights `η > 1`, which the statement admits when `A > 1`, are handled by the Neumann series
(`QD.M9WalkClaim.norm_inv_apply_le`). The second conjunct takes the real reference at `s = (1 + J^{-2})^{-1}`, `E = 0`, where
`λ = 1`, and divides it by `1 + J^{-2}`.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9WalkClaim

/-- The exponential factor of (5.11) at a length `h` with `c' h ≤ c J` is dominated by the target form. -/
lemma near_bound {C c c' h J : ℝ} (d : ℕ) (hh : 0 < h) (hJ : 0 < J) (hch : c' * h ≤ c * J) :
    C / (1 + (d : ℝ)) * Real.exp (-c * d / h) ≤ max C 4 * (1 + (d : ℝ))⁻¹ * Real.exp (-c' * d / J) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hexp : Real.exp (-c * d / h) ≤ Real.exp (-c' * d / J) := by
    rw [Real.exp_le_exp, div_le_div_iff₀ hh hJ]
    nlinarith
  rw [div_eq_mul_inv]
  have hinv : 0 ≤ (1 + (d : ℝ))⁻¹ := by positivity
  calc C * (1 + (d : ℝ))⁻¹ * Real.exp (-c * d / h) ≤ max C 4 * (1 + (d : ℝ))⁻¹ * Real.exp (-c * d / h) := by
        gcongr
        exact le_max_left _ _
    _ ≤ max C 4 * (1 + (d : ℝ))⁻¹ * Real.exp (-c' * d / J) := by
        gcongr

/-- The value `msc(z)` read by the statement agrees with the one read by Lemma 5.5 at an upper parameter. -/
lemma mOf_eq_up (z : ℂ) {η : ℝ} (hz : z.im = η) (h0 : 0 ≤ η) :
    (if z.im = 0 then mscBoundary z.re else scStieltjes z) =
      if 0 < η then scStieltjes ⟨z.re, if true then η else -η⟩ else
        if true then mscBoundary z.re else conj (mscBoundary z.re) := by
  subst hz
  rcases h0.lt_or_eq with h | h
  · simp [h.ne', h]
  · simp [← h]

/-- The same for the second parameter, with either sign. -/
lemma mOf_eq_sign (z : ℂ) {η : ℝ} (hz : z.im = η) (h0 : 0 ≤ η) (σ : Bool) :
    (if σ then (if z.im = 0 then mscBoundary z.re else scStieltjes z) else
        conj (if z.im = 0 then mscBoundary z.re else scStieltjes z)) =
      if 0 < η then scStieltjes ⟨z.re, if σ then η else -η⟩ else
        if σ then mscBoundary z.re else conj (mscBoundary z.re) := by
  subst hz
  cases σ
  · rcases h0.lt_or_eq with h | h
    · have hc : (⟨z.re, -z.im⟩ : ℂ) = conj z := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, h.ne', h, hc, QD.Lib.Semicircle.scStieltjes_conj]
    · simp [← h]
  · simpa using mOf_eq_up z rfl h0

/-- A positive length `h = (τ + η)^{-1/2}` forces `τ + η > 0`. -/
lemma pos_of_heightLength {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (h : 0 < heightLength τ η) : 0 < τ + η := by
  rcases (add_nonneg hτ hη).lt_or_eq with h' | h'
  · exact h'
  · rw [heightLength, ← h', Real.zero_rpow (by norm_num)] at h
    exact absurd h (lt_irrefl 0)

/-- At the real energy `0`, `λ = (msc(0) conj msc(0))⁻¹ = 1`. -/
lemma walkLambda_zero : walkLambda (mscBoundary 0) (conj (mscBoundary 0)) = 1 := by
  have h4 : Real.sqrt (4 - (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm : mscBoundary 0 = Complex.I := by
    rw [mscBoundary, h4]
    push_cast
    ring
  rw [walkLambda, hm, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, inv_one]

variable {Λ : Finset (Fin 3 → ℤ)} {cf : Cond}

/-- Heights `Im z ≥ 1`: the Neumann series. -/
lemma far_case (hE : QD.MscEquationClaim.Stmt) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z₁ z₂ : ℂ} (h1 : 1 < z₁.im) (heq : z₁.im = z₂.im) (σ : Bool) {C c' J : ℝ}
    (hc' : 0 < c') (hc'4 : c' ≤ 1 / 4) (hJ : 1 ≤ J) (x y : Λ) :
    ‖walkKernel (walkMatrix cf Λ) s (if z₁.im = 0 then mscBoundary z₁.re else scStieltjes z₁)
        (if σ then (if z₂.im = 0 then mscBoundary z₂.re else scStieltjes z₂) else
          conj (if z₂.im = 0 then mscBoundary z₂.re else scStieltjes z₂)) x y‖ ≤
      max C 4 * (1 + (supDist x.1 y.1 : ℝ))⁻¹ * Real.exp (-c' * supDist x.1 y.1 / J) := by
  have h2 : 1 < z₂.im := heq ▸ h1
  obtain ⟨e₁, p₁⟩ := hE.1 z₁ (by linarith)
  obtain ⟨e₂, p₂⟩ := hE.1 z₂ (by linarith)
  have n₁ := normSq_le_half e₁ p₁ h1.le
  have n₂ := normSq_le_half e₂ p₂ h2.le
  simp only [show z₁.im ≠ 0 by linarith, show z₂.im ≠ 0 by linarith, ↓reduceIte]
  set m₂ : ℂ := if σ then scStieltjes z₂ else conj (scStieltjes z₂) with hm₂
  have n₂' : Complex.normSq m₂ ≤ 1 / 2 := by
    cases σ <;> simpa [hm₂, Complex.normSq_conj] using n₂
  have hne₁ : scStieltjes z₁ ≠ 0 := fun h => by rw [h] at p₁; simp at p₁
  have hne₂ : m₂ ≠ 0 := by
    have : scStieltjes z₂ ≠ 0 := fun h => by rw [h] at p₂; simp at p₂
    cases σ <;> simpa [hm₂] using this
  have hprod := norm_mul_le_half n₁ n₂'
  have hpos : 0 < ‖scStieltjes z₁ * m₂‖ := norm_pos_iff.2 (mul_ne_zero hne₁ hne₂)
  have hlam : 2 ≤ ‖walkLambda (scStieltjes z₁) m₂‖ := by
    rw [walkLambda, norm_inv, le_inv_comm₀ (by norm_num) hpos]
    linarith
  refine (norm_inv_apply_le hcf hdeg hlam hs0 hs1 x y).trans ((half_pow_le _ hc' hc'4 hJ).trans ?_)
  gcongr
  exact le_max_right _ _

/-- Dividing the real reference by `a ≥ 1`: the entries of `(a - M)⁻¹` are at most those of `(1 - a⁻¹ M)⁻¹`. -/
lemma norm_scaled_inv_le {a : ℝ} (ha : 1 ≤ a) (M : Matrix Λ Λ ℂ)
    (hu : IsUnit ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - ((a⁻¹ : ℝ) : ℂ) • M)) (x y : Λ) :
    ‖(((a : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - M)⁻¹ x y‖ ≤ ‖((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - ((a⁻¹ : ℝ) : ℂ) • M)⁻¹ x y‖ := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have hfac : ((a : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - M =
      ((a : ℝ) : ℂ) • ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - ((a⁻¹ : ℝ) : ℂ) • M) := by
    rw [smul_sub, one_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ha0, one_smul]
  have hinv : (((a : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - M)⁻¹ =
      ((a : ℝ) : ℂ)⁻¹ • ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - ((a⁻¹ : ℝ) : ℂ) • M)⁻¹ := by
    rw [hfac]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha0, one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
  have happ := congrArg (fun N : Matrix Λ Λ ℂ => ‖N x y‖) hinv
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ a)] at happ
  rw [happ]
  have : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  calc a⁻¹ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

/-- The real reference time `s = (1 + J^{-2})⁻¹`: `0 ≤ s ≤ 1`, `τ = 1 - s > 0` and `0 < h ≤ 2J`. -/
lemma ref_time {J : ℝ} (hJ : 1 ≤ J) :
    0 ≤ (1 + J ^ (-2 : ℝ))⁻¹ ∧ (1 + J ^ (-2 : ℝ))⁻¹ ≤ 1 ∧ 0 < 1 - (1 + J ^ (-2 : ℝ))⁻¹ + 0 ∧
      0 < heightLength (1 - (1 + J ^ (-2 : ℝ))⁻¹) 0 ∧ heightLength (1 - (1 + J ^ (-2 : ℝ))⁻¹) 0 ≤ 2 * J := by
  have ht : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two]
  rw [ht]
  have hJ2 : 1 ≤ J ^ 2 := by nlinarith
  have hpos : 0 < (J ^ 2)⁻¹ := by positivity
  have hτ : 1 - (1 + (J ^ 2)⁻¹)⁻¹ = (1 + J ^ 2)⁻¹ := by
    field_simp
    ring
  have hτ0 : 0 < 1 - (1 + (J ^ 2)⁻¹)⁻¹ + 0 := by
    rw [add_zero, hτ]
    positivity
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith), hτ0, ?_, ?_⟩
  · rw [heightLength, add_zero, hτ]
    positivity
  · have hsq := QD.Lib.HeightLength.heightLength_sq hτ0
    rw [add_zero, hτ, inv_inv] at hsq
    rw [hτ]
    have h0 : 0 ≤ heightLength (1 + J ^ 2)⁻¹ 0 := by
      rw [heightLength]
      exact Real.rpow_nonneg (by positivity) _
    nlinarith

/-- **Claim `M9WalkClaim`.** -/
theorem proof : QD.M1Walk.Stmt → QD.MscEquationClaim.Stmt → QD.M9WalkClaim.Stmt := by
  intro hW hE cstar hc0 hc12 Eb A hEb0 hEb2 hA
  obtain ⟨C, c, hC, hc, Cm, hK⟩ :=
    hW cstar hc0 hc12 (-Eb) Eb (by linarith) (by linarith) hEb2 1 le_rfl (2 * A) (by linarith)
  refine ⟨max C 4, min (c / (2 * A)) (1 / 4), lt_min (by positivity) (by norm_num), ?_⟩
  intro J n hJ hJn Λ hcube cf hcf hdeg
  obtain ⟨a0, rfl⟩ := hcube
  have hn : (1 : ℝ) ≤ n := hJ.trans hJn
  have hlohi : (fun i => a0 i + 1) ≤ (fun i => a0 i + (n : ℤ)) := fun i => by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    simp only
    omega
  have hside : ∀ i, boxSide (fun i => a0 i + 1) (fun i => a0 i + (n : ℤ)) i = n := fun i => by
    simp only [boxSide]
    ring
  have hK' := hK (cube a0 n) (fun i => a0 i + 1) (fun i => a0 i + n) n hlohi rfl (fun i => (hside i).le)
    (fun i => by rw [hside i]; simp) cf hcf hdeg
  have hres := hK'.2.2.2.2
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hmem : ∀ E : ℝ, |E| ≤ Eb → E ∈ Set.Icc (-Eb) Eb := fun E h => abs_le.1 h
  have hJ0 : 0 < J := by linarith
  have hc'le : min (c / (2 * A)) (1 / 4) ≤ c / (2 * A) := min_le_left _ _
  have hc'0 : 0 < min (c / (2 * A)) (1 / 4) := lt_min (by positivity) (by norm_num)
  have hch : ∀ h : ℝ, 0 < h → h ≤ 2 * A * J → min (c / (2 * A)) (1 / 4) * h ≤ c * J := fun h hh hle => by
    calc min (c / (2 * A)) (1 / 4) * h ≤ c / (2 * A) * (2 * A * J) := mul_le_mul hc'le hle hh.le (by positivity)
      _ = c * J := by field_simp
  intro S mOf
  refine ⟨?_, ?_⟩
  · intro s z₁ z₂ σ hs0 hs1 hre1 hre2 him0 himeq hlow hup x y
    have hh : 0 < heightLength (1 - s) z₁.im := (div_pos hJ0 (by linarith)).trans_le hlow
    have hτ := pos_of_heightLength (by linarith) him0 hh
    by_cases hη : z₁.im ≤ 1
    · have hbd : heightLength (1 - s) z₁.im ≤ 2 * A * n := by nlinarith
      have hk := (hres z₁.re z₂.re z₁.im (hmem _ hre1) (hmem _ hre2) him0 hη true σ s hs0 hs1 hτ hbd).2.1 x y
      simp only [S, mOf]
      rw [mOf_eq_up z₁ rfl him0, mOf_eq_sign z₂ himeq.symm him0 σ]
      exact hk.trans (near_bound _ hh hJ0 (hch _ hh (by nlinarith)))
    · exact far_case hE hcf0 hdeg hs0 hs1 (lt_of_not_ge hη) himeq σ hc'0 (min_le_right _ _) hJ x y
  · intro x y
    obtain ⟨hs0, hs1, hτ, hh, hh2⟩ := ref_time hJ
    have hbd : heightLength (1 - (1 + J ^ (-2 : ℝ))⁻¹) 0 ≤ 2 * A * n := by nlinarith
    have hk := hres 0 0 0 (hmem _ (by simpa using hEb0)) (hmem _ (by simpa using hEb0)) le_rfl zero_le_one true false
      _ hs0 hs1 hτ hbd
    simp only [lt_irrefl, ↓reduceIte, Bool.false_eq_true, walkLambda_zero] at hk
    have h1 : 1 ≤ 1 + J ^ (-2 : ℝ) := by
      have := Real.rpow_nonneg hJ0.le (-2 : ℝ)
      linarith
    refine (norm_scaled_inv_le h1 (cplx S) hk.1 x y).trans ?_
    have hk2 := hk.2.1 x y
    rw [walkKernel, walkLambda_zero] at hk2
    exact hk2.trans (near_bound _ hh hJ0 (hch _ hh (by nlinarith)))

end QD.M9WalkClaim
