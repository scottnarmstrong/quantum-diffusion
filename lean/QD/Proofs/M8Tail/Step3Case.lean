module

public import QD.Proofs.M8Tail.Step3Before
public import QD.Proofs.M8Tail.Step3Inv
public import QD.Proofs.M8Tail.Step1Jump
public import QD.Proofs.M8Tail.RowJump
public import QD.Lib.M8Stretch.StopPath

/-!
# Step 3 of Lemma 13.9 along one path: the case `s₁ = s₀`

"If the ratio is smaller, `s₁ = s₀` and `h(s₁) ≍ ℓ_in`. Replace the initial data in the deterministic continuation by those
before the first correction. [...] By (13.18) the normalized error is at most `CR⁸ℓ_in^{20·10^{-8}-900}`."

* `row_le_normInfInf`, `orient_row_le`: a row sum of `op A` is at most `max(‖A‖_{∞→∞}, ‖A‖_{1→1})`;
* `cplx_mulVec_real`, `stoch_bounds`: `S Im g₀ ∈ [R⁻¹, R]` for a stochastic `S` and `Im g₀ ∈ [R⁻¹, R]`;
* `step3_jump_far`: `step3_far_le` in the orientation `op` (`op = ᵀ` through `continuation_transpose`);
* **`step3_case`**: the first clause of `DetTail` along one path when `stepStart = s₀` (the jump at `s₀` given in the form of
  `xjump_row`): `s' = s₀` by `continuation_zero` and `wMass_le_of_sub`, `s' > s₀` by `step3_jump_far` (weights `Im g₁` from
  `UnstoppedRight s₀`, `Im g₀`), then `step3_before` and `step3_jump_num`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

lemma row_le_normInfInf [Nonempty Λ] (A : Matrix Λ Λ ℂ) (y : Λ) : ∑ x, ‖A y x‖ ≤ normInfInf A :=
  Finset.le_sup' (fun i => ∑ j, ‖A i j‖) (Finset.mem_univ y)

lemma orient_row_le [Nonempty Λ] (A : Matrix Λ Λ ℂ) (tr : Bool) {D : ℝ} (hinf : normInfInf A ≤ D)
    (hone : normOneOne A ≤ D) (y : Λ) (T : Finset Λ) : ∑ x ∈ T, ‖orient tr A y x‖ ≤ D := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun x _ _ => norm_nonneg _).trans ?_
  cases tr with
  | false => exact (row_le_normInfInf A y).trans hinf
  | true =>
    simp only [orient, ↓reduceIte]
    exact (row_le_normInfInf Aᵀ y).trans (by rw [normInfInf_transpose]; exact hone)

lemma cplx_mulVec_real (S : Matrix Λ Λ ℝ) (w : Λ → ℝ) (x : Λ) :
    (cplx S *ᵥ fun y => (w y : ℂ)) x = ((∑ y, S x y * w y : ℝ) : ℂ) := by
  simp [cplx, Matrix.mulVec, dotProduct]

lemma stoch_bounds {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hSrow : ∀ x, ∑ y, S x y = 1) {w : Λ → ℝ} {lo hi : ℝ}
    (hlo : ∀ y, lo ≤ w y) (hhi : ∀ y, w y ≤ hi) (x : Λ) : lo ≤ ∑ y, S x y * w y ∧ ∑ y, S x y * w y ≤ hi := by
  constructor
  · calc lo = ∑ y, S x y * lo := by rw [← Finset.sum_mul, hSrow, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (hS x y)
  · calc ∑ y, S x y * w y ≤ ∑ y, S x y * hi := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hS x y)
      _ = hi := by rw [← Finset.sum_mul, hSrow, one_mul]

/-- **Step 3 at one row in the orientation `op`**: two nonnegative Ward pairs (and their transposes) at the same `τ₁`, weights
`w₁ ∈ [R⁻², R²]`, `w₀ ∈ [R⁻¹, R]`, a stochastic symmetric `S`, and a jump `‖X₁ - X₀‖_{∞→∞}, ‖X₁ - X₀‖_{1→1} ≤ D`. -/
theorem step3_jump_far [Nonempty Λ] {X₁ X₀ : Matrix Λ Λ ℂ} (hX₁ : IsNonneg X₁) (hX₀ : IsNonneg X₀) {S : Matrix Λ Λ ℝ}
    (hS : ∀ x y, 0 ≤ S x y) (hSrow : ∀ x, ∑ y, S x y = 1) (hSsymm : Sᵀ = S) {η τ₁ δ R : ℝ} (hη : 0 ≤ η)
    (hδ : 0 ≤ δ) (hδτ : δ < τ₁) (hR : 1 ≤ R) {w₁ w₀ : Λ → ℝ} (hw₁ : ∀ x, (R ^ 2)⁻¹ ≤ w₁ x ∧ w₁ x ≤ R ^ 2)
    (hw₀ : ∀ x, R⁻¹ ≤ w₀ x ∧ w₀ x ≤ R)
    (hW₁ : X₁ *ᵥ ((fun _ => (η : ℂ)) + ((τ₁ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w₁ x : ℂ))) = fun x => (w₁ x : ℂ))
    (hW₁t : X₁ᵀ *ᵥ ((fun _ => (η : ℂ)) + ((τ₁ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w₁ x : ℂ))) = fun x => (w₁ x : ℂ))
    (hW₀ : X₀ *ᵥ ((fun _ => (η : ℂ)) + ((τ₁ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w₀ x : ℂ))) = fun x => (w₀ x : ℂ))
    (hW₀t : X₀ᵀ *ᵥ ((fun _ => (η : ℂ)) + ((τ₁ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w₀ x : ℂ))) = fun x => (w₀ x : ℂ))
    {D : ℝ} (hD0 : 0 ≤ D) (hinf : normInfInf (X₁ - X₀) ≤ D) (hone : normOneOne (X₁ - X₀) ≤ D) (tr : Bool) (y : Λ)
    (T : Finset Λ) :
    wMass (orient tr (continuation S δ X₁)) (fun _ => 1) y T ≤ wMass (orient tr (continuation S δ X₀)) (fun _ => 1) y T +
      (1 - δ / τ₁)⁻¹ * R ^ 2 / (R ^ 2)⁻¹ * (D * ((1 - δ / τ₁)⁻¹ * R / R⁻¹)) := by
  have hR0 : 0 < R := by linarith
  have hc : (0 : Λ → ℂ) ≤ fun _ => (η : ℂ) := fun _ => Complex.zero_le_real.2 hη
  have hv₁ : ∀ x, 0 < (fun x => (w₁ x : ℂ)) x := fun x =>
    Complex.zero_lt_real.2 ((inv_pos.2 (by positivity)).trans_le (hw₁ x).1)
  have hv₀ : ∀ x, 0 < (fun x => (w₀ x : ℂ)) x := fun x => Complex.zero_lt_real.2 ((inv_pos.2 hR0).trans_le (hw₀ x).1)
  have hvd₁ : ∀ x, (((R ^ 2)⁻¹ : ℝ) : ℂ) ≤ (fun x => (w₁ x : ℂ)) x := fun x => Complex.real_le_real.2 (hw₁ x).1
  have hvV₁ : ∀ x, ((fun x => (w₁ x : ℂ)) x).re ≤ R ^ 2 := fun x => by simpa using (hw₁ x).2
  have hSb := stoch_bounds hS hSrow (fun y => (hw₀ y).1) (fun y => (hw₀ y).2)
  have hvd₀ : ∀ x, ((R⁻¹ : ℝ) : ℂ) ≤ (cplx S *ᵥ fun x => (w₀ x : ℂ)) x := fun x => by
    rw [cplx_mulVec_real]
    exact Complex.real_le_real.2 (hSb x).1
  have hvV₀ : ∀ x, ((cplx S *ᵥ fun x => (w₀ x : ℂ)) x).re ≤ R := fun x => by
    rw [cplx_mulVec_real, Complex.ofReal_re]
    exact (hSb x).2
  have hd₁ : 0 < (R ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have hd₀ : 0 < R⁻¹ := inv_pos.2 hR0
  cases tr with
  | false =>
    simp only [orient, Bool.false_eq_true, ↓reduceIte]
    exact step3_far_le hX₁ hX₀ hS hc hv₁ hv₀ hδ hδτ hW₁ hW₀ hd₁ hvd₁ hvV₁ hd₀ hvd₀ hvV₀ hD0
      (fun z => (row_le_normInfInf _ z).trans hinf) y T
  | true =>
    obtain ⟨hU₁, -⟩ := continuation_pos hX₁ hS hc hv₁ hδ hδτ hW₁
    obtain ⟨hU₀, -⟩ := continuation_pos hX₀ hS hc hv₀ hδ hδτ hW₀
    simp only [orient, ↓reduceIte]
    rw [continuation_transpose S hSsymm _ _ hU₁, continuation_transpose S hSsymm _ _ hU₀]
    refine step3_far_le (isNonneg_transpose hX₁) (isNonneg_transpose hX₀) hS hc hv₁ hv₀ hδ hδτ hW₁t hW₀t hd₁ hvd₁ hvV₁
      hd₀ hvd₀ hvV₀ hD0 (fun z => ?_) y T
    rw [← Matrix.transpose_sub]
    exact (row_le_normInfInf _ z).trans (by rw [normInfInf_transpose]; exact hone)

/-- **Step 3 along one path, case `s₁ = s₀`** (proof of Lemma 13.9): the first clause of `DetTail` when
`stepStart = s₀`,
given the jump of `X⁺` at `s₀` (the form of `xjump_row`, with `comparisonPathLeft s₀ = Ĥ_{s₀}`). -/
theorem step3_case {cstar a b μd hd Cd Cs : ℝ} (hc0 : 0 < cstar) (ha : -2 < a) (hb : b < 2)
    (hDd : DetDampingAt cstar a b μd hd Cd) (hSp : SepAt cstar a b Cs) (hCs : 0 ≤ Cs) {M : ℕ} (hM : 0 < M)
    [Nonempty Λ] {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {Cpr qin μ₀ μ E ℓ ℓin Cvol c₁ C₁ : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ}
    (hμ0 : 0 < μ) (hμ₀ : μ₀ < μ) (hμd : μ ≤ μd) (hμC : Cd * μ ≤ 3) (hCpr : 1 ≤ Cpr) (hq : 1 ≤ qin)
    (hℓin : 28 ≤ ℓin) (hhd : 2 * hd ≤ ℓin) (hℓ : ℓin ≤ ℓ) (hℓn : ℓ ≤ n) (hcard : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol)
    (h8R : 8 * M8.radius ℓin ^ 4 ≤ ℓin) (hR2 : 2 ≤ M8.radius ℓin)
    (hbb : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10)
    (hbig : (2 * (2 * Cpr) * qin) ^ qin * (ℓin ^ (Cvol + 1) * ℓin) ≤
      ℓin ^ (qin * (10 : ℝ) ^ (-8 : ℤ)) * ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))
    (hshell : 1440 * 4 ^ 199 * Cs * Real.sqrt (54 * (Cpr * qin)) ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hjbig : 2 * ℓin⁻¹ ≤ ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))
    {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hHhat : ∀ u, (Hhat u).IsHermitian)
    (hrule : M8.IsCorrectionRule (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁ Hhat Hdot
      Ytilde g₀)
    {s' : ℝ} {j : ℕ} (tr : Bool) (y : Λ) (hj : j ≤ M8.jFin ℓ ℓin) (hre : (M8.param E ℓ j).re ∈ Set.Icc a b)
    (hs0' : M8.startTime ℓin ≤ s') (hsF : s' ≤ M8.finTime ℓ)
    (hrange : heightLength (1 - s') 0 ≤ heightLength (1 - s') (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hcase : stepStart ℓin (M8.eta ℓ j) s' = M8.startTime ℓin)
    (hreach : M8.IsReachedRight (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀
      (stepStart ℓin (M8.eta ℓ j) s'))
    (hun : stepStart ℓin (M8.eta ℓ j) s' < s' → M8.UnstoppedRight (walkMatrix cf Λ) (cellAverage 𝒢) E ℓ ℓin μ qpol
      qStar Hhat Ytilde g₀ (stepStart ℓin (M8.eta ℓ j) s'))
    {g₁ : Λ → ℂ} (hg₁ : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s'))
      (walkMatrix cf Λ) (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁)
    (hjump : normInfInf (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ)
        (M8.startTime ℓin) (M8.param E ℓ j) g₁ - xAt (Hhat (M8.startTime ℓin)) (walkMatrix cf Λ) (M8.startTime ℓin)
        (M8.param E ℓ j) (g₀ j)) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2 ∧
      normOneOne (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ)
        (M8.startTime ℓin) (M8.param E ℓ j) g₁ - xAt (Hhat (M8.startTime ℓin)) (walkMatrix cf Λ) (M8.startTime ℓin)
        (M8.param E ℓ j) (g₀ j)) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2) :
    (heightLength (1 - s') (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr (continuation (walkMatrix cf Λ) (s' - stepStart ℓin (M8.eta ℓ j) s')
          (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s')) (walkMatrix cf Λ)
            (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁))) (fun _ => 1) y (farSet y.1 (rad ℓin s')) ≤
      ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  have hcase' := le_max_right (M8.startTime ℓin)
    (1 + M8.eta ℓ j - (1 - s' + M8.eta ℓ j) * ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)))
  rw [← stepStart, hcase] at hcase'
  rw [hcase] at hreach hun hg₁ ⊢
  set S := walkMatrix cf Λ with hSd
  set s₀ := M8.startTime ℓin with hs₀d
  set z := M8.param E ℓ j with hzd
  set η := M8.eta ℓ j with hηd
  set R := M8.radius ℓin with hRd
  set X := ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) with hXd
  set D := ℓin ^ (-900 : ℝ) * heightLength (1 - s₀) η ^ 2 with hDd'
  -- numbers
  have hℓ0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓin := by linarith
  have hcf' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hη : 0 < η := eta_pos (by linarith) j
  have hzim : z.im = η := param_im E ℓ j
  have hη2 : η ≤ 2 * ℓin ^ (-2 : ℝ) := QD.Lib.M8Shared.eta_le hℓ1 hℓ hj
  have hp : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hτ₀ : ℓin ^ (-2 : ℝ) * ℓin ^ 2 = 1 := by
    rw [Real.rpow_neg hℓ0.le, Real.rpow_two]
    field_simp
  have hs₀ : s₀ = 1 - ℓin ^ (-2 : ℝ) := rfl
  have hs₀0 : 0 ≤ s₀ := by
    rw [hs₀]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hs₀1 : s₀ < 1 := by rw [hs₀]; linarith
  have hsF1 : M8.finTime ℓ < 1 := by
    have : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    unfold M8.finTime
    linarith
  have hs'1 : s' < 1 := hsF.trans_lt hsF1
  have hR1 : 1 ≤ R := by linarith
  have hX0 : 0 < X := Real.rpow_pos_of_pos hℓ0 _
  have hh0 : 0 < heightLength (1 - s') η := heightLength_pos (by linarith)
  have hh1 : 1 ≤ heightLength (1 - s') η ^ 2 := by
    have := half_le_height hℓ0 hs0' hs'1.le hη hη2
    nlinarith
  have hH₀ : (Hhat s₀).IsHermitian := hHhat s₀
  have hcl := initial_clauses hM hcf' hdeg hH₀ hs₀0 hs₀1.le hreach.1.1 hreach.1.2.1 hj
  have hg0 := hreach.1.2.1 j hj
  -- the data before the correction
  have hbef := step3_before hc0 ha hb hDd hSp hCs hM hΛ hcf hdeg 𝒢 hH₀ hcl hg0 hμ0 hμ₀ hμd hμC hCpr hq hℓin hhd hℓ
    hℓn hcard h8R hbig hshell tr y hj hre hs0' hsF hrange hcase'
  -- the jump: `D ≤ ℓ^{-890} ≤ X/2`
  have hh₀ : heightLength (1 - s₀) η ^ 2 ≤ ℓin ^ 2 := by
    rw [QD.Lib.HeightLength.heightLength_sq (by linarith)]
    have e : 1 - s₀ = ℓin ^ (-2 : ℝ) := by rw [hs₀]; ring
    have e2 : (ℓin ^ (-2 : ℝ))⁻¹ = ℓin ^ 2 := by
      rw [← Real.rpow_neg hℓ0.le, neg_neg, Real.rpow_two]
    calc (1 - s₀ + η)⁻¹ ≤ (1 - s₀)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = ℓin ^ 2 := by rw [e, e2]
  have hD0 : 0 ≤ D := by positivity
  have hDX : D ≤ X / 2 := by
    have hj := step3_jump_num (θ := 1) (R := 1) hℓ1 zero_le_one hℓ1 le_rfl hℓ1 hh₀ hjbig
    have e : (1 : ℝ) * (1 ^ 2 / (1 ^ 2)⁻¹) * (ℓin ^ (-900 : ℝ) * heightLength (1 - s₀) η ^ 2 * (1 * (1 / 1⁻¹))) =
        D := by
      rw [hDd']
      norm_num
    rw [e] at hj
    exact hj
  have hX2 : X / 2 ≤ heightLength (1 - s') η ^ 2 * (X / 2) := le_mul_of_one_le_left (by linarith) hh1
  have hle : wMass (orient tr (continuation S (s' - s₀) (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde s₀) S s₀ z g₁)))
      (fun _ => 1) y (farSet y.1 (rad ℓin s')) ≤ heightLength (1 - s') η ^ 2 * X := by
    unfold xAt at hbef hjump ⊢
    rcases eq_or_lt_of_le hs0' with heq | hlt
    · -- `s' = s₀`: the jump itself
      have hc1 : ∀ A : Matrix Λ Λ ℂ, continuation S (s' - s₀) A = A := fun A => by
        rw [← heq, sub_self, continuation_zero]
      rw [hc1] at hbef ⊢
      have hrow := orient_row_le _ tr hjump.1 hjump.2 y (farSet y.1 (rad ℓin s'))
      rw [orient_sub] at hrow
      calc _ ≤ _ := wMass_le_of_sub _ _ y (farSet y.1 (rad ℓin s')) hrow
        _ ≤ heightLength (1 - s') η ^ 2 * (X / 2) + X / 2 := add_le_add hbef hDX
        _ ≤ heightLength (1 - s') η ^ 2 * (X / 2) + heightLength (1 - s') η ^ 2 * (X / 2) := add_le_add le_rfl hX2
        _ = heightLength (1 - s') η ^ 2 * X := by ring
    · -- `s' > s₀`: the two continuation inverses
      obtain ⟨g, hg, -, -, hd3, -, -, -, -⟩ := hun hlt j hj
      have hH₁ : (M8.comparisonPath ℓ ℓin Hhat Ytilde s₀).IsHermitian :=
        QD.Lib.M8Stretch.isHermitian_comparisonPath hℓ1 hHhat (fun s hs => isHermitian_ytilde hrule hs) s₀
      obtain rfl : g = g₁ := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH₁ hcf' hdeg hs₀0 hs₀1.le hg hg₁
      obtain ⟨hbb1, hbb2⟩ := bb_facts hR2 hbb
      have hRg := im_trace_bounds hM (g := g) (fun x => hg.2.1.2 x) hg0.2.1.2 (fun x => (hcl.1.2.1 x).1)
        (fun x => (hcl.1.2.1 x).2) hd3 hbb1 hbb2
      have hRg₀ : ∀ x, R⁻¹ ≤ (g₀ j x).im ∧ (g₀ j x).im ≤ R := fun x => by
        have hb := im_siteTrace_bounds hM x (hcl.1.2.1 x).1 (hcl.1.2.1 x).2
        rw [← hg0.2.1.2 x] at hb
        exact hb
      have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcf' hdeg
      have hSsymm : Sᵀ = S := Matrix.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
      have hW₁ := twoRes_mulVec_ward hM hH₁ hS hs₀0 hs₀1.le hg
      have hW₁t := twoRes_transpose_mulVec_ward hM hH₁ hS hs₀0 hs₀1.le hg
      have hW₀ := twoRes_mulVec_ward hM hH₀ hS hs₀0 hs₀1.le hg0
      have hW₀t := twoRes_transpose_mulVec_ward hM hH₀ hS hs₀0 hs₀1.le hg0
      have hjf := step3_jump_far (isNonneg_twoRes _) (isNonneg_twoRes _) hS QD.Lib.Walk.walkMatrix_row_sum hSsymm
        (by rw [hzim]; exact hη.le) (by linarith : 0 ≤ s' - s₀) (by linarith : s' - s₀ < 1 - s₀) hR1 hRg hRg₀ hW₁
        hW₁t hW₀ hW₀t hD0 hjump.1 hjump.2 tr y (farSet y.1 (rad ℓin s'))
      -- `ϑ = (1 - s₀)/(1 - s') ≤ L^{10} ≤ ℓ`
      have hθe : (1 - (s' - s₀) / (1 - s₀))⁻¹ = (1 - s₀) / (1 - s') := by
        have h1 : (1 - s₀) ≠ 0 := by linarith
        rw [show 1 - (s' - s₀) / (1 - s₀) = (1 - s') / (1 - s₀) by
          rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring, inv_div]
      have hcase'' : ℓin ^ (-2 : ℝ) + η ≤ (1 - s' + η) * (ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 8 := by
        rw [← rpow_eight hℓ0]
        linarith
      obtain ⟨-, -, hθ⟩ := step3_geom hℓ1 (Real.one_le_rpow hℓ1 (by positivity)) hτ₀ hη (by linarith) hcase''
        hh0.le (QD.Lib.HeightLength.heightLength_sq (by linarith)) (heightLength_pos (by linarith)).le
        (by rw [QD.Lib.HeightLength.heightLength_sq (by linarith), add_zero]) hrange
      have hθℓ : (1 - (s' - s₀) / (1 - s₀))⁻¹ ≤ ℓin := by
        rw [hθe, show 1 - s₀ = ℓin ^ (-2 : ℝ) by rw [hs₀]; ring]
        exact hθ.trans (L_pow_ten_le hℓ1)
      have hRℓ : R ≤ ℓin := (Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num : (10 : ℝ) ^ (-16 : ℤ) ≤ 1)).trans_eq
        (Real.rpow_one ℓin)
      have hjn : (1 - (s' - s₀) / (1 - s₀))⁻¹ * R ^ 2 / (R ^ 2)⁻¹ * (D * ((1 - (s' - s₀) / (1 - s₀))⁻¹ * R / R⁻¹)) ≤
          X / 2 := by
        have := step3_jump_num hℓ1 (by rw [hθe]; exact div_nonneg (by linarith) (by linarith)) hθℓ hR1 hRℓ hh₀ hjbig
        simpa only [mul_div_assoc] using this
      calc _ ≤ _ := hjf
        _ ≤ heightLength (1 - s') η ^ 2 * (X / 2) + X / 2 := add_le_add hbef hjn
        _ ≤ heightLength (1 - s') η ^ 2 * (X / 2) + heightLength (1 - s') η ^ 2 * (X / 2) := add_le_add le_rfl hX2
        _ = heightLength (1 - s') η ^ 2 * X := by ring
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hle

end QD.M8Tail
