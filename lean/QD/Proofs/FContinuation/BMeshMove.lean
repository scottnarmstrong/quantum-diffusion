module

public import QD.Proofs.FContinuation.BMeshCirc

/-!
# Proposition 11.5, Step 4: moving the final time back from the mesh point

The data `Y₁`, `Y₂` at the current time `s₂` (final time `τ₂ = 1 - s₂`) and their
continuations `𝒴ᵢ = (1 - δYᵢS)⁻¹Yᵢ` to the next mesh point `s' = s₂ + δ` (final time `τ' = 1 - s'`). With all sizes at most
`K ≥ 1` and `δK ≤ 1/2`:

* the weighted difference `(τ + a)‖[Y]‖` at `τ₂` is at most `(1 + 7δK)` times the one of `𝒴` at `τ'` (`weight_move`);
* `C°_τ` of one datum changes by at most `720 δK¹²` (`circ_datum_move`), `𝓕_τ` by at most `9δK⁵` (`transfer_datum_move`);
* the distance `dist_τ` with the centred matrices `C°` at `τ'` (`distOppCirc`, the estimate of Steps 1–2) gives `dist_τ` with
  `C_τ` at `τ₂` (`distOpp_move`), restoring the diagonal with `C_s²‖𝒬ᵗ(v₂ - v₁)‖_∞`;
* at a real parameter the further differences `‖[𝒞]‖_τ + ‖[T]‖ + ‖[𝓕]‖` move likewise; `T` does not depend on `τ`
  (`realDataDiff_move`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal ComplexOrder

namespace QD.FContinuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The difference `[C°_τ]` of the centred matrices of two data at the same parameters. -/
noncomputable def circDiff (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (v₂ : n → ℂ) (X₂ : Matrix n n ℂ)
    (v₁ : n → ℂ) (X₁ : Matrix n n ℂ) : Matrix n n ℂ :=
  centredCirc S τ Δ vs X₂ (transformT 𝒬 τ Δ vs v₂) - centredCirc S τ Δ vs X₁ (transformT 𝒬 τ Δ vs v₁)

/-- The distance `dist_τ` of (5.28) with the centred matrices `C°_τ` in place of `C_τ`: the form in which Steps 1–2 of
the proof (proof of Proposition 11.5) bound the increments, which have zero sums. -/
noncomputable def distOppCirc (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (v₂ : n → ℂ)
    (X₂ : Matrix n n ℂ) (v₁ : n → ℂ) (X₁ : Matrix n n ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (matOpNorm (Matrix.diagonal (fun x => v₂ x - v₁ x) * 𝒬)) +
    ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X₂ - X₁)) + relNorm (energyForm S τ ‖Δ‖) (circDiff S 𝒬 τ Δ vs v₂ X₂ v₁ X₁)

variable {S : Matrix n n ℝ}

/-- `(1 + x)³ ≤ 1 + 7x` for `0 ≤ x ≤ 1`. -/
lemma cube_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 + x) * ((1 + x) * (1 + x)) ≤ 1 + 7 * x := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 h0)]

/-- **The weighted difference** at the two final times. -/
lemma weight_move (hS : ‖cplx S‖ ≤ 1) {a τ' δ K : ℝ} {Y₁ Y₂ : Matrix n n ℂ} (ha : 0 ≤ a) (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ)
    (hY₁ : ‖Y₁‖ ≤ K) (hY₂ : ‖Y₂‖ ≤ K) (hδK : δ * K ≤ 1 / 2) (hw : 1 ≤ K * (τ' + a)) :
    (τ' + δ + a) * ‖Y₂ - Y₁‖ ≤
      (1 + 7 * δ * K) * ((τ' + a) * ‖continuation S δ Y₂ - continuation S δ Y₁‖) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hY₁
  have hx : 0 ≤ δ * K := mul_nonneg hδ hK
  have hu₁ := isUnit_one_sub_cont hS hδ hY₁ hδK
  have hu₂ := isUnit_one_sub_cont hS hδ hY₂ hδK
  have hn : ∀ Z : Matrix n n ℂ, ‖Z‖ ≤ K → ‖(δ : ℂ) • Z‖ ≤ δ * K := fun Z h => norm_real_smul_le hδ h
  have h₂ : ‖1 - (δ : ℂ) • (Y₂ * cplx S)‖ ≤ 1 + δ * K :=
    norm_one_sub_le (hn _ ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hY₂)))
  have h₁ : ‖1 - (δ : ℂ) • (cplx S * Y₁)‖ ≤ 1 + δ * K :=
    norm_one_sub_le (hn _ ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hY₁)))
  have hd : ‖Y₂ - Y₁‖ ≤ (1 + δ * K) * ‖continuation S δ Y₂ - continuation S δ Y₁‖ * (1 + δ * K) := by
    rw [sub_eq_of_cont hu₁ hu₂]
    exact norm_mul_le_of (norm_mul_le_of h₂ le_rfl) h₁
  have hτ : τ' + δ + a ≤ (τ' + a) * (1 + δ * K) := by nlinarith
  have hc := cube_le hx (by linarith)
  set N := ‖continuation S δ Y₂ - continuation S δ Y₁‖
  have hN : 0 ≤ N := norm_nonneg _
  have hpa : 0 ≤ τ' + a := by linarith
  calc (τ' + δ + a) * ‖Y₂ - Y₁‖ ≤ ((τ' + a) * (1 + δ * K)) * ((1 + δ * K) * N * (1 + δ * K)) :=
        mul_le_mul hτ hd (norm_nonneg _) (by positivity)
    _ = ((1 + δ * K) * ((1 + δ * K) * (1 + δ * K))) * ((τ' + a) * N) := by ring
    _ ≤ (1 + 7 * (δ * K)) * ((τ' + a) * N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- `Wᵗ𝟙 = 𝒬ᵗ(v - v_*)` for `W = diag(v - v_*)𝒬`. -/
lemma transpose_mulVec_one (𝒬 : Matrix n n ℂ) (v : n → ℂ) (vs : ℂ) :
    (Matrix.diagonal (fun x => v x - vs) * 𝒬)ᵀ *ᵥ (fun _ => (1 : ℂ)) = 𝒬ᵀ *ᵥ (fun x => v x - vs) := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  congr 1
  ext x
  simp [Matrix.mulVec_diagonal]

/-- **The change of `C°_τ` of one datum** between `(τ₂, Y)` and `(τ', 𝒴)`. -/
lemma circ_datum_move (hS : ‖cplx S‖ ≤ 1) (𝒬 : Matrix n n ℂ) {Δ vs : ℂ} {v : n → ℂ} {τ' δ K : ℝ}
    {Y : Matrix n n ℂ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ) (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K) (hΔ : ‖Δ‖ ≤ K) (hvs : ‖vs‖ ≤ K)
    (hd₂ : 1 ≤ K * ‖Δ + ((τ' + δ : ℝ) : ℂ) * vs‖) (hd' : 1 ≤ K * ‖Δ + (τ' : ℂ) * vs‖)
    (hW : ‖Matrix.diagonal (fun x => v x - vs) * 𝒬‖ ≤ K) (hu : ∀ x, ‖(𝒬ᵀ *ᵥ fun y => v y - vs) x‖ ≤ K)
    (hY : ‖Y‖ ≤ K) (hδK : δ * K ≤ 1 / 2) :
    ‖centredCirc S (τ' + δ) Δ vs Y (transformT 𝒬 (τ' + δ) Δ vs v) -
      centredCirc S τ' Δ vs (continuation S δ Y) (transformT 𝒬 τ' Δ vs v)‖ ≤ 720 * δ * K ^ 12 := by
  obtain ⟨hc₂, hc', hα', hcd, hαd⟩ := scalar_bounds hτ' hδ h1 hK hΔ hvs hd₂ hd'
  have hK0 : 0 ≤ K := by linarith
  have hKK : K ≤ 2 * K ^ 2 := by nlinarith
  have hε : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → δ * K ^ m ≤ 3 * δ * K ^ 4 := fun m _ h4 => by
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK h4) hδ
    have h6 := mul_nonneg hδ (pow_nonneg hK0 4)
    linarith
  have hX₂ : ‖((τ' + δ : ℝ) : ℂ) • Y‖ ≤ 2 * K ^ 2 :=
    (norm_real_smul_le (by linarith) hY).trans (by nlinarith)
  have hX' : ‖(τ' : ℂ) • continuation S δ Y‖ ≤ 2 * K ^ 2 :=
    (norm_real_smul_le hτ' (norm_cont_le hS hδ hY hδK)).trans (by nlinarith)
  have h32 : 3 * δ * K ^ 2 ≤ 3 * δ * K ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
  have hXd := (norm_smul_cont_sub_le hS hδ hY hδK hK hτ' (by linarith)).trans h32
  have hu' : ∀ x, ‖((Matrix.diagonal (fun x => v x - vs) * 𝒬)ᵀ *ᵥ fun _ => (1 : ℂ)) x‖ ≤ 2 * K ^ 2 := fun x => by
    rw [transpose_mulVec_one]
    exact (hu x).trans hKK
  have hB : 1 ≤ 2 * K ^ 2 := by nlinarith
  have h := norm_centredCirc_sub_le hS hB (hW.trans hKK) hu' (hc₂.trans hKK) (hc'.trans hKK)
    (hα'.trans (by nlinarith)) (hcd.trans (hε 3 (by norm_num) (by norm_num))) (hαd.trans (hε 4 (by norm_num) le_rfl))
    hX₂ hX' hXd
  rw [centredCirc, centredCirc, transformT_eq, transformT_eq]
  refine h.trans (le_of_eq ?_)
  ring

/-- **The change of `𝓕_τ` of one datum** between `(τ₂, Y)` and `(τ', 𝒴)`, for inverses bounded by `K`. -/
lemma transfer_datum_move (hS : ‖cplx S‖ ≤ 1) {τ' δ K : ℝ} {Y : Matrix n n ℂ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ)
    (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K) (hY : ‖Y‖ ≤ K) (hδK : δ * K ≤ 1 / 2)
    (h₂ : IsUnit (1 + ((τ' + δ : ℝ) : ℂ) • (Y * (1 - cplx S))))
    (h' : IsUnit (1 + (τ' : ℂ) • (continuation S δ Y * (1 - cplx S))))
    (hi₂ : ‖(1 + ((τ' + δ : ℝ) : ℂ) • (Y * (1 - cplx S)))⁻¹‖ ≤ K)
    (hi' : ‖(1 + (τ' : ℂ) • (continuation S δ Y * (1 - cplx S)))⁻¹‖ ≤ K) :
    ‖transfer S (τ' + δ) Y - transfer S τ' (continuation S δ Y)‖ ≤ 9 * δ * K ^ 5 := by
  have hP : ‖((τ' + δ : ℝ) : ℂ) • Y‖ ≤ K :=
    (norm_real_smul_le (by linarith) hY).trans (mul_le_of_le_one_left (by linarith) h1)
  have h := norm_transfer_sub_le hS hK h₂ h' hi₂ hi' hP (norm_smul_cont_sub_le hS hδ hY hδK hK hτ' (by linarith))
  refine h.trans (le_of_eq ?_)
  ring

/-- Splitting the hypothesis `dist ≤ e'` into its three real parts. -/
lemma split_le {t₁ t₂ e' : ℝ} {R : ℝ≥0∞} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (he' : 0 ≤ e')
    (h : ENNReal.ofReal t₁ + ENNReal.ofReal t₂ + R ≤ ENNReal.ofReal e') :
    R = ENNReal.ofReal R.toReal ∧ t₁ + t₂ + R.toReal ≤ e' := by
  have hR : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans h)
  have eR : R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hR).symm
  refine ⟨eR, ?_⟩
  rw [eR, ← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff he'] at h
  exact h

/-- `C_τ = C°_τ + α_τ diag(T_τᵗ𝟙)`, for the differences of two data. -/
lemma centredC_diff (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (v₂ v₁ : n → ℂ) (X₂ X₁ : Matrix n n ℂ) :
    centredC S τ X₂ (transformT 𝒬 τ Δ vs v₂) - centredC S τ X₁ (transformT 𝒬 τ Δ vs v₁) =
      circDiff S 𝒬 τ Δ vs v₂ X₂ v₁ X₁ +
        (alphaTau τ Δ vs • Matrix.diagonal ((transformT 𝒬 τ Δ vs v₂)ᵀ *ᵥ fun _ => 1) -
          alphaTau τ Δ vs • Matrix.diagonal ((transformT 𝒬 τ Δ vs v₁)ᵀ *ᵥ fun _ => 1)) := by
  rw [circDiff, centredCirc, centredCirc]
  abel

/-- **The distance at the current time from the estimate at the mesh point** (proof of Proposition 11.5): with `[C°]` at `τ₂`
within
`ε` of `[C°]` at `τ'`, `dist_{τ₂} ≤ (1 + 7δK) e' + 2Kε + C_s² ‖𝒬ᵗ(v₂ - v₁)‖_∞`. -/
lemma distOpp_move (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1) (hL : (1 - cplx S).PosSemidef)
    (hS0 : (cplx S).PosSemidef) (hS : ‖cplx S‖ ≤ 1) (𝒬 : Matrix n n ℂ) {Δ vs : ℂ} {v₂ v₁ : n → ℂ}
    {Y₂ Y₁ : Matrix n n ℂ} {τ' δ K e' ε Cs dv : ℝ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ) (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K)
    (he' : 0 ≤ e') (hdv : 0 ≤ dv) (hY₁ : ‖Y₁‖ ≤ K) (hY₂ : ‖Y₂‖ ≤ K) (hδK : δ * K ≤ 1 / 2)
    (hw : 1 ≤ K * (τ' + ‖Δ‖))
    (hcase : 1 ≤ K * ‖Δ‖ ∨ (‖Δ‖ = 0 ∧
      HasZeroSums (circDiff S 𝒬 (τ' + δ) Δ vs v₂ Y₂ v₁ Y₁ -
        circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ Y₂) v₁ (continuation S δ Y₁)) ∧
      ∀ f : n → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re))
    (hE : ‖circDiff S 𝒬 (τ' + δ) Δ vs v₂ Y₂ v₁ Y₁ -
      circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ Y₂) v₁ (continuation S δ Y₁)‖ ≤ ε)
    (hCs : ‖Δ‖ + (τ' + δ) ≤ Cs * ‖Δ + ((τ' + δ : ℝ) : ℂ) * vs‖)
    (hq : ∀ x, ‖(𝒬ᵀ *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv)
    (h : distOppCirc S 𝒬 τ' Δ vs v₂ (continuation S δ Y₂) v₁ (continuation S δ Y₁) ≤ ENNReal.ofReal e') :
    distOpp S 𝒬 (τ' + δ) Δ vs v₂ Y₂ v₁ Y₁ ≤
      ENNReal.ofReal ((1 + 7 * δ * K) * e' + 2 * K * ε + Cs ^ 2 * dv) := by
  have hK0 : 0 ≤ K := by linarith
  have hq' : 0 < ‖Δ‖ + τ' := by
    by_contra hc
    have : ‖Δ‖ + τ' ≤ 0 := not_lt.1 hc
    nlinarith
  set t₁ := matOpNorm (Matrix.diagonal (fun x => v₂ x - v₁ x) * 𝒬)
  set t₂ := (τ' + ‖Δ‖) * matOpNorm (continuation S δ Y₂ - continuation S δ Y₁)
  have ht₂ : 0 ≤ t₂ := mul_nonneg (by positivity) (norm_nonneg _)
  have ht₁ : 0 ≤ t₁ := norm_nonneg _
  obtain ⟨eR, hsum⟩ := split_le (t₁ := t₁) (t₂ := t₂) ht₁ ht₂ he' h
  set r := (relNorm (energyForm S τ' ‖Δ‖) (circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ Y₂) v₁
    (continuation S δ Y₁))).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  -- the second term
  have hX : (τ' + δ + ‖Δ‖) * matOpNorm (Y₂ - Y₁) ≤ (1 + 7 * δ * K) * t₂ := by
    have := weight_move hS (norm_nonneg Δ) hτ' hδ hY₁ hY₂ hδK (by linarith)
    exact this
  -- the relative norm of `[C°]` at `τ₂`
  have hC : relNorm (energyForm S (τ' + δ) ‖Δ‖) (circDiff S 𝒬 (τ' + δ) Δ vs v₂ Y₂ v₁ Y₁) ≤
      ENNReal.ofReal ((1 + δ / (‖Δ‖ + τ')) * r + 2 * K * ε) := by
    have hD' : relNorm (energyForm S τ' ‖Δ‖) (circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ Y₂) v₁
        (continuation S δ Y₁)) ≤ ENNReal.ofReal r := eR.le
    refine (relNorm_energy_move hsymm hrow hL hS0 hτ' hδ h1 (norm_nonneg _) hK hq' hr0 hD' hcase).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * K)
    linarith
  have hratio : (1 + δ / (‖Δ‖ + τ')) * r ≤ (1 + 7 * δ * K) * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr0
    have : δ / (‖Δ‖ + τ') ≤ δ * K := by
      rw [div_le_iff₀ hq']
      nlinarith
    nlinarith
  -- the diagonal
  have hdiag := relNorm_restore_le hL 𝒬 (by linarith) hdv hCs hq (Δ := Δ) (vs := vs)
  have hfull : relNorm (energyForm S (τ' + δ) ‖Δ‖)
      (centredC S (τ' + δ) Y₂ (transformT 𝒬 (τ' + δ) Δ vs v₂) - centredC S (τ' + δ) Y₁ (transformT 𝒬 (τ' + δ) Δ vs v₁))
      ≤ ENNReal.ofReal ((1 + 7 * δ * K) * r + 2 * K * ε + Cs ^ 2 * dv) := by
    rw [centredC_diff]
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ((add_le_add hC hdiag).trans ?_)
    have hε : 0 ≤ ε := (norm_nonneg _).trans hE
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [distOpp]
  have hpos : 0 ≤ (1 + 7 * δ * K) * r + 2 * K * ε + Cs ^ 2 * dv := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans hE
    positivity
  calc _ ≤ ENNReal.ofReal t₁ + ENNReal.ofReal ((1 + 7 * δ * K) * t₂) +
        ENNReal.ofReal ((1 + 7 * δ * K) * r + 2 * K * ε + Cs ^ 2 * dv) := by
        refine add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hfull
        rw [show τ' + δ + ‖Δ‖ = τ' + δ + ‖Δ‖ from rfl] at hX
        exact hX
    _ = ENNReal.ofReal (t₁ + (1 + 7 * δ * K) * t₂ + ((1 + 7 * δ * K) * r + 2 * K * ε + Cs ^ 2 * dv)) := by
        rw [ENNReal.ofReal_add (by positivity) hpos, ENNReal.ofReal_add ht₁ (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : 0 ≤ 7 * δ * K := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum h7]

end QD.FContinuation
