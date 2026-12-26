module

public import QD.Proofs.FContinuation.BMeshMove
public import QD.Defs.M7.Continuation
public import QD.Lib.RealTransform

/-!
# Proposition 11.5, Step 4: the further differences at a real parameter

Source: ("At a real parameter the change in the trace transform is bounded ... and undoing the
transforms gives the operator norm comparison of `𝓕`"). At `Δ = 0` the transform `T = 1 + diag(v/v_* - 𝟙)𝒬` does not depend on
`τ > 0` (`QD.Lib.transformT_time`), so `‖[T]‖` is the same at `τ'` and `τ₂`; `‖[𝓕_τ]‖` changes by the change of `𝓕_τ` of each
datum, and `‖[𝒞_τ]‖_τ` moves as `‖[C°_τ]‖_τ` with `𝒞 = Tᵗ𝓕T` (`realDataDiff_move`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal ComplexOrder

namespace QD.FContinuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Zero sums pass to differences. -/
lemma hasZeroSums_sub {A B : Matrix n n ℂ} (hA : HasZeroSums A) (hB : HasZeroSums B) : HasZeroSums (A - B) :=
  ⟨by rw [Matrix.sub_mulVec, hA.1, hB.1, sub_zero], by rw [Matrix.vecMul_sub, hA.2, hB.2, sub_zero]⟩

/-- Splitting `R + t₁ + t₂ ≤ e'` into real parts. -/
lemma split_le' {t₁ t₂ e' : ℝ} {R : ℝ≥0∞} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (he' : 0 ≤ e')
    (h : R + ENNReal.ofReal t₁ + ENNReal.ofReal t₂ ≤ ENNReal.ofReal e') :
    R = ENNReal.ofReal R.toReal ∧ R.toReal + t₁ + t₂ ≤ e' := by
  have hR : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans (le_self_add.trans h))
  have eR : R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hR).symm
  refine ⟨eR, ?_⟩
  rw [eR, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h₁, ← ENNReal.ofReal_add (by positivity) h₂,
    ENNReal.ofReal_le_ofReal_iff he'] at h
  exact h

/-- The change of `𝒞 = Tᵗ𝓕T` with `T` fixed. -/
lemma norm_comparisonC_sub_le {T F F' : Matrix n n ℂ} {B ε : ℝ} (hT : ‖T‖ ≤ B) (hF : ‖F - F'‖ ≤ ε) :
    ‖comparisonC T F - comparisonC T F'‖ ≤ B * ε * B := by
  have e : comparisonC T F - comparisonC T F' = Tᵀ * (F - F') * T := by
    rw [comparisonC, comparisonC, mul_sub, sub_mul]
  rw [e]
  exact norm_mul_le_of (norm_mul_le_of ((QD.Lib.MatrixBasics.norm_transpose_le_self T).trans hT) hF) hT

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ}

/-- **The further differences at the current time from those at the mesh point** (proof of Proposition 11.5), at a real
parameter:
for `T` of size at most `B` and changes of `𝓕_τ` of each datum at most `ε`,
`‖[𝒞]‖_{τ₂} + ‖[T]‖ + ‖[𝓕_{τ₂}]‖ ≤ (1 + δK) e' + 4KB²ε + 2ε`. -/
lemma realDataDiff_move (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1) (hL : (1 - cplx S).PosSemidef)
    (hS0 : (cplx S).PosSemidef) (𝒬 : Matrix Λ Λ ℂ) {vs : ℂ} {v₂ v₁ : Λ → ℂ} {Y₂ Y₁ 𝒴₂ 𝒴₁ : Matrix Λ Λ ℂ}
    {τ' δ K B e' ε : ℝ} (hτ' : 0 < τ') (hδ : 0 ≤ δ) (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K) (he' : 0 ≤ e')
    (hKτ : 1 ≤ K * τ')
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re)
    (hz₂ : HasZeroSums (comparisonC (transformT 𝒬 (τ' + δ) 0 vs v₂) (transfer S (τ' + δ) Y₂) -
      comparisonC (transformT 𝒬 (τ' + δ) 0 vs v₁) (transfer S (τ' + δ) Y₁)))
    (hz' : HasZeroSums (comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S τ' 𝒴₂) -
      comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S τ' 𝒴₁)))
    (hT₂ : ‖transformT 𝒬 τ' 0 vs v₂‖ ≤ B) (hT₁ : ‖transformT 𝒬 τ' 0 vs v₁‖ ≤ B)
    (hF₂ : ‖transfer S (τ' + δ) Y₂ - transfer S τ' 𝒴₂‖ ≤ ε) (hF₁ : ‖transfer S (τ' + δ) Y₁ - transfer S τ' 𝒴₁‖ ≤ ε)
    (h : M7.realDataDiff S 𝒬 τ' vs v₂ 𝒴₂ v₁ 𝒴₁ ≤ ENNReal.ofReal e') :
    M7.realDataDiff S 𝒬 (τ' + δ) vs v₂ Y₂ v₁ Y₁ ≤
      ENNReal.ofReal ((1 + δ * K) * e' + 2 * K * (2 * (B * ε * B)) + 2 * ε) := by
  have hτ2 : τ' + δ ≠ 0 := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans hF₁
  have hB : 0 ≤ B := (norm_nonneg _).trans hT₁
  have hK0 : 0 ≤ K := by linarith
  have eT : ∀ v : Λ → ℂ, transformT 𝒬 (τ' + δ) 0 vs v = transformT 𝒬 τ' 0 vs v :=
    fun v => QD.Lib.transformT_time 𝒬 hτ2 hτ'.ne' vs v
  rw [eT, eT] at hz₂
  unfold M7.realDataDiff at h ⊢
  rw [eT, eT]
  set Dc' := comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S τ' 𝒴₂) -
    comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S τ' 𝒴₁)
  set Dc₂ := comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S (τ' + δ) Y₂) -
    comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S (τ' + δ) Y₁)
  set t₁ := matOpNorm (transformT 𝒬 τ' 0 vs v₂ - transformT 𝒬 τ' 0 vs v₁)
  set t₂ := matOpNorm (transfer S τ' 𝒴₂ - transfer S τ' 𝒴₁)
  have ht₁ : 0 ≤ t₁ := norm_nonneg _
  have ht₂ : 0 ≤ t₂ := norm_nonneg _
  obtain ⟨eR, hsum⟩ := split_le' (t₁ := t₁) (t₂ := t₂) ht₁ ht₂ he' h
  set r := (relNorm (energyForm S τ' 0) Dc').toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  -- the relative norm of `[𝒞]`
  have hE : ‖Dc₂ - Dc'‖ ≤ 2 * (B * ε * B) := by
    have e : Dc₂ - Dc' =
        (comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S (τ' + δ) Y₂) -
          comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S τ' 𝒴₂)) -
        (comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S (τ' + δ) Y₁) -
          comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S τ' 𝒴₁)) := by
      simp only [Dc₂, Dc']
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add (norm_comparisonC_sub_le hT₂ hF₂) (norm_comparisonC_sub_le hT₁ hF₁)
    linarith
  have hq : (0 : ℝ) < 0 + τ' := by linarith
  have hC := relNorm_energy_move hsymm hrow hL hS0 hτ'.le hδ h1 le_rfl hK hq hr0 eR.le
    (Or.inr ⟨rfl, hasZeroSums_sub hz₂ hz', hgap⟩) (D₂ := Dc₂)
  have hratio : (1 + δ / (0 + τ')) * r ≤ (1 + δ * K) * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr0
    have : δ / (0 + τ') ≤ δ * K := by
      rw [div_le_iff₀ hq]
      nlinarith
    linarith
  -- the transfer term
  have hF : matOpNorm (transfer S (τ' + δ) Y₂ - transfer S (τ' + δ) Y₁) ≤ t₂ + 2 * ε := by
    have e : transfer S (τ' + δ) Y₂ - transfer S (τ' + δ) Y₁ = (transfer S τ' 𝒴₂ - transfer S τ' 𝒴₁) +
        ((transfer S (τ' + δ) Y₂ - transfer S τ' 𝒴₂) - (transfer S (τ' + δ) Y₁ - transfer S τ' 𝒴₁)) := by abel
    have hm : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
    rw [hm, e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (transfer S (τ' + δ) Y₂ - transfer S τ' 𝒴₂) (transfer S (τ' + δ) Y₁ - transfer S τ' 𝒴₁)
    change t₂ + _ ≤ _
    linarith
  have hpos : 0 ≤ 2 * K * (2 * (B * ε * B)) := by positivity
  calc _ ≤ ENNReal.ofReal ((1 + δ / (0 + τ')) * r + 2 * K * ‖Dc₂ - Dc'‖) + ENNReal.ofReal t₁ +
        ENNReal.ofReal (t₂ + 2 * ε) := add_le_add (add_le_add hC le_rfl) (ENNReal.ofReal_le_ofReal hF)
    _ ≤ ENNReal.ofReal ((1 + δ * K) * r + 2 * K * (2 * (B * ε * B))) + ENNReal.ofReal t₁ +
        ENNReal.ofReal (t₂ + 2 * ε) := by
        refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
        have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith
    _ = ENNReal.ofReal ((1 + δ * K) * r + 2 * K * (2 * (B * ε * B)) + t₁ + (t₂ + 2 * ε)) := by
        symm
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) ht₁]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : 0 ≤ δ * K := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum h7]

end QD.FContinuation
