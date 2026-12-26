module

public import QD.Statements.M11.PDecay
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proposition 17.1: the continuum side of Step 5 (the decaying solution moves Lipschitz in `ζ`)

proof of Proposition 17.1: "On the continuum side the only parameter changing is `ζ` … By Proposition 16.2 at
orders zero and one and (17.13), `|ū(x)| + |∂_ζū(x)| ≤ CJ^{Cν}(1 + |x|)^{-10}`."

On the convex set `{m ≤ Re ζ, |ζ| ≤ R}` (`m > 0`) the size `Λ` of `QD.PDecay.Stmt` is at most
`Λmax = 1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (‖a‖ + ‖a⁻¹‖)`, so (`norm_sub_le_of_pdecay`) for the solution map `U` of
Proposition 16.2 and `ζ₀, ζ₁` in that set,
`|U(ζ₁)(x) - U(ζ₀)(x)| ≤ C₁Λmax^{N₁}|ζ₁ - ζ₀|(1 + |x|)^{-10}`, and (`norm_le_of_pdecay`) `|U(ζ)(x)| ≤ C₀Λmax^{N₀}(1+|x|)^{-10}`.
-/

@[expose] public section

namespace QD.PResponse

/-- The size `Λ` of `QD.PDecay.Stmt` at `ζ` is at most its value at the worst point of `{m ≤ Re ζ, |ζ| ≤ R}`. -/
lemma pdecay_size_le {K ρ m R : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} (hm : 0 < m) {ζ : ℂ} (hre : m ≤ ζ.re)
    (hR : ‖ζ‖ ≤ R) :
    1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹) ≤
      1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹) := by
  have := inv_anti₀ hm hre
  linarith

/-- **The decaying solution is Lipschitz in `ζ`** (Proposition 16.2 at order one) on
`{m ≤ Re ζ, |ζ| ≤ R}`. -/
theorem norm_sub_le_of_pdecay (hdec : QD.PDecay.Stmt) : ∃ (C₁ : ℝ) (N₁ : ℕ),
    ∀ (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ K : ℝ), a.IsSymm → a.PosDef → 0 < ρ →
    ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin K f →
    ∀ U : Matrix (Fin 3) (Fin 3) ℝ → ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ.re →
        IsDecayingSolution a' ρ ζ f (U a' ζ)) →
    ∀ m R : ℝ, 0 < m → ∀ ζ₀ ζ₁ : ℂ, m ≤ ζ₀.re → ‖ζ₀‖ ≤ R → m ≤ ζ₁.re → ‖ζ₁‖ ≤ R → ∀ x,
      ‖U a ζ₁ x - U a ζ₀ x‖ ≤
        C₁ * (1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹)) ^ N₁ * (1 + ‖x‖) ^ (-10 : ℤ) *
          ‖ζ₁ - ζ₀‖ := by
  obtain ⟨C₁, N₁, h⟩ := hdec 1
  refine ⟨max C₁ 0, N₁, fun a ρ K hs hp hρ f hf U hU m R hm ζ₀ ζ₁ h₀ hR₀ h₁ hR₁ x => ?_⟩
  obtain ⟨hdiff, hbd⟩ := (h a ρ K hs hp hρ f hf).2 U hU
  set s : Set ℂ := {ζ | m ≤ ζ.re} ∩ Metric.closedBall 0 R with hs_def
  have hconv : Convex ℝ s := by
    refine Convex.inter ?_ (convex_closedBall 0 R)
    have : {ζ : ℂ | m ≤ ζ.re} = Complex.reLm ⁻¹' Set.Ici m := by ext; simp
    rw [this]
    exact (convex_Ici m).linear_preimage Complex.reLm
  have hpos : ∀ ζ ∈ s, 0 < ζ.re := fun ζ hζ => hm.trans_le hζ.1
  have hda : ∀ ζ ∈ s, DifferentiableAt ℂ (fun ζ' => U a ζ' x) ζ := fun ζ hζ =>
    (hdiff x).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hpos ζ hζ))
  set Λm := 1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹) with hΛm
  have hbound : ∀ ζ ∈ s, ‖deriv (fun ζ' => U a ζ' x) ζ‖ ≤ max C₁ 0 * Λm ^ N₁ * (1 + ‖x‖) ^ (-10 : ℤ) := by
    intro ζ hζ
    have hζR : ‖ζ‖ ≤ R := by simpa using hζ.2
    have h1 := ((hbd ζ (hpos ζ hζ)).2.2 0 (by norm_num) x).1
    rw [norm_iteratedFDeriv_zero, iteratedDeriv_one] at h1
    refine h1.trans ?_
    have hw : 0 ≤ (1 + ‖x‖) ^ (-10 : ℤ) := zpow_nonneg (by positivity) _
    have hl0 : 0 ≤ 1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹) := by
      have := inv_pos.2 (hpos ζ hζ)
      have hK : 0 ≤ K := (norm_nonneg _).trans (hf.2.2 0 (by norm_num) 0)
      have : 0 ≤ matOpNorm a := by unfold matOpNorm; exact norm_nonneg _
      have : 0 ≤ matOpNorm a⁻¹ := by unfold matOpNorm; exact norm_nonneg _
      have := inv_pos.2 hρ
      positivity
    have hle := pdecay_size_le (K := K) (ρ := ρ) (a := a) hm hζ.1 hζR
    have hp0 := pow_nonneg hl0 N₁
    have k1 : C₁ * (1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹)) ^ N₁ ≤
        max C₁ 0 * Λm ^ N₁ :=
      (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hp0).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hle N₁) (le_max_right C₁ 0))
    exact mul_le_mul_of_nonneg_right k1 hw
  have hmem₀ : ζ₀ ∈ s := ⟨h₀, by simpa using hR₀⟩
  have hmem₁ : ζ₁ ∈ s := ⟨h₁, by simpa using hR₁⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le hda hbound hconv hmem₀ hmem₁

end QD.PResponse
