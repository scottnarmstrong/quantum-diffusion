module

public import QD.Proofs.PResponse.MixedResp
public import QD.Proofs.PResponse.Transfer
public import QD.Proofs.PResponse.EqualCore
public import QD.Proofs.PResponse.TimeOnePair
public import QD.Lib.ResidualBox.Decomp

/-!
# Proposition 17.1: the two lines of (17.4) as one predicate, and their passage to `X_1` (Steps 3-4)

`Lines r f₁ f₂ Y target w P V` is `|⟨f₂, Yf₁⟩_r - target| ≤ P` and
`‖r^{-2}Yf_{1,r} - w‖_{(r)} + ‖r^{-2}Yᵗf_{1,r} - w‖_{(r)} ≤ V` (the two lines of `Resp` in `QD.PResponse.Stmt`).

* `lines_of_vec`: the two vector bounds of `mixed_pair` give `Lines` for `Y` and for `Yᵗ` (proof of Proposition 17.1; the
  reversed
  order of the parameters transposes `𝒴` ).
* `lines_of_norm`: `‖Y‖ ≤ K` gives `Lines` with `target = 0`, `w = 0` (equal signs ).
* `mixed_x1_lines`, `equal_x1_lines`: from the time-one clauses `contBody`, `Lines` pass from `𝒴` to `X_1`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset Site} {M : ℕ}

/-- Both lines of (17.4) for the matrix `Y` against `(target, w)`, with errors `P` and `V`. -/
def Lines (r : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y : Matrix Λ Λ ℂ) (target : ℂ) (w : Λ → ℂ) (P V : ℝ) : Prop :=
  ‖testPairing r f₂ Y f₁ - target‖ ≤ P ∧
    scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) +
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) ≤ V

/-- `Lines` is satisfiable: the zero matrix against `(0, 0)` with errors `0`. -/
example : Lines (Λ := ∅) 1 0 0 0 0 0 0 0 := by
  refine ⟨by simp [testPairing], ?_⟩
  simp [scaledNorm]

lemma lines_mono {r : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {Y : Matrix Λ Λ ℂ} {target : ℂ} {w : Λ → ℂ}
    {P V P' V' : ℝ} (h : Lines r f₁ f₂ Y target w P V) (hP : P ≤ P') (hV : V ≤ V') :
    Lines r f₁ f₂ Y target w P' V' :=
  ⟨h.1.trans hP, h.2.trans hV⟩

/-- **From the two vector bounds** (`mixed_pair`) and the two estimates of Proposition 16.3: `Lines` for `Y` and
`Yᵗ`. -/
theorem lines_of_vec {r β γ F : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) {f₁ f₂ ubar : EuclideanSpace ℝ (Fin 3) → ℂ}
    {Y T : Matrix Λ Λ ℂ} {u : Λ → ℂ} {υ : Λ → ℝ} {target : ℂ}
    (hvec : √(∑ x, ‖(((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - T *ᵥ u) x‖ ^ 2) ≤
      β * √(∑ x : Λ, ‖sampleScaled r f₁ x.1‖ ^ 2))
    (hvecT : √(∑ x, ‖(((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - T *ᵥ u) x‖ ^ 2) ≤
      β * √(∑ x : Λ, ‖sampleScaled r f₁ x.1‖ ^ 2))
    (hhom : scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ)
    (havg : ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 - target‖ ≤ γ)
    (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    Lines r f₁ f₂ Y target (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) (F * (β * F + γ) + γ) (2 * (β * F + γ)) ∧
      Lines r f₁ f₂ Yᵀ target (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) (F * (β * F + γ) + γ)
        (2 * (β * F + γ)) := by
  refine ⟨mixed_resp_of hr hβ hvec hvecT hhom havg hf₁ hf₂, ?_⟩
  have hvec' := hvec
  rw [← Matrix.transpose_transpose Y] at hvec'
  have h := mixed_resp_of hr hβ hvecT hvec' hhom havg hf₁ hf₂
  rw [Matrix.transpose_transpose] at h
  refine ⟨h.1, ?_⟩
  rw [Matrix.transpose_transpose]
  linarith [h.2]

/-- **Equal signs**: `‖Y‖ ≤ K` gives both lines with zero leading term. -/
theorem lines_of_norm {r K F : ℝ} (hr : 0 < r) (hK : 0 ≤ K) {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {Y : Matrix Λ Λ ℂ}
    (hY : matOpNorm Y ≤ K) (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    Lines r f₁ f₂ Y 0 0 (r ^ (-2 : ℤ) * K * F * F) (2 * (r ^ (-2 : ℤ) * K * F)) := by
  obtain ⟨h1, h2⟩ := equal_lines_le hr f₂ f₁ Y
  have hr2 : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  have hn1 := scaledNorm_nonneg hr.le (fun x : Λ => sampleScaled r f₁ x.1)
  have hn2 := scaledNorm_nonneg hr.le (fun x : Λ => sampleScaled r f₂ x.1)
  have hm : 0 ≤ matOpNorm Y := by unfold matOpNorm; exact norm_nonneg _
  have hF : 0 ≤ F := hn1.trans hf₁
  refine ⟨?_, ?_⟩
  · rw [sub_zero]
    refine h1.trans ?_
    have a1 : r ^ (-2 : ℤ) * matOpNorm Y ≤ r ^ (-2 : ℤ) * K := mul_le_mul_of_nonneg_left hY hr2
    have a2 : r ^ (-2 : ℤ) * matOpNorm Y * scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ r ^ (-2 : ℤ) * K * F :=
      mul_le_mul a1 hf₂ hn2 (mul_nonneg hr2 hK)
    exact mul_le_mul a2 hf₁ hn1 (mul_nonneg (mul_nonneg hr2 hK) hF)
  · rw [sub_zero, sub_zero]
    refine h2.trans ?_
    have a1 : r ^ (-2 : ℤ) * matOpNorm Y ≤ r ^ (-2 : ℤ) * K := mul_le_mul_of_nonneg_left hY hr2
    have a2 : r ^ (-2 : ℤ) * matOpNorm Y * scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ r ^ (-2 : ℤ) * K * F :=
      mul_le_mul a1 hf₁ hn1 (mul_nonneg hr2 hK)
    linarith

/-- `Lines` pass from `Y'` to `Y` at operator distance `δ` (`lines_transfer`). -/
theorem lines_of_near {r δ P V F : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) {Y Y' : Matrix Λ Λ ℂ} (hδ : matOpNorm (Y - Y') ≤ δ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {target : ℂ} {w : Λ → ℂ} (h : Lines r f₁ f₂ Y' target w P V)
    (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    Lines r f₁ f₂ Y target w (P + r ^ (-2 : ℤ) * δ * F * F) (V + 2 * (r ^ (-2 : ℤ) * δ * F)) :=
  lines_transfer hr hδ0 hδ h.1 h.2 hf₁ hf₂

/-- **Opposite signs at time one** (proof of Proposition 17.1): `Lines` for `𝒴` and `𝒴ᵗ` at `(z₁, w̄)` (`z₁, w ∈ U` upper)
give `Lines`
for `X_1(z₁, w̄)` and `X_1(w̄, z₁)`. -/
theorem mixed_x1_lines {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b : ℝ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {ga : ℂ → Λ → ℂ} (hH₁ : H₁.IsHermitian) (hc : QD.Lib.ContMeasurable.contBody S sJ U b H₀ H₁ ga) {z₁ w : ℂ}
    (h₁ : z₁ ∈ U) (hw : w ∈ U) (hΔ : 0 < ‖specGap z₁ (conj w)‖) (hb : 0 ≤ b) {r P V F : ℝ} (hr : 0 < r)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {target : ℂ} {wv : Λ → ℂ}
    (hY : Lines r f₁ f₂
      (continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ w (ga w))ᴴ))
      target wv P V)
    (hYT : Lines r f₁ f₂
      (continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ w (ga w))ᴴ))ᵀ
      target wv P V)
    (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    Lines r f₁ f₂ (twoRes (matResolvent H₁ z₁) (matResolvent H₁ (conj w))) target wv
        (P + r ^ (-2 : ℤ) * (b / ‖specGap z₁ (conj w)‖) * F * F)
        (V + 2 * (r ^ (-2 : ℤ) * (b / ‖specGap z₁ (conj w)‖) * F)) ∧
      Lines r f₁ f₂ (twoRes (matResolvent H₁ (conj w)) (matResolvent H₁ z₁)) target wv
        (P + r ^ (-2 : ℤ) * (b / ‖specGap z₁ (conj w)‖) * F * F)
        (V + 2 * (r ^ (-2 : ℤ) * (b / ‖specGap z₁ (conj w)‖) * F)) := by
  have hd := mixed_x1_le hH₁ hc h₁ hw hΔ
  have hδ0 : 0 ≤ b / ‖specGap z₁ (conj w)‖ := div_nonneg hb hΔ.le
  refine ⟨lines_of_near hr hδ0 hd hY hf₁ hf₂, ?_⟩
  rw [← QD.Lib.ResidualBox.transpose_twoRes]
  refine lines_of_near hr hδ0 ?_ hYT hf₁ hf₂
  rw [matOpNorm_transpose_sub]
  exact hd

/-- **Equal signs at time one** (proof of Proposition 17.1): `‖X_1(z₁, z₂)‖ ≤ ‖𝒴‖ + b/η` for
`z₁, z₂ ∈ U` upper. -/
theorem equal_x1_norm_le {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b : ℝ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {ga : ℂ → Λ → ℂ} (hc : QD.Lib.ContMeasurable.contBody S sJ U b H₀ H₁ ga) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ U) (h₂ : z₂ ∈ U)
    (hη : 0 < z₁.im) :
    matOpNorm (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂)) ≤
      matOpNorm (continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁))
        (shiftedResolvent H₀ S sJ z₂ (ga z₂)))) + b / z₁.im := by
  have hd := equal_x1_le hc h₁ h₂ hη
  have t := norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℂ) (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂) -
      continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ z₂ (ga z₂)))))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁))
      (shiftedResolvent H₀ S sJ z₂ (ga z₂)))))
  rw [← map_add, sub_add_cancel] at t
  unfold matOpNorm at hd ⊢
  linarith

end QD.PResponse
