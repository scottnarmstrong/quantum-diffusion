module

public import QD.Proofs.M8Square.Jump
public import QD.Lib.M8Shared
public import QD.Lib.Walk

/-!
# Lemma 13.10, Step 2: (13.29) from the sandwiched bounds

proof of Lemma 13.10. With `Ψ = Ψ_j` (`QD.M8.weightFrom`), `R = Ψ^{1/2}` and `isq Ψ = Ψ^{-1/2}`:
from `‖Ψ^{-1/2} ΔG Ψ^{-1/2}‖ ≤ ℓ_in^{-1000}` ((13.17)), `‖Ψ^{-1/2} G Ψ^{-1/2}‖ ≤ ℓ_in²` ((13.13)), `‖Ψ‖ ≤ ℓ_in^{13}H²`
and `‖PₓΨPₓ‖ ≤ ℓ_in^{13}` ((13.12)), and the Ward identity at the parameters `j ≤ i ≤ j_fin`,
`|Δ√b| ≤ ℓ_in^{-1000} 𝓑` and `‖Δq_i‖₂ ≤ ℓ_in^{-900} H 𝓑` (`boxjump`), with
`𝓑 = ℓ_in^{12} n^{3/2} + 2ρ ∑_{j ≤ i ≤ j_fin} √(b_i)`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The trace of a diagonal block is at most `M` times the norm of the compression. -/
lemma sum_re_diag_le (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ∑ a, (Ψ (x, a) (x, a)).re ≤ (M : ℝ) * ‖siteProj M x * Ψ * siteProj M x‖ := by
  have e : ∀ a, (siteProj M x * Ψ * siteProj M x) (x, a) (x, a) = Ψ (x, a) (x, a) := fun a => by
    simp [siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc ∑ a, (Ψ (x, a) (x, a)).re ≤ ∑ _a : Fin M, ‖siteProj M x * Ψ * siteProj M x‖ :=
        Finset.sum_le_sum fun a _ => (Complex.re_le_norm _).trans
          (by rw [← e a]; exact QD.Lib.Walk.norm_entry_le_norm _ _ _)
    _ = _ := by simp

/-- `‖P Ψ_j P‖₂ ≤ √M 𝓑`. -/
lemma hs_weightFrom_le_B (Q : Finset (Fin 3 → ℤ)) (j jfin : ℕ) {ℓin ρ n : ℝ} (hℓ : 0 ≤ ℓin) (hρ : 0 < ρ)
    (hn : 0 ≤ n) (hQ : (Q.card : ℝ) ≤ n ^ 3) {γ : ℕ → ℝ} (hγ : γ 0 = 1) {h : ℕ → ℝ}
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : ℕ → Λ → ℝ)
    (hh : ∀ i ∈ Finset.Icc j jfin, 0 < h i) (hD : ∀ i ∈ Finset.Icc j jfin, ∀ x, (ρ * h i ^ 2)⁻¹ ≤ D i x)
    (hw₁ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = (G i)ᴴ * orbDiag (fun x => (D i x : ℂ)) * G i)
    (hw₂ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = G i * orbDiag (fun x => (D i x : ℂ)) * (G i)ᴴ) :
    hsNorm (orbProjSet M Q * M8.weightFrom j jfin ℓin γ h G * orbProjSet M Q) ≤
      √(M : ℝ) * (ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ Finset.Icc j jfin, √(M8.boxdataMass Q (G i))) := by
  refine (hs_weightFrom_le Q j jfin hℓ hρ hγ G D hh hD hw₁ hw₂).trans ?_
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hQn : √(Q.card : ℝ) ≤ n ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (Q.card : ℝ) ^ (1 / 2 : ℝ) ≤ (n ^ 3) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by norm_num)
      _ = n ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
        norm_num
  have e : ∀ i ∈ Finset.Icc j jfin, √((M : ℝ) * M8.boxdataMass Q (G i)) = √(M : ℝ) * √(M8.boxdataMass Q (G i)) :=
    fun i _ => Real.sqrt_mul hM0 _
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Real.sqrt_mul hM0, mul_add]
  have hs := Real.sqrt_nonneg (M : ℝ)
  refine add_le_add ?_ (le_of_eq (by ring))
  calc ℓin ^ 12 * (√(M : ℝ) * √(Q.card : ℝ)) = √(M : ℝ) * (ℓin ^ 12 * √(Q.card : ℝ)) := by ring
    _ ≤ √(M : ℝ) * (ℓin ^ 12 * n ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQn (pow_nonneg hℓ _)) hs

/-- The numeric factor of the second bound: `ℓ^{13} (2ℓ² + ℓ^{-1000}) ℓ^{-1000} ≤ ℓ^{-900}` for `ℓ ≥ 2`. -/
lemma boxjump_numeric {ℓin : ℝ} (hℓ : 2 ≤ ℓin) :
    ℓin ^ 13 * (2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ)) * ℓin ^ (-1000 : ℝ) ≤ ℓin ^ (-900 : ℝ) := by
  have h0 : 0 < ℓin := by linarith
  have h1 : 1 ≤ ℓin := by linarith
  have hs : ℓin ^ (-1000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have h3 : (3 : ℝ) ≤ ℓin ^ 2 := by nlinarith
  have hA : 2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ) ≤ ℓin ^ 4 := by
    have h2 : ℓin ^ 2 ≤ ℓin ^ 2 * ℓin ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    have e : ℓin ^ 4 = ℓin ^ 2 * ℓin ^ 2 := by ring
    have : (1 : ℝ) ≤ ℓin ^ 2 := by nlinarith
    nlinarith
  have hB : ℓin ^ 13 * ℓin ^ 4 = ℓin ^ (17 : ℝ) := by
    rw [← pow_add, ← Real.rpow_natCast]
    norm_num
  calc ℓin ^ 13 * (2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ)) * ℓin ^ (-1000 : ℝ)
      ≤ ℓin ^ 13 * ℓin ^ 4 * ℓin ^ (-1000 : ℝ) := by gcongr
    _ = ℓin ^ (-983 : ℝ) := by rw [hB, ← Real.rpow_add h0]; norm_num
    _ ≤ ℓin ^ (-900 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- The real arithmetic of the second bound. -/
lemma boxjump_real {m s k Y N ℓin H B : ℝ} (hm : 0 < m) (hℓ : 2 ≤ ℓin) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hk0 : 0 ≤ k) (hY0 : 0 ≤ Y) (hN0 : 0 ≤ N) (hs : s ≤ √m * (ℓin ^ 13 * H)) (hk : k ≤ ℓin ^ (-1000 : ℝ))
    (hY : Y ≤ √m * B) (hN : N ≤ 2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ)) :
    m⁻¹ * s * k * Y * N ≤ ℓin ^ (-900 : ℝ) * H * B := by
  have hnum := boxjump_numeric hℓ
  have hMM : m⁻¹ * √m * √m = 1 := by
    rw [mul_assoc, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  have hm' : 0 ≤ m⁻¹ := inv_nonneg.2 hm.le
  have h1 : m⁻¹ * s * k * Y * N ≤ m⁻¹ * (√m * (ℓin ^ 13 * H)) * ℓin ^ (-1000 : ℝ) * (√m * B) *
      (2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ)) := by
    have hℓ0 : 0 ≤ ℓin ^ (-1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    have a1 : m⁻¹ * s ≤ m⁻¹ * (√m * (ℓin ^ 13 * H)) := mul_le_mul_of_nonneg_left hs hm'
    have a2 := mul_le_mul a1 hk hk0 (by positivity)
    have a3 := mul_le_mul a2 hY hY0 (by positivity)
    exact mul_le_mul a3 hN hN0 (by positivity)
  have e : m⁻¹ * (√m * (ℓin ^ 13 * H)) * ℓin ^ (-1000 : ℝ) * (√m * B) * (2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ)) =
      (m⁻¹ * √m * √m) * (ℓin ^ 13 * (2 * ℓin ^ 2 + ℓin ^ (-1000 : ℝ)) * ℓin ^ (-1000 : ℝ)) * (H * B) := by ring
  rw [e, hMM, one_mul] at h1
  have hHB : 0 ≤ H * B := mul_nonneg hH hB
  calc m⁻¹ * s * k * Y * N ≤ _ := h1
    _ ≤ ℓin ^ (-900 : ℝ) * (H * B) := mul_le_mul_of_nonneg_right hnum hHB
    _ = ℓin ^ (-900 : ℝ) * H * B := by ring

/-- (13.29) for `Ψ = R R` with `R` Hermitian and invertible (inverse `Ri`), given `‖P Ψ P‖₂ ≤ √M 𝓑`. -/
lemma boxjump_core (Q : Finset (Fin 3 → ℤ)) (hM : 0 < M) {R Ri Ψ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hR : Rᴴ = R) (h₁ : Ri * R = 1) (h₂ : R * Ri = 1) (hRR : R * R = Ψ) {ℓin H B : ℝ} (hℓ : 2 ≤ ℓin) (hH : 0 ≤ H)
    (hB : 0 ≤ B) (hY : hsNorm (orbProjSet M Q * Ψ * orbProjSet M Q) ≤ √(M : ℝ) * B) (hΨ : ‖Ψ‖ ≤ ℓin ^ 13 * H ^ 2)
    (hΨx : ∀ x, ‖siteProj M x * Ψ * siteProj M x‖ ≤ ℓin ^ 13) (hK : ‖Ri * (G' - G) * Ri‖ ≤ ℓin ^ (-1000 : ℝ))
    (hN : ‖Ri * G * Ri‖ ≤ ℓin ^ 2) :
    |√(M8.boxdataMass Q G') - √(M8.boxdataMass Q G)| ≤ ℓin ^ (-1000 : ℝ) * B ∧
      √(∑ x, ‖M8.boxdataQ₁ Q G' x - M8.boxdataQ₁ Q G x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * H * B ∧
      √(∑ x, ‖M8.boxdataQ₂ Q G' x - M8.boxdataQ₂ Q G x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * H * B := by
  subst hRR
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  have hs1 : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      √((M : ℝ) * M8.boxdataMass Q A) = √(M : ℝ) * √(M8.boxdataMass Q A) := fun A => Real.sqrt_mul hM0.le _
  have hY0 : 0 ≤ hsNorm (orbProjSet M Q * (R * R) * orbProjSet M Q) := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · have h1 := abs_sqrt_boxdataMass_sub_le Q (G := G) (G' := G') hR h₁ h₂
    rw [hs1, hs1, ← mul_sub, abs_mul, abs_of_pos hsM] at h1
    have h2 : ‖Ri * (G' - G) * Ri‖ * hsNorm (orbProjSet M Q * (R * R) * orbProjSet M Q) ≤
        ℓin ^ (-1000 : ℝ) * (√(M : ℝ) * B) := mul_le_mul hK hY hY0 (Real.rpow_nonneg (by linarith) _)
    have h3 : √(M : ℝ) * |√(M8.boxdataMass Q G') - √(M8.boxdataMass Q G)| ≤
        √(M : ℝ) * (ℓin ^ (-1000 : ℝ) * B) := by linarith
    exact le_of_mul_le_mul_left h3 hsM
  have hτ : ∀ x, ∑ a, ((R * R) (x, a) (x, a)).re ≤ (M : ℝ) * ℓin ^ 13 := fun x =>
    (sum_re_diag_le (R * R) x).trans (mul_le_mul_of_nonneg_left (hΨx x) hM0.le)
  have hN' : ‖Ri * G' * Ri‖ ≤ ℓin ^ 2 + ℓin ^ (-1000 : ℝ) := by
    have e : Ri * G' * Ri = Ri * G * Ri + Ri * (G' - G) * Ri := by noncomm_ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hN hK)
  have hsq : √(‖R * R‖ * ((M : ℝ) * ℓin ^ 13)) ≤ √(M : ℝ) * (ℓin ^ 13 * H) := by
    have e : √(M : ℝ) * (ℓin ^ 13 * H) = √((M : ℝ) * (ℓin ^ 13 * H) ^ 2) := by
      rw [Real.sqrt_mul hM0.le, Real.sqrt_sq (by positivity)]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have hc : 0 ≤ (M : ℝ) * ℓin ^ 13 := by positivity
    calc ‖R * R‖ * ((M : ℝ) * ℓin ^ 13) ≤ ℓin ^ 13 * H ^ 2 * ((M : ℝ) * ℓin ^ 13) := mul_le_mul_of_nonneg_right hΨ hc
      _ = (M : ℝ) * (ℓin ^ 13 * H) ^ 2 := by ring
  have hfin := boxjump_real hM0 hℓ hH hB (norm_nonneg _) hY0
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsq hK hY (N := ‖Ri * G * Ri‖ + ‖Ri * G' * Ri‖) (by linarith)
  have hτ0 : (0 : ℝ) ≤ ℓin ^ 13 := by positivity
  exact ⟨(l2_boxdataQ₁_sub_le Q (G := G) (G' := G') hR h₁ h₂ hτ0 hτ).trans hfin,
    (l2_boxdataQ₂_sub_le Q (G := G) (G' := G') hR h₁ h₂ hτ0 hτ).trans hfin⟩

/-- **(13.29)** (proof of Lemma 13.10), deterministically at one correction and one parameter `j`: `G`, `G'` are the
resolvents before and after the correction, `Ψ = Ψ_j` is built from `G`, the hypotheses are (13.17) (`hK`), (13.13)
(`hN`), the sizes (13.12) (`hΨ`, `hΨx`) and the Ward identity with `D ≥ (ρ h_i²)⁻¹` at `j ≤ i ≤ j_fin`. -/
theorem boxjump (Q : Finset (Fin 3 → ℤ)) (hM : 0 < M) (j jfin : ℕ) {ℓin ρ n H : ℝ} (hℓ : 2 ≤ ℓin) (hρ : 0 < ρ)
    (hn : 0 ≤ n) (hQ : (Q.card : ℝ) ≤ n ^ 3) (hH : 0 ≤ H) {γ : ℕ → ℝ} (hγ : γ 0 = 1) {h : ℕ → ℝ} (hh : ∀ i, 0 < h i)
    (G G' : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : ℕ → Λ → ℝ)
    (hD : ∀ i ∈ Finset.Icc j jfin, ∀ x, (ρ * h i ^ 2)⁻¹ ≤ D i x)
    (hw₁ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = (G i)ᴴ * orbDiag (fun x => (D i x : ℂ)) * G i)
    (hw₂ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = G i * orbDiag (fun x => (D i x : ℂ)) * (G i)ᴴ)
    (hΨ : ‖M8.weightFrom j jfin ℓin γ h G‖ ≤ ℓin ^ 13 * H ^ 2)
    (hΨx : ∀ x, ‖siteProj M x * M8.weightFrom j jfin ℓin γ h G * siteProj M x‖ ≤ ℓin ^ 13)
    (hK : ‖cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G) * (G' j - G j) *
      cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G)‖ ≤ ℓin ^ (-1000 : ℝ))
    (hN : ‖cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G) * G j *
      cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G)‖ ≤ ℓin ^ 2) :
    let B := ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ Finset.Icc j jfin, √(M8.boxdataMass Q (G i))
    |√(M8.boxdataMass Q (G' j)) - √(M8.boxdataMass Q (G j))| ≤ ℓin ^ (-1000 : ℝ) * B ∧
      √(∑ x, ‖M8.boxdataQ₁ Q (G' j) x - M8.boxdataQ₁ Q (G j) x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * H * B ∧
      √(∑ x, ‖M8.boxdataQ₂ Q (G' j) x - M8.boxdataQ₂ Q (G j) x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * H * B := by
  intro B
  have hℓ0 : 0 < ℓin := by linarith
  have hpos : (M8.weightFrom j jfin ℓin γ h G).PosDef :=
    (QD.Lib.M8Shared.weight_facts (Finset.Icc j jfin) {0} hℓ0 γ hh G).1
  obtain ⟨-, hR, hRR, hRRi, hRiR, -⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hpos
  have hB0 : 0 ≤ B := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc j jfin) => Real.sqrt_nonneg (M8.boxdataMass Q (G i))
    positivity
  exact boxjump_core Q hM hR hRiR hRRi hRR hℓ hH hB0
    (hs_weightFrom_le_B Q j jfin hℓ0.le hρ hn hQ hγ G D (fun i _ => hh i) hD hw₁ hw₂) hΨ hΨx hK hN

end QD.M8Square
