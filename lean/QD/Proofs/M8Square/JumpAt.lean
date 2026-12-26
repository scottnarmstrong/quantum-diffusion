module

public import QD.Proofs.M8Square.BoxJump
public import QD.Statements.M4.Ward
public import QD.Lib.M8Sizes
public import QD.Lib.M8SquareShared

/-!
# Lemma 13.10, Step 2 at a correction: the inputs of `boxjump` at one time

The pieces of (13.29) at a correction time `t`, for the left value `H` of the path:
* `weightMatrix_congr`: the weight only reads the resolvents at its own parameters;
* `boxjump_of_sizes`: `boxjump` with the sizes (13.12) of `Ψ_j` obtained from the order-zero bounds of (8.7) at the
  parameters `j ≤ i ≤ j_fin` (`QD.Lib.M8Sizes.weight_sizes` with `P = [j, j_fin]`, `K = {0}`, `H = h_j`);
* `ward_at`: (8.18) with `D = η + τ S Im g ≥ (2R h²)⁻¹` from Lemma 8.12 without continuation (`QD.Ward.Stmt`), at an
  upper solution with the basic bounds ("`η_j + τ(S Im g)_x ≥ R⁻²h⁻²`").
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

open QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The weight of (13.11) only reads the resolvents at its own parameters. -/
lemma weightMatrix_congr (P : Finset ℕ) (K : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ h : ℕ → ℝ)
    {G G' : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : ∀ i ∈ P, G i = G' i) :
    M8.weightMatrix P K ℓin γ h G = M8.weightMatrix P K ℓin γ h G' := by
  unfold M8.weightMatrix
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [hG i hi]

/-- **(13.29) from the order-zero bounds of (8.7)** at the parameters `j ≤ i ≤ j_fin`: the sizes of `Ψ_j`
((13.12), `H = h_j`) come from `weight_sizes`, the rest is `boxjump`. -/
theorem boxjump_of_sizes (Q : Finset (Fin 3 → ℤ)) (hM : 0 < M) (j jfin : ℕ) {ℓin ρ n R K : ℝ} (hℓ : 2 ≤ ℓin)
    (hρ : 0 < ρ) (hn : 0 ≤ n) (hQ : (Q.card : ℝ) ≤ n ^ 3) {γ : ℕ → ℝ} (hγ : γ 0 = 1) {h : ℕ → ℝ}
    (hh : ∀ i, 0 < h i) (hR0 : 0 ≤ R) (hRL : R ≤ ℓin) (hRs : R ≤ ℓin ^ (1 / 4 : ℝ)) (hK : 1 ≤ K)
    (h1600 : 1600 * K ^ 4 ≤ ℓin) (hh1 : 1 ≤ h j) (hhj : ∀ i ∈ Finset.Icc j jfin, h i ≤ h j)
    (hcard : ((Finset.Icc j jfin).card : ℝ) ≤ K * ℓin)
    (G G' : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : ℕ → Λ → ℝ)
    (hD : ∀ i ∈ Finset.Icc j jfin, ∀ x, (ρ * h i ^ 2)⁻¹ ≤ D i x)
    (hw₁ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = (G i)ᴴ * orbDiag (fun x => (D i x : ℂ)) * G i)
    (hw₂ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = G i * orbDiag (fun x => (D i x : ℂ)) * (G i)ᴴ)
    (hsz : ∀ i ∈ Finset.Icc j jfin, ‖orbDisplaceNorm γ 0 (G i)‖ ≤ 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * h i ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ 0 (G i)‖ ≤ 5 * R ^ 2 * h i ∧
        ‖orbDisplaceNorm γ 0 (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * h i)
    (hJ : ‖cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G) * (G' j - G j) *
      cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G)‖ ≤ ℓin ^ (-1000 : ℝ))
    (hN : ‖cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G) * G j *
      cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin ℓin γ h G)‖ ≤ ℓin ^ 2) :
    let B := ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ Finset.Icc j jfin, √(M8.boxdataMass Q (G i))
    |√(M8.boxdataMass Q (G' j)) - √(M8.boxdataMass Q (G j))| ≤ ℓin ^ (-1000 : ℝ) * B ∧
      √(∑ x, ‖M8.boxdataQ₁ Q (G' j) x - M8.boxdataQ₁ Q (G j) x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * h j * B ∧
      √(∑ x, ‖M8.boxdataQ₂ Q (G' j) x - M8.boxdataQ₂ Q (G j) x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * h j * B := by
  have hL1 : 1 ≤ ℓin := by linarith
  have hKc : (({0} : Finset (Fin 3 → ℕ)).card : ℝ) ≤ (K * ℓin) ^ 3 := by
    rw [Finset.card_singleton, Nat.cast_one]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK hL1)
  obtain ⟨hΨ, hΨx⟩ := QD.Lib.M8Sizes.weight_sizes (Finset.Icc j jfin) {0} (γ := γ) (G := G) hh hL1 hR0 hRL hRs hK
    h1600 hh1 hhj hcard hKc fun i hi k hk => by
      rw [Finset.mem_singleton] at hk
      subst hk
      exact hsz i hi
  exact boxjump Q hM j jfin hℓ hρ hn hQ (by linarith [hh j]) hγ hh G G' D hD hw₁ hw₂ hΨ hΨx hJ hN

/-- **(8.18) at an upper solution with the basic bounds** (Lemma 8.12 without continuation), with
`D = η + τ S Im g ≥ (2R h²)⁻¹`. -/
lemma ward_at (hWard : QD.Ward.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E η : ℝ} (hE : E ∈ Set.Icc a b) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {L s₀ sF t : ℝ} (hL : 2 ≤ L) (hs₀ : 1 / 2 ≤ s₀) (hsF : s₀ < sF) (hsF1 : sF < 1) (ht0 : s₀ ≤ t) (ht1 : t ≤ sF)
    {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g : Λ → ℂ} (hH₀ : H₀.IsHermitian) (hH : H.IsHermitian)
    (hg₀ : IsUpperSolution H₀ (walkMatrix cf Λ) s₀ ⟨E, η⟩ g₀) (hg : IsUpperSolution H (walkMatrix cf Λ) t ⟨E, η⟩ g)
    {qpol qstar qmax : ℕ} (hqpol : 1 ≤ qpol)
    (hpow : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ)) (hq1 : 1 ≤ qstar) (hq2 : qstar ≤ qmax)
    (hbb : M4.BasicBounds n L (M8.radius L) (heightLength (1 - t) η)
      (shiftedResolvent H₀ (walkMatrix cf Λ) s₀ ⟨E, η⟩ g₀) (shiftedResolvent H (walkMatrix cf Λ) t ⟨E, η⟩ g)) :
    let G := shiftedResolvent H (walkMatrix cf Λ) t ⟨E, η⟩ g
    let D : Λ → ℝ := fun x => η + (1 - t) * (walkMatrix cf Λ *ᵥ fun y => (g y).im) x
    matImPart G = Gᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G ∧
      matImPart G = G * orbDiag (fun x => ((D x : ℝ) : ℂ)) * Gᴴ ∧
      ∀ x, (2 * M8.radius L * heightLength (1 - t) η ^ 2)⁻¹ ≤ D x := by
  intro G D
  obtain ⟨C, -, hW⟩ := hWard cstar hc0 hc12 a b ha hab hb
  rw [← lengthR_tenPow16_eq_radius] at hbb
  have h := (hW qpol qstar 1 [] (1 / 10 ^ 16) (by positivity) le_rfl L hL n Λ hcube cf hcf hdeg M hM E η hE hη0 hη1
    s₀ s₀ sF t hs₀ le_rfl hsF hsF1.le (fun _ => hsF1) ht0 ht1 H₀ H g₀ g hH₀ hH (Or.inl hg₀) (Or.inl hg) false 0 [] qmax
    rfl (fun h => absurd h Bool.false_ne_true) (fun _ => ⟨rfl, hsF1, hqpol, hpow, hq1, hq2⟩)
    ⟨hbb, fun h => absurd h Bool.false_ne_true⟩).1
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x => le_trans ?_ (h3 x)⟩
  rw [lengthR_tenPow16_eq_radius]
  have hR0 : 0 ≤ M8.radius L := Real.rpow_nonneg (by linarith) _
  have hR : 0 ≤ (M8.radius L)⁻¹ * (heightLength (1 - t) η ^ 2)⁻¹ := by positivity
  rw [mul_inv, mul_inv]
  have e : (2 : ℝ)⁻¹ * (M8.radius L)⁻¹ * (heightLength (1 - t) η ^ 2)⁻¹ =
      (1 / 2) * ((M8.radius L)⁻¹ * (heightLength (1 - t) η ^ 2)⁻¹) := by ring
  have e' : 9 / 10 * (M8.radius L)⁻¹ * (heightLength (1 - t) η ^ 2)⁻¹ =
      (9 / 10) * ((M8.radius L)⁻¹ * (heightLength (1 - t) η ^ 2)⁻¹) := by ring
  rw [e, e']
  exact mul_le_mul_of_nonneg_right (by norm_num) hR

end QD.M8Square
