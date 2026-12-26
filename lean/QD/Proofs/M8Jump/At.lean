module

public import QD.Statements.M1.M1Inverse
public import QD.Proofs.M8Jump.Deriv
public import QD.Proofs.M8Jump.Setup
public import QD.Lib.M8Shared
public import QD.Lib.M8Sizes
public import QD.Lib.MomentKernel

/-!
# Lemma 13.7 at one parameter `z_j`

The weights `Ψ₋`, `Ψ_j`, the bounds on `G`, (13.13), (13.12) and (13.15)
at `z_j` give the data of `QD.Proofs.M8Jump.Core`, hence the bounds for the change and for the derivative.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Filter QD.Lib.M8Shared QD.Lib.M8Sizes

namespace QD.M8Jump

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖Ψ₋‖ ≤ ℓ_in^{13} h̃²`, (13.12) for the retained orders, with `K` bounding the numbers of parameters and orders. -/
lemma norm_retained_le {jfin qm : ℕ} {L K R hT : ℝ} {γ h : ℕ → ℝ} {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hh : ∀ i, 0 < h i) (hL1 : 1 ≤ L) (hR0 : 0 ≤ R) (hRL : R ≤ L) (hRsmall : R ≤ L ^ (1 / 4 : ℝ)) (hK : 1 ≤ K)
    (h1600 : 1600 * K ^ 4 ≤ L) (hT1 : 1 ≤ hT) (hjT : ∀ i, h i ≤ hT) (hjfK : (jfin : ℝ) + 1 ≤ K * L)
    (hqm : (qm : ℝ) + 1 ≤ K * L)
    (hall : ∀ i, i ≤ jfin → ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm →
      ‖orbDisplaceNorm γ k (G i)‖ ≤ 28 * R * L ^ (1 / 10 ^ 4 : ℝ) * h i ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k (G i)‖ ≤ 5 * R ^ 2 * h i ∧
        ‖orbDisplaceNorm γ k (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * h i) :
    ‖M8.weightRetained jfin qm L γ h G‖ ≤ L ^ 13 * hT ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hret : ∀ k ∈ M8.ordersUpTo (qm - 3), multiIndexAbs k ≤ qm := fun k hk =>
    (QD.Lib.OrdersUpTo.mem_ordersUpTo.1 hk).trans (Nat.sub_le _ _)
  have hKc : ((M8.ordersUpTo (qm - 3)).card : ℝ) ≤ (K * L) ^ 3 := by
    have h1 : (M8.ordersUpTo (qm - 3)).card ≤ (qm + 1) ^ 3 :=
      (card_ordersUpTo_le _).trans (Nat.pow_le_pow_left (by omega) 3)
    refine le_trans (by exact_mod_cast h1 : ((M8.ordersUpTo (qm - 3)).card : ℝ) ≤ ((qm : ℝ) + 1) ^ 3) ?_
    exact pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hqm 3
  have hPc : ((Finset.range (jfin + 1)).card : ℝ) ≤ K * L := by
    rw [Finset.card_range, Nat.cast_add_one]
    exact hjfK
  exact (weight_sizes (Finset.range (jfin + 1)) (M8.ordersUpTo (qm - 3)) (γ := γ) (G := G) hh hL1 hR0 hRL
    hRsmall (by linarith) h1600 hT1 (fun i _ => hjT i) hPc hKc fun i hi k hk =>
    hall i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) k (hret k hk)).1

/-- **The lemma at one parameter** (proof of Lemma 13.7), from the bounds at `z` before the correction, (13.13) (`hWk`, `hW3`) and
(13.15) (`hins`). -/
lemma jump_at (inv : QD.M1Inverse.Stmt) (split : QD.M2SplitClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM0 : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (hthalf : 1 / 2 ≤ t) (ht11 : t ≤ 1) {z : ℂ}
    {A : ℝ} (hA2 : A < 2) (hzre : |z.re| ≤ A) (hzpos : 0 < z.im) (hz1 : z.im ≤ 1) {g : Λ → ℂ}
    (hup : IsUpperSolution H (walkMatrix cf Λ) t z g) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j jfin : ℕ)
    (hGj : G j = shiftedResolvent H (walkMatrix cf Λ) t z g) {L R Cvol C μ : ℝ} (h1000 : 1000 ≤ L)
    (h16C : 16 * C ^ 2 ≤ L) (hR1 : 1 ≤ R) (hR7 : R ^ 7 ≤ L) (hCvol : 0 < Cvol) (hlog : Cvol * Real.log L ≤ R)
    (hcard : (Fintype.card Λ : ℝ) ≤ L ^ Cvol) (hτL : 1 - t ≤ L ^ (-2 : ℝ)) (h4CK : 4 * (256 / (4 - A ^ 2)) ≤ L)
    (hμ : 0 < μ) (hμ16 : μ ≤ 1 / 16) (hj : ℕ → ℝ) (hjpos : ∀ i, 0 < hj i) (hτh : (1 - t) * hj j ^ 2 ≤ 1)
    (hIm : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2)
    (hXK : matOpNorm (twoRes (G j) (G j) - walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)) ≤ μ * hj j ^ 2)
    {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) {𝒦 : Finset (Fin 3 → ℕ)} (h0mem : (0 : Fin 3 → ℕ) ∈ 𝒦)
    (hdown : ∀ k ∈ 𝒦, ∀ c ≤ k, c ∈ 𝒦) (hsplit : ∀ k ∈ 𝒦, SplitBound γ k C)
    {Ψm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨm : Ψm = M8.weightMatrix (Finset.range (jfin + 1)) 𝒦 L γ hj G)
    (hPn' : (1 - t) * ‖Ψm‖ ≤ L ^ 13)
    (hσ : ∀ x : Λ, ‖siteProj M x * G j‖ ≤ 5 * R ^ 2 * hj j ∧ ‖G j * siteProj M x‖ ≤ 5 * R ^ 2 * hj j)
    (hWk : ∀ k ∈ 𝒦,
      matOpNorm (orbDisplaceNorm γ k (G j) * cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm) ≤ hj j ∧
      matOpNorm (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm * orbDisplaceNorm γ k (G j)) ≤ hj j ∧
      matOpNorm (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm * orbDisplaceNorm γ k (G j) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm) ≤ L ^ (2 : ℕ) ∧
      ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k (G j) * cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm) +
        matOpNorm (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm * orbDisplaceNorm γ k (G j) * siteProj M x) ≤ L ^ (9 : ℕ))
    (hW3 : matOpNorm (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin L γ hj G) * orbDisplaceNorm γ 0 (G j) *
      cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin L γ hj G)) ≤ L ^ (2 : ℕ))
    {N : ℕ} (part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hpartH : ∀ i, (part i).IsHermitian)
    (hins : ∀ T : Finset (Fin N), ∀ k ∈ 𝒦,
      matOpNorm (cfc Real.sqrt Ψm * orbDisplaceNorm γ k (∑ i ∈ T, part i) * cfc Real.sqrt Ψm) ≤ L ^ (-9800 : ℝ))
    {u : ℝ} (hu : |u| ≤ 1) :
    (∀ gu : Λ → ℂ, IsUpperSolution (H + (u : ℂ) • ∑ i, part i) (walkMatrix cf Λ) t z gu →
      Small γ 𝒦 L (hj j) (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin L γ hj G))
        (shiftedResolvent (H + (u : ℂ) • ∑ i, part i) (walkMatrix cf Λ) t z gu - G j)) ∧
    ∀ (T : Finset (Fin N)) (gc : ℝ → Λ → ℂ),
      (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • ∑ i, part i + (ε : ℂ) • ∑ i ∈ T, part i) (walkMatrix cf Λ) t z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (H + (u : ℂ) • ∑ i, part i + (ε : ℂ) • ∑ i ∈ T, part i)
          (walkMatrix cf Λ) t z (gc ε))) (Matrix.of.symm dG) 0 ∧
        Small γ 𝒦 L (hj j) (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin L γ hj G)) dG := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have ht00 : 0 ≤ t := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  have h2L : (L : ℝ) ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
  have h9L : (L : ℝ) ^ (9 : ℕ) = L ^ (9 : ℝ) := (Real.rpow_natCast L 9).symm
  have h13L : (L : ℝ) ^ (13 : ℕ) = L ^ (13 : ℝ) := (Real.rpow_natCast L 13).symm
  simp only [QD.Lib.Moment.matOpNorm_eq_norm] at hWk hW3 hXK hins
  have hΨjpos : (M8.weightFrom j jfin L γ hj G).PosDef := (weight_facts (Finset.Icc j jfin) {0} hL0 γ hjpos G).1
  have hΨpos : Ψm.PosDef := hΨm ▸ (weight_facts (Finset.range (jfin + 1)) 𝒦 hL0 γ hjpos G).1
  have hdom : ((((1 : ℝ)) : ℂ) • Ψm - M8.weightFrom j jfin L γ hj G).PosSemidef := by
    rw [hΨm]
    exact weightFrom_le_retained h0mem j jfin L γ hj hjpos G
  -- `𝓘 = (1 - τX⁺⁺S)⁻¹`
  have hhalf : ‖((1 - t : ℝ) : ℂ) • (twoRes (G j) (G j) * cplx (walkMatrix cf Λ))‖ ≤ 1 / 2 :=
    norm_tau_X_S_le hA2 hzre hzpos hz1 hcf0 hdeg hthalf ht11 hL1 hτL h4CK hμ hμ16 hτh _ hXK
  obtain ⟨hKu, hρ⟩ := isUnit_and_rows_le inv hc0 hc12 hbox hcf hdeg hM0 hH ht00 ht11 hzpos hup hGj hR1 hL1 hCvol
    hlog hcard hIm hhalf
  -- the weights
  obtain ⟨Pj, hPj⟩ : ∃ Pj, Pj = cfc Real.sqrt (M8.weightFrom j jfin L γ hj G) := ⟨_, rfl⟩
  obtain ⟨Qj, hQj⟩ : ∃ Qj, Qj = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (M8.weightFrom j jfin L γ hj G) := ⟨_, rfl⟩
  obtain ⟨-, -, -, hPQj, hQPj, -⟩ : _ ∧ _ ∧ _ ∧ Pj * Qj = 1 ∧ Qj * Pj = 1 ∧ _ := by
    rw [hPj, hQj]
    exact cfc_sqrt_facts hΨjpos
  obtain ⟨P, hP⟩ : ∃ P, P = cfc Real.sqrt Ψm := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Ψm := ⟨_, rfl⟩
  obtain ⟨-, hPH, hPP, hPQ, hQP, -⟩ : _ ∧ Pᴴ = P ∧ P * P = Ψm ∧ P * Q = 1 ∧ Q * P = 1 ∧ _ := by
    rw [hP, hQ]
    exact cfc_sqrt_facts hΨpos
  have hPn : (1 - t) * ‖P‖ ^ 2 ≤ L ^ (13 : ℝ) := by
    have h1 : ‖P‖ ^ 2 = ‖Ψm‖ := by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hPH, hPP]
    rw [h1, ← h13L]
    exact hPn'
  have hPjn : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖Pj * Z * Pj‖ ≤ ‖P * Z * P‖ := fun Z => by
    rw [hPj, hP]
    exact (norm_sqrt_conj_le hΨjpos hΨpos zero_le_one hdom Z).trans_eq (one_mul _)
  rw [← hQj] at hW3 ⊢
  rw [← hP] at hins
  rw [← hQ] at hWk
  have hends : ∀ k ∈ 𝒦, ‖orbDisplaceNorm γ k (G j) * Q‖ ≤ hj j ∧ ‖Q * orbDisplaceNorm γ k (G j)‖ ≤ hj j ∧
      ‖Q * orbDisplaceNorm γ k (G j) * Q‖ ≤ L ^ (2 : ℝ) ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k (G j) * Q‖ ≤ L ^ (9 : ℝ) ∧
        ‖Q * orbDisplaceNorm γ k (G j) * siteProj M x‖ ≤ L ^ (9 : ℝ) := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hWk k hk
    refine ⟨h1, h2, h3.trans_eq h2L, fun x => ?_⟩
    have h5 := (h4 x).trans_eq h9L
    exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) h5, le_trans (le_add_of_nonneg_left (norm_nonneg _)) h5⟩
  -- the data at `z`
  have F : Facts (⟨cf, t, L, R, C, z, H, g, G j, γ, 𝒦, P, Q, Pj, Qj, hj j⟩ : Data Λ M) :=
    { split := split, hM0 := hM0, hcf0 := hcf0, hdeg := hdeg, h1000 := h1000, h16C := h16C, hR1 := hR1, hR7 := hR7,
      ht00 := ht00, ht11 := ht11, hh0 := hjpos j, hτh := hτh, hγ := hγ, hH := hH, hup := hup, hGj := hGj,
      hIm := fun x => (hIm x).1, hKu := hKu, hρ := hρ, hQP := hQP, hPQ := hPQ, hPn := hPn, hQPj := hQPj, hPQj := hPQj,
      hPjn := hPjn, hQjG := hW3.trans_eq h2L, h0mem := h0mem, hdown := hdown, hsplit := hsplit, hends := hends,
      hσ := hσ }
  have hsubH : ∀ T : Finset (Fin N), (∑ i ∈ T, part i).IsHermitian := fun T =>
    Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h1 h2 => h1.add h2) Matrix.isHermitian_zero
      fun i _ => hpartH i
  have hWH : ((u : ℂ) • ∑ i, part i).IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, star_smul, (hsubH Finset.univ).apply, Complex.star_def, Complex.conj_ofReal]
  have hWP : ∀ a ∈ 𝒦, ‖P * orbDisplaceNorm γ a ((u : ℂ) • ∑ i, part i) * P‖ ≤ L ^ (-9800 : ℝ) := by
    intro a ha
    have e : orbDisplaceNorm γ a ((u : ℂ) • ∑ i, part i) = (u : ℂ) • orbDisplaceNorm γ a (∑ i, part i) := by
      ext p q
      simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hins Finset.univ a ha)
  exact ⟨fun gu hgu => F.change_small hWH hWP gu hgu, fun T gc hgc =>
    F.deriv_small hWH (hsubH T) hWP (fun a ha => hins T a ha) gc hgc⟩

end QD.M8Jump
