module

public import QD.Proofs.M9Removal.Tools
public import QD.Lib.M9RemovalShift
public import QD.Lib.Resolvent
public import QD.Lib.ShiftedArg
public import QD.Lib.SchurComplement

/-!
# Removing a correction: Steps 1 and 2 (proof of Lemma 14.17)

With `G' = (H - E - τ diag(S g̃))⁻¹`: its blocks are bounded by the Ward identities (Step 1). It is `G̃ - G̃ΨG̃` with the decaying
inverse `Ψ` on the support (Step 2). This gives its weighted bound, the fixed shift (14.30) and the reverse comparison
`Im G' ⪰ c Im G⁰`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Removal

open QD.Lib.M9RemovalBlocks QD.Lib.M9RemovalWeighted QD.Lib.M9RemovalSupport QD.Lib.M9RemovalShift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `S v ≥ v/2` for `v ≥ 0`, when `S ≥ 0` has diagonal at least `1/2`. -/
lemma half_le_mulVec {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hSd : ∀ x, 1 / 2 ≤ S x x) {v : Λ → ℝ}
    (hv : ∀ x, 0 ≤ v x) (x : Λ) : v x / 2 ≤ (S *ᵥ v) x := by
  rw [Matrix.mulVec, dotProduct]
  calc v x / 2 ≤ S x x * v x := by nlinarith [hv x, hSd x]
    _ ≤ ∑ y, S x y * v y :=
        single_le_sum (f := fun y => S x y * v y) (fun y _ => mul_nonneg (hS0 x y) (hv y)) (mem_univ x)

/-- `shiftedArg (H - V) + V = shiftedArg H`. -/
lemma shiftedArg_sub_add (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) :
    shiftedArg (H - V) S s z g + V = shiftedArg H S s z g := by
  unfold shiftedArg
  abel

lemma block_neg (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (-Z) x y = -block Z x y := by
  ext a b
  rfl

/-- **Steps 1 and 2.** -/
theorem step12 {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gt : Λ → ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ} {z0 : ℂ}
    {A : Finset (Fin 3 → ℤ)} {Cpr q J Cp κ υ δ₀ Kt v : ℝ}
    (hH : H.IsHermitian) (hs : 0 < 1 - s) (hS0 : ∀ x y, 0 ≤ S x y) (hSd : ∀ x, 1 / 2 ≤ S x x)
    (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) (hCp : 0 ≤ Cp)
    (hprod : ∀ x u y : Fin 3 → ℤ, profile Cpr q J x u * profile Cpr q J u y ≤
      Cp * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y))
    (hz0 : 0 < z0.im) (hκ : 0 ≤ κ) (hG0 : ∀ x y, ‖block (H - z0 • 1)⁻¹ x y‖ ≤ κ)
    (hυ0 : 0 ≤ υ) (hυ : ‖(H - z0 • 1) - shiftedArg H S s E gt‖ ≤ υ)
    (hgt : SolvesShifted (H - V) S s E gt) (hδ₀ : 0 < δ₀) (hgtim : ∀ x, δ₀ ≤ (gt x).im)
    (hKt0 : 0 ≤ Kt) (hKt : ∀ x y, ‖block (shiftedResolvent (H - V) S s E gt) x y‖ ≤ Kt * profile Cpr q J x.1 y.1)
    (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A)
    (hVr : ∀ x y : Λ, block V x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hv : ‖V‖ ≤ v) {K1 ψ Kψ KG : ℝ}
    (hK1b : κ + √(κ / z0.im) * υ * (√(2 * (κ / ((1 - s) * δ₀ / 2))) + √(κ / z0.im) * υ / ((1 - s) * δ₀ / 2)) ≤ K1)
    (hψb : v + v * ((A.card : ℝ) ^ 2 * K1) * v ≤ ψ)
    (hKψb : ψ * (1 + 2 * (A.card : ℝ)) ^ ((q + 1) / 2) +
      ψ ^ 2 * ((A.card : ℝ) ^ 2 * (Kt * (A.card : ℝ) ^ ((q + 1) / 2))) ≤ Kψ)
    (hKGb : Kt + 2 * Cp * A.card * (2 * Cp * A.card * Kt * Kψ) * Kt ≤ KG) :
    let A' := shiftedArg H S s E gt
    let Gt := shiftedResolvent (H - V) S s E gt
    let δ := (1 - s) * δ₀ / 2
    let L := Cpr * q * J
    IsUnit A' ∧ ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) KG A'⁻¹ ∧ Kt ≤ KG ∧
      ∑ x : Λ, ‖block (A'⁻¹ - Gt) x x‖ ^ 2 ≤ (ψ * Kt * Kt) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * L)) ∧
      ‖twoRes A'⁻¹ A'⁻¹ - twoRes Gt Gt‖ ^ 2 ≤
        (2 * (ψ * Kt * Kt) * KG) ^ 2 * (54 * L ^ 2 * ((A.card : ℝ) ^ 4 * (54 * L))) ∧
      ‖twoRes A'⁻¹ A'⁻¹ᴴ - twoRes Gt Gtᴴ‖ ^ 2 ≤
        (2 * (ψ * Kt * Kt) * KG) ^ 2 * (54 * L ^ 2 * ((A.card : ℝ) ^ 4 * (54 * L))) ∧
      (matImPart A'⁻¹ - ((δ / (z0.im * (1 + z0.im⁻¹ * υ) ^ 2) : ℝ) : ℂ) • matImPart (H - z0 • 1)⁻¹).PosSemidef := by
  intro A' Gt δ L
  set P : Λ → Λ → ℝ := fun u v => profile Cpr q J u.1 v.1 with hP
  have hL0 : 0 < Cpr * q * J := one_pos.trans_le hL
  have hP0 : ∀ u v : Λ, 0 ≤ P u v := fun u v => (QD.Lib.M9RemovalProfile.profile_pos hL0 _ _).le
  have hδ : 0 < δ := by positivity
  set At := shiftedArg (H - V) S s E gt with hAt
  have hAtu : IsUnit At := hgt.1
  have hsum : At + V = A' := shiftedArg_sub_add H V S s E gt
  -- Step 1
  set d : Λ → ℝ := fun x => (E : ℂ).im + (1 - s) * (S *ᵥ fun y => (gt y).im) x with hd
  have hd' : ∀ x, δ ≤ d x := by
    intro x
    have h1 := half_le_mulVec hS0 hSd (v := fun y => (gt y).im) (fun y => hδ₀.le.trans (hgtim y)) x
    have h2 := hgtim x
    simp only [hd, Complex.ofReal_im, zero_add]
    change (1 - s) * δ₀ / 2 ≤ _
    nlinarith
  have hA'u : IsUnit A' := QD.Lib.Resolvent.isUnit_arg hH s E gt fun x => hδ.trans_le (hd' x)
  have hA'd := QD.Lib.ShiftedArg.arg_sub_conj H hH S s (E : ℂ) gt
  have hA₀u : IsUnit (H - z0 • 1) := QD.Lib.SchurComplement.isUnit_sub_smul hH hz0
  have hA₀d := QD.Lib.M9RemovalWard.sub_conj_of_hermitian hH z0
  have hblock : ∀ x y, ‖block A'⁻¹ x y‖ ≤ K1 := fun x y =>
    (QD.Lib.M9RemovalWard.step1_block hA₀u hA'u hz0 hδ hκ hυ0 hA₀d hd' hA'd hυ hG0 x y).trans hK1b
  have hK1 : 0 ≤ K1 := le_trans (by positivity) hK1b
  -- Step 2
  obtain ⟨hPV1, hPV2⟩ := proj_mul_of_support (M := M) hVA
  set Ψ := V - V * (At + V)⁻¹ * V with hΨ
  have hPΨ : orbProjSet M A * Ψ = Ψ := by
    rw [hΨ, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPV1]
  have hΨP : Ψ * orbProjSet M A = Ψ := by
    rw [hΨ, Matrix.sub_mul, Matrix.mul_assoc, hPV2]
  have hPGP : ‖orbProjSet M A * A'⁻¹ * orbProjSet M A‖ ≤ (A.card : ℝ) ^ 2 * K1 := by
    refine (norm_le_sum_blocks _).trans (sum_sum_le_card_sq hK1 _ fun u w => ?_)
    rw [block_mul_proj, block_proj_mul]
    by_cases hu : u.1 ∈ A <;> by_cases hw : w.1 ∈ A <;> simp [hu, hw, hblock u w]
  have hψ : ‖Ψ‖ ≤ ψ := by
    have e : Ψ = V - V * (orbProjSet M A * A'⁻¹ * orbProjSet M A) * V := by
      have e1 : V * (orbProjSet M A * A'⁻¹ * orbProjSet M A) * V = V * A'⁻¹ * V := by
        calc V * (orbProjSet M A * A'⁻¹ * orbProjSet M A) * V
            = (V * orbProjSet M A) * A'⁻¹ * (orbProjSet M A * V) := by simp only [Matrix.mul_assoc]
          _ = V * A'⁻¹ * V := by rw [hPV1, hPV2]
      rw [hΨ, hsum, e1]
    rw [e]
    have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
    refine le_trans ((norm_sub_le _ _).trans (add_le_add hv ?_)) hψb
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hv hPGP (norm_nonneg _) hv0)) hv (norm_nonneg _)
      (mul_nonneg hv0 (by positivity))
  have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
  have hψd : ProfBound P Kψ Ψ := fun x y =>
    (psi_decay hAtu (hsum ▸ hA'u) hVA hVr (by linarith) hL hKt0 hKt hψ x y).trans
      (mul_le_mul_of_nonneg_right hKψb (hP0 x y))
  have hN0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hKψ0 : 0 ≤ Kψ := le_trans (add_nonneg (mul_nonneg hψ0 (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hKt0 (Real.rpow_nonneg hN0 _))))) hKψb
  have hG'eq : A'⁻¹ = Gt - Gt * Ψ * Gt := by
    rw [← hsum]
    exact inv_add_eq hAtu (hsum ▸ hA'u)
  have hKtP : ProfBound P Kt Gt := hKt
  have hconj := conj_profBound hC (by linarith) hJ hCp (fun x u y => hprod x.1 u.1 y.1) hPΨ hΨP hKt0 hKψ0 hKt0
    hKtP hψd hKtP
  have hKG : ProfBound P KG A'⁻¹ := by
    rw [hG'eq]
    exact (hKtP.sub hconj).mono hKGb hP0
  have hKtKG : Kt ≤ KG := by
    have h2C : 0 ≤ 2 * Cp * (A.card : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hCp) hN0
    have : 0 ≤ 2 * Cp * A.card * (2 * Cp * A.card * Kt * Kψ) * Kt :=
      mul_nonneg (mul_nonneg h2C (mul_nonneg (mul_nonneg h2C hKt0) hKψ0)) hKt0
    linarith [hKGb]
  have hdiff : A'⁻¹ - Gt = -(Gt * Ψ * Gt) := by rw [hG'eq]; abel
  have hmass := fun x y => norm_block_conj_mass_le (Z := Gt) (Z' := Gt) hPΨ hΨP hψ hKtP hKtP x y
  have h1 : ∀ x y, ‖block (A'⁻¹ - Gt) x y‖ ≤ ψ * Kt * Kt * mass Cpr q J A x * mass Cpr q J A y := by
    intro x y
    rw [hdiff, block_neg, norm_neg]
    refine (hmass x y).trans_eq ?_
    ring
  have h2 : ∀ x y, ‖block (A'⁻¹ - Gt) y x‖ ≤ ψ * Kt * Kt * mass Cpr q J A x * mass Cpr q J A y := by
    intro x y
    refine (h1 y x).trans_eq ?_
    ring
  have h3 : ∀ x y, ‖block A'⁻¹ y x‖ ≤ KG * profile Cpr q J x.1 y.1 := by
    intro x y
    rw [QD.Lib.M9RemovalProfile.profile_symm]
    exact hKG y x
  have h4 : ∀ x y, ‖block Gt x y‖ ≤ KG * profile Cpr q J x.1 y.1 := fun x y =>
    (hKt x y).trans (mul_le_mul_of_nonneg_right hKtKG (hP0 x y))
  have hc0 : 0 ≤ ψ * Kt * Kt := mul_nonneg (mul_nonneg hψ0 hKt0) hKt0
  have hKG0 : 0 ≤ KG := hKt0.trans hKtKG
  refine ⟨hA'u, hKG, hKtKG, ?_, ?_, ?_, ?_⟩
  · have := sum_diag_sq_le hC hq hJ hL hPΨ hΨP hψ hKtP hKtP
    refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) this
    rw [hdiff, block_neg, norm_neg]
  · exact norm_twoRes_sub_sq_le hC hq hJ hL hc0 hKG0 h1 h2 h3 h4
  · refine norm_twoRes_sub_sq_le hC hq hJ hL hc0 hKG0 h1 (fun x y => ?_) (fun x y => ?_) h4
    · rw [← Matrix.conjTranspose_sub, norm_block_conjTranspose]
      exact (h1 x y)
    · rw [norm_block_conjTranspose]
      exact hKG x y
  · have hg₀ : ‖(H - z0 • 1)⁻¹‖ ≤ z0.im⁻¹ := norm_inv_le_of_ward hA₀u hz0 (fun _ => le_rfl) hA₀d
    exact QD.Lib.M9RemovalWard.reverse_comparison hA₀u hA'u hz0 hδ hυ0 hg₀ hA₀d hd' hA'd hυ

end QD.M9Removal
