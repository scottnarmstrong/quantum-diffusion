module

public import QD.Proofs.M5Block.StepA
public import QD.Proofs.M5Block.Transfer
public import QD.Proofs.M5Block.Poly
public import QD.Statements.M5.M5Groups
public import QD.Statements.M5.M5Polynomial
public import QD.Statements.M5.M5GaussianClaim
public import QD.Statements.M5.M5SumClaim
public import QD.Statements.M5.M5Block

/-!
# Assembly of Lemma 9.8

The inputs are applied to one site (`σ = Unit`, the empty graph, degree bound `0`) with the variance of the diagonal block at
`x`; they give the hypotheses of `lintegral_block_model` on the orbitals of that site. The block law at `x` is transferred to that
model, and the constant is bounded by `e^{CM}`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix ENNReal ComplexOrder

namespace QD.M5Block

/-- The exponent of the final constant. -/
noncomputable def expD (K CP C₂ Ca : ℝ) : ℝ :=
  Real.log 8 / 4 + C₂ + |Real.log Ca| + CP / 4 + Real.log (16 * (max (opB K) 1) ^ 2) / 8 + Real.log 2 / 8

lemma expD_pos {K CP C₂ Ca : ℝ} (hCP : 0 ≤ CP) (hC₂ : 0 ≤ C₂) : 0 < expD K CP C₂ Ca := by
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 1 ≤ max (opB K) 1 := le_max_right _ _
  have h16 : 0 ≤ Real.log (16 * (max (opB K) 1) ^ 2) := Real.log_nonneg (by nlinarith)
  unfold expD
  have := abs_nonneg (Real.log Ca)
  positivity

lemma constA_le {K CP C₂ Ca : ℝ} (hCa : 0 < Ca) {M : ℕ} (hM : 1 ≤ M) :
    constA K (Real.exp (-(CP * M)) ^ 2) (Real.exp (C₂ * M)) (Ca ^ M) M ≤
      ENNReal.ofReal (Real.exp (expD K CP C₂ Ca / 2 * M)) := by
  unfold constA cOff
  set B := max (opB K) 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB16 : 0 < 16 * B ^ 2 := by positivity
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set Y := Real.exp (-(CP * M)) ^ 2 / 2 * (1 / (16 * B ^ 2)) ^ M with hY
  have hYpos : 0 < Y := by positivity
  set X := ((8 : ℝ) ^ M) ^ (1 / 4 : ℝ) * Real.exp (C₂ * M) * Ca ^ M * Y ^ (-(1 / 8) : ℝ) with hX
  have hXpos : 0 < X := by positivity
  have hXle : X ≤ Real.exp (expD K CP C₂ Ca * M) := by
    rw [← Real.exp_log hXpos]
    refine Real.exp_le_exp.2 ?_
    have l1 : Real.log (((8 : ℝ) ^ M) ^ (1 / 4 : ℝ)) = M * Real.log 8 / 4 := by
      rw [Real.log_rpow (by positivity), Real.log_pow]
      ring
    have l3 : Real.log (Ca ^ M) = M * Real.log Ca := Real.log_pow _ _
    have l4 : Real.log (Y ^ (-(1 / 8) : ℝ)) =
        (2 * CP * M + Real.log 2 + M * Real.log (16 * B ^ 2)) / 8 := by
      rw [Real.log_rpow hYpos, hY, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_exp, Real.log_pow,
        Real.log_div (by norm_num) hB16.ne', Real.log_one]
      push_cast
      ring
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), l1, Real.log_exp, l3, l4]
    have a1 : (M : ℝ) * Real.log Ca ≤ M * |Real.log Ca| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have a2 : Real.log 2 ≤ M * Real.log 2 := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      nlinarith
    unfold expD
    linarith
  calc ENNReal.ofReal X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.exp (expD K CP C₂ Ca * M)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hXle) (by norm_num)
    _ = ENNReal.ofReal (Real.exp (expD K CP C₂ Ca / 2 * M)) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2
        ring

lemma card_orbitalsOf_singleton {σ : Type*} [DecidableEq σ] (M : ℕ) (x : σ) :
    Fintype.card (orbitalsOf M ({x} : Finset σ)) = M := by
  rw [Fintype.card_coe, orbitalsOf, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

lemma mem_orbitalsOf_unit (M : ℕ) (i : Unit × Fin M) : i ∈ orbitalsOf M ({()} : Finset Unit) := by
  simp [orbitalsOf]

lemma degree_bot_unit (x : Unit) : (⊥ : SimpleGraph Unit).degree x ≤ 0 := by simp

lemma isBlockGaussianLaw_unit {cg Cg : ℝ} {M : ℕ} {t : ℝ} (ht : cg / M ≤ t ∧ t ≤ Cg / M) :
    M5.IsBlockGaussianLaw (⊥ : SimpleGraph Unit) cg Cg M (gaussMatLaw fun a b : Unit × Fin M => √((fun _ _ => t) a.1 b.1)) :=
  ⟨fun _ _ => t, fun _ _ => rfl, fun _ => ht, fun _ _ h => absurd h (by simp),
    fun a b hab _ => absurd (Subsingleton.elim a b) hab, rfl⟩

/-- A matrix on `Fin k` extended by zero along an embedding. -/
noncomputable def extendMat {T : Type*} {k : ℕ} (e : Fin k ↪ T) (F : Matrix (Fin k) (Fin k) ℂ) : Matrix T T ℂ :=
  fun a b => Function.extend e (fun i => Function.extend e (fun j => F i j) 0 b) 0 a

lemma add_extendMat_submatrix {T : Type*} {k : ℕ} (e : Fin k ↪ T) (Z : Matrix T T ℂ) (F : Matrix (Fin k) (Fin k) ℂ) :
    (Z + extendMat e F).submatrix e e = Z.submatrix e e + F := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, extendMat, e.injective.extend_apply]

lemma measurable_blockIntegrand {n : Type*} [Fintype n] [DecidableEq n] (Ψ Φ : Matrix n n ℂ) :
    Measurable fun Z : Matrix n n ℂ =>
      (‖(Ψ + Z - I • Φ - I • (1 : Matrix n n ℂ)).det‖ₑ / ‖(Ψ + Z - I • Φ).det‖ₑ) ^ (1 / 8 : ℝ) := by
  have h1 : Continuous fun Z : Matrix n n ℂ => (Ψ + Z - I • Φ - I • (1 : Matrix n n ℂ)).det :=
    Continuous.matrix_det (by fun_prop)
  have h2 : Continuous fun Z : Matrix n n ℂ => (Ψ + Z - I • Φ).det := Continuous.matrix_det (by fun_prop)
  exact (h1.enorm.measurable.div h2.enorm.measurable).pow_const _

lemma blockIntegrand_submatrix {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m)
    (Ψ Φ : Matrix n n ℂ) (A : Matrix m m ℂ) :
    (‖(Ψ + A.submatrix e e - I • Φ - I • (1 : Matrix n n ℂ)).det‖ₑ / ‖(Ψ + A.submatrix e e - I • Φ).det‖ₑ) ^
        (1 / 8 : ℝ) =
      (‖(Ψ.submatrix e.symm e.symm + A - I • Φ.submatrix e.symm e.symm - I • (1 : Matrix m m ℂ)).det‖ₑ /
        ‖(Ψ.submatrix e.symm e.symm + A - I • Φ.submatrix e.symm e.symm).det‖ₑ) ^ (1 / 8 : ℝ) := by
  have h1 : Ψ + A.submatrix e e - I • Φ - I • (1 : Matrix n n ℂ) =
      (Ψ.submatrix e.symm e.symm + A - I • Φ.submatrix e.symm e.symm - I • (1 : Matrix m m ℂ)).submatrix e e := by
    ext a b
    simp [Matrix.one_apply]
  have h2 : Ψ + A.submatrix e e - I • Φ =
      (Ψ.submatrix e.symm e.symm + A - I • Φ.submatrix e.symm e.symm).submatrix e e := by
    ext a b
    simp
  rw [h1, h2, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]

/-- Lemma 9.8 from its inputs. -/
theorem stmt_of_inputs (hG : QD.M5Groups.Stmt) (hP : QD.M5Polynomial.Stmt) (hGC : QD.M5GaussianClaim.Stmt)
    (hS : QD.M5SumClaim.Stmt) : QD.M5Block.Stmt := by
  intro cg Cg hcg hcgC
  obtain ⟨Ca, hCa, hGr⟩ := hG (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨CP, hCP, MP, hPol⟩ := hP cg Cg 0 hcg hcgC le_rfl 0
  obtain ⟨C₂, hC₂, M₂, hGa⟩ := hGC cg Cg hcg hcgC 0 (1 / 4) (by norm_num)
  have hD := expD_pos (K := Cg) (Ca := Ca) hCP.le hC₂.le
  refine ⟨expD Cg CP C₂ Ca / 2, by positivity, max (max MP M₂) 3, ?_⟩
  intro M hM σ _ _ G μ hμ x Ψ Φ hΨ hΦ
  have hMP : MP ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM₂ : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM3 : 3 ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨v, -, hvdiag, -, -, rfl⟩ := hμ
  have ht := hvdiag x
  have htpos : 0 < v x x := lt_of_lt_of_le (div_pos hcg hMpos) ht.1
  have hs : √(v x x) ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
  have hs2 : √(v x x) ^ 2 = v x x := Real.sq_sqrt htpos.le
  -- the model on one site
  have hO₁ : ∀ i, i ∈ orbitalsOf M ({()} : Finset Unit) := mem_orbitalsOf_unit M
  have hcard₁ : Fintype.card (orbitalsOf M ({()} : Finset Unit)) = M := card_orbitalsOf_singleton M ()
  have hμ₁ := isBlockGaussianLaw_unit (cg := cg) (Cg := Cg) ht
  have hlaw : ∀ F : Matrix (orbitalsOf M ({()} : Finset Unit)) (orbitalsOf M ({()} : Finset Unit)) ℂ → ℝ≥0∞,
      ∫⁻ H, F (compress H (orbitalsOf M ({()} : Finset Unit)))
        ∂(gaussMatLaw fun _ _ : Unit × Fin M => √(v x x)) =
      ∫⁻ g, F (gue (√(v x x)) g) ∂noise (orbitalsOf M ({()} : Finset Unit)) :=
    fun F => lintegral_gaussMatLaw_compress_univ hO₁ hs F
  -- the fresh block (Lemma 9.7)
  have hfresh : ∀ (k : ℕ) (e : Fin k ↪ orbitalsOf M ({()} : Finset Unit)) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal (Real.exp (-(CP * M)) ^ 2) ≤
        ∫⁻ g, ‖((gue (√(v x x)) g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise (orbitalsOf M ({()} : Finset Unit)) := by
    intro k e F
    have h := hPol M hMP Unit ⊥ degree_bot_unit _ hμ₁ {()} k 1 (fun _ => e) (fun _ => e) (fun _ => 1)
    simp only [Fin.sum_univ_one, map_one, one_mul, Finset.card_singleton, Nat.cast_one, mul_one] at h
    have hcoef := coeff_det_submatrix_X e
    have h1 := (h ⟨Finset.univ.map e, Finset.univ.map e, Equiv.refl _, fun j => Or.inl rfl, by
      simp only [Equiv.refl_apply, hcoef, norm_one, zero_mul, neg_zero, Real.exp_zero, le_refl]⟩ (extendMat e F)).1
    simp only [eval_det_submatrix_X, add_extendMat_submatrix] at h1
    rw [hlaw (fun Z => ‖(Z.submatrix e e + F).det‖ₑ ^ (2 : ℝ))] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
    exact h2
  -- the Gaussian moment of `ς` ((9.19))
  have hGauss : ∫⁻ g, ENNReal.ofReal (varsigma (gue (√(v x x)) g) ^ (1 / 4 : ℝ))
      ∂noise (orbitalsOf M ({()} : Finset Unit)) ≤ ENNReal.ofReal (Real.exp (C₂ * M)) := by
    have h := (hGa M hM₂ Unit ⊥ degree_bot_unit _ hμ₁ {()}).1
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h
    rwa [hlaw (fun Z => ENNReal.ofReal (varsigma Z ^ (1 / 4 : ℝ)))] at h
  -- negative moments ((9.15))
  set eqv₁ : orbitalsOf M ({()} : Finset Unit) ≃ Fin M := Fintype.equivFinOfCardEq hcard₁
  have hGroups : ∀ Y : Matrix (orbitalsOf M ({()} : Finset Unit)) (orbitalsOf M ({()} : Finset Unit)) ℂ,
      ∫⁻ g, ‖(Y + gue (√(v x x)) g).det‖ₑ ^ (-(1 / 4) : ℝ) ∂noise (orbitalsOf M ({()} : Finset Unit)) ≤
        ENNReal.ofReal (Ca ^ M) * (∫⁻ g, ‖(Y + gue (√(v x x)) g).det‖ₑ ^ (2 : ℝ)
          ∂noise (orbitalsOf M ({()} : Finset Unit))) ^ (-(1 / 8) : ℝ) := by
    intro Y
    have hp0 : detP Y (√(v x x)) ≠ 0 := by
      intro h0
      have hL := lintegral_det_sq_ge hfresh Y
      have hz : ∀ g, (Y + gue (√(v x x)) g).det = 0 := fun g => by rw [← eval_detP, h0, map_zero]
      simp only [hz, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), lintegral_zero] at hL
      exact absurd hL (not_le.2 (ENNReal.ofReal_pos.2 (by positivity)))
    have h := (hGr _ M (fun p => eqv₁ p.2) (detP Y (√(v x x))) hp0
      (hasGroupDegreeAtMost_detP eqv₁ Y (√(v x x)))).2.2.1
    unfold gaussPolyNorm at h
    simp only [eval_detP] at h
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (-(1 / 4)) = -(1 / 8) by norm_num] at h
    exact h
  -- products and sums ((9.18))
  have hmul : ∀ Z₁ Z₂ : Matrix (orbitalsOf M ({()} : Finset Unit)) (orbitalsOf M ({()} : Finset Unit)) ℂ,
      varsigma (Z₁ * Z₂) ≤ varsigma Z₁ * varsigma Z₂ := fun Z₁ Z₂ => hS.1 _ _ _ Z₁ Z₂
  have hadd : ∀ Z₁ Z₂ : Matrix (orbitalsOf M ({()} : Finset Unit)) (orbitalsOf M ({()} : Finset Unit)) ℂ,
      varsigma (Z₁ + Z₂) ≤ 2 ^ Fintype.card (orbitalsOf M ({()} : Finset Unit)) * varsigma Z₁ * varsigma Z₂ :=
    fun Z₁ Z₂ => by
      have := hS.2 _ _ Z₁ Z₂
      rwa [min_self] at this
  -- the model bound and the transfer of the target
  set eqv : orbitalsOf M ({x} : Finset σ) ≃ orbitalsOf M ({()} : Finset Unit) :=
    Fintype.equivOfCardEq (by rw [card_orbitalsOf_singleton, card_orbitalsOf_singleton])
  have hmodel := lintegral_block_model (Ψ := Ψ.submatrix eqv.symm eqv.symm) (Φ := Φ.submatrix eqv.symm eqv.symm)
    (hΨ.submatrix _) (hΦ.submatrix _) (K := Cg) (by linarith) (by rw [hcard₁]; exact hM3) hs
    (by rw [hs2, hcard₁]; exact ht.2) (by positivity) (by positivity) (by positivity) hfresh hmul hadd hGauss hGroups
  have hsd : ∀ a ∈ orbitalsOf M ({x} : Finset σ), ∀ b ∈ orbitalsOf M ({x} : Finset σ),
      √(v a.1 b.1) = √(v x x) := by
    intro a ha b hb
    simp only [orbitalsOf, Finset.mem_product, Finset.mem_singleton] at ha hb
    rw [ha.1, hb.1]
  rw [lintegral_gaussMatLaw_compress hsd (measurable_blockIntegrand Ψ Φ),
    lintegral_noise_reindex _ eqv (measurable_blockIntegrand Ψ Φ)]
  simp only [blockIntegrand_submatrix eqv]
  rw [hcard₁] at hmodel
  exact hmodel.trans (constA_le hCa (by omega))

end QD.M5Block
