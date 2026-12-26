module

public import QD.Lib.OrbSiteFacts
public import QD.Proofs.Schatten.Splits
public import QD.Lib.MatrixNorms
public import QD.Lib.PersistShared
public import QD.Lib.CornerShared

/-!
# The martingale coefficient of a split (Step 4)

For unit vectors `u, u'` the coefficients `u^* B_ι u'` of the weighted noise satisfy
`(∑_ι |u^* B_ι u'|²)^{1/2} ≤ ∑ c(k₁,k₂,k₃) (C/M)^{1/2} σ R min(‖Φ_{k₁}‖, ‖Φ_{k₃}‖)` (proof of Lemma 8.18), with `σ` a bound for
the
site projections of the displaced resolvents and `R⁻¹ ≤ W ≤ R`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm QD.Lib QD.Lib.PersistShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma nv_sq (f : Λ × Fin M → ℂ) : nv f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [nv, EuclideanSpace.norm_sq_eq]

lemma nv_nonneg' (f : Λ × Fin M → ℂ) : 0 ≤ nv f := norm_nonneg _

lemma nv_mulVec_le (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ × Fin M → ℂ) : nv (B *ᵥ f) ≤ ‖B‖ * nv f :=
  Matrix.l2_opNorm_mulVec B (WithLp.toLp 2 f)

lemma nsq_le_siteProj (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (f : Λ × Fin M → ℂ) :
    nsq y (B *ᵥ f) ≤ ‖siteProj M y * B‖ ^ 2 * nv f ^ 2 := by
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (siteProj M y * B) f
  rw [nv_sq]
  refine le_trans (le_of_eq ?_) h
  rw [nsq, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mulVec_mulVec, siteProj, mulVec_diagonal]
    simp
  · intro z _ hz
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← mulVec_mulVec, siteProj, mulVec_diagonal]
    simp [hz]
  · simp

lemma norm_whalf_le {Wf : Λ → ℝ} {R : ℝ} (hW : ∀ x, Wf x ≤ R) : ‖(whalf (M := M) Wf)‖ ≤ √R :=
  QD.Lib.OrbSiteFacts.norm_orbDiag_le (Real.sqrt_nonneg _) fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hW x)

/-- The inverse weight `W^{-1/2}`. -/
noncomputable def winv (Wf : Λ → ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbDiag (fun x => (((√(Wf x))⁻¹ : ℝ) : ℂ))

lemma whalf_mul_winv {Wf : Λ → ℝ} (hW : ∀ x, 0 < Wf x) : whalf (M := M) Wf * winv Wf = 1 := by
  rw [whalf, winv, orbDiag, orbDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hW p.1)).ne', Complex.ofReal_one]

lemma winv_mul_whalf {Wf : Λ → ℝ} (hW : ∀ x, 0 < Wf x) : winv (M := M) Wf * whalf Wf = 1 := by
  rw [whalf, winv, orbDiag, orbDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hW p.1)).ne', Complex.ofReal_one]

lemma norm_winv_le {Wf : Λ → ℝ} {R : ℝ} (hR : 0 < R) (hW : ∀ x, R⁻¹ ≤ Wf x) : ‖(winv (M := M) Wf)‖ ≤ √R :=
  QD.Lib.OrbSiteFacts.norm_orbDiag_le (Real.sqrt_nonneg _) fun x => by
    have h0 : 0 < Wf x := (inv_pos.2 hR).trans_le (hW x)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    rw [inv_le_comm₀ (Real.sqrt_pos.2 h0) (Real.sqrt_pos.2 hR), ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (hW x)

lemma whalf_isHermitian (Wf : Λ → ℝ) : (whalf (M := M) Wf)ᴴ = whalf Wf := whalf_conjTranspose Wf

/-- Minkowski's inequality in the directions. -/
lemma sqrt_sum_norm_sum_le {κ ξ : Type} [Fintype ξ] (s : Finset κ) (f : κ → ξ → ℂ) :
    √(∑ i, ‖∑ x ∈ s, f x i‖ ^ 2) ≤ ∑ x ∈ s, √(∑ i, ‖f x i‖ ^ 2) := by
  have e : ∀ g : ξ → ℂ, √(∑ i, ‖g i‖ ^ 2) = ‖WithLp.toLp 2 g‖ := by
    intro g
    rw [EuclideanSpace.norm_eq]
  simp only [e]
  have h : WithLp.toLp 2 (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, WithLp.toLp 2 (f x) := by
    ext i
    simp [WithLp.ofLp_sum]
  rw [h]
  exact norm_sum_le _ _

/-- **One split, martingale** (proof of Lemma 8.18). -/
lemma mart_split_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hcol : ∀ y, ∑ x, S x y = 1) {Wf : Λ → ℝ} {R : ℝ} (hR : 0 < R) (hW1 : ∀ x, R⁻¹ ≤ Wf x) (hW2 : ∀ x, Wf x ≤ R)
    (V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {CB : ℝ} (hCB : 0 ≤ CB)
    (h8 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, V ι * Z * (V ι)ᴴ).PosSemidef ∧
      (((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, (V ι)ᴴ * Z * V ι).PosSemidef)
    (A₁ A₃ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hs₁ : ∀ x, ‖A₁ * siteProj M x‖ ≤ σ) (hs₃ : ∀ x, ‖siteProj M x * A₃‖ ≤ σ)
    (Ql Qr : Finset (Fin 3 → ℤ)) (u v : Λ × Fin M → ℂ) :
    √(∑ ι, ‖star u ⬝ᵥ ((orbProjSet M Ql * whalf Wf * A₁ * V ι * A₃ * whalf Wf * orbProjSet M Qr) *ᵥ v)‖ ^ 2) ≤
      √(CB / M) * σ * R * min ‖whalf Wf * A₁ * whalf Wf‖ ‖whalf Wf * A₃ * whalf Wf‖ * nv u * nv v := by
  have hW0 : ∀ x, 0 < Wf x := fun x => (inv_pos.2 hR).trans_le (hW1 x)
  have e : ∀ ι, orbProjSet M Ql * whalf Wf * A₁ * V ι * A₃ * whalf Wf * orbProjSet M Qr =
      (orbProjSet M Ql * whalf Wf * A₁) * V ι * (A₃ * whalf Wf * orbProjSet M Qr) := by
    intro ι
    simp only [Matrix.mul_assoc]
  simp only [e]
  set X := orbProjSet M Ql * whalf Wf * A₁ with hX
  set Y := A₃ * whalf Wf * orbProjSet M Qr with hY
  have hmain := sum_triple_dot_le S V V CB h8 (Or.inl fun _ => rfl) X Y u v
  set Φ₁ := whalf Wf * A₁ * whalf Wf
  set Φ₃ := whalf Wf * A₃ * whalf Wf
  have hwh := norm_whalf_le (M := M) hW2
  have hwi := norm_winv_le (M := M) hR hW1
  have hP := norm_orbProjSet_le (Λ := Λ) (M := M)
  have hsR : 0 ≤ √R := Real.sqrt_nonneg _
  -- norms of `X` and `Y`
  have hXn : ‖X‖ ≤ ‖Φ₁‖ * √R := by
    have : X = orbProjSet M Ql * Φ₁ * winv Wf := by
      simp only [hX, Φ₁, Matrix.mul_assoc, whalf_mul_winv hW0, Matrix.mul_one]
    rw [this]
    refine (norm_mul_le _ _).trans ?_
    calc ‖orbProjSet M Ql * Φ₁‖ * ‖winv (M := M) Wf‖ ≤ (1 * ‖Φ₁‖) * √R :=
          mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hP Ql) (norm_nonneg _))) hwi
            (norm_nonneg _) (by positivity)
      _ = ‖Φ₁‖ * √R := by ring
  have hYn : ‖Y‖ ≤ ‖Φ₃‖ * √R := by
    have : Y = winv Wf * Φ₃ * orbProjSet M Qr := by
      simp only [hY, Φ₃, ← Matrix.mul_assoc, winv_mul_whalf hW0, Matrix.one_mul]
    rw [this]
    refine (norm_mul_le _ _).trans ?_
    calc ‖winv (M := M) Wf * Φ₃‖ * ‖orbProjSet (Λ := Λ) M Qr‖ ≤ (√R * ‖Φ₃‖) * 1 :=
          mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hwi (norm_nonneg _))) (hP Qr)
            (norm_nonneg _) (by positivity)
      _ = ‖Φ₃‖ * √R := by ring
  -- site maxima
  have hYs : ∀ y, nsq y (Y *ᵥ v) ≤ σ ^ 2 * R * nv v ^ 2 := by
    intro y
    have e1 : Y *ᵥ v = A₃ *ᵥ ((whalf Wf * orbProjSet M Qr) *ᵥ v) := by
      rw [mulVec_mulVec, hY, Matrix.mul_assoc]
    rw [e1]
    refine (nsq_le_siteProj _ y _).trans ?_
    have h1 := nv_mulVec_le (whalf Wf * orbProjSet M Qr) v
    have h2 : ‖whalf (M := M) Wf * orbProjSet M Qr‖ ≤ √R :=
      (norm_mul_le _ _).trans ((mul_le_mul hwh (hP Qr) (norm_nonneg _) hsR).trans_eq (mul_one _))
    have h3 : nv ((whalf Wf * orbProjSet M Qr) *ᵥ v) ≤ √R * nv v :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (nv_nonneg' v))
    have h4 := pow_le_pow_left₀ (nv_nonneg' _) h3 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hs₃ y) 2
    rw [mul_pow, Real.sq_sqrt hR.le] at h4
    calc ‖siteProj M y * A₃‖ ^ 2 * nv ((whalf Wf * orbProjSet M Qr) *ᵥ v) ^ 2 ≤ σ ^ 2 * (R * nv v ^ 2) :=
          mul_le_mul h5 h4 (sq_nonneg _) (sq_nonneg _)
      _ = σ ^ 2 * R * nv v ^ 2 := by ring
  have hXs : ∀ x, nsq x (Xᴴ *ᵥ u) ≤ σ ^ 2 * R * nv u ^ 2 := by
    intro x
    have e1 : Xᴴ *ᵥ u = A₁ᴴ *ᵥ ((whalf Wf * orbProjSet M Ql) *ᵥ u) := by
      rw [mulVec_mulVec, hX, conjTranspose_mul, conjTranspose_mul, whalf_isHermitian, orbProjSet_conjTranspose]
    rw [e1]
    refine (nsq_le_siteProj _ x _).trans ?_
    have h1 := nv_mulVec_le (whalf Wf * orbProjSet M Ql) u
    have h2 : ‖whalf (M := M) Wf * orbProjSet M Ql‖ ≤ √R :=
      (norm_mul_le _ _).trans ((mul_le_mul hwh (hP Ql) (norm_nonneg _) hsR).trans_eq (mul_one _))
    have h3 : nv ((whalf Wf * orbProjSet M Ql) *ᵥ u) ≤ √R * nv u :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (nv_nonneg' u))
    have h4 := pow_le_pow_left₀ (nv_nonneg' _) h3 2
    have hsx : ‖siteProj M x * A₁ᴴ‖ ≤ σ := by
      have : siteProj M x * A₁ᴴ = (A₁ * siteProj M x)ᴴ := by
        rw [conjTranspose_mul]
        congr 1
        rw [siteProj, diagonal_conjTranspose]
        congr 1
        funext p
        by_cases h : p.1 = x <;> simp [h]
      rw [this, Matrix.l2_opNorm_conjTranspose]
      exact hs₁ x
    have h5 := pow_le_pow_left₀ (norm_nonneg _) hsx 2
    rw [mul_pow, Real.sq_sqrt hR.le] at h4
    calc ‖siteProj M x * A₁ᴴ‖ ^ 2 * nv ((whalf Wf * orbProjSet M Ql) *ᵥ u) ^ 2 ≤ σ ^ 2 * (R * nv u ^ 2) :=
          mul_le_mul h5 h4 (sq_nonneg _) (sq_nonneg _)
      _ = σ ^ 2 * R * nv u ^ 2 := by ring
  -- the two bounds
  have hp0 : ∀ y, 0 ≤ nsq y (Y *ᵥ v) := fun y => nsq_nonneg _ _
  have hL := weighted_le_max_left S hS hrow (fun x => nsq x (Y *ᵥ v)) hYs (Xᴴ *ᵥ u)
  have hRt := weighted_le_max_right S hS hcol (fun x => nsq x (Y *ᵥ v)) hp0 (Xᴴ *ᵥ u) hXs
  rw [sum_nsq] at hRt
  rw [← nv_sq] at hL
  rw [← nv_sq] at hRt
  have hXu : nv (Xᴴ *ᵥ u) ≤ ‖Φ₁‖ * √R * nv u :=
    (nv_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (by rw [Matrix.l2_opNorm_conjTranspose]; exact hXn)
      (nv_nonneg' u))
  have hYv : nv (Y *ᵥ v) ≤ ‖Φ₃‖ * √R * nv v :=
    (nv_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hYn (nv_nonneg' v))
  have hM : 0 ≤ CB / M := div_nonneg hCB (Nat.cast_nonneg _)
  set m := min ‖Φ₁‖ ‖Φ₃‖ with hm
  have hm0 : 0 ≤ m := le_min (norm_nonneg _) (norm_nonneg _)
  have hsum : ∑ j, (S *ᵥ fun x => nsq x (Y *ᵥ v)) j.1 * ‖(Xᴴ *ᵥ u) j‖ ^ 2 ≤
      σ ^ 2 * R ^ 2 * m ^ 2 * nv u ^ 2 * nv v ^ 2 := by
    rcases min_choice ‖Φ₁‖ ‖Φ₃‖ with h | h
    · rw [hm, h]
      refine hL.trans ?_
      have := pow_le_pow_left₀ (nv_nonneg' _) hXu 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hR.le] at this
      calc σ ^ 2 * R * nv v ^ 2 * nv (Xᴴ *ᵥ u) ^ 2 ≤ σ ^ 2 * R * nv v ^ 2 * (‖Φ₁‖ ^ 2 * R * nv u ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · rw [hm, h]
      refine hRt.trans ?_
      have := pow_le_pow_left₀ (nv_nonneg' _) hYv 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hR.le] at this
      calc σ ^ 2 * R * nv u ^ 2 * nv (Y *ᵥ v) ^ 2 ≤ σ ^ 2 * R * nv u ^ 2 * (‖Φ₃‖ ^ 2 * R * nv v ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
  have h2 := hmain.trans (mul_le_mul_of_nonneg_left hsum hM)
  have hb : 0 ≤ √(CB / M) * σ * R * m * nv u * nv v := by
    have := nv_nonneg' u
    have := nv_nonneg' v
    positivity
  rw [← Real.sqrt_sq hb]
  refine Real.sqrt_le_sqrt (h2.trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM]
  ring

/-- **The martingale coefficients of the weighted noise** (proof of Lemma 8.18), summed over the splits in amplitude.
-/
lemma mart_noise_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hcol : ∀ y, ∑ x, S x y = 1) {Wf : Λ → ℝ} {R : ℝ} (hR : 0 < R) (hW1 : ∀ x, R⁻¹ ≤ Wf x) (hW2 : ∀ x, Wf x ≤ R)
    {γ : ℕ → ℝ} (hγ : ∀ n, 1 ≤ γ n) {C : ℝ} (hC : 0 ≤ C)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h8 : ∀ j : Fin 3 → ℕ, ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ ι, orbDisplaceNorm γ j (U ι) * Z * (orbDisplaceNorm γ j (U ι))ᴴ).PosSemidef ∧
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ ι, (orbDisplaceNorm γ j (U ι))ᴴ * Z * orbDisplaceNorm γ j (U ι)).PosSemidef)
    (k : Fin 3 → ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : ∀ j, j ≤ k → ∀ x, ‖orbDisplaceNorm γ j A * siteProj M x‖ ≤ σ ∧ ‖siteProj M x * orbDisplaceNorm γ j A‖ ≤ σ)
    (Ql Qr : Finset (Fin 3 → ℤ)) (u v : Λ × Fin M → ℂ) :
    √(∑ ι, ‖star u ⬝ᵥ ((orbProjSet M Ql * wdisp Wf γ k (-(A * U ι * A)) * orbProjSet M Qr) *ᵥ v)‖ ^ 2) ≤
      (∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) *
        (√(C / M) * σ * R * min ‖wdisp Wf γ x.1 A‖ ‖wdisp Wf γ (k - x.1 - x.2) A‖)) * nv u * nv v := by
  have hγ0 : ∀ n, 0 < γ n := fun n => one_pos.trans_le (hγ n)
  simp only [noise_expand hγ0, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine (sqrt_sum_norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have hc := splitCoeff_nonneg' hγ0 x k
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have hk1 : x.1 ≤ k := (mem_splits.1 hx).1
  have hk3 : k - x.1 - x.2 ≤ k := tsub_le_self.trans tsub_le_self
  have hCB : 0 ≤ C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ := by positivity
  have hCB' : C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ ≤ C := by
    have : (γ (multiIndexAbs x.2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hγ _))
    nlinarith
  have h1 := mart_split_le S hS hrow hcol hR hW1 hW2 (fun ι => orbDisplaceNorm γ x.2 (U ι)) hCB (h8 x.2)
    (orbDisplaceNorm γ x.1 A) (orbDisplaceNorm γ (k - x.1 - x.2) A) hσ (fun z => (hs x.1 hk1 z).1)
    (fun z => (hs _ hk3 z).2) Ql Qr u v
  have e : ∀ ι, spl Ql Qr Wf γ A U x.1 x.2 (k - x.1 - x.2) ι = orbProjSet M Ql * whalf Wf *
      orbDisplaceNorm γ x.1 A * orbDisplaceNorm γ x.2 (U ι) * orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf *
        orbProjSet M Qr := fun ι => rfl
  simp only [e]
  have hM : C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ / M ≤ C / M := div_le_div_of_nonneg_right hCB' (Nat.cast_nonneg _)
  have hsq := Real.sqrt_le_sqrt hM
  have hm : 0 ≤ min ‖wdisp Wf γ x.1 A‖ ‖wdisp Wf γ (k - x.1 - x.2) A‖ := le_min (norm_nonneg _) (norm_nonneg _)
  have huv : 0 ≤ nv u * nv v := mul_nonneg (nv_nonneg' u) (nv_nonneg' v)
  have key : √(∑ ι, ‖star u ⬝ᵥ ((orbProjSet M Ql * whalf Wf * orbDisplaceNorm γ x.1 A * orbDisplaceNorm γ x.2 (U ι) *
      orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf * orbProjSet M Qr) *ᵥ v)‖ ^ 2) ≤
      √(C / M) * σ * R * min ‖wdisp Wf γ x.1 A‖ ‖wdisp Wf γ (k - x.1 - x.2) A‖ * nv u * nv v := by
    refine h1.trans ?_
    simp only [wdisp]
    have : 0 ≤ σ * R * min ‖whalf Wf * orbDisplaceNorm γ x.1 A * whalf Wf‖
        ‖whalf Wf * orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf‖ := by positivity
    calc √(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ / M) * σ * R * min ‖whalf Wf * orbDisplaceNorm γ x.1 A * whalf Wf‖
          ‖whalf Wf * orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf‖ * nv u * nv v
        = √(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ / M) * (σ * R * min ‖whalf Wf * orbDisplaceNorm γ x.1 A * whalf Wf‖
          ‖whalf Wf * orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf‖) * (nv u * nv v) := by ring
      _ ≤ √(C / M) * (σ * R * min ‖whalf Wf * orbDisplaceNorm γ x.1 A * whalf Wf‖
          ‖whalf Wf * orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf‖) * (nv u * nv v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq this) huv
      _ = _ := by ring
  calc _ ≤ splitCoeff γ x.1 x.2 (k - x.1 - x.2) *
        (√(C / M) * σ * R * min ‖wdisp Wf γ x.1 A‖ ‖wdisp Wf γ (k - x.1 - x.2) A‖ * nv u * nv v) :=
        mul_le_mul_of_nonneg_left key hc
    _ = _ := by ring

end QD.Schatten
