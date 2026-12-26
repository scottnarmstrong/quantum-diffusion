module

public import QD.Proofs.M9Base.Det
public import QD.Defs.M9.Replacement
public import QD.Lib.BlockNorm
public import QD.Lib.MatImPart
public import QD.Lib.MatrixBasics
public import QD.Lib.ProfileBounds
public import QD.Lib.ExcessLipschitz
public import QD.Lib.BoxBounds
public import QD.Lib.ImaginaryTools

/-!
# The conclusions of Lemma 14.21 at the length `J_0`

The bounds at `J = J_0` from Proposition 12.4 at `J_0`, the block changes of
Proposition 11.6 from the length `J_- = J_0^{1/B}`, and the tests (empirical excesses, crude lower bound) at `J_-`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Base

open QD.Lib.ImaginaryTools QD.Lib.RealFactors QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A Hermitian matrix of norm at most `b` lies between `-b` and `b`. -/
lemma posSemidef_of_norm_le {m : Type*} [Fintype m] [DecidableEq m] {D : Matrix m m ℂ} (hD : D.IsHermitian) {b : ℝ}
    (h : ‖D‖ ≤ b) : (D + (b : ℂ) • (1 : Matrix m m ℂ)).PosSemidef ∧ ((b : ℂ) • (1 : Matrix m m ℂ) - D).PosSemidef := by
  have hsa : IsSelfAdjoint D := hD
  have hle : algebraMap ℝ (Matrix m m ℂ) ‖D‖ ≤ algebraMap ℝ (Matrix m m ℂ) b := algebraMap_mono _ h
  have e : algebraMap ℝ (Matrix m m ℂ) b = (b : ℂ) • (1 : Matrix m m ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul b _).symm
  constructor
  · have h1 := (neg_le_neg hle).trans hsa.neg_algebraMap_norm_le_self
    rw [e, Matrix.le_iff, sub_neg_eq_add] at h1
    exact h1
  · have h1 := hsa.le_algebraMap_norm_self.trans hle
    rwa [e, Matrix.le_iff] at h1

/-- The excess norm is monotone in the positive part. -/
lemma excessNorm_mono (Q : Finset (Fin 3 → ℤ)) {C C' : ℝ} {f f' : Λ → ℝ}
    (h : ∀ x, max (f x - C) 0 ≤ max (f' x - C') 0) : excessNorm Q C f ≤ excessNorm Q C' f' := by
  rw [QD.Lib.ExcessLipschitz.excessNorm_eq, QD.Lib.ExcessLipschitz.excessNorm_eq]
  have h1 := QD.Lib.ExcessLipschitz.meanNorm_le (p := (Numbers.excessExp : ℝ)) (δ := 0)
    (by rw [Numbers.excessExp]; norm_num) Q le_rfl (u := fun x => max (f x - C) 0) (w := fun x => max (f' x - C') 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun x => by rw [add_zero]; exact h x)
  rwa [add_zero] at h1

/-- The far blocks of order `q₁` give the absolute tails (proof of Lemma 14.21, Lemma 14.20). -/
lemma tails_of_far [Nonempty Λ] {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Cpr J Jm γ₄ B₃ N : ℝ} {n q₁ : ℕ}
    (hΛ : Fintype.card Λ = n ^ 3) (hn : 1 ≤ n) (hC : 1 ≤ Cpr) (hq : 1 ≤ q₁) (hJ : 1 ≤ J) (hJm : 0 ≤ Jm) (hJmJ : Jm ≤ J)
    (hN : 0 ≤ N) (hnJ : (n : ℝ) ≤ J ^ B₃) (hbig : (Cpr * q₁) ^ ((q₁ : ℝ) / 2) ≤ J)
    (hq₁ : 8 * (B₃ * (N + 3) + 26) ≤ γ₄ * q₁)
    (hfar : ∀ x y, matOpNorm (block G x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) :
    BlockTailsAtMost (J ^ (1 + γ₄ / 4)) ((n : ℝ) ^ (-N)) G := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq
  have hCq : 0 < Cpr * q₁ := mul_pos (by linarith) hq0
  set r := J ^ (1 + γ₄ / 4) with hr
  set t := J ^ (25 : ℝ) * J ^ (1 - γ₄ * q₁ / 8) with ht
  have ht0 : 0 ≤ t := mul_nonneg (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJ0.le _)
  have hblock : ∀ x y : Λ, r < (supDist x.1 y.1 : ℝ) → matOpNorm (block G x y) ≤ t := by
    intro x y hxy
    refine (hfar x y).trans (mul_le_mul (Real.rpow_le_rpow hJm hJmJ (by norm_num)) ?_ ?_ (Real.rpow_nonneg hJ0.le _))
    · refine (QD.Lib.ProfileBounds.profile_le (by linarith) hq0.le hJ0.le _ _).trans ?_
      have hbase : J ^ (γ₄ / 4) / (Cpr * q₁) ≤ 1 + (supDist x.1 y.1 : ℝ) / (Cpr * q₁ * J) := by
        have h1 : J ^ (γ₄ / 4) / (Cpr * q₁) = r / (Cpr * q₁ * J) := by
          rw [hr, Real.rpow_add hJ0, Real.rpow_one, mul_comm J, mul_div_mul_right _ _ hJ0.ne']
        rw [h1]
        exact (div_le_div_of_nonneg_right hxy.le (mul_nonneg hCq.le hJ0.le)).trans (le_add_of_nonneg_left zero_le_one)
      have hpos : 0 < J ^ (γ₄ / 4) / (Cpr * q₁) := div_pos (Real.rpow_pos_of_pos hJ0 _) hCq
      refine (Real.rpow_le_rpow_of_nonpos hpos hbase (by linarith)).trans ?_
      have e : (J ^ (γ₄ / 4) / (Cpr * q₁)) ^ (-((q₁ : ℝ) / 2)) =
          (Cpr * q₁) ^ ((q₁ : ℝ) / 2) * J ^ (-(γ₄ * q₁ / 8)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hJ0.le _) hCq.le, ← Real.rpow_mul hJ0.le, Real.rpow_neg hCq.le, div_inv_eq_mul,
          mul_comm]
        congr 2
        ring
      rw [e, sub_eq_add_neg, Real.rpow_add hJ0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hJ0.le _)
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (add_nonneg zero_le_one
        (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hCq.le hJ0.le))) _)
  have hfin : (n : ℝ) ^ 3 * t ≤ (n : ℝ) ^ (-N) := by
    have h1 : (n : ℝ) ^ (N + 3) ≤ J ^ (B₃ * (N + 3)) := by
      rw [Real.rpow_mul hJ0.le]
      exact Real.rpow_le_rpow hn0.le hnJ (by linarith)
    have h2 : (n : ℝ) ^ (N + 3) * t ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h1 ht0).trans ?_
      rw [ht, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
    have e : (n : ℝ) ^ (N + 3) = (n : ℝ) ^ N * (n : ℝ) ^ 3 := by
      rw [Real.rpow_add hn0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, mul_assoc] at h2
    rw [Real.rpow_neg hn0.le, ← one_div, le_div_iff₀' (Real.rpow_pos_of_pos hn0 _)]
    exact h2
  have hsum : ∀ (F : Finset Λ) (f : Λ → ℝ), (∀ y ∈ F, f y ≤ t) → ∑ y ∈ F, f y ≤ (n : ℝ) ^ (-N) := by
    intro F f hf
    refine (Finset.sum_le_card_nsmul F f t hf).trans (le_trans ?_ hfin)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ht0
    have := F.card_le_univ
    rw [hΛ] at this
    exact_mod_cast this
  exact ⟨ciSup_le fun x => hsum _ _ fun y hy => hblock x y (Finset.mem_filter.1 hy).2,
    ciSup_le fun y => hsum _ _ fun x hx => hblock x y (Finset.mem_filter.1 hx).2⟩

/-- The crude bounds `R⁻¹ ⪯ Im G_{xx} ⪯ R` at `J_0` from the lower bound at `J_-` and the block change. -/
lemma imPart_bounds {G Gm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {R Rm b : ℝ} (x : Λ) (hG : ‖block G x x‖ ≤ R)
    (hlow : (matImPart (block Gm x x) - ((Rm⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hdiff : ‖block (G - Gm) x x‖ ≤ b) (hR : R⁻¹ ≤ Rm⁻¹ - b) :
    (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block G x x)).PosSemidef := by
  constructor
  · have hD : ‖matImPart (block G x x) - matImPart (block Gm x x)‖ ≤ b := by
      have e : matImPart (block G x x) - matImPart (block Gm x x) = matImPart (block (G - Gm) x x) := by
        have e1 : block (G - Gm) x x = block G x x - block Gm x x := rfl
        rw [e1, matImPart, matImPart, matImPart, Matrix.conjTranspose_sub, ← smul_sub]
        congr 1
        abel
      rw [e]
      exact (QD.Lib.MatImPart.norm_matImPart_le _).trans hdiff
    have h1 := (posSemidef_of_norm_le ((isHermitian_matImPart _).sub (isHermitian_matImPart _)) hD).1
    have h2 : (((Rm⁻¹ - b - R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
      have h0 : (0 : ℂ) ≤ ((Rm⁻¹ - b - R⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : (0 : ℝ) ≤ Rm⁻¹ - b - R⁻¹)
      exact Matrix.PosSemidef.one.smul h0
    have h3 := (h1.add hlow).add h2
    convert h3 using 1
    push_cast
    module
  · exact (posSemidef_of_norm_le (isHermitian_matImPart _)
      ((QD.Lib.MatImPart.norm_matImPart_le _).trans hG)).2

/-- **The conclusions at `J_0`** (Lemma 14.21, proof of Lemma 14.21). -/
lemma endpoint {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) (p : M9.Params)
    {Cpr Cemp J Jm E A μ κ ε N a Cbase : ℝ} {n : ℕ} (H Gm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (hE : |E| ≤ A) (hA : A < 2) (hμ0 : 0 ≤ μ) (hμv : μ / (√(4 - A ^ 2) / 2) ≤ 1 / 2) (hμa : μ ≤ a)
    (hμs : μ ≤ (M : ℝ) ^ (-Numbers.sameSignExp)) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ p.q₀) (hJ : 1 ≤ J) (hJm : 1 ≤ Jm)
    (hν0 : 0 < p.ν₀) (hν8 : 2 * p.ν₀ ≤ 1 / 4) (h2 : 2 ≤ Jm ^ p.ν₀) (hJB : Jm ^ (2 * p.ν₀) ≤ J ^ (p.ν₀ / 2))
    (hJJm : Jm ≤ J ^ (0.6 : ℝ)) (hCemp : 2 / (√(4 - A ^ 2) / 2) ≤ Cemp)
    (htr : ∀ x, ‖g x - mscBoundary E‖ ≤ μ)
    (hdisp5 : ∀ i : Fin 3, displacementError (tauOf J) 0 i
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) < 1 / 5)
    (hblk : ∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤
      J ^ (p.ν₀ / 2) * profile Cpr p.q₀ J x.1 y.1)
    (hsame : distSame (tauOf J) 0
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g))
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ μ)
    (hfac : IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))))
    (hrel : relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal μ)
    (hH : matOpNorm H ≤ (Jm ^ p.ν₀) ^ 2)
    (hlow : ∀ x, (matImPart (block Gm x x) - (((Jm ^ p.ν₀)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hexc : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q → excessNorm Q (Cemp - 1) (fun x : Λ => matOpNorm (block Gm x x)) ≤ μ)
    (hdiff : ∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g - Gm) x y) ≤
      Jm ^ (-(1 / 4 : ℝ)))
    (hanti : matOpNorm (transfer (walkMatrix c Λ) (tauOf J)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) -
        (transfer (walkMatrix c Λ) (tauOf J)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ))ᵀ) ≤ κ)
    (hκ : 4 * κ ≤ Cbase * J ^ (-(4 * p.γ₃)))
    (htail : BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N))
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g))
    (hdisp : ∀ i : Fin 3, displacementError (tauOf J) 0 i
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε) :
    M9BaseClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a a Cbase ε N H g := by
  set S := walkMatrix c Λ with hS
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hG
  obtain ⟨hv0, hv, -⟩ := msc_im_lower hE hA
  set v₀ := √(4 - A ^ 2) / 2 with hv₀
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hJm0 : 0 < Jm := zero_lt_one.trans_le hJm
  have hμv0 : μ ≤ v₀ / 2 := by
    rw [div_le_iff₀ hv0] at hμv
    linarith
  have hs1 : timeOf J < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hJ0 _)
  have hTn : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ μ / v₀ :=
    norm_realT_sub_one_le 𝒢 hs1 hE hA hμ0 fun Q _ => QD.Lib.BoxBounds.rmsDeviation_le Q g _ hμ0 htr
  set T := realT (cellAverage 𝒢) (timeOf J) E g with hT
  have hTn1 : ‖T - 1‖ < 1 := by linarith
  have hTn2 : ‖T‖ ≤ 2 := by
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have h3 := norm_le_norm_add_norm_sub' T 1
    linarith
  -- the crude bounds
  set R := J ^ (p.ν₀ / 2) with hR
  set Rm := Jm ^ p.ν₀ with hRm
  have hRm0 : 0 < Rm := by linarith
  have hRmR : Rm ^ 2 ≤ R := by
    have e : Rm ^ 2 = Jm ^ (2 * p.ν₀) := by
      rw [hRm, ← Real.rpow_natCast, ← Real.rpow_mul hJm0.le, mul_comm]
      norm_num
    rw [e]
    exact hJB
  have hblkR : ∀ x y, ‖block G x y‖ ≤ R := by
    intro x y
    rw [← matOpNorm_eq_norm]
    exact (hblk x y).trans (mul_le_of_le_one_right (Real.rpow_nonneg hJ0.le _)
      (QD.Lib.ProfileBounds.profile_le_one hCpr hq₀ hJ0.le _ _))
  have hquarter : Jm ^ (-(1 / 4 : ℝ)) ≤ (Rm ^ 2)⁻¹ := by
    have e : (Rm ^ 2)⁻¹ = Jm ^ (-(2 * p.ν₀)) := by
      rw [Real.rpow_neg hJm0.le, hRm, ← Real.rpow_natCast, ← Real.rpow_mul hJm0.le, mul_comm]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hJm (by linarith)
  have hgap : R⁻¹ ≤ Rm⁻¹ - Jm ^ (-(1 / 4 : ℝ)) := by
    have h1 : R⁻¹ ≤ (Rm ^ 2)⁻¹ := inv_anti₀ (pow_pos hRm0 2) hRmR
    have h3 : 2 * (Rm ^ 2)⁻¹ ≤ Rm⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hRm0 2), pow_two, inv_mul_cancel_left₀ hRm0.ne']
      exact h2
    linarith
  have hcrude : CrudeBoundsCore Cpr p.q₀ J R H G := by
    refine ⟨hH.trans hRmR, fun x => ?_, hblk⟩
    exact imPart_bounds x (hblkR x x) (hlow x) (by rw [← matOpNorm_eq_norm]; exact hdiff x x) hgap
  have hG1 : RegularG1 S Cpr p.ν₀ p.q₀ J E H g := by
    refine ⟨hcrude, ?_, fun i => (hdisp5 i).le⟩
    have h := hsame
    rw [distSame, add_zero] at h
    exact h.trans hμs
  -- the tests
  have him : ∀ x, ((g x).im)⁻¹ ≤ Cemp := by
    intro x
    have h1 : |(g x).im - (mscBoundary E).im| ≤ μ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (htr x)
    have h3 : v₀ / 2 ≤ (g x).im := by
      have := (abs_le.1 h1).1
      linarith
    refine le_trans ?_ hCemp
    refine (inv_anti₀ (by linarith) h3).trans ?_
    rw [inv_div]
  have hG2 : RegularG2 S Cemp J E a H g := by
    intro Q hQ hQbox
    refine ⟨(QD.Lib.BoxBounds.rmsDeviation_le Q g _ hμ0 htr).trans hμa, ?_, ?_⟩
    · have hQm : IsBoxWithSidesAtLeast Jm Q := by
        obtain ⟨lo, hi, hle, e, hs⟩ := hQbox
        refine ⟨lo, hi, hle, e, fun i => ?_⟩
        exact (hJJm.trans (Nat.le_ceil _)).trans (hs i)
      refine le_trans (excessNorm_mono Q fun x => max_le_max ?_ le_rfl) ((hexc Q hQ hQm).trans hμa)
      have h1 : matOpNorm (block G x x) ≤ matOpNorm (block Gm x x) + 1 := by
        rw [matOpNorm_eq_norm, matOpNorm_eq_norm]
        have e : block G x x = block Gm x x + block (G - Gm) x x := by
          ext i j
          simp [block]
        have h4 : ‖block (G - Gm) x x‖ ≤ 1 := by
          rw [← matOpNorm_eq_norm]
          exact (hdiff x x).trans (Real.rpow_le_one_of_one_le_of_nonpos hJm (by norm_num))
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add le_rfl h4)
      linarith
    · rw [QD.Lib.BoxBounds.excessNorm_eq_zero Q Cemp _ him]
      exact hμ0.trans hμa
  -- the transfer
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hC : realC S (cellAverage 𝒢) (timeOf J) E g G = comparisonC T (transfer S (tauOf J) (twoRes G Gᴴ)) := by
    rw [realC, ← hT, hsτ]
  have hanti' : matOpNorm (realC S (cellAverage 𝒢) (timeOf J) E g G -
      (realC S (cellAverage 𝒢) (timeOf J) E g G)ᵀ) ≤ Cbase * J ^ (-(4 * p.γ₃)) := by
    refine le_trans ?_ hκ
    set F := transfer S (tauOf J) (twoRes G Gᴴ) with hF
    rw [matOpNorm_eq_norm] at hanti ⊢
    have e : comparisonC T F - (comparisonC T F)ᵀ = Tᵀ * (F - Fᵀ) * T := by
      rw [comparisonC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
        Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [hC, e]
    have hTt : ‖Tᵀ‖ ≤ 2 := (QD.Lib.MatrixBasics.norm_transpose_le_self T).trans hTn2
    have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hanti
    have h1 : ‖Tᵀ * (F - Fᵀ)‖ ≤ 2 * κ :=
      (norm_mul_le _ _).trans (mul_le_mul hTt hanti (norm_nonneg _) zero_le_two)
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul h1 hTn2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))
  have hrel' : relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
      (realC S (cellAverage 𝒢) (timeOf J) E g G - realU S (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal a := by
    have hUr : realU S (cellAverage 𝒢) (timeOf J) E g = refU S (tauOf J) T := by
      rw [← hsτ]
      exact realU_eq_refU hc hdeg 𝒢 hs1 hTn1
    rw [hUr, hC]
    exact hrel.trans (ENNReal.ofReal_le_ofReal hμa)
  exact ⟨⟨hG1, hG2, hfac, hanti', htail, hdisp⟩, hrel'⟩

end QD.M9Base
