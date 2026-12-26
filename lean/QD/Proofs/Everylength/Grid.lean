module

public import QD.Statements.M1.M1Grid
public import QD.Defs.M3.Band
public import QD.Proofs.Everylength.Facts
public import QD.Lib.RealTEq
public import QD.Lib.WardIdentity
public import QD.Lib.ShiftedArg
public import QD.Lib.SiteTrace
public import QD.Lib.Resolvent
public import QD.Lib.OrbitalNorms
public import QD.Lib.PairBounds
public import QD.Lib.CubeBox

/-!
# Step 3 of Proposition 12.4: the change of grid at a real parameter

Paper: ("The singleton transform and the new one are both within `C‖g - msc‖_∞` of the
identity. Lemma 5.15 at length `J`, with boxes of side `CJ^{0.6}`, increases the relative error by at most
`CJ^{-0.4}(1 + e(s_J))`").
-/

public section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Ward identities of the real conjugate pair on the positive branch. -/
lemma ward_real (S : Matrix Λ Λ ℝ) {s E : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hH : H.IsHermitian)
    (hg : IsPositiveBranch H S s E g) :
    WardPair S (1 - s) 0 (fun x => (((g x).im : ℝ) : ℂ))
      (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ) := by
  set G := shiftedResolvent H S s (E : ℂ) g with hG
  obtain ⟨-, ⟨hunit, htr⟩, -, -⟩ := hg
  set d : Λ → ℝ := fun x => (E : ℂ).im + (1 - s) * (S *ᵥ fun y => (g y).im) x with hd
  have hward := QD.Lib.ward_matrix (shiftedArg H S s (E : ℂ) g) d hunit
    (QD.Lib.ShiftedArg.arg_sub_conj H hH S s (E : ℂ) g)
  have hGA : (shiftedArg H S s (E : ℂ) g)⁻¹ = G := rfl
  rw [hGA] at hward
  have him : ∀ x, (((g x).im : ℝ) : ℂ) = siteTrace (matImPart G) x := by
    intro x
    have h1 : ∀ a, matImPart G (x, a) (x, a) = (((G (x, a) (x, a)).im : ℝ) : ℂ) := fun a =>
      QD.Lib.matImPart_diag (block G x x) a
    have h2 : (g x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
      rw [htr x, siteTrace, ← hG, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
        Complex.im_sum]
    rw [h2, siteTrace]
    simp only [h1]
    push_cast
    rfl
  have hvec : (fun x => (0 : ℂ) + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ fun x => (((g x).im : ℝ) : ℂ))) x) =
      fun x => ((d x : ℝ) : ℂ) := by
    funext x
    simp only [hd, Complex.ofReal_im, zero_add, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Matrix.mulVec,
      dotProduct, cplx, Matrix.map_apply, Complex.ofReal_sum]
  unfold WardPair
  rw [hvec]
  constructor
  · funext x
    rw [him x, hward.2, QD.Lib.siteTrace_mul_orbDiag_mul]
  · funext x
    rw [him x, hward.1, QD.Lib.siteTrace_mul_orbDiag_mul, QD.Lib.twoRes_swap G Gᴴ]

/-- The transform is within `max |v - v_*| / v_*` of the identity. -/
lemma norm_transformT_sub_one_le (𝒢 : Finpartition Λ) {τ vs a : ℝ} (hτ : τ ≠ 0) (hvs : 0 < vs) (ha : 0 ≤ a)
    (v : Λ → ℂ) (hv : ∀ x, ‖v x - (vs : ℂ)‖ ≤ a) :
    matOpNorm (transformT (cellAverage 𝒢) τ 0 (vs : ℂ) v - 1) ≤ a / vs := by
  change ‖transformT (cellAverage 𝒢) τ 0 (vs : ℂ) v - 1‖ ≤ a / vs
  have e : transformT (cellAverage 𝒢) τ 0 (vs : ℂ) v - 1 =
      ((vs : ℂ))⁻¹ • (Matrix.diagonal (fun x => v x - (vs : ℂ)) * cellAverage 𝒢) := by
    have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
    rw [transformT, add_sub_cancel_left, zero_add]
    congr 1
    field_simp
  have hd : ‖Matrix.diagonal (fun x => v x - (vs : ℂ))‖ ≤ a := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg ha).2 hv
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvs.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hvs.le)
  refine (norm_mul_le _ _).trans ?_
  have h := mul_le_mul hd (QD.Lib.PairBounds.norm_cellAverage_le 𝒢) (norm_nonneg _) ha
  rwa [mul_one] at h

lemma cells_singleton {R : ℝ} (hR : 1 ≤ R) :
    ∀ Q ∈ (M6.singletonGrid Λ).parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R := by
  intro Q hQ
  obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hQ
  refine ⟨x, x, ?_, fun i => ?_⟩
  · simp [box]
  · simpa [boxSide] using hR

lemma cells_grid (𝒢 : Finpartition Λ) {ℓ D R : ℝ} (hR : D + 1 ≤ R)
    (hbox : ∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast ℓ Q) (hD : (M3.gridDiameter 𝒢 : ℝ) ≤ D) :
    ∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R := by
  intro Q hQ
  obtain ⟨lo, hi, hle, hQbox, -⟩ := hbox Q hQ
  refine ⟨lo, hi, hQbox.le, fun i => ?_⟩
  have hlo : lo ∈ Q := by rw [hQbox]; exact Finset.left_mem_Icc.2 hle
  have hhi : hi ∈ Q := by rw [hQbox]; exact Finset.right_mem_Icc.2 hle
  have h1 : supDist lo hi ≤ M3.gridDiameter 𝒢 :=
    ((Finset.le_sup (f := fun y => supDist lo y) hhi).trans
      (Finset.le_sup (f := fun x => Q.sup fun y => supDist x y) hlo)).trans
      (Finset.le_sup (f := fun Q => Q.sup fun x => Q.sup fun y => supDist x y) hQ)
  have h2 : (lo i - hi i).natAbs ≤ supDist lo hi :=
    Finset.le_sup (f := fun j => (lo j - hi j).natAbs) (Finset.mem_univ i)
  have h3 : boxSide lo hi i ≤ (M3.gridDiameter 𝒢 : ℤ) + 1 := by
    unfold boxSide
    omega
  have h4 : (boxSide lo hi i : ℝ) ≤ (M3.gridDiameter 𝒢 : ℝ) + 1 := by exact_mod_cast h3
  linarith

lemma heightLength_tauOf {J : ℝ} (hJ : 0 ≤ J) : heightLength (tauOf J) 0 = J := by
  rw [heightLength, add_zero, tauOf, ← Real.rpow_mul hJ]
  norm_num

/-- Lemma 5.15 from the singleton grid to a grid of sides comparable to `J^{0.6}`. -/
theorem grid_change (hG : QD.M1Grid.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {Cg : ℝ} (hCg : 1 ≤ Cg) :
    ∃ c₀ Cm : ℝ, 0 < c₀ ∧ 0 < Cm ∧ ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (M : ℕ) (Cpr q ν₀ Cemp J μ κ E : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
        H.IsHermitian → 2 ≤ J → -2 < E → E < 2 → 0 < κ → κ ≤ (mscBoundary E).im → 0 ≤ μ → μ ≤ c₀ * κ →
        IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
        Pt (walkMatrix c Λ) Cpr q ν₀ Cemp J μ (timeOf J) E 0 H g →
        ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (Cg⁻¹ * J ^ (0.6 : ℝ)) Q) →
          (M3.gridDiameter 𝒢 : ℝ) ≤ Cg * J ^ (0.6 : ℝ) →
          relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
              (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
                (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤
            ENNReal.ofReal (μ + 4 * Cm * Cg * c₀ * J ^ (-0.4 : ℝ) * (1 + μ)) := by
  obtain ⟨c₀, Cm, hc₀, hCm, h⟩ := hG cstar hc0 hc1 (2 * Cg) (by linarith)
  refine ⟨c₀, Cm, hc₀, hCm, fun Λ hΛ c hcl hcd M Cpr q ν₀ Cemp J μ κ E H g hH hJ hE1 hE2 hκ hκm hμ hμc hg P 𝒢 hbox
    hdiam => ?_⟩
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  set S := walkMatrix c Λ with hS
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hGdef
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have htau : 1 - timeOf J = tauOf J := one_sub_timeOf J
  have hs0 : 0 ≤ timeOf J := by
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    unfold timeOf
    linarith
  have hs1 : timeOf J < 1 := by linarith
  set v : Λ → ℝ := fun x => (g x).im with hv
  set X : Matrix Λ Λ ℝ := fun x y => QD.Lib.Resolvent.blockSq G x y with hX
  have hcX : cplx X = twoRes G Gᴴ := by
    ext x y
    exact (QD.Lib.Resolvent.twoRes_conjTranspose G x y).symm
  have hvpos : ∀ x, 0 < v x := fun x => (P.inv x).1
  have hXnn : ∀ x y, 0 ≤ X x y := fun x y => QD.Lib.Resolvent.blockSq_nonneg G x y
  have hward := ward_real S hH hg
  rw [← hGdef, htau] at hward
  have hunit := (P.rel rfl).1
  have hrel := (P.rel rfl).2
  have hz : (⟨E, 0⟩ : ℂ) = (E : ℂ) := rfl
  rw [hz, ← hGdef, htau] at hunit hrel
  have hsecond := (h Λ hΛ c hcl hcd).2 E hE1 hE2 (timeOf J) hs0 hs1 v X hvpos hXnn
  simp only [← hS, htau, heightLength_tauOf hJ0.le] at hsecond
  rw [hcX] at hsecond
  have h06 : (1 : ℝ) ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hCg06 : (1 : ℝ) ≤ Cg * J ^ (0.6 : ℝ) := one_le_mul_of_one_le_of_one_le hCg h06
  have h06J : J ^ (0.6 : ℝ) ≤ J := (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans_eq (Real.rpow_one J)
  set R : ℝ := 2 * (Cg * J ^ (0.6 : ℝ)) with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hRJ : R ≤ 2 * Cg * J := by
    rw [hR, mul_assoc 2 Cg J]
    gcongr
  have hmain := hsecond hward hunit R hR1 hRJ (M6.singletonGrid Λ) 𝒢 (cells_singleton hR1)
    (cells_grid 𝒢 (by rw [hR]; linarith) hbox hdiam)
  have hT : ∀ 𝒦 : Finpartition Λ,
      matOpNorm (transformT (cellAverage 𝒦) (tauOf J) 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) - 1) ≤ c₀ := by
    intro 𝒦
    have hvs : 0 < vStarReal E := hκ.trans_le hκm
    refine (norm_transformT_sub_one_le 𝒦 hτ0.ne' hvs hμ _ fun x => ?_).trans ?_
    · have htr := P.trace x
      rw [show mc E 0 = mscBoundary E from ite_eq_right (lt_irrefl _)] at htr
      have e : ((v x : ℝ) : ℂ) - (vStarReal E : ℂ) = (((g x - mscBoundary E).im : ℝ) : ℂ) := by
        rw [Complex.sub_im, Complex.ofReal_sub]
        rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans htr
    · rw [div_le_iff₀ hvs]
      exact hμc.trans (mul_le_mul_of_nonneg_left hκm hc₀.le)
  have hmain' := hmain (hT _) (hT _)
  have hrealT : ∀ 𝒦 : Finpartition Λ, realT (cellAverage 𝒦) (timeOf J) E g =
      transformT (cellAverage 𝒦) (tauOf J) 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) := by
    intro 𝒦
    rw [Lib.RealTEq.realT_eq, htau]
  rw [hrealT]
  rw [hrealT] at hrel
  have hratio : R / J = 2 * Cg * J ^ (-0.4 : ℝ) := by
    have : J ^ (0.6 : ℝ) = J ^ (-0.4 : ℝ) * J := by
      rw [← Real.rpow_add_one hJ0.ne']
      norm_num
    rw [hR, this]
    field_simp
  have hJm : 0 ≤ J ^ (-0.4 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hfac : Cm * (R / J) *
      (matOpNorm (transformT (cellAverage (M6.singletonGrid Λ)) (tauOf J) 0 (vStarReal E : ℂ)
          (fun x => (v x : ℂ)) - 1) +
        matOpNorm (transformT (cellAverage 𝒢) (tauOf J) 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) - 1)) ≤
      4 * Cm * Cg * c₀ * J ^ (-0.4 : ℝ) := by
    rw [hratio]
    have h2 := add_le_add (hT (M6.singletonGrid Λ)) (hT 𝒢)
    have h3 : 0 ≤ Cm * (2 * Cg * J ^ (-0.4 : ℝ)) :=
      mul_nonneg hCm.le (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hCg)) hJm)
    exact (mul_le_mul_of_nonneg_left h2 h3).trans_eq (by ring)
  have hnn : 0 ≤ 4 * Cm * Cg * c₀ * J ^ (-0.4 : ℝ) := by
    have : 0 ≤ Cg := zero_le_one.trans hCg
    positivity
  refine hmain'.trans ?_
  refine (add_le_add hrel (mul_le_mul' (ENNReal.ofReal_le_ofReal hfac) (add_le_add_right hrel 1))).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hμ, ← ENNReal.ofReal_mul hnn,
    ← ENNReal.ofReal_add hμ (mul_nonneg hnn (add_nonneg zero_le_one hμ))]

end QD.Everylength
