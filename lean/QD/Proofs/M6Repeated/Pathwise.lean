module

public import QD.Statements.M6.M6Profiles
public import QD.Lib.SupDist
public import QD.Proofs.M6Repeated.Repeated
public import QD.Proofs.M6Repeated.Forcing

/-!
# Lemma 10.6: the repeated parameter on one path ((10.24), proof of Lemma 10.6)

`pathwise`: from the forcing error from time zero (`|(X_u - X_0 - ∫_0^u XSX)_{xy}| ≤ ε f_{h(s)}(x,y)`), `X_0 = m²`, the stopping
bound `|(X_u - K_u)_{xy}| ≤ M^{-0.49} f_{h(u)}(x,y)` and Lemma 10.4 (`f * f ≤ C_q h² f`), `repeated_bound` gives
`|(X_s - K_s)_{xy}| ≤ C (ε + M^{-0.98}(1 + log M)) f_{h(s)}(x,y)`, with `∫_0^s h² = log((1+η)/(1-s+η)) ≤ log 2 + 2b log M`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `Ξ_u K_u = K_u Ξ_u = m²` for `K_u = walkKernel S u m m`. -/
lemma xi_walkKernel (S : Matrix Λ Λ ℝ) {m : ℂ} (hm : m ≠ 0) (u : ℝ)
    (hU : IsUnit (1 - ((u : ℂ) * m ^ 2) • cplx S)) :
    xi (m ^ 2) (cplx S) u * walkKernel S u m m = m ^ 2 • 1 ∧ walkKernel S u m m * xi (m ^ 2) (cplx S) u = m ^ 2 • 1 := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  set Ξ := xi (m ^ 2) (cplx S) u with hΞ
  set A : Matrix Λ Λ ℂ := (m ^ 2)⁻¹ • Ξ with hA
  have e : walkKernel S u m m = A⁻¹ := by
    unfold walkKernel walkLambda
    congr 1
    rw [hA, hΞ, xi, smul_sub, smul_smul]
    congr 2
    · rw [sq]
    · field_simp
  have hΞA : Ξ = m ^ 2 • A := by rw [hA, smul_smul, mul_inv_cancel₀ hm2, one_smul]
  have hΞinv : Ξ * Ξ⁻¹ = 1 := Matrix.mul_nonsing_inv Ξ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  have hright : A * (m ^ 2 • Ξ⁻¹) = 1 := by
    rw [hA, smul_mul_smul_comm, inv_mul_cancel₀ hm2, one_smul, hΞinv]
  have hdet : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hright
  rw [e, hΞA, smul_mul_assoc, mul_smul_comm, Matrix.mul_nonsing_inv A hdet, Matrix.nonsing_inv_mul A hdet]
  exact ⟨rfl, rfl⟩

/-- `h(r)² = (1 - r + η)⁻¹`. -/
lemma height_sq {r η : ℝ} (hr : 0 < 1 - r + η) : heightLength (1 - r) η ^ 2 = (1 - r + η)⁻¹ := by
  unfold heightLength
  rw [← Real.rpow_mul_natCast hr.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- `∫_0^s h² ≤ log 2 + 2 log H` when `h(s) ≤ H`. -/
lemma integral_height_sq {η s H : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η)
    (hH : heightLength (1 - s) η ≤ H) :
    IntervalIntegrable (fun r => heightLength (1 - r) η ^ 2) volume 0 s ∧
      ∫ r in (0 : ℝ)..s, heightLength (1 - r) η ^ 2 ≤ Real.log 2 + 2 * Real.log H := by
  have hb : ∀ r ∈ uIcc 0 s, 0 < 1 - r + η := fun r hr => by
    rw [uIcc_of_le hs0] at hr
    linarith [hr.2]
  have hcont : ContinuousOn (fun r : ℝ => heightLength (1 - r) η ^ 2) (uIcc 0 s) :=
    (ContinuousOn.rpow_const (by fun_prop) fun r hr => Or.inl (hb r hr).ne').pow 2
  refine ⟨hcont.intervalIntegrable, ?_⟩
  have e : ∫ r in (0 : ℝ)..s, heightLength (1 - r) η ^ 2 = ∫ r in (0 : ℝ)..s, ((1 + η) - r)⁻¹ := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [height_sq (hb r hr)]
    ring_nf
  rw [e, intervalIntegral.integral_comp_sub_left (fun x => x⁻¹), sub_zero,
    integral_inv_of_pos (by linarith) (by linarith)]
  have hh0 : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hs _
  have h1 : (1 + η) / (1 + η - s) ≤ 2 * heightLength (1 - s) η ^ 2 := by
    rw [height_sq hs, div_le_iff₀ (by linarith), show 1 - s + η = 1 + η - s by ring, mul_assoc,
      inv_mul_cancel₀ (by linarith)]
    linarith
  have h2 := Real.log_le_log (div_pos (by linarith) (by linarith)) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have h3 := Real.log_le_log hh0 hH
  push_cast at h2
  linarith

/-- The profile length: `1/√2 ≤ h(u)` for `0 ≤ u`, `η ≤ 1`. -/
lemma height_ge {η u : ℝ} (hη1 : η ≤ 1) (hu0 : 0 ≤ u) (hu : 0 < 1 - u + η) : 1 / √2 ≤ heightLength (1 - u) η := by
  have h1 := Real.rpow_le_rpow_of_nonpos hu (show 1 - u + η ≤ 2 by linarith) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  refine le_trans (le_of_eq ?_) h1
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]

/-- **The repeated parameter on one path.** -/
theorem pathwise (hProf : QD.M6Profiles.Stmt) {Cpr q δ b : ℝ} (hCpr : 1 ≤ Cpr) (hq : 10003 ≤ q) (hδ : 0 < δ)
    (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (S : Matrix Λ Λ ℝ), WalkFacts S → ∀ (η : ℝ), 0 ≤ η → η ≤ 1 →
    ∀ (m : ℂ), m ≠ 0 → ‖m‖ ≤ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + η →
    (∀ u ∈ Icc 0 s, ‖(u : ℂ) * m ^ 2‖ ≤ 1 ∧ ((u : ℂ) * m ^ 2).re ≤ 1 - δ) →
    ∀ M : ℕ, 1 ≤ M → heightLength (1 - s) η ≤ (M : ℝ) ^ b →
    ∀ X : ℝ → Matrix Λ Λ ℂ, ContinuousOn X (Icc 0 s) → X 0 = m ^ 2 • 1 →
    ∀ ε : ℝ, 0 ≤ ε →
    (∀ u ∈ Icc 0 s, ∀ x y, ‖X u x y - X 0 x y - ∫ v in (0 : ℝ)..u, (X v * cplx S * X v) x y‖ ≤
      ε * prof η Cpr q x y s) →
    (∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - walkKernel S u m m) x y‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) * prof η Cpr q x y u) →
    ∀ x y, ‖(X s - walkKernel S s m m) x y‖ ≤
      C * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) * prof η Cpr q x y s := by
  have hq0 : 0 ≤ q + 1 := by linarith
  obtain ⟨CR, hCR, hrep⟩ := repeated_bound hδ hq0
  unfold QD.M6Profiles.Stmt at hProf
  obtain ⟨_, -, hP⟩ := hProf Cpr hCpr
  obtain ⟨CqP, hCqP, hP2⟩ := hP q (by linarith)
  refine ⟨CR * (1 + CqP * (1 + 2 * b)), by positivity, ?_⟩
  intro Λ S hS η hη hη1 m hm hm1 s hs0 hs1 hsη hw M hM hH X hX hX0 ε hε hE hZ x y
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hCpq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  have hbu : ∀ u ∈ Icc 0 s, 0 < 1 - u + η := fun u hu => by linarith [hu.2]
  -- the profiles
  have hL : ∀ u ∈ Icc 0 s, 1 ≤ Cpr * q * heightLength (1 - u) η := by
    intro u hu
    have h1 := height_ge hη1 hu.1 (hbu u hu)
    have h2 : (1 : ℝ) / 2 ≤ 1 / √2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : √2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have h3 : 10003 ≤ Cpr * q := by nlinarith
    nlinarith
  have hfacts : ∀ u ∈ Icc 0 s, (∀ x y : Λ, 0 < prof η Cpr q x y u) ∧
      (∀ x y : Λ, prof η Cpr q x y u = prof η Cpr q y x u) ∧
      ∀ x v y : Λ, prof η Cpr q v y u ≤ (1 + (supDist x.1 v.1 : ℝ)) ^ (q + 1) * prof η Cpr q x y u := by
    intro u hu
    refine ⟨fun x y => prof_pos hCpq (hbu u hu) x y, fun x y => ?_, fun x v y => ?_⟩
    · unfold prof M6.sqProfile
      rw [QD.Lib.SupDist.supDist_comm]
    · exact sqProfile_ratio (hL u hu) (by linarith) x.1 v.1 y.1
  have hsI : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  obtain ⟨hF0, hFs, hFr⟩ := hfacts s hsI
  -- the convolution
  set a : ℝ → ℝ := fun u => CqP * heightLength (1 - u) η ^ 2 with ha
  have hconv : ∀ u ∈ Icc 0 s, ∀ x y : Λ, ∑ v, prof η Cpr q x v u * prof η Cpr q v y u ≤ a u * prof η Cpr q x y s := by
    intro u hu x y
    have h1 := ((hP2.1 Λ (heightLength (1 - u) η) (height_ge hη1 hu.1 (hbu u hu))).2.1 x.1 y.1).1
    have e : ∑ v : Λ, prof η Cpr q x v u * prof η Cpr q v y u =
        ∑ v ∈ Λ, M6.sqProfile Cpr q (heightLength (1 - u) η) x.1 v * M6.sqProfile Cpr q (heightLength (1 - u) η) v y.1 :=
      Finset.sum_coe_sort Λ (fun v => M6.sqProfile Cpr q (heightLength (1 - u) η) x.1 v *
        M6.sqProfile Cpr q (heightLength (1 - u) η) v y.1)
    rw [e]
    refine h1.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hCqP.le).trans ?_)
    have hm' := prof_mono hCpq (by linarith) hu.2 hsη x y
    have hh2 : 0 ≤ heightLength (1 - u) η ^ 2 := sq_nonneg _
    change CqP * (heightLength (1 - u) η ^ 2 * prof η Cpr q x y u) ≤ CqP * heightLength (1 - u) η ^ 2 * prof η Cpr q x y s
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hm' (mul_nonneg hCqP.le hh2)
  obtain ⟨hhi, hhb⟩ := integral_height_sq hη hη1 hs0 hsη hH
  have hai : IntervalIntegrable a volume 0 s := hhi.const_mul CqP
  set A : ℝ := CqP * (1 + 2 * b) * (1 + Real.log M) with hA
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hMr
  have hAi : ∫ u in (0 : ℝ)..s, a u ≤ A := by
    rw [ha, intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hhb hCqP.le).trans ?_
    rw [Real.log_rpow (by linarith) b, hA]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have : Real.log 2 + 2 * (b * Real.log M) ≤ (1 + 2 * b) * (1 + Real.log M) := by nlinarith
    nlinarith
  -- the forcing error as a matrix
  have hEm : ∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - m ^ 2 • 1 - ∫ v in (0 : ℝ)..u, X v * cplx S * X v) x y‖ ≤
      ε * prof η Cpr q x y s := by
    intro u hu x y
    have hint : IntervalIntegrable (fun v => X v * cplx S * X v) volume 0 u := by
      refine ContinuousOn.intervalIntegrable (((hX.mul continuousOn_const).mul hX).mono ?_)
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc le_rfl hu.2
    have e : (∫ v in (0 : ℝ)..u, X v * cplx S * X v) x y = ∫ v in (0 : ℝ)..u, (X v * cplx S * X v) x y :=
      by
        let Lc : Matrix Λ Λ ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun A => A x y
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have e1 := (Lc.intervalIntegral_comp_comm hint).symm
        simp only [Lc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk] at e1
        exact e1
    rw [Matrix.sub_apply, Matrix.sub_apply, e, ← hX0]
    exact hE u hu x y
  have hK : ∀ u ∈ Icc 0 s, xi (m ^ 2) (cplx S) u * walkKernel S u m m = m ^ 2 • 1 ∧
      walkKernel S u m m * xi (m ^ 2) (cplx S) u = m ^ 2 • 1 := by
    intro u hu
    obtain ⟨hw1, hw2⟩ := hw u hu
    have hfS : ∀ x y : Λ, (0 : ℝ) < 1 := fun _ _ => one_pos
    obtain ⟨hU, -⟩ := xi_kernel hδ hq0 |>.choose_spec.2 Λ S hS _ hw1 hw2 (fun _ _ => 1) hfS (fun _ _ => rfl)
      (fun x v y => by
        rw [mul_one]
        exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ supDist x.1 v.1)]) hq0)
    exact xi_walkKernel S hm u hU
  have hm2 : ‖m ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hm1
  have hθ : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hmain := hrep Λ S hS (m ^ 2) s hs0 hs1 hm2 hw X (fun u => walkKernel S u m m) hX hK
    (fun x y => prof η Cpr q x y s) (fun u x y => prof η Cpr q x y u) a ε ((M : ℝ) ^ (-0.49 : ℝ)) A hε hθ hF0 hFs hFr
    hfacts hconv (fun u => mul_nonneg hCqP.le (sq_nonneg _)) hai hAi hEm hZ x y
  refine hmain.trans ?_
  have hθ2 : ((M : ℝ) ^ (-0.49 : ℝ)) ^ 2 = (M : ℝ) ^ (-0.98 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hθ2, hA]
  have hF := (hF0 x y).le
  have hM98 : 0 ≤ (M : ℝ) ^ (-0.98 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h1 : ε + (M : ℝ) ^ (-0.98 : ℝ) * (CqP * (1 + 2 * b) * (1 + Real.log M)) ≤
      (1 + CqP * (1 + 2 * b)) * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) := by
    have : 0 ≤ CqP * (1 + 2 * b) := by positivity
    nlinarith [mul_nonneg hM98 (by linarith : (0 : ℝ) ≤ 1 + Real.log M)]
  calc CR * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (CqP * (1 + 2 * b) * (1 + Real.log M))) * prof η Cpr q x y s
      ≤ CR * ((1 + CqP * (1 + 2 * b)) * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M))) * prof η Cpr q x y s := by
        gcongr
    _ = CR * (1 + CqP * (1 + 2 * b)) * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) * prof η Cpr q x y s := by ring

end QD.M6Repeated
