module

public import QD.Proofs.FContinuation.BErrUnionDv
public import QD.Proofs.FContinuation.BMeshCont

/-!
# Proposition 11.5, part (b): the estimates at a mesh point from the bounds of Steps 1–2 and clause (a)

proof of Proposition 11.5 ("This also bounds the change of the trace in the maximum norm") and. At a mesh
point `s'` with `τ' = 1 - s'`, from
* the change `D` of the continued data `𝒴 = 𝒴(s' - s) X_s` (opposite and equal signs; Step 1 with `linMap`),
* the change `d` of the trace `v` at every site (clause (a): the diagonal blocks change by at most `d`, `traceGap_sub_le_of_blocks`),
* the relative norms `St₁` of `[C°_{τ'}]` and, at a real parameter, `St₂` of `[𝒞_{τ'}]` (Step 2),
* at a real parameter, the two transfer inverses and `τ'𝒴₂` of norm at most `K_F` (`M7aInversesClaim` (d)),

the three estimates `hsame`, `hopp`, `hreal` of `bErr_of_mesh` (`meshEst`) hold with the error `feedErr` (`feedErr_bounds`): `‖[T]‖ ≤ d/|v_*|`
(at `Δ = 0` the transform is `1 + diag(v/v_* - 𝟙)𝒬`), `‖[𝓕]‖ ≤ 3K_F³τ'D` (`norm_transfer_sub_le`), and `‖𝒬‖ ≤ 1`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate

namespace QD.FContinuation

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The error at the mesh point: `(τ' + η)D` (equal signs), `d + (τ' + |Δ|)D + St₁` (opposite signs) and
`St₂ + d/|v_*| + 3K_F³τ'D` (the further differences at a real parameter), added up. -/
noncomputable def feedErr (τ η a w D d St₁ St₂ KF : ℝ) : ℝ :=
  (τ + η) * D + (d + (τ + a) * D + St₁) + (St₂ + w⁻¹ * d + 3 * KF ^ 3 * (τ * D))

/-- The change of `v = (g₁ - conj g₂)/(2i)` at a site from the changes of the diagonal blocks, for site traces. -/
lemma traceGap_sub_le_of_blocks (hM : 0 < M) {G₁ G₂ G₁' G₂' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₁ g₂ g₁' g₂' : Λ → ℂ} {d : ℝ} (e₁ : ∀ x, g₁ x = siteTrace G₁ x) (e₂ : ∀ x, g₂ x = siteTrace G₂ x)
    (e₁' : ∀ x, g₁' x = siteTrace G₁' x) (e₂' : ∀ x, g₂' x = siteTrace G₂' x)
    (h₁ : ∀ x, matOpNorm (block (G₁' - G₁) x x) ≤ d) (h₂ : ∀ x, matOpNorm (block (G₂' - G₂) x x) ≤ d) (x : Λ) :
    ‖traceGap g₁' (fun y => conj (g₂' y)) x - traceGap g₁ (fun y => conj (g₂ y)) x‖ ≤ d := by
  have hs : ∀ (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a b : Λ → ℂ), (∀ x, a x = siteTrace A x) →
      (∀ x, b x = siteTrace B x) → (∀ x, matOpNorm (block (B - A) x x) ≤ d) → ‖b x - a x‖ ≤ d := by
    intro A B a b ea eb hd
    have e : b x - a x = siteTrace (B - A) x := by
      rw [ea, eb, siteTrace, siteTrace, siteTrace, ← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [e]
    exact (norm_siteTrace_le hM _ x).trans (hd x)
  exact norm_traceGap_sub_le (hs _ _ _ _ e₁ e₁' h₁) (hs _ _ _ _ e₂ e₂' h₂)

/-- `‖diag(w)𝒬‖ ≤ d` for `|w| ≤ d` and `‖𝒬‖ ≤ 1`. -/
lemma norm_diag_mul_le {𝒬 : Matrix Λ Λ ℂ} (h𝒬 : ‖𝒬‖ ≤ 1) {w : Λ → ℂ} {d : ℝ} (hd : 0 ≤ d) (hw : ∀ x, ‖w x‖ ≤ d) :
    ‖Matrix.diagonal w * 𝒬‖ ≤ d :=
  (norm_mul_le _ _).trans ((mul_le_mul (norm_diagonal_le hd hw) h𝒬 (norm_nonneg _) hd).trans_eq (mul_one d))

/-- At `Δ = 0` and `τ ≠ 0`, the change of the transform is `diag(v₂ - v₁)𝒬 / v_*`. -/
lemma transformT_zero_sub (𝒬 : Matrix Λ Λ ℂ) {τ : ℝ} (hτ : τ ≠ 0) (vs : ℂ) (v₂ v₁ : Λ → ℂ) :
    transformT 𝒬 τ 0 vs v₂ - transformT 𝒬 τ 0 vs v₁ = vs⁻¹ • (Matrix.diagonal (fun x => v₂ x - v₁ x) * 𝒬) := by
  have e : (τ : ℂ) / (0 + τ * vs) = vs⁻¹ := by
    rw [zero_add, div_mul_cancel_left₀ (by exact_mod_cast hτ)]
  have hd : Matrix.diagonal (fun x => v₂ x - vs) - Matrix.diagonal (fun x => v₁ x - vs) =
      Matrix.diagonal (fun x => v₂ x - v₁ x) := by
    rw [Matrix.diagonal_sub]
    congr 1
    funext x
    ring
  rw [transformT, transformT, e, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, hd]

/-- **The estimates at the mesh point** from the changes `D` (data), `d` (traces), the relative norms `St₁`, `St₂` and, at a
real parameter, the transfer inverses (`K_F`). -/
lemma feedErr_bounds {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} (hS : ‖cplx S‖ ≤ 1) (h𝒬 : ‖𝒬‖ ≤ 1)
    {τ η D d St₁ St₂ KF : ℝ} {Δ vs : ℂ} {v₂ v₁ : Λ → ℂ} {Y₂ Y₁ Z₂ Z₁ : Matrix Λ Λ ℂ}
    (hτ : 0 ≤ τ) (hτη : η = 0 → 0 < τ) (hη : 0 ≤ η) (hD : 0 ≤ D) (hd : 0 ≤ d) (hSt₁ : 0 ≤ St₁) (hSt₂ : 0 ≤ St₂)
    (hKF : 1 ≤ KF)
    (hY : ‖Y₂ - Y₁‖ ≤ D) (hZ : ‖Z₂ - Z₁‖ ≤ D) (hv : ∀ x, ‖v₂ x - v₁ x‖ ≤ d)
    (hcirc : relNorm (energyForm S τ ‖Δ‖) (circDiff S 𝒬 τ Δ vs v₂ Y₂ v₁ Y₁) ≤ ENNReal.ofReal St₁)
    (hcomp : η = 0 → relNorm (energyForm S τ 0)
      (comparisonC (transformT 𝒬 τ 0 vs v₂) (transfer S τ Y₂) - comparisonC (transformT 𝒬 τ 0 vs v₁) (transfer S τ Y₁)) ≤
        ENNReal.ofReal St₂)
    (hF : η = 0 → IsUnit (1 + (τ : ℂ) • (Y₂ * (1 - cplx S))) ∧ IsUnit (1 + (τ : ℂ) • (Y₁ * (1 - cplx S))) ∧
      ‖(1 + (τ : ℂ) • (Y₂ * (1 - cplx S)))⁻¹‖ ≤ KF ∧ ‖(1 + (τ : ℂ) • (Y₁ * (1 - cplx S)))⁻¹‖ ≤ KF ∧
      ‖(τ : ℂ) • Y₂‖ ≤ KF) :
    distSame τ η Z₂ Z₁ ≤ feedErr τ η ‖Δ‖ ‖vs‖ D d St₁ St₂ KF ∧
      distOppCirc S 𝒬 τ Δ vs v₂ Y₂ v₁ Y₁ ≤ ENNReal.ofReal (feedErr τ η ‖Δ‖ ‖vs‖ D d St₁ St₂ KF) ∧
      (η = 0 → M7.realDataDiff S 𝒬 τ vs v₂ Y₂ v₁ Y₁ ≤ ENNReal.ofReal (feedErr τ η ‖Δ‖ ‖vs‖ D d St₁ St₂ KF)) := by
  have hm : ∀ X : Matrix Λ Λ ℂ, matOpNorm X = ‖X‖ := fun _ => rfl
  have hK0 : 0 ≤ KF := by linarith
  have hw : 0 ≤ ‖vs‖⁻¹ * d := mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hd
  have hTD : 0 ≤ 3 * KF ^ 3 * (τ * D) := by positivity
  have hS1 : 0 ≤ (τ + η) * D := mul_nonneg (by linarith) hD
  have hO : 0 ≤ d + (τ + ‖Δ‖) * D + St₁ := by positivity
  have hR : 0 ≤ St₂ + ‖vs‖⁻¹ * d + 3 * KF ^ 3 * (τ * D) := by positivity
  have hdiag : ‖Matrix.diagonal (fun x => v₂ x - v₁ x) * 𝒬‖ ≤ d := norm_diag_mul_le h𝒬 hd hv
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · unfold distSame feedErr
    rw [hm]
    nlinarith [mul_le_mul_of_nonneg_left hZ (by linarith : 0 ≤ τ + η)]
  · unfold distOppCirc
    have h2 : (τ + ‖Δ‖) * matOpNorm (Y₂ - Y₁) ≤ (τ + ‖Δ‖) * D := by
      rw [hm]
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    calc ENNReal.ofReal (matOpNorm (Matrix.diagonal (fun x => v₂ x - v₁ x) * 𝒬)) +
          ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (Y₂ - Y₁)) +
          relNorm (energyForm S τ ‖Δ‖) (circDiff S 𝒬 τ Δ vs v₂ Y₂ v₁ Y₁)
        ≤ ENNReal.ofReal d + ENNReal.ofReal ((τ + ‖Δ‖) * D) + ENNReal.ofReal St₁ := by
          gcongr
          rw [hm]
          exact hdiag
      _ = ENNReal.ofReal (d + (τ + ‖Δ‖) * D + St₁) := by
          rw [ENNReal.ofReal_add (by positivity) hSt₁, ENNReal.ofReal_add hd (by positivity)]
      _ ≤ ENNReal.ofReal (feedErr τ η ‖Δ‖ ‖vs‖ D d St₁ St₂ KF) := by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold feedErr
          linarith
  · obtain ⟨u₂, u₁, i₂, i₁, hP⟩ := hF h0
    have hτ0 : τ ≠ 0 := (hτη h0).ne'
    have hT : matOpNorm (transformT 𝒬 τ 0 vs v₂ - transformT 𝒬 τ 0 vs v₁) ≤ ‖vs‖⁻¹ * d := by
      rw [hm, transformT_zero_sub 𝒬 hτ0, norm_smul, norm_inv]
      exact mul_le_mul_of_nonneg_left hdiag (inv_nonneg.2 (norm_nonneg _))
    have hd' : ‖(τ : ℂ) • Y₂ - (τ : ℂ) • Y₁‖ ≤ τ * D := by
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left hY hτ
    have hFd : matOpNorm (transfer S τ Y₂ - transfer S τ Y₁) ≤ 3 * KF ^ 3 * (τ * D) := by
      rw [hm]
      exact norm_transfer_sub_le hS hKF u₂ u₁ i₂ i₁ hP hd'
    unfold M7.realDataDiff
    calc _ ≤ ENNReal.ofReal St₂ + ENNReal.ofReal (‖vs‖⁻¹ * d) + ENNReal.ofReal (3 * KF ^ 3 * (τ * D)) := by
          gcongr
          exact hcomp h0
      _ = ENNReal.ofReal (St₂ + ‖vs‖⁻¹ * d + 3 * KF ^ 3 * (τ * D)) := by
          rw [ENNReal.ofReal_add (by positivity) hTD, ENNReal.ofReal_add hSt₂ hw]
      _ ≤ ENNReal.ofReal (feedErr τ η ‖Δ‖ ‖vs‖ D d St₁ St₂ KF) := by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold feedErr
          linarith

end QD.FContinuation
