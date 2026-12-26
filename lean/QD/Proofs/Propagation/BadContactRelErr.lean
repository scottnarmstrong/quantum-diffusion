module

public import QD.Proofs.Propagation.BadContactReal
public import QD.Proofs.Propagation.RelErr

/-!
# Proposition 11.1, Step 3: the relative error stays small after a contact time (real parameter)

proof of Proposition 11.1 at a real parameter. The reference form `𝒰_τ = Tᵗ 𝒦(𝒦 + τ)⁻¹ T`,
`𝒦 = T⁻ᵗ(1 - S)T⁻¹`, vanishes on the constants (`𝒦 T 𝟙 = 0`, `fixes_refU`); for a real invertible `T` it is positive semidefinite
with null vectors the constants, hence coercive on the centred parts (`coercive_refU`). The Ward identity at `Δ = 0` gives
`𝓕_τ v = 𝓕_τᵗ v = 0` for the transfer (`transfer_kills`), and `T 𝟙 = v/v_*`, so `𝒞_τ = Tᵗ𝓕_τT` fixes the constants too.
Hence a strict bound on `ε(τ) = ‖𝒞_τ - 𝒰_τ‖_{𝒰_τ}` at the limit holds eventually (`relError_eventually_lt`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ENNReal ComplexOrder MatrixOrder

namespace QD.Propagation

open QD.Lib.DistOppLimit

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma eq_zero_of_isUnit_mulVec {A : Matrix σ σ ℂ} (hA : IsUnit A) {x : σ → ℂ} (h : A *ᵥ x = 0) : x = 0 := by
  have e := congrArg (A⁻¹ *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA),
    Matrix.one_mulVec, Matrix.mulVec_zero] at e
  exact e

/-- Units are open along convergent matrices. -/
lemma eventually_isUnit {α : Type*} {l : Filter α} {Ak : α → Matrix σ σ ℂ} {A : Matrix σ σ ℂ}
    (h : Tendsto Ak l (𝓝 A)) (hA : IsUnit A) : ∀ᶠ k in l, IsUnit (Ak k) := by
  have hd := ((continuous_id.matrix_det).tendsto A).comp h
  filter_upwards [hd.eventually_ne ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero] with k hk
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)

lemma refK_transpose {S : Matrix σ σ ℝ} (hST : (cplx S)ᵀ = cplx S) (T : Matrix σ σ ℂ) : (refK S T)ᵀ = refK S T := by
  rw [refK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_one_sub hST,
    Matrix.mul_assoc]

/-- `𝒦 T 𝟙 = 0`. -/
lemma refK_mulVec {S : Matrix σ σ ℝ} (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1) {T : Matrix σ σ ℂ} (hTu : IsUnit T) :
    refK S T *ᵥ (T *ᵥ (1 : σ → ℂ)) = 0 := by
  rw [refK, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hTu), Matrix.mul_one, ← Matrix.mulVec_mulVec,
    one_sub_mulVec_one hS1, Matrix.mulVec_zero]

/-- **The reference form fixes the constants.** -/
lemma fixes_refU {S : Matrix σ σ ℝ} (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1) (hST : (cplx S)ᵀ = cplx S) {T : Matrix σ σ ℂ}
    (hTu : IsUnit T) {τ : ℝ} (hτ : τ ≠ 0) (hKu : IsUnit (refK S T + (τ : ℂ) • 1)) : Fixes (refU S τ T) := by
  have hK0 := refK_mulVec hS1 hTu
  refine fixes_of ?_ ?_
  · simp only [refU, refF, ← Matrix.mulVec_mulVec]
    rw [inv_mulVec_of_ker (Complex.ofReal_ne_zero.2 hτ) hKu hK0, Matrix.mulVec_smul, hK0, smul_zero, Matrix.mulVec_zero]
  · simp only [refU, refF, Matrix.transpose_mul, Matrix.transpose_transpose, refK_transpose hST,
      ← Matrix.mulVec_mulVec, hK0, Matrix.mulVec_zero]

/-- **The reference form at a real invertible `T` is nonnegative, with constant null vectors.** -/
lemma refU_psd_ker {S : Matrix σ σ ℝ} (hL : (1 - cplx S).PosSemidef) {T : Matrix σ σ ℂ} (hTu : IsUnit T)
    (hTr : Tᴴ = Tᵀ) {τ : ℝ} (hτ : 0 < τ) :
    (refU S τ T).PosSemidef ∧ ∀ u, refU S τ T *ᵥ u = 0 → (1 - cplx S) *ᵥ u = 0 := by
  have hinv : (T⁻¹)ᵀ = (T⁻¹)ᴴ := by
    rw [Matrix.transpose_nonsing_inv, ← hTr, ← Matrix.conjTranspose_nonsing_inv]
  have hKpsd : (refK S T).PosSemidef := by
    rw [refK, hinv]
    exact hL.conjTranspose_mul_mul_same _
  obtain ⟨hKu, hρ⟩ := QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hKpsd 0 hτ
  rw [Complex.ofReal_zero, zero_smul, add_zero] at hρ
  have hρpsd : (refF τ (refK S T)).PosSemidef := by
    rw [refF, hρ, ← Matrix.nonneg_iff_posSemidef]
    refine cfc_nonneg fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hKpsd) hx
    positivity
  have hTTu : IsUnit Tᵀ := (Matrix.isUnit_transpose T).2 hTu
  refine ⟨?_, fun u hu => ?_⟩
  · rw [refU, ← hTr]
    exact hρpsd.conjTranspose_mul_mul_same _
  · simp only [refU, refF, ← Matrix.mulVec_mulVec] at hu
    have h0 := eq_zero_of_isUnit_mulVec hTTu hu
    rw [Matrix.mulVec_mulVec] at h0
    have h1 := ker_of_mul_inv hKu h0
    rw [refK, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hTu), Matrix.mul_one, ← Matrix.mulVec_mulVec] at h1
    exact eq_zero_of_isUnit_mulVec ((Matrix.isUnit_transpose _).2 ((Matrix.isUnit_nonsing_inv_iff).2 hTu)) h1

/-- **The reference form at a real invertible `T` is coercive on the centred parts.** -/
lemma coercive_refU {S : Matrix σ σ ℝ} (hL : (1 - cplx S).PosSemidef) (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1)
    (hST : (cplx S)ᵀ = cplx S) (hker : ∀ u, (1 - cplx S) *ᵥ u = 0 → ∃ z : ℂ, u = z • (1 : σ → ℂ))
    {T : Matrix σ σ ℂ} (hTu : IsUnit T) (hTr : Tᴴ = Tᵀ) {τ : ℝ} (hτ : 0 < τ) (hKu : IsUnit (refK S T + (τ : ℂ) • 1)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ f, lam * sqLen (ctr f) ≤ (star f ⬝ᵥ (refU S τ T *ᵥ f)).re := by
  obtain ⟨hpsd, hk⟩ := refU_psd_ker hL hTu hTr hτ
  exact exists_coercive_ctr (fixes_refU hS1 hST hTu hτ.ne' hKu) (re_form_nonneg hpsd)
    fun u h => hker u (hk u (mulVec_eq_zero_of_re hpsd h))

omit [DecidableEq σ] in
/-- `𝒞 = Tᵗ 𝓕 T` fixes the constants when `𝓕` and `𝓕ᵗ` kill `T 𝟙`. -/
lemma fixes_comparisonC {T F : Matrix σ σ ℂ} (h1 : F *ᵥ (T *ᵥ (1 : σ → ℂ)) = 0) (h2 : Fᵀ *ᵥ (T *ᵥ (1 : σ → ℂ)) = 0) :
    Fixes (comparisonC T F) := by
  refine fixes_of ?_ ?_
  · simp only [comparisonC, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  · simp only [comparisonC, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, h2,
      Matrix.mulVec_zero]

omit [DecidableEq σ] in
/-- The Ward identity at `Δ = 0`: `X (τ S v) = v` and `Xᵗ (τ S v) = v`. -/
lemma ward_raw {S : Matrix σ σ ℝ} {τ : ℝ} {v : σ → ℂ} {X : Matrix σ σ ℂ} (hW : WardPair S τ 0 v X) :
    X *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v ∧ Xᵀ *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v := by
  have e : (fun x => (0 : ℂ) + ((τ : ℂ) • (cplx S *ᵥ v)) x) = (τ : ℂ) • (cplx S *ᵥ v) := funext fun x => zero_add _
  obtain ⟨h1, h2⟩ := hW
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- **The transfer kills `v`** (Ward identity at `Δ = 0`): `𝓕_τ v = 𝓕_τᵗ v = 0`. -/
lemma transfer_kills {S : Matrix σ σ ℝ} (hST : (cplx S)ᵀ = cplx S) {τ : ℝ}
    {v : σ → ℂ} {X : Matrix σ σ ℂ} (hW : WardPair S τ 0 v X) (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    transfer S τ X *ᵥ v = 0 ∧ (transfer S τ X)ᵀ *ᵥ v = 0 := by
  obtain ⟨h1, h2⟩ := ward_raw hW
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  constructor
  · have hA : (1 + (τ : ℂ) • (X * (1 - cplx S))) *ᵥ v = ((τ : ℂ) • X) *ᵥ v := by
      have h1' : (τ : ℂ) • (X *ᵥ (cplx S *ᵥ v)) = v := by rw [← Matrix.mulVec_smul]; exact h1
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_sub, smul_sub, h1', Matrix.smul_mulVec]
      abel
    rw [transfer, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hA, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, sub_self]
  · have hAT : (1 + (τ : ℂ) • (X * (1 - cplx S)))ᵀ *ᵥ (cplx S *ᵥ v) = v := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
        transpose_one_sub hST, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h2, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    have hdetT : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))ᵀ.det := by rw [Matrix.det_transpose]; exact hdet
    have hinv : ((1 + (τ : ℂ) • (X * (1 - cplx S)))ᵀ)⁻¹ *ᵥ v = cplx S *ᵥ v := by
      conv_lhs => rw [← hAT]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
    rw [transfer, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hinv, Matrix.transpose_smul, Matrix.smul_mulVec,
      ← Matrix.mulVec_smul, h2, sub_self]

/-- `𝓕_τ` and `𝓕_τᵗ` kill `T 𝟙` for the transform at `Δ = 0`. -/
lemma transfer_kills_T {S : Matrix σ σ ℝ} (hST : (cplx S)ᵀ = cplx S)
    (𝒬 : Matrix σ σ ℂ) (h𝒬 : 𝒬 *ᵥ (1 : σ → ℂ) = 1) {τ : ℝ} (hτ : τ ≠ 0) {vS : ℂ} (hvS : vS ≠ 0) {v : σ → ℂ}
    {X : Matrix σ σ ℂ} (hW : WardPair S τ 0 v X) (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    transfer S τ X *ᵥ (transformT 𝒬 τ 0 vS v *ᵥ (1 : σ → ℂ)) = 0 ∧
      (transfer S τ X)ᵀ *ᵥ (transformT 𝒬 τ 0 vS v *ᵥ (1 : σ → ℂ)) = 0 := by
  obtain ⟨h1, h2⟩ := transfer_kills hST hW hu
  rw [transformT_mulVec_one 𝒬 h𝒬 hτ hvS, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2, smul_zero]
  exact ⟨rfl, rfl⟩

/-- **A strict bound on the relative error at the limit holds eventually**, along data whose transfer kills `T 𝟙`, at a real
invertible limit transform. -/
theorem relError_eventually_lt {S : Matrix σ σ ℝ} (hL : (1 - cplx S).PosSemidef) (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1)
    (hST : (cplx S)ᵀ = cplx S) (hker : ∀ u, (1 - cplx S) *ᵥ u = 0 → ∃ z : ℂ, u = z • (1 : σ → ℂ)) {α : Type*}
    {l : Filter α} {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ)) (hτ0 : 0 < τ) {Tk Xk : α → Matrix σ σ ℂ}
    {T X : Matrix σ σ ℂ} (hT : Tendsto Tk l (𝓝 T)) (hX : Tendsto Xk l (𝓝 X)) (hTu : IsUnit T) (hTr : Tᴴ = Tᵀ)
    (hKu : IsUnit (refK S T + (τ : ℂ) • 1)) (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    (hF : transfer S τ X *ᵥ (T *ᵥ (1 : σ → ℂ)) = 0 ∧ (transfer S τ X)ᵀ *ᵥ (T *ᵥ (1 : σ → ℂ)) = 0)
    (hFk : ∀ᶠ k in l, transfer S (τk k) (Xk k) *ᵥ (Tk k *ᵥ (1 : σ → ℂ)) = 0 ∧
      (transfer S (τk k) (Xk k))ᵀ *ᵥ (Tk k *ᵥ (1 : σ → ℂ)) = 0) {y : ℝ≥0∞} (hy : relError S τ T X < y) :
    ∀ᶠ k in l, relError S (τk k) (Tk k) (Xk k) < y := by
  have hU := tendsto_refU S hτ hT hTu hKu
  have hC : Tendsto (fun k => comparisonC (Tk k) (transfer S (τk k) (Xk k))) l
      (𝓝 (comparisonC T (transfer S τ X))) := by
    unfold comparisonC
    exact (((continuous_id.matrix_transpose.tendsto _).comp hT).mul (tendsto_transfer S hτ hX hu)).mul hT
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hTi := tendsto_inv_of_isUnit hT hTu
  have hK : Tendsto (fun k => refK S (Tk k) + ((τk k : ℝ) : ℂ) • 1) l (𝓝 (refK S T + (τ : ℂ) • 1)) := by
    unfold refK
    exact ((((continuous_id.matrix_transpose.tendsto _).comp hTi).mul_const _).mul hTi).add (hτc.smul_const 1)
  obtain ⟨lam, hlam, hco⟩ := coercive_refU hL hS1 hST hker hTu hTr hτ0 hKu
  have hpos : ∀ᶠ k in l, 0 < τk k := hτ.eventually (lt_mem_nhds hτ0)
  have hfΦ : ∀ᶠ k in l, Fixes (refU S (τk k) (Tk k)) := by
    filter_upwards [hpos, eventually_isUnit hT hTu, eventually_isUnit hK hKu] with k h1 h2 h3
    exact fixes_refU hS1 hST h2 h1.ne' h3
  have hfΦ₀ := fixes_refU hS1 hST hTu hτ0.ne' hKu
  have hfY : ∀ᶠ k in l, Fixes (comparisonC (Tk k) (transfer S (τk k) (Xk k)) - refU S (τk k) (Tk k)) := by
    filter_upwards [hfΦ, hFk] with k h1 h2
    exact (fixes_comparisonC h2.1 h2.2).sub h1
  exact relNorm_eventually_lt_ctr hU (hC.sub hU) hlam hco hfΦ hfΦ₀ hfY ((fixes_comparisonC hF.1 hF.2).sub hfΦ₀) hy

end QD.Propagation
