module

public import QD.Proofs.Propagation.BadContactCtr

/-!
# Proposition 11.1, Step 3: the distance from the walk stays small after a contact time (real parameter)

proof of Proposition 11.1 at a real parameter (`η = 0`, `Δ = 0`). The form `ℰ_{τ,0} = (1 - S)(1 - S + τ)⁻¹` of
`dist_τ` vanishes on the constants, and only there (`ker (1 - S)` = constants); it is coercive on the centred parts
(`exists_coercive_ctr`). The Ward identity (5.19) at `Δ = 0` (`WardPairClaim`) for the data `(v, X)` and the reference
`(v_* 𝟙, K)` makes `C_τ(X, T) 𝟙 = C_τ(X, T)ᵀ 𝟙 = 0` (`centredC_fixes`). Hence `relNorm_eventually_lt_ctr` applies and a strict
bound on `dist_τ` at the limit holds eventually (`distOpp_eventually_lt_real`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.DistOppLimit

open QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `(A + τ)⁻¹ u = τ⁻¹ u` when `A u = 0`. -/
lemma inv_mulVec_of_ker {A : Matrix σ σ ℂ} {τ : ℂ} (hτ : τ ≠ 0) (hu : IsUnit (A + τ • 1)) {u : σ → ℂ}
    (h : A *ᵥ u = 0) : (A + τ • 1)⁻¹ *ᵥ u = τ⁻¹ • u := by
  have e : (A + τ • 1) *ᵥ (τ⁻¹ • u) = u := by
    rw [Matrix.mulVec_smul, Matrix.add_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, zero_add, smul_smul,
      inv_mul_cancel₀ hτ, one_smul]
  calc (A + τ • 1)⁻¹ *ᵥ u = (A + τ • 1)⁻¹ *ᵥ ((A + τ • 1) *ᵥ (τ⁻¹ • u)) := by rw [e]
    _ = τ⁻¹ • u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mulVec]

/-- `A (A + τ)⁻¹ u = 0` forces `A u = 0`. -/
lemma ker_of_mul_inv {A : Matrix σ σ ℂ} {τ : ℂ} (hu : IsUnit (A + τ • 1)) {u : σ → ℂ}
    (h : (A * (A + τ • 1)⁻¹) *ᵥ u = 0) : A *ᵥ u = 0 := by
  set w := (A + τ • 1)⁻¹ *ᵥ u
  have hw : A *ᵥ w = 0 := by rw [Matrix.mulVec_mulVec]; exact h
  have hu' : u = τ • w := by
    have e : (A + τ • 1) *ᵥ w = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mulVec]
    rw [← e, Matrix.add_mulVec, hw, Matrix.smul_mulVec, Matrix.one_mulVec, zero_add]
  rw [hu', Matrix.mulVec_smul, hw, smul_zero]

omit [DecidableEq σ] in
/-- For `A ⪰ 0`, `Re ⟨u, A u⟩ = 0` forces `A u = 0`. -/
lemma mulVec_eq_zero_of_re {A : Matrix σ σ ℂ} (hA : A.PosSemidef) {u : σ → ℂ} (h : (star u ⬝ᵥ (A *ᵥ u)).re = 0) :
    A *ᵥ u = 0 := by
  have h0 := Complex.le_def.1 (hA.dotProduct_mulVec_nonneg u)
  refine hA.dotProduct_mulVec_zero_iff.1 (Complex.ext ?_ ?_)
  · rw [h, Complex.zero_re]
  · rw [Complex.zero_im]
    exact h0.2.symm

omit [DecidableEq σ] in
lemma re_form_nonneg {A : Matrix σ σ ℂ} (hA : A.PosSemidef) (u : σ → ℂ) : 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re :=
  (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg u)).1

/-- `(1 - S) 𝟙 = 0` for a stochastic `S`. -/
lemma one_sub_mulVec_one {S : Matrix σ σ ℝ} (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1) :
    (1 - cplx S) *ᵥ (1 : σ → ℂ) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hS1, sub_self]

omit [Fintype σ] in
lemma transpose_one_sub {S : Matrix σ σ ℝ} (hST : (cplx S)ᵀ = cplx S) : (1 - cplx S)ᵀ = 1 - cplx S := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, hST]

/-- The energy form at `a = 0` is `(1 - S)(1 - S + τ)⁻¹`. -/
lemma energyForm_zero (S : Matrix σ σ ℝ) (τ : ℝ) :
    energyForm S τ 0 = (1 - cplx S) * (1 - cplx S + ((τ : ℝ) : ℂ) • 1)⁻¹ := by
  simp only [energyForm, Complex.ofReal_zero, zero_smul, add_zero, zero_add]

/-- **The energy form at `a = 0` fixes the constants.** -/
lemma fixes_energyForm {S : Matrix σ σ ℝ} (hL : (1 - cplx S).PosSemidef) (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1)
    (hST : (cplx S)ᵀ = cplx S) {τ : ℝ} (hτ : 0 < τ) : Fixes (energyForm S τ 0) := by
  have hu := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 hτ).1
  have h1 := one_sub_mulVec_one hS1
  rw [energyForm_zero]
  refine fixes_of ?_ ?_
  · rw [← Matrix.mulVec_mulVec, inv_mulVec_of_ker (Complex.ofReal_ne_zero.2 hτ.ne') hu h1, Matrix.mulVec_smul, h1,
      smul_zero]
  · rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, transpose_one_sub hST, h1, Matrix.mulVec_zero]

/-- **The energy form at `a = 0` is coercive on the centred parts** when the null vectors of `1 - S` are constant. -/
lemma coercive_energyForm {S : Matrix σ σ ℝ} (hL : (1 - cplx S).PosSemidef) (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1)
    (hST : (cplx S)ᵀ = cplx S) (hker : ∀ u, (1 - cplx S) *ᵥ u = 0 → ∃ z : ℂ, u = z • (1 : σ → ℂ)) {τ : ℝ}
    (hτ : 0 < τ) : ∃ lam : ℝ, 0 < lam ∧ ∀ f, lam * sqLen (ctr f) ≤ (star f ⬝ᵥ (energyForm S τ 0 *ᵥ f)).re := by
  obtain ⟨hu, hE⟩ := QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 hτ
  have hpsd : (energyForm S τ 0).PosSemidef := by
    rw [energyForm_zero, ← Matrix.nonneg_iff_posSemidef]
    have e : (1 - cplx S) * (1 - cplx S + ((τ : ℝ) : ℂ) • 1)⁻¹ =
        (1 - cplx S + ((0 : ℝ) : ℂ) • 1) * (1 - cplx S + ((τ : ℝ) : ℂ) • 1)⁻¹ := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]
    rw [e, hE]
    refine cfc_nonneg fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
    positivity
  refine exists_coercive_ctr (fixes_energyForm hL hS1 hST hτ) (re_form_nonneg hpsd) fun u hu0 => hker u ?_
  have h := mulVec_eq_zero_of_re hpsd hu0
  rw [energyForm_zero] at h
  exact ker_of_mul_inv hu h

/-- `T 𝟙 = v / v_*` for the transform at `Δ = 0`, when `𝒬 𝟙 = 𝟙`. -/
lemma transformT_mulVec_one (𝒬 : Matrix σ σ ℂ) (h𝒬 : 𝒬 *ᵥ (1 : σ → ℂ) = 1) {τ : ℝ} (hτ : τ ≠ 0) {vS : ℂ}
    (hvS : vS ≠ 0) (v : σ → ℂ) : transformT 𝒬 τ 0 vS v *ᵥ (1 : σ → ℂ) = vS⁻¹ • v := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  rw [transformT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h𝒬]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Pi.one_apply, smul_eq_mul, mul_one, zero_add]
  field_simp
  ring

/-- The Ward identity at `Δ = 0` in the form `(1 - τ X S) v = 0`. -/
lemma ward_one {S : Matrix σ σ ℝ} {τ : ℝ} {v : σ → ℂ} {X : Matrix σ σ ℂ} (hW : WardPair S τ 0 v X) :
    (1 - (τ : ℂ) • (X * cplx S)) *ᵥ v = 0 ∧ (1 - (τ : ℂ) • (cplx S * Xᵀ)) *ᵥ (cplx S *ᵥ v) = 0 := by
  have e : (fun x => (0 : ℂ) + ((τ : ℂ) • (cplx S *ᵥ v)) x) = (τ : ℂ) • (cplx S *ᵥ v) := funext fun x => zero_add _
  obtain ⟨h1, h2⟩ := hW
  rw [e, Matrix.mulVec_smul] at h1 h2
  constructor
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, sub_self]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, h2,
      sub_self]

/-- **The Ward identity makes `C_τ` fix the constants** (`Δ = 0`). -/
lemma centredC_fixes {S : Matrix σ σ ℝ} (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1) (hST : (cplx S)ᵀ = cplx S)
    (𝒬 : Matrix σ σ ℂ) (h𝒬 : 𝒬 *ᵥ (1 : σ → ℂ) = 1) {τ : ℝ} (hτ : τ ≠ 0) {vS : ℂ} (hvS : vS ≠ 0) {v : σ → ℂ}
    {X : Matrix σ σ ℂ} (hW : WardPair S τ 0 v X) : Fixes (centredC S τ X (transformT 𝒬 τ 0 vS v)) := by
  obtain ⟨h1, h2⟩ := ward_one hW
  have hT := transformT_mulVec_one 𝒬 h𝒬 hτ hvS v
  refine fixes_of ?_ ?_
  · rw [centredC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT, Matrix.mulVec_smul, h1, smul_zero,
      Matrix.mulVec_zero]
  · have hS : transformS S (transformT 𝒬 τ 0 vS v) *ᵥ (1 : σ → ℂ) = vS⁻¹ • (cplx S *ᵥ v) := by
      rw [transformS, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hT,
        Matrix.one_mulVec, Matrix.mulVec_sub, hS1, ← Matrix.mulVec_smul]
      abel
    have hXT : (1 - (τ : ℂ) • (X * cplx S))ᵀ = 1 - (τ : ℂ) • (cplx S * Xᵀ) := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hST]
    rw [centredC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hS, hXT, Matrix.mulVec_smul, h2, smul_zero, Matrix.mulVec_zero]

/-- **A strict bound on `dist_τ` at `Δ = 0` holds eventually** along convergent data satisfying the Ward identity. -/
theorem distOpp_eventually_lt_real {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B))
    (hB : ‖B‖ ≤ 1) (hL : (1 - cplx S).PosSemidef) (hS1 : cplx S *ᵥ (1 : σ → ℂ) = 1) (hST : (cplx S)ᵀ = cplx S)
    (hker : ∀ u, (1 - cplx S) *ᵥ u = 0 → ∃ z : ℂ, u = z • (1 : σ → ℂ)) (𝒬 : Matrix σ σ ℂ)
    (h𝒬 : 𝒬 *ᵥ (1 : σ → ℂ) = 1) {vS : ℂ} (hvS : vS ≠ 0) {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ}
    (hτ : Tendsto τk l (𝓝 τ)) (hτ0 : 0 < τ) {vk : α → σ → ℂ} {v : σ → ℂ} (hv : Tendsto vk l (𝓝 v))
    {Xk Kk : α → Matrix σ σ ℂ} {X K : Matrix σ σ ℂ} (hX : Tendsto Xk l (𝓝 X)) (hK : Tendsto Kk l (𝓝 K))
    (hW : WardPair S τ 0 v X) (hWK : WardPair S τ 0 (fun _ => vS) K)
    (hWk : ∀ᶠ k in l, WardPair S (τk k) 0 (vk k) (Xk k))
    (hWKk : ∀ᶠ k in l, WardPair S (τk k) 0 (fun _ => vS) (Kk k)) {y : ℝ≥0∞}
    (hy : distOpp S 𝒬 τ 0 vS v X (fun _ => vS) K < y) :
    ∀ᶠ k in l, distOpp S 𝒬 (τk k) 0 vS (vk k) (Xk k) (fun _ => vS) (Kk k) < y := by
  have hden : (0 : ℂ) + τ * vS ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hτ0.ne') hvS
  have hT := tendsto_transformT 𝒬 hτ hden hv
  have hT' := tendsto_transformT 𝒬 hτ hden (vk := fun _ => fun _ => vS) tendsto_const_nhds
  have hY := (tendsto_centredC S hτ hX hT).sub (tendsto_centredC S hτ hK hT')
  have hΦ := tendsto_energyForm hSB hB (a := 0) hτ (by rw [zero_add]; exact hτ0)
  have hpos : ∀ᶠ k in l, 0 < τk k := hτ.eventually (lt_mem_nhds hτ0)
  obtain ⟨lam, hlam, hco⟩ := coercive_energyForm hL hS1 hST hker hτ0
  have hfΦ : ∀ᶠ k in l, Fixes (energyForm S (τk k) 0) := by
    filter_upwards [hpos] with k hk
    exact fixes_energyForm hL hS1 hST hk
  have hfY : ∀ᶠ k in l, Fixes (centredC S (τk k) (Xk k) (transformT 𝒬 (τk k) 0 vS (vk k)) -
      centredC S (τk k) (Kk k) (transformT 𝒬 (τk k) 0 vS fun _ => vS)) := by
    filter_upwards [hpos, hWk, hWKk] with k hk h1 h2
    exact (centredC_fixes hS1 hST 𝒬 h𝒬 hk.ne' hvS h1).sub (centredC_fixes hS1 hST 𝒬 h𝒬 hk.ne' hvS h2)
  have hfY₀ := (centredC_fixes hS1 hST 𝒬 h𝒬 hτ0.ne' hvS hW).sub (centredC_fixes hS1 hST 𝒬 h𝒬 hτ0.ne' hvS hWK)
  have hu : Tendsto (fun k => matOpNorm (Matrix.diagonal (fun x => vk k x - vS) * 𝒬)) l
      (𝓝 (matOpNorm (Matrix.diagonal (fun x => v x - vS) * 𝒬))) := by
    refine (continuous_matOpNorm.tendsto _).comp (Tendsto.mul_const _ ?_)
    exact (((continuous_id.sub continuous_const).matrix_diagonal.tendsto v).comp hv :)
  have hw : Tendsto (fun k => (τk k + ‖(0 : ℂ)‖) * matOpNorm (Xk k - Kk k)) l
      (𝓝 ((τ + ‖(0 : ℂ)‖) * matOpNorm (X - K))) :=
    (hτ.add_const _).mul ((continuous_matOpNorm.tendsto _).comp (hX.sub hK))
  have ha := (ENNReal.tendsto_ofReal hu).add (ENNReal.tendsto_ofReal hw)
  have hc : ∀ y', relNorm (energyForm S τ ‖(0 : ℂ)‖)
      (centredC S τ X (transformT 𝒬 τ 0 vS v) - centredC S τ K (transformT 𝒬 τ 0 vS fun _ => vS)) < y' →
      ∀ᶠ k in l, relNorm (energyForm S (τk k) ‖(0 : ℂ)‖) (centredC S (τk k) (Xk k) (transformT 𝒬 (τk k) 0 vS (vk k)) -
        centredC S (τk k) (Kk k) (transformT 𝒬 (τk k) 0 vS fun _ => vS)) < y' := by
    rw [norm_zero]
    exact fun y' hy' => relNorm_eventually_lt_ctr hΦ hY hlam hco hfΦ (fixes_energyForm hL hS1 hST hτ0) hfY hfY₀ hy'
  exact add_eventually_lt ha (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hc hy

end QD.Propagation
