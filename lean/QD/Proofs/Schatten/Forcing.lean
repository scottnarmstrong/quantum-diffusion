module

public import QD.Proofs.Schatten.Numeric
public import QD.Proofs.Schatten.Setup

/-!
# The forcing with the cut, and the final estimates (Steps 2-4)

The noise `P Φ_k(-(A U_ι A)) P'` is cut at the far end of the restricted test (proof of Lemma 8.18): with `𝒜` the enlargement,
`P_{Λ'} X = P_{Λ'} X P_𝒜 + P_{Λ'} X P_{Λ ∖ 𝒜}` (or the same on the left). The first part is bounded by Step 3, the second by the
far estimate. Then the forcing, the linear term and the martingale are divided by `Ξ = γ_{|k|}² 𝖿² h⁴`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma nfacts_of {N Nb : (Fin 3 → ℕ) → ℝ} {k : Fin 3 → ℕ} {q : ℕ} {Nt N0 Nall Nmix : ℝ} (hN : ∀ j, j ≤ k → N j ≤ Nb j)
    (hNt : Nb k ≤ Nt) (hN0 : Nb 0 ≤ N0) (hNall : ∀ j, j ≤ k → Nb j ≤ Nall)
    (hNmix : ∀ j, j ≤ k → multiIndexAbs j < q → Nb j ≤ Nmix) : NFacts N k q Nt N0 Nall Nmix :=
  ⟨(hN k le_rfl).trans hNt, (hN 0 zero_le).trans hN0, fun j hj => (hN j hj).trans (hNall j hj),
    fun j hj hjq => (hN j hj).trans (hNmix j hj hjq)⟩

/-- **The forcing with the cut.** -/
lemma forcing_cut (hSI : QD.SchattenInequalities.Stmt) {qr : ℝ} (hq : 1 ≤ qr) (S : Matrix Λ Λ ℝ)
    (hS : ∀ x y, 0 ≤ S x y) (Wf img : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x) (hWf : ∀ x, Wf x = ∑ y, S x y * img y)
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : γ 0 = 1) {h : ℝ} (hh : 0 < h) (hγh : ∀ n, 1 ≤ n → h ≤ γ n)
    {C : ℝ} (hC : 0 ≤ C) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ j : Fin 3 → ℕ, ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, orbDisplaceNorm γ j (U i) * Z * (orbDisplaceNorm γ j (U i))ᴴ).PosSemidef ∧
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, (orbDisplaceNorm γ j (U i))ᴴ * Z * orbDisplaceNorm γ j (U i)).PosSemidef)
    {k : Fin 3 → ℕ} (hk : k ≠ 0) (w : (Fin 3 → ℕ) → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hwr : ∀ j, j ≤ k → ∀ y, ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ y x).re ≤ w j * img y)
    (hwc : ∀ j, j ≤ k → ∀ y, ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ x y).re ≤ w j * img y)
    {Wt Wr Wh : ℝ} {q : ℕ} (hWt : ∀ j, w j ≤ Wt) (hWr : ∀ j, w j ≤ Wr) (hWh : ∀ j, q ≤ multiIndexAbs j → w j ≤ Wh)
    (hkq : q ≤ multiIndexAbs k) (Λ' Aset : Finset (Fin 3 → ℤ)) (left : Bool) (Nb : (Fin 3 → ℕ) → ℝ)
    (hN1 : ∀ j, j ≤ k → schattenNorm (2 * qr) (orbProjSet M Λ' * wdisp Wf γ j A) ≤ Nb j ∧
      schattenNorm (2 * qr) (wdisp Wf γ j A * orbProjSet M Λ') ≤ Nb j)
    (hN2 : ∀ j, j ≤ k → schattenNorm (2 * qr) (orbProjSet M Aset * wdisp Wf γ j A) ≤ Nb j ∧
      schattenNorm (2 * qr) (wdisp Wf γ j A * orbProjSet M Aset) ≤ Nb j)
    {Nt N0 Nall Nmix : ℝ} (hNt : Nb k ≤ Nt) (hN0 : Nb 0 ≤ N0) (hNall : ∀ j, j ≤ k → Nb j ≤ Nall)
    (hNmix : ∀ j, j ≤ k → multiIndexAbs j < q → Nb j ≤ Nmix) {τ : ℝ}
    (hF : rnorm qr (fun i => orbProjSet M (if left then Λ' else Λ \ Aset) * wdisp Wf γ k (-(A * U i * A)) *
        orbProjSet M (if left then Λ \ Aset else Λ')) ≤ τ ∧
      cnorm qr (fun i => orbProjSet M (if left then Λ' else Λ \ Aset) * wdisp Wf γ k (-(A * U i * A)) *
        orbProjSet M (if left then Λ \ Aset else Λ')) ≤ τ) :
    rnorm qr (fun i => (if left then orbProjSet M Λ' else 1) * wdisp Wf γ k (-(A * U i * A)) *
        (if left then 1 else orbProjSet M Λ')) ≤ stepE C Wt Wr Wh h Nt N0 Nall Nmix q γ k + τ ∧
      cnorm qr (fun i => (if left then orbProjSet M Λ' else 1) * wdisp Wf γ k (-(A * U i * A)) *
        (if left then 1 else orbProjSet M Λ')) ≤ stepE C Wt Wr Wh h Nt N0 Nall Nmix q γ k + τ := by
  cases left
  · simp only [Bool.false_eq_true, ite_false] at hF ⊢
    have e : (fun i => (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Λ') =
        fun i => orbProjSet M Aset * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Λ' +
          orbProjSet M (Λ \ Aset) * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Λ' := by
      funext i
      rw [← orbProjSet_add_sdiff (M := M) Aset, Matrix.add_mul, Matrix.add_mul]
    rw [e]
    exact forcing_core hSI hq S hS Wf img hW hWf hγ hγ0 hh hγh hC A U hbr hk w hw0 hwr hwc hWt hWr hWh hkq Aset Λ'
      (nfacts_of (fun j hj => (hN2 j hj).1) hNt hN0 hNall hNmix)
      (nfacts_of (fun j hj => (hN1 j hj).2) hNt hN0 hNall hNmix) _ hF.1 hF.2
  · simp only [ite_true] at hF ⊢
    have e : (fun i => orbProjSet M Λ' * wdisp Wf γ k (-(A * U i * A)) * (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) =
        fun i => orbProjSet M Λ' * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Aset +
          orbProjSet M Λ' * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M (Λ \ Aset) := by
      funext i
      rw [← orbProjSet_add_sdiff (M := M) Aset, Matrix.mul_add]
    rw [e]
    exact forcing_core hSI hq S hS Wf img hW hWf hγ hγ0 hh hγh hC A U hbr hk w hw0 hwr hwc hWt hWr hWh hkq Λ' Aset
      (nfacts_of (fun j hj => (hN1 j hj).1) hNt hN0 hNall hNmix)
      (nfacts_of (fun j hj => (hN2 j hj).2) hNt hN0 hNall hNmix) _ hF.1 hF.2

/-- The far part vanishes when the enlargement is the whole cube. -/
lemma far_zero {qr : ℝ} (hq : 0 < qr) (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) (X : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    rnorm qr (fun i => orbProjSet M (if left then Λ' else Λ \ Λ) * X i * orbProjSet M (if left then Λ \ Λ else Λ')) = 0 ∧
      cnorm qr (fun i => orbProjSet M (if left then Λ' else Λ \ Λ) * X i * orbProjSet M (if left then Λ \ Λ else Λ')) = 0 := by
  have e : (fun i => (orbProjSet M (if left then Λ' else Λ \ Λ) * X i * orbProjSet M (if left then Λ \ Λ else Λ') :
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) = fun _ => 0 := by
    funext i
    cases left <;> simp [orbProjSet_empty]
  rw [e]
  have h0 : (fun _ : ι => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) = fun i => (0 : ℂ) • (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    simp
  rw [h0, rnorm_smul hq, cnorm_smul hq, norm_zero, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

/-- **The far part is small** (Step 2). -/
lemma far_small {qr : ℝ} (hq : 1 ≤ qr) {Wf : Λ → ℝ} {R : ℝ} (hW0 : ∀ x, 0 ≤ Wf x) (hW : ∀ x, Wf x ≤ R) {γ : ℕ → ℝ}
    (hγ : ∀ n, 1 ≤ γ n) (k : Fin 3 → ℕ) {ν : ℝ}
    (hν : ∀ x y : Λ, |(displacementMonomial k (x.1 - y.1) : ℝ)| ≤ ν)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {α μ c κ : ℝ} (hα : 0 ≤ α)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hκ : 0 < κ)
    (hA : ∀ x y, ‖block A x y‖ ≤ α * Real.exp (-(c * supDist x.1 y.1 / κ)))
    (hU : ∀ i x y, block (U i) x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hUn : ∀ i, ‖U i‖ ≤ μ) (d : ℕ)
    (Ql Qr : Finset (Fin 3 → ℤ)) (hsep : ∀ x y : Λ, x.1 ∈ Ql → y.1 ∈ Qr → d < supDist x.1 y.1)
    (hsmall : (Fintype.card ι : ℝ) * ((Fintype.card Λ * M : ℕ) : ℝ) ^ 2 *
      (R * ν * ((Fintype.card Λ : ℝ) ^ 2 * (α ^ 2 * μ * Real.exp (-(c * d / κ))))) ^ 2 ≤ 1 / 16) :
    rnorm qr (fun i => orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr) ≤ 1 / 4 ∧
      cnorm qr (fun i => orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr) ≤ 1 / 4 := by
  have hent := fun i p r => norm_far_entry_le hW0 hW hγ k hν A (U i) hα hμ hc hκ hA (hU i) (hUn i) d Ql Qr hsep p r
  have hhs := far_hs_le (fun i => (orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) hent
  have hs : √(∑ i, hsNorm ((orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr :
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ^ 2) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = √(1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hhs.trans hsmall)
  exact ⟨(rnorm_le_hs hq _).trans hs, (cnorm_le_hs hq _).trans hs⟩

/-- **The numbers of Step 3.** -/
lemma stepE_le {C Cw R h ht f L Cop CqC : ℝ} {q : ℕ} {γ : ℕ → ℝ} {k : Fin 3 → ℕ}
    (hC : 0 ≤ C) (hCw : 0 ≤ Cw) (hR : 0 ≤ R) (hh : 0 < h) (hht : h ≤ ht) (hf : 1 ≤ f) (hL1 : 1 ≤ L)
    (hLht : L / 2 ≤ ht) (hCop : 0 ≤ Cop) (hS0 : 0 ≤ threeS γ k) (hS : threeS γ k ≤ CqC)
    (hM : ¬ multiIndexAbs k ≤ q → threeM γ k ≤ CqC * L ^ (-10 : ℤ))
    (hA : √(6 * C) * (6 * (Cop + 1)) * CqC * R ≤ L / 8)
    (hB : 2 * √(24 * C * (1 + Cw)) * (6 * Cop) * CqC * f ^ (1 - (9 / 10 : ℝ) / q) ≤ f / 4) :
    stepE C (24 * (1 + Cw) * ht ^ 2) (6 * R ^ 2 * h ^ 2) (24 * (1 + Cw) * h ^ 2) h (6 * f * h ^ 2)
      (6 * Cop * f ^ (1 - (9 / 10 : ℝ) / q) * h ^ 2) (6 * (Cop + 1) * f * h ^ 2)
      (6 * Cop * f ^ (1 - (9 / 10 : ℝ) / q) * h ^ 2) q γ k ≤
      (6 * √(24 * C * (1 + Cw)) + 3 / 4) * (ht * f * h ^ 2) := by
  set κ := √(24 * C * (1 + Cw)) with hκ
  set e : ℝ := 1 - (9 / 10 : ℝ) / q with he
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hht0 : 0 ≤ ht := hh.le.trans hht
  have hf0 : 0 ≤ f := by linarith
  have hfe : 0 ≤ f ^ e := Real.rpow_nonneg hf0 _
  have s1 : √(C * (24 * (1 + Cw) * ht ^ 2)) = κ * ht := by
    rw [show C * (24 * (1 + Cw) * ht ^ 2) = 24 * C * (1 + Cw) * ht ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hht0]
  have s2 : √(C * (h ^ 2)⁻¹ * (6 * R ^ 2 * h ^ 2)) = √(6 * C) * R := by
    rw [show C * (h ^ 2)⁻¹ * (6 * R ^ 2 * h ^ 2) = 6 * C * R ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hR]
  have s3 : √(C * (24 * (1 + Cw) * h ^ 2)) = κ * h := by
    rw [show C * (24 * (1 + Cw) * h ^ 2) = 24 * C * (1 + Cw) * h ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
  have s4 : √(C * (6 * R ^ 2 * h ^ 2)) = √(6 * C) * (R * h) := by
    rw [show C * (6 * R ^ 2 * h ^ 2) = 6 * C * (R * h) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold stepE
  rw [s1, s2, s3, s4]
  have h6 : 0 ≤ √(6 * C) := Real.sqrt_nonneg _
  have hfh : 0 ≤ f * h ^ 2 := by positivity
  -- the split with `k₂ ≠ 0`
  have ta : √(6 * C) * R * (6 * (Cop + 1) * f * h ^ 2) * threeS γ k ≤ ht * f * h ^ 2 / 4 := by
    calc √(6 * C) * R * (6 * (Cop + 1) * f * h ^ 2) * threeS γ k
        ≤ √(6 * C) * R * (6 * (Cop + 1) * f * h ^ 2) * CqC :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (√(6 * C) * (6 * (Cop + 1)) * CqC * R) * (f * h ^ 2) := by ring
      _ ≤ (L / 8) * (f * h ^ 2) := mul_le_mul_of_nonneg_right hA hfh
      _ ≤ ht * f * h ^ 2 / 4 := by nlinarith
  -- the mixed splits and the pure split `(0, 0, k)`
  have tb : κ * h * (6 * Cop * f ^ e * h ^ 2) * threeS γ k ≤ ht * f * h ^ 2 / 8 := by
    calc κ * h * (6 * Cop * f ^ e * h ^ 2) * threeS γ k ≤ κ * ht * (6 * Cop * f ^ e * h ^ 2) * CqC := by
          gcongr
      _ = (2 * κ * (6 * Cop) * CqC * f ^ e) * (ht * h ^ 2) / 2 := by ring
      _ ≤ (f / 4) * (ht * h ^ 2) / 2 := by gcongr
      _ = ht * f * h ^ 2 / 8 := by ring
  have tc : κ * ht * (6 * Cop * f ^ e * h ^ 2) * threeS γ k ≤ ht * f * h ^ 2 / 8 := by
    calc κ * ht * (6 * Cop * f ^ e * h ^ 2) * threeS γ k ≤ κ * ht * (6 * Cop * f ^ e * h ^ 2) * CqC := by
          gcongr
      _ = (2 * κ * (6 * Cop) * CqC * f ^ e) * (ht * h ^ 2) / 2 := by ring
      _ ≤ (f / 4) * (ht * h ^ 2) / 2 := by gcongr
      _ = ht * f * h ^ 2 / 8 := by ring
  have lead : κ * ht * (6 * f * h ^ 2) = 6 * κ * (ht * f * h ^ 2) := by ring
  split_ifs with hq
  · nlinarith
  · -- the mixed splits with jumps: small coefficients
    have hLz : L * L ^ (-10 : ℤ) ≤ 1 := by
      rw [_root_.zpow_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
      calc L = L ^ (1 : ℤ) := (zpow_one L).symm
        _ ≤ L ^ (10 : ℤ) := zpow_le_zpow_right₀ hL1 (by norm_num)
    have hLz0 : 0 ≤ L ^ (-10 : ℤ) := by positivity
    have td : √(6 * C) * (R * h) * (6 * (Cop + 1) * f * h ^ 2) * threeM γ k ≤ ht * f * h ^ 2 / 8 := by
      calc √(6 * C) * (R * h) * (6 * (Cop + 1) * f * h ^ 2) * threeM γ k
          ≤ √(6 * C) * (R * h) * (6 * (Cop + 1) * f * h ^ 2) * (CqC * L ^ (-10 : ℤ)) :=
            mul_le_mul_of_nonneg_left (hM hq) (by positivity)
        _ = (√(6 * C) * (6 * (Cop + 1)) * CqC * R) * L ^ (-10 : ℤ) * (h * f * h ^ 2) := by ring
        _ ≤ (L / 8) * L ^ (-10 : ℤ) * (h * f * h ^ 2) := by gcongr
        _ = (L * L ^ (-10 : ℤ)) * (h * f * h ^ 2) / 8 := by ring
        _ ≤ 1 * (ht * f * h ^ 2) / 8 := by gcongr
        _ = ht * f * h ^ 2 / 8 := by ring
    nlinarith

/-- **The forcing divided by `Ξ`.** -/
lemma forcing_div_le {r c γK K₁ ht f h CF qp : ℝ} (hr0 : 0 ≤ r) (hc0 : 0 ≤ c) (hr : r ≤ K₁ * (ht * f * h ^ 2))
    (hc : c ≤ K₁ * (ht * f * h ^ 2)) (hγ : 0 < γK) (hf : 0 < f) (hh : 0 < h) (hCF : 0 ≤ CF) (hqp : 0 ≤ qp) :
    CF * qp * max ((γK * c) ^ 2) ((γK * r) ^ 2) / (γK ^ 2 * f ^ 2 * h ^ 4) ≤ CF * K₁ ^ 2 * qp * ht ^ 2 := by
  have hm : max ((γK * c) ^ 2) ((γK * r) ^ 2) ≤ γK ^ 2 * (K₁ * (ht * f * h ^ 2)) ^ 2 := by
    refine max_le ?_ ?_
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc 2) (by positivity)
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc CF * qp * max ((γK * c) ^ 2) ((γK * r) ^ 2) ≤ CF * qp * (γK ^ 2 * (K₁ * (ht * f * h ^ 2)) ^ 2) := by
        gcongr
    _ = CF * K₁ ^ 2 * qp * ht ^ 2 * (γK ^ 2 * f ^ 2 * h ^ 4) := by ring

/-- **The linear term divided by `Ξ`.** -/
lemma drift_div_le {D Γ1 X γK f h R Cq' υ : ℝ} (hD : D ≤ Γ1 * X) (hΓ0 : 0 ≤ Γ1)
    (hΓ : Γ1 ≤ 2 * f ^ (1 / 20 : ℝ) * (γK * (f * h ^ 2))) (hX0 : 0 ≤ X)
    (hX : X ≤ γK * (R * (Cq' * R ^ 200 * υ * f ^ 2 * h ^ 4))) (hγ : 0 < γK) (hf : 0 < f) (hh : 0 < h) :
    D / (γK ^ 2 * f ^ 2 * h ^ 4) ≤ 2 * Cq' * R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2 := by
  have h1 : D ≤ (2 * f ^ (1 / 20 : ℝ) * (γK * (f * h ^ 2))) * (γK * (R * (Cq' * R ^ 200 * υ * f ^ 2 * h ^ 4))) :=
    hD.trans (mul_le_mul hΓ hX hX0 (hΓ0.trans hΓ))
  have ef : f ^ (1 / 20 : ℝ) * f = f ^ (105 / 100 : ℝ) := by
    rw [show (105 / 100 : ℝ) = 1 / 20 + 1 by norm_num, Real.rpow_add hf, Real.rpow_one]
  rw [div_le_iff₀ (by positivity)]
  calc D ≤ _ := h1
    _ = 2 * Cq' * R ^ 201 * υ * (f ^ (1 / 20 : ℝ) * f) * h ^ 2 * (γK ^ 2 * f ^ 2 * h ^ 4) := by ring
    _ = _ := by rw [ef]

/-- **The martingale divided by `Ξ²`.** -/
lemma mart_div_le {Ssum Γ1 γK Kn f h C M R Km : ℝ} (hS0 : 0 ≤ Ssum) (hS : √Ssum ≤ Γ1 * (γK * Kn)) (hΓ0 : 0 ≤ Γ1)
    (hΓ : Γ1 ≤ 2 * f ^ (1 / 20 : ℝ) * (γK * (f * h ^ 2))) (hγ : 0 < γK) (hKn0 : 0 ≤ Kn)
    (hKn : Kn ≤ √(C / M) * (5 * R ^ 2 * h) * R * (Km * f ^ (55 / 100 : ℝ) * h ^ 2)) (hf : 0 < f) (hh : 0 < h)
    (hC : 0 ≤ C) (hM : 0 < M) :
    Ssum / (γK ^ 2 * f ^ 2 * h ^ 4) ^ 2 ≤ 100 * C * Km ^ 2 * M⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2 := by
  have h1 : √Ssum ≤ (2 * f ^ (1 / 20 : ℝ) * (γK * (f * h ^ 2))) *
      (γK * (√(C / M) * (5 * R ^ 2 * h) * R * (Km * f ^ (55 / 100 : ℝ) * h ^ 2))) :=
    hS.trans (mul_le_mul hΓ (mul_le_mul_of_nonneg_left hKn hγ.le) (by positivity) (hΓ0.trans hΓ))
  have h2 : Ssum ≤ ((2 * f ^ (1 / 20 : ℝ) * (γK * (f * h ^ 2))) *
      (γK * (√(C / M) * (5 * R ^ 2 * h) * R * (Km * f ^ (55 / 100 : ℝ) * h ^ 2)))) ^ 2 := by
    rw [← Real.sq_sqrt hS0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have ef : (f ^ (1 / 20 : ℝ) * f * f ^ (55 / 100 : ℝ)) ^ 2 = f ^ (-(8 / 10 : ℝ)) * (f ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (f ^ 2), ← Real.rpow_natCast f 2]
    rw [show f ^ (1 / 20 : ℝ) * f * f ^ (55 / 100 : ℝ) = f ^ ((1 / 20 : ℝ) + 1 + 55 / 100) by
      rw [Real.rpow_add hf, Real.rpow_add hf, Real.rpow_one]]
    rw [← Real.rpow_mul hf.le, ← Real.rpow_mul hf.le, ← Real.rpow_add hf]
    norm_num
  have eC : √(C / M) ^ 2 = C * M⁻¹ := by rw [Real.sq_sqrt (by positivity), div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  calc Ssum ≤ _ := h2
    _ = 100 * √(C / M) ^ 2 * Km ^ 2 * R ^ 6 * (f ^ (1 / 20 : ℝ) * f * f ^ (55 / 100 : ℝ)) ^ 2 * h ^ 10 * γK ^ 4 := by
        ring
    _ = _ := by
        rw [eC, ef]
        ring

end QD.Schatten
