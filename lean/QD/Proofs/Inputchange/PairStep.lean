module

public import QD.Proofs.Inputchange.Centred
public import QD.Proofs.Inputchange.Telescope
public import QD.Lib.SiteTrace

/-!
# Proposition 12.3: one step of the telescoping for a pair of parameters

For two parameters `z₁, z₂` with old solutions at `H_k = H + E_k` and `H_{k+1}`, the data of the opposite pair
`v = traceGap g₁ (conj g₂)`, `X = 𝒳(G₁, G₂*)` change by localized amounts (`dX_loc`, `dv_le`), and the factors of `C°` are
conjugation bounded (`cb_res_pair`): `‖D̃_o G D̃_o⁻¹‖, ‖D̃_o⁻¹ G D̃_o‖ ≤ 4J³` at slope `J^{-9}/2` (`Old.res_conj`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma owt_conjTranspose (κ : ℝ) (o : Λ) : (owt M κ o)ᴴ = owt M κ o := by
  rw [owt_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  exact Complex.conj_ofReal _

lemma owt'_conjTranspose (κ : ℝ) (o : Λ) : (owt' M κ o)ᴴ = owt' M κ o := by
  rw [owt'_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  exact Complex.conj_ofReal _

lemma OLoc.conjTranspose {κ : ℝ} {o : Λ} {K : ℝ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : OLoc κ o K Y) :
    OLoc κ o K Yᴴ := by
  rw [oLoc_iff] at *
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, owt_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  exact h

lemma norm_owt_conjTranspose (κ : ℝ) (o : Λ) (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖owt M κ o * Yᴴ * owt' M κ o‖ = ‖owt' M κ o * Y * owt M κ o‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (owt' M κ o * Y * owt M κ o), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, owt_conjTranspose, owt'_conjTranspose, ← Matrix.mul_assoc]

/-- `𝒳(A, B)` is conjugation bounded when `A` and `B` are. -/
lemma cb_twoRes (hM : 0 < M) {κ L : ℝ} {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h1 : ∀ o, ‖owt M κ o * A * owt' M κ o‖ * ‖B‖ ≤ L) (h2 : ∀ o, ‖owt M κ o * B * owt' M κ o‖ * ‖A‖ ≤ L) :
    CB κ L (twoRes A B) := CB.of fun o => by
  refine ⟨?_, ?_⟩
  · rw [wt_twoRes_wt']
    exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (h1 o)
  · rw [QD.Lib.twoRes_swap B A]
    have e : wt' κ o * (twoRes B A)ᵀ * wt κ o = (wt κ o * twoRes B A * wt' κ o)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, wt_eq, wt'_eq, Matrix.diagonal_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [e, wt_twoRes_wt']
    refine (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans ?_
    exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans ((h2 o).trans_eq' (by rw [mul_comm]))

variable {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}

/-- The resolvent at an old solution is conjugation bounded at slope `J^{-9}/2`. -/
lemma Old.res_conj (h : Old H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J) (o : Λ) :
    ‖owt M ((J ^ 9)⁻¹ / 2) o * shiftedResolvent H S (timeOf J) z g * owt' M ((J ^ 9)⁻¹ / 2) o‖ ≤ 4 * J ^ 3 ∧
      ‖owt' M ((J ^ 9)⁻¹ / 2) o * shiftedResolvent H S (timeOf J) z g * owt M ((J ^ 9)⁻¹ / 2) o‖ ≤ 4 * J ^ 3 := by
  have hc := (h.conjData hS hJ).mono (by positivity) (half_le_self (by positivity))
  have e : (4 : ℝ) * J ^ 3 = 2 * (2 * J ^ 3) := by ring
  rw [e]
  exact ⟨norm_owt_conj_inv_le hc.range hc.unit hc.κ0 hc.κ1 hc.b₂0 hc.off hc.inv hc.small o,
    hc.norm_owt'_conj_inv_le o⟩

/-- **The pair matrix `𝒳(G₁, G₂*)` is conjugation bounded.** -/
lemma cb_res_pair (hM : 0 < M) (hS : WalkFacts S) (hJ : 4000 ≤ J) {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ}
    (h₁ : Old H S J z₁ g₁) (h₂ : Old H S J z₂ g₂) :
    CB ((J ^ 9)⁻¹ / 2) (8 * J ^ 6)
      (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ) := by
  have hJ1 : 1 ≤ J := by linarith
  have n1 := h₁.norm_res_le hS hJ1
  have n2 := h₂.norm_res_le hS hJ1
  have e : (8 : ℝ) * J ^ 6 = 4 * J ^ 3 * (2 * J ^ 3) := by ring
  rw [e]
  refine cb_twoRes hM (fun o => ?_) (fun o => ?_)
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul (h₁.res_conj hS hJ o).1 n2 (norm_nonneg _) (by positivity)
  · rw [norm_owt_conjTranspose]
    exact mul_le_mul (h₂.res_conj hS hJ o).2 n1 (norm_nonneg _) (by positivity)

/-- **The change of `𝒳(G₁, G₂*)` in one step is localized.** -/
lemma dX_loc (hM : 0 < M) (hS : WalkFacts S) (hJ : 1 ≤ J) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z₁ z₂ : ℂ}
    {g₁ g₂ g₁' g₂' : Λ → ℂ} (h₁ : Old H S J z₁ g₁) (h₂' : Old H' S J z₂ g₂') {o : Λ} {K : ℝ}
    (l₁ : OLoc ((J ^ 9)⁻¹ / 2) o K
      (shiftedResolvent H' S (timeOf J) z₁ g₁' - shiftedResolvent H S (timeOf J) z₁ g₁))
    (l₂ : OLoc ((J ^ 9)⁻¹ / 2) o K
      (shiftedResolvent H' S (timeOf J) z₂ g₂' - shiftedResolvent H S (timeOf J) z₂ g₂)) (hK : 0 ≤ K) :
    SLoc ((J ^ 9)⁻¹ / 2) o (4 * J ^ 3 * K)
      (twoRes (shiftedResolvent H' S (timeOf J) z₁ g₁') (shiftedResolvent H' S (timeOf J) z₂ g₂')ᴴ -
        twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ) := by
  rw [QD.Lib.Approx.twoRes_sub_tel, ← Matrix.conjTranspose_sub]
  have a := SLoc.twoRes_left hM l₁ (shiftedResolvent H' S (timeOf J) z₂ g₂')ᴴ
  have b := SLoc.twoRes_right hM l₂.conjTranspose (shiftedResolvent H S (timeOf J) z₁ g₁)
  rw [Matrix.l2_opNorm_conjTranspose] at a
  refine (a.add b).mono ?_
  have n1 := h₁.norm_res_le hS hJ
  have n2 := h₂'.norm_res_le hS hJ
  have := mul_le_mul_of_nonneg_left n2 hK
  have := mul_le_mul_of_nonneg_right n1 hK
  linarith

/-- **The change of `v = traceGap g₁ (conj g₂)` in one step decays from the root.** -/
lemma dv_le {g₁ g₂ g₁' g₂' : Λ → ℂ} {K κ : ℝ} {o : Λ}
    (d₁ : ∀ x, ‖g₁' x - g₁ x‖ ≤ K * Real.exp (-(κ * supDist x.1 o.1)))
    (d₂ : ∀ x, ‖g₂' x - g₂ x‖ ≤ K * Real.exp (-(κ * supDist x.1 o.1))) (x : Λ) :
    ‖(traceGap g₁' (fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y)) x‖ ≤
      K * Real.exp (-(κ * supDist x.1 o.1)) := by
  have e : (traceGap g₁' (fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y)) x =
      ((g₁' x - g₁ x) - conj (g₂' x - g₂ x)) / (2 * Complex.I) := by
    simp only [Pi.sub_apply, traceGap, map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  rw [div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith [d₁ x, d₂ x]

/-- The absolute column sums of the grid average are one. -/
lemma cellAverage_col_le (𝒢 : Finpartition Λ) (x : Λ) : ∑ y, ‖(cellAverage 𝒢)ᵀ x y‖ ≤ 1 := by
  have hsym : ∀ x y, QD.Lib.realAverage 𝒢 x y = QD.Lib.realAverage 𝒢 y x := fun x y => by
    have h := congrFun (congrFun (QD.Lib.cellAverage_transpose (𝒢 := 𝒢)) x) y
    rw [QD.Lib.cellAverage_eq_cplx, Matrix.transpose_apply, cplx, Matrix.map_apply, Matrix.map_apply] at h
    exact_mod_cast h.symm
  have e : ∀ y, ‖(cellAverage 𝒢)ᵀ x y‖ = QD.Lib.realAverage 𝒢 x y := fun y => by
    rw [Matrix.transpose_apply, QD.Lib.cellAverage_eq_cplx, cplx, Matrix.map_apply, Complex.norm_real,
      Real.norm_of_nonneg (QD.Lib.realAverage_nonneg 𝒢 _ _), hsym]
  rw [Finset.sum_congr rfl fun y _ => e y]
  exact (QD.Lib.realAverage_row_sum 𝒢 x).le

/-- The range of the transposed grid average. -/
lemma cellAverage_transpose_range (𝒢 : Finpartition Λ) (x y : Λ) (h : (cellAverage 𝒢)ᵀ x y ≠ 0) :
    (supDist x.1 y.1 : ℝ) ≤ M3.gridDiameter 𝒢 := by
  rw [QD.Lib.SupDist.supDist_comm]
  exact QD.Lib.Locality.rng_cellAverage 𝒢 y x h

end QD.Inputchange
