module

public import QD.Proofs.DelmotteHeatKernel.Energy

/-!
# Davies' exponential twist and the Gaffney estimate for half-spaces

* `sq_wt_opPow_le`: for the weight `w(x) = e^{μ xᵢ}` with `|μ| ≤ 1`, `‖w S^k f‖² ≤ (1 + 24 μ²)^k ‖w f‖²`.
* `gaffney`: if `f` vanishes on `{s xᵢ > a}` (`s = ±1`) and `0 ≤ δ ≤ k`, the mass of `(S^k f)²` on `{s xᵢ ≥ a + δ}` is at most
  `e^{-δ²/(24k)} ‖f‖²` (choose `μ = s δ/(24k)`).
-/

@[expose] public section

open Function QD.Lib.WalkOps

namespace QD.DelmotteHeatKernel

/-- The weight `w(x) = e^{μ xᵢ}`. -/
noncomputable def wt (μ : ℝ) (i : Fin 3) (x : Site) : ℝ :=
  Real.exp (μ * (x i : ℝ))

/-- The coefficients `αⱼ = e^{-μ (e_j)ᵢ} - 1` of the twist. -/
noncomputable def tα (μ : ℝ) (i : Fin 3) (j : Fin 3) : ℝ :=
  Real.exp (-(μ * (coordVec j i : ℝ))) - 1

/-- The coefficients `βⱼ = e^{μ (e_j)ᵢ} - 1` of the twist. -/
noncomputable def tβ (μ : ℝ) (i : Fin 3) (j : Fin 3) : ℝ :=
  Real.exp (μ * (coordVec j i : ℝ)) - 1

lemma wt_add (μ : ℝ) (i j : Fin 3) (x : Site) :
    wt μ i x = Real.exp (-(μ * (coordVec j i : ℝ))) * wt μ i (x + coordVec j) := by
  unfold wt
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.add_apply]
  push_cast
  ring

lemma wt_sub (μ : ℝ) (i j : Fin 3) (x : Site) :
    wt μ i x = Real.exp (μ * (coordVec j i : ℝ)) * wt μ i (x - coordVec j) := by
  unfold wt
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.sub_apply]
  push_cast
  ring

/-- `w S f = S (w f) + D (w f)`. -/
lemma wt_op (c : Cond) (μ : ℝ) (i : Fin 3) (f : Site → ℝ) (x : Site) :
    wt μ i x * op c f x =
      op c (fun y => wt μ i y * f y) x + dgen c (tα μ i) (tβ μ i) (fun y => wt μ i y * f y) x := by
  simp only [op, dgen, tα, tβ, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (c x j * f (x + coordVec j)) * wt_add μ i j x +
      (c (x - coordVec j) j * f (x - coordVec j)) * wt_sub μ i j x

lemma coordVec_cast_bounds (j i : Fin 3) : 0 ≤ (coordVec j i : ℝ) ∧ (coordVec j i : ℝ) ≤ 1 := by
  rw [coordVec_apply]
  split_ifs <;> norm_num

lemma sq_exp_sub_one_le {y μ : ℝ} (hy : |y| ≤ |μ|) (hμ : |μ| ≤ 1) : (Real.exp y - 1) ^ 2 ≤ 4 * μ ^ 2 := by
  have h := Real.abs_exp_sub_one_le (hy.trans hμ)
  have h0 : 0 ≤ |Real.exp y - 1| := abs_nonneg _
  have h1 : (Real.exp y - 1) ^ 2 = |Real.exp y - 1| ^ 2 := (sq_abs _).symm
  have h2 : μ ^ 2 = |μ| ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  nlinarith [abs_nonneg y]

lemma abs_mul_coordVec_le (μ : ℝ) (j i : Fin 3) : |μ * (coordVec j i : ℝ)| ≤ |μ| := by
  obtain ⟨h0, h1⟩ := coordVec_cast_bounds j i
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

lemma tα_sq_le {μ : ℝ} (hμ : |μ| ≤ 1) (i j : Fin 3) : tα μ i j ^ 2 ≤ 4 * μ ^ 2 :=
  sq_exp_sub_one_le (by rw [abs_neg]; exact abs_mul_coordVec_le μ j i) hμ

lemma tβ_sq_le {μ : ℝ} (hμ : |μ| ≤ 1) (i j : Fin 3) : tβ μ i j ^ 2 ≤ 4 * μ ^ 2 :=
  sq_exp_sub_one_le (abs_mul_coordVec_le μ j i) hμ

lemma tα_add_tβ {μ : ℝ} (hμ : |μ| ≤ 1) (i j : Fin 3) :
    0 ≤ tα μ i j + tβ μ i j ∧ tα μ i j + tβ μ i j ≤ 2 * μ ^ 2 := by
  set y := μ * (coordVec j i : ℝ)
  have hy : |y| ≤ |μ| := abs_mul_coordVec_le μ j i
  have hy1 : |y| ≤ 1 := hy.trans hμ
  unfold tα tβ
  refine ⟨?_, ?_⟩
  · linarith [Real.add_one_le_exp y, Real.add_one_le_exp (-y)]
  · have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy1)).2
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg]; exact hy1))).2
    have h3 : y ^ 2 ≤ μ ^ 2 := by
      rw [← sq_abs y, ← sq_abs μ]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith

variable {c : Cond}

lemma fs_wt_mul (μ : ℝ) (i : Fin 3) {f : Site → ℝ} (hf : f.HasFiniteSupport) :
    (fun y => wt μ i y * f y).HasFiniteSupport :=
  hf.mul_right _

/-- One step of the twisted walk: `‖w S f‖² ≤ (1 + 24 μ²) ‖w f‖²`. -/
lemma sq_wt_op_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {μ : ℝ} (hμ : |μ| ≤ 1)
    (i : Fin 3) {f : Site → ℝ} (hf : f.HasFiniteSupport) :
    ∑ᶠ x, (wt μ i x * op c f x) ^ 2 ≤ (1 + 24 * μ ^ 2) * ∑ᶠ x, (wt μ i x * f x) ^ 2 := by
  simp_rw [wt_op]
  exact sq_op_add_dgen_le hc hdeg (tα_sq_le hμ i) (tβ_sq_le hμ i) (tα_add_tβ hμ i) (fs_wt_mul μ i hf)

lemma sq_wt_opPow_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {μ : ℝ} (hμ : |μ| ≤ 1)
    (i : Fin 3) (k : ℕ) {f : Site → ℝ} (hf : f.HasFiniteSupport) :
    ∑ᶠ x, (wt μ i x * opPow c k f x) ^ 2 ≤ (1 + 24 * μ ^ 2) ^ k * ∑ᶠ x, (wt μ i x * f x) ^ 2 := by
  induction k with
  | zero => simp [opPow]
  | succ k ih =>
    calc ∑ᶠ x, (wt μ i x * opPow c (k + 1) f x) ^ 2
        ≤ (1 + 24 * μ ^ 2) * ∑ᶠ x, (wt μ i x * opPow c k f x) ^ 2 :=
          sq_wt_op_le hc hdeg hμ i (fs_opPow c k hf)
      _ ≤ (1 + 24 * μ ^ 2) * ((1 + 24 * μ ^ 2) ^ k * ∑ᶠ x, (wt μ i x * f x) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 + 24 * μ ^ 2) ^ (k + 1) * ∑ᶠ x, (wt μ i x * f x) ^ 2 := by ring

lemma fs_ite {F : Site → ℝ} (hF : F.HasFiniteSupport) (P : Site → Prop) [DecidablePred P] :
    (fun x => if P x then F x else 0).HasFiniteSupport :=
  hF.subset fun x hx => by
    simp only [mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    exact hx.2

/-- **Gaffney estimate for half-spaces.** -/
lemma gaffney (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (i : Fin 3) {a : ℝ} {f : Site → ℝ} (hf : f.HasFiniteSupport)
    (hf0 : ∀ x : Site, a < ((s * x i : ℤ) : ℝ) → f x = 0) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ k) :
    ∑ᶠ x, (if a + δ ≤ ((s * x i : ℤ) : ℝ) then opPow c k f x ^ 2 else 0) ≤
      Real.exp (-(δ ^ 2 / (24 * k))) * ∑ᶠ x, f x ^ 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set lam : ℝ := δ / (24 * k) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]
    linarith
  have hss : (s : ℝ) ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
  set μ : ℝ := s * lam with hμdef
  have hμ : |μ| ≤ 1 := by
    rw [hμdef, abs_mul]
    rcases hs with h | h <;> simp [h, abs_of_nonneg hlam0, hlam1]
  have hμ2 : μ ^ 2 = lam ^ 2 := by rw [hμdef, mul_pow, hss, one_mul]
  have hwt : ∀ x : Site, wt μ i x ^ 2 = Real.exp (2 * lam * ((s * x i : ℤ) : ℝ)) := by
    intro x
    rw [wt, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hF := fs_opPow c k hf
  -- the region is controlled by the weight
  have h1 : ∀ x, (if a + δ ≤ ((s * x i : ℤ) : ℝ) then opPow c k f x ^ 2 else 0) ≤
      Real.exp (-(2 * lam * (a + δ))) * (wt μ i x * opPow c k f x) ^ 2 := by
    intro x
    split_ifs with h
    · rw [mul_pow, hwt, ← mul_assoc, ← Real.exp_add]
      have : 1 ≤ Real.exp (-(2 * lam * (a + δ)) + 2 * lam * ((s * x i : ℤ) : ℝ)) :=
        Real.one_le_exp (by nlinarith)
      nlinarith [sq_nonneg (opPow c k f x)]
    · positivity
  have h2 : ∀ x, (wt μ i x * f x) ^ 2 ≤ Real.exp (2 * lam * a) * f x ^ 2 := by
    intro x
    by_cases hx : a < ((s * x i : ℤ) : ℝ)
    · simp [hf0 x hx]
    · rw [mul_pow, hwt]
      push Not at hx
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
  have h3 : (1 + 24 * μ ^ 2) ^ k ≤ Real.exp (24 * lam ^ 2 * k) := by
    rw [hμ2]
    calc (1 + 24 * lam ^ 2) ^ k ≤ Real.exp (24 * lam ^ 2) ^ k := by
          gcongr
          linarith [Real.add_one_le_exp (24 * lam ^ 2)]
      _ = Real.exp (24 * lam ^ 2 * k) := by rw [← Real.exp_nat_mul]; ring_nf
  have hS : 0 ≤ ∑ᶠ x, f x ^ 2 := finsum_nonneg fun x => sq_nonneg _
  have hW : 0 ≤ ∑ᶠ x, (wt μ i x * f x) ^ 2 := finsum_nonneg fun x => sq_nonneg _
  calc ∑ᶠ x, (if a + δ ≤ ((s * x i : ℤ) : ℝ) then opPow c k f x ^ 2 else 0)
      ≤ ∑ᶠ x, Real.exp (-(2 * lam * (a + δ))) * (wt μ i x * opPow c k f x) ^ 2 :=
        finsum_le_finsum (fs_ite (fs_sq hF) _) ((fs_sq (fs_wt_mul μ i hF)).mul_right _) h1
    _ = Real.exp (-(2 * lam * (a + δ))) * ∑ᶠ x, (wt μ i x * opPow c k f x) ^ 2 := by rw [mul_finsum]
    _ ≤ Real.exp (-(2 * lam * (a + δ))) * ((1 + 24 * μ ^ 2) ^ k * ∑ᶠ x, (wt μ i x * f x) ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_wt_opPow_le hc hdeg hμ i k hf) (by positivity)
    _ ≤ Real.exp (-(2 * lam * (a + δ))) * (Real.exp (24 * lam ^ 2 * k) * (Real.exp (2 * lam * a) *
          ∑ᶠ x, f x ^ 2)) := by
        gcongr
        rw [mul_finsum]
        exact finsum_le_finsum (fs_sq (fs_wt_mul μ i hf)) ((fs_sq hf).mul_right _) h2
    _ = Real.exp (-(2 * lam * δ) + 24 * lam ^ 2 * k) * ∑ᶠ x, f x ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ = Real.exp (-(δ ^ 2 / (24 * k))) * ∑ᶠ x, f x ^ 2 := by
        congr 2
        rw [hlam]
        field_simp
        ring

end QD.DelmotteHeatKernel
