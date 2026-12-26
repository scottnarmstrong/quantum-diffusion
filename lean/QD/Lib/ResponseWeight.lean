module

public import QD.Defs.Model.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Library: the decay weight `(1 + |x|/r)^{-10}` on the lattice (proof of Proposition 16.3)

"the normalized square sum of `(1 + |x|/r)^{-10}` … `r^{-3}∑_{x∈Λ}(1 + |x|/r)^{-10}|Y(x)|² ≤ C sup_Q ‖Y‖²_{2,Q}` … use
integrability in `ℝ³`."

`wt r x = (1 + |x|/r)^{-10}`. Its sum over any finite set of sites is at most `27 r³` (`sum_wt_le`), by the product bound
`wt r x ≤ ∏ᵢ (1 + |xᵢ|/r)^{-2}` and a telescoping sum in one dimension. At two sites within distance `r` it changes by at most
the factor `2^{10}` (`wt_le_mul`).
-/

@[expose] public section

namespace QD.Lib.ResponseWeight

/-- The decay weight `(1 + |x|/r)^{-10}` at the site `x`. -/
noncomputable def wt (r : ℝ) (x : Site) : ℝ :=
  (1 + Site.norm x / r) ^ (-10 : ℤ)

lemma site_norm_nonneg (x : Site) : 0 ≤ Site.norm x :=
  norm_nonneg _

lemma abs_coord_le_norm (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ Site.norm x := by
  have h := PiLp.norm_apply_le (Site.toE x) i
  simpa [Site.norm, Site.toE] using h

lemma wt_pos {r : ℝ} (hr : 0 < r) (x : Site) : 0 < wt r x := by
  unfold wt
  have : 0 < 1 + Site.norm x / r := by positivity [site_norm_nonneg x]
  positivity

lemma wt_le_one {r : ℝ} (hr : 0 < r) (x : Site) : wt r x ≤ 1 := by
  unfold wt
  have h1 : 1 ≤ 1 + Site.norm x / r := by
    have := div_nonneg (site_norm_nonneg x) hr.le
    linarith
  exact zpow_le_one_of_nonpos₀ h1 (by norm_num)

/-- The one-dimensional telescoping bound. -/
lemma sum_Icc_inv_sq_le {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((1 + |(k : ℝ)| / r) ^ 2)⁻¹ ≤ 1 + 2 * r - 2 * r / (1 + K / r) := by
  induction K with
  | zero =>
    have e : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [e, Finset.sum_singleton]
    simp
  | succ K ih =>
    have e : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : -((K + 1 : ℕ) : ℤ) ∉ insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or, not_and_or]
      omega
    have h2 : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by
      simp only [Finset.mem_Icc, not_and_or]
      omega
    rw [e, Finset.sum_insert h1, Finset.sum_insert h2]
    have ha : |((-((K + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = (K : ℝ) + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg (by positivity)
    have hb : |(((K + 1 : ℕ) : ℤ) : ℝ)| = (K : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [ha, hb]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hp : 0 < 1 + (K : ℝ) / r := by positivity
    have hq : 0 < 1 + ((K : ℝ) + 1) / r := by positivity
    have key : ((1 + ((K : ℝ) + 1) / r) ^ 2)⁻¹ ≤ r / (1 + K / r) - r / (1 + ((K : ℝ) + 1) / r) := by
      rw [div_sub_div _ _ hp.ne' hq.ne', inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have e2 : r * (1 + ((K : ℝ) + 1) / r) - (1 + K / r) * r = 1 := by
        field_simp
        ring
      rw [e2]
      nlinarith [mul_pos hp hq]
    have e1 : 2 * r / (1 + K / r) = 2 * (r / (1 + K / r)) := by ring
    have e2 : 2 * r / (1 + ((K : ℝ) + 1) / r) = 2 * (r / (1 + ((K : ℝ) + 1) / r)) := by ring
    push_cast
    rw [e2]
    rw [e1] at ih
    linarith

/-- The one-dimensional sum over a finite set of integers. -/
lemma sum_inv_sq_le {r : ℝ} (hr : 0 < r) (T : Finset ℤ) :
    ∑ k ∈ T, ((1 + |(k : ℝ)| / r) ^ 2)⁻¹ ≤ 1 + 2 * r := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, T ⊆ Finset.Icc (-(K : ℤ)) K := by
    refine ⟨∑ k ∈ T, k.natAbs, fun k hk => ?_⟩
    have h := Finset.single_le_sum (f := fun k : ℤ => k.natAbs) (fun _ _ => Nat.zero_le _) hk
    simp only [Finset.mem_Icc]
    omega
  calc ∑ k ∈ T, ((1 + |(k : ℝ)| / r) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((1 + |(k : ℝ)| / r) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => by positivity
    _ ≤ 1 + 2 * r - 2 * r / (1 + K / r) := sum_Icc_inv_sq_le hr K
    _ ≤ 1 + 2 * r := by
        have : 0 ≤ 2 * r / (1 + K / r) := by positivity
        linarith

/-- The weight is at most the product of one-dimensional weights. -/
lemma wt_le_prod {r : ℝ} (hr : 0 < r) (x : Site) :
    wt r x ≤ ∏ i : Fin 3, ((1 + |(x i : ℝ)| / r) ^ 2)⁻¹ := by
  rw [Finset.prod_inv_distrib, wt, zpow_neg, zpow_ofNat]
  have hn := site_norm_nonneg x
  have h1 : 1 ≤ 1 + Site.norm x / r := by
    have := div_nonneg hn hr.le
    linarith
  have hfac : ∀ i, (1 + |(x i : ℝ)| / r) ^ 2 ≤ (1 + Site.norm x / r) ^ 2 := fun i => by
    have h0 : 0 ≤ 1 + |(x i : ℝ)| / r := by positivity
    have := div_le_div_of_nonneg_right (abs_coord_le_norm x i) hr.le
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hprod : ∏ i : Fin 3, (1 + |(x i : ℝ)| / r) ^ 2 ≤ ((1 + Site.norm x / r) ^ 2) ^ 3 := by
    rw [Fin.prod_univ_three, show ((1 + Site.norm x / r) ^ 2) ^ 3 =
      (1 + Site.norm x / r) ^ 2 * (1 + Site.norm x / r) ^ 2 * (1 + Site.norm x / r) ^ 2 by ring]
    have h0 : ∀ i, 0 ≤ (1 + |(x i : ℝ)| / r) ^ 2 := fun i => by positivity
    exact mul_le_mul (mul_le_mul (hfac 0) (hfac 1) (h0 1) (by positivity)) (hfac 2) (h0 2) (by positivity)
  have hpos : 0 < ∏ i : Fin 3, (1 + |(x i : ℝ)| / r) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  rw [inv_le_inv₀ (by positivity) hpos]
  calc ∏ i : Fin 3, (1 + |(x i : ℝ)| / r) ^ 2 ≤ ((1 + Site.norm x / r) ^ 2) ^ 3 := hprod
    _ = (1 + Site.norm x / r) ^ 6 := by ring
    _ ≤ (1 + Site.norm x / r) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)

/-- **The sum of the weight** over a finite set of sites is at most `(1 + 2r)³`. -/
lemma sum_wt_le {r : ℝ} (hr : 0 < r) (S : Finset Site) : ∑ x ∈ S, wt r x ≤ (1 + 2 * r) ^ 3 := by
  classical
  set T : Fin 3 → Finset ℤ := fun i => S.image fun x => x i with hT
  have hsub : S ⊆ Fintype.piFinset T := fun x hx =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image.2 ⟨x, hx, rfl⟩
  calc ∑ x ∈ S, wt r x ≤ ∑ x ∈ S, ∏ i : Fin 3, ((1 + |(x i : ℝ)| / r) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun x _ => wt_le_prod hr x
    _ ≤ ∑ x ∈ Fintype.piFinset T, ∏ i : Fin 3, ((1 + |(x i : ℝ)| / r) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ i : Fin 3, ∑ k ∈ T i, ((1 + |(k : ℝ)| / r) ^ 2)⁻¹ := (Finset.prod_univ_sum T fun _ k => ((1 + |(k : ℝ)| / r) ^ 2)⁻¹).symm
    _ ≤ ∏ _i : Fin 3, (1 + 2 * r) := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun i _ => sum_inv_sq_le hr (T i)
    _ = (1 + 2 * r) ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma site_norm_sub_le (x y : Site) : Site.norm x ≤ Site.norm y + Site.norm (x - y) := by
  unfold Site.norm
  have e : Site.toE x = Site.toE y + Site.toE (x - y) := by
    ext i
    simp [Site.toE]
  rw [e]
  exact norm_add_le _ _

/-- **Comparison of the weight** at two sites within distance `r`. -/
lemma wt_le_mul {r : ℝ} (hr : 0 < r) {x y : Site} (hxy : Site.norm (x - y) ≤ r) : wt r x ≤ 2 ^ 10 * wt r y := by
  unfold wt
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  have hx := site_norm_nonneg x
  have hy := site_norm_nonneg y
  have hle : 1 + Site.norm y / r ≤ 2 * (1 + Site.norm x / r) := by
    have h := site_norm_sub_le y x
    have hyx : Site.norm (y - x) = Site.norm (x - y) := by
      unfold Site.norm
      rw [← norm_neg]
      congr 1
      ext i
      simp [Site.toE]
    rw [hyx] at h
    have : Site.norm y / r ≤ Site.norm x / r + 1 := by
      rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
      linarith
    have := div_nonneg hx hr.le
    linarith
  have h0 : 0 ≤ 1 + Site.norm y / r := by positivity
  have hpos : 0 < (1 + Site.norm y / r) ^ 10 := by positivity
  have key : (1 + Site.norm y / r) ^ 10 ≤ 2 ^ 10 * (1 + Site.norm x / r) ^ 10 := by
    calc (1 + Site.norm y / r) ^ 10 ≤ (2 * (1 + Site.norm x / r)) ^ 10 := pow_le_pow_left₀ h0 hle 10
      _ = 2 ^ 10 * (1 + Site.norm x / r) ^ 10 := by ring
  calc ((1 + Site.norm x / r) ^ 10)⁻¹ = 2 ^ 10 * (2 ^ 10 * (1 + Site.norm x / r) ^ 10)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    _ ≤ 2 ^ 10 * ((1 + Site.norm y / r) ^ 10)⁻¹ := by
        gcongr

end QD.Lib.ResponseWeight
