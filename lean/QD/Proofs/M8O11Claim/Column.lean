module

public import QD.Defs.M8.Setup
public import QD.Defs.M4.Tests
public import QD.Lib.M8Shared
public import QD.Lib.NormSq
public import QD.Lib.Resolvent
public import QD.Lib.SiteTrace
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.OrbitalNorms
public import QD.Lib.ColumnWeight
public import QD.Lib.TwoResNonneg
public import QD.Lib.M8TailShared

/-!
# Weighted column masses for `M8O11Claim`

`colMass w A y = ∑ₓ wₓ 𝒳(A, A^*)ₓᵧ`: the quantity of the column tests summed over an orbital basis, and the interpolation
between its value at order zero, its far part and the pure displacement of order `q` (§13.5).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

namespace QD.M8O11Claim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `∑ₓ wₓ Re 𝒳(A, A^*)ₓᵧ`. -/
noncomputable def colMass (w : Λ → ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : ℝ :=
  ∑ x, w x * (twoRes A Aᴴ x y).re

lemma re_twoRes_self (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    (twoRes A Aᴴ x y).re = (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖A (x, a) (y, b)‖ ^ 2 := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]

lemma colMass_add_le {w : Λ → ℝ} (hw : ∀ x, 0 ≤ w x) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    colMass w (A + B) y ≤ 2 * colMass w A y + 2 * colMass w B y := by
  unfold colMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h : (twoRes (A + B) (A + B)ᴴ x y).re ≤ 2 * (twoRes A Aᴴ x y).re + 2 * (twoRes B Bᴴ x y).re := by
    have e : 2 * ((M : ℝ)⁻¹ * ∑ a, ∑ b, ‖A (x, a) (y, b)‖ ^ 2) + 2 * ((M : ℝ)⁻¹ * ∑ a, ∑ b, ‖B (x, a) (y, b)‖ ^ 2)
        = (M : ℝ)⁻¹ * ∑ a, ∑ b, (2 * ‖A (x, a) (y, b)‖ ^ 2 + 2 * ‖B (x, a) (y, b)‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [re_twoRes_self, re_twoRes_self, re_twoRes_self, e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Matrix.add_apply]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A (x, a) (y, b)) (B (x, a) (y, b))) 2
    nlinarith only [h1, sq_nonneg (‖A (x, a) (y, b)‖ - ‖B (x, a) (y, b)‖)]
  refine (mul_le_mul_of_nonneg_left h (hw x)).trans_eq ?_
  ring

lemma colMass_congr (w : Λ → ℝ) {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : ∀ p q, ‖A p q‖ = ‖B p q‖) (y : Λ) :
    colMass w A y = colMass w B y :=
  Finset.sum_congr rfl fun x _ => by simp only [re_twoRes_self, h]

/-- A column mass with a bounded weight is bounded by the operator norm of the column. -/
lemma colMass_le_norm (hM : 0 < M) {w : Λ → ℝ} {W : ℝ} (hW : 0 ≤ W) (hwW : ∀ x, w x ≤ W)
    (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : colMass w B y ≤ W * ‖B * siteProj M y‖ ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : ∀ b : Fin M, ∑ x : Λ, ∑ a : Fin M, ‖B (x, a) (y, b)‖ ^ 2 ≤ ‖B * siteProj M y‖ ^ 2 := by
    intro b
    refine le_trans (le_of_eq ?_) (QD.Lib.NormSq.sum_norm_sq_col_le (B * siteProj M y) (y, b))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    simp [siteProj, Matrix.mul_diagonal]
  have h2 : ∑ x, (twoRes B Bᴴ x y).re ≤ ‖B * siteProj M y‖ ^ 2 := by
    simp only [re_twoRes_self, ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ hMr]
    have e : ∑ x : Λ, ∑ a : Fin M, ∑ b : Fin M, ‖B (x, a) (y, b)‖ ^ 2
        = ∑ b : Fin M, ∑ x : Λ, ∑ a : Fin M, ‖B (x, a) (y, b)‖ ^ 2 := by
      rw [Finset.sum_comm (f := fun b x => ∑ a : Fin M, ‖B (x, a) (y, b)‖ ^ 2)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [e]
    refine (Finset.sum_le_sum fun b _ => h1 b).trans_eq ?_
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hW)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hwW x) (QD.Lib.re_twoRes_nonneg _ _ _)

/-- Displacement and adjoint commute up to a sign. -/
lemma norm_orbDisplaceNorm_conjTranspose (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (p q : Λ × Fin M) : ‖orbDisplaceNorm γ k Aᴴ p q‖ = ‖(orbDisplaceNorm γ k A)ᴴ p q‖ := by
  have h : ‖(displacementMonomial k (p.1.1 - q.1.1) : ℂ)‖ = ‖(displacementMonomial k (q.1.1 - p.1.1) : ℂ)‖ := by
    simp only [displacementMonomial, Int.cast_prod, Int.cast_pow, norm_prod, norm_pow, Pi.sub_apply, Int.cast_sub]
    exact Finset.prod_congr rfl fun i _ => by rw [norm_sub_rev]
  simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, norm_star,
    norm_mul, h]

/-- The column mass of a displaced matrix is the column mass with the squared multiplier in the weight. -/
lemma colMass_displace (w : Λ → ℝ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    colMass w (orbDisplaceNorm γ k A) y
      = colMass (fun x => w x * ((displacementMonomial k (x.1 - y.1) : ℝ) / γ (multiIndexAbs k)) ^ 2) A y := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ a b : Fin M, ‖orbDisplaceNorm γ k A (x, a) (y, b)‖ ^ 2
      = ((displacementMonomial k (x.1 - y.1) : ℝ) / γ (multiIndexAbs k)) ^ 2 * ‖A (x, a) (y, b)‖ ^ 2 := by
    intro a b
    simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_intCast, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_pow]
    ring
  simp only [re_twoRes_self, h, ← Finset.mul_sum]
  ring

/-! ### Interpolation -/

/-- `u^a ≤ λ + λ^{-(q-a)/a} u^q`. -/
lemma pow_le_add_rpow_mul {u lam : ℝ} (hu : 0 ≤ u) (hlam : 0 < lam) {a q : ℕ} (ha : 0 < a) (haq : a ≤ q) :
    u ^ a ≤ lam + lam ^ (-(((q : ℝ) - a) / a)) * u ^ q := by
  have hpos : 0 ≤ lam ^ (-(((q : ℝ) - a) / a)) * u ^ q :=
    mul_nonneg (Real.rpow_nonneg hlam.le _) (pow_nonneg hu _)
  rcases le_or_gt (u ^ a) lam with h | h
  · linarith
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have h1 : lam ^ (((q : ℝ) - a) / a) ≤ u ^ (q - a) := by
    have h2 := Real.rpow_le_rpow hlam.le h.le (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr haq)) haR.le)
    refine h2.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, ← Real.rpow_natCast, Nat.cast_sub haq]
    congr 1
    field_simp
  have h3 : u ^ a ≤ lam ^ (-(((q : ℝ) - a) / a)) * u ^ q := by
    rw [Real.rpow_neg hlam.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hlam _)]
    calc u ^ a * lam ^ (((q : ℝ) - a) / a) ≤ u ^ a * u ^ (q - a) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
      _ = u ^ q := by rw [← pow_add, Nat.add_sub_cancel' haq]
  linarith

/-- The squared multiplier near the diagonal and, away from it, by the pure powers of a largest coordinate. -/
lemma monomial_bounds (k : Fin 3 → ℕ) (d : Fin 3 → ℤ) {r : ℝ} :
    ((∀ i, (|d i| : ℝ) ≤ r) → (displacementMonomial k d : ℝ) ^ 2 ≤ (r ^ multiIndexAbs k) ^ 2) ∧
      (displacementMonomial k d : ℝ) ^ 2 ≤ ∑ i, ((d i : ℝ) ^ 2) ^ multiIndexAbs k := by
  have e : (displacementMonomial k d : ℝ) ^ 2 = ∏ i, ((d i : ℝ) ^ 2) ^ k i := by
    simp only [displacementMonomial, Int.cast_prod, Int.cast_pow, ← Finset.prod_pow, ← pow_mul, mul_comm]
  have hpow : ∀ m : ℝ, ∏ i : Fin 3, m ^ k i = m ^ multiIndexAbs k := fun m => by
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  constructor
  · intro h
    rw [e, ← pow_mul, mul_comm, pow_mul, ← hpow]
    refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (sq_nonneg _) _) fun i _ => ?_
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => (d i : ℝ) ^ 2) Finset.univ_nonempty
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((d i : ℝ) ^ 2) ^ multiIndexAbs k)
      (fun i _ => pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i₀))
    rw [e, ← hpow]
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (sq_nonneg _) _) fun i _ =>
      pow_le_pow_left₀ (sq_nonneg _) (hi₀ i (Finset.mem_univ _)) _

/-- **Interpolation** between order zero, the far part and the pure order `q`. -/
lemma colMass_multiplier_le {w : Λ → ℝ} (hw : ∀ x, 0 ≤ w x) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ)
    {β r lam N F B : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hr : 0 ≤ r) {q : ℕ} {k : Fin 3 → ℕ}
    (ha : 0 < multiIndexAbs k) (haq : multiIndexAbs k ≤ q) (hN : colMass w A y ≤ N)
    (hF : ∑ x ∈ Finset.univ.filter (fun x : Λ => r < (supDist x.1 y.1 : ℝ)), w x * (twoRes A Aᴴ x y).re ≤ F)
    (hB : ∀ i : Fin 3, ∑ x, w x * (((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2 * (twoRes A Aᴴ x y).re ≤ B) :
    colMass (fun x => w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ multiIndexAbs k) ^ 2)) A y
      ≤ (r / β) ^ (2 * multiIndexAbs k) * N
        + 3 * (lam * F + lam ^ (-(((q : ℝ) - multiIndexAbs k) / multiIndexAbs k)) * B) := by
  set a := multiIndexAbs k with hadef
  set X : Λ → ℝ := fun x => (twoRes A Aᴴ x y).re with hXdef
  have hX : ∀ x, 0 ≤ X x := fun x => QD.Lib.re_twoRes_nonneg _ _ _
  set c : ℝ := lam ^ (-(((q : ℝ) - a) / a)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hlam.le _
  set far := Finset.univ.filter (fun x : Λ => r < (supDist x.1 y.1 : ℝ)) with hfar
  have hpt : ∀ x : Λ, w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2) * X x
      ≤ (r / β) ^ (2 * a) * (w x * X x) + (if x ∈ far then
          ∑ i : Fin 3, (lam * (w x * X x) + c * (w x * (((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2 * X x)) else 0) := by
    intro x
    have hwX : 0 ≤ w x * X x := mul_nonneg (hw x) (hX x)
    have hterm : ∀ i : Fin 3, 0 ≤ lam * (w x * X x) + c * (w x * (((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2 * X x) :=
      fun i => add_nonneg (mul_nonneg hlam.le hwX)
        (mul_nonneg hc0 (mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (hX x)))
    have hβa : (0 : ℝ) < (β ^ a) ^ 2 := pow_pos (pow_pos hβ _) 2
    by_cases hx : x ∈ far
    · rw [ite_eq_left hx]
      refine le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg (div_nonneg hr hβ.le) _) hwX) ?_
      have h1 := (monomial_bounds k (x.1 - y.1) (r := r)).2
      have h2 : (displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2
          ≤ ∑ i : Fin 3, ((((x.1 i - y.1 i : ℤ) : ℝ) / β) ^ 2) ^ a := by
        rw [div_le_iff₀ hβa, Finset.sum_mul]
        refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [← pow_mul β, mul_comm a 2, pow_mul β, ← mul_pow, div_pow,
          div_mul_cancel₀ _ (pow_ne_zero 2 hβ.ne')]
        rfl
      have h3 : ∀ i : Fin 3, ((((x.1 i - y.1 i : ℤ) : ℝ) / β) ^ 2) ^ a
          ≤ lam + c * ((((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2) := by
        intro i
        refine (pow_le_add_rpow_mul (sq_nonneg _) hlam ha haq).trans_eq ?_
        rw [← div_pow, ← pow_mul, ← pow_mul, mul_comm 2 q]
      calc w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2) * X x
          = ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2) * (w x * X x) := by ring
        _ ≤ (∑ i : Fin 3, (lam + c * ((((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2))) * (w x * X x) :=
            mul_le_mul_of_nonneg_right (h2.trans (Finset.sum_le_sum fun i _ => h3 i)) hwX
        _ = ∑ i : Fin 3, (lam * (w x * X x) + c * (w x * (((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2 * X x)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
    · rw [ite_eq_right hx, add_zero]
      have hsup : (supDist x.1 y.1 : ℝ) ≤ r := not_lt.mp fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hd : ∀ i : Fin 3, (|(x.1 - y.1) i| : ℝ) ≤ r := by
        intro i
        refine le_trans ?_ hsup
        have : (x.1 i - y.1 i).natAbs ≤ supDist x.1 y.1 :=
          Finset.le_sup (f := fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)
        have h2 : (((x.1 i - y.1 i).natAbs : ℕ) : ℝ) ≤ (supDist x.1 y.1 : ℝ) := Nat.cast_le.mpr this
        rwa [Nat.cast_natAbs, Int.cast_abs] at h2
      have h1 := (monomial_bounds k (x.1 - y.1) (r := r)).1 hd
      have h2 : (displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2 ≤ (r / β) ^ (2 * a) := by
        rw [mul_comm 2 a, pow_mul, div_pow, div_pow]
        exact div_le_div_of_nonneg_right h1 hβa.le
      calc w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2) * X x
          = ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2) * (w x * X x) := by ring
        _ ≤ (r / β) ^ (2 * a) * (w x * X x) := mul_le_mul_of_nonneg_right h2 hwX
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  refine add_le_add (mul_le_mul_of_nonneg_left hN (pow_nonneg (div_nonneg hr hβ.le) _)) ?_
  rw [Finset.sum_comm]
  have h3 : ∀ i : Fin 3, ∑ x ∈ far, (lam * (w x * X x)
      + c * (w x * (((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2 * X x)) ≤ lam * F + c * B := by
    intro i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left hF hlam.le) (mul_le_mul_of_nonneg_left ?_ hc0)
    refine le_trans ?_ (hB i)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (hX x)
  refine (Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-! ### The column tests summed over an orbital basis -/

open QD.Lib.M8TailShared (sum_testU_single)

/-- A bound `∑ₓ wₓ pₓ ≤ c U(ψ)` at every vector of an orbital basis bounds the column mass by `c Im g_{s₀,y}`. -/
lemma colMass_le_of_columns (hM : 0 < M) (w : Λ → ℝ) (A G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) {c m : ℝ}
    (hm : (siteTrace G₀ y).im = m)
    (h : ∀ b : Fin M, ∑ x, w x * M3.columnWeight A y (Pi.single b 1) x ≤ c * M4.testU G₀ y (Pi.single b 1)) :
    colMass w A y ≤ c * m := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have e : colMass w A y = (M : ℝ)⁻¹ * ∑ b : Fin M, ∑ x, w x * M3.columnWeight A y (Pi.single b 1) x := by
    unfold colMass
    simp only [re_twoRes_self, QD.Lib.columnWeight_single]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, ← Finset.mul_sum, mul_left_comm]
  rw [e, inv_mul_le_iff₀ hMr]
  refine (Finset.sum_le_sum fun b _ => h b).trans_eq ?_
  rw [← Finset.mul_sum, sum_testU_single hM, hm]
  ring

end QD.M8O11Claim
