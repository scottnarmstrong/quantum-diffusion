module

public import QD.Lib.SmoothNorms

/-!
# Library: boxes about a site of the cube: Poincaré's inequality and means over doubled boxes

proof of Lemma 14.11.
-/

public section

open scoped Matrix

namespace QD.Lib.Smooth

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}

lemma card_box_eq (lo hi : Fin 3 → ℤ) : ((box lo hi).card : ℝ) = ∏ i, (((hi i + 1 - lo i).toNat : ℕ) : ℝ) := by
  rw [box, Pi.card_Icc, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Int.card_Icc]

lemma mem_cube_iff {y : Fin 3 → ℤ} : y ∈ cube a n ↔ ∀ i, a i + 1 ≤ y i ∧ y i ≤ a i + n := by
  rw [cube, box, Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]

lemma mem_boxAbout_iff {x y : Fin 3 → ℤ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    y ∈ boxAbout Λ x ρ ↔ y ∈ Λ ∧ ∀ i, (x i - y i).natAbs ≤ ⌊ρ⌋₊ := by
  rw [boxAbout, Finset.mem_filter, ← Nat.le_floor_iff hρ, supDist, Finset.sup_le_iff]
  simp

lemma boxAbout_mono {x : Fin 3 → ℤ} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : boxAbout Λ x ρ ⊆ boxAbout Λ x ρ' := fun y hy => by
  rw [boxAbout, Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.trans h⟩

lemma boxAbout_subset (x : Fin 3 → ℤ) (ρ : ℝ) : boxAbout Λ x ρ ⊆ Λ := Finset.filter_subset _ _

lemma boxAbout_eq_box (hΛ : Λ = cube a n) (x : Fin 3 → ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    boxAbout Λ x ρ = box (fun i => max (a i + 1) (x i - ⌊ρ⌋₊)) (fun i => min (a i + n) (x i + ⌊ρ⌋₊)) := by
  ext y
  rw [mem_boxAbout_iff hρ, hΛ, mem_cube_iff, box, Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and,
    ← forall_and]
  refine forall_congr' fun i => ?_
  simp only [max_le_iff, le_min_iff]
  omega

/-- The sides of a box about a site of the cube. -/
lemma side_bounds {x : Fin 3 → ℤ} (hx : x ∈ cube a n) {ρ : ℝ} (hρ : 1 ≤ ρ) (i : Fin 3) :
    (((min (a i + n) (x i + ⌊ρ⌋₊) + 1 - max (a i + 1) (x i - ⌊ρ⌋₊)).toNat : ℕ) : ℝ) ≤ 3 * ρ ∧
      (ρ ≤ n → ρ ≤ (((min (a i + n) (x i + ⌊ρ⌋₊) + 1 - max (a i + 1) (x i - ⌊ρ⌋₊)).toNat : ℕ) : ℝ)) := by
  have hx' := mem_cube_iff.1 hx i
  have h1 : (⌊ρ⌋₊ : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have h2 : ρ < ⌊ρ⌋₊ + 1 := Nat.lt_floor_add_one ρ
  set L := (min (a i + n) (x i + ⌊ρ⌋₊) + 1 - max (a i + 1) (x i - ⌊ρ⌋₊)).toNat with hL
  constructor
  · have h3 : L ≤ 2 * ⌊ρ⌋₊ + 1 := by omega
    have h4 : (L : ℝ) ≤ 2 * ⌊ρ⌋₊ + 1 := by exact_mod_cast h3
    linarith
  · intro hn
    have h3 : min (⌊ρ⌋₊ + 1) n ≤ L := by omega
    rcases le_total (⌊ρ⌋₊ + 1) n with h | h
    · rw [min_eq_left h] at h3
      have h4 : (⌊ρ⌋₊ : ℝ) + 1 ≤ L := by exact_mod_cast h3
      linarith
    · rw [min_eq_right h] at h3
      exact hn.trans (by exact_mod_cast h3)

lemma boxAbout_poincare (hΛ : Λ = cube a n) (x : Λ) {ρ : ℝ} (hρ : 1 ≤ ρ) (u : Λ → ℂ) :
    nrm (boxAbout Λ x.1 ρ) (u - fun _ => av (boxAbout Λ x.1 ρ) u) ≤
      6 * ρ * √(gradNormSqOn (boxAbout Λ x.1 ρ) u) := by
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  have e := boxAbout_eq_box hΛ x.1 (zero_le_one.trans hρ)
  have hsub := boxAbout_subset (Λ := Λ) x.1 ρ
  rw [e] at hsub ⊢
  refine (nrm_sub_av_le hsub u (N := 3 * ρ) (by linarith) fun i => (side_bounds hx hρ i).1).trans_eq ?_
  ring

lemma card_boxAbout_ge (hΛ : Λ = cube a n) (x : Λ) {ρ : ℝ} (hρ : 1 ≤ ρ) (hn : ρ ≤ n) :
    ρ ^ 3 ≤ (boxAbout Λ x.1 ρ).card := by
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  rw [boxAbout_eq_box hΛ x.1 (zero_le_one.trans hρ), card_box_eq]
  refine le_of_eq_of_le (by simp) (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 3 => ρ)
    (fun _ _ => by linarith) fun i _ => (side_bounds hx hρ i).2 hn)

lemma card_boxAbout_le (hΛ : Λ = cube a n) (x : Λ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ((boxAbout Λ x.1 ρ).card : ℝ) ≤ (3 * ρ) ^ 3 := by
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  rw [boxAbout_eq_box hΛ x.1 (zero_le_one.trans hρ), card_box_eq]
  refine le_of_le_of_eq (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin 3 => 3 * ρ)
    (fun _ _ => Nat.cast_nonneg _) fun i _ => (side_bounds hx hρ i).1) (by simp)

lemma boxAbout_eq_self (hΛ : Λ = cube a n) (x : Λ) {ρ : ℝ} (hρ : (n : ℝ) ≤ ρ) : boxAbout Λ x.1 ρ = Λ := by
  refine Finset.filter_true_of_mem fun y hy => ?_
  refine le_trans ?_ hρ
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  have hy' : y ∈ cube a n := hΛ ▸ hy
  have : supDist x.1 y ≤ n := by
    refine Finset.sup_le fun i _ => ?_
    have h1 := mem_cube_iff.1 hx i
    have h2 := mem_cube_iff.1 hy' i
    omega
  exact_mod_cast this

/-- The means over the box of radius `r` about a site and over the whole cube differ by at most `C G / √r`. -/
lemma norm_av_sub_av_le (hΛ : Λ = cube a n) (x : Λ) {r G : ℝ} (hr : 1 ≤ r) (hG : 0 ≤ G) (u : Λ → ℂ)
    (hgrad : gradNormSqOn Λ u ≤ G ^ 2) : ‖av (boxAbout Λ x.1 r) u - av Λ u‖ ≤ 72 * G / √r := by
  have hr0 : 0 < r := by linarith
  have hex : ∃ K : ℕ, (n : ℝ) ≤ r * 2 ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (n : ℝ) (one_lt_two (α := ℝ))
    exact ⟨K, hK.le.trans (le_mul_of_one_le_left (by positivity) hr)⟩
  classical
  set K := Nat.find hex with hK
  set m : ℕ → ℂ := fun k => av (boxAbout Λ x.1 (r * 2 ^ k)) u with hm
  have hρ : ∀ k : ℕ, 1 ≤ r * 2 ^ k := fun k => by
    exact one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ one_le_two)
  have hP : ∀ k : ℕ, nrm (boxAbout Λ x.1 (r * 2 ^ k)) (u - fun _ => m k) ≤ 6 * (r * 2 ^ k) * G := by
    intro k
    refine (boxAbout_poincare hΛ x (hρ k) u).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.sqrt_le_iff.2 ⟨hG, ?_⟩
    exact (gradNormSqOn_mono (boxAbout_subset _ _) u).trans hgrad
  have hstep : ∀ k < K, dist (m k) (m (k + 1)) ≤ 18 * G / √r * (3 / 4) ^ k := by
    intro k hk
    have hlt : r * 2 ^ k < n := not_le.1 (Nat.find_min hex hk)
    set ρ := r * 2 ^ k with hρk
    have hρ1 : 1 ≤ ρ := hρ k
    have hρ0 : 0 < ρ := by linarith
    have e2 : r * 2 ^ (k + 1) = 2 * ρ := by
      rw [hρk, pow_succ]
      ring
    have hsub : boxAbout Λ x.1 ρ ⊆ boxAbout Λ x.1 (r * 2 ^ (k + 1)) := boxAbout_mono (by linarith)
    have h1 : √(boxAbout Λ x.1 ρ).card * ‖m k - m (k + 1)‖ ≤ 18 * ρ * G := by
      rw [← nrm_const (boxAbout_subset (Λ := Λ) x.1 ρ)]
      have e : (fun _ : Λ => m k - m (k + 1)) = (u - fun _ => m (k + 1)) - (u - fun _ => m k) := by
        funext y
        simp
      rw [e]
      refine (nrm_sub_le _ _ _).trans ?_
      have h2 := (nrm_mono hsub _).trans (hP (k + 1))
      rw [e2] at h2
      linarith [hP k]
    have h2 : ρ * √ρ ≤ √(boxAbout Λ x.1 ρ).card := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt (card_boxAbout_ge hΛ x hρ1 hlt.le))
      rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le]
    have h3 : √r * (4 / 3) ^ k ≤ √ρ := by
      rw [hρk, Real.sqrt_mul hr0.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h4 : √ρ * ‖m k - m (k + 1)‖ ≤ 18 * G := by
      refine le_of_mul_le_mul_left ?_ hρ0
      calc ρ * (√ρ * ‖m k - m (k + 1)‖) = ρ * √ρ * ‖m k - m (k + 1)‖ := by ring
        _ ≤ √(boxAbout Λ x.1 ρ).card * ‖m k - m (k + 1)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ 18 * ρ * G := h1
        _ = ρ * (18 * G) := by ring
    have h5 := (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h4
    rw [dist_eq_norm]
    have e : 18 * G / √r * (3 / 4) ^ k = 18 * G / (√r * (4 / 3) ^ k) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, inv_pow]
      field_simp
    rw [e, le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hr0) (by positivity)), mul_comm]
    exact h5
  have hK' : m K = av Λ u := by
    simp only [hm]
    rw [boxAbout_eq_self hΛ x (Nat.find_spec hex)]
  have h0 : m 0 = av (boxAbout Λ x.1 r) u := by simp [hm]
  rw [← h0, ← hK', ← dist_eq_norm]
  refine (dist_le_range_sum_dist m K).trans ?_
  refine (Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk)).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ k ∈ Finset.range K, (3 / 4 : ℝ) ^ k ≤ 4 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (3 / 4) ^ K := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  refine (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq ?_
  ring

end QD.Lib.Smooth
