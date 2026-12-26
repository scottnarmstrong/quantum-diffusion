module

public import QD.Lib.Eigenbasis

/-!
# Lemma 6.12: the estimates on an abstract family of cells

The sites are partitioned into cells by `κ`, each cell `q` has a set `nb q` of at most `27`
neighbouring cells, and `Z` only couples neighbouring cells. The enlargement of a cell is the union of its neighbours, `dev q f`
is the square deviation of `f` from its mean on the enlargement.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M2Range

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] (κ : σ → ι) (nb : ι → Finset ι)

/-- The sites of the cell `q`. -/
@[expose] def cell (q : ι) : Finset σ := {x | κ x = q}

/-- The sites of the enlargement of the cell `q`. -/
@[expose] def plus (q : ι) : Finset σ := {x | κ x ∈ nb q}

/-- The mean of `f` over a set of sites. -/
@[expose] noncomputable def mean (S : Finset σ) (f : σ → ℂ) : ℂ := (∑ x ∈ S, f x) / S.card

/-- The square deviation of `f` from its mean on the enlargement of `q`. -/
@[expose] noncomputable def dev (q : ι) (f : σ → ℂ) : ℝ := ∑ x ∈ plus κ nb q, ‖f x - mean (plus κ nb q) f‖ ^ 2

/-- The function of the box means of `f`. -/
@[expose] noncomputable def coarse (f : σ → ℂ) (x : σ) : ℂ := mean (cell κ (κ x)) f

/-- The geometric properties of the partition used by the estimates. -/
structure CellData : Prop where
  symm : ∀ q q', q' ∈ nb q → q ∈ nb q'
  self : ∀ q, q ∈ nb q
  card_le : ∀ q, (nb q).card ≤ 27
  nonempty : ∀ q, (cell κ q).Nonempty
  volume : ∀ q, ∀ q' ∈ nb q, (plus κ nb q).card ≤ 64 * (cell κ q').card

omit [Fintype ι] in
lemma mem_cell {q : ι} {x : σ} : x ∈ cell κ q ↔ κ x = q := by simp [cell]

omit [Fintype ι] in
lemma mem_plus {q : ι} {x : σ} : x ∈ plus κ nb q ↔ κ x ∈ nb q := by simp [plus]

omit [Fintype ι] in
lemma dev_nonneg (q : ι) (f : σ → ℂ) : 0 ≤ dev κ nb q f := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_cells {M : Type*} [AddCommMonoid M] (F : σ → M) : ∑ q, ∑ x ∈ cell κ q, F x = ∑ x, F x :=
  Finset.sum_fiberwise _ _ _

omit [Fintype σ] in
/-- The square deviation from `a` splits into the deviation from the mean and the deviation of the mean. -/
lemma sum_norm_sq_sub {S : Finset σ} (hS : S.Nonempty) (f : σ → ℂ) (a : ℂ) :
    ∑ x ∈ S, ‖f x - a‖ ^ 2 = ∑ x ∈ S, ‖f x - mean S f‖ ^ 2 + S.card * ‖mean S f - a‖ ^ 2 := by
  set m := mean S f with hm
  have hcard : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have h0 : ∑ x ∈ S, (f x - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm, mean, mul_div_cancel₀ _ hcard, sub_self]
  have hexp : ∀ x, ‖f x - a‖ ^ 2 =
      ‖f x - m‖ ^ 2 + 2 * ((f x - m) * conj (m - a)).re + ‖m - a‖ ^ 2 := by
    intro x
    rw [← sub_add_sub_cancel (f x) m a]
    simp only [Complex.sq_norm, Complex.normSq_add]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, h0]
  simp

variable {κ nb}

omit [Fintype ι] in
lemma card_mul_le_dev (h : CellData κ nb) {q q' : ι} (hq : q' ∈ nb q) (f : σ → ℂ) :
    (cell κ q').card * ‖mean (cell κ q') f - mean (plus κ nb q) f‖ ^ 2 ≤ dev κ nb q f := by
  have hsub : cell κ q' ⊆ plus κ nb q := fun x hx => by
    rw [mem_plus, (mem_cell κ).1 hx]
    exact hq
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  rw [sum_norm_sq_sub (h.nonempty q') f]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype ι] in
/-- The means on neighbouring cells are close. -/
lemma card_mul_mean_sub_le (h : CellData κ nb) {q q' : ι} (hq : q' ∈ nb q) (f : σ → ℂ) :
    (cell κ q').card * ‖mean (cell κ q') f - mean (cell κ q) f‖ ^ 2 ≤ 130 * dev κ nb q f := by
  set μ := mean (plus κ nb q) f with hμ
  set a := mean (cell κ q') f
  set b := mean (cell κ q) f
  have h1 : (cell κ q').card * ‖a - μ‖ ^ 2 ≤ dev κ nb q f := card_mul_le_dev h hq f
  have h2 : (cell κ q).card * ‖b - μ‖ ^ 2 ≤ dev κ nb q f := card_mul_le_dev h (h.self q) f
  have h3 : ((cell κ q').card : ℝ) ≤ 64 * (cell κ q).card := by
    have hsub : cell κ q' ⊆ plus κ nb q := fun x hx => by
      rw [mem_plus, (mem_cell κ).1 hx]
      exact hq
    exact_mod_cast (Finset.card_le_card hsub).trans (h.volume q q (h.self q))
  have h4 : ‖a - b‖ ^ 2 ≤ 2 * ‖a - μ‖ ^ 2 + 2 * ‖b - μ‖ ^ 2 := by
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a μ b) 2
    rw [norm_sub_rev μ b] at h5
    nlinarith [sq_nonneg (‖a - μ‖ - ‖b - μ‖)]
  have h6 : (cell κ q').card * ‖b - μ‖ ^ 2 ≤ 64 * dev κ nb q f := by
    refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans ?_
  linear_combination 2 * h1 + 2 * h6

/-- The fluctuations about the box means are bounded by the deviations on the enlargements. -/
lemma sum_fluct_le (h : CellData κ nb) (f : σ → ℂ) :
    ∑ q, ∑ x ∈ cell κ q, ‖f x - mean (cell κ q) f‖ ^ 2 ≤ ∑ q, dev κ nb q f := by
  refine Finset.sum_le_sum fun q _ => ?_
  have hsub : cell κ q ⊆ plus κ nb q := fun x hx => by
    rw [mem_plus, (mem_cell κ).1 hx]
    exact h.self q
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  rw [sum_norm_sq_sub (h.nonempty q) f (mean (plus κ nb q) f)]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

omit [Fintype ι] in
lemma dev_star (q : ι) (f : σ → ℂ) : dev κ nb q (star f) = dev κ nb q f := by
  have hm : ∀ S : Finset σ, mean S (star f) = conj (mean S f) := fun S => by
    simp [mean, map_div₀, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hm, Pi.star_apply, Complex.star_def, ← map_sub, Complex.norm_conj]

omit [Fintype ι] in
lemma coarse_star (f : σ → ℂ) : coarse κ (star f) = star (coarse κ f) := by
  funext x
  simp [coarse, mean]

omit [Fintype σ] [DecidableEq ι] in
/-- Cauchy-Schwarz for a sum of terms bounded by `C √a_q √b_q`. -/
lemma sum_le_mul_sqrt {F a b : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ q, 0 ≤ a q) (hb : ∀ q, 0 ≤ b q)
    (h : ∀ q, F q ≤ C * (√(a q) * √(b q))) : ∑ q, F q ≤ C * √(∑ q, a q) * √(∑ q, b q) := by
  refine (Finset.sum_le_sum fun q _ => h q).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ ha hb) hC

section Matrix

variable [DecidableEq σ] {Z : Matrix σ σ ℂ}

lemma norm_pairing_le (Z : Matrix σ σ ℂ) (u v : σ → ℂ) :
    ‖star u ⬝ᵥ (Z *ᵥ v)‖ ≤ ‖Z‖ * √(∑ x, ‖u x‖ ^ 2) * √(∑ x, ‖v x‖ ^ 2) := by
  have h : ∀ w : σ → ℂ, QD.Lib.nv w = √(∑ x, ‖w x‖ ^ 2) := fun w => EuclideanSpace.norm_eq _
  rw [← h, ← h]
  exact QD.Lib.dot_le Z u v

lemma sum_norm_sq_ite (S : Finset σ) (u : σ → ℂ) :
    ∑ x, ‖if x ∈ S then u x else 0‖ ^ 2 = ∑ x ∈ S, ‖u x‖ ^ 2 := by
  have h : ∀ x, ‖if x ∈ S then u x else 0‖ ^ 2 = if x ∈ S then ‖u x‖ ^ 2 else 0 := fun x => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_mem, Finset.univ_inter]

/-- The first bound of the lemma: `Z 𝟙_Q g` lives on the enlargement and has zero sum. -/
lemma norm_pairing_le_dev (hcol : ∀ y, ∑ x, Z x y = 0) (hZ : ∀ x y, Z x y ≠ 0 → κ y ∈ nb (κ x))
    (h : CellData κ nb) (f g : σ → ℂ) :
    ‖star f ⬝ᵥ (Z *ᵥ g)‖ ≤ ‖Z‖ * √(∑ q, dev κ nb q f) * √(∑ x, ‖g x‖ ^ 2) := by
  set G : ι → σ → ℂ := fun q x => if x ∈ cell κ q then g x else 0 with hG
  have hg : g = ∑ q, G q := by
    funext x
    simp [hG, mem_cell, Finset.sum_apply]
  have hone : ∀ q, ‖star f ⬝ᵥ (Z *ᵥ G q)‖ ≤ ‖Z‖ * (√(dev κ nb q f) * √(∑ x ∈ cell κ q, ‖g x‖ ^ 2)) := by
    intro q
    set a := mean (plus κ nb q) f with ha
    set F : σ → ℂ := fun x => if x ∈ plus κ nb q then f x - a else 0 with hF
    have hout : ∀ x ∉ plus κ nb q, (Z *ᵥ G q) x = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun y _ => ?_
      change Z x y * G q y = 0
      by_cases hy : κ y = q
      · have hz : Z x y = 0 := by
          by_contra hne
          exact hx ((mem_plus κ nb).2 (h.symm _ _ (hy ▸ hZ x y hne)))
        rw [hz, zero_mul]
      · simp [hG, mem_cell, hy]
    have hsum : ∑ x, (Z *ᵥ G q) x = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
    have hrec : star f ⬝ᵥ (Z *ᵥ G q) = star F ⬝ᵥ (Z *ᵥ G q) := by
      have e : ∀ x, star F x * (Z *ᵥ G q) x = star f x * (Z *ᵥ G q) x - star a * (Z *ᵥ G q) x := by
        intro x
        by_cases hx : x ∈ plus κ nb q
        · simp only [hF, Pi.star_apply, ite_eq_left hx, star_sub]
          ring
        · rw [hout x hx]
          ring
      simp only [dotProduct]
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    rw [hrec]
    refine (norm_pairing_le Z F (G q)).trans_eq ?_
    rw [hF, sum_norm_sq_ite, hG, sum_norm_sq_ite, mul_assoc]
    rfl
  have hsplit : star f ⬝ᵥ (Z *ᵥ g) = ∑ q, star f ⬝ᵥ (Z *ᵥ G q) := by
    conv_lhs => rw [hg]
    rw [Matrix.mulVec_sum, dotProduct_sum]
  rw [hsplit, ← sum_cells κ fun x => ‖g x‖ ^ 2]
  refine (norm_sum_le _ _).trans (sum_le_mul_sqrt (norm_nonneg _) (fun q => dev_nonneg κ nb q f)
    (fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _) hone)

/-- The term with a fluctuation on the left and the box means on the right. -/
lemma norm_fluct_coarse_le (hrow : ∀ x, ∑ y, Z x y = 0) (hZ : ∀ x y, Z x y ≠ 0 → κ y ∈ nb (κ x))
    (h : CellData κ nb) (f w : σ → ℂ) :
    ‖star (f - coarse κ f) ⬝ᵥ (Z *ᵥ coarse κ w)‖ ≤
      60 * ‖Z‖ * √(∑ q, dev κ nb q f) * √(∑ q, dev κ nb q w) := by
  set U : ι → σ → ℂ := fun q x => if x ∈ cell κ q then f x - mean (cell κ q) f else 0 with hU
  set H : ι → σ → ℂ := fun q y =>
    if y ∈ plus κ nb q then mean (cell κ (κ y)) w - mean (cell κ q) w else 0 with hH
  have hu : f - coarse κ f = ∑ q, U q := by
    funext x
    simp [hU, mem_cell, Finset.sum_apply, coarse]
  have hone : ∀ q, star (U q) ⬝ᵥ (Z *ᵥ coarse κ w) = star (U q) ⬝ᵥ (Z *ᵥ H q) := by
    intro q
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ cell κ q
    · congr 1
      set b := mean (cell κ q) w with hb
      have e : ∀ y, Z x y * H q y = Z x y * coarse κ w y - Z x y * b := by
        intro y
        by_cases hy : y ∈ plus κ nb q
        · simp only [hH, ite_eq_left hy, coarse, ← hb]
          ring
        · have hz : Z x y = 0 := by
            by_contra hne
            exact hy ((mem_plus κ nb).2 ((mem_cell κ).1 hx ▸ hZ x y hne))
          simp [hz]
      change ∑ y, Z x y * coarse κ w y = ∑ y, Z x y * H q y
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, zero_mul, sub_zero]
    · simp [hU, hx]
  have hHsq : ∀ q, ∑ y, ‖H q y‖ ^ 2 ≤ 3600 * dev κ nb q w := by
    intro q
    have e : ∑ y, ‖H q y‖ ^ 2 =
        ∑ q' ∈ nb q, (cell κ q').card * ‖mean (cell κ q') w - mean (cell κ q) w‖ ^ 2 := by
      rw [hH, sum_norm_sq_ite, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := nb q)
        fun y hy => (mem_plus κ nb).1 hy]
      refine Finset.sum_congr rfl fun q' hq' => ?_
      have hfib : ({y ∈ plus κ nb q | κ y = q'} : Finset σ) = cell κ q' := by
        ext y
        simp only [Finset.mem_filter, mem_plus, mem_cell, and_iff_right_iff_imp]
        exact fun hy => hy ▸ hq'
      rw [hfib, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun y hy => by rw [(mem_cell κ).1 hy]
    have h27 : ((nb q).card : ℝ) ≤ 27 := by exact_mod_cast h.card_le q
    have hd := dev_nonneg κ nb q w
    rw [e]
    refine (Finset.sum_le_card_nsmul _ _ _ fun q' hq' => card_mul_mean_sub_le h hq' w).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h27 (mul_nonneg (by norm_num) hd)).trans ?_
    linear_combination 90 * hd
  have hpair : ∀ q, ‖star (U q) ⬝ᵥ (Z *ᵥ H q)‖ ≤ (60 * ‖Z‖) *
      (√(∑ x ∈ cell κ q, ‖f x - mean (cell κ q) f‖ ^ 2) * √(dev κ nb q w)) := by
    intro q
    refine (norm_pairing_le Z (U q) (H q)).trans ?_
    have h60 : √(∑ y, ‖H q y‖ ^ 2) ≤ 60 * √(dev κ nb q w) := by
      refine (Real.sqrt_le_sqrt (hHsq q)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hU, sum_norm_sq_ite]
    refine (mul_le_mul_of_nonneg_left h60 (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  rw [hu, star_sum, sum_dotProduct, Finset.sum_congr rfl fun q _ => hone q]
  refine (norm_sum_le _ _).trans ((sum_le_mul_sqrt (mul_nonneg (by norm_num) (norm_nonneg _))
    (fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun q => dev_nonneg κ nb q w) hpair).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_fluct_le h f))
    (mul_nonneg (by norm_num) (norm_nonneg _))) (Real.sqrt_nonneg _)

omit [DecidableEq σ] in
/-- The symmetrization identity for a matrix with zero row and column sums. -/
lemma sum_sum_mul_diff (hsym : ∀ x y, Z y x = Z x y) (hrow : ∀ x, ∑ y, Z x y = 0) (u v : σ → ℂ) :
    ∑ x, ∑ y, Z x y * (conj (u x - u y) * (v x - v y)) = -2 * (star u ⬝ᵥ (Z *ᵥ v)) := by
  have hcol : ∀ y, ∑ x, Z x y = 0 := fun y => by
    simp_rw [hsym y]
    exact hrow y
  have e : ∀ x y, Z x y * (conj (u x - u y) * (v x - v y)) =
      Z x y * (conj (u x) * v x) + Z x y * (conj (u y) * v y)
        - Z x y * (conj (u x) * v y) - Z x y * (conj (u y) * v x) := by
    intro x y
    rw [map_sub]
    ring
  have h1 : ∑ x, ∑ y, Z x y * (conj (u x) * v x) = 0 := by
    simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have h2 : ∑ x, ∑ y, Z x y * (conj (u y) * v y) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  have h3 : ∑ x, ∑ y, Z x y * (conj (u x) * v y) = star u ⬝ᵥ (Z *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∑ x, ∑ y, Z x y * (conj (u y) * v x) = star u ⬝ᵥ (Z *ᵥ v) := by
    rw [← h3, Finset.sum_comm]
    simp_rw [hsym]
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

omit [Fintype ι] in
/-- The entry `𝟙_Q^t Z 𝟙_Q'` of the matrix of cells. -/
lemma norm_cellEntry_le (Z : Matrix σ σ ℂ) (q q' : ι) :
    ‖∑ x ∈ cell κ q, ∑ y ∈ cell κ q', Z x y‖ ≤ ‖Z‖ * √(cell κ q).card * √(cell κ q').card := by
  set I : ι → σ → ℂ := fun p x => if x ∈ cell κ p then 1 else 0 with hI
  have e : ∑ x ∈ cell κ q, ∑ y ∈ cell κ q', Z x y = star (I q) ⬝ᵥ (Z *ᵥ I q') := by
    have h1 : ∀ x, (Z *ᵥ I q') x = ∑ y ∈ cell κ q', Z x y := fun x => by
      simp [Matrix.mulVec, dotProduct, hI, mul_ite, Finset.sum_ite_mem]
    have h2 : ∀ x, star (I q) x * (Z *ᵥ I q') x = if x ∈ cell κ q then (Z *ᵥ I q') x else 0 := fun x => by
      by_cases hx : x ∈ cell κ q <;> simp [hI, hx]
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun x _ => (h1 x).symm
  have hc : ∀ p, ∑ x, ‖I p x‖ ^ 2 = (cell κ p).card := fun p => by
    rw [hI, sum_norm_sq_ite]
    simp
  rw [e, ← hc q, ← hc q']
  exact norm_pairing_le Z (I q) (I q')

omit [Fintype ι] in
/-- One term of the matrix of cells with the two differences of means. -/
lemma norm_cellTerm_le (hZ : ∀ x y, Z x y ≠ 0 → κ y ∈ nb (κ x)) (h : CellData κ nb) (f w : σ → ℂ) (q q' : ι) :
    ‖∑ x ∈ cell κ q, ∑ y ∈ cell κ q', Z x y * (conj (coarse κ f x - coarse κ f y) *
        (coarse κ w x - coarse κ w y))‖ ≤
      if q' ∈ nb q then 1040 * ‖Z‖ * (√(dev κ nb q f) * √(dev κ nb q w)) else 0 := by
  set df := mean (cell κ q) f - mean (cell κ q') f with hdf
  set dw := mean (cell κ q) w - mean (cell κ q') w with hdw
  have e : ∑ x ∈ cell κ q, ∑ y ∈ cell κ q', Z x y * (conj (coarse κ f x - coarse κ f y) *
      (coarse κ w x - coarse κ w y)) = (∑ x ∈ cell κ q, ∑ y ∈ cell κ q', Z x y) * (conj df * dw) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [coarse, (mem_cell κ).1 hx, (mem_cell κ).1 hy, ← hdf, ← hdw]
  rw [e, norm_mul, norm_mul, Complex.norm_conj]
  split_ifs with hq
  · have h1 : √(cell κ q').card * ‖df‖ ≤ √(130 * dev κ nb q f) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hdf, norm_sub_rev]
      exact card_mul_mean_sub_le h hq f
    have h2 : √(cell κ q).card * ‖dw‖ ≤ √(64 * (130 * dev κ nb q w)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hdw, norm_sub_rev]
      have hsub : cell κ q ⊆ plus κ nb q := fun x hx => by
        rw [mem_plus, (mem_cell κ).1 hx]
        exact h.self q
      have hc : ((cell κ q).card : ℝ) ≤ 64 * (cell κ q').card := by
        exact_mod_cast (Finset.card_le_card hsub).trans (h.volume q q' hq)
      refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (card_mul_mean_sub_le h hq w) (by norm_num)
    have h3 : √(64 * (130 * dev κ nb q w)) = 8 * √(130 * dev κ nb q w) := by
      rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : √(130 * dev κ nb q f) * √(130 * dev κ nb q w) =
        130 * (√(dev κ nb q f) * √(dev κ nb q w)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), mul_mul_mul_comm,
        Real.mul_self_sqrt (by norm_num)]
    refine (mul_le_mul_of_nonneg_right (norm_cellEntry_le Z q q')
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    calc ‖Z‖ * √(cell κ q).card * √(cell κ q').card * (‖df‖ * ‖dw‖)
        = ‖Z‖ * ((√(cell κ q').card * ‖df‖) * (√(cell κ q).card * ‖dw‖)) := by ring
      _ ≤ ‖Z‖ * (√(130 * dev κ nb q f) * (8 * √(130 * dev κ nb q w))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 (h3 ▸ h2) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
            (Real.sqrt_nonneg _)) (norm_nonneg _)
      _ = 1040 * ‖Z‖ * (√(dev κ nb q f) * √(dev κ nb q w)) := by
          linear_combination (8 * ‖Z‖) * h4
  · have h0 : ∑ x ∈ cell κ q, ∑ y ∈ cell κ q', Z x y = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      by_contra hne
      have h1 := hZ x y hne
      rw [(mem_cell κ).1 hx, (mem_cell κ).1 hy] at h1
      exact hq h1
    rw [h0, norm_zero, zero_mul]

/-- The term with the box means on both sides. -/
lemma norm_coarse_coarse_le (hsym : ∀ x y, Z y x = Z x y) (hrow : ∀ x, ∑ y, Z x y = 0)
    (hZ : ∀ x y, Z x y ≠ 0 → κ y ∈ nb (κ x)) (h : CellData κ nb) (f w : σ → ℂ) :
    ‖star (coarse κ f) ⬝ᵥ (Z *ᵥ coarse κ w)‖ ≤
      14040 * ‖Z‖ * √(∑ q, dev κ nb q f) * √(∑ q, dev κ nb q w) := by
  set F : σ → σ → ℂ := fun x y => Z x y * (conj (coarse κ f x - coarse κ f y) *
    (coarse κ w x - coarse κ w y)) with hF
  have hsplit : ∑ x, ∑ y, F x y = ∑ q, ∑ q', ∑ x ∈ cell κ q, ∑ y ∈ cell κ q', F x y := by
    rw [← sum_cells κ fun x => ∑ y, F x y]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_congr rfl fun x _ => (sum_cells κ (F x)).symm, Finset.sum_comm]
  have hq : ∀ q, ‖∑ q', ∑ x ∈ cell κ q, ∑ y ∈ cell κ q', F x y‖ ≤
      (28080 * ‖Z‖) * (√(dev κ nb q f) * √(dev κ nb q w)) := by
    intro q
    have h27 : ((nb q).card : ℝ) ≤ 27 := by exact_mod_cast h.card_le q
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q' _ => norm_cellTerm_le hZ h f w q q').trans ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have h0 : 0 ≤ ‖Z‖ * (√(dev κ nb q f) * √(dev κ nb q w)) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_right h27 (by rw [mul_assoc]; exact mul_nonneg (by norm_num) h0)).trans_eq ?_
    ring
  have htot : ‖∑ x, ∑ y, F x y‖ ≤ 28080 * ‖Z‖ * √(∑ q, dev κ nb q f) * √(∑ q, dev κ nb q w) := by
    rw [hsplit]
    exact (norm_sum_le _ _).trans (sum_le_mul_sqrt (mul_nonneg (by norm_num) (norm_nonneg _))
      (fun q => dev_nonneg κ nb q f) (fun q => dev_nonneg κ nb q w) hq)
  rw [hF, sum_sum_mul_diff hsym hrow, norm_mul, norm_neg, Complex.norm_two] at htot
  linear_combination (1 / 2 : ℝ) * htot

/-- The second bound of the lemma, for a symmetric matrix. -/
lemma norm_pairing_le_dev_symm (hsym : ∀ x y, Z y x = Z x y) (hrow : ∀ x, ∑ y, Z x y = 0)
    (hZ : ∀ x y, Z x y ≠ 0 → κ y ∈ nb (κ x)) (h : CellData κ nb) (f w : σ → ℂ) :
    ‖star f ⬝ᵥ (Z *ᵥ w)‖ ≤ 15000 * ‖Z‖ * √(∑ q, dev κ nb q f) * √(∑ q, dev κ nb q w) := by
  set A := √(∑ q, dev κ nb q f) with hA
  set B := √(∑ q, dev κ nb q w) with hB
  have hfl : ∀ u : σ → ℂ, √(∑ x, ‖(u - coarse κ u) x‖ ^ 2) ≤ √(∑ q, dev κ nb q u) := by
    intro u
    refine Real.sqrt_le_sqrt (le_of_eq_of_le ?_ (sum_fluct_le h u))
    rw [← sum_cells κ fun x => ‖(u - coarse κ u) x‖ ^ 2]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
    rw [Pi.sub_apply, coarse, (mem_cell κ).1 hx]
  have h1 : ‖star (f - coarse κ f) ⬝ᵥ (Z *ᵥ (w - coarse κ w))‖ ≤ ‖Z‖ * A * B :=
    (norm_pairing_le _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hfl f) (norm_nonneg _)) (hfl w)
      (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
  have h2 : ‖star (f - coarse κ f) ⬝ᵥ (Z *ᵥ coarse κ w)‖ ≤ 60 * ‖Z‖ * A * B :=
    norm_fluct_coarse_le hrow hZ h f w
  have h3 : ‖star (coarse κ f) ⬝ᵥ (Z *ᵥ (w - coarse κ w))‖ ≤ 60 * ‖Z‖ * B * A := by
    have ht : Zᵀ = Z := by
      ext x y
      exact hsym x y
    have e : star (coarse κ f) ⬝ᵥ (Z *ᵥ (w - coarse κ w)) =
        star (star w - coarse κ (star w)) ⬝ᵥ (Z *ᵥ coarse κ (star f)) := by
      rw [coarse_star, coarse_star, ← star_sub, star_star, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ht, dotProduct_comm]
    have h := norm_fluct_coarse_le hrow hZ h (star w) (star f)
    simp only [dev_star] at h
    rw [e]
    exact h
  have h4 : ‖star (coarse κ f) ⬝ᵥ (Z *ᵥ coarse κ w)‖ ≤ 14040 * ‖Z‖ * A * B :=
    norm_coarse_coarse_le hsym hrow hZ h f w
  have e : star f ⬝ᵥ (Z *ᵥ w) =
      star (f - coarse κ f) ⬝ᵥ (Z *ᵥ (w - coarse κ w)) + star (f - coarse κ f) ⬝ᵥ (Z *ᵥ coarse κ w)
        + star (coarse κ f) ⬝ᵥ (Z *ᵥ (w - coarse κ w)) + star (coarse κ f) ⬝ᵥ (Z *ᵥ coarse κ w) := by
    simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  have h0 : 0 ≤ ‖Z‖ * A * B :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 h2)) h3)) h4).trans ?_)
  linear_combination 839 * h0

end Matrix

end QD.M2Range
