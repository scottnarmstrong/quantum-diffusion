module

public import QD.Lib.M9FullCore.Loc

/-!
# Lemma 14.20: the operator norm from tiles

Source: ("Tile at side comparable to `J^8` … The block Schur bound multiplies only vanishing errors by the
fixed number of neighbors"): if the rows of `A` are split into tiles `t` and the row block of the tile `t` only sees the columns
`C_t`, each column lying in at most `m` of the `C_t`, then `‖A‖ ≤ √m · max_t ‖P_t A Q_t‖`. For the cube the tiles are the classes
of `⌊(y - a)/L⌋` and `C_t` the sites within `r ≤ L` of the tile, so `m = 27`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {n κ : Type*} [Fintype n] [DecidableEq n] [DecidableEq κ]

/-- The operator norm from a bound on `∑ ‖(A v)ᵢ‖²`. -/
lemma norm_le_of_sum_sq (A : Matrix n n ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : n → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ B ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ B := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have e : ∀ i, (Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp i = (A *ᵥ v.ofLp) i := fun i => by
    rw [Matrix.ofLp_toEuclideanCLM]
  simp_rw [e]
  exact h v.ofLp

open Classical in
/-- **Localization of the operator norm to tiles.** -/
lemma norm_le_of_tiles (A : Matrix n n ℂ) (k : n → κ) (C : κ → Set n) {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ y w, A y w ≠ 0 → w ∈ C (k y))
    (hover : ∀ w (T : Finset κ), (∀ t ∈ T, w ∈ C t) → T.card ≤ m)
    (hloc : ∀ t, ‖Matrix.diagonal (Set.indicator {y | k y = t} 1) * A * Matrix.diagonal ((C t).indicator 1)‖ ≤ c) :
    ‖A‖ ≤ √m * c := by
  refine norm_le_of_sum_sq A (mul_nonneg (Real.sqrt_nonneg _) hc) fun v => ?_
  set P : κ → Matrix n n ℂ := fun t => Matrix.diagonal (Set.indicator {y | k y = t} 1) with hP
  set Q : κ → Matrix n n ℂ := fun t => Matrix.diagonal ((C t).indicator 1) with hQ
  -- the rows of the tile `t`
  have hrow : ∀ t y, k y = t → (A *ᵥ v) y = ((P t * A * Q t) *ᵥ v) y := by
    intro t y hy
    simp only [hP, hQ, Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Set.indicator_of_mem (show y ∈ {y | k y = t} from hy), Pi.one_apply, one_mul]
    by_cases hw : w ∈ C t
    · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
    · have : A y w = 0 := by
        by_contra h0
        exact hw (hy ▸ hsupp y w h0)
      rw [this, zero_mul, zero_mul, zero_mul]
  have hzero : ∀ t y, k y ≠ t → ((P t * A * Q t) *ᵥ v) y = 0 := by
    intro t y hy
    simp only [hP, Matrix.mulVec, dotProduct, Matrix.mul_assoc, Matrix.diagonal_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Set.indicator_of_notMem (show y ∉ {y | k y = t} from hy), zero_mul, zero_mul]
  have htile : ∀ t, ∑ y ∈ Finset.univ.filter (fun y => k y = t), ‖(A *ᵥ v) y‖ ^ 2 ≤
      c ^ 2 * ∑ w, ‖((C t).indicator 1 w : ℂ)‖ ^ 2 * ‖v w‖ ^ 2 := by
    intro t
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => k y = t), ‖(A *ᵥ v) y‖ ^ 2 =
        ∑ y, ‖(((P t * A) * Q t) *ᵥ v) y‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : k y = t
      · rw [ite_eq_left hy, hrow t y hy]
      · rw [ite_eq_right hy, hzero t y hy, norm_zero]
        norm_num
    have hQQ : Q t * Q t = Q t := by
      rw [hQ, Matrix.diagonal_mul_diagonal]
      congr 1
      funext w
      by_cases hw : w ∈ C t <;> simp [Set.indicator, hw]
    have e3 : ((P t * A) * Q t) = (P t * A * Q t) * Q t := by rw [Matrix.mul_assoc _ (Q t), hQQ]
    rw [h1, e3, ← Matrix.mulVec_mulVec]
    refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le _ _).trans ?_
    have h2 : ∑ j, ‖(Q t *ᵥ v) j‖ ^ 2 = ∑ w, ‖((C t).indicator 1 w : ℂ)‖ ^ 2 * ‖v w‖ ^ 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hQ, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hloc t) 2)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2
      = ∑ t ∈ Finset.univ.image k, ∑ y ∈ Finset.univ.filter (fun y => k y = t), ‖(A *ᵥ v) y‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_image_of_mem k (Finset.mem_univ y)) _).symm
    _ ≤ ∑ t ∈ Finset.univ.image k, c ^ 2 * ∑ w, ‖((C t).indicator 1 w : ℂ)‖ ^ 2 * ‖v w‖ ^ 2 :=
        Finset.sum_le_sum fun t _ => htile t
    _ = c ^ 2 * ∑ w, (∑ t ∈ Finset.univ.image k, ‖((C t).indicator 1 w : ℂ)‖ ^ 2) * ‖v w‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ c ^ 2 * ∑ w, (m : ℝ) * ‖v w‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (sq_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have e : ∀ t, ‖((C t).indicator 1 w : ℂ)‖ ^ 2 = if w ∈ C t then 1 else 0 := by
          intro t
          by_cases hw : w ∈ C t
          · rw [Set.indicator_of_mem hw, ite_eq_left hw]
            simp
          · rw [Set.indicator_of_notMem hw, ite_eq_right hw]
            simp
        simp_rw [e]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hover w _ fun t ht => (Finset.mem_filter.1 ht).2
    _ = (√m * c) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
        ring

/-! ### Tiles of a cube -/

/-- The tile index `⌊(y - a)/L⌋` of a site. -/
def tileIdx (a : Fin 3 → ℤ) (L : ℕ) (y : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => (y i - a i) / (L : ℤ)

lemma abs_tileIdx_sub_le {a y w : Fin 3 → ℤ} {L : ℕ} (hL : 0 < L) (h : supDist y w ≤ L) (i : Fin 3) :
    |tileIdx a L y i - tileIdx a L w i| ≤ 1 := by
  have hi : (y i - w i).natAbs ≤ supDist y w := Finset.le_sup (f := fun i => (y i - w i).natAbs) (Finset.mem_univ i)
  have hyw : |y i - w i| ≤ (L : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hi.trans h
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have k1 : (y i - a i) / (L : ℤ) ≤ (w i - a i) / L + 1 := by
    rw [← Int.add_mul_ediv_right _ 1 hL'.ne']
    exact Int.ediv_le_ediv hL' (by have := (abs_le.1 hyw).2; linarith)
  have k2 : (w i - a i) / (L : ℤ) ≤ (y i - a i) / L + 1 := by
    rw [← Int.add_mul_ediv_right _ 1 hL'.ne']
    exact Int.ediv_le_ediv hL' (by have := (abs_le.1 hyw).1; linarith)
  simp only [tileIdx]
  rw [abs_le]
  constructor <;> linarith

/-- At most `27` tiles have a site within `L` of a given site. -/
lemma card_near_tiles_le {Λ : Finset (Fin 3 → ℤ)} (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) (S : Finset (Fin 3 → ℤ))
    (w : Fin 3 → ℤ) (hS : ∀ t ∈ S, ∃ y : Λ, tileIdx a L y.1 = t ∧ supDist y.1 w ≤ L) : S.card ≤ 27 := by
  set f : (Fin 3 → Fin 3) → (Fin 3 → ℤ) := fun d i => tileIdx a L w i + ((d i : ℕ) : ℤ) - 1 with hf
  have hsub : S ⊆ Finset.univ.image f := by
    intro t ht
    obtain ⟨y, rfl, hyw⟩ := hS t ht
    refine Finset.mem_image.2 ⟨fun i => ⟨(tileIdx a L y.1 i - tileIdx a L w i + 1).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := abs_le.1 (abs_tileIdx_sub_le (a := a) hL hyw i)
      omega
    · funext i
      have := abs_le.1 (abs_tileIdx_sub_le (a := a) hL hyw i)
      simp only [hf]
      omega
  calc S.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3 → Fin 3)).card := Finset.card_image_le
    _ = 27 := by simp

lemma abs_sub_lt_of_tileIdx_eq {a y w : Fin 3 → ℤ} {L : ℕ} (hL : 0 < L) (h : tileIdx a L y = tileIdx a L w) (i : Fin 3) :
    |y i - w i| < L := by
  have hi := congrFun h i
  simp only [tileIdx] at hi
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have k1 := Int.emod_add_mul_ediv (y i - a i) L
  have k2 := Int.emod_add_mul_ediv (w i - a i) L
  have m1 := Int.emod_nonneg (y i - a i) hL'.ne'
  have m2 := Int.emod_lt_of_pos (y i - a i) hL'
  have m3 := Int.emod_nonneg (w i - a i) hL'.ne'
  have m4 := Int.emod_lt_of_pos (w i - a i) hL'
  rw [hi] at k1
  rw [abs_lt]
  constructor <;> linarith

lemma supDist_le_of_tileIdx_eq {a y w : Fin 3 → ℤ} {L : ℕ} (hL : 0 < L) (h : tileIdx a L y = tileIdx a L w) :
    supDist y w ≤ L := by
  refine Finset.sup_le fun i _ => ?_
  have := abs_sub_lt_of_tileIdx_eq hL h i
  rw [Int.abs_eq_natAbs] at this
  omega

variable {Λ : Finset (Fin 3 → ℤ)}

lemma norm_diag_indicator_mul_le (T : Set Λ) (A : Matrix Λ Λ ℂ) : ‖Matrix.diagonal (T.indicator 1) * A‖ ≤ ‖A‖ := by
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine QD.Lib.norm_diagonal_le zero_le_one fun k => ?_
  by_cases hk : k ∈ T <;> simp [hk]

lemma norm_mul_diag_indicator_le (T : Set Λ) (A : Matrix Λ Λ ℂ) : ‖A * Matrix.diagonal (T.indicator 1)‖ ≤ ‖A‖ := by
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine QD.Lib.norm_diagonal_le zero_le_one fun k => ?_
  by_cases hk : k ∈ T <;> simp [hk]

/-- **Comparison with subcubes, tile by tile** (proof of Lemma 14.20). If the far part of `D` is bounded by `B` and,
near every site `x`, the entries of `D` within range `r` agree up to `η` with those of a matrix `D₂` of a subcube whose
truncation has norm at most `e`, then `‖D‖ ≤ √27 (e + |Λ| η) + B`. -/
theorem norm_le_of_local (D : Matrix Λ Λ ℂ) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {r e η B : ℝ} (hrL : r ≤ L)
    (he : 0 ≤ e) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hrow : ∀ y, ∑ w ∈ Finset.univ.filter (fun w : Λ => r < (supDist y.1 w.1 : ℝ)), ‖D y w‖ ≤ B)
    (hcol : ∀ w, ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist y.1 w.1 : ℝ)), ‖D y w‖ ≤ B)
    (hloc : ∀ x : Λ, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ) (D₂ : Matrix Λ₂ Λ₂ ℂ), ‖trunc r D₂‖ ≤ e ∧
      ∀ y w : Λ, (supDist y.1 x.1 : ℝ) ≤ L → (supDist y.1 w.1 : ℝ) ≤ r → ‖D y w - ext h D₂ y w‖ ≤ η) :
    ‖D‖ ≤ √27 * (e + Λ.card * η) + B := by
  classical
  have hc : 0 ≤ e + Λ.card * η := add_nonneg he (mul_nonneg (Nat.cast_nonneg _) hη)
  set k : Λ → (Fin 3 → ℤ) := fun y => tileIdx a L y.1 with hk
  set C : (Fin 3 → ℤ) → Set Λ := fun t => {w | ∃ y : Λ, tileIdx a L y.1 = t ∧ (supDist y.1 w.1 : ℝ) ≤ r} with hC
  have htr : ‖trunc r D‖ ≤ √27 * (e + Λ.card * η) := by
    have := norm_le_of_tiles (trunc r D) k C (m := 27) hc (fun y w hyw => ?_) (fun w => ?_) (fun t => ?_)
    · simpa using this
    · refine ⟨y, rfl, ?_⟩
      by_contra hfar
      exact hyw (by simp only [trunc]; rw [ite_eq_right hfar])
    · intro T hT
      refine card_near_tiles_le (Λ := Λ) a hL _ w.1 fun t ht => ?_
      obtain ⟨y, hyt, hyw⟩ := hT t ht
      refine ⟨y, hyt, ?_⟩
      have : (supDist y.1 w.1 : ℝ) ≤ L := hyw.trans hrL
      exact_mod_cast this
    · by_cases hx : ∃ x : Λ, k x = t
      · obtain ⟨x, hxt⟩ := hx
        obtain ⟨Λ₂, h, D₂, hD₂, hent⟩ := hloc x
        set P : Matrix Λ Λ ℂ := Matrix.diagonal (Set.indicator {y | k y = t} 1) with hPdef
        set Q : Matrix Λ Λ ℂ := Matrix.diagonal ((C t).indicator 1)
        have hPcut : P = P * cut (ball x.1 L) := by
          rw [hPdef, cut, Matrix.diagonal_mul_diagonal]
          congr 1
          funext y
          by_cases hy : y ∈ {y | k y = t}
          · have hyx : (supDist y.1 x.1 : ℝ) ≤ L := by
              have : k y = k x := hy.trans hxt.symm
              exact_mod_cast supDist_le_of_tileIdx_eq hL this
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y.1 ∈ ball x.1 L from hyx)]
            simp
          · rw [Set.indicator_of_notMem hy]
            simp
        have e1 : P * trunc r D * Q = P * (cut (ball x.1 L) * (trunc r D - ext h (trunc r D₂))) * Q +
            P * ext h (trunc r D₂) * Q := by
          have hsplit : trunc r D = (trunc r D - ext h (trunc r D₂)) + ext h (trunc r D₂) := (sub_add_cancel _ _).symm
          conv_lhs => rw [hPcut, hsplit]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc P (cut (ball x.1 L)), ← hPcut]
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [add_comm e]
        refine add_le_add ?_ ?_
        · refine (norm_mul_diag_indicator_le _ _).trans ((norm_diag_indicator_mul_le _ _).trans ?_)
          refine norm_cut_mul_le_entry _ _ hη fun y w hy => ?_
          rw [← trunc_ext, ← trunc_sub]
          simp only [trunc]
          by_cases hyw : (supDist y.1 w.1 : ℝ) ≤ r
          · rw [ite_eq_left hyw, Matrix.sub_apply]
            exact hent y w hy hyw
          · rw [ite_eq_right hyw, norm_zero]
            exact hη
        · refine (norm_mul_diag_indicator_le _ _).trans ((norm_diag_indicator_mul_le _ _).trans ?_)
          exact (norm_ext_le h _).trans hD₂
      · push Not at hx
        have hP : Matrix.diagonal (Set.indicator {y | k y = t} 1) = (0 : Matrix Λ Λ ℂ) := by
          rw [← Matrix.diagonal_zero]
          congr 1
          funext y
          rw [Set.indicator_of_notMem (show y ∉ {y | k y = t} from hx y)]
        rw [hP, Matrix.zero_mul, Matrix.zero_mul, norm_zero]
        exact hc
  calc ‖D‖ = ‖trunc r D + (D - trunc r D)‖ := by rw [add_sub_cancel]
    _ ≤ ‖trunc r D‖ + ‖D - trunc r D‖ := norm_add_le _ _
    _ ≤ √27 * (e + Λ.card * η) + B := add_le_add htr (norm_sub_trunc_le r D hB hrow hcol)

end QD.Lib.M9FullCore
