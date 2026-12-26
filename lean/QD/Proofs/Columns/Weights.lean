module

public import QD.Defs.M7.Columns
public import QD.Defs.Setting.Inputs
public import QD.Lib.SumExcess
public import QD.Lib.RangeWalk
public import QD.Lib.ColumnWeightOne
public import QD.Lib.Walk
public import QD.Lib.MatImPart
public import QD.Lib.NeumannBands
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Proposition 11.7: the column weights on the balls `Q_r`

The set `Q_r = {|x - x₀|_∞ < r}` is a box; item (ii) of Definition 10.2 bounds the averages of
`u^16` and `(Im g)^{-12}` on it; Jensen's inequality for `S`, the unit column sums and the range of `S` carry these to every
column weight, also with the shifts (zero extension outside `Λ`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

open QD.Lib.RangeWalk (IsRangeWalk)
open QD.Lib.ColumnWeightOne (one_le_columnWeightU)

namespace QD.Columns

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The sites of `Λ` at `ℓ^∞` distance less than `r` from `x₀`. -/
noncomputable def ball (x₀ : Λ) (r : ℝ) : Finset Λ :=
  Finset.univ.filter fun x => (supDist x.1 x₀.1 : ℝ) < r

lemma ball_mono (x₀ : Λ) {r r' : ℝ} (h : r ≤ r') : ball x₀ r ⊆ ball x₀ r' := fun x hx => by
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.trans_le h

/-! ### The box `Q_r` -/

/-- For `J ≤ r` and `J ≤ n` the set `Q_r` is a box in `Λ` with sides at least `J` and at most `(2r + 1)^3` sites. -/
lemma supBall_facts {n : ℕ} (hΛ : IsCubeOfSide Λ n) (x₀ : Λ) {J r : ℝ} (hJ : 0 < J) (hr : J ≤ r) (hn : J ≤ n) :
    M7.supBall Λ x₀.1 r ⊆ Λ ∧ IsBoxWithSidesAtLeast J (M7.supBall Λ x₀.1 r) ∧ 0 < (M7.supBall Λ x₀.1 r).card ∧
      ((M7.supBall Λ x₀.1 r).card : ℝ) ≤ (2 * r + 1) ^ 3 := by
  obtain ⟨a, ha⟩ := hΛ
  have hr0 : 0 < r := hJ.trans_le hr
  set L : ℕ := ⌈r⌉₊ - 1 with hL
  have hL1 : L + 1 = ⌈r⌉₊ := Nat.sub_add_cancel (Nat.one_le_ceil_iff.2 hr0)
  have hlt : ∀ x : Fin 3 → ℤ, (supDist x x₀.1 : ℝ) < r ↔ ∀ i, (x i - x₀.1 i).natAbs ≤ L := fun x => by
    rw [← Nat.lt_ceil, ← hL1, Nat.lt_succ_iff, supDist, Finset.sup_le_iff]
    simp
  have hx₀ := x₀.2
  simp only [ha, cube, box, Finset.mem_Icc] at hx₀
  have h0 : ∀ i : Fin 3, a i + 1 ≤ x₀.1 i ∧ x₀.1 i ≤ a i + n := fun i => ⟨hx₀.1 i, hx₀.2 i⟩
  set lo : Fin 3 → ℤ := fun i => max (a i + 1) (x₀.1 i - L) with hlo
  set hi : Fin 3 → ℤ := fun i => min (a i + n) (x₀.1 i + L) with hhi
  have hbox : M7.supBall Λ x₀.1 r = box lo hi := by
    ext x
    simp only [M7.supBall, Finset.mem_filter, hlt]
    simp only [ha, cube, box, Finset.mem_Icc, Pi.le_def, hlo, hhi, max_le_iff, le_min_iff, ← forall_and]
    refine forall_congr' fun i => ?_
    omega
  have hle : lo ≤ hi := fun i => by
    have := h0 i
    simp only [hlo, hhi]
    omega
  have hmem : x₀.1 ∈ M7.supBall Λ x₀.1 r := by
    refine Finset.mem_filter.2 ⟨x₀.2, ?_⟩
    rw [QD.Lib.Walk.supDist_self]
    exact_mod_cast hr0
  refine ⟨Finset.filter_subset _ _, ⟨lo, hi, hle, hbox, fun i => ?_⟩, Finset.card_pos.2 ⟨_, hmem⟩, ?_⟩
  · have hnL : ((min n (L + 1) : ℕ) : ℤ) ≤ boxSide lo hi i := by
      have := h0 i
      simp only [boxSide, hlo, hhi]
      omega
    have hJm : J ≤ ((min n (L + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_min, hL1]
      exact le_min hn (hr.trans (Nat.le_ceil r))
    exact hJm.trans (by exact_mod_cast hnL)
  · have hsub : M7.supBall Λ x₀.1 r ⊆ box (fun i => x₀.1 i - L) (fun i => x₀.1 i + L) := by
      rw [hbox]
      exact Finset.Icc_subset_Icc (fun i => le_max_right _ _) (fun i => min_le_right _ _)
    have hcard : (box (fun i => x₀.1 i - L) (fun i => x₀.1 i + L)).card = (2 * L + 1) ^ 3 := by
      unfold box
      rw [Pi.card_Icc]
      have e : ∀ i : Fin 3, (Finset.Icc (x₀.1 i - L) (x₀.1 i + L)).card = 2 * L + 1 := fun i => by
        rw [Int.card_Icc]
        omega
      simp [e]
    have hLr : (L : ℝ) ≤ r := by
      have h1 := Nat.ceil_lt_add_one hr0.le
      rw [← hL1] at h1
      push_cast at h1
      linarith
    refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans_eq hcard)).trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3

lemma filter_supBall (x₀ : Λ) (r : ℝ) :
    Finset.univ.filter (fun x : Λ => x.1 ∈ M7.supBall Λ x₀.1 r) = ball x₀ r := by
  ext x
  simp [ball, M7.supBall]

/-! ### The averages from item (ii) -/

/-- A site function `f ≥ 0` whose excess over `C` is at most `1` in `L^{1000}(Q)` has a bounded sixteenth moment on `Q`. -/
lemma sum_one_add_pow_le {Q : Finset (Fin 3 → ℤ)} (hQ : 0 < Q.card) {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : Λ → ℝ} (hf : ∀ x, 0 ≤ f x) (h : excessNorm Q C f ≤ μ) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), (1 + f x) ^ 16 ≤
      2 ^ 15 * ((1 + C) ^ 16 + 2) * Q.card := by
  set F := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hF
  have hcard : (F.card : ℝ) ≤ Q.card := by
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn)
    exact (Finset.mem_filter.1 hx).2
  have hk : 16 ≤ Numbers.excessExp := by norm_num [Numbers.excessExp]
  have hsum := QD.Lib.SumExcess.sum_excess_le hQ h
  have h1 : ∀ x, (1 + f x) ^ 16 ≤ 2 ^ 15 * ((1 + C) ^ 16 + 1 + max (f x - C) 0 ^ Numbers.excessExp) := fun x => by
    set e := max (f x - C) 0 with he
    have he0 : 0 ≤ e := le_max_right _ _
    have h2 : 1 + f x ≤ (1 + C) + e := by linarith [le_max_left (f x - C) 0]
    have h3 : e ^ 16 ≤ 1 + e ^ Numbers.excessExp := by
      rcases le_total e 1 with h4 | h4
      · exact (pow_le_one₀ he0 h4).trans (le_add_of_nonneg_right (pow_nonneg he0 _))
      · exact (pow_le_pow_right₀ h4 hk).trans (le_add_of_nonneg_left zero_le_one)
    refine (pow_le_pow_left₀ (add_nonneg zero_le_one (hf x)) h2 16).trans
      ((add_pow_le (by positivity) he0 16).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h5 : (Q.card : ℝ) * μ ^ Numbers.excessExp ≤ Q.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hμ hμ1)
  have h6 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (1 + C) ^ 16 + 1 by positivity)
  linear_combination h6 + hsum + h5

/-- `Im g_x ≤ u_x` for the trace field `g` of `G`. -/
lemma im_le_columnWeightU (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (hg : ∀ x, g x = siteTrace G x) (x : Λ) : (g x).im ≤ M7.columnWeightU G x := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : ∀ i : Fin M, (block G x x i i).im ≤ matOpNorm (matImPart (block G x x)) := fun i => by
    have h2 : matImPart (block G x x) i i = ((block G x x i i).im : ℂ) := by
      rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        Complex.star_def, Complex.sub_conj]
      push_cast
      field_simp
    have h3 := QD.Lib.Walk.norm_entry_le_norm (matImPart (block G x x)) i i
    rw [h2, Complex.norm_real] at h3
    exact (le_abs_self _).trans h3
  have h4 : (g x).im = (M : ℝ)⁻¹ * ∑ i : Fin M, (block G x x i i).im := by
    have h5 : ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hg x, siteTrace, h5, Complex.im_ofReal_mul, Complex.im_sum]
    rfl
  have h6 : (g x).im ≤ matOpNorm (matImPart (block G x x)) := by
    rw [h4, inv_mul_le_iff₀ hM']
    exact (Finset.sum_le_sum fun i _ => h1 i).trans_eq (by simp)
  exact h6.trans (le_add_of_nonneg_left zero_le_one)

/-- `u_x ≤ 1 + ‖G_{xx}‖`. -/
lemma columnWeightU_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    M7.columnWeightU G x ≤ 1 + matOpNorm (block G x x) :=
  add_le_add le_rfl (QD.Lib.MatImPart.norm_matImPart_le (block G x x))

/-! ### The walk and the shifts on balls -/

lemma sum_ball_walk_le {S : Matrix Λ Λ ℝ} (hS : IsRangeWalk S) (x₀ : Λ) (r : ℝ) (f : Λ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ ball x₀ r, (S *ᵥ f) x ≤ ∑ x ∈ ball x₀ (r + 1), f x := by
  refine QD.Lib.SumExcess.sum_walk_le hS.nonneg hS.symm hS.row _ _ (fun x hx y hxy => ?_) f hf
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have h1 := QD.Lib.Walk.supDist_triangle y.1 x.1 x₀.1
  have h2 : supDist y.1 x.1 ≤ 1 := hS.range y x (by rwa [hS.symm])
  have h3 : (supDist y.1 x₀.1 : ℝ) ≤ supDist x.1 x₀.1 + 1 := by exact_mod_cast (by omega :
    supDist y.1 x₀.1 ≤ supDist x.1 x₀.1 + 1)
  linarith

lemma walk_pow_le {S : Matrix Λ Λ ℝ} (hS : IsRangeWalk S) (f : Λ → ℝ) (hf : ∀ y, 0 ≤ f y) (x : Λ) (k : ℕ) :
    (S *ᵥ f) x ^ k ≤ (S *ᵥ fun y => f y ^ k) x :=
  Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun y => S x y) f (fun y _ => hS.nonneg x y) (hS.row x)
    (fun y _ => hf y) k

lemma walk_nonneg {S : Matrix Λ Λ ℝ} (hS : IsRangeWalk S) (f : Λ → ℝ) (hf : ∀ y, 0 ≤ f y) (x : Λ) :
    0 ≤ (S *ᵥ f) x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hS.nonneg x y) (hf y)

lemma walk_mono {S : Matrix Λ Λ ℝ} (hS : IsRangeWalk S) {f g : Λ → ℝ} (h : ∀ y, f y ≤ g y) (x : Λ) :
    (S *ᵥ f) x ≤ (S *ᵥ g) x :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hS.nonneg x y)

lemma extendZero_nonneg {f : Λ → ℝ} (hf : ∀ y, 0 ≤ f y) (z : Fin 3 → ℤ) : 0 ≤ M7.extendZero f z := by
  unfold M7.extendZero
  split
  · exact hf _
  · exact le_rfl

lemma extendZero_pow (f : Λ → ℝ) (z : Fin 3 → ℤ) {k : ℕ} (hk : k ≠ 0) :
    M7.extendZero f z ^ k = M7.extendZero (fun y => f y ^ k) z := by
  unfold M7.extendZero
  split
  · rfl
  · exact zero_pow hk

/-- A translate by `b` of a nonnegative function, summed on a ball, is at most the sum on the ball enlarged by `|b|_∞`. -/
lemma sum_ball_shift_le (x₀ : Λ) (r : ℝ) (b : Fin 3 → ℤ) (f : Λ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ ball x₀ r, M7.extendZero f (x.1 + b) ≤ ∑ x ∈ ball x₀ (r + supDist b 0), f x := by
  set s := (ball x₀ r).filter (fun x : Λ => x.1 + b ∈ Λ) with hs
  have h1 : ∑ x ∈ ball x₀ r, M7.extendZero f (x.1 + b) = ∑ x ∈ s, M7.extendZero f (x.1 + b) := by
    refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
    by_contra h
    exact hx (dite_eq_right h)
  let φ : Λ → Λ := fun x => if h : x.1 + b ∈ Λ then ⟨x.1 + b, h⟩ else x
  have hφ : ∀ x ∈ s, (φ x).1 = x.1 + b := fun x hx => by
    simp only [φ, dite_eq_left (Finset.mem_filter.1 hx).2]
  have h2 : ∑ x ∈ s, M7.extendZero f (x.1 + b) = ∑ y ∈ s.image φ, f y := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun x hx => by rw [← hφ x hx, QD.Lib.AltSlopes.extendZero_val]
    · intro x hx y hy h
      have h3 := congrArg Subtype.val h
      rw [hφ x hx, hφ y hy] at h3
      exact Subtype.ext (add_right_cancel h3)
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hf y
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have hxr := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, hφ x hx]
  have h4 := QD.Lib.Walk.supDist_triangle (x.1 + b) x.1 x₀.1
  have h5 : supDist (x.1 + b) x.1 = supDist b 0 := by simp [supDist]
  have h6 : (supDist (x.1 + b) x₀.1 : ℝ) ≤ supDist x.1 x₀.1 + supDist b 0 := by
    exact_mod_cast (by omega : supDist (x.1 + b) x₀.1 ≤ supDist x.1 x₀.1 + supDist b 0)
  linarith

/-! ### The growth of a column weight -/

/-- `V` is one of the translated terms of a column weight: nonnegative, with sixteenth moments on balls bounded by those of `u`
on the balls enlarged by `c`. -/
def IsDominated (x₀ : Λ) (u : Λ → ℝ) (c : ℝ) (V : Λ → ℝ) : Prop :=
  (∀ x, 0 ≤ V x) ∧ ∀ r, ∑ x ∈ ball x₀ r, V x ^ 16 ≤ ∑ x ∈ ball x₀ (r + c), u x ^ 16

variable {S : Matrix Λ Λ ℝ} {u : Λ → ℝ}

lemma isDominated_shift (x₀ : Λ) (hu : ∀ x, 0 ≤ u x) (b : Fin 3 → ℤ) {c : ℝ} (hc : (supDist b 0 : ℝ) ≤ c) :
    IsDominated x₀ u c fun x => M7.extendZero u (x.1 + b) := by
  refine ⟨fun x => extendZero_nonneg hu _, fun r => ?_⟩
  have h16 : ∀ y, 0 ≤ u y ^ 16 := fun y => pow_nonneg (hu y) _
  simp only [extendZero_pow u _ (by norm_num : (16 : ℕ) ≠ 0)]
  exact (sum_ball_shift_le x₀ r b _ h16).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (ball_mono x₀ (by linarith)) fun y _ _ => h16 y)

lemma isDominated_walk_shift (hS : IsRangeWalk S) (x₀ : Λ) (hu : ∀ x, 0 ≤ u x) (b : Fin 3 → ℤ) {c : ℝ}
    (hc : (supDist b 0 : ℝ) + 1 ≤ c) : IsDominated x₀ u c (S *ᵥ fun y : Λ => M7.extendZero u (y.1 + b)) := by
  have hv : ∀ y : Λ, 0 ≤ M7.extendZero u (y.1 + b) := fun y => extendZero_nonneg hu _
  refine ⟨walk_nonneg hS _ hv, fun r => ?_⟩
  refine (Finset.sum_le_sum fun x _ => walk_pow_le hS _ hv x 16).trans ?_
  refine (sum_ball_walk_le hS x₀ r _ fun y => pow_nonneg (hv y) _).trans ?_
  have h1 := (isDominated_shift x₀ hu b le_rfl).2 (r + 1)
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (ball_mono x₀ (by linarith)) fun y _ _ => pow_nonneg (hu y) _)

lemma isDominated_shift_walk (hS : IsRangeWalk S) (x₀ : Λ) (hu : ∀ x, 0 ≤ u x) (b : Fin 3 → ℤ) {c : ℝ}
    (hc : (supDist b 0 : ℝ) + 1 ≤ c) : IsDominated x₀ u c fun x => M7.extendZero (S *ᵥ u) (x.1 + b) := by
  have hv := walk_nonneg hS u hu
  refine ⟨fun x => extendZero_nonneg hv _, fun r => ?_⟩
  have h16 : ∀ y, 0 ≤ (S *ᵥ u) y ^ 16 := fun y => pow_nonneg (hv y) _
  simp only [extendZero_pow (S *ᵥ u) _ (by norm_num : (16 : ℕ) ≠ 0)]
  refine (sum_ball_shift_le x₀ r b _ h16).trans ?_
  refine (Finset.sum_le_sum fun x _ => walk_pow_le hS u hu x 16).trans ?_
  refine (sum_ball_walk_le hS x₀ _ _ fun y => pow_nonneg (hu y) _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (ball_mono x₀ (by linarith)) fun y _ _ => pow_nonneg (hu y) _

private lemma add_four_pow_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ 16 ≤ 4 ^ 15 * (a ^ 16 + b ^ 16 + c ^ 16 + d ^ 16) := by
  have h1 := add_pow_le (add_nonneg ha hb) (add_nonneg hc hd) 16
  have h2 := add_pow_le ha hb 16
  have h3 := add_pow_le hc hd 16
  rw [show a + b + c + d = (a + b) + (c + d) by ring]
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)).trans_eq ?_)
  rw [show (4 : ℝ) ^ 15 = 2 ^ (16 - 1) * 2 ^ (16 - 1) by norm_num]
  ring

/-- **The growth of a column weight** `W = 1 + S v + V₁ + V₂` with `0 < v ≤ u`, `1 ≤ u` and `V₁, V₂` translates of `u`: the sums
of `W^16 + (S v)^{-12}` on `Q_r` are bounded by those of `u^16` and `v^{-12}` on the ball enlarged by `c ≥ 1`. -/
lemma sum_weight_le (hS : IsRangeWalk S) (x₀ : Λ) {v V₁ V₂ : Λ → ℝ} (hu : ∀ x, 1 ≤ u x) (hv : ∀ x, 0 < v x)
    (hvu : ∀ x, v x ≤ u x) {c : ℝ} (hc : 1 ≤ c) (h₁ : IsDominated x₀ u c V₁) (h₂ : IsDominated x₀ u c V₂) (r : ℝ) :
    ∑ x ∈ ball x₀ r, ((1 + (S *ᵥ v) x + V₁ x + V₂ x) ^ 16 + ((S *ᵥ v) x)⁻¹ ^ 12) ≤
      4 ^ 16 * ∑ x ∈ ball x₀ (r + c), u x ^ 16 + ∑ x ∈ ball x₀ (r + c), (v x)⁻¹ ^ 12 := by
  have hu0 : ∀ x, 0 ≤ u x := fun x => zero_le_one.trans (hu x)
  have hv0 : ∀ x, 0 ≤ v x := fun x => (hv x).le
  have hw := walk_nonneg hS v hv0
  set T := ∑ x ∈ ball x₀ (r + c), u x ^ 16 with hT
  have hmono : ∀ {R : ℝ}, R ≤ r + c → ∑ x ∈ ball x₀ R, u x ^ 16 ≤ T := fun hR =>
    Finset.sum_le_sum_of_subset_of_nonneg (ball_mono x₀ hR) fun y _ _ => pow_nonneg (hu0 y) _
  have h1 : ∑ x ∈ ball x₀ r, (1 : ℝ) ^ 16 ≤ T := by
    refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ zero_le_one (hu x) 16).trans (hmono (by linarith))
  have h2 : ∑ x ∈ ball x₀ r, (S *ᵥ v) x ^ 16 ≤ T := by
    refine (Finset.sum_le_sum fun x _ =>
      (pow_le_pow_left₀ (hw x) (walk_mono hS hvu x) 16).trans (walk_pow_le hS u hu0 x 16)).trans ?_
    exact (sum_ball_walk_le hS x₀ r _ fun y => pow_nonneg (hu0 y) _).trans (hmono (by linarith))
  have h3 : ∑ x ∈ ball x₀ r, ((S *ᵥ v) x)⁻¹ ^ 12 ≤ ∑ x ∈ ball x₀ (r + c), (v x)⁻¹ ^ 12 := by
    have hJ : ∀ x, ((S *ᵥ v) x)⁻¹ ^ 12 ≤ (S *ᵥ fun y => (v y)⁻¹ ^ 12) x := fun x => by
      have h := (convexOn_zpow (-12)).map_sum_le (t := Finset.univ) (w := fun y => S x y) (p := v)
        (fun y _ => hS.nonneg x y) (hS.row x) (fun y _ => hv y)
      simp only [smul_eq_mul, zpow_neg] at h
      simp only [inv_pow]
      exact_mod_cast h
    refine (Finset.sum_le_sum fun x _ => hJ x).trans ?_
    refine (sum_ball_walk_le hS x₀ r _ fun y => pow_nonneg (inv_nonneg.2 (hv0 y)) _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (ball_mono x₀ (by linarith)) fun y _ _ =>
      pow_nonneg (inv_nonneg.2 (hv0 y)) _
  have h4 : ∑ x ∈ ball x₀ r, (1 + (S *ᵥ v) x + V₁ x + V₂ x) ^ 16 ≤ 4 ^ 16 * T := by
    refine (Finset.sum_le_sum fun x _ => add_four_pow_le zero_le_one (hw x) (h₁.1 x) (h₂.1 x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := add_le_add (add_le_add (add_le_add h1 h2) (h₁.2 r)) (h₂.2 r)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    ring
  rw [Finset.sum_add_distrib]
  exact add_le_add h4 h3

end QD.Columns
