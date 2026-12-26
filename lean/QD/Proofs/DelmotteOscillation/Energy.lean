module

public import QD.Proofs.DelmotteOscillation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import QD.Lib.CondHalf

/-!
# Cut-off functions, the Caccioppoli inequality and the logarithmic Caccioppoli inequality

* `cut a g t = clamp ((a - t)/g)`: equal to `1` for `t ≤ a - g`, to `0` for `t ≥ a`, `1/g`-Lipschitz.
* `caccioppoli`: for `f ≥ 0` subharmonic where `η ≠ 0`,
  `∑ c (∇(η f))² ≤ ∑ c f_x f_{x+e_j} (∇η)²` (test the inequality against `η² f`).
* `log_caccioppoli`: for `V > 0` harmonic where `η ≠ 0`,
  `∑ c min(η_x, η_{x+e_j})² (∇V)²/(V_x V_{x+e_j}) ≤ 6 ∑ c (∇η)²` (test the equation against `η²/V`).
* `sq_sub_negLog_le`: `((-log 2b)₊ - (-log 2a)₊)² ≤ (b - a)²/(ab)`.
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.CondHalf

namespace QD.DelmotteOscillation

variable {c : Cond}

/-! ### Finite support of bond sums -/

/-- A function of `x` that vanishes when `g` vanishes at `x` and at its three forward neighbours has finite support. -/
lemma fs_of_bond {g : Site → ℝ} (hg : g.HasFiniteSupport) (T : Site → ℝ)
    (hT : ∀ x, g x = 0 → (∀ j, g (x + coordVec j) = 0) → T x = 0) : T.HasFiniteSupport := by
  refine (Set.Finite.union hg (Set.finite_iUnion fun j => fs_shift hg (coordVec j))).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hn
  exact hx (hT x hn.1 hn.2)

/-! ### Cut-off functions -/

/-- The cut-off `clamp ((a - t) / g)` to `[0, 1]`. -/
noncomputable def cut (a g t : ℝ) : ℝ :=
  max (min ((a - t) / g) 1) 0

lemma cut_nonneg (a g t : ℝ) : 0 ≤ cut a g t :=
  le_max_right _ _

lemma cut_eq_one {a g t : ℝ} (hg : 0 < g) (h : t ≤ a - g) : cut a g t = 1 := by
  have : 1 ≤ (a - t) / g := by rw [le_div_iff₀ hg]; linarith
  simp [cut, min_eq_right this]

lemma lt_of_cut_ne_zero {a g t : ℝ} (hg : 0 < g) (h : cut a g t ≠ 0) : t < a := by
  by_contra h'
  have : (a - t) / g ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  exact h (max_eq_right ((min_le_left _ _).trans this))

lemma abs_cut_sub_le {a g : ℝ} (hg : 0 < g) (s t : ℝ) : |cut a g s - cut a g t| ≤ |s - t| / g := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq ?_) ?_))
  · rw [← sub_div, abs_div, abs_of_pos hg, abs_sub_comm]
    congr 1
    ring_nf
  · simp only [sub_self, abs_zero]
    positivity

/-! ### The Caccioppoli inequality -/

/-- **Caccioppoli.** -/
lemma caccioppoli {η f : Site → ℝ} (hη : η.HasFiniteSupport) (hf0 : ∀ x, 0 ≤ f x)
    (hsub : ∀ x, η x ≠ 0 → f x ≤ op c f x) :
    ∑ᶠ x, ∑ j, c x j * (η (x + coordVec j) * f (x + coordVec j) - η x * f x) ^ 2 ≤
      ∑ᶠ x, ∑ j, c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2) := by
  set φ : Site → ℝ := fun x => η x ^ 2 * f x with hφ
  have hφfs : φ.HasFiniteSupport := hη.subset fun x hx h => hx (by simp [hφ, h])
  have hsbp := finsum_mul_op_sub c hφfs f
  have hnn : 0 ≤ ∑ᶠ x, φ x * (op c f x - f x) := by
    refine finsum_nonneg fun x => ?_
    by_cases h : η x = 0
    · simp [hφ, h]
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hf0 x)) (sub_nonneg.2 (hsub x h))
  have hT : ∑ᶠ x, ∑ j, c x j * ((φ (x + coordVec j) - φ x) * (f (x + coordVec j) - f x)) ≤ 0 := by linarith
  have hA : (fun x => ∑ j, c x j * ((φ (x + coordVec j) - φ x) * (f (x + coordVec j) - f x))).HasFiniteSupport :=
    fs_of_bond hη _ fun x h0 hj => Finset.sum_eq_zero fun j _ => by simp [hφ, h0, hj j]
  have hB : (fun x => ∑ j, c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2)).HasFiniteSupport :=
    fs_of_bond hη _ fun x h0 hj => Finset.sum_eq_zero fun j _ => by simp [h0, hj j]
  have hpt : ∀ x, ∑ j, c x j * (η (x + coordVec j) * f (x + coordVec j) - η x * f x) ^ 2 =
      ∑ j, c x j * ((φ (x + coordVec j) - φ x) * (f (x + coordVec j) - f x)) +
        ∑ j, c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2) := by
    intro x
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hφ]; ring
  simp_rw [hpt]
  rw [finsum_add_distrib hA hB]
  linarith

/-- The right side of the Caccioppoli inequality, for a cut-off with increments at most `L` on bonds, which change it only
inside a finite set `B`. -/
lemma cacc_rhs_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {η f : Site → ℝ} {L : ℝ} {B : Finset Site}
    (hL : ∀ x j, |η (x + coordVec j) - η x| ≤ L)
    (hB : ∀ x j, η (x + coordVec j) ≠ η x → x ∈ B ∧ x + coordVec j ∈ B) :
    ∑ᶠ x, ∑ j, c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2) ≤
      3 / 2 * L ^ 2 * ∑ z ∈ B, f z ^ 2 := by
  classical
  set I : Site → ℝ := fun z => if z ∈ B then f z ^ 2 else 0 with hI
  have hI0 : ∀ z, 0 ≤ I z := fun z => by simp only [hI]; split_ifs <;> positivity
  have hIfs : I.HasFiniteSupport := B.finite_toSet.subset fun z hz => by
    by_contra h
    have h' : z ∉ B := by simpa using h
    exact hz (by simp [hI, h'])
  have hL0 : ∀ x j, (η (x + coordVec j) - η x) ^ 2 ≤ L ^ 2 := fun x j => by
    have := hL x j
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hpt : ∀ x j, c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2) ≤ L ^ 2 / 4 * (I x + I (x + coordVec j)) := by
    intro x j
    by_cases h : η (x + coordVec j) = η x
    · rw [h, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (by positivity) (add_nonneg (hI0 _) (hI0 _))
    · obtain ⟨h1, h2⟩ := hB x j h
      simp only [hI, h1, h2, ite_true]
      have hcj := cond_le_half hc hdeg x j
      have hc0 := hc x j
      have hff : f x * f (x + coordVec j) ≤ (f x ^ 2 + f (x + coordVec j) ^ 2) / 2 := by nlinarith [sq_nonneg (f x - f (x + coordVec j))]
      have hsq := hL0 x j
      have hsq0 := sq_nonneg (η (x + coordVec j) - η x)
      have hF : 0 ≤ (f x ^ 2 + f (x + coordVec j) ^ 2) / 2 := by positivity
      calc c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2)
          ≤ c x j * ((f x ^ 2 + f (x + coordVec j) ^ 2) / 2 * L ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hc0
            rcases le_total 0 (f x * f (x + coordVec j)) with h0 | h0
            · exact mul_le_mul hff hsq hsq0 hF
            · exact (mul_nonpos_of_nonpos_of_nonneg h0 hsq0).trans (mul_nonneg hF (sq_nonneg L))
        _ ≤ 1 / 2 * ((f x ^ 2 + f (x + coordVec j) ^ 2) / 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_right hcj (mul_nonneg hF (sq_nonneg L))
        _ = L ^ 2 / 4 * (f x ^ 2 + f (x + coordVec j) ^ 2) := by ring
  have hR : (fun x => ∑ j, L ^ 2 / 4 * (I x + I (x + coordVec j))).HasFiniteSupport :=
    fs_of_bond hIfs _ fun x h0 hj => Finset.sum_eq_zero fun j _ => by simp [h0, hj j]
  have hLfs : (fun x => ∑ j, c x j * (f x * f (x + coordVec j) * (η (x + coordVec j) - η x) ^ 2)).HasFiniteSupport := by
    refine (fs_of_bond hIfs _ fun x h0 hj => Finset.sum_eq_zero fun j _ => ?_)
    by_cases h : η (x + coordVec j) = η x
    · simp [h]
    · obtain ⟨h1, h2⟩ := hB x j h
      have a1 : f x = 0 := by simpa [hI, h1] using h0
      simp [a1]
  refine (finsum_le_finsum hLfs hR fun x => Finset.sum_le_sum fun j _ => hpt x j).trans (le_of_eq ?_)
  have hsum : ∑ᶠ x, I x = ∑ z ∈ B, f z ^ 2 := by
    rw [finsum_eq_sum_of_support_subset I (s := B) (fun z hz => by
      by_contra h
      have h' : z ∉ B := by simpa using h
      exact hz (by simp [hI, h']))]
    exact Finset.sum_congr rfl fun z hz => by simp [hI, hz]
  have hsh : ∀ j, ∑ᶠ x, I (x + coordVec j) = ∑ᶠ x, I x := fun j => finsum_shift I (coordVec j)
  calc ∑ᶠ x, ∑ j, L ^ 2 / 4 * (I x + I (x + coordVec j))
      = ∑ j, (L ^ 2 / 4 * ∑ᶠ x, I x + L ^ 2 / 4 * ∑ᶠ x, I (x + coordVec j)) := by
        rw [finsum_sum_comm _ _ (fun j _ => fs_cmul (fs_add hIfs (fs_shift hIfs (coordVec j))) _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_finsum, mul_finsum,
          ← finsum_add_distrib (fs_cmul hIfs _) (fs_cmul (fs_shift hIfs (coordVec j)) _)]
        exact finsum_congr fun x => by ring
    _ = 3 / 2 * L ^ 2 * ∑ z ∈ B, f z ^ 2 := by
        simp only [hsh, hsum, Fin.sum_univ_three]
        ring

/-! ### The logarithmic Caccioppoli inequality -/

/-- The pointwise inequality behind the logarithmic Caccioppoli inequality, for `s ≤ t`. -/
lemma log_cacc_pt_le {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t) :
    (t ^ 2 * a - s ^ 2 * b) * (b - a) ≤ -(1 / 2) * s ^ 2 * (b - a) ^ 2 + 3 * (t - s) ^ 2 * (a * b) := by
  have hu : 0 ≤ t - s := sub_nonneg.2 hst
  rcases le_total a (2 * b) with h | h
  · nlinarith [sq_nonneg (s * (b - a) - 2 * (t - s) * a),
      mul_nonneg (mul_nonneg (sq_nonneg (t - s)) ha.le) (sub_nonneg.2 h)]
  · have hab : 0 ≤ a - b := by linarith
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hs hu) ha.le) hab, mul_nonneg (mul_nonneg (sq_nonneg (t - s)) ha.le) hab,
      mul_nonneg (mul_nonneg (sq_nonneg (t - s)) ha.le) hb.le, sq_nonneg (s * (b - a))]

/-- The pointwise inequality behind the logarithmic Caccioppoli inequality. -/
lemma log_cacc_pt {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (t ^ 2 / b - s ^ 2 / a) * (b - a) ≤ -(1 / 2) * min s t ^ 2 * ((b - a) ^ 2 / (a * b)) + 3 * (t - s) ^ 2 := by
  have hab : 0 < a * b := mul_pos ha hb
  have e1 : (t ^ 2 / b - s ^ 2 / a) * (b - a) = (t ^ 2 * a - s ^ 2 * b) * (b - a) / (a * b) := by
    field_simp
  rw [e1, div_le_iff₀ hab]
  rcases le_total s t with h | h
  · rw [min_eq_left h]
    have := log_cacc_pt_le ha hb hs h
    have e2 : (-(1 / 2) * s ^ 2 * ((b - a) ^ 2 / (a * b)) + 3 * (t - s) ^ 2) * (a * b) =
        -(1 / 2) * s ^ 2 * (b - a) ^ 2 + 3 * (t - s) ^ 2 * (a * b) := by field_simp
    rw [e2]
    exact this
  · rw [min_eq_right h]
    have := log_cacc_pt_le hb ha ht h
    have e2 : (-(1 / 2) * t ^ 2 * ((b - a) ^ 2 / (a * b)) + 3 * (t - s) ^ 2) * (a * b) =
        -(1 / 2) * t ^ 2 * (b - a) ^ 2 + 3 * (t - s) ^ 2 * (a * b) := by field_simp
    rw [e2]
    nlinarith [this]

/-- **Logarithmic Caccioppoli.** -/
lemma log_caccioppoli (hc : ∀ x j, 0 ≤ c x j) {η V : Site → ℝ} (hη : η.HasFiniteSupport) (hη0 : ∀ x, 0 ≤ η x)
    (hpos : ∀ x j, (η x ≠ 0 ∨ η (x + coordVec j) ≠ 0) → 0 < V x ∧ 0 < V (x + coordVec j))
    (hharm : ∀ x, η x ≠ 0 → op c V x = V x) :
    ∑ᶠ x, ∑ j, c x j * (min (η x) (η (x + coordVec j)) ^ 2 *
        ((V (x + coordVec j) - V x) ^ 2 / (V x * V (x + coordVec j)))) ≤
      6 * ∑ᶠ x, ∑ j, c x j * (η (x + coordVec j) - η x) ^ 2 := by
  set φ : Site → ℝ := fun x => η x ^ 2 / V x with hφ
  have hφfs : φ.HasFiniteSupport := hη.subset fun x hx h => hx (by simp [hφ, h])
  have hsbp := finsum_mul_op_sub c hφfs V
  have hzero : ∑ᶠ x, φ x * (op c V x - V x) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_cases h : η x = 0
    · simp [hφ, h]
    · simp [hharm x h]
  rw [hzero] at hsbp
  set X := ∑ᶠ x, ∑ j, c x j * (min (η x) (η (x + coordVec j)) ^ 2 * ((V (x + coordVec j) - V x) ^ 2 / (V x * V (x + coordVec j))))
  set Y := ∑ᶠ x, ∑ j, c x j * (η (x + coordVec j) - η x) ^ 2
  have hA : (fun x => ∑ j, c x j * ((φ (x + coordVec j) - φ x) * (V (x + coordVec j) - V x))).HasFiniteSupport :=
    fs_of_bond hη _ fun x h0 hj => Finset.sum_eq_zero fun j _ => by simp [hφ, h0, hj j]
  have hX : (fun x => ∑ j, c x j * (min (η x) (η (x + coordVec j)) ^ 2 *
      ((V (x + coordVec j) - V x) ^ 2 / (V x * V (x + coordVec j))))).HasFiniteSupport :=
    fs_of_bond hη _ fun x h0 hj => Finset.sum_eq_zero fun j _ => by simp [h0, hj j]
  have hY : (fun x => ∑ j, c x j * (η (x + coordVec j) - η x) ^ 2).HasFiniteSupport :=
    fs_of_bond hη _ fun x h0 hj => Finset.sum_eq_zero fun j _ => by simp [h0, hj j]
  have hle : (0 : ℝ) ≤ -(1 / 2) * X + 3 * Y := by
    have h1 : ∑ᶠ x, ∑ j, c x j * ((φ (x + coordVec j) - φ x) * (V (x + coordVec j) - V x)) = 0 := by linarith
    have h2 := finsum_le_finsum hA (g := fun x => -(1 / 2) * ∑ j, c x j * (min (η x) (η (x + coordVec j)) ^ 2 *
        ((V (x + coordVec j) - V x) ^ 2 / (V x * V (x + coordVec j)))) +
        3 * ∑ j, c x j * (η (x + coordVec j) - η x) ^ 2) (fs_add (fs_cmul hX _) (fs_cmul hY _)) fun x => ?_
    · rw [h1, finsum_add_distrib (fs_cmul hX _) (fs_cmul hY _), ← mul_finsum, ← mul_finsum] at h2
      exact h2
    · dsimp only
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : η x = 0 ∧ η (x + coordVec j) = 0
      · simp [hφ, h.1, h.2]
      · have h' : η x ≠ 0 ∨ η (x + coordVec j) ≠ 0 := by tauto
        obtain ⟨pa, pb⟩ := hpos x j h'
        have := log_cacc_pt pa pb (hη0 x) (hη0 (x + coordVec j))
        have hcx := hc x j
        simp only [hφ]
        nlinarith [mul_le_mul_of_nonneg_left this hcx]
  linarith

/-! ### The bond increments of `(-log 2V)₊` -/

lemma log_sq_le (q : ℝ) (hq : 0 < q) : Real.log q ^ 2 ≤ (q - 1) ^ 2 / q := by
  set y := Real.log q / 2 with hy
  have hE := Real.exp_pos y
  have hq' : q = Real.exp y * Real.exp y := by
    rw [← Real.exp_add, hy, add_halves, Real.exp_log hq]
  have key : (q - 1) ^ 2 / q = (2 * Real.sinh y) ^ 2 := by
    rw [Real.sinh_eq, Real.exp_neg, hq']
    field_simp
  have hlog : Real.log q = 2 * y := by rw [hy]; ring
  rw [key, hlog, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_total 0 y with h | h
  · have := Real.self_le_sinh_iff.2 h
    nlinarith
  · have := Real.sinh_le_self_iff.2 h
    nlinarith

/-- The squared increment of `(-log 2V)₊` along a bond is at most `(∇V)²/(V_x V_y)`. -/
lemma sq_sub_negLog_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (max (-Real.log (2 * b)) 0 - max (-Real.log (2 * a)) 0) ^ 2 ≤ (b - a) ^ 2 / (a * b) := by
  have h1 : |max (-Real.log (2 * b)) 0 - max (-Real.log (2 * a)) 0| ≤ |Real.log (b / a)| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [Real.log_mul two_ne_zero hb.ne', Real.log_mul two_ne_zero ha.ne', Real.log_div hb.ne' ha.ne', ← abs_neg]
    ring_nf
  have h2 := log_sq_le (b / a) (div_pos hb ha)
  have e : (b / a - 1) ^ 2 / (b / a) = (b - a) ^ 2 / (a * b) := by
    field_simp
  rw [e] at h2
  exact (sq_le_sq.2 h1).trans h2

end QD.DelmotteOscillation
