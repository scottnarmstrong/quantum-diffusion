module

public import QD.Lib.WalkOps
public import QD.Lib.Box
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The walk as an averaging operator, balls, and summation by parts

* `walk_nonneg`, `sum_walk`, `op_mono`, `op_affine`: under (C3), `S_x·` is a probability on the unit box about `x`.
* `max_sub_le_op`, `negLog_le_op`: `(w - k)₊` of a subharmonic `w`, and `(-log (2V))₊` of a positive harmonic `V`, are
  subharmonic (Jensen).
* `mem_ball`: the `ℓ^∞` ball `{z : |x - z|_∞ ≤ n}` is a box; `supDist_add_le`, `supDist_le_add`: a bond changes the distance
  by at most one.
* `finsum_mul_op_sub`: `∑_x φ_x (S v - v)_x = - ∑_x ∑_j c_{x,x+e_j} (φ(x+e_j) - φ x)(v(x+e_j) - v x)` for finitely supported `φ`.
-/

@[expose] public section

open Function QD.Lib.WalkOps

namespace QD.DelmotteOscillation

variable {c : Cond}

/-- Under (C3) the entries of `S` are nonnegative. -/
lemma walk_nonneg (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x z : Site) : 0 ≤ walk c x z := by
  rw [walk_eq]
  refine add_nonneg ?_ (Finset.sum_nonneg fun j _ => add_nonneg ?_ ?_)
  · split_ifs
    · linarith [hdeg x]
    · exact le_rfl
  · split_ifs
    · exact hc _ _
    · exact le_rfl
  · split_ifs
    · exact hc _ _
    · exact le_rfl

/-- `S` maps constants to themselves. -/
lemma op_const (c : Cond) (a : ℝ) (x : Site) : op c (fun _ => a) x = a := by
  simp only [op, Cond.degree, ← add_mul, ← Finset.sum_mul]
  ring

/-- The rows of `S` sum to one over the unit box. -/
lemma sum_walk (c : Cond) (x : Site) : ∑ z ∈ box (x - 1) (x + 1), walk c x z = 1 := by
  have h := box_sum_walk c (fun _ => (1 : ℝ)) x
  simp only [mul_one] at h
  rw [h, op_const]

/-- `S` is monotone. -/
lemma op_mono (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {f g : Site → ℝ} (h : ∀ z, f z ≤ g z)
    (x : Site) : op c f x ≤ op c g x := by
  rw [← box_sum_walk, ← box_sum_walk]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (walk_nonneg hc hdeg x z)

/-- `S` commutes with affine maps. -/
lemma op_affine (c : Cond) (f : Site → ℝ) (a b : ℝ) (x : Site) :
    op c (fun z => a * f z + b) x = a * op c f x + b := by
  rw [← box_sum_walk, ← box_sum_walk]
  have e : ∀ z, walk c x z * (a * f z + b) = a * (walk c x z * f z) + b * walk c x z := fun z => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_walk, mul_one]

/-- `(w - k)₊` is subharmonic where `w` is. -/
lemma max_sub_le_op (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {w : Site → ℝ} {y : Site}
    (hw : w y ≤ op c w y) (k : ℝ) : max (w y - k) 0 ≤ op c (fun z => max (w z - k) 0) y := by
  refine max_le ?_ (op_nonneg hc hdeg (fun z => le_max_right _ _) y)
  have h1 := op_mono hc hdeg (f := fun z => 1 * w z + -k) (g := fun z => max (w z - k) 0)
    (fun z => by simp only [one_mul, ← sub_eq_add_neg]; exact le_max_left _ _) y
  rw [op_affine, one_mul] at h1
  linarith

/-- Jensen: `(-log (2V))₊` is subharmonic where `V` is harmonic and positive on the unit box. -/
lemma negLog_le_op (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {V : Site → ℝ} {y : Site}
    (hV : op c V y = V y) (hpos : ∀ z ∈ box (y - 1) (y + 1), 0 < V z) :
    max (-Real.log (2 * V y)) 0 ≤ op c (fun z => max (-Real.log (2 * V z)) 0) y := by
  refine max_le ?_ (op_nonneg hc hdeg (fun z => le_max_right _ _) y)
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := box (y - 1) (y + 1)) (w := walk c y)
    (p := fun z => 2 * V z) (fun z _ => walk_nonneg hc hdeg y z) (sum_walk c y)
    (fun z hz => Set.mem_Ioi.2 (mul_pos two_pos (hpos z hz)))
  simp only [smul_eq_mul] at hJ
  have e : ∑ z ∈ box (y - 1) (y + 1), walk c y z * (2 * V z) = 2 * V y := by
    simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, box_sum_walk, hV]
  rw [e] at hJ
  have h2 : -Real.log (2 * V y) ≤ op c (fun z => -Real.log (2 * V z)) y := by
    rw [← box_sum_walk]
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  exact h2.trans (op_mono hc hdeg (fun z => le_max_left _ _) y)

/-- The `ℓ^∞` ball of radius `n` about `x` is a box. -/
lemma mem_ball (x z : Site) (n : ℕ) :
    z ∈ box (fun i => x i - n) (fun i => x i + n) ↔ supDist x z ≤ n := by
  rw [QD.Lib.Box.mem_box_iff, supDist, Finset.sup_le_iff]
  refine ⟨fun h i _ => ?_, fun h i => ?_⟩
  · have := h i
    omega
  · have := h i (Finset.mem_univ _)
    omega

lemma natAbs_le_supDist (x z : Site) (i : Fin 3) : (x i - z i).natAbs ≤ supDist x z :=
  Finset.le_sup (f := fun i => (x i - z i).natAbs) (Finset.mem_univ i)

/-- Moving along a bond increases the distance by at most one. -/
lemma supDist_add_le (x z : Site) (j : Fin 3) : supDist x (z + coordVec j) ≤ supDist x z + 1 := by
  refine Finset.sup_le fun i _ => ?_
  have h := natAbs_le_supDist x z i
  simp only [Pi.add_apply, coordVec_apply]
  split_ifs <;> omega

/-- Moving along a bond decreases the distance by at most one. -/
lemma supDist_le_add (x z : Site) (j : Fin 3) : supDist x z ≤ supDist x (z + coordVec j) + 1 := by
  refine Finset.sup_le fun i _ => ?_
  have h := natAbs_le_supDist x (z + coordVec j) i
  simp only [Pi.add_apply, coordVec_apply] at h
  split_ifs at h <;> omega

/-- The two distances along a bond differ by at most one (as reals). -/
lemma abs_supDist_sub_le (x z : Site) (j : Fin 3) :
    |(supDist x (z + coordVec j) : ℝ) - supDist x z| ≤ 1 := by
  have h1 := supDist_add_le x z j
  have h2 := supDist_le_add x z j
  rw [abs_le]
  constructor
  · have : (supDist x z : ℝ) ≤ supDist x (z + coordVec j) + 1 := by exact_mod_cast h2
    linarith
  · have : (supDist x (z + coordVec j) : ℝ) ≤ supDist x z + 1 := by exact_mod_cast h1
    linarith

/-- The unit box about a point of the ball of radius `n` lies in the ball of radius `n + 1`. -/
lemma supDist_le_of_mem_unit (x y z : Site) (hz : z ∈ box (y - 1) (y + 1)) : supDist x z ≤ supDist x y + 1 := by
  rw [QD.Lib.Box.mem_box_iff] at hz
  refine Finset.sup_le fun i _ => ?_
  have h := natAbs_le_supDist x y i
  have := hz i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at this
  omega

/-- Summation by parts against a finitely supported function. -/
lemma finsum_mul_op_sub (c : Cond) {φ : Site → ℝ} (hφ : φ.HasFiniteSupport) (v : Site → ℝ) :
    ∑ᶠ x, φ x * (op c v x - v x) =
      -∑ᶠ x, ∑ j, c x j * ((φ (x + coordVec j) - φ x) * (v (x + coordVec j) - v x)) := by
  set e := coordVec
  have hA : ∀ j, (fun x => c x j * φ x * (v (x + e j) - v x)).HasFiniteSupport := fun j =>
    ((hφ.mul_right (fun x => c x j)).mul_left (fun x => v (x + e j) - v x))
  have hB : ∀ j, (fun x => c (x - e j) j * φ x * (v (x - e j) - v x)).HasFiniteSupport := fun j =>
    ((hφ.mul_right (fun x => c (x - e j) j)).mul_left (fun x => v (x - e j) - v x))
  have hC : ∀ j, (fun x => c x j * φ (x + e j) * (v x - v (x + e j))).HasFiniteSupport := fun j =>
    (((fs_shift hφ (e j)).mul_right (fun x => c x j)).mul_left (fun x => v x - v (x + e j)))
  have hpt : ∀ x, φ x * (op c v x - v x) =
      ∑ j, (c x j * φ x * (v (x + e j) - v x) + c (x - e j) j * φ x * (v (x - e j) - v x)) := by
    intro x
    simp only [op, Cond.degree, Fin.sum_univ_three, e]
    ring
  have hshift : ∀ j, ∑ᶠ x, c (x - e j) j * φ x * (v (x - e j) - v x) =
      ∑ᶠ x, c x j * φ (x + e j) * (v x - v (x + e j)) := by
    intro j
    rw [← finsum_shift (fun x => c (x - e j) j * φ x * (v (x - e j) - v x)) (e j)]
    simp
  simp_rw [hpt]
  rw [finsum_sum_comm _ _ (fun j _ => fs_add (hA j) (hB j))]
  simp_rw [finsum_add_distrib (hA _) (hB _), hshift]
  have hD : ∀ j, (fun x => c x j * ((φ (x + e j) - φ x) * (v (x + e j) - v x))).HasFiniteSupport := fun j =>
    ((fs_sub (fs_shift hφ (e j)) hφ).mul_left (fun x => v (x + e j) - v x)).mul_right (fun x => c x j)
  rw [finsum_sum_comm _ _ (fun j _ => hD j), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← finsum_add_distrib (hA j) (hC j), ← finsum_neg_distrib]
  exact finsum_congr fun x => by ring

end QD.DelmotteOscillation
