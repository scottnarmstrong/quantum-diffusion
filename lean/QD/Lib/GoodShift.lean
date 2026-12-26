module

public import QD.Lib.ResolventLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Translates of good lattice matrices

The set of matrices on which the infinite-volume resolvent is defined (`QD.Lib.ResolventLimit.Good`) is invariant under the
translation `h_{ab} ↦ h_{a+v,b+v}` of both sites.
-/

@[expose] public section

namespace QD.Lib.GoodShift

variable {M : ℕ} {h : Mat M}

/-- The sup distance to the origin after a translation. -/
lemma supDist_translate_le (x v : Site) : supDist (x + v) 0 ≤ supDist x 0 + supDist v 0 := by
  refine Finset.sup_le fun i _ => ?_
  have h1 : (x i - (0 : Site) i).natAbs ≤ supDist x 0 :=
    Finset.le_sup (f := fun i => (x i - (0 : Site) i).natAbs) (Finset.mem_univ i)
  have h2 : (v i - (0 : Site) i).natAbs ≤ supDist v 0 :=
    Finset.le_sup (f := fun i => (v i - (0 : Site) i).natAbs) (Finset.mem_univ i)
  simp only [Pi.zero_apply, sub_zero] at h1 h2
  simp only [Pi.zero_apply, sub_zero, Pi.add_apply]
  omega

/-- **The good set is translation invariant**: with `g_{ab} = h_{a+v,b+v}`, `h` good implies `g` good. -/
lemma good_translate (g : QD.Lib.ResolventLimit.Good h) (v : Site) :
    QD.Lib.ResolventLimit.Good (M := M) fun a b => h (a.1 + v, a.2) (b.1 + v, b.2) := by
  obtain ⟨n, hn⟩ := g.growth
  refine ⟨fun a b => g.herm _ _, fun a b hab => g.star _ _ fun k => hab ?_,
    n * (1 + supDist v 0), fun a b => (hn _ _).trans ?_⟩
  · simp only [QD.Lib.LatticeSupport.starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at k ⊢
    rcases k with k | ⟨j, k⟩ | ⟨j, k⟩
    · exact Or.inl (add_right_cancel k)
    · rw [add_right_comm] at k
      exact Or.inr (Or.inl ⟨j, add_right_cancel k⟩)
    · rw [add_sub_right_comm] at k
      exact Or.inr (Or.inr ⟨j, add_right_cancel k⟩)
  set d : ℝ := max 1 (supDist a.1 0 : ℝ) with hd
  set e : ℝ := (supDist v 0 : ℝ) with he
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have hd1 : 1 ≤ d := le_max_left _ _
  have h3 : 1 ≤ Real.log (2 + d) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num; linarith only [hd1])
  have h4 : max 1 (supDist (a.1 + v) 0 : ℝ) ≤ d + e := by
    refine max_le (by linarith) ?_
    have k : (supDist (a.1 + v) 0 : ℝ) ≤ (supDist a.1 0 : ℝ) + e := by
      have k0 := (Nat.cast_le (α := ℝ)).2 (supDist_translate_le a.1 v)
      rwa [Nat.cast_add] at k0
    exact k.trans (add_le_add (le_max_right _ _) le_rfl)
  have h5 : Real.log (2 + max 1 (supDist (a.1 + v) 0 : ℝ)) ≤ (1 + e) * Real.log (2 + d) := by
    have h6 : 2 + max 1 (supDist (a.1 + v) 0 : ℝ) ≤ (2 + d) * (1 + e) := by
      have : 0 ≤ e * (1 + d) := mul_nonneg he0 (by linarith)
      nlinarith only [h4, this, he0]
    have hpos : 0 < 2 + max 1 (supDist (a.1 + v) 0 : ℝ) :=
      add_pos_of_pos_of_nonneg two_pos (zero_le_one.trans (le_max_left _ _))
    refine (Real.log_le_log hpos h6).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    have h7 : Real.log (1 + e) ≤ e := by
      have k := Real.log_le_sub_one_of_pos (show 0 < 1 + e by positivity)
      linarith
    have h8 : e ≤ e * Real.log (2 + d) := le_mul_of_one_le_right he0 h3
    linarith
  have h9 : √(Real.log (2 + max 1 (supDist (a.1 + v) 0 : ℝ))) ≤ (1 + e) * √(Real.log (2 + d)) := by
    refine (Real.sqrt_le_sqrt h5).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [he0, sq_nonneg e]
  change (n : ℝ) * √(Real.log (2 + max 1 (supDist (a.1 + v) 0 : ℝ))) ≤ ((n * (1 + supDist v 0) : ℕ) : ℝ) * √(Real.log (2 + d))
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)

end QD.Lib.GoodShift
