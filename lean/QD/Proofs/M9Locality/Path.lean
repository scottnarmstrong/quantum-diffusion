module

public import QD.Proofs.M9Locality.Matrices
public import QD.Lib.CoordHerm
public import QD.Lib.Direction
public import QD.Lib.RangeOne
public import QD.Lib.Box
public import QD.Lib.CellAverage
public import QD.Defs.M9.Replacement
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma 14.10: the rotation of one group, the walk and the cells

"For each group rotate its Gaussian vector `w` to its independent copy `w'` along `w cos u + w' sin u`"
(proof of Lemma 14.10). The input along the rotation and the bound on its increments from three of its values; the walk
matrix of the cube and the averaging cells.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The coordinates of the group of `Q` rotated by the angle `u` towards the independent copy. -/
noncomputable def rotC (Q : Finset (Fin 3 → ℤ)) (u : ℝ) (v v' : CubeDirection Λ M → ℝ) : CubeDirection Λ M → ℝ :=
  fun ι => if (ι.root.site).1 ∈ Q then Real.cos u * v ι + Real.sin u * v' ι else v ι

lemma rotC_zero (Q : Finset (Fin 3 → ℤ)) (v v' : CubeDirection Λ M → ℝ) : rotC Q 0 v v' = v := by
  funext ι
  simp [rotC]

lemma rotC_half_pi (Q : Finset (Fin 3 → ℤ)) (v v' : CubeDirection Λ M → ℝ) :
    rotC Q (Real.pi / 2) v v' = replaceCoords Q v v' := by
  funext ι
  simp [rotC, replaceCoords]

lemma coordMatrix_rangeOne (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) : IsRangeOne (coordMatrix S v) :=
  QD.Lib.RangeOne.isRangeOne_sum_direction S v

lemma coordMatrix_add (S : Matrix Λ Λ ℝ) (v v' : CubeDirection Λ M → ℝ) :
    coordMatrix S (v + v') = coordMatrix S v + coordMatrix S v' := by
  simp only [coordMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

lemma coordMatrix_smul (S : Matrix Λ Λ ℝ) (a : ℝ) (v : CubeDirection Λ M → ℝ) :
    coordMatrix S (a • v) = (a : ℂ) • coordMatrix S v := by
  simp only [coordMatrix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

/-- The group part of a coordinate vector has entries only within distance one of the group. -/
lemma coordMatrix_group (S : Matrix Λ Λ ℝ) (Q : Finset (Fin 3 → ℤ)) (v : CubeDirection Λ M → ℝ) (p q : Λ × Fin M)
    (h : Far (fun p : Λ × Fin M => p.1.1) Q 1 p ∨ Far (fun p : Λ × Fin M => p.1.1) Q 1 q) :
    coordMatrix S (fun ι => if (ι.root.site).1 ∈ Q then v ι else 0) p q = 0 := by
  rw [coordMatrix, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun ι _ => ?_
  rw [Matrix.smul_apply]
  split_ifs with hQ
  swap
  · rw [Complex.ofReal_zero, zero_smul]
  have h0 : direction S ι p q = 0 := by
    by_contra hne
    have h1 := QD.Lib.MatrixNorms.direction_support S ι p q hne
    have close : ∀ x : Λ, (supDist (ι.root.site).1 x.1 : ℝ) ≤ 1 → (p.1 = x → ¬ Far (fun p : Λ × Fin M => p.1.1) Q 1 p) ∧
        (q.1 = x → ¬ Far (fun p : Λ × Fin M => p.1.1) Q 1 q) := by
      intro x hx
      refine ⟨fun e hf => ?_, fun e hf => ?_⟩
      · exact not_lt.2 hx (e ▸ hf _ hQ)
      · exact not_lt.2 hx (e ▸ hf _ hQ)
    have self : ∀ x : Λ, (supDist x.1 x.1 : ℝ) ≤ 1 := fun x => by
      rw [QD.Lib.Walk.supDist_self]; simp
    rcases hr : ι.root with x | b
    · rw [hr] at h1
      have hs : ι.root.site = x := by rw [hr]; rfl
      have c := close x (hs ▸ self x)
      exact h.elim (c.1 h1.1) (c.2 h1.2)
    · rw [hr] at h1
      have hs : ι.root.site = b.1.1 := by rw [hr]; rfl
      have hu : (supDist b.1.1.1 b.upper.1 : ℝ) ≤ 1 := by
        have : supDist b.1.1.1 b.upper.1 ≤ 1 := by
          refine Finset.sup_le fun i _ => ?_
          change (b.1.1.1 i - (b.1.1.1 + coordVec b.1.2) i).natAbs ≤ 1
          rw [Pi.add_apply]
          simp only [coordVec, Pi.single_apply]
          split_ifs <;> omega
        exact_mod_cast this
      have c0 := close b.1.1 (hs ▸ self b.1.1)
      have c1 := close b.upper (hs ▸ hu)
      rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact h.elim (c0.1 e1) (c1.2 e2)
      · exact h.elim (c1.1 e1) (c0.2 e2)
  rw [h0, smul_zero]

/-- The input along the rotation is a fixed part plus the cosine and sine combinations of the two group parts. -/
lemma coordMatrix_rot (S : Matrix Λ Λ ℝ) (Q : Finset (Fin 3 → ℤ)) (u : ℝ) (v v' : CubeDirection Λ M → ℝ) :
    coordMatrix S (rotC Q u v v') =
      coordMatrix S (fun ι => if (ι.root.site).1 ∈ Q then 0 else v ι) +
        (Real.cos u : ℂ) • coordMatrix S (fun ι => if (ι.root.site).1 ∈ Q then v ι else 0) +
        (Real.sin u : ℂ) • coordMatrix S (fun ι => if (ι.root.site).1 ∈ Q then v' ι else 0) := by
  rw [← coordMatrix_smul, ← coordMatrix_smul, ← coordMatrix_add, ← coordMatrix_add]
  refine congrArg _ (funext fun ι => ?_)
  simp only [rotC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- A bound on three values of `O + cos u a + sin u b` bounds `a` and `b`. -/
lemma norm_parts_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {O a b : E} {N : ℝ} (h0 : ‖O + a‖ ≤ N)
    (h1 : ‖O + ((√2 / 2 : ℝ) : ℂ) • a + ((√2 / 2 : ℝ) : ℂ) • b‖ ≤ N) (h2 : ‖O + b‖ ≤ N) :
    ‖a‖ ≤ 7 * N ∧ ‖b‖ ≤ 7 * N := by
  have hN : 0 ≤ N := (norm_nonneg _).trans h0
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hr1 : √2 ≤ 3 / 2 := by nlinarith
  have hr2 : 7 / 5 ≤ √2 := by nlinarith
  have hrC : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← sq, hr, Complex.ofReal_ofNat]
  have e : ((2 - √2 : ℝ) : ℂ) • O = (O + a) + (O + b) -
      (√2 : ℂ) • (O + ((√2 / 2 : ℝ) : ℂ) • a + ((√2 / 2 : ℝ) : ℂ) • b) := by
    have e1 : (√2 : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← mul_div_assoc, hrC, div_self two_ne_zero]
    rw [smul_add, smul_add, smul_smul, smul_smul, e1, one_smul, one_smul, Complex.ofReal_sub,
      Complex.ofReal_ofNat, sub_smul, two_smul]
    abel
  have hO : (2 - √2) * ‖O‖ ≤ (2 + √2) * N := by
    have h3 := congrArg (‖·‖) e
    simp only [norm_smul, Complex.norm_real] at h3
    rw [Real.norm_of_nonneg (by linarith)] at h3
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    have h4 := mul_le_mul_of_nonneg_left h1 hr0
    have h5 := (norm_add_le (O + a) (O + b)).trans (add_le_add h0 h2)
    linear_combination h4 + h5
  have hO6 : ‖O‖ ≤ 6 * N := by
    have h6 : (2 + √2) * N ≤ (2 - √2) * (6 * N) := by
      have : 0 ≤ (10 - 7 * √2) * N := mul_nonneg (by linarith [show √2 ≤ 10 / 7 by nlinarith]) hN
      linear_combination this
    exact le_of_mul_le_mul_left (hO.trans h6) (by linarith)
  have part : ∀ c : E, ‖O + c‖ ≤ N → ‖c‖ ≤ 7 * N := by
    intro c hc
    have := norm_sub_le (O + c) O
    rw [add_sub_cancel_left] at this
    linarith
  exact ⟨part a h0, part b h2⟩

/-- The increments of the input along the rotation, from its values at the angles `0`, `π/4`, `π/2`. -/
lemma rot_lipschitz (S : Matrix Λ Λ ℝ) (Q : Finset (Fin 3 → ℤ)) (v v' : CubeDirection Λ M → ℝ) {N : ℝ}
    (h0 : ‖coordMatrix S (rotC Q 0 v v')‖ ≤ N) (h1 : ‖coordMatrix S (rotC Q (Real.pi / 4) v v')‖ ≤ N)
    (h2 : ‖coordMatrix S (rotC Q (Real.pi / 2) v v')‖ ≤ N) (u u' : ℝ) :
    ‖coordMatrix S (rotC Q u' v v') - coordMatrix S (rotC Q u v v')‖ ≤ 14 * N * |u' - u| := by
  rw [coordMatrix_rot, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
    add_zero] at h0
  rw [coordMatrix_rot, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
  rw [coordMatrix_rot, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
    zero_smul, add_zero] at h2
  obtain ⟨ha, hb⟩ := norm_parts_le h0 h1 h2
  have hN : 0 ≤ N := (norm_nonneg _).trans h0
  have lip : ∀ f : ℝ → ℝ, LipschitzWith 1 f → ‖((f u' - f u : ℝ) : ℂ)‖ ≤ |u' - u| := by
    intro f hf
    have := hf.dist_le_mul u' u
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have e : ∀ (O a b : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (c c' d d' : ℝ),
      (O + (c' : ℂ) • a + (d' : ℂ) • b) - (O + (c : ℂ) • a + (d : ℂ) • b) =
        ((c' - c : ℝ) : ℂ) • a + ((d' - d : ℝ) : ℂ) • b := by
    intro O a b c c' d d'
    rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_smul, sub_smul]
    abel
  rw [coordMatrix_rot, coordMatrix_rot, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul (lip _ Real.lipschitzWith_cos) ha (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul (lip _ Real.lipschitzWith_sin) hb (norm_nonneg _) (abs_nonneg _))).trans (le_of_eq (by ring))

/-- Two inputs of the rotation differ only within distance one of the group. -/
lemma rot_near (S : Matrix Λ Λ ℝ) (Q : Finset (Fin 3 → ℤ)) (u u' : ℝ) (v v' : CubeDirection Λ M → ℝ) :
    Near (fun p : Λ × Fin M => p.1.1) Q 1 0
      (coordMatrix S (rotC Q u' v v') - coordMatrix S (rotC Q u v v')) := by
  intro p q h
  rw [coordMatrix_rot, coordMatrix_rot]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, coordMatrix_group S Q v p q h,
    coordMatrix_group S Q v' p q h, smul_zero, add_zero, sub_self, norm_zero, le_refl]

/-! ### The walk, the cells and the cube -/

lemma isWalk_walkMatrix (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    IsWalk (walkMatrix c Λ) where
  nonneg := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  symm := QD.Lib.Walk.walkMatrix_symm (cf := c)
  row := QD.Lib.Walk.walkMatrix_row_sum (cf := c)
  near := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero (cf := c)

lemma cells_band (𝒢 : Finpartition Λ) {q : ℝ} (h : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ q) :
    Band Subtype.val q 0 (cellAverage 𝒢) := by
  intro x y hxy
  rw [norm_le_zero_iff, cellAverage]
  refine ite_eq_right fun e => not_le.2 hxy (h _ (𝒢.part_mem.2 x.2) x.1 (𝒢.mem_part x.2) y.1 ?_)
  rw [e]
  exact 𝒢.mem_part y.2

lemma cells_bd (𝒢 : Finpartition Λ) : Bd 1 (cellAverage 𝒢) := by
  intro x y
  rw [cellAverage]
  split_ifs
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by
      exact_mod_cast Finset.card_pos.2 ⟨x.1, 𝒢.mem_part x.2⟩)
  · simp

end QD.M9Locality
