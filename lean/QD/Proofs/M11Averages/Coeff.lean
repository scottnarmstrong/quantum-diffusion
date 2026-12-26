module

public import QD.Lib.M11CorrectorFields.StatCorr

/-!
# Lemma 16.10: the entries of `a_J` are bounded (§16.1)

`0 ≤ ξᵗa_Jξ ≤ 2|ξ|²` (the minimum (16.3) of a nonnegative energy, at most the energy `≤ 2|ξ|²` of `(ξ, 0)`), hence
`|(a_J)_{jl}| ≤ 2`: the constant fields `a = a_Je_i` in `y = (B_Jp̃)_e - a` are bounded.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M11Averages

open QD.Lib.StatField QD.Lib.HomogStat QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {cstar Rmin Cp : ℝ}

lemma energy_nonneg (S : L2Setting P sol E J N cstar Rmin Cp) (ξ : Fin 3 → ℝ) (u : stGradClosure P)
    (w : Lp ℝ 2 P) :
    0 ≤ stEnergy P sol E J (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) := by
  have hF := S.l2_edgeScalarOf ξ (u := (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P)) (w := w)
  have h1 := S.form.coer _ hF
  have h2 : 0 ≤ stInner P (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) :=
    integral_nonneg fun ω => Finset.sum_nonneg fun c _ => mul_self_nonneg _
  have h3 : 0 < cstar / 2 := S.form.pos
  exact le_trans (mul_nonneg h3.le h2) h1

lemma coeffQuadJ_nonneg (S : L2Setting P sol E J N cstar Rmin Cp) (ξ : Fin 3 → ℝ) : 0 ≤ coeffQuadJ P sol E J ξ :=
  le_ciInf fun u => le_ciInf fun w => energy_nonneg S ξ u w

lemma coeffQuadJ_le (S : L2Setting P sol E J N cstar Rmin Cp) (ξ : Fin 3 → ℝ) :
    coeffQuadJ P sol E J ξ ≤ 2 * ∑ j, ξ j ^ 2 := by
  have := S.prob
  set F := edgeScalarOf ξ (((0 : stGradClosure P) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
    ((0 : Lp ℝ 2 P) : Input M → ℝ) with hFdef
  have hle : coeffQuadJ P sol E J ξ ≤ stEnergy P sol E J F := by
    refine (ciInf_le ⟨0, ?_⟩ (0 : stGradClosure P)).trans (ciInf_le ⟨0, ?_⟩ (0 : Lp ℝ 2 P))
    · rintro _ ⟨u, rfl⟩
      exact le_ciInf fun w => energy_nonneg S ξ u w
    · rintro _ ⟨w, rfl⟩
      exact energy_nonneg S ξ 0 w
  have hF : L2Field P F := S.l2_edgeScalarOf ξ
  have hb := S.form.bdd F hF
  have hst : stInner P F F = ∑ j, ξ j ^ 2 := by
    have hu : (((0 : stGradClosure P) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3)) =ᵐ[P] 0 := by
      rw [Submodule.coe_zero]
      exact Lp.coeFn_zero _ _ _
    have hw : ((0 : Lp ℝ 2 P) : Input M → ℝ) =ᵐ[P] 0 := Lp.coeFn_zero _ _ _
    rw [stInner, integral_congr_ae (g := fun _ => ∑ j, ξ j ^ 2) ?_]
    · simp
    · filter_upwards [hu, hw] with ω h1 h2
      simp only [hFdef, Fintype.sum_option, edgeScalarOf, h1, h2, Pi.zero_apply, WithLp.ofLp_zero, add_zero,
        mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have : stEnergy P sol E J F = bform sol E J P F F := rfl
  rw [this] at hle
  linarith

/-- **`|(a_J)_{jl}| ≤ 2`.** -/
lemma abs_entry_le (S : L2Setting P sol E J N cstar Rmin Cp) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCoeffMatrixJ P sol E J A) (j l : Fin 3) : |A j l| ≤ 2 := by
  have hq : ∀ ξ, 0 ≤ dotProduct ξ (A *ᵥ ξ) ∧ dotProduct ξ (A *ᵥ ξ) ≤ 2 * ∑ m, ξ m ^ 2 := fun ξ => by
    rw [hA.2 ξ]
    exact ⟨coeffQuadJ_nonneg S ξ, coeffQuadJ_le S ξ⟩
  have hsym : A l j = A j l := by
    have := congrFun (congrFun hA.1 j) l
    simpa [Matrix.transpose_apply] using this
  have e : ∀ s : ℝ, dotProduct (Pi.single j 1 + s • Pi.single l 1) (A *ᵥ (Pi.single j 1 + s • Pi.single l 1)) =
      A j j + 2 * s * A j l + s ^ 2 * A l l := fun s => by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, single_one_dotProduct, smul_eq_mul,
      Matrix.col_apply, hsym]
    ring
  have hjj : 0 ≤ A j j := by
    have := (hq (Pi.single j 1)).1
    simpa [Matrix.mulVec_single_one] using this
  have hll : 0 ≤ A l l := by
    have := (hq (Pi.single l 1)).1
    simpa [Matrix.mulVec_single_one] using this
  rcases eq_or_ne j l with rfl | hjl
  · have h := (hq (Pi.single j 1)).2
    have h1 : ∑ m, (Pi.single j 1 : Fin 3 → ℝ) m ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm]) (by simp)]
      simp
    rw [h1] at h
    simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] at h
    rw [abs_le]
    constructor <;> linarith
  · have hn : ∀ s : ℝ, ∑ m, (Pi.single j 1 + s • Pi.single l 1 : Fin 3 → ℝ) m ^ 2 = 1 + s ^ 2 := fun s => by
      have h : ∀ m, (Pi.single j 1 + s • Pi.single l 1 : Fin 3 → ℝ) m ^ 2 =
          (Pi.single j 1 : Fin 3 → ℝ) m ^ 2 + s ^ 2 * (Pi.single l 1 : Fin 3 → ℝ) m ^ 2 := fun m => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h0 : (Pi.single j 1 : Fin 3 → ℝ) m * (Pi.single l 1 : Fin 3 → ℝ) m = 0 := by
          by_cases hm : m = j
          · subst hm
            simp [hjl]
          · simp [hm]
        linear_combination (2 * s) * h0
      rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∀ i : Fin 3, ∑ m, (Pi.single i 1 : Fin 3 → ℝ) m ^ 2 = 1 := fun i => by
        rw [Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
        simp
      rw [h1, h1, mul_one]
    have hp := (hq (Pi.single j 1 + (1 : ℝ) • Pi.single l 1)).2
    have hm := (hq (Pi.single j 1 + (-1 : ℝ) • Pi.single l 1)).2
    rw [e, hn] at hp hm
    rw [abs_le]
    constructor <;> nlinarith
