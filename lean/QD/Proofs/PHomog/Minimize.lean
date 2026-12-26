module

public import QD.Proofs.PHomog.QuadMin
public import QD.Lib.HomogStat

/-!
# Proposition 16.1: the minimum (16.3) is attained (proof of Proposition 16.1)

Under coercivity, boundedness and symmetry of the stationary form (the bounds (16.18) on the stationary space), the form
`β((ξ, u, w), (ξ', u', w')) = ⟨(ξ + u, w), B_J (ξ' + u', w')⟩_st` is a symmetric bilinear form on `ℝ³ × (closure of gradients) × L²`
satisfying the Cauchy–Schwarz inequality. A minimizing sequence is Cauchy by the parallelogram law ("By coercivity the unique
minimizer"), its limit is a minimizer, and the minimizers are exactly the critical points (vanishing first variation).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c : ℝ}

/-- The parameters `(ξ, u, w)` of the fields `(ξ + u, w)`. -/
abbrev Dom (P : Measure (Input M)) : Type :=
  (Fin 3 → ℝ) × (stGradClosure P × Lp ℝ 2 P)

/-- The field `(ξ + u, w)` of the parameters `(ξ, u, w)`. -/
noncomputable def psi (x : Dom P) : Input M → Option (Fin 3) → ℝ :=
  fieldOf x.1 (x.2.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) x.2.2

lemma psi_add (x y : Dom P) : psi (x + y) =ᵐ[P] psi x + psi y := by
  simp only [psi, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
  exact fieldOf_add _ _ _ _ _ _

lemma psi_smul (t : ℝ) (x : Dom P) : psi (t • x) =ᵐ[P] t • psi x := by
  simp only [psi, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
  exact fieldOf_smul _ _ _ _

variable [IsProbabilityMeasure P]

lemma l2_psi (x : Dom P) : L2Field P (psi x) :=
  L2Field.fieldOf _ _ _

/-- The bilinear form `β(x, y) = ⟨ψ x, B_J ψ y⟩_st`. -/
noncomputable def beta (hF : FormSetting P sol E J N c) : LinearMap.BilinForm ℝ (Dom P) :=
  LinearMap.mk₂ ℝ (fun x y => bform sol E J P (psi x) (psi y))
    (fun x x' y => by
      rw [bform_congr hF.toRowSetting (psi_add x x') (EventuallyEq.refl _ _),
        bform_add_left hF.toRowSetting (l2_psi x) (l2_psi x') (l2_psi y)])
    (fun t x y => by rw [bform_congr hF.toRowSetting (psi_smul t x) (EventuallyEq.refl _ _), bform_smul_left, smul_eq_mul])
    (fun x y y' => by
      rw [bform_congr hF.toRowSetting (EventuallyEq.refl _ _) (psi_add y y'),
        bform_add_right hF.toRowSetting (l2_psi x) (l2_psi y) (l2_psi y')])
    (fun t x y => by
      rw [bform_congr hF.toRowSetting (EventuallyEq.refl _ _) (psi_smul t y), bform_smul_right hF.toRowSetting, smul_eq_mul])

variable (hF : FormSetting P sol E J N c)
include hF

lemma beta_apply (x y : Dom P) : beta hF x y = bform sol E J P (psi x) (psi y) :=
  rfl

lemma beta_symm (x y : Dom P) : beta hF x y = beta hF y x :=
  hF.symm _ _ (l2_psi x) (l2_psi y)

lemma beta_coer (x : Dom P) : c * stInner P (psi x) (psi x) ≤ beta hF x x :=
  hF.coer _ (l2_psi x)

lemma beta_bdd (x : Dom P) : beta hF x x ≤ 2 * stInner P (psi x) (psi x) :=
  hF.bdd _ (l2_psi x)

lemma beta_nonneg (x : Dom P) : 0 ≤ beta hF x x :=
  (mul_nonneg hF.pos.le (stInner_self_nonneg _)).trans (beta_coer hF x)

omit hF [IsProbabilityMeasure P] in
/-- `‖ψ(0, u, w)‖_st² = ‖u‖² + ‖w‖²`. -/
lemma stInner_psi_zero (h : stGradClosure P × Lp ℝ 2 P) :
    stInner P (psi ((0, h) : Dom P)) (psi ((0, h) : Dom P)) = ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 :=
  stInner_fieldOf_zero _ _

/-- `β` is nonnegative, symmetric, coercive and bounded in the variables `(u, w)`. -/
lemma quadSetting : QuadSetting (beta hF) (c / 2) 4 where
  symm := beta_symm hF
  nonneg := beta_nonneg hF
  pos := half_pos hF.pos
  coer h := by
    have h1 := beta_coer hF ((0, h) : Dom P)
    rw [stInner_psi_zero] at h1
    have h2 : ‖h‖ ^ 2 ≤ ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖h.1‖ ‖h.2‖ with hl | hl
      · rw [max_eq_right hl]
        nlinarith [sq_nonneg ‖h.1‖]
      · rw [max_eq_left hl]
        nlinarith [sq_nonneg ‖h.2‖]
    nlinarith [hF.pos, sq_nonneg ‖h‖]
  bdd h := by
    have h1 := beta_bdd hF ((0, h) : Dom P)
    rw [stInner_psi_zero] at h1
    have h2 := norm_fst_le h
    have h3 := norm_snd_le h
    have h4 : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : ‖h.2‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    linarith

/-! ### The infimum of (16.3) -/

lemma inner_bddBelow (ξ : Fin 3 → ℝ) (u : stGradClosure P) :
    BddBelow (Set.range fun w : Lp ℝ 2 P => beta hF (ξ, (u, w)) (ξ, (u, w))) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; exact beta_nonneg hF _⟩

lemma outer_bddBelow (ξ : Fin 3 → ℝ) :
    BddBelow (Set.range fun u : stGradClosure P => ⨅ w : Lp ℝ 2 P, beta hF (ξ, (u, w)) (ξ, (u, w))) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact le_ciInf fun w => beta_nonneg hF _⟩

lemma coeffQuadJ_le (ξ : Fin 3 → ℝ) (h : stGradClosure P × Lp ℝ 2 P) :
    coeffQuadJ P sol E J ξ ≤ beta hF (ξ, h) (ξ, h) :=
  (ciInf_le (outer_bddBelow hF ξ) h.1).trans (ciInf_le (inner_bddBelow hF ξ h.1) h.2)

lemma le_coeffQuadJ (ξ : Fin 3 → ℝ) {a : ℝ} (ha : ∀ h : stGradClosure P × Lp ℝ 2 P, a ≤ beta hF (ξ, h) (ξ, h)) :
    a ≤ coeffQuadJ P sol E J ξ :=
  le_ciInf fun u => le_ciInf fun w => ha (u, w)

/-- The parameters of a minimizer of (16.3) in direction `ξ`. -/
def IsMin (ξ : Fin 3 → ℝ) (h : stGradClosure P × Lp ℝ 2 P) : Prop :=
  ∀ h' : stGradClosure P × Lp ℝ 2 P, beta hF (ξ, h) (ξ, h) ≤ beta hF (ξ, h') (ξ, h')

lemma coeffQuadJ_eq {ξ : Fin 3 → ℝ} {h : stGradClosure P × Lp ℝ 2 P} (hm : IsMin hF ξ h) :
    coeffQuadJ P sol E J ξ = beta hF (ξ, h) (ξ, h) :=
  le_antisymm (coeffQuadJ_le hF ξ h) (le_coeffQuadJ hF ξ hm)

lemma isCoeffMinimizer_iff (ξ : Fin 3 → ℝ) (u : stGradClosure P) (w : Lp ℝ 2 P) :
    IsCoeffMinimizer P sol E J ξ u w ↔ IsMin hF ξ (u, w) := by
  constructor
  · intro h h'
    have e : beta hF (ξ, (u, w)) (ξ, (u, w)) = coeffQuadJ P sol E J ξ := h
    rw [e]
    exact coeffQuadJ_le hF ξ h'
  · intro hm
    exact (coeffQuadJ_eq hF hm).symm

/-! ### Existence of a minimizer -/

/-- **The minimum of (16.3) is attained.** -/
theorem exists_isMin (ξ : Fin 3 → ℝ) : ∃ h, IsMin hF ξ h :=
  (quadSetting hF).exists_min ξ

/-! ### Minimizers are the critical points -/

/-- A minimizer has vanishing first variation. -/
lemma isMin_crit {ξ : Fin 3 → ℝ} {h : stGradClosure P × Lp ℝ 2 P} (hm : IsMin hF ξ h)
    (k : stGradClosure P × Lp ℝ 2 P) : beta hF (ξ, h) (0, k) = 0 :=
  (quadSetting hF).crit hm k

/-- A critical point is a minimizer. -/
lemma isMin_of_crit {ξ : Fin 3 → ℝ} {h : stGradClosure P × Lp ℝ 2 P}
    (hc : ∀ k : stGradClosure P × Lp ℝ 2 P, beta hF (ξ, h) (0, k) = 0) : IsMin hF ξ h :=
  (quadSetting hF).min_of_crit hc

end QD.PHomog
