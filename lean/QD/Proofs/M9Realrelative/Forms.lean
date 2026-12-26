module

public import QD.Statements.M1.M1Variational
public import QD.Lib.RealFactors
public import QD.Lib.RelNormForms
public import QD.Lib.Walk
public import QD.Lib.Cplx

/-!
# Lemma 14.22: from the energy form `ℰ_τ` to the form `𝒰`

Since `T` is close to the identity, `𝒰 ⪰ (1 - ‖T - 1‖)² ℰ_τ` (Lemma 5.11), so a bound of
the relative norm in `ℰ_τ` is a bound in `𝒰`. A point mass has positive form, so the coefficient of (14.37) is nonnegative.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal ComplexOrder

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `𝒰 ⪰ (4/5) ℰ_τ` as forms when the real transform is within `1/10` of the identity. -/
lemma form_lower (hvar : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {cf : Cond} (hc : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {𝒢 : Finpartition Λ} {s E : ℝ} (hs : s < 1)
    {g : Λ → ℂ} (hT : ‖realT (cellAverage 𝒢) s E g - 1‖ ≤ 1 / 10) (f : Λ → ℂ) :
    4 / 5 * (star f ⬝ᵥ (energyForm (walkMatrix cf Λ) (1 - s) 0 *ᵥ f)).re ≤
      (star f ⬝ᵥ (realU (walkMatrix cf Λ) (cellAverage 𝒢) s E g *ᵥ f)).re ∧
    0 ≤ (star f ⬝ᵥ (energyForm (walkMatrix cf Λ) (1 - s) 0 *ᵥ f)).re := by
  have hc' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hc x j)
  set T := realT (cellAverage 𝒢) s E g with hTdef
  have hτ : 0 < 1 - s := by linarith
  have hTu : IsUnit T := by
    have h1 := isUnit_one_sub_of_norm_lt_one (x := 1 - T) (by rw [norm_sub_rev]; linarith)
    rwa [sub_sub_cancel] at h1
  have hre := QD.Lib.RealFactors.realT_im_eq_zero 𝒢 s E g
  have hU := QD.Lib.RealFactors.realU_eq_refU hc' hdeg 𝒢 hs (g := g) (E := E) (by rw [← hTdef]; linarith)
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := (hvar cstar hc0 hc1 Λ hbox cf hc hdeg (1 - s) hτ).2 T hre hTu
  have hd : matOpNorm (T - 1) ≤ 1 / 10 := by rwa [matOpNorm, ← Matrix.cstar_norm_def]
  have hd0 : 0 ≤ matOpNorm (T - 1) := by
    rw [matOpNorm]
    exact norm_nonneg _
  have h1 := (hlow (hd.trans (by norm_num))).re_dotProduct_nonneg f
  rw [← hTdef] at hU
  rw [← hU, sub_mulVec, dotProduct_sub, map_sub, smul_mulVec, dotProduct_smul] at h1
  simp only [RCLike.re_to_complex, Complex.smul_re, smul_eq_mul] at h1
  have h2 : 0 ≤ (star f ⬝ᵥ (energyForm (walkMatrix cf Λ) (1 - s) 0 *ᵥ f)).re := by
    obtain ⟨-, -, -, -, hpsd, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := Λ) hc' hdeg
    have h3 := ((hvar cstar hc0 hc1 Λ hbox cf hc hdeg (1 - s) hτ).2 1 (fun x y => by
      rw [Matrix.one_apply]
      split_ifs <;> simp) isUnit_one).2.2.2.2.2.2.1
    simp only [sub_self, matOpNorm, map_zero, norm_zero, add_zero, one_pow, one_smul] at h3
    have h4 := ((hvar cstar hc0 hc1 Λ hbox cf hc hdeg (1 - s) hτ).2 1 (fun x y => by
      rw [Matrix.one_apply]
      split_ifs <;> simp) isUnit_one).2.2.2.1
    have h5 := (h3.add h4).re_dotProduct_nonneg f
    rwa [sub_add_cancel] at h5
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ h2) (sub_nonneg.1 h1), h2⟩
  have h6 : (9 / 10 : ℝ) ≤ 1 - matOpNorm (T - 1) := by linarith
  nlinarith

/-- A relative norm in `ℰ_τ` bounds the relative norm in `𝒰`. -/
lemma relNorm_le_of_form_lower {n : Type*} [Fintype n] {Φ Ψ Y : Matrix n n ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ f : n → ℂ, 4 / 5 * (star f ⬝ᵥ (Φ *ᵥ f)).re ≤ (star f ⬝ᵥ (Ψ *ᵥ f)).re)
    (hY : relNorm Φ Y ≤ ENNReal.ofReal e) : relNorm Ψ Y ≤ ENNReal.ofReal (2 * e) := by
  refine QD.Lib.RelNormForms.relNorm_le_of_norm_form_le (by linarith) fun f w => ?_
  refine (QD.Lib.RelNormForms.norm_form_le_of_relNorm_le he hY f w).trans ?_
  have hl : ∀ v : n → ℂ, QD.Lib.RelNormForms.formLen Φ v ≤ √(5 / 4) * QD.Lib.RelNormForms.formLen Ψ v := fun v => by
    unfold QD.Lib.RelNormForms.formLen
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [h v])
  have h54 : √(5 / 4 : ℝ) * √(5 / 4) = 5 / 4 := Real.mul_self_sqrt (by norm_num)
  have h1 := mul_le_mul (hl f) (hl w) (QD.Lib.RelNormForms.formLen_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (QD.Lib.RelNormForms.formLen_nonneg _ _))
  have h2 : 0 ≤ QD.Lib.RelNormForms.formLen Ψ f * QD.Lib.RelNormForms.formLen Ψ w :=
    mul_nonneg (QD.Lib.RelNormForms.formLen_nonneg _ _) (QD.Lib.RelNormForms.formLen_nonneg _ _)
  rw [mul_assoc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h1 he).trans ?_
  rw [mul_mul_mul_comm, h54]
  nlinarith

/-- A site of a cube of side at least `2` has a neighbour, along which the walk moves. -/
lemma exists_walk_neighbour {cstar : ℝ} (hc0 : 0 < cstar) {cf : Cond} (hc : ∀ x j, cstar ≤ cf x j) {a₀ : Fin 3 → ℤ} {n : ℕ}
    (hn : 2 ≤ n) (x : cube a₀ n) : ∃ y : cube a₀ n, y ≠ x ∧ 0 < walkMatrix cf (cube a₀ n) y x := by
  have hc' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hc x j)
  have hx := Finset.mem_Icc.1 x.2
  have h1 := hx.1 0
  have h2 := hx.2 0
  simp only at h1 h2
  have hmem : ∀ d : ℤ, a₀ 0 + 1 ≤ x.1 0 + d → x.1 0 + d ≤ a₀ 0 + n → x.1 + Pi.single 0 d ∈ cube a₀ n := by
    intro d hd1 hd2
    have h : ∀ i, a₀ i + 1 ≤ (x.1 + Pi.single 0 d : Fin 3 → ℤ) i ∧ (x.1 + Pi.single 0 d : Fin 3 → ℤ) i ≤ a₀ i + n := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Pi.add_apply, Pi.single_eq_same]
        exact ⟨hd1, hd2⟩
      · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact ⟨hx.1 i, hx.2 i⟩
    exact Finset.mem_Icc.2 ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hbond : ∀ u v : Fin 3 → ℤ, u = v + Pi.single 0 1 ∨ v = u + Pi.single 0 1 → 0 < cf.bond u v := by
    intro u v huv
    have hterm : ∀ j : Fin 3, 0 ≤ (if v = u + coordVec j then cf u j else 0) +
        (if u = v + coordVec j then cf v j else 0) := fun j => by
      refine add_nonneg ?_ ?_
      all_goals split_ifs; exacts [hc' _ _, le_rfl]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ (0 : Fin 3)))
    have e : coordVec 0 = (Pi.single 0 1 : Fin 3 → ℤ) := rfl
    rcases huv with h | h
    · refine add_pos_of_nonneg_of_pos ?_ ?_
      · split_ifs
        exacts [hc' _ _, le_rfl]
      · rw [ite_eq_left (by rw [e]; exact h)]
        exact hc0.trans_le (hc _ _)
    · refine add_pos_of_pos_of_nonneg ?_ ?_
      · rw [ite_eq_left (by rw [e]; exact h)]
        exact hc0.trans_le (hc _ _)
      · split_ifs
        exacts [hc' _ _, le_rfl]
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ a₀ 0 + 1 ≤ x.1 0 + d ∧ x.1 0 + d ≤ a₀ 0 + n := by
    by_cases h : x.1 0 + 1 ≤ a₀ 0 + n
    · exact ⟨1, Or.inl rfl, by omega, h⟩
    · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
  refine ⟨⟨_, hmem d hd1 hd2⟩, ?_, ?_⟩
  · intro h
    have h3 := congrFun (congrArg Subtype.val h) 0
    simp only [Pi.add_apply, Pi.single_eq_same] at h3
    omega
  · have hne : (⟨_, hmem d hd1 hd2⟩ : cube a₀ n) ≠ x := by
      intro h
      have h3 := congrFun (congrArg Subtype.val h) 0
      simp only [Pi.add_apply, Pi.single_eq_same] at h3
      omega
    rw [walkMatrix, ite_eq_right hne]
    refine hbond _ _ ?_
    rcases hd with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ?_
      change x.1 = x.1 + Pi.single 0 (-1) + Pi.single 0 1
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]

/-- The form `ℰ_τ` of a point mass is positive. -/
lemma energyForm_point_pos {cstar : ℝ} (hc0 : 0 < cstar) {cf : Cond} (hc : ∀ x j, cstar ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {a₀ : Fin 3 → ℤ} {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (x : cube a₀ n) :
    0 < (star (Pi.single x 1 : cube a₀ n → ℂ) ⬝ᵥ
      (energyForm (walkMatrix cf (cube a₀ n)) τ 0 *ᵥ Pi.single x 1)).re := by
  have hc' : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, -, -, hpsd, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := cube a₀ n) hc' hdeg
  obtain ⟨y, hyx, hpos⟩ := exists_walk_neighbour hc0 hc hn x
  set S := walkMatrix cf (cube a₀ n) with hS
  set A : Matrix (cube a₀ n) (cube a₀ n) ℂ := 1 - cplx S with hA
  set B := A + (τ : ℂ) • (1 : Matrix (cube a₀ n) (cube a₀ n) ℂ) with hB
  set δ : cube a₀ n → ℂ := Pi.single x 1 with hδ
  have hBpd : B.PosDef := by
    refine Matrix.PosDef.posSemidef_add hpsd ?_
    exact Matrix.PosDef.smul Matrix.PosDef.one (Complex.zero_lt_real.2 hτ)
  set w := B⁻¹ *ᵥ δ with hw
  have hBw : B *ᵥ w = δ := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hBpd.isUnit), one_mulVec]
  have hBw' : A *ᵥ w + (τ : ℂ) • w = δ := by
    rw [← hBw, hB, add_mulVec, smul_mulVec, one_mulVec]
  have hE : energyForm S τ 0 *ᵥ δ = A *ᵥ w := by
    rw [energyForm, Complex.ofReal_zero, zero_smul, add_zero, zero_add, ← mulVec_mulVec, ← hA, ← hB, ← hw]
  have hsplit : star δ ⬝ᵥ (A *ᵥ w) = star (A *ᵥ w) ⬝ᵥ (A *ᵥ w) + (τ : ℂ) * (star w ⬝ᵥ (A *ᵥ w)) := by
    conv_lhs => rw [← hBw']
    rw [star_add, star_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  have hne : A *ᵥ w ≠ 0 := by
    intro h0
    have h1 : A *ᵥ δ = 0 := by
      rw [h0, zero_add] at hBw'
      rw [← hBw', mulVec_smul, h0, smul_zero]
    have h2 := congrFun h1 y
    rw [hδ, mulVec_single_one, Pi.zero_apply, col_apply, hA, Matrix.sub_apply, Matrix.one_apply_ne hyx, zero_sub,
      neg_eq_zero, cplx, map_apply] at h2
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h2)
  have h3 : 0 < (star (A *ᵥ w) ⬝ᵥ (A *ᵥ w)).re := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [dotProduct, Complex.re_sum]
    have h4 : ∀ j, 0 ≤ (star (A *ᵥ w) j * (A *ᵥ w) j).re := fun j => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    refine Finset.sum_pos' (fun j _ => h4 j) ⟨i, Finset.mem_univ _, ?_⟩
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hi
  have h5 := hpsd.re_dotProduct_nonneg w
  rw [RCLike.re_to_complex] at h5
  rw [hE, hsplit, Complex.add_re, Complex.re_ofReal_mul]
  exact add_pos_of_pos_of_nonneg h3 (mul_nonneg hτ.le h5)

end QD.M9Realrelative
