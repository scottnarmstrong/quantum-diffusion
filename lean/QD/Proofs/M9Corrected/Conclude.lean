module

public import QD.Proofs.M9Corrected.GridStep
public import QD.Lib.GridBoxCells
public import QD.Lib.MatrixBasics

/-!
# The first line of (14.26) on the new grid, and the antisymmetric part

proof of Lemma 14.16: "On the old grid with the current trace the relative error is at most
`𝖾_{j-1} + J_-^{-90} + CJ_-^{-0.1}` by Proposition 11.1 … The empirical estimate bounds the root mean square on both
grids. Apply Lemma 5.15 with `R = 3ℓ_J` and `h = J`, and Lemma 5.13, to obtain the first line" 
for the antisymmetric part.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M9Corrected

open QD.Lib.RealFactors

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cells of a grid of level `ℓ` lie in boxes with at most `3ℓ` sites per side. -/
lemma cells_sides_le {ℓ : ℕ} {𝒢 : Finpartition Λ} (h : IsGridOfLevel ℓ Λ 𝒢) :
    ∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ (3 * ℓ : ℕ) := by
  intro Q hQ
  obtain ⟨a, n, -, P, hP, hparts⟩ := h
  rw [hparts, Finset.mem_image] at hQ
  obtain ⟨I, hI, rfl⟩ := hQ
  have hIi : ∀ i, ∃ u v : ℤ, I i = Finset.Icc u v ∧ (I i).card ≤ 3 * ℓ := fun i => by
    obtain ⟨⟨u, v, he⟩, -, hup⟩ := hP i (I i) (Fintype.mem_piFinset.1 hI i)
    exact ⟨u, v, he, hup⟩
  choose u v huv hcard using hIi
  refine ⟨u, v, fun x hx => ?_, fun i => ?_⟩
  · rw [box, Finset.mem_Icc]
    have hx' := Fintype.mem_piFinset.1 hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hx' i
      rw [huv i, Finset.mem_Icc] at this
      exact this.1
    · have := hx' i
      rw [huv i, Finset.mem_Icc] at this
      exact this.2
  · have h1 := hcard i
    rw [huv i, Int.card_Icc] at h1
    have h2 : boxSide u v i ≤ (3 * ℓ : ℕ) := by
      rw [boxSide]
      omega
    exact_mod_cast h2

/-- **The relative error on the new grid.** -/
lemma rel_new (hMG : QD.M1Grid.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA : A < 2) :
    ∃ c₀ Cg : ℝ, 0 < c₀ ∧ 0 < Cg ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (𝒢₀ 𝒢 : Finpartition Λ) (E Jm J r u : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
      |E| ≤ A → 1 ≤ J → IsGridOfLevel (ellOf Jm) Λ 𝒢₀ → IsGridOfLevel (ellOf J) Λ 𝒢 → 0 < ellOf Jm →
      ellOf Jm ≤ ellOf J → (3 * ellOf J : ℝ) ≤ 6 * J →
      H.IsHermitian → IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g → (∀ x, 0 < (g x).im) →
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) →
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → rmsDeviation Q g (mscBoundary E) ≤ r) → 0 ≤ r →
      r / (√(4 - A ^ 2) / 2) ≤ c₀ → r / (√(4 - A ^ 2) / 2) ≤ 1 / 2 →
      relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢₀) (timeOf J) E g)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal u → 0 ≤ u →
      relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
          (realC (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
            realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g) ≤
        ENNReal.ofReal (u + Cg * (3 * ellOf J / J) * (2 * (r / (√(4 - A ^ 2) / 2))) * (1 + u)) := by
  obtain ⟨c₀, Cg, hc₀, hCg, hgb⟩ := grid_branch hMG hc0 hc12 (C₁ := 6) (by norm_num)
  refine ⟨c₀, Cg, hc₀, hCg, fun Λ hbox c hc hdeg M 𝒢₀ 𝒢 E Jm J r u H g hE hJ1 h𝒢₀ h𝒢 hell0 hellle hellJ hHerm hbr
    hpos hfac hrms hr hrc hr2 hrel hu => ?_⟩
  obtain ⟨hv0, -, hE4⟩ := msc_im_lower hE hA
  have hJ0 : 0 < J := by linarith
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hs1 : timeOf J < 1 := by
    have : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
    rw [← hsτ] at this
    linarith
  have hh : heightLength (1 - timeOf J) 0 = J := by
    rw [heightLength, timeOf, sub_sub_cancel, add_zero, ← Real.rpow_mul hJ0.le]
    norm_num
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hEb : -2 < E ∧ E < 2 := by
    have h1 := abs_le.1 hE
    constructor <;> linarith
  have hell1 : (1 : ℝ) ≤ ellOf Jm := by exact_mod_cast hell0
  have hR1 : (1 : ℝ) ≤ 3 * ellOf J := by
    have : (ellOf Jm : ℝ) ≤ ellOf J := by exact_mod_cast hellle
    linarith
  have hcell₀ : ∀ Q ∈ 𝒢₀.parts, rmsDeviation Q g (mscBoundary E) ≤ r := fun Q hQ =>
    hrms Q (𝒢₀.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hell0 h𝒢₀ hQ)
  have hcell : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r := by
    intro Q hQ
    obtain ⟨lo, hi, hlh, hQe, hside⟩ :=
      QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts (hell0.trans_le hellle) h𝒢 hQ
    refine hrms Q (𝒢.le hQ) ⟨lo, hi, hlh, hQe, fun i => le_trans ?_ (hside i)⟩
    exact_mod_cast hellle
  have hT₀ : ‖realT (cellAverage 𝒢₀) (timeOf J) E g - 1‖ ≤ r / (√(4 - A ^ 2) / 2) :=
    norm_realT_sub_one_le 𝒢₀ hs1 hE hA hr hcell₀
  have hT : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ r / (√(4 - A ^ 2) / 2) :=
    norm_realT_sub_one_le 𝒢 hs1 hE hA hr hcell
  have hsides₀ : ∀ Q ∈ 𝒢₀.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ 3 * ellOf J := by
    intro Q hQ
    obtain ⟨lo, hi, h1, h2⟩ := cells_sides_le h𝒢₀ Q hQ
    refine ⟨lo, hi, h1, fun i => (h2 i).trans ?_⟩
    have : (ellOf Jm : ℝ) ≤ ellOf J := by exact_mod_cast hellle
    push_cast
    linarith
  have hsides : ∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ 3 * ellOf J := by
    intro Q hQ
    obtain ⟨lo, hi, h1, h2⟩ := cells_sides_le h𝒢 Q hQ
    refine ⟨lo, hi, h1, fun i => (h2 i).trans ?_⟩
    push_cast
    exact le_rfl
  have hg := hgb Λ hbox c hc hdeg M 𝒢₀ 𝒢 E (timeOf J) (3 * ellOf J) H g
  dsimp only at hg
  rw [hh, hsτ] at hg
  have h1 := hg hs0 hs1 hEb.1 hEb.2 hHerm hbr hpos hfac hR1 hellJ hsides₀ hsides (hT₀.trans hrc) (hT.trans hrc)
  have hT1 : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ < 1 := by linarith
  rw [relNorm_real_eq_relError hc' hdeg 𝒢 hs1 hT1, hsτ]
  refine h1.trans ?_
  have hw0 : 0 ≤ Cg * (3 * ellOf J / J) * (‖realT (cellAverage 𝒢₀) (timeOf J) E g - 1‖ +
      ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖) := by positivity
  have hw : Cg * (3 * ellOf J / J) * (‖realT (cellAverage 𝒢₀) (timeOf J) E g - 1‖ +
      ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖) ≤ Cg * (3 * ellOf J / J) * (2 * (r / (√(4 - A ^ 2) / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ ≤ ENNReal.ofReal u + ENNReal.ofReal (Cg * (3 * ellOf J / J) * (2 * (r / (√(4 - A ^ 2) / 2)))) *
        (1 + ENNReal.ofReal u) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hu, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hu (by positivity)]

/-- **The antisymmetric part** from the comparison with the deterministic continuation. -/
lemma antisym_bound {n : Type*} [Fintype n] [DecidableEq n] {F Fc : Matrix n n ℂ} {e κ : ℝ} (hF : ‖F - Fc‖ ≤ e)
    (hc : ‖Fc - Fcᵀ‖ ≤ κ) : ‖F - Fᵀ‖ ≤ 2 * e + κ := by
  have e1 : F - Fᵀ = (F - Fc) + (Fc - Fcᵀ) + (Fc - F)ᵀ := by
    rw [Matrix.transpose_sub]
    abel
  rw [e1]
  have h3 : ‖(Fc - F)ᵀ‖ ≤ e := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (by rwa [norm_sub_rev])
  have := norm_add₃_le (a := F - Fc) (b := Fc - Fcᵀ) (c := (Fc - F)ᵀ)
  linarith

end QD.M9Corrected
