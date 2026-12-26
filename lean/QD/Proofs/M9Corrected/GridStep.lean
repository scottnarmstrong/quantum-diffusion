module

public import QD.Statements.M1.M1Grid
public import QD.Lib.RealFactors

/-!
# Lemma 5.15 at a positive branch

proof of Lemma 14.16: "Apply Lemma 5.15 with `R = 3ℓ_J` and `h = J`". The real conjugate pair of a positive
branch is `(Im g, X⁺)`: `X⁺` has nonnegative real entries and the pair satisfies the Ward identities.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M9Corrected

/-- **Lemma 5.15 for the real transform of a positive branch on two grids.** -/
lemma grid_branch (hMG : QD.M1Grid.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (𝒢 𝒢' : Finpartition Λ) (E s R : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
      let S := walkMatrix c Λ
      let G := shiftedResolvent H S s (E : ℂ) g
      let T := realT (cellAverage 𝒢) s E g
      let T' := realT (cellAverage 𝒢') s E g
      0 ≤ s → s < 1 → -2 < E → E < 2 → H.IsHermitian → IsPositiveBranch H S s E g → (∀ x, 0 < (g x).im) →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) →
      1 ≤ R → R ≤ C₁ * heightLength (1 - s) 0 →
      (∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R) →
      (∀ Q ∈ 𝒢'.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R) →
      ‖T - 1‖ ≤ c₀ → ‖T' - 1‖ ≤ c₀ →
      relError S (1 - s) T' (twoRes G Gᴴ) ≤ relError S (1 - s) T (twoRes G Gᴴ) +
        ENNReal.ofReal (C * (R / heightLength (1 - s) 0) * (‖T - 1‖ + ‖T' - 1‖)) *
          (1 + relError S (1 - s) T (twoRes G Gᴴ)) := by
  obtain ⟨c₀, C, hc₀, hC, hgrid⟩ := hMG cstar hc0 hc12 C₁ hC₁
  refine ⟨c₀, C, hc₀, hC, fun Λ hbox c hc hdeg M 𝒢 𝒢' E s R H g => ?_⟩
  intro S G T T' hs0 hs1 hE1 hE2 hHerm hbr hpos hfac hR1 hRh h𝒢 h𝒢' hT hT'
  set X : Matrix Λ Λ ℝ := fun x y => (twoRes G Gᴴ x y).re with hXdef
  have hXv : ∀ x y, twoRes G Gᴴ x y = (((M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 : ℝ) : ℂ) :=
    QD.Lib.Resolvent.twoRes_conjTranspose G
  have hXc : cplx X = twoRes G Gᴴ := by
    ext x y
    rw [cplx, Matrix.map_apply, hXdef]
    simp only
    rw [hXv, Complex.ofReal_re]
  have hX0 : ∀ x y, 0 ≤ X x y := by
    intro x y
    rw [hXdef]
    simp only
    rw [hXv, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hward := QD.Lib.Smooth.ward_pair hHerm hbr
  change WardPair S (1 - s) 0 (fun x => (((g x).im : ℝ) : ℂ)) (twoRes G Gᴴ) at hward
  rw [← hXc] at hward
  have hTeq : transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) = T :=
    (QD.Lib.RealTEq.realT_eq _ s E g).symm
  have hTeq' : transformT (cellAverage 𝒢') (1 - s) 0 (vStarReal E : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) = T' :=
    (QD.Lib.RealTEq.realT_eq _ s E g).symm
  have h := (hgrid Λ hbox c hc hdeg).2 E hE1 hE2 s hs0 hs1 (fun x => (g x).im) X hpos hX0
  simp only at h
  change WardPair S (1 - s) 0 (fun x => (((g x).im : ℝ) : ℂ)) (cplx X) → _ at h
  have h' := h hward (by rwa [hXc]) R hR1 hRh 𝒢 𝒢' h𝒢 h𝒢'
  rw [hTeq, hTeq', hXc] at h'
  exact h' hT hT'

end QD.M9Corrected
