module

public import QD.Proofs.M8Distances.GroupQ
public import QD.Proofs.M8Distances.SegFactors
public import QD.Proofs.M8Distances.CorrSol
public import QD.Proofs.M8Distances.CircZero
public import QD.Proofs.M8Distances.DistOpNorm
public import QD.Lib.CubeBox
public import QD.Lib.Walk
public import QD.Lib.Eigenbasis

/-!
# Lemma 13.8: the change of `C°` at a correction while `h̃ > 2h` (proof of Lemma 13.8)

"If `h̃ > 2h`, then `η_j h² > 3/4`, and the operator bound for the full derivative suffices."

* `norm_sub_le_of_hasMDeriv`: the mean value inequality in the operator norm for a matrix path on `[0, 1]` (tested on vectors,
  `QD.Lib.norm_le_of_dot`).
* `unit_sum_eq`: the full correction as a one-part sum (index `Unit`), its subsums as subsums of the parts.
* `relNorm_circ_correction_large`: with `η > 3τ`, `‖C°(G⁺) - C°(G⁻)‖_{τ,η} ≤ (4/3) circConst₂ A (B₁ + B₂)`, from the derivative of
  `C°` along the insertion segment in the direction of the whole correction (`segment_circ_groups` with one part),
  `norm_circDeriv_shift_le`, and `relNorm_energyForm_le_of_ratio`.
-/

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- **Mean value inequality in the operator norm** for a matrix path on `[0, 1]`. -/
lemma norm_sub_le_of_hasMDeriv {n : Type*} [Fintype n] [DecidableEq n] {A A' : ℝ → Matrix n n ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasMDeriv A (A' u) u) (hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖A' u‖ ≤ B) :
    ‖A 1 - A 0‖ ≤ B := by
  refine QD.Lib.norm_le_of_dot hB fun f w => ?_
  have e : ∀ Z : Matrix n n ℂ, star f ⬝ᵥ (Z *ᵥ w) = ∑ x, ∑ y, star (f x) * (Z x y * w y) := fun Z => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  have hφ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun v => ∑ x, ∑ y, star (f x) * (A v x y * w y))
      (∑ x, ∑ y, star (f x) * (A' u x y * w y)) (Icc 0 1) u := fun u hu =>
    (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      (((hd u hu).entry x y).mul_const (w y)).const_mul (star (f x))).hasDerivWithinAt
  have hbd : ∀ u ∈ Ico (0 : ℝ) 1, ‖∑ x, ∑ y, star (f x) * (A' u x y * w y)‖ ≤ B * QD.Lib.nv f * QD.Lib.nv w :=
    fun u hu => by
      rw [← e (A' u)]
      refine (QD.Lib.dot_le _ f w).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb u (Ico_subset_Icc_self hu)) (norm_nonneg _))
        (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hφ hbd 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, mul_one] at h
  rw [Matrix.sub_mulVec, dotProduct_sub, e, e]
  exact h

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The subsums of the one-part sum of `Y = ∑ᵢ partᵢ` are subsums of the parts. -/
lemma unit_sum_eq {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ} {part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hY : Y = ∑ i, part i) (T' : Finset Unit) :
    ∑ _i ∈ T', Y = ∑ i ∈ (if T' = ∅ then (∅ : Finset (Fin N)) else Finset.univ), part i := by
  rcases Finset.eq_empty_or_nonempty T' with h | h
  · simp [h]
  · have hT : T' = Finset.univ := Finset.eq_univ_of_forall fun x => by
      obtain ⟨y, hy⟩ := h
      rwa [Subsingleton.elim x y]
    have hne : T' ≠ ∅ := h.ne_empty
    simp only [hne, ↓reduceIte]
    rw [hT, ← hY]
    simp

/-- **The change of `C°` at a correction while `h̃ > 2h`** (`η > 3τ`). -/
theorem relNorm_circ_correction_large (hSums : QD.M1Sums.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2)
    (𝒢 : Finpartition Λ) (hM : 0 < M) {z : ℂ} (hre : z.re ∈ Icc a b) (him : 0 < z.im) (him1 : z.im ≤ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hratio : 3 * (1 - t) < z.im) (hst : StableAt (M := M) (walkMatrix cd Λ) t z)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {N : ℕ}
    {part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hpart : ∀ i, (part i).IsHermitian)
    {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y = ∑ i, part i) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {gl : Λ → ℂ} (hgl : IsUpperSolution H (walkMatrix cd Λ) t z gl)
    (hd : distFromWalk (walkMatrix cd Λ) (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) gl
      (fun x => conj (gl x)) (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z gl)
        (shiftedResolvent H (walkMatrix cd Λ) t z gl)ᴴ) ≤ ENNReal.ofReal μ)
    (hch : ∀ u ∈ Icc (0 : ℝ) 1, ∀ gu : Λ → ℂ, IsUpperSolution (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z gu →
      (∀ x, ‖siteProj M x * (shiftedResolvent (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z gu -
        shiftedResolvent H (walkMatrix cd Λ) t z gl) * siteProj M x‖ ≤ 1) ∧
      (1 - t) * ‖twoRes (shiftedResolvent (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z gu)
        (shiftedResolvent (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z gu)ᴴ -
        twoRes (shiftedResolvent H (walkMatrix cd Λ) t z gl) (shiftedResolvent H (walkMatrix cd Λ) t z gl)ᴴ‖ ≤ 1)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hJ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ T' : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) (walkMatrix cd Λ) t z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) (walkMatrix cd Λ) t z (gc ε)))
          (Matrix.of.symm dG) 0 ∧
        ∀ x, ‖siteProj M x * dG * siteProj M x‖ ≤ B₁)
    (hX : ∀ u ∈ Icc (0 : ℝ) 1, ∀ T' : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) (walkMatrix cd Λ) t z (gc ε)) →
      ∃ dX : Matrix Λ Λ ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (twoRes (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) (walkMatrix cd Λ) t z (gc ε))
            (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) (walkMatrix cd Λ) t z (gc ε))ᴴ))
          (Matrix.of.symm dX) 0 ∧
        (1 - t) * ‖dX‖ ≤ B₂)
    {g' : Λ → ℂ} (hg' : IsUpperSolution (H + ((1 : ℝ) : ℂ) • Y) (walkMatrix cd Λ) t z g') :
    relNorm (energyForm (walkMatrix cd Λ) (1 - t) z.im)
      (circOf (walkMatrix cd Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (shiftedResolvent (H + ((1 : ℝ) : ℂ) • Y) (walkMatrix cd Λ) t z g') -
        circOf (walkMatrix cd Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (shiftedResolvent H (walkMatrix cd Λ) t z gl)) ≤
      ENNReal.ofReal (4 / 3 * (circConst₂ (max (-a) b) * (B₁ + B₂))) := by
  have hYH : Y.IsHermitian := hY ▸ isHermitian_sum Finset.univ hpart
  obtain ⟨g, hg, hg0, huniq⟩ := segment_solutions hst hH hYH hgl
  have e1 := huniq 1 g' hg'
  subst e1 hg0
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcd x j)
  have hA : max (-a) b < 2 := max_lt (by linarith) hb
  have hreA : |z.re| ≤ max (-a) b :=
    abs_le.2 ⟨by linarith [le_max_left (-a) b, hre.1], hre.2.trans (le_max_right _ _)⟩
  have hΛbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have hY1 : Y = ∑ i ∈ (Finset.univ : Finset Unit), (fun _ : Unit => Y) i := by simp
  have hgr := fun u => segment_circ_groups hst hH Finset.univ (fun _ => hYH) hY1 hg u
    (fun _ dG => ∀ x, ‖siteProj M x * dG * siteProj M x‖ ≤ B₁) (fun _ dX => (1 - t) * ‖dX‖ ≤ B₂)
  have hZ : ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g'' : Λ → ℂ,
      IsUpperSolution H' (walkMatrix cd Λ) t z g'' →
      HasZeroSums (circOf (walkMatrix cd Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (shiftedResolvent H' (walkMatrix cd Λ) t z g'')) :=
    fun H' hH' g'' hg'' => hasZeroSums_circOf hSums hW hc0 hc1 ha hab hb hΛbox hcd hdeg 𝒢 ht0 ht1.le hre him1 hM hH' hg''
  have hC0 : 0 ≤ circConst₂ (max (-a) b) * (B₁ + B₂) :=
    mul_nonneg (by unfold circConst₂; positivity) (by linarith)
  have hJu := fun u (hu : u ∈ Icc (0 : ℝ) 1) =>
    hgr u (fun T' _ gc hgc => by rw [unit_sum_eq hY T'] at hgc ⊢; exact hJ u hu _ gc hgc)
      (fun T' _ gc hgc => by rw [unit_sum_eq hY T'] at hgc ⊢; exact hX u hu _ gc hgc) (cellAverage 𝒢) (1 - t) _ _ hZ
  have hnorm := norm_sub_le_of_hasMDeriv (A := fun u : ℝ => circOf (walkMatrix cd Λ) (cellAverage 𝒢) (1 - t)
      (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
      (shiftedResolvent (H + (u : ℂ) • Y) (walkMatrix cd Λ) t z (g u))) hC0 (fun u hu => (hJu u hu).1)
    (fun u hu => by
      obtain ⟨⟨hPJ, hPX⟩, -⟩ := (hJu u hu).2 () (Finset.mem_univ _)
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact norm_circDeriv_shift_le hcd0 hdeg 𝒢 hA hreA him him1 ht0 ht1.le hμ0 hμ1 hgl.2.1 hd _
        (hch u hu (g u) (hg u)).1 (hch u hu (g u) (hg u)).2 _ hB₁ hPJ hPX)
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hnorm
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcd0 hdeg
  refine (relNorm_energyForm_le_of_ratio hL (by linarith) hratio _).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left hnorm (by norm_num)

end QD.M8Distances
