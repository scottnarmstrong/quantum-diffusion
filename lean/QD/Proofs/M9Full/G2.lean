module

public import QD.Lib.M9FullCore.G2Full
public import QD.Lib.M9FullCore.Close
public import QD.Lib.M9FullCore.Geometry

/-!
# Lemma 14.20: (G2) of the full cube at `E`

Source: ("Divide each product box in (G2) exactly into products of intervals with lengths in
`[ℓ_J, 2ℓ_J]`. Each product lies in the region of agreement of a single subcube"). `g2_at`: every box with sides in
`[ℓ_J, 2ℓ_J]` lies in the subcube `Λ_lo` of its lowest corner; there (G2) of the subcube at `E` holds, and the trace, the
diagonal block norms and the inverse imaginary parts of the cube and of `Λ_lo` at `E` differ by at most `(2J^{-7} + η)/c₀²`
(`close_chain`: the returns to `E` on both cubes and the agreement at `z₀`). `g2_full` then gives (G2) of the cube.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Full

open QD.Lib.M9FullCore

variable {M : ℕ}

/-- The sites of a box with sides at most `k` are within `k` of its lowest corner. -/
lemma supDist_box_le {lo hi w : Fin 3 → ℤ} {k : ℕ} (hw : w ∈ box lo hi) (hs : ∀ i, boxSide lo hi i ≤ k) :
    supDist w lo ≤ k := by
  refine Finset.sup_le fun i _ => ?_
  have h := Finset.mem_Icc.1 hw
  have h1 : lo i ≤ w i := h.1 i
  have h2 : w i ≤ hi i := h.2 i
  have h3 : hi i - lo i + 1 ≤ k := hs i
  change (w i - lo i).natAbs ≤ k
  omega

/-- **(G2) of the full cube at `E`.** -/
theorem g2_at {a₀ : Fin 3 → ℤ} {n m : ℕ} (hk : m ≤ n) {c : Cond} {J E Cemp aJ η c₀ L : ℝ} (hJ : 0 < J) (hℓ : 0 < ellOf J)
    (hm : 2 * ellOf J + 1 ≤ (m + 1) / 2) (hL : (2 * ellOf J : ℝ) ≤ L) (hη : 0 ≤ η) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (haJ : 0 ≤ aJ) {H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ} (g g₁ : cube a₀ n → ℂ)
    (Hs : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (gE g' : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hreg : ∀ x : cube a₀ n, RegularG2 (walkMatrix c (inwardSubcube a₀ n x.1 m)) Cemp J E aJ (Hs x) (gE x))
    (h1 : ∀ y : cube a₀ n, ‖g y - g₁ y‖ +
      matOpNorm (block (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g -
        shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) y y) ≤ J ^ (-7 : ℝ))
    (h2 : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖g' x y - g₁ ⟨y.1, inwardSubcube_subset x.1 hk y.2⟩‖ +
        matOpNorm ((shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
            ⟨E, J ^ (-10 : ℝ)⟩ (g' x))) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n)) ≤ η)
    (h3 : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, ‖g' x y - gE x y‖ +
      matOpNorm (block (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ⟨E, J ^ (-10 : ℝ)⟩ (g' x) - shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
          (E : ℂ) (gE x)) y y) ≤ J ^ (-7 : ℝ))
    (hi1 : ∀ y : cube a₀ n, c₀ ≤ (g y).im) (hi2 : ∀ x : cube a₀ n, ∀ y, c₀ ≤ (gE x y).im) :
    RegularG2 (walkMatrix c (cube a₀ n)) Cemp J E (aJ + (2 * J ^ (-7 : ℝ) + η) / c₀ ^ 2) H g := by
  have hd0 : 0 ≤ 2 * J ^ (-7 : ℝ) + η := by
    have : 0 ≤ J ^ (-7 : ℝ) := Real.rpow_nonneg hJ.le _
    linarith
  have hc2 : c₀ ^ 2 ≤ 1 := by nlinarith
  have hξ : 2 * J ^ (-7 : ℝ) + η ≤ (2 * J ^ (-7 : ℝ) + η) / c₀ ^ 2 :=
    (le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right hd0 hc2)
  refine g2_full _ hℓ haJ (div_nonneg hd0 (by positivity)) H g fun lo hi hlohi hsub hsides => ?_
  have hlo : lo ∈ cube a₀ n := hsub (Finset.mem_Icc.2 ⟨le_rfl, hlohi⟩)
  have hnear : ∀ w ∈ box lo hi, supDist w lo ≤ 2 * ellOf J := fun w hw =>
    supDist_box_le hw fun i => by exact_mod_cast (hsides i).2
  have hbox : box lo hi ⊆ inwardSubcube a₀ n lo m := fun w hw =>
    mem_inwardSubcube_of_near (hsub hw) (by have := hnear w hw; omega)
  have hQ : IsBoxWithSidesAtLeast (ellOf J) (box lo hi) :=
    ⟨lo, hi, hlohi, rfl, fun i => by exact_mod_cast (hsides i).1⟩
  obtain ⟨hrms, hexc⟩ := hreg ⟨lo, hlo⟩ (box lo hi) hbox hQ
  refine ⟨_, inwardSubcube_subset lo hk, gE ⟨lo, hlo⟩,
    shiftedResolvent (Hs ⟨lo, hlo⟩) (walkMatrix c (inwardSubcube a₀ n lo m)) (timeOf J) (E : ℂ) (gE ⟨lo, hlo⟩), hbox,
    hrms, hexc, fun y hy => ?_⟩
  have hyL : (supDist y.1 lo : ℝ) ≤ L := le_trans (by exact_mod_cast hnear y.1 hy) hL
  have hc := close_chain (inwardSubcube_subset lo hk) y (g₁E := g) (g₁z := g₁) (g₂E := gE ⟨lo, hlo⟩)
    (g₂z := g' ⟨lo, hlo⟩) (G₁E := shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
    (G₁z := shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
    (G₂E := shiftedResolvent (Hs ⟨lo, hlo⟩) (walkMatrix c (inwardSubcube a₀ n lo m)) (timeOf J) (E : ℂ) (gE ⟨lo, hlo⟩))
    (G₂z := shiftedResolvent (Hs ⟨lo, hlo⟩) (walkMatrix c (inwardSubcube a₀ n lo m)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩
      (g' ⟨lo, hlo⟩)) (d := J ^ (-7 : ℝ)) (η := η) hc₀ (h1 _) (h2 ⟨lo, hlo⟩ y hyL) (h3 ⟨lo, hlo⟩ y) (hi1 _)
    (hi2 ⟨lo, hlo⟩ y)
  refine ⟨hc.1.trans hξ, hc.2.1.trans hξ, hc.2.2⟩

end QD.M9Full
