module

public import QD.Proofs.Rowslattice.GoodSet
public import QD.Lib.ResolventLipschitz

/-!
# Proposition 18.2, piece (b): the observed block is Lipschitz in the spectral parameters

proof of Proposition 18.2 ("The bounds `r³` for the resolvent and `r⁶` for its first derivatives hold when
`|Im z| = η ≥ r^{-3}`"): entrywise, `|G_{ab}(z)| ≤ |Im z|⁻¹` and `|G_{ab}(z) - G_{ab}(z')| ≤ |z - z'| |Im z|⁻¹ |Im z'|⁻¹`, so every
entry of the finite sum `prodBlk` moves by at most `|W| M C_g (|z₂ - z₂'| + |z₁ - z₁'|) η^{-3}`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace QD.Rowslattice

open QD.Lib.ResolventLimit QD.Lib.LatticeSelfAdjoint

variable {M : ℕ}

/-- **The entries of the lattice resolvent are at most `|Im z|⁻¹`** on the good matrices. -/
lemma norm_res_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z : ℂ} (hz : z.im ≠ 0) (a b : Site × Fin M) :
    ‖res z a b h‖ ≤ |z.im|⁻¹ := by
  classical
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have key : Tendsto (fun k => truncRes z a b k h) atTop (𝓝 (res z a b h)) := by
    rw [res_eq g hΦ hz]
    exact tendsto_truncRes g hΦ hz a b
  refine le_of_tendsto key.norm (Eventually.of_forall fun k => ?_)
  by_cases hk : a ∈ ball M k ∧ b ∈ ball M k
  · have hherm : (trunc h k).IsHermitian := Matrix.IsHermitian.ext fun i j => by
      change starRingEnd ℂ (h j.1 i.1) = h i.1 j.1
      rw [g.herm i.1 j.1, Complex.conj_conj]
    rw [truncRes, dite_eq_left ⟨g, hk⟩]
    exact (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans (QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hherm hz)
  · rw [truncRes, dite_eq_right fun c => hk c.2, norm_zero]
    positivity

/-- One term of `prodBlk` moves by at most `C_g (|z₂ - z₂'| + |z₁ - z₁'|) η^{-3}`. -/
lemma norm_term_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z₂ z₁ z₂' z₁' : ℂ} {η : ℝ} (hη : 0 < η)
    (h₂ : η ≤ |z₂.im|) (h₁ : η ≤ |z₁.im|) (h₂' : η ≤ |z₂'.im|) (h₁' : η ≤ |z₁'.im|) {c : ℂ} {Cg : ℝ} (hc : ‖c‖ ≤ Cg)
    (a w b : Site × Fin M) :
    ‖res z₂ a w h * c * res z₁ w b h - res z₂' a w h * c * res z₁' w b h‖ ≤
      Cg * ((‖z₂ - z₂'‖ + ‖z₁ - z₁'‖) * (η⁻¹ ^ 3)) := by
  have ne : ∀ {z : ℂ}, η ≤ |z.im| → z.im ≠ 0 := fun hz => abs_pos.1 (hη.trans_le hz)
  have inv : ∀ {z : ℂ}, η ≤ |z.im| → |z.im|⁻¹ ≤ η⁻¹ := fun hz => inv_anti₀ hη hz
  have hCg : 0 ≤ Cg := (norm_nonneg _).trans hc
  have hi : 0 ≤ η⁻¹ := inv_nonneg.2 hη.le
  have e : res z₂ a w h * c * res z₁ w b h - res z₂' a w h * c * res z₁' w b h =
      (res z₂ a w h - res z₂' a w h) * c * res z₁ w b h + res z₂' a w h * c * (res z₁ w b h - res z₁' w b h) := by ring
  have d₂ := (QD.Lib.ResolventLipschitz.norm_res_sub_le g (ne h₂) (ne h₂') a w).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (inv h₂) (inv h₂') (inv_nonneg.2 (abs_nonneg _)) hi) (norm_nonneg _))
  have d₁ := (QD.Lib.ResolventLipschitz.norm_res_sub_le g (ne h₁) (ne h₁') w b).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (inv h₁) (inv h₁') (inv_nonneg.2 (abs_nonneg _)) hi) (norm_nonneg _))
  have b₁ := (norm_res_le g (ne h₁) w b).trans (inv h₁)
  have b₂ := (norm_res_le g (ne h₂') a w).trans (inv h₂')
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖res z₂ a w h - res z₂' a w h‖ * ‖c‖ * ‖res z₁ w b h‖ + ‖res z₂' a w h‖ * ‖c‖ * ‖res z₁ w b h - res z₁' w b h‖
      ≤ (‖z₂ - z₂'‖ * (η⁻¹ * η⁻¹)) * Cg * η⁻¹ + η⁻¹ * Cg * (‖z₁ - z₁'‖ * (η⁻¹ * η⁻¹)) := by
        gcongr
    _ = Cg * ((‖z₂ - z₂'‖ + ‖z₁ - z₁'‖) * (η⁻¹ ^ 3)) := by ring

/-- **The entries of `prodBlk` are Lipschitz** in the two spectral parameters at height at least `η`. -/
lemma norm_prodBlk_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z₂ z₁ z₂' z₁' : ℂ} {η : ℝ} (hη : 0 < η)
    (h₂ : η ≤ |z₂.im|) (h₁ : η ≤ |z₁.im|) (h₂' : η ≤ |z₂'.im|) (h₁' : η ≤ |z₁'.im|) {m : Site → ℂ} {Cg : ℝ}
    (hm : ∀ w, ‖m w‖ ≤ Cg) (W : Finset Site) (x y : Site) (o o' : Fin M) :
    ‖prodBlk z₂ z₁ W m x y h o o' - prodBlk z₂' z₁' W m x y h o o'‖ ≤
      (W.card * M : ℝ) * (Cg * ((‖z₂ - z₂'‖ + ‖z₁ - z₁'‖) * (η⁻¹ ^ 3))) := by
  simp only [prodBlk, Matrix.of_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ w ∈ W, ‖∑ o'' : Fin M, (res z₂ (x, o) (w, o'') h * m w * res z₁ (w, o'') (y, o') h -
      res z₂' (x, o) (w, o'') h * m w * res z₁' (w, o'') (y, o') h)‖ ≤
      (M : ℝ) * (Cg * ((‖z₂ - z₂'‖ + ‖z₁ - z₁'‖) * (η⁻¹ ^ 3))) := fun w _ => by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun o'' _ =>
      norm_term_sub_le g hη h₂ h₁ h₂' h₁' (hm w) (x, o) (w, o'') (y, o')).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

end QD.Rowslattice
