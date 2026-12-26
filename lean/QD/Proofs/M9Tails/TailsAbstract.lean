module

public import QD.Proofs.M9Tails.Setup

/-!
# Lemma 14.18: the tails of `G`, with abstract sizes

The chain `G` ((14.28)) → `G'` (trial inverse with the insertion `-d`) → `Ψ` → `Ψ₀`, `Υ'` → tails of `G'` → trial series
→ tails of `G`, with all sizes kept as parameters; the numbers are chosen in `Numbers.lean`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The tails of `G`** from the sizes of the construction. -/
theorem tails_abstract {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g gt : Λ → ℂ}
    (hA : IsUnit (shiftedArg H S s z g)) (hAt : IsUnit (shiftedArg (H - V) S s z gt)) (hV : IsRangeOne V)
    {Cpr q J KG ω : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) (hKG : 0 ≤ KG)
    (hG : ∀ x y, ‖block (shiftedArg H S s z g)⁻¹ x y‖ ≤ KG * profile Cpr q J x.1 y.1)
    (hS : ‖cplx S‖ ≤ 1) (hs1 : s ≤ 1) (hω : 0 ≤ ω) (hw : ∑ u, ‖(g - gt) u‖ ^ 2 ≤ ω ^ 2)
    (hρ : 2 * (2 : ℝ) ^ ((q + 1) / 2) * (√54 * (Cpr * q * J) * (1 - s) * ω) * KG ≤ 1 / 4)
    {ρ : ℕ} (hρ1 : 1 ≤ ρ) {b ε c r₁ v W bd U : ℝ}
    (hb : ∀ x y, ‖block (shiftedArg (H - V) S s z gt)⁻¹ x y‖ ≤ b)
    (hε : ∀ x y : Λ, r₁ < (supDist x.1 y.1 : ℝ) → ‖block (shiftedArg (H - V) S s z gt)⁻¹ x y‖ ≤ ε)
    (hc : ∀ x y : Λ, (ρ : ℝ) < supDist x.1 y.1 → ‖block (shiftedArg (H - V) S s z gt)⁻¹ x y‖ ≤ c)
    (hb0 : 0 ≤ b) (hε0 : 0 ≤ ε) (hc0 : 0 ≤ c) (hr₁ : 0 ≤ r₁) (hv : ‖V‖ ≤ v)
    (hψυ : (v + v ^ 2 * (((blockSupport V).card : ℝ) ^ 2 * (2 * KG))) * (((blockSupport V).card : ℝ) ^ 2 * c) ≤ 1 / 4)
    (hW : 1 ≤ W) (hWa : (blockSupport V).card * (2 * (v + v ^ 2 * (((blockSupport V).card : ℝ) ^ 2 * (2 * KG)))) ≤ W)
    (hWb : Λ.card * b ≤ W)
    (hd : ∀ u, ‖(((1 - s : ℝ) : ℂ) • (cplx S *ᵥ (g - gt))) u‖ ≤ bd) (hbd : 0 ≤ bd) (hU : 1 ≤ U)
    (hRU : Λ.card * (2 * KG) * bd ≤ U) (n K : ℕ) :
    let a := (blockSupport V).card
    let ψ := v + v ^ 2 * ((a : ℝ) ^ 2 * (2 * KG))
    let υ := (a : ℝ) ^ 2 * c
    let rG := r₁ + (K * (a * ρ + r₁) + a * ρ) + r₁
    let tG := Λ.card * ε + ((Λ.card * ε * (a * ψ) + Λ.card * b *
          (K * (K * W ^ (2 * K + 2) * (Λ.card * ε)) + Λ.card * ((2 * ψ * υ) ^ K * ψ))) * (Λ.card * b) +
        Λ.card * b * (a * ψ) * (Λ.card * ε))
    BlockTailsAtMost (n * rG + rG) (n * (n * U ^ n * (tG * bd) * (Λ.card * (2 * KG)) + U ^ n * tG) +
      Λ.card * ((2 * (2 * (2 : ℝ) ^ ((q + 1) / 2) * (√54 * (Cpr * q * J) * (1 - s) * ω) * KG)) ^ n * (4 * KG)))
      (shiftedArg H S s z g)⁻¹ := by
  intro a ψ υ rG tG
  set d : Λ → ℂ := ((1 - s : ℝ) : ℂ) • (cplx S *ᵥ (g - gt))
  set P : Λ → Λ → ℝ := fun x y => profile Cpr q J x.1 y.1
  have hL0 : 0 < Cpr * q * J := one_pos.trans_le hL
  have hP : ∀ x y, 0 < P x y := fun x y => QD.Lib.M9RemovalProfile.profile_pos hL0 _ _
  have hP1 : ∀ x y, P x y ≤ 1 := fun x y =>
    QD.Lib.ProfileBounds.profile_le_one hC.le (by linarith) hJ.le _ _
  have hprod : ∀ x u y, P x u * P u y ≤ (2 : ℝ) ^ ((q + 1) / 2) * P x y * (P x u + P u y) := fun x u y =>
    profile_product hL0 (by linarith) x.1 u.1 y.1
  have hτ : 0 ≤ 1 - s := by linarith
  have hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ √54 * (Cpr * q * J) * (1 - s) * ω := fun x => by
    have := sum_profile_insert_le hC hq hJ hL hτ hω hS hw x.1
    simpa [d] using this
  have hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ √54 * (Cpr * q * J) * (1 - s) * ω := fun y => by
    have := sum_profile_insert_le hC hq hJ hL hτ hω hS hw y.1
    simp only [P]
    simp_rw [QD.Lib.M9RemovalProfile.profile_symm _ y.1]
    simpa [d] using this
  have hsplit := shiftedArg_split H V S s z g gt
  have hs0 : 0 ≤ √54 * (Cpr * q * J) * (1 - s) * ω := by positivity
  obtain ⟨hU', hG'⟩ := trial_back hA hP hprod hrow hcol hKG hG hρ (by positivity) hs0
  rw [hsplit] at hU' hG'
  have hG'b : ∀ x y, ‖block (shiftedArg (H - V) S s z gt + V)⁻¹ x y‖ ≤ 2 * KG := fun x y =>
    (hG' x y).trans (mul_le_of_le_one_right (by positivity) (hP1 x y))
  have hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ blockSupport V ∧ y.1 ∈ blockSupport V := fun x y h => by
    constructor <;> simp only [blockSupport, mem_image, mem_filter, mem_univ, true_and]
    · exact ⟨x, ⟨y, Or.inl h⟩, rfl⟩
    · exact ⟨y, ⟨x, Or.inr h⟩, rfl⟩
  have hψ : ‖psiOf (shiftedArg (H - V) S s z gt) V‖ ≤ ψ := norm_psiOf_le hVA hv (by positivity) hG'b
  have hυ : ‖gBetween ρ (blockSupport V) (shiftedArg (H - V) S s z gt)‖ ≤ υ := norm_gBetween_le hc0 hc
  have hsp := spread_inv_add hAt hU' hVA hV hρ1 hψ hυ hψυ hb hε hb0 hε0 hW hWa hWb hr₁ K
  have hsp' : Spread (Λ.card * (2 * KG)) rG tG (shiftedArg (H - V) S s z gt + V)⁻¹ := by
    have h2 : Spread (Λ.card * (2 * KG)) rG (Λ.card * (2 * KG)) (shiftedArg (H - V) S s z gt + V)⁻¹ :=
      Spread.of_bounds hG'b (fun x y _ => hG'b x y) (by positivity)
    exact hsp.rowSum (fun x => (h2.1 x).1) (fun y => by
      refine le_trans (le_of_eq ?_) ((h2.2 y).1)
      refine sum_congr rfl fun x _ => ?_
      rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose])
  rw [← hsplit] at hsp'
  have htG0 : 0 ≤ tG := by
    have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
    have hυ0 : 0 ≤ υ := by positivity
    have hW0 : 0 ≤ W := zero_le_one.trans hW
    positivity
  have hrG0 : 0 ≤ rG := by positivity
  exact trial_tails hA hP hprod hrow hcol hKG hG hρ (by positivity) hs0 hP1 hsp' (by positivity) hrG0 htG0 hd hbd hU
    hRU n

end QD.M9Tails
