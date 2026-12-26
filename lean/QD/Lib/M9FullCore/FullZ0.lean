module

public import QD.Lib.M9FullCore.Full1
public import QD.Lib.M9FullCore.BlockT

/-!
# Lemma 14.20: the full cube at `z₀ = E + iJ^{-10}` from its subcubes (Step 2)

proof of Lemma 14.20: "By Lemma 6.17 … the full cube inherits at `E + iJ^{-10}` the block bounds, the
imaginary floor, the tails, the normalized errors and the displacement estimates of the subcubes". `SiteData` bundles, at one
site `x` of the cube, a subcube `Λ₂ ∋ x` with its resolvent `G₂` and kernels `K₂ σ` (`σ = true`: `K⁺⁺`, `false`: `K⁺`), their
bounds, and the agreement of the rows of `G₁` and of the kernels near `x` (Lemma 6.17, `Agree.norm_walkKernel_entry_sub_le`).
`full_z0` collects `BlockT.blocks_of_sub`, `TailsT.blockTails_of_sub`, `Full1.norm_twoRes_full_le` (both signs) and
`Full0.norm_wt_full_le` (the displacement weight).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ₁ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data of the full cube at one site `x`: a subcube `Λ₂ ∋ x`, its resolvent `G₂` and kernels `K₂ σ`, with block bounds `B`,
imaginary floor `c`, tails `tl` beyond `r`, errors `e₀` (and `ed` with the weight `ω`), far kernel entries `kf`, `‖G₂‖ ≤ Gb`, and
agreement of the rows (`η`) and of the kernel entries (`ηK`) within `L` of `x`. -/
def SiteData (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (K₁ : Bool → Matrix Λ₁ Λ₁ ℂ) (ω : (Fin 3 → ℤ) → ℂ)
    (B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (c r L e₀ ed tl kf Gb η ηK : ℝ) (x : Λ₁) : Prop :=
  ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ₁) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (K₂ : Bool → Matrix Λ₂ Λ₂ ℂ),
    x.1 ∈ Λ₂ ∧
    (∀ y w : Λ₂, matOpNorm (block G₂ y w) ≤ B y.1 w.1) ∧
    (∀ y : Λ₂, Matrix.PosSemidef (matImPart (block G₂ y y) - (c : ℂ) • 1)) ∧
    BlockTailsAtMost r tl G₂ ∧
    (∀ σ, ‖twoRes G₂ (sg σ G₂) - K₂ σ‖ ≤ e₀) ∧
    ‖wt ω (twoRes G₂ (sg false G₂) - K₂ false)‖ ≤ ed ∧
    (∀ σ, ∀ y w : Λ₂, r < (supDist y.1 w.1 : ℝ) → ‖K₂ σ y w‖ ≤ kf) ∧ ‖G₂‖ ≤ Gb ∧
    ∀ y : Λ₁, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η ∧ ‖(G₁ - extendByZero G₂) * siteProj M y‖ ≤ η ∧
      ∀ σ, ∀ w : Λ₁, (supDist y.1 w.1 : ℝ) ≤ r → ‖K₁ σ y w - ext h (K₂ σ) y w‖ ≤ ηK

/-- **The full cube at `z₀` from its subcubes.** -/
theorem full_z0 (hM : 1 ≤ M) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {r : ℝ} (hrL : r ≤ L)
    (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (K₁ : Bool → Matrix Λ₁ Λ₁ ℂ) (ω : (Fin 3 → ℤ) → ℂ) {Wt : ℝ}
    (hWt0 : 0 ≤ Wt) (hWt : ∀ y w : Fin 3 → ℤ, ‖ω (y - w)‖ ≤ Wt)
    {B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ} (hB : ∀ y w, 0 ≤ B y w) {c e₀ ed tl kf Gb η ηK tl₁ : ℝ}
    (he₀ : 0 ≤ e₀) (hed : 0 ≤ ed) (htl : 0 ≤ tl) (hkf : 0 ≤ kf) (hGb : 0 ≤ Gb) (hη : 0 < η) (hηK : 0 ≤ ηK)
    (htl₁ : tl + Λ₁.card * η ≤ tl₁)
    (hK₁ : ∀ σ, ∀ y w : Λ₁, r < (supDist y.1 w.1 : ℝ) → ‖K₁ σ y w‖ ≤ kf)
    (hsite : ∀ x : Λ₁, SiteData G₁ K₁ ω B c r L e₀ ed tl kf Gb η ηK x) :
    (∀ y w : Λ₁, matOpNorm (block G₁ y w) ≤ B y.1 w.1 + η) ∧
    (∀ y : Λ₁, Matrix.PosSemidef (matImPart (block G₁ y y) - ((c - η : ℝ) : ℂ) • 1)) ∧
    BlockTailsAtMost r tl₁ G₁ ∧
    (∀ σ, ‖twoRes G₁ (sg σ G₁) - K₁ σ‖ ≤
      √27 * ((e₀ + 1 * (Gb * tl + Λ₁.card * kf)) + Λ₁.card * (1 * (η * (2 * ‖G₁‖ + η) + ηK))) +
        1 * (‖G₁‖ * tl₁ + Λ₁.card * kf)) ∧
    ‖wt ω (twoRes G₁ (sg false G₁) - K₁ false)‖ ≤
      √27 * ((ed + Wt * (Gb * tl + Λ₁.card * kf)) + Λ₁.card * (Wt * (η * (2 * ‖G₁‖ + η) + ηK))) +
        Wt * (‖G₁‖ * tl₁ + Λ₁.card * kf) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hblk := blocks_of_sub hB hη G₁ (fun y => by
    obtain ⟨Λ₂, h, G₂, K₂, hy, hb, hi, -, -, -, -, -, hagr⟩ := hsite y
    exact ⟨Λ₂, h, G₂, hb, hi, hy, (hagr y (by rw [QD.Lib.Walk.supDist_self, Nat.cast_zero]; exact hL0)).1⟩)
  have htails : BlockTailsAtMost r (tl + Λ₁.card * η) G₁ := blockTails_of_sub htl hη.le G₁ (fun y => by
    obtain ⟨Λ₂, h, G₂, K₂, -, -, -, ht, -, -, -, -, hagr⟩ := hsite y
    have := hagr y (by rw [QD.Lib.Walk.supDist_self, Nat.cast_zero]; exact hL0)
    exact ⟨Λ₂, h, G₂, ht, this.1, this.2.1⟩)
  have htl1 : BlockTailsAtMost r tl₁ G₁ := ⟨htails.1.trans htl₁, htails.2.trans htl₁⟩
  have htl10 : 0 ≤ tl₁ := le_trans (by positivity) htl₁
  refine ⟨hblk.1, hblk.2, htl1, fun σ => ?_, ?_⟩
  · refine norm_twoRes_full_le hM a hL hrL σ G₁ (K₁ σ) he₀ hη.le hηK htl10 htl hkf hGb htl1 (hK₁ σ) (fun x => ?_)
    obtain ⟨Λ₂, h, G₂, K₂, -, -, -, ht, he, -, hkf₂, hG₂, hagr⟩ := hsite x
    exact ⟨Λ₂, h, G₂, K₂ σ, he σ, ht, hkf₂ σ, hG₂, fun y hy => ⟨(hagr y hy).1, (hagr y hy).2.1, (hagr y hy).2.2 σ⟩⟩
  · refine norm_wt_full_le hM a hL hrL ω hWt0 hWt false G₁ (K₁ false) hed hη.le hηK htl10 htl hkf hGb htl1 (hK₁ false)
      (fun x => ?_)
    obtain ⟨Λ₂, h, G₂, K₂, -, -, -, ht, -, hd, hkf₂, hG₂, hagr⟩ := hsite x
    exact ⟨Λ₂, h, G₂, K₂ false, hd, ht, hkf₂ false, hG₂, fun y hy => ⟨(hagr y hy).1, (hagr y hy).2.1,
      (hagr y hy).2.2 false⟩⟩

end QD.Lib.M9FullCore
