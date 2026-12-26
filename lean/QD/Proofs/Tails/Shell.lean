module

public import QD.Proofs.Tails.Column
public import QD.Defs.Model.Semicircle

/-!
# Proposition 20.1, Step 1: the sum over one annulus

The sum of `‖T_{xx₀}‖²_HS` over an annulus `2^j R₀ < |x - x₀| ≤ 2^{j+1} R₀` is at most the tail beyond `2^j R₀`, and changes
by at most a factor two plus `2M ‖T₁ - T₂‖²` when `T₂` replaces `T₁` (proof of Proposition 20.1, "the column restricted
to the annulus is Lipschitz in `(E, δ, t)` in Hilbert–Schmidt norm").
-/

@[expose] public section

namespace QD.Tails

variable {M : ℕ}

/-- The squared block norms of a column. -/
noncomputable def colSq (T : Hil M →L[ℂ] Hil M) (x₀ : Site) (x : Site) : ℝ :=
  hsNorm (siteBlock M T x x₀) ^ 2

/-- The distance to a site. -/
noncomputable def distTo (x₀ : Site) (x : Site) : ℝ :=
  Site.norm (x - x₀)

lemma colSq_nonneg (T : Hil M →L[ℂ] Hil M) (x₀ x : Site) : 0 ≤ colSq T x₀ x := sq_nonneg _

lemma colSq_summable (T : Hil M →L[ℂ] Hil M) (x₀ : Site) : Summable (colSq T x₀) :=
  (column_summable T x₀).1

lemma shellPart_nonneg {ι : Type*} {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (d : ι → ℝ) (R₀ : ℝ) (j : ℕ) (x : ι) :
    0 ≤ shellPart c d R₀ j x := by
  unfold shellPart
  split_ifs
  · exact hc x
  · exact le_rfl

lemma shellPart_le {ι : Type*} {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (d : ι → ℝ) (R₀ : ℝ) (j : ℕ) (x : ι) :
    shellPart c d R₀ j x ≤ c x := by
  unfold shellPart
  split_ifs
  · exact le_rfl
  · exact hc x

lemma shellPart_summable {ι : Type*} {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (hs : Summable c) (d : ι → ℝ) (R₀ : ℝ)
    (j : ℕ) : Summable (shellPart c d R₀ j) :=
  Summable.of_nonneg_of_le (shellPart_nonneg hc d R₀ j) (shellPart_le hc d R₀ j) hs

/-- The annulus lies beyond `2^j R₀`. -/
lemma tsum_shellPart_le_tail {ι : Type*} {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (hs : Summable c) (d : ι → ℝ) (R₀ : ℝ)
    (j : ℕ) {R : ℝ} (hR : 4 * R = 2 ^ j * R₀) :
    ∑' x, shellPart c d R₀ j x ≤ ∑' x, (if 4 * R < d x then c x else 0) := by
  have hs' : Summable fun x => if 4 * R < d x then c x else 0 :=
    Summable.of_nonneg_of_le (fun x => by split_ifs; exacts [hc x, le_rfl])
      (fun x => by split_ifs; exacts [le_rfl, hc x]) hs
  refine (shellPart_summable hc hs d R₀ j).tsum_le_tsum (fun x => ?_) hs'
  unfold shellPart
  rw [hR]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact hc x
  · exact le_rfl

/-- Replacing the operator in the sum over an annulus. -/
lemma tsum_shellPart_le_two (T₁ T₂ : Hil M →L[ℂ] Hil M) (x₀ : Site) (d : Site → ℝ) (R₀ : ℝ) (j : ℕ) :
    ∑' x, shellPart (colSq T₁ x₀) d R₀ j x ≤
      2 * ∑' x, shellPart (colSq T₂ x₀) d R₀ j x + 2 * (M * ‖T₁ - T₂‖ ^ 2) := by
  have h₂ := shellPart_summable (colSq_nonneg T₂ x₀) (colSq_summable T₂ x₀) d R₀ j
  have h₃ := shellPart_summable (colSq_nonneg (T₁ - T₂) x₀) (colSq_summable (T₁ - T₂) x₀) d R₀ j
  have h₁ := shellPart_summable (colSq_nonneg T₁ x₀) (colSq_summable T₁ x₀) d R₀ j
  have hpt : ∀ x, shellPart (colSq T₁ x₀) d R₀ j x ≤
      2 * shellPart (colSq T₂ x₀) d R₀ j x + 2 * shellPart (colSq (T₁ - T₂) x₀) d R₀ j x := by
    intro x
    unfold shellPart
    split_ifs
    · exact hsNorm_sq_le_two T₁ T₂ x x₀
    · simp
  calc ∑' x, shellPart (colSq T₁ x₀) d R₀ j x
      ≤ ∑' x, (2 * shellPart (colSq T₂ x₀) d R₀ j x + 2 * shellPart (colSq (T₁ - T₂) x₀) d R₀ j x) :=
        h₁.tsum_le_tsum hpt ((h₂.mul_left 2).add (h₃.mul_left 2))
    _ = 2 * ∑' x, shellPart (colSq T₂ x₀) d R₀ j x + 2 * ∑' x, shellPart (colSq (T₁ - T₂) x₀) d R₀ j x := by
        rw [(h₂.mul_left 2).tsum_add (h₃.mul_left 2), h₂.tsum_mul_left, h₃.tsum_mul_left]
    _ ≤ 2 * ∑' x, shellPart (colSq T₂ x₀) d R₀ j x + 2 * (M * ‖T₁ - T₂‖ ^ 2) := by
        gcongr
        exact (h₃.tsum_le_tsum (shellPart_le (colSq_nonneg _ x₀) d R₀ j) (colSq_summable _ x₀)).trans
          (column_summable (T₁ - T₂) x₀).2

end QD.Tails
