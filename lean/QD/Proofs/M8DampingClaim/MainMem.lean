module

public import QD.Proofs.M8DampingClaim.MainLevel
public import QD.Lib.HeightLength

/-!
# Main part of (13.21): a bad sample stays in the level good set up to its time

At a sample whose right side of `t ∈ (s_a, s_b)` is reached, with `h̃(t) ≤ 2h_j(t)` and `u_*` bounding the three errors of every
upper solution on `[s_a, t]`, the state `(u, H'_u, Ĥ_{s₀})` of the comparison path lies, for every `u ∈ [s_a, t]`, in the good set
of the level stop (`goodSet` with `Q₀ ∧ levelQ v`, `v ≥ min(u_*, 1)`; `Q₀` any condition implied by the clauses): the clauses
from `clauses_of_reached`, the live bounds from `liveAt_of_clauses`, the level from `u_*` and, for `u_* ≥ 1`, from clause (ii)
(`errors_lt_one_of_clauses`), valid on `[s_a, t]` since `h̃/h` increases (`le_two_mul_of_le`).

**Names.** `le_two_mul_of_le`, `mem_levelSet_of_reached`.
-/

@[expose] public section

open Set
open scoped Matrix NNReal ComplexConjugate

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.M8Stretch

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`h̃ ≤ 2h` persists backwards in time** (the ratio `h̃/h` increases). -/
lemma le_two_mul_of_le {t u η : ℝ} (hη : 0 ≤ η) (ht1 : t < 1) (hut : u ≤ t)
    (h : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) η) :
    heightLength (1 - u) 0 ≤ 2 * heightLength (1 - u) η := by
  have hpt : 0 < 1 - t := by linarith
  have hpu : 0 < 1 - u := by linarith
  have key : ∀ x : ℝ, 0 < x → (heightLength x 0 ≤ 2 * heightLength x η ↔ η ≤ 3 * x) := fun x hx => by
    have h0 : 0 < heightLength x 0 := Real.rpow_pos_of_pos (by linarith) _
    have h1 : 0 < heightLength x η := Real.rpow_pos_of_pos (by linarith) _
    rw [← pow_le_pow_iff_left₀ h0.le (by positivity) (two_ne_zero), mul_pow,
      QD.Lib.HeightLength.heightLength_sq (by linarith), QD.Lib.HeightLength.heightLength_sq (by linarith), add_zero,
      ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hx (by linarith)]
    constructor <;> intro <;> linarith
  rw [key _ hpu]
  have := (key _ hpt).1 h
  linarith

variable {cstar : ℝ} {c : Cond} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
  {qpol qstar : ℕ}

/-- **A bad sample stays in the level good set on `[s_a, t]`.** -/
theorem mem_levelSet_of_reached (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {E' η A' : ℝ}
    (hz : M8.param E ℓ j = ⟨E', η⟩) (hη : 0 < η) (hη1 : η ≤ 1) (hEA : |E'| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3)
    {n : ℕ} {R : ℝ} (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ R ^ 2)
    (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ)) {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) η ≤ n)
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb)) (hs0 : M8.startTime ℓin ≤ sa)
    {Q₀ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (hQ₀ : ∀ (u : ℝ) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), 0 ≤ u → u ≤ 1 → A.IsHermitian →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A
        (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa)) →
      ∀ g, IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g → Q₀ u A A₀ g)
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hH₀ : (Hhat (M8.startTime ℓin)).IsHermitian)
    (hHu : ∀ u, (M8.comparisonPath ℓ ℓin Hhat Ytilde u).IsHermitian) {t : ℝ} (hsat : (sa : ℝ) < t) (htb : t < sb)
    (hR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t)
    (hrat : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) η) {ustar v : ℝ} (hv : min ustar 1 ≤ v)
    (hstar : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ t → ∀ g', IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u)
      (walkMatrix c Λ) u ⟨E', η⟩ g' → ∀ i : Fin 3, displacementError (1 - u) η i
        (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u ⟨E', η⟩ g')
          (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u ⟨E', η⟩ g')ᴴ)
        (walkKernel (walkMatrix c Λ) u (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩))) ≤ ustar)
    {u : ℝ} (hu : (sa : ℝ) ≤ u) (hut : u ≤ t) :
    (u, (M8.comparisonPath ℓ ℓin Hhat Ytilde u : Λ × Fin M → Λ × Fin M → ℂ),
      (Hhat (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
      goodSet c sa sb E' η n R μ fun u A A₀ g => Q₀ u A A₀ g ∧ levelQ c E' η v u A A₀ g := by
  have hub : u < sb := hut.trans_lt htb
  have hu0 : (0 : ℝ) ≤ u := sa.2.trans hu
  have hu1 : u ≤ 1 := hub.le.trans hb1
  have hcl := clauses_of_reached hL hcons hs0 hsat htb hR hu hut
  rw [← comparisonPath_stretch hL hcons hu hub] at hcl
  obtain ⟨g, hg, hev⟩ := liveAt_of_clauses hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj hz hη hη1 hEA hA2 hμ hRb hRi
    hu0 hu1 (hhn u hu hub.le) hH₀ hR.1.1 hR.1.2.1 hcl
  refine ⟨⟨hu, hub.le⟩, hHu u, g, hg, hev, hQ₀ u _ _ g₀ hu0 hu1 (hHu u) hcl g hg, fun i => ?_⟩
  have hs := hstar u hu hut g hg i
  rcases le_total ustar 1 with h1 | h1
  · rw [min_eq_left h1] at hv
    exact hs.trans hv
  · rw [min_eq_right h1] at hv
    have hrat' := le_two_mul_of_le hη.le (htb.trans_le hb1) hut hrat
    exact (errors_lt_one_of_clauses hstab hc0 hc1 hbox hc hdeg hM hj hz hu0 hu1 hrat' (hHu u) hcl hg i).le.trans hv

end QD.M8DampingClaim
