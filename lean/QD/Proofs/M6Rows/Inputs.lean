module

public import QD.Proofs.M6Rows.Cont
public import QD.Proofs.M6Rows.Choose
public import QD.Proofs.M6Rows.Facts
public import QD.Lib.Box
public import QD.Lib.ConjStart
public import QD.Lib.VStarConj

/-!
# Lemma 10.11: the inputs in the form used

A nonempty cube of side `n` is the box `a + {1, …, n}³` with sides `n`; the lower semicircle value is `conj m`
(`msc(z̄) = conj msc(z)`), so Proposition 5.9 (A) at `z, z̄` is `ContA`; the bound `bnd ≤ ε/2` once `ϱ`, then `M`, are large.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A nonempty cube of side `n`: a box with all sides `n`. -/
lemma cube_data {n : ℕ} (h : IsCubeOfSide Λ n) (x : Λ) :
    ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Λ = box lo hi ∧ (∀ i, boxSide lo hi i ≤ n) ∧
      ∀ i, (n : ℝ) ≤ 1 * (boxSide lo hi i : ℝ) := by
  obtain ⟨a, rfl⟩ := h
  have hx := (QD.Lib.Box.mem_box_iff _ _ x.1).1 x.2 0
  have hn : (1 : ℤ) ≤ n := by linarith [hx.1, hx.2]
  refine ⟨fun i => a i + 1, fun i => a i + n, fun i => by simp only; linarith, rfl, fun i => ?_, fun i => ?_⟩
  · unfold boxSide
    simp only
    omega
  · unfold boxSide
    push_cast
    linarith

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E η R₀ Cc : ℝ} {m m₂ : ℂ}

/-- Proposition 5.9 (A) at `z = E + iη`, `z̄`. -/
lemma contA_of (hm₂ : m₂ = conj m)
    (h : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < ‖specGap ⟨E, η⟩ ⟨E, -η⟩‖ + (1 - s') →
      (∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ), WardPair S (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) v X →
        distOpp S 𝒬 (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) (vStarPair m m₂) v X (fun _ => vStarPair m m₂)
          (walkKernel S s m m₂) ≤ ENNReal.ofReal R₀ →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
      (∀ (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ), WardPair S (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) v X →
        WardPair S (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) v' X' →
        distOpp S 𝒬 (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) (vStarPair m m₂) v X (fun _ => vStarPair m m₂)
          (walkKernel S s m m₂) ≤ ENNReal.ofReal R₀ →
        distOpp S 𝒬 (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) (vStarPair m m₂) v' X' (fun _ => vStarPair m m₂)
          (walkKernel S s m m₂) ≤ ENNReal.ofReal R₀ →
        distOpp S 𝒬 (1 - s') (specGap ⟨E, η⟩ ⟨E, -η⟩) (vStarPair m m₂) v (continuation S (s' - s) X) v'
            (continuation S (s' - s) X') ≤
          ENNReal.ofReal Cc * distOpp S 𝒬 (1 - s) (specGap ⟨E, η⟩ ⟨E, -η⟩) (vStarPair m m₂) v X v' X')) :
    ContA S 𝒬 η m R₀ Cc := by
  subst hm₂
  rw [specGap_mk_neg, QD.Lib.VStarConj.vStarPair_conj] at h
  exact h

/-- **The bound `bnd ≤ ε/2`** from the choices of `ϱ` and `M`. -/
lemma bnd_small (k : Consts) {Cqr x ϱ ε : ℝ} (hCqr : 0 ≤ Cqr) (hx : 1 ≤ x)
    (hϱ : (k.Cpos + k.CK) * √k.Cf * (√ϱ)⁻¹ + 2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ) ≤ ε / 4)
    (hM : x ^ (-0.49 : ℝ) * (51 * Cqr * (√k.Cf * Real.exp ((k.Cpos * k.Cf + 1 + k.Cc) * ϱ ^ 2)) +
      (ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc) + (1 + k.Cpos * k.Cf) / k.c₀ * (k.CK * √k.Cf))) ≤ ε / 4) :
    k.bnd (Cqr * x ^ (-0.52 : ℝ) * (1 + Real.log x)) (x ^ (-0.49 : ℝ)) ϱ ≤ ε / 2 := by
  rw [bnd_eq]
  have h1 := forcing_le hCqr hx
  have ha : 0 ≤ √k.Cf * Real.exp ((k.Cpos * k.Cf + 1 + k.Cc) * ϱ ^ 2) := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 ha
  nlinarith

end QD.M6Rows
