module

public import QD.Statements.M14.M14SplitClaim
public import QD.Lib.ExtendCube
public import QD.Lib.L1Shells

/-!
# The splitting identity: the splitting identity `(H - λ)v = A(λ)v + ℛP_{∂𝖢}v` (19.1)

Paper §19.1: "For every vector `v` on `𝖢`, the range of the hopping gives" the identity.

The proof compares the entries at `a ∈ ℤ³ × Fin M` in three cases. On `𝖢` the term `-i P_{∂𝖢} v` of `A(λ)v` cancels the first
component `iv` of `ℛP_{∂𝖢}v`. On `∂⁺𝖢` only the orbitals of `∂𝖢` are within the range of the hopping. Off `𝖢⁺` both sides
vanish.
-/

public section

open scoped Matrix

namespace QD.M14SplitClaim

open Complex QD.Lib.ExtendCube QD.Lib.L1Shells

variable {M : ℕ}

/-- The extension by zero from `𝖢` to `𝖢⁺`, entrywise. -/
lemma ballToPlus_mulVec (x₀ : Site) (l : ℕ) (w : shellBall x₀ l × Fin M → ℂ) (a : shellBall x₀ (l + 1) × Fin M) :
    (ballToPlus x₀ l *ᵥ w) a = if h : a.1.1 ∈ shellBall x₀ l then w (⟨a.1.1, h⟩, a.2) else 0 := by
  simp only [Matrix.mulVec, dotProduct, ballToPlus, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a.1.1, h⟩, a.2)]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · exact fun p _ hp => ite_eq_right fun e => hp (Prod.ext (Subtype.ext e.1.symm) e.2.symm)
    · exact fun k => absurd (Finset.mem_univ _) k
  · refine Finset.sum_eq_zero fun p _ => ite_eq_right fun e => h ?_
    rw [e.1]
    exact p.1.2

/-- The restriction of a vector on `𝖢` to the outer shell, entrywise. -/
lemma ballToBoundary_mulVec (x₀ : Site) (l : ℕ) (w : shellBall x₀ l × Fin M → ℂ) (b : shellSet x₀ l × Fin M) :
    (ballToBoundary x₀ l *ᵥ w) b = w (⟨b.1.1, mem_shellBall.2 (mem_shellSet.1 b.1.2).le⟩, b.2) := by
  simp only [Matrix.mulVec, dotProduct, ballToBoundary, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (⟨b.1.1, mem_shellBall.2 (mem_shellSet.1 b.1.2).le⟩, b.2)]
  · exact ite_eq_left ⟨rfl, rfl⟩
  · exact fun p _ hp => ite_eq_right fun e => hp (Prod.ext (Subtype.ext e.1.symm) e.2.symm)
  · exact fun k => absurd (Finset.mem_univ _) k

/-- `ℛP_{∂𝖢}v` on the ball: it is `iv` on the outer shell and vanishes inside. -/
lemma shellLoad_mulVec_of_mem (H : Mat M) (x₀ : Site) (l : ℕ) (w : shellBall x₀ l × Fin M → ℂ)
    (a : shellBall x₀ (l + 1) × Fin M) (ha : a.1.1 ∈ shellBall x₀ l) :
    (shellLoad H x₀ l *ᵥ (ballToBoundary x₀ l *ᵥ w)) a =
      I * if a.1.1 ∈ shellSet x₀ l then w (⟨a.1.1, ha⟩, a.2) else 0 := by
  have hout : a.1.1 ∉ shellSet x₀ (l + 1) := fun c => by
    have h1 := mem_shellBall.1 ha
    rw [mem_shellSet.1 c] at h1
    omega
  simp only [Matrix.mulVec.eq_def (shellLoad H x₀ l), dotProduct, shellLoad, ite_eq_right hout]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a.1.1, h⟩, a.2)]
    · rw [ite_eq_left ⟨rfl, rfl⟩, ballToBoundary_mulVec]
    · intro p _ hp
      rw [ite_eq_right fun e => hp (Prod.ext (Subtype.ext e.1.symm) e.2.symm), zero_mul]
    · exact fun k => absurd (Finset.mem_univ _) k
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right, zero_mul]
    intro e
    exact h (e.1 ▸ p.1.2)

/-- `ℛP_{∂𝖢}v` on `∂⁺𝖢`: it is `H_{∂⁺𝖢 ∂𝖢} v`, and only `∂𝖢` is within the range of the hopping. -/
lemma shellLoad_mulVec_of_notMem {H : Mat M} (hH : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → H a b = 0)
    (x₀ : Site) (l : ℕ) (w : shellBall x₀ l × Fin M → ℂ) (a : shellBall x₀ (l + 1) × Fin M)
    (ha : a.1.1 ∉ shellBall x₀ l) :
    (shellLoad H x₀ l *ᵥ (ballToBoundary x₀ l *ᵥ w)) a =
      ∑ q : shellBall x₀ l × Fin M, H (a.1.1, a.2) (q.1.1, q.2) * w q := by
  have h1 : Site.norm1 (a.1.1 - x₀) = (l + 1 : ℕ) := by
    have h2 := mem_shellBall.1 a.1.2
    have h3 : ¬ Site.norm1 (a.1.1 - x₀) ≤ l := fun c => ha (mem_shellBall.2 c)
    omega
  have hout : a.1.1 ∈ shellSet x₀ (l + 1) := mem_shellSet.2 h1
  have hne : ∀ p : shellSet x₀ l × Fin M, ¬(a.1.1 = p.1.1 ∧ a.2 = p.2) := fun p e => by
    have h2 := mem_shellSet.1 p.1.2
    rw [← e.1] at h2
    omega
  set i : shellSet x₀ l × Fin M → shellBall x₀ l × Fin M :=
    fun p => (⟨p.1.1, mem_shellBall.2 (mem_shellSet.1 p.1.2).le⟩, p.2) with hi
  simp only [Matrix.mulVec.eq_def (shellLoad H x₀ l), dotProduct, shellLoad, ite_eq_right (hne _), ite_eq_left hout,
    ballToBoundary_mulVec]
  refine Finset.sum_of_injOn i ?_ (fun _ _ => Finset.mem_univ _) (fun q _ hq => ?_) fun _ _ => rfl
  · intro p _ p' _ e
    rw [hi, Prod.ext_iff, Subtype.ext_iff] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  · have h2 : q.1.1 ∉ shellSet x₀ l := fun c => hq ⟨(⟨q.1.1, c⟩, q.2), Finset.mem_univ _, rfl⟩
    have h3 : Site.norm1 (q.1.1 - x₀) ≠ l := fun c => h2 (mem_shellSet.2 c)
    have h4 := mem_shellBall.1 q.1.2
    rw [entry_eq_zero_of_farther hH x₀ (a := (a.1.1, a.2)) (b := (q.1.1, q.2))
      (show Site.norm1 (q.1.1 - x₀) + 1 < Site.norm1 (a.1.1 - x₀) by omega), zero_mul]

/-- **The splitting identity** ((19.1), §19.1). -/
theorem proof : Stmt := by
  intro M H hH x₀ l s v a
  have hrange := hH.2.1
  rw [tsum_mul_extendCubeVec, extendCubeVec_apply, extendCubeVec_apply]
  by_cases hplus : a.1 ∈ shellBall x₀ (l + 1)
  · rw [dite_eq_left hplus, Pi.add_apply, ballToPlus_mulVec]
    by_cases hball : a.1 ∈ shellBall x₀ l
    · rw [dite_eq_left hball, dite_eq_left hball, shellLoad_mulVec_of_mem H x₀ l v _ hball, ballMatrix, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_diagonal, ite_mul, one_mul, zero_mul, smul_eq_mul, smul_eq_mul,
        sub_add_cancel]
      rfl
    · rw [dite_eq_right hball, dite_eq_right hball, mul_zero, sub_zero, zero_add,
        shellLoad_mulVec_of_notMem hrange x₀ l v _ hball]
  · have hball : a.1 ∉ shellBall x₀ l := fun c =>
      hplus (mem_shellBall.2 ((mem_shellBall.1 c).trans (by omega)))
    rw [dite_eq_right hplus, dite_eq_right hball, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h1 : ¬ Site.norm1 (a.1 - x₀) ≤ (l + 1 : ℕ) := fun c => hplus (mem_shellBall.2 c)
    have h2 := mem_shellBall.1 q.1.2
    rw [entry_eq_zero_of_farther hrange x₀ (a := a) (b := (q.1.1, q.2))
      (show Site.norm1 (q.1.1 - x₀) + 1 < Site.norm1 (a.1 - x₀) by omega), zero_mul]

end QD.M14SplitClaim
