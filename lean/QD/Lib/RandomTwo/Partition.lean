module

public import QD.Defs.Observables.Position
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cutoff `F₀` of clause (iii) as a sum of translated filters

§4 (choices): `F₀ = ∑_{k ∈ K} θ((· - E_k)/δ₀)`, a finite sum of translates of one
smooth filter `θ`, equal to one on `I`. Here `θ(u) = g(u) - g(u - 1/2)` with `g(u) = smoothTransition(4u + 2)`
(`g = 0` on `u ≤ -1/2`, `g = 1` on `u ≥ -1/4`), so `tsupport θ ⊆ [-1/2, 1/4]`; with `E_k = a + kδ/2` the sum telescopes to
`g((s-a)/δ) - g((s-a)/δ - (N+1)/2)`, which is `1` on `[a, a + Nδ/2]`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Lib.RandomTwo

/-- `g(u) = smoothTransition(4u + 2)`. -/
noncomputable def stepG (u : ℝ) : ℝ :=
  Real.smoothTransition (4 * u + 2)

/-- The filter `θ(u) = g(u) - g(u - 1/2)`. -/
noncomputable def theta (u : ℝ) : ℝ :=
  stepG u - stepG (u - 1 / 2)

/-- The energies `E_k = a + kδ/2`. -/
noncomputable def energy (a δ : ℝ) (k : ℕ) : ℝ :=
  a + k * δ / 2

/-- `F₀(s) = ∑_{k ≤ N} θ((s - E_k)/δ)`. -/
noncomputable def cutF0 (a δ : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), theta ((s - energy a δ k) / δ)

theorem stepG_zero {u : ℝ} (hu : u ≤ -1 / 2) : stepG u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stepG_one {u : ℝ} (hu : -1 / 4 ≤ u) : stepG u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepG_mem (u : ℝ) : 0 ≤ stepG u ∧ stepG u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_stepG : ContDiff ℝ ∞ stepG :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_theta : ContDiff ℝ ∞ theta :=
  contDiff_stepG.sub (contDiff_stepG.comp (by fun_prop))

theorem abs_theta_le (u : ℝ) : |theta u| ≤ 1 := by
  have h1 := stepG_mem u
  have h2 := stepG_mem (u - 1 / 2)
  rw [theta, abs_sub_le_iff]
  constructor <;> linarith

theorem theta_ne_zero : theta ≠ 0 := by
  intro h
  have h1 := congrFun h (-1 / 4)
  rw [theta, stepG_one le_rfl, stepG_zero (by norm_num), Pi.zero_apply] at h1
  norm_num at h1

theorem tsupport_theta : tsupport theta ⊆ Set.Ioo (-1) 1 := by
  have hs : Function.support theta ⊆ Set.Icc (-1 / 2) (1 / 4) := by
    intro u hu
    by_contra hn
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
    refine hu ?_
    rcases hn with h | h
    · rw [theta, stepG_zero h.le, stepG_zero (by linarith), sub_zero]
    · rw [theta, stepG_one (by linarith), stepG_one (by linarith), sub_self]
  refine (closure_minimal hs isClosed_Icc).trans fun u hu => ?_
  rw [Set.mem_Icc] at hu
  constructor <;> linarith [hu.1, hu.2]

theorem cutF0_eq {a δ : ℝ} (hδ : δ ≠ 0) (N : ℕ) (s : ℝ) :
    cutF0 a δ N s = stepG ((s - a) / δ) - stepG ((s - a) / δ - (N + 1) / 2) := by
  have e : ∀ k : ℕ, theta ((s - energy a δ k) / δ) =
      stepG ((s - a) / δ - k / 2) - stepG ((s - a) / δ - ((k + 1 : ℕ) : ℝ) / 2) := by
    intro k
    rw [theta, energy]
    push_cast
    congr 2
    · field_simp
      ring
    · field_simp
      ring
  rw [cutF0, Finset.sum_congr rfl fun k _ => e k,
    Finset.sum_range_sub' (fun k : ℕ => stepG ((s - a) / δ - (k : ℝ) / 2)) (N + 1)]
  push_cast
  simp

theorem abs_cutF0_le {a δ : ℝ} (hδ : δ ≠ 0) (N : ℕ) (s : ℝ) : |cutF0 a δ N s| ≤ 1 := by
  rw [cutF0_eq hδ]
  have h1 := stepG_mem ((s - a) / δ)
  have h2 := stepG_mem ((s - a) / δ - (N + 1) / 2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem cutF0_one {a δ : ℝ} (hδ : 0 < δ) (N : ℕ) {s : ℝ} (hs : s ∈ Set.Icc a (a + N * δ / 2)) :
    cutF0 a δ N s = 1 := by
  rw [cutF0_eq hδ.ne', stepG_one, stepG_zero, sub_zero]
  · rw [div_sub' hδ.ne', div_le_iff₀ hδ]
    nlinarith [hs.2]
  · rw [le_div_iff₀ hδ]
    nlinarith [hs.1]

theorem continuous_cutF0 (a δ : ℝ) (N : ℕ) : Continuous (cutF0 a δ N) :=
  continuous_finsetSum _ fun _ _ => contDiff_theta.continuous.comp (by fun_prop)

theorem cutF0_eq_sum_filterFn (a δ : ℝ) (N : ℕ) :
    (fun s => (cutF0 a δ N s : ℂ)) = ∑ k ∈ Finset.range (N + 1), filterFn theta (energy a δ k) δ := by
  funext s
  rw [Finset.sum_apply, cutF0]
  push_cast
  rfl

end QD.Lib.RandomTwo
