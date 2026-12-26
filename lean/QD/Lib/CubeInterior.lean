module

public import QD.Defs.M10.Coupling
public import QD.Lib.ResponseWeight
public import QD.Lib.OrbSiteFacts

/-!
# Library: sites near the centre of a cube centred near the origin

A site `x` with `|x| + D + 2 ≤ n/2` lies in a cube of side `n` centred near `0` (`IsCubeCenteredNear 0 n`), at `ℓ^∞` distance at
least `D` from every site outside it.
-/

@[expose] public section

namespace QD.Lib.CubeInterior

/-- **A site near the centre** lies in the cube, at distance `≥ D` from its complement. -/
lemma mem_cube_and_le_supDist {a₀ : Site} {n : ℕ} (hc : IsCubeCenteredNear 0 n (cube a₀ n)) {x : Site} {D : ℝ}
    (hD : 0 ≤ D) (hx : Site.norm x + D + 2 ≤ (n : ℝ) / 2) :
    x ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → D ≤ (supDist x y : ℝ) := by
  obtain ⟨a, hΛ, hcen⟩ := hc
  rw [hΛ]
  have hcoord : ∀ i, -((n : ℝ) / 2 - D - 2) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (n : ℝ) / 2 - D - 2 := fun i =>
    abs_le.1 ((QD.Lib.ResponseWeight.abs_coord_le_norm x i).trans (by linarith))
  have hai : ∀ i, -1 - ((n : ℝ) + 1) / 2 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 1 - ((n : ℝ) + 1) / 2 := fun i => by
    have h := abs_le.1 (hcen i)
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h
    constructor <;> linarith [h.1, h.2]
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [cube, box, Finset.mem_Icc, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have : ((a i + 1 : ℤ) : ℝ) ≤ (x i : ℝ) := by
        push_cast; linarith [(hcoord i).1, (hai i).2]
      exact_mod_cast this
    · have : (x i : ℝ) ≤ ((a i + n : ℤ) : ℝ) := by
        push_cast; linarith [(hcoord i).2, (hai i).1]
      exact_mod_cast this
  · simp only [cube, box, Finset.mem_Icc, Pi.le_def, not_and_or, not_forall] at hy
    rcases hy with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hyi : (y i : ℝ) ≤ (a i : ℝ) := by
        have : y i ≤ a i := by omega
        exact_mod_cast this
      have hd := QD.Lib.OrbSiteFacts.natAbs_le_supDist x y i
      have : D ≤ ((x i - y i : ℤ) : ℝ) := by
        push_cast; linarith [(hcoord i).1, (hai i).2]
      exact this.trans ((le_abs_self _).trans hd)
    · have hyi : (a i : ℝ) + n + 1 ≤ (y i : ℝ) := by
        have : a i + n + 1 ≤ y i := by omega
        exact_mod_cast this
      have hd := QD.Lib.OrbSiteFacts.natAbs_le_supDist x y i
      have : D ≤ -((x i - y i : ℤ) : ℝ) := by
        push_cast; linarith [(hcoord i).2, (hai i).1]
      exact this.trans ((neg_le_abs _).trans hd)

end QD.Lib.CubeInterior
