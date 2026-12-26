module

public import QD.Defs.M10.Coupling
public import QD.Proofs.PHomresp.SigPart
public import QD.Lib.ResponseWeight

/-!
# Proposition 16.3: sites near the centre of the cube (§16.1)

The cube `Λ` of side `n` is centred within one site of `0` (`IsCubeCenteredNear`). A site `x` with `|x| + D + 4 ≤ n/2` lies in `Λ`,
is inner (`IsInner`: its neighbours up to two steps lie in `Λ`), and is at sup-distance at least `D` from the complement of `Λ`
(`geom_of_norm`). All fields of the proof (`Ψ̃_r`, `f_r`, `(f_2ū)_r`) vanish outside such sites.
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

lemma abs_coordVec_le (k i : Fin 3) : |((coordVec k i : ℤ) : ℝ)| ≤ 1 := by
  unfold coordVec
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

lemma mem_cube_of_abs_le {a₀ : Site} {n : ℕ} (hc : IsCubeCenteredNear 0 n (cube a₀ n)) {x : Site}
    (hx : ∀ i, |(x i : ℝ)| ≤ (n : ℝ) / 2 - 2) : x ∈ cube a₀ n := by
  obtain ⟨a, hΛ, hcen⟩ := hc
  rw [hΛ]
  simp only [cube, box, Finset.mem_Icc]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hcen i
    have h2 := hx i
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h1
    rw [abs_le] at h1 h2
    have : ((a i + 1 : ℤ) : ℝ) ≤ (x i : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h1 := hcen i
    have h2 := hx i
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h1
    rw [abs_le] at h1 h2
    have : (x i : ℝ) ≤ ((a i + n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **Sites near the centre.** -/
theorem geom_of_norm {a₀ : Site} {n : ℕ} (hc : IsCubeCenteredNear 0 n (cube a₀ n)) {x : Site} {D : ℝ} (hD : 0 ≤ D)
    (hx : Site.norm x + D + 4 ≤ (n : ℝ) / 2) :
    IsInner (cube a₀ n) x ∧ x ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → D ≤ (supDist x y : ℝ) := by
  have hxi : ∀ i, |(x i : ℝ)| ≤ Site.norm x := abs_coord_le_norm x
  have hmem : ∀ z : Site, (∀ i, |((z i : ℤ) : ℝ) - (x i : ℝ)| ≤ 2) → z ∈ cube a₀ n := fun z hz =>
    mem_cube_of_abs_le hc fun i => by
      have h1 := abs_sub_abs_le_abs_sub ((z i : ℤ) : ℝ) (x i : ℝ)
      have := hz i
      have := hxi i
      linarith
  refine ⟨⟨hmem x fun i => by simp, fun k l => ⟨hmem _ fun i => ?_, hmem _ fun i => ?_, hmem _ fun i => ?_⟩⟩,
    hmem x fun i => by simp, fun y hy => ?_⟩
  · have := abs_coordVec_le k i
    simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left]
    linarith
  · have := abs_coordVec_le k i
    have := abs_coordVec_le l i
    simp only [Pi.add_apply, Int.cast_add]
    calc |(x i : ℝ) + (coordVec k i : ℝ) + (coordVec l i : ℝ) - (x i : ℝ)| = |(coordVec k i : ℝ) + (coordVec l i : ℝ)| := by
          ring_nf
      _ ≤ |(coordVec k i : ℝ)| + |(coordVec l i : ℝ)| := abs_add_le _ _
      _ ≤ 2 := by linarith
  · have := abs_coordVec_le k i
    simp only [Pi.sub_apply, Int.cast_sub, sub_sub_cancel_left, abs_neg]
    linarith
  · obtain ⟨a, hΛ, hcen⟩ := hc
    rw [hΛ] at hy
    simp only [cube, box, Finset.mem_Icc, not_and_or] at hy
    have hle : ∀ i, (((x i - y i).natAbs : ℕ) : ℝ) ≤ (supDist x y : ℝ) := fun i => by
      exact_mod_cast Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    have habs : ∀ i, |((x i : ℤ) : ℝ) - (y i : ℝ)| ≤ (supDist x y : ℝ) := fun i => by
      have := hle i
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at this
      exact this
    rcases hy with hy | hy
    · rw [Pi.le_def] at hy
      push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hi' : y i ≤ a i := by omega
      have hi'' : (y i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hi'
      have h1 := hcen i
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h1
      rw [abs_le] at h1
      have h2 := abs_le.1 ((hxi i).trans (le_refl _))
      have h3 := habs i
      rw [abs_le] at h3
      linarith
    · rw [Pi.le_def] at hy
      push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hi' : a i + n + 1 ≤ y i := by omega
      have hi'' : (a i : ℝ) + n + 1 ≤ (y i : ℝ) := by exact_mod_cast hi'
      have h1 := hcen i
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h1
      rw [abs_le] at h1
      have h2 := abs_le.1 ((hxi i).trans (le_refl _))
      have h3 := habs i
      rw [abs_le] at h3
      linarith

end QD.PHomresp
