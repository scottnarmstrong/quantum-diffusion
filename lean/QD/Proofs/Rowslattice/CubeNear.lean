module

public import QD.Proofs.Rowslattice.CubeLists

/-!
# Proposition 18.2, piece (b): the nearest mesh pair (Step 3)

A pair of (18.1) relative to `E`, `r²(|E₁ - E| + |E₂ - E|) ≤ J^{ν₁}`,
`J^{-ν₁} ≤ r²η ≤ J^{ν₁}`, and a mesh energy `E'` within `r^{-10}` of `E`: the list `meshList r J ν₁ E'` has an entry of positive
height `η'` containing `w₁ = E₁' + iη'`, `w₂ = E₂' + iη'` with `|E_i' - E_i| ≤ r^{-20}` and `|η' - η| ≤ r^{-20}` (`r ≥ 2`).
-/

@[expose] public section

namespace QD.Rowslattice

lemma sq_mul_inv_pow_le_quarter {r : ℝ} (hr : 2 ≤ r) {n : ℕ} (hn : 10 ≤ n) : r ^ 2 * (r ^ n)⁻¹ ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h8 : (2 : ℝ) ^ 8 ≤ r ^ (n - 2) :=
    (pow_le_pow_left₀ (by norm_num) hr 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have e : r ^ n = r ^ 2 * r ^ (n - 2) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

/-- **The nearest mesh pair** in the list at a nearby mesh energy. -/
lemma exists_mesh_pair_near {r J ν₁ E E' η : ℝ} {z₁ z₂ : ℂ} (hr : 2 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁)
    (hE : |E - E'| ≤ (r ^ 10)⁻¹) (hp : r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ J ^ ν₁) (hη₁ : J ^ (-ν₁) ≤ r ^ 2 * η)
    (hη₂ : r ^ 2 * η ≤ J ^ ν₁) :
    ∃ e ∈ meshList r J ν₁ E', 0 < e.2.1 ∧ |e.2.1 - η| ≤ (r ^ 20)⁻¹ ∧
      ∃ w₁ ∈ e.2.2, ∃ w₂ ∈ e.2.2, w₁.im = e.2.1 ∧ w₂.im = e.2.1 ∧
        |w₁.re - z₁.re| ≤ (r ^ 20)⁻¹ ∧ |w₂.re - z₂.re| ≤ (r ^ 20)⁻¹ ∧
        r ^ 2 * (|w₁.re - E'| + |w₂.re - E'|) ≤ 2 * J ^ ν₁ := by
  classical
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hJν : 1 ≤ J ^ ν₁ := Real.one_le_rpow hJ hν₁.le
  have h10 := sq_mul_inv_pow_le_quarter hr (n := 10) le_rfl
  have h20 := sq_mul_inv_pow_le_quarter hr (n := 20) (by norm_num)
  have hs : (0 : ℝ) < (r ^ 20)⁻¹ := by positivity
  -- the height
  have hηI : η ∈ Set.Icc (J ^ (-ν₁) * (r ^ 2)⁻¹) (J ^ ν₁ * (r ^ 2)⁻¹) :=
    ⟨(mul_inv_le_iff₀ hr2).2 (by linarith), (le_mul_inv_iff₀ hr2).2 (by linarith)⟩
  obtain ⟨η', hη', hηη'⟩ := exists_mem_grid_near hs hηI
  have hlohi : J ^ (-ν₁) * (r ^ 2)⁻¹ ≤ J ^ ν₁ * (r ^ 2)⁻¹ := hηI.1.trans hηI.2
  have hη'0 : 0 < η' :=
    lt_of_lt_of_le (by positivity) (mem_Icc_of_mem_grid hlohi hs.le hη').1
  -- the real parts
  have hw : J ^ ν₁ * (r ^ 2)⁻¹ ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by
    have : 0 ≤ J ^ ν₁ * (r ^ 2)⁻¹ := by positivity
    linarith
  have h10' : (r ^ 10)⁻¹ ≤ J ^ ν₁ * (r ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ hr2]
    linarith [mul_comm (r ^ 2) (r ^ 10)⁻¹]
  have hre : ∀ t : ℝ, r ^ 2 * |t - E| ≤ J ^ ν₁ →
      t ∈ Set.Icc (E' - 2 * J ^ ν₁ * (r ^ 2)⁻¹) (E' + 2 * J ^ ν₁ * (r ^ 2)⁻¹) := by
    intro t ht
    have ht' : |t - E| ≤ J ^ ν₁ * (r ^ 2)⁻¹ := (le_mul_inv_iff₀ hr2).2 (by linarith [mul_comm (r ^ 2) |t - E|])
    have := abs_sub_le_iff.1 ht'
    have := abs_sub_le_iff.1 hE
    constructor <;> linarith
  have hp₁ : r ^ 2 * |z₁.re - E| ≤ J ^ ν₁ := le_trans (by nlinarith [abs_nonneg (z₂.re - E)]) hp
  have hp₂ : r ^ 2 * |z₂.re - E| ≤ J ^ ν₁ := le_trans (by nlinarith [abs_nonneg (z₁.re - E)]) hp
  obtain ⟨E₁, hE₁, hz₁E₁⟩ := exists_mem_grid_near hs (hre _ hp₁)
  obtain ⟨E₂, hE₂, hz₂E₂⟩ := exists_mem_grid_near hs (hre _ hp₂)
  -- the mesh point is admissible
  have key : |E₁ - E'| + |E₂ - E'| ≤ (|z₁.re - E| + |z₂.re - E|) + 2 * (r ^ 20)⁻¹ + 2 * (r ^ 10)⁻¹ := by
    have a1 := abs_sub_le E₁ z₁.re E'
    have a2 := abs_sub_le z₁.re E E'
    have a3 := abs_sub_le E₂ z₂.re E'
    have a4 := abs_sub_le z₂.re E E'
    rw [abs_sub_comm] at hz₁E₁ hz₂E₂
    linarith
  have hfil : r ^ 2 * (|E₁ - E'| + |E₂ - E'|) ≤ 2 * J ^ ν₁ := by
    calc r ^ 2 * (|E₁ - E'| + |E₂ - E'|)
        ≤ r ^ 2 * ((|z₁.re - E| + |z₂.re - E|) + 2 * (r ^ 20)⁻¹ + 2 * (r ^ 10)⁻¹) :=
          mul_le_mul_of_nonneg_left key hr2.le
      _ = r ^ 2 * (|z₁.re - E| + |z₂.re - E|) + 2 * (r ^ 2 * (r ^ 20)⁻¹) + 2 * (r ^ 2 * (r ^ 10)⁻¹) := by ring
      _ ≤ 2 * J ^ ν₁ := by linarith
  have hmem : (η', E₁, E₂) ∈ meshPoints r J ν₁ E' := by
    simp only [meshPoints, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hη', hE₁, hE₂⟩, hfil⟩
  have he := mem_meshList.2 (Or.inr (Or.inr ⟨_, hmem, rfl⟩))
  have him : ∀ t : ℝ, ((t : ℂ) + (η' : ℂ) * Complex.I).im = η' := fun t => by simp
  have hrel : ∀ t : ℝ, ((t : ℂ) + (η' : ℂ) * Complex.I).re = t := fun t => by simp
  have hfst : (meshEntry E' (η', E₁, E₂)).2.1 = η' := by
    unfold meshEntry; split_ifs <;> rfl
  refine ⟨_, he, by rw [hfst]; exact hη'0, by rw [hfst, abs_sub_comm]; exact hηη', ?_⟩
  rw [hfst]
  by_cases h12 : E₁ = E₂
  · have e1 : meshEntry E' (η', E₁, E₂) = (E₁, η', [(E₁ : ℂ) + (η' : ℂ) * Complex.I]) := by
      simp [meshEntry, h12]
    rw [e1]
    refine ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, him _, him _, ?_, ?_, ?_⟩
    · rw [hrel, abs_sub_comm]; exact hz₁E₁
    · rw [hrel, h12, abs_sub_comm]; exact hz₂E₂
    · rw [hrel]; nth_rewrite 2 [h12]; exact hfil
  · have e1 : meshEntry E' (η', E₁, E₂) =
        (E', η', [(E₁ : ℂ) + (η' : ℂ) * Complex.I, (E₂ : ℂ) + (η' : ℂ) * Complex.I]) := by
      simp [meshEntry, h12]
    rw [e1]
    refine ⟨(E₁ : ℂ) + (η' : ℂ) * Complex.I, by simp, (E₂ : ℂ) + (η' : ℂ) * Complex.I, by simp, him _, him _, ?_, ?_,
      ?_⟩
    · rw [hrel, abs_sub_comm]; exact hz₁E₁
    · rw [hrel, abs_sub_comm]; exact hz₂E₂
    · rw [hrel, hrel]; exact hfil

end QD.Rowslattice
