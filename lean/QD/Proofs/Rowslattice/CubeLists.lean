module

public import QD.Proofs.Rowslattice.CubeEntries
public import QD.Proofs.Rowslattice.Mesh

/-!
# Proposition 18.2, piece (a): the prescribed list at a mesh energy (Step 1)

"At each mesh energy take meshes of spacing at most `r^{-20}` in `E₁, E₂, η` for the pairs
with twice the real-part range of (18.1), using points in the indicated sets". The list at the mesh energy `E` consists
of the real reference `(E, 0, [E])`, the parameter `E + ir⁻²` (used in Step 2), and for every mesh height `η` and mesh real
parts `E₁, E₂` with `r²(|E₁ - E| + |E₂ - E|) ≤ 2J^{ν₁}`: the pair entry `(E, η, [E₁ + iη, E₂ + iη])` if `E₁ ≠ E₂`, the single entry
`(E₁, η, [E₁ + iη])` if `E₁ = E₂`. `isRowsEntry_of_mem_meshList`: every entry is an entry of x.rows-event for the reference `E`.
-/

@[expose] public section

namespace QD.Rowslattice

/-- The mesh heights: `[J^{-ν₁} r⁻², J^{ν₁} r⁻²]` with spacing `r^{-20}`. -/
noncomputable def etaMesh (r J ν₁ : ℝ) : Finset ℝ :=
  grid (J ^ (-ν₁) * (r ^ 2)⁻¹) (J ^ ν₁ * (r ^ 2)⁻¹) ((r ^ 20)⁻¹)

/-- The mesh real parts: `[E - 2J^{ν₁} r⁻², E + 2J^{ν₁} r⁻²]` with spacing `r^{-20}`. -/
noncomputable def reMesh (r J ν₁ E : ℝ) : Finset ℝ :=
  grid (E - 2 * J ^ ν₁ * (r ^ 2)⁻¹) (E + 2 * J ^ ν₁ * (r ^ 2)⁻¹) ((r ^ 20)⁻¹)

/-- The entry of a mesh point `(η, E₁, E₂)`. -/
noncomputable def meshEntry (E : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × List ℂ :=
  open Classical in
  if p.2.1 = p.2.2 then (p.2.1, p.1, [(p.2.1 : ℂ) + (p.1 : ℂ) * Complex.I])
  else (E, p.1, [(p.2.1 : ℂ) + (p.1 : ℂ) * Complex.I, (p.2.2 : ℂ) + (p.1 : ℂ) * Complex.I])

/-- The admissible mesh points: real parts with `r²(|E₁ - E| + |E₂ - E|) ≤ 2J^{ν₁}`. -/
noncomputable def meshPoints (r J ν₁ E : ℝ) : Finset (ℝ × ℝ × ℝ) :=
  open Classical in
  (etaMesh r J ν₁ ×ˢ (reMesh r J ν₁ E ×ˢ reMesh r J ν₁ E)).filter
    fun p => r ^ 2 * (|p.2.1 - E| + |p.2.2 - E|) ≤ 2 * J ^ ν₁

/-- **The prescribed list at the mesh energy `E`**. -/
noncomputable def meshList (r J ν₁ E : ℝ) : List (ℝ × ℝ × List ℂ) :=
  open Classical in
  (insert (E, 0, [(E : ℂ)]) (insert (E, (r ^ 2)⁻¹, [(E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I])
    ((meshPoints r J ν₁ E).image (meshEntry E)))).toList

lemma mem_meshList {r J ν₁ E : ℝ} {e : ℝ × ℝ × List ℂ} :
    e ∈ meshList r J ν₁ E ↔ e = (E, 0, [(E : ℂ)]) ∨ e = (E, (r ^ 2)⁻¹, [(E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I]) ∨
      ∃ p ∈ meshPoints r J ν₁ E, meshEntry E p = e := by
  classical
  simp only [meshList, Finset.mem_toList, Finset.mem_insert, Finset.mem_image]

/-- **Every entry of the list is an entry** of x.rows-event for the reference `E`, when `r ≥ 1`, `J ≥ 1` and
`2J^{ν₁} r⁻² ≤ J^{-10}`, `n⁻² ≤ J^{-ν₁} r⁻²`, `√(1 + 4J^{4ν₁}) ≤ J^{0.005}`, `J^{-ν₁} ≤ J^{ν₁}`. -/
lemma isRowsEntry_of_mem_meshList {r J ν₁ E : ℝ} {n : ℕ} (hr : 1 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁)
    (hsmall : 2 * J ^ ν₁ * (r ^ 2)⁻¹ ≤ J ^ (-10 : ℝ)) (hn : (n : ℝ) ^ (-2 : ℝ) ≤ J ^ (-ν₁) * (r ^ 2)⁻¹)
    (hA : √(1 + (4 * J ^ (2 * ν₁)) ^ 2 / 4) ≤ J ^ (0.005 : ℝ)) {e : ℝ × ℝ × List ℂ} (he : e ∈ meshList r J ν₁ E) :
    M13.IsRowsEntry J E r ν₁ n e.1 e.2.1 e.2.2 := by
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have hJν : 1 ≤ J ^ ν₁ := Real.one_le_rpow hJ hν₁.le
  have hJν' : J ^ (-ν₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
  have hJ005 : 1 ≤ J ^ (0.005 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hJ10 : 0 ≤ J ^ (-10 : ℝ) := (Real.rpow_pos_of_pos hJ0 _).le
  have hlo_le_hi : J ^ (-ν₁) * (r ^ 2)⁻¹ ≤ J ^ ν₁ * (r ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right (hJν'.trans hJν) hr2.le
  have hstep : (0 : ℝ) ≤ (r ^ 20)⁻¹ := by positivity
  rcases mem_meshList.1 he with rfl | rfl | ⟨p, hp, rfl⟩
  · exact isRowsEntry_real hJ0
  · have hzre : ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I).re = E := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    have hzim : ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I).im = (r ^ 2)⁻¹ := by
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    have k := isRowsEntry_single (J := J) (E := E) (r := r) (ν₁ := ν₁) (n := n)
      (z := (E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) (η := (r ^ 2)⁻¹) hzim hr2 ?_ ?_
      (by rw [hzre, sub_self, abs_zero]; exact hJ10) hJ005
    · rw [hzre] at k
      exact k
    · refine hn.trans ?_
      exact mul_le_of_le_one_left hr2.le hJν'
    · refine le_trans ?_ hsmall
      nlinarith
  · classical
    simp only [meshPoints, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hη, h₁, h₂⟩, hsum⟩ := hp
    obtain ⟨η, E₁, E₂⟩ := p
    have hηI := mem_Icc_of_mem_grid hlo_le_hi hstep hη
    have hrange : E - 2 * J ^ ν₁ * (r ^ 2)⁻¹ ≤ E + 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by
      have : 0 ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by positivity
      linarith
    have h₁I := mem_Icc_of_mem_grid hrange hstep h₁
    have h₂I := mem_Icc_of_mem_grid hrange hstep h₂
    have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hηI.1
    have hη₁ : (n : ℝ) ^ (-2 : ℝ) ≤ η := hn.trans hηI.1
    have hη₂ : η ≤ J ^ (-10 : ℝ) := by
      refine hηI.2.trans (le_trans ?_ hsmall)
      nlinarith [hJν]
    have hre : ∀ t ∈ Set.Icc (E - 2 * J ^ ν₁ * (r ^ 2)⁻¹) (E + 2 * J ^ ν₁ * (r ^ 2)⁻¹), |t - E| ≤ J ^ (-10 : ℝ) :=
      fun t ht => (abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans hsmall
    have hlo : J ^ (-ν₁) ≤ r ^ 2 * η := by
      have := mul_le_mul_of_nonneg_left hηI.1 (by positivity : (0 : ℝ) ≤ r ^ 2)
      rwa [mul_comm (J ^ (-ν₁)), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
    have hhi : r ^ 2 * η ≤ J ^ ν₁ := by
      have := mul_le_mul_of_nonneg_left hηI.2 (by positivity : (0 : ℝ) ≤ r ^ 2)
      rwa [mul_comm (J ^ ν₁), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
    by_cases hE : E₁ = E₂
    · have e1 : meshEntry E (η, E₁, E₂) = (E₁, η, [(E₁ : ℂ) + (η : ℂ) * Complex.I]) := by
        simp [meshEntry, hE]
      rw [e1]
      have k := isRowsEntry_single (J := J) (E := E) (r := r) (ν₁ := ν₁) (n := n)
        (z := (E₁ : ℂ) + (η : ℂ) * Complex.I) (η := η) (by simp) hη0 hη₁ hη₂ (by simpa using hre E₁ h₁I) hJ005
      simpa using k
    · have e1 : meshEntry E (η, E₁, E₂) =
          (E, η, [(E₁ : ℂ) + (η : ℂ) * Complex.I, (E₂ : ℂ) + (η : ℂ) * Complex.I]) := by
        simp [meshEntry, hE]
      rw [e1]
      refine isRowsEntry_pair (by simp) (by simp) hη0 (fun k => hE ?_) hη₁ hη₂ (by simpa using hre E₁ h₁I)
        (by simpa using hre E₂ h₂I) hr0 hJ0 (by simpa using hsum) hlo hhi hA
      have := congrArg Complex.re k
      simpa using this

end QD.Rowslattice
