module

public import QD.Proofs.Rowslattice.CubeLists
public import QD.Defs.M13.Rows
public import QD.Defs.Setting.Lengths

/-!
# Proposition 18.2, piece (a): the size of the list at a mesh energy and the comparison times `T_a`

proof of Proposition 18.2. x.rows-event and Lemma 18.6 take lists of size at most `r^k` for a fixed `k`, and the set
`T_a` of comparison times, of size at most `r^k`, all `≥ s_J`, containing `s_b = lastTime` of every positive height.
`length_meshList_le`: the list `meshList r J ν₁ E` has at most `r^{67}` entries for `r ≥ 2` and `2J^{ν₁}r⁻² ≤ 1`.
`taSet`: the times `lastTime r J ν₂ η` of the positive heights `η` of a list; `card_taSet_le`, `mem_taSet`, `timeOf_le_of_mem_taSet`.
-/

@[expose] public section

open scoped NNReal

namespace QD.Rowslattice

lemma card_grid_le_real {lo hi h : ℝ} (hlh : lo ≤ hi) (hh : 0 < h) :
    ((grid lo hi h).card : ℝ) ≤ (hi - lo) / h + 2 := by
  have k : ((grid lo hi h).card : ℝ) ≤ (gridSteps lo hi h : ℝ) + 1 := by exact_mod_cast card_grid_le lo hi h
  have k' : (gridSteps lo hi h : ℝ) < (hi - lo) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
  linarith

/-- A mesh of spacing `r^{-20}` on an interval of length at most `2` has at most `4 r^{20}` points. -/
lemma card_grid_le_pow {lo hi r : ℝ} (hlh : lo ≤ hi) (hd : hi - lo ≤ 2) (hr : 1 ≤ r) :
    ((grid lo hi ((r ^ 20)⁻¹)).card : ℝ) ≤ 4 * r ^ 20 := by
  have hr20 : 1 ≤ r ^ 20 := one_le_pow₀ hr
  have k := card_grid_le_real hlh (by positivity : (0 : ℝ) < (r ^ 20)⁻¹)
  rw [div_inv_eq_mul] at k
  nlinarith

lemma length_meshList_le_card (r J ν₁ E : ℝ) :
    ((meshList r J ν₁ E).length : ℝ) ≤ (meshPoints r J ν₁ E).card + 2 := by
  classical
  have k : (meshList r J ν₁ E).length ≤ (meshPoints r J ν₁ E).card + 2 := by
    simp only [meshList, Finset.length_toList]
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    exact Nat.add_le_add_right Finset.card_image_le 1
  exact_mod_cast k

/-- **The list at a mesh energy has at most `r^{67}` entries.** -/
lemma length_meshList_le {r J ν₁ E : ℝ} (hr : 2 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁)
    (hsmall : 2 * J ^ ν₁ * (r ^ 2)⁻¹ ≤ 1) : ((meshList r J ν₁ E).length : ℝ) ≤ r ^ 67 := by
  classical
  have hr1 : 1 ≤ r := by linarith
  have hJ0 : 0 < J := by linarith
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have hJν : 1 ≤ J ^ ν₁ := Real.one_le_rpow hJ hν₁.le
  have hJν' : 0 < J ^ (-ν₁) := Real.rpow_pos_of_pos hJ0 _
  have hJν'' : J ^ (-ν₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
  have hη : ((etaMesh r J ν₁).card : ℝ) ≤ 4 * r ^ 20 :=
    card_grid_le_pow (mul_le_mul_of_nonneg_right (hJν''.trans hJν) hr2.le) (by nlinarith) hr1
  have hre : ((reMesh r J ν₁ E).card : ℝ) ≤ 4 * r ^ 20 :=
    card_grid_le_pow (by nlinarith) (by nlinarith) hr1
  have hP : ((meshPoints r J ν₁ E).card : ℝ) ≤ 4 * r ^ 20 * (4 * r ^ 20 * (4 * r ^ 20)) := by
    have k : (meshPoints r J ν₁ E).card ≤ (etaMesh r J ν₁).card * ((reMesh r J ν₁ E).card * (reMesh r J ν₁ E).card) := by
      simp only [meshPoints]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_product]
    have k' : ((meshPoints r J ν₁ E).card : ℝ) ≤
        (etaMesh r J ν₁).card * ((reMesh r J ν₁ E).card * (reMesh r J ν₁ E).card) := by exact_mod_cast k
    refine k'.trans (mul_le_mul hη (mul_le_mul hre hre (by positivity) (by positivity)) (by positivity) (by positivity))
  have h20 : 1 ≤ r ^ 20 := one_le_pow₀ hr1
  have h7 : (2 : ℝ) ^ 7 ≤ r ^ 7 := pow_le_pow_left₀ (by norm_num) hr 7
  have e67 : r ^ 67 = r ^ 7 * (r ^ 20 * r ^ 20 * r ^ 20) := by ring
  have h60 : 1 ≤ r ^ 20 * r ^ 20 * r ^ 20 := by nlinarith
  have := length_meshList_le_card r J ν₁ E
  rw [e67]
  nlinarith

/-- The comparison times: `s_b = lastTime r J ν₂ η` for every positive height `η` of the list. -/
noncomputable def taSet (r J ν₂ : ℝ) (𝓛 : List (ℝ × ℝ × List ℂ)) : Finset ℝ≥0 :=
  open Classical in
  (𝓛.toFinset.filter fun e => 0 < e.2.1).image fun e => (lastTime r J ν₂ e.2.1).toNNReal

lemma mem_taSet {r J ν₂ : ℝ} {𝓛 : List (ℝ × ℝ × List ℂ)} {e : ℝ × ℝ × List ℂ} (he : e ∈ 𝓛) (hη : 0 < e.2.1) :
    (lastTime r J ν₂ e.2.1).toNNReal ∈ taSet r J ν₂ 𝓛 := by
  classical
  exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨List.mem_toFinset.2 he, hη⟩, rfl⟩

lemma card_taSet_le (r J ν₂ : ℝ) (𝓛 : List (ℝ × ℝ × List ℂ)) : ((taSet r J ν₂ 𝓛).card : ℝ) ≤ 𝓛.length := by
  classical
  have k : (taSet r J ν₂ 𝓛).card ≤ 𝓛.length :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (List.toFinset_card_le _))
  exact_mod_cast k

/-- `s_J ≤ s_b` for a positive height once `h_b^{-2} ≤ J^{-2}`. -/
lemma timeOf_le_lastTime {r J ν₂ η : ℝ} (hη : 0 ≤ η) (h : lastLength r J ν₂ ^ (-2 : ℝ) ≤ J ^ (-2 : ℝ)) :
    timeOf J ≤ lastTime r J ν₂ η := by
  simp only [timeOf, lastTime, lastTau]
  linarith

lemma timeOf_le_of_mem_taSet {r J ν₂ : ℝ} {𝓛 : List (ℝ × ℝ × List ℂ)}
    (h : lastLength r J ν₂ ^ (-2 : ℝ) ≤ J ^ (-2 : ℝ)) {sa : ℝ≥0} (hs : sa ∈ taSet r J ν₂ 𝓛) : timeOf J ≤ sa := by
  classical
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
  exact (timeOf_le_lastTime (Finset.mem_filter.1 he).2.le h).trans (Real.le_coe_toNNReal _)

end QD.Rowslattice
