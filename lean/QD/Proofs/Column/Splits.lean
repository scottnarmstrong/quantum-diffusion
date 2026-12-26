module

public import QD.Proofs.Column.Sums
public import QD.Lib.Resolvent
public import QD.Lib.Split
public import QD.Defs.M2.Displacement

/-!
# Lemma 8.19: Step 1, the bounds for all splits

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The splits `k = k₁ + k₂ + k₃` of (6.13), as pairs `(k₁, k₂)`. -/
abbrev splitIdx (k : Fin 3 → ℕ) : Finset ((_ : Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  (Finset.Iic k).sigma fun j => Finset.Iic (k - j)

/-- The coefficient of a split. -/
noncomputable abbrev splitWt (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (t : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℝ :=
  splitCoeff γ t.1 t.2 (k - t.1 - t.2)

/-- **Step 1** (proof of Lemma 8.19): bounds `λ_t` for the roots of the terms `Ψ` of all the splits, with `∑ c_t λ_t` of
order
`(1 + C_w) h̃ h √U`, given the bound `mixed` for the mixed splits without middle factor. -/
lemma exists_split_bounds {γ : ℕ → ℝ} (hγpos : ∀ j, 0 < γ j) (hγ0 : γ 0 = 1) {h ht P U R Cw Kq mixed : ℝ} {q : ℕ}
    (hγh : ∀ j, 1 ≤ j → h ≤ γ j) (hh0 : 0 < h) (hht0 : 0 < ht) (hP0 : 0 < P) (hP2 : P ^ 2 = U) (hU0 : 0 < U)
    (hR0 : 0 < R) (hCw : 1 ≤ Cw) (k : Fin 3 → ℕ) {w : (Fin 3 → ℕ) → ℝ} (hkq : q ≤ multiIndexAbs k)
    (Ψ : (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ)
    (hPsi : ∀ k₁ k₂ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ ≤ multiIndexAbs k → multiIndexAbs k₃ ≤ multiIndexAbs k →
      Ψ k₁ k₂ k₃ ≤ (γ (multiIndexAbs k₂) ^ 2)⁻¹ * w k₁ * w k₃ * U ∧
      Ψ k₁ k₂ k₃ ≤ (γ (multiIndexAbs k₂) ^ 2)⁻¹ * (6 * R ^ 2 * h ^ 2) * w k₃ * U)
    (hwle : ∀ j, 0 ≤ w j ∧ w j ≤ 24 * (1 + Cw) * ht ^ 2)
    (hwtop : ∀ j : Fin 3 → ℕ, q ≤ multiIndexAbs j → w j ≤ 24 * (1 + Cw) * h ^ 2)
    (hmixed : 0 < mixed)
    (hmix : ∀ k₁ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ + multiIndexAbs k₃ = multiIndexAbs k → 1 ≤ multiIndexAbs k₁ →
      1 ≤ multiIndexAbs k₃ → Ψ k₁ 0 k₃ ≤ mixed ^ 2)
    (htot : ∑ t ∈ splitIdx k, splitWt γ k t ≤ Kq) (hKR : 12 * (1 + Cw) * Kq * R ≤ h)
    (hD' : (∑ t ∈ splitIdx k, (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else splitWt γ k t)) * mixed ≤
      ht * h * P) :
    ∃ lam : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ, (∀ t ∈ splitIdx k, 0 < lam t) ∧
      (∀ t ∈ splitIdx k, Ψ t.1 t.2 (k - t.1 - t.2) ≤ lam t ^ 2) ∧
      ∑ t ∈ splitIdx k, splitWt γ k t * lam t ≤ 50 * (1 + Cw) * ht * h * P := by
  have hCw1 : 0 < 1 + Cw := by linarith
  set lam : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ := fun t =>
    if t.2 = 0 then
      if t.1 = k ∨ t.1 = 0 then 24 * (1 + Cw) * ht * h * P else mixed
    else 12 * (1 + Cw) * R * ht * P with hlamdef
  set cf : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ := splitWt γ k with hcf
  have hcf0 : ∀ t ∈ splitIdx k, 0 ≤ cf t := fun t _ => splitCoeff_nonneg hγpos _ _ _
  have hlam0 : ∀ t ∈ splitIdx k, 0 < lam t := by
    intro t _
    simp only [hlamdef]
    split_ifs <;> positivity
  have hsq144 : ∀ B : ℝ, 0 ≤ B → 144 * (1 + Cw) * B ^ 2 ≤ (12 * (1 + Cw) * B) ^ 2 := by
    intro B hB0
    have h8 : (1 + Cw) * B ^ 2 ≤ (1 + Cw) ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (sq_nonneg _)
    linarith only [h8]
  have hΨlam : ∀ t ∈ splitIdx k, Ψ t.1 t.2 (k - t.1 - t.2) ≤ lam t ^ 2 := by
    intro t htI
    have htI' := htI
    rw [splitIdx, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Iic] at htI'
    have hsum := multiIndexAbs_split htI'.1 htI'.2
    have hk1t : multiIndexAbs t.1 ≤ multiIndexAbs k := by omega
    have hk3t : multiIndexAbs (k - t.1 - t.2) ≤ multiIndexAbs k := by omega
    have hPs := hPsi t.1 t.2 (k - t.1 - t.2) hk1t hk3t
    have hγ0' : (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ = 1 := by
      simp [multiIndexAbs, hγ0]
    have hgen : ∀ k₃ : Fin 3 → ℕ, (6 * R ^ 2 * h ^ 2) * w k₃ * U ≤ 144 * (1 + Cw) * (R * h * ht * P) ^ 2 := by
      intro k₃
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwle k₃).2
        (show 0 ≤ 6 * R ^ 2 * h ^ 2 by positivity)) hU0.le
      refine h8.trans_eq ?_
      rw [← hP2]
      ring
    by_cases h20 : t.2 = 0
    swap
    · have e : lam t = 12 * (1 + Cw) * (R * ht * P) := by
        simp only [lam, h20, ite_false]
        ring
      rw [e]
      refine le_trans ?_ (hsq144 _ (by positivity))
      have hj : 1 ≤ multiIndexAbs t.2 := by
        by_contra h0
        refine h20 (funext fun i => ?_)
        have h9 : multiIndexAbs t.2 = 0 := by omega
        exact Finset.sum_eq_zero_iff.1 h9 i (Finset.mem_univ i)
      have hγ2 : (γ (multiIndexAbs t.2) ^ 2)⁻¹ ≤ (h ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hh0 2) (pow_le_pow_left₀ hh0.le (hγh _ hj) 2)
      have h9 : 0 ≤ (6 * R ^ 2 * h ^ 2) * w (k - t.1 - t.2) * U :=
        mul_nonneg (mul_nonneg (by positivity) (hwle _).1) hU0.le
      have h10 := mul_le_mul hγ2 (hgen (k - t.1 - t.2)) h9 (inv_nonneg.2 (sq_nonneg h))
      refine hPs.2.trans (le_of_eq_of_le (by ring) (h10.trans_eq ?_))
      field_simp
    have hk13 : multiIndexAbs t.1 + multiIndexAbs (k - t.1 - t.2) = multiIndexAbs k := by
      have h9 : multiIndexAbs t.2 = 0 := by simp [h20, multiIndexAbs]
      omega
    by_cases hpure : t.1 = k ∨ t.1 = 0
    · have e : lam t = 24 * (1 + Cw) * ht * h * P := by
        simp only [lam, h20, hpure, ite_true]
      have h8 := hPs.1
      rw [h20, hγ0', one_mul] at h8
      rw [e, h20]
      refine h8.trans ?_
      have h9 : w t.1 * w (k - t.1 - 0) ≤ (24 * (1 + Cw) * ht ^ 2) * (24 * (1 + Cw) * h ^ 2) := by
        rcases hpure with h0 | h0
        · refine (mul_comm _ _).trans_le (mul_le_mul (hwle _).2 (hwtop _ (by rw [h0]; exact hkq)) (hwle _).1
            (by positivity))
        · have e0 : k - t.1 - 0 = k := by
            rw [h0]
            funext i
            simp
          rw [e0]
          exact mul_le_mul (hwle _).2 (hwtop _ hkq) (hwle _).1 (by positivity)
      refine (mul_le_mul_of_nonneg_right h9 hU0.le).trans_eq ?_
      rw [← hP2]
      ring
    have hk1 : 1 ≤ multiIndexAbs t.1 := by
      by_contra h0
      refine hpure (Or.inr (funext fun i => ?_))
      have h9 : multiIndexAbs t.1 = 0 := by omega
      exact Finset.sum_eq_zero_iff.1 h9 i (Finset.mem_univ i)
    have hk3 : 1 ≤ multiIndexAbs (k - t.1 - t.2) := by
      by_contra h0
      have h9 : multiIndexAbs (k - t.1 - t.2) = 0 := by omega
      refine hpure (Or.inl (funext fun i => ?_))
      have h10 : (k - t.1 - t.2) i = 0 := Finset.sum_eq_zero_iff.1 h9 i (Finset.mem_univ i)
      have h11 : t.1 i ≤ k i := htI'.1 i
      rw [h20] at h10
      simp only [Pi.sub_apply, Pi.zero_apply] at h10
      omega
    have h9q : ((3 : ℝ) ^ q) ^ 2 = 9 ^ q := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have e : lam t = mixed := by
      simp only [lam, h20, hpure, ite_true, ite_false]
    rw [e, h20]
    exact hmix t.1 (k - t.1 - 0) (by rw [h20] at hk13; exact hk13) hk1 (by rw [h20] at hk3; exact hk3)
  have hlamsum : ∑ t ∈ splitIdx k, cf t * lam t ≤ 50 * (1 + Cw) * ht * h * P := by
    set a1 : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) := ⟨k, 0⟩ with ha1
    set a0 : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) := ⟨0, 0⟩ with ha0
    set mid : ℝ := 12 * (1 + Cw) * R * ht * P with hmid
    have hmixed0 : 0 ≤ mixed := hmixed.le
    have hmid0 : 0 ≤ mid := by positivity
    have hpt : ∀ t ∈ splitIdx k, cf t * lam t ≤
        (if t = a1 then 24 * (1 + Cw) * ht * h * P else 0) + (if t = a0 then 24 * (1 + Cw) * ht * h * P else 0) +
        cf t * mid + (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else cf t) * mixed := by
      intro t htI
      have hc0 := hcf0 t htI
      have htI' := htI
      rw [splitIdx, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Iic] at htI'
      have hA : 0 ≤ (if t = a1 then 24 * (1 + Cw) * ht * h * P else 0) := by split_ifs <;> positivity
      have hB' : 0 ≤ (if t = a0 then 24 * (1 + Cw) * ht * h * P else 0) := by split_ifs <;> positivity
      have hC' : 0 ≤ cf t * mid := mul_nonneg hc0 hmid0
      have hD' : 0 ≤ (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else cf t) * mixed := by
        split_ifs
        · rw [zero_mul]
        · exact mul_nonneg hc0 hmixed0
      by_cases h20 : t.2 = 0
      swap
      · have e : lam t = mid := by simp only [lam, h20, ite_false, hmid]
        rw [e]
        linarith only [hA, hB', hD']
      by_cases hpure : t.1 = k ∨ t.1 = 0
      · have e : lam t = 24 * (1 + Cw) * ht * h * P := by simp only [lam, h20, hpure, ite_true]
        have hcoef : ∀ j₁ j₃ : Fin 3 → ℕ, (j₁ = k ∧ j₃ = 0) ∨ (j₁ = 0 ∧ j₃ = k) → splitCoeff γ j₁ 0 j₃ = 1 := by
          intro j₁ j₃ hj
          have hfk : (multiIndexFact k : ℝ) ≠ 0 := by exact_mod_cast (multiIndexFact_pos k).ne'
          have h00 : multiIndexFact (0 : Fin 3 → ℕ) = 1 := by simp [multiIndexFact]
          have h01 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := by simp [multiIndexAbs]
          have hg := (hγpos (multiIndexAbs k)).ne'
          rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [splitCoeff, h00, h01, hγ0, hfk, hg]
          · simp [splitCoeff, h00, h01, hγ0, hfk, hg]
        have hcf1 : cf t = 1 ∧ (t = a1 ∨ t = a0) := by
          obtain ⟨t1, t2⟩ := t
          simp only at h20 hpure
          subst h20
          rcases hpure with rfl | rfl
          · refine ⟨hcoef _ _ (Or.inl ⟨rfl, ?_⟩), Or.inl rfl⟩
            funext i
            simp
          · refine ⟨hcoef _ _ (Or.inr ⟨rfl, ?_⟩), Or.inr rfl⟩
            funext i
            simp
        rw [e, hcf1.1, one_mul]
        rw [hcf1.1] at hC' hD'
        rcases hcf1.2 with h0 | h0
        · rw [ite_eq_left h0]
          linarith only [hB', hC', hD']
        · rw [ite_eq_left h0]
          linarith only [hA, hC', hD']
      have hmx : ¬ (t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k) := by
        rintro (h0 | h0 | h0)
        · exact hpure (Or.inl h0)
        · refine hpure (Or.inr (le_antisymm ?_ (fun i => Nat.zero_le _)))
          have h8 : k = 0 := by rw [← h0, h20]
          exact le_of_le_of_eq htI'.1 h8
        · refine hpure (Or.inr (funext fun i => ?_))
          have h8 := congrFun h0 i
          have h9 : t.1 i ≤ k i := htI'.1 i
          rw [h20] at h8
          simp only [Pi.sub_apply, Pi.zero_apply] at h8 ⊢
          omega
      have e : lam t = mixed := by simp only [lam, h20, hpure, ite_true, ite_false]
      rw [e, ite_eq_right hmx]
      linarith only [hA, hB', hC']
    have h8 := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq'] at h8
    have hZ : 0 ≤ ht * h * P := by positivity
    have hZ' : 0 ≤ 24 * (1 + Cw) * ht * h * P := by positivity
    have hA : (if a1 ∈ splitIdx k then 24 * (1 + Cw) * ht * h * P else 0) ≤ 24 * (1 + Cw) * ht * h * P := by
      split_ifs
      · exact le_rfl
      · exact hZ'
    have hB' : (if a0 ∈ splitIdx k then 24 * (1 + Cw) * ht * h * P else 0) ≤ 24 * (1 + Cw) * ht * h * P := by
      split_ifs
      · exact le_rfl
      · exact hZ'
    have hC' : (∑ t ∈ splitIdx k, cf t) * mid ≤ ht * h * P := by
      have h9 := mul_le_mul_of_nonneg_right htot hmid0
      have h10 := mul_le_mul_of_nonneg_right hKR (mul_nonneg hht0.le hP0.le)
      refine h9.trans (le_of_eq_of_le (by rw [hmid]; ring) (h10.trans_eq (by ring)))
    have h20 : 0 ≤ (1 + Cw - 1) * (ht * h * P) := mul_nonneg (by linarith) hZ
    linarith only [h8, hA, hB', hC', hD', h20, hZ]
  exact ⟨lam, hlam0, hΨlam, hlamsum⟩

end QD.Column
