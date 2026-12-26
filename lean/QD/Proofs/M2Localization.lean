module

public import QD.Statements.M2.M2Boxes
public import QD.Statements.M2.M2AnchorFactsClaim
public import QD.Statements.M2.M2Localization
public import QD.Lib.RelNorm

/-!
# Proof of Proposition 6.10 (Localization)

`Y_U = A_U + B_U + T_U` with `A_U` the part in `U₁ × U₁` anchored at `o_U`, the triangle
inequality, and (6.26) for `(A_U)` on the boxes `U₁` and for `(B_U)` on the boxes `U₂` (cut to `Λ`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M2Localization

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
/-- An anchored part whose selected pairs and anchor lie in `S` vanishes outside `S × S`. -/
lemma anchoredPart_apply_eq_zero {Z : Matrix σ σ ℂ} {o : σ} {P : Finset (σ × σ)} {S : Set σ} (ho : o ∈ S)
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S) {x y : σ} (hxy : x ∉ S ∨ y ∉ S) : anchoredPart Z o P x y = 0 := by
  unfold anchoredPart
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rcases hxy with hx | hy
  · have h1 : x ≠ p.1 := fun h => hx (h ▸ (hP p hp).1)
    have h2 : x ≠ o := fun h => hx (h ▸ ho)
    simp [Matrix.vecMulVec_apply, Pi.single_apply, h1, h2]
  · have h1 : y ≠ p.2 := fun h => hy (h ▸ (hP p hp).2)
    have h2 : y ≠ o := fun h => hy (h ▸ ho)
    simp [Matrix.vecMulVec_apply, Pi.single_apply, h1, h2]

/-- The intersection of two finite intervals of sites. -/
lemma Icc_inter_Icc (a₁ b₁ a₂ b₂ : Fin 3 → ℤ) :
    Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂ = Finset.Icc (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_Icc, sup_le_iff, le_inf_iff]
  tauto

/-- The part in a cube of a box with sides at most `ℓ` meeting it is a box with sides at most `ℓ`. -/
lemma isBoxWithSidesAtMost_inter {ℓ : ℝ} {U Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hU : IsBoxWithSidesAtMost ℓ U)
    (hΛ : IsCubeOfSide Λ n) (hne : (U ∩ Λ).Nonempty) : IsBoxWithSidesAtMost ℓ (U ∩ Λ) := by
  obtain ⟨lo, hi, -, rfl, hside⟩ := hU
  obtain ⟨a, rfl⟩ := hΛ
  unfold cube box at *
  rw [Icc_inter_Icc] at hne ⊢
  refine ⟨lo ⊔ (fun i => a i + 1), hi ⊓ (fun i => a i + n), Finset.nonempty_Icc.1 hne, rfl, fun i => ?_⟩
  have hs := hside i
  unfold boxSide at hs ⊢
  have hint : (hi ⊓ fun i => a i + (n : ℤ)) i - (lo ⊔ fun i => a i + 1) i + 1 ≤ hi i - lo i + 1 := by
    simp only [Pi.inf_apply, Pi.sup_apply]
    have := inf_le_left (a := hi i) (b := a i + (n : ℤ))
    have := le_sup_left (a := lo i) (b := a i + 1)
    omega
  exact le_trans (by exact_mod_cast hint) hs

end QD.M2Localization

open QD QD.M2Localization QD.Lib.RelNorm in
theorem QD.M2Localization.proof : QD.M2Boxes.Stmt → QD.M2AnchorFactsClaim.Stmt → QD.M2Localization.Stmt := by
  intro hBoxes hAnchor cstar c₁ hcs hcs' hc₁
  obtain ⟨C, hC, hB⟩ := hBoxes cstar c₁ hcs hcs' hc₁
  refine ⟨C, hC, ?_⟩
  intro n Λ hΛ c hc hdeg ℰ r hr hfloor ι _ Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hside hov₁ hov₂ hrn hn B T
  obtain ⟨A, hA⟩ : ∃ A : ι → Matrix Λ Λ ℂ, A = fun i => anchoredPart (Y i) (o i)
      (Finset.univ.filter fun p : Λ × Λ => p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i) := ⟨_, rfl⟩
  -- `Y_U = A_U + B_U + T_U`
  have hdec : ∀ i, Y i = A i + B i + T i := by
    intro i
    calc Y i = anchoredPart (Y i) (o i) Finset.univ := ((hAnchor n Λ hΛ (Y i) (o i)).1 (hY i)).symm
      _ = A i + B i + T i := by
        simp only [hA, B, T, anchoredPart, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i
        · have h2 : p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i := ⟨(hU i).1 h1.1, (hU i).1 h1.2⟩
          rw [ite_eq_left h1, ite_eq_right (fun h => h.2 h1), ite_eq_right (not_not.2 h2), add_zero, add_zero]
        · rw [ite_eq_right h1, zero_add]
          by_cases h2 : p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i
          · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_right (not_not.2 h2), add_zero]
          · rw [ite_eq_right (fun h => h2 h.1), ite_eq_left h2, zero_add]
  -- `‖A_U‖ ≤ ‖Y_U‖ + ‖B_U + T_U‖`
  have hAnorm : ∀ i, matOpNorm (A i) ≤ matOpNorm (Y i) + matOpNorm (B i + T i) := by
    intro i
    have : A i = Y i - (B i + T i) := by rw [hdec i]; abel
    rw [this]
    exact matOpNorm_sub_le _ _
  -- the cut boxes
  have hbox : ∀ (V : ι → Finset (Fin 3 → ℤ)) (ℓ : ℝ) (m : ℕ), (∀ i, (o i).1 ∈ V i) →
      (∀ i, IsBoxWithSidesAtMost ℓ (V i)) → HasOverlapAtMost m V →
      (∀ i, IsBoxWithSidesAtMost ℓ (V i ∩ Λ) ∧ V i ∩ Λ ⊆ Λ) ∧ HasOverlapAtMost m fun i => V i ∩ Λ := by
    intro V ℓ m ho hV hov
    refine ⟨fun i => ⟨isBoxWithSidesAtMost_inter (hV i) hΛ ⟨(o i).1, Finset.mem_inter.2 ⟨ho i, (o i).2⟩⟩,
      Finset.inter_subset_right⟩, fun x => le_trans (Finset.card_le_card fun i hi => ?_) (hov x)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hi ⊢
    exact hi.1
  have hsupp : ∀ (V : ι → Finset (Fin 3 → ℤ)) (Z : ι → Matrix Λ Λ ℂ), (∀ i, (o i).1 ∈ V i) →
      (∀ i, ∃ P : Finset (Λ × Λ), (∀ p ∈ P, p.1.1 ∈ V i ∧ p.2.1 ∈ V i) ∧ Z i = anchoredPart (Y i) (o i) P) →
      ∀ i (x y : Λ), (x.1 ∉ V i ∩ Λ ∨ y.1 ∉ V i ∩ Λ) → Z i x y = 0 := by
    intro V Z ho hZ i x y hxy
    obtain ⟨P, hP, hZP⟩ := hZ i
    rw [hZP]
    refine anchoredPart_apply_eq_zero (S := {z : Λ | z.1 ∈ V i}) (ho i) hP ?_
    rcases hxy with hx | hy
    · exact Or.inl fun h => hx (Finset.mem_inter.2 ⟨h, x.2⟩)
    · exact Or.inr fun h => hy (Finset.mem_inter.2 ⟨h, y.2⟩)
  -- (6.26) for `(A_U)` on `U₁`
  obtain ⟨hb₁, hov₁'⟩ := hbox U₁ n₁ m₁ (fun i => (hU i).2) (fun i => (hside i).1) hov₁
  have hA' := (hB n Λ hΛ c hc hdeg ℰ r hr hfloor n₁ hrn m₁ ι (fun i => U₁ i ∩ Λ) hb₁ hov₁').2 A
    (hsupp U₁ A (fun i => (hU i).2) fun i => ⟨_, fun p hp => (Finset.mem_filter.1 hp).2, by rw [hA]⟩)
    (fun i => by rw [hA]; exact ((hAnchor n Λ hΛ (Y i) (o i)).2.1 _).1)
  -- (6.26) for `(B_U)` on `U₂`
  obtain ⟨hb₂, hov₂'⟩ := hbox U₂ n₂ m₂ (fun i => (hU i).1 (hU i).2) (fun i => (hside i).2) hov₂
  have hB' := (hB n Λ hΛ c hc hdeg ℰ r hr hfloor n₂ (hrn.trans hn) m₂ ι (fun i => U₂ i ∩ Λ) hb₂ hov₂').2 B
    (hsupp U₂ B (fun i => (hU i).1 (hU i).2) fun i => ⟨_, fun p hp => (Finset.mem_filter.1 hp).2.1, rfl⟩)
    (fun i => ((hAnchor n Λ hΛ (Y i) (o i)).2.1 _).1)
  refine ⟨?_, ?_⟩
  · have hsum : ∑ i, Y i = ∑ i, A i + ∑ i, B i + ∑ i, T i := by
      simp only [hdec, Finset.sum_add_distrib]
    rw [hsum]
    have hk₁ : 0 ≤ C * m₁ * (n₁ / r) ^ 2 := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (sq_nonneg _)
    have hmono : ENNReal.ofReal (C * m₁ * (n₁ / r) ^ 2 * ⨆ i, matOpNorm (A i)) ≤
        ENNReal.ofReal (C * m₁ * (n₁ / r) ^ 2 * ⨆ i, (matOpNorm (Y i) + matOpNorm (B i + T i))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ciSup_mono (Finite.bddAbove_range _) hAnorm) hk₁)
    calc relNorm ℰ (∑ i, A i + ∑ i, B i + ∑ i, T i)
        ≤ relNorm ℰ (∑ i, A i) + relNorm ℰ (∑ i, B i) + relNorm ℰ (∑ i, T i) :=
          (relNorm_add_le _ _ _).trans (add_le_add_left (relNorm_add_le _ _ _) _)
      _ ≤ _ := add_le_add_left (add_le_add (hA'.trans hmono) hB') _
  · intro i h
    change anchoredPart _ _ _ = 0
    unfold anchoredPart
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rw [h] at hp
    exact absurd hp.2.1 hp.2.2
